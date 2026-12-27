-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Sections 9.1–9.3: Radial Fourier Multipliers — Off-Cube Decay, Whitney Dyadic Test,
and Equivalent Single-Function & 1D Hankel Tests

Deduces the positive-range equivalences of Theorems 1.3 and 1.4(i) for `d ≥ 3`,
`1 < p < pCrit d`, and `p ≤ q ≤ ∞` from Hypothesis `Sph(p, d)` (`ContinuousSphProp d`)
and `SigmaExpansionProp d`.
-/

@[expose] public section

open Finset MeasureTheory Set Filter Topology SchwartzMap FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- Hypothesis `Sph(p, d)` (Theorem 1.1(ii)) interface for all `1 < p < pCrit d`. -/
def ContinuousSphProp (d : ℕ) : Prop :=
  ∀ (p : ℝ), 1 < p → p < pCrit d →
    ∀ (ψ : SchwartzMap (Space d) ℂ),
      (∀ k : ℕ, k < d + 2 →
        iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0) →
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
                  ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)

/-! ### Elementary Phase, Exponent, and Lorentz Quasi-Norm Lemmas -/

private lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_neg (t : ℝ) : ePhase (-t) = (ePhase t)⁻¹ := by
  simp only [ePhase, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

private lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  simp only [ePhase]
  rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma one_lt_pCrit {d : ℕ} (hd : 3 ≤ d) : 1 < pCrit d := by
  unfold pCrit
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [lt_div_iff₀ (by linarith)]
  linarith

private lemma pCrit_lt_two {d : ℕ} (hd : 3 ≤ d) : pCrit d < 2 := by
  unfold pCrit
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma sDecay_pos {d : ℕ} (hd : 3 ≤ d) : 0 < sDecay d := by
  unfold sDecay
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

private lemma dual_sDecay_gt_dim {d : ℕ} (hd : 3 ≤ d) {p : ℝ}
    (hp1 : 1 < p) (hpc : p < pCrit d) :
    (d : ℝ) * (1 - 1 / p) < sDecay d := by
  unfold sDecay
  unfold pCrit at hpc
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  rw [lt_div_iff₀ (by linarith)] at hpc
  have hmul : (d : ℝ) * (1 - 1 / p) * (2 * p) < (((d : ℝ) - 1) / 2) * (2 * p) := by
    have h1 : (d : ℝ) * (1 - 1 / p) * (2 * p) = 2 * (d : ℝ) * p - 2 * (d : ℝ) := by
      field_simp
    have h2 : (((d : ℝ) - 1) / 2) * (2 * p) = ((d : ℝ) - 1) * p := by ring
    linarith
  exact lt_of_mul_lt_mul_right hmul (by positivity)

private lemma ennreal_add_rpow_le (a b : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (a + b) ^ r ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by
    calc a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
      _ = 2 * max a b := (two_mul _).symm
  have h2 : (a + b) ^ r ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow h1 hr
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr] at h2
  have h2' : (2 : ℝ≥0∞) ^ r = ENNReal.ofReal ((2 : ℝ) ^ r) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr]
  rw [h2'] at h2
  refine h2.trans (mul_le_mul le_rfl ?_ zero_le zero_le)
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact le_add_left le_rfl
  · rw [max_eq_left hba]; exact le_add_right le_rfl

private lemma eLorentzNorm_zero {α : Type*} [MeasurableSpace α]
    (p : ℝ) (q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun _ : α => (0 : ℂ)) p q μ = 0 := by
  unfold eLorentzNorm
  split_ifs with h1 h2
  · rfl
  · have hp : 0 < p := not_le.mp (not_or.mp h1).1
    refine le_antisymm ?_ zero_le
    refine iSup₂_le fun t ht => ?_
    have hemp : {x : α | t < ‖(0 : ℂ)‖} = ∅ := by
      ext x
      simp only [norm_zero, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact le_of_lt ht
    rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
  · have hp : 0 < p := not_le.mp (not_or.mp h1).1
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos (not_or.mp h1).2 h2
    have hlint : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖(0 : ℂ)‖}) ^ (1 / p)) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ = ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hemp : {x : α | t < ‖(0 : ℂ)‖} = ∅ := by
        ext x
        simp only [norm_zero, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        exact le_of_lt ht
      rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero,
        ENNReal.zero_rpow_of_pos hqpos, zero_mul]
    rw [hlint, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]

private lemma eLorentzNorm_mono_norm {α : Type*} [MeasurableSpace α]
    {F G : α → ℂ} {p : ℝ} {q : ℝ≥0∞} {μ : Measure α}
    (h : ∀ x, ‖F x‖ ≤ ‖G x‖) :
    eLorentzNorm F p q μ ≤ eLorentzNorm G p q μ := by
  unfold eLorentzNorm
  split_ifs with h1 h2
  · exact le_rfl
  · refine iSup₂_mono fun t _ => ?_
    have hsub : {x : α | t < ‖F x‖} ⊆ {x : α | t < ‖G x‖} :=
      fun x hx => lt_of_lt_of_le hx (h x)
    have hp : 0 < p := not_le.mp (not_or.mp h1).1
    have hpow : (μ {x : α | t < ‖F x‖}) ^ (1 / p) ≤ (μ {x : α | t < ‖G x‖}) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity)
    exact mul_le_mul le_rfl hpow zero_le zero_le
  · have hp : 0 < p := not_le.mp (not_or.mp h1).1
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos (not_or.mp h1).2 h2
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (by positivity)
    have hsub : {x : α | t < ‖F x‖} ⊆ {x : α | t < ‖G x‖} :=
      fun x hx => lt_of_lt_of_le hx (h x)
    have hpow1 : (μ {x : α | t < ‖F x‖}) ^ (1 / p) ≤ (μ {x : α | t < ‖G x‖}) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity)
    have hpow2 : (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal ≤
        (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ q.toReal :=
      ENNReal.rpow_le_rpow (mul_le_mul le_rfl hpow1 zero_le zero_le) hqpos.le
    exact mul_le_mul hpow2 le_rfl zero_le zero_le

private lemma eLorentzNorm_measure_mono {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) (p : ℝ) (q : ℝ≥0∞) {μ ν : Measure α} (h : μ ≤ ν) :
    eLorentzNorm F p q μ ≤ eLorentzNorm F p q ν := by
  unfold eLorentzNorm
  split_ifs with h1 h2
  · exact le_rfl
  · refine iSup₂_mono fun t _ => ?_
    have hp : 0 < p := not_le.mp (not_or.mp h1).1
    have hpow : (μ {x : α | t < ‖F x‖}) ^ (1 / p) ≤ (ν {x : α | t < ‖F x‖}) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (h _) (by positivity)
    exact mul_le_mul le_rfl hpow zero_le zero_le
  · have hp : 0 < p := not_le.mp (not_or.mp h1).1
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos (not_or.mp h1).2 h2
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (by positivity)
    have hpow1 : (μ {x : α | t < ‖F x‖}) ^ (1 / p) ≤ (ν {x : α | t < ‖F x‖}) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (h _) (by positivity)
    have hpow2 : (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal ≤
        (ENNReal.ofReal t * (ν {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal :=
      ENNReal.rpow_le_rpow (mul_le_mul le_rfl hpow1 zero_le zero_le) hqpos.le
    exact mul_le_mul hpow2 le_rfl zero_le zero_le

private lemma eLorentzNorm_comp_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (F : β → ℂ) (f : α → β) (p : ℝ) (q : ℝ≥0∞) (μ : Measure α) (ν : Measure β)
    (hf : ∀ s : Set β, μ (f ⁻¹' s) = ν s) :
    eLorentzNorm (fun x => F (f x)) p q μ = eLorentzNorm F p q ν := by
  unfold eLorentzNorm
  have hset : ∀ t : ℝ, μ {x : α | t < ‖F (f x)‖} = ν {y : β | t < ‖F y‖} := fun t =>
    hf {y : β | t < ‖F y‖}
  simp_rw [hset]

private lemma eLorentzNorm_smul_measure {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) (μ : Measure α)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    eLorentzNorm F p q (c • μ) = c ^ (1 / p) * eLorentzNorm F p q μ := by
  unfold eLorentzNorm
  split_ifs with h1 h2
  · simp
  · have hsmul : ∀ t : ℝ,
        ENNReal.ofReal t * ((c • μ) {x : α | t < ‖F x‖}) ^ (1 / p) =
        c ^ (1 / p) * (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) := by
      intro t
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      ring
    simp_rw [hsmul]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t => ?_
    rw [ENNReal.mul_iSup]
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (not_or.mp h1).2 h2
    have hsmul : ∀ t : ℝ,
        (ENNReal.ofReal t * ((c • μ) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ =
        (c ^ (1 / p)) ^ q.toReal *
          ((ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal *
            (ENNReal.ofReal t)⁻¹) := by
      intro t
      rw [Measure.smul_apply, smul_eq_mul,
        ENNReal.mul_rpow_of_nonneg c _ (by positivity),
        show ENNReal.ofReal t * (c ^ (1 / p) * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) =
          c ^ (1 / p) * (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) by ring,
        ENNReal.mul_rpow_of_nonneg (c ^ (1 / p)) _ hqpos.le, mul_assoc]
    simp_rw [hsmul]
    have hctop : (c ^ (1 / p)) ^ q.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hqpos.le
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc)
    rw [lintegral_const_mul' _ _ hctop,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqpos.ne', ENNReal.rpow_one]

private lemma le_eLorentzNorm_top {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) {p : ℝ} (hp : 0 < p) (μ : Measure α) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p) ≤ eLorentzNorm F p ⊤ μ := by
  have hnot : ¬ (p ≤ 0 ∨ (⊤ : ℝ≥0∞) = 0) := by simp [not_le.mpr hp]
  unfold eLorentzNorm
  rw [if_neg hnot, if_pos rfl]
  exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
    ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) t ht

private lemma eLorentzNorm_weak_le {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] (F : α → ℂ) (μ : Measure α),
        eLorentzNorm F p ⊤ μ ≤ ENNReal.ofReal C * eLorentzNorm F p q μ := by
  by_cases hqt : q = ⊤
  · subst hqt
    exact ⟨1, one_pos, fun _ _ => by simp⟩
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq hqt
    set r := q.toReal
    refine ⟨(2 : ℝ) ^ (1 + 1 / r), by positivity, ?_⟩
    intro α _ F μ
    have hnot1 : ¬ (p ≤ 0 ∨ (⊤ : ℝ≥0∞) = 0) := by simp [not_le.mpr hp]
    have hnot2 : ¬ (p ≤ 0 ∨ q = 0) := by simp [not_le.mpr hp, hq]
    unfold eLorentzNorm
    rw [if_neg hnot1, if_pos rfl, if_neg hnot2, if_neg hqt]
    refine iSup₂_le fun t ht => ?_
    have ht0 : 0 < t := ht
    set A : ℝ≥0∞ := (μ {x : α | t < ‖F x‖}) ^ (1 / p)
    have hsub : Ioc (t / 2) t ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans (by linarith) hs.1
    have hpt : ∀ s ∈ Ioc (t / 2) t,
        (ENNReal.ofReal (t / 2) * A) ^ r * (ENNReal.ofReal t)⁻¹ ≤
          (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal s)⁻¹ := by
      intro s hs
      have hA : A ≤ (μ {x : α | s < ‖F x‖}) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (measure_mono fun x hx => lt_of_le_of_lt hs.2 hx) (by positivity)
      have h1 : ENNReal.ofReal (t / 2) * A ≤
          ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hs.1.le) hA zero_le zero_le
      have h2 : (ENNReal.ofReal t)⁻¹ ≤ (ENNReal.ofReal s)⁻¹ :=
        ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hs.2)
      exact mul_le_mul (ENNReal.rpow_le_rpow h1 hqpos.le) h2 zero_le zero_le
    have hlb : ((ENNReal.ofReal (t / 2) * A) ^ r * (ENNReal.ofReal t)⁻¹) *
        ENNReal.ofReal (t / 2) ≤
        ∫⁻ s in Ioi (0 : ℝ),
          (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal s)⁻¹ := by
      calc ((ENNReal.ofReal (t / 2) * A) ^ r * (ENNReal.ofReal t)⁻¹) *
            ENNReal.ofReal (t / 2)
          = ((ENNReal.ofReal (t / 2) * A) ^ r * (ENNReal.ofReal t)⁻¹) *
              volume (Ioc (t / 2) t) := by
            rw [Real.volume_Ioc]; congr 1; ring_nf
        _ = ∫⁻ _ in Ioc (t / 2) t,
              ((ENNReal.ofReal (t / 2) * A) ^ r * (ENNReal.ofReal t)⁻¹) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ s in Ioc (t / 2) t,
              (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal s)⁻¹ :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hpt)
        _ ≤ ∫⁻ s in Ioi (0 : ℝ),
              (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal s)⁻¹ :=
            lintegral_mono_set hsub
    have hlhs : ((ENNReal.ofReal (t / 2) * A) ^ r * (ENNReal.ofReal t)⁻¹) *
        ENNReal.ofReal (t / 2) =
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * ENNReal.ofReal (1 / 2)) *
          (ENNReal.ofReal t * A) ^ r := by
      have htne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
      have htnet : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      have hhalf : ENNReal.ofReal (t / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      rw [hhalf, mul_assoc (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal t) A,
        ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (1 / 2)) _ hqpos.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hqpos.le]
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * (ENNReal.ofReal t * A) ^ r *
            (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal t)
          = ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal t * A) ^ r * ((ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t) := by
            ring
        _ = (ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * ENNReal.ofReal (1 / 2)) *
              (ENNReal.ofReal t * A) ^ r := by
            rw [ENNReal.inv_mul_cancel htne0 htnet, mul_one]
    have hconst : ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / r)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * ENNReal.ofReal (1 / 2)) ^ (1 / r) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (2 : ℝ) ^ (1 + 1 / r) * ((1 / 2 : ℝ) ^ r * (1 / 2 : ℝ)) ^ (1 / r) = 1 := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hqpos.ne', Real.rpow_one,
          Real.div_rpow (by positivity) (by positivity), Real.one_rpow,
          Real.rpow_add (by positivity), Real.rpow_one]
        have h2r : (2 : ℝ) ^ (1 / r) ≠ 0 := by positivity
        field_simp
      rw [h1, ENNReal.ofReal_one]
    rw [hlhs] at hlb
    have hlb' := ENNReal.rpow_le_rpow hlb (show (0 : ℝ) ≤ 1 / r by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hqpos.ne', ENNReal.rpow_one] at hlb'
    calc ENNReal.ofReal t * A
        = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / r)) *
            ((ENNReal.ofReal ((1 / 2 : ℝ) ^ r) * ENNReal.ofReal (1 / 2)) ^ (1 / r) *
              (ENNReal.ofReal t * A)) := by
          rw [← mul_assoc, hconst, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / r)) *
            (∫⁻ s in Ioi (0 : ℝ),
              (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal s)⁻¹) ^ (1 / r) :=
          mul_le_mul le_rfl hlb' zero_le zero_le

private lemma eLorentzNorm_mono_q {p : ℝ} (hp : 0 < p) {q₁ q₂ : ℝ≥0∞}
    (hq₁ : q₁ ≠ 0) (hq12 : q₁ ≤ q₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] (F : α → ℂ) (μ : Measure α),
        eLorentzNorm F p q₂ μ ≤ ENNReal.ofReal C * eLorentzNorm F p q₁ μ := by
  by_cases hq₂t : q₂ = ⊤
  · subst hq₂t
    exact eLorentzNorm_weak_le hp hq₁
  · have hq₁t : q₁ ≠ ⊤ := ne_top_of_le_ne_top hq₂t hq12
    have hq₂0 : q₂ ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hq₁) hq12)
    have hr₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁ hq₁t
    have hr₂ : 0 < q₂.toReal := ENNReal.toReal_pos hq₂0 hq₂t
    have hr12 : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂t hq12
    obtain ⟨Cw, hCw, hweak⟩ := eLorentzNorm_weak_le hp hq₁
    set r₁ := q₁.toReal
    set r₂ := q₂.toReal
    refine ⟨Cw ^ ((r₂ - r₁) / r₂), by positivity, ?_⟩
    intro α _ F μ
    by_cases hMtop : eLorentzNorm F p q₁ μ = ⊤
    · rw [hMtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    · set M := eLorentzNorm F p q₁ μ
      have hnot1 : ¬ (p ≤ 0 ∨ q₁ = 0) := by simp [not_le.mpr hp, hq₁]
      have hnot2 : ¬ (p ≤ 0 ∨ q₂ = 0) := by simp [not_le.mpr hp, hq₂0]
      have hMpow : ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₁ *
            (ENNReal.ofReal t)⁻¹ = M ^ r₁ := by
        have hMdef : M = (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₁ *
              (ENNReal.ofReal t)⁻¹) ^ (1 / r₁) := by
          change eLorentzNorm F p q₁ μ = _
          unfold eLorentzNorm
          rw [if_neg hnot1, if_neg hq₁t]
        rw [hMdef, ← ENNReal.rpow_mul, one_div_mul_cancel hr₁.ne', ENNReal.rpow_one]
      have hpt : ∀ t ∈ Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₂ *
            (ENNReal.ofReal t)⁻¹ ≤
          (ENNReal.ofReal Cw * M) ^ (r₂ - r₁) *
            ((ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₁ *
              (ENNReal.ofReal t)⁻¹) := by
        intro t ht
        set u := ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)
        have hu : u ≤ ENNReal.ofReal Cw * M :=
          (le_eLorentzNorm_top F hp μ ht).trans (hweak F μ)
        have hu_pow : u ^ r₂ = u ^ (r₂ - r₁) * u ^ r₁ := by
          rw [← ENNReal.rpow_add_of_nonneg (r₂ - r₁) r₁ (sub_nonneg.mpr hr12) hr₁.le,
            sub_add_cancel]
        rw [hu_pow, ← mul_assoc]
        refine mul_le_mul ?_ le_rfl zero_le zero_le
        exact mul_le_mul (ENNReal.rpow_le_rpow hu (sub_nonneg.mpr hr12)) le_rfl
          zero_le zero_le
      have hctop : (ENNReal.ofReal Cw * M) ^ (r₂ - r₁) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr12)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtop)
      have hint : ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₂ *
            (ENNReal.ofReal t)⁻¹ ≤
          (ENNReal.ofReal Cw) ^ (r₂ - r₁) * M ^ r₂ := by
        calc ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₂ *
                (ENNReal.ofReal t)⁻¹
            ≤ ∫⁻ t in Ioi (0 : ℝ),
                (ENNReal.ofReal Cw * M) ^ (r₂ - r₁) *
                  ((ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₁ *
                    (ENNReal.ofReal t)⁻¹) :=
              lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt)
          _ = (ENNReal.ofReal Cw * M) ^ (r₂ - r₁) *
                ∫⁻ t in Ioi (0 : ℝ),
                  (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₁ *
                    (ENNReal.ofReal t)⁻¹ :=
              lintegral_const_mul' _ _ hctop
          _ = (ENNReal.ofReal Cw) ^ (r₂ - r₁) * (M ^ (r₂ - r₁) * M ^ r₁) := by
              rw [hMpow, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hr12), mul_assoc]
          _ = (ENNReal.ofReal Cw) ^ (r₂ - r₁) * M ^ r₂ := by
              rw [← ENNReal.rpow_add_of_nonneg (r₂ - r₁) r₁ (sub_nonneg.mpr hr12) hr₁.le,
                sub_add_cancel]
      have hgoal : eLorentzNorm F p q₂ μ =
          (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₂ *
              (ENNReal.ofReal t)⁻¹) ^ (1 / r₂) := by
        unfold eLorentzNorm
        rw [if_neg hnot2, if_neg hq₂t]
      rw [hgoal]
      calc (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r₂ *
              (ENNReal.ofReal t)⁻¹) ^ (1 / r₂)
          ≤ ((ENNReal.ofReal Cw) ^ (r₂ - r₁) * M ^ r₂) ^ (1 / r₂) :=
            ENNReal.rpow_le_rpow hint (by positivity)
        _ = ENNReal.ofReal (Cw ^ ((r₂ - r₁) / r₂)) * M := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              mul_one_div_cancel hr₂.ne', ENNReal.rpow_one, mul_one_div,
              ← ENNReal.ofReal_rpow_of_nonneg hCw.le (div_nonneg (sub_nonneg.mpr hr12) hr₂.le)]

private lemma eLorentzNorm_top_eq {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    eLorentzNorm F p ⊤ μ =
      ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p) := by
  have hnot : ¬ (p ≤ 0 ∨ (⊤ : ℝ≥0∞) = 0) := by simp [not_le.mpr hp]
  unfold eLorentzNorm
  rw [if_neg hnot, if_pos rfl]

private lemma eLorentzNorm_finite_eq {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    (μ : Measure α) :
    eLorentzNorm F p q μ =
      (∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹) ^ (1 / q.toReal) := by
  have hnot : ¬ (p ≤ 0 ∨ q = 0) := by simp [not_le.mpr hp, hq0]
  unfold eLorentzNorm
  rw [if_neg hnot, if_neg hqt]

private lemma eLorentzNorm_congr_ae {α : Type*} [MeasurableSpace α]
    {F G : α → ℂ} {p : ℝ} {q : ℝ≥0∞} {μ : Measure α}
    (h : F =ᵐ[μ] G) :
    eLorentzNorm F p q μ = eLorentzNorm G p q μ := by
  unfold eLorentzNorm
  have hset : ∀ t : ℝ, μ {x : α | t < ‖F x‖} = μ {x : α | t < ‖G x‖} := fun t => by
    refine measure_congr ?_
    filter_upwards [h] with x hx
    change (t < ‖F x‖) ↔ (t < ‖G x‖)
    rw [hx]
  simp_rw [hset]

private lemma eLorentzNorm_measurable_dist {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) (μ : Measure α) :
    Measurable (fun t : ℝ => μ {x : α | t < ‖F x‖}) :=
  Antitone.measurable fun _ _ hst => measure_mono fun _ hx => lt_of_le_of_lt hst hx

private lemma eLorentzNorm_restrict_le {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) (p : ℝ) (q : ℝ≥0∞) (μ : Measure α) (s : Set α) :
    eLorentzNorm F p q (μ.restrict s) ≤ eLorentzNorm F p q μ :=
  eLorentzNorm_measure_mono F p q Measure.restrict_le_self

private lemma eLorentzNorm_top_const_mul {α : Type*} [MeasurableSpace α]
    (c : ℂ) (F : α → ℂ) {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    eLorentzNorm (fun x => c * F x) p ⊤ μ =
      ENNReal.ofReal ‖c‖ * eLorentzNorm F p ⊤ μ := by
  by_cases hc : c = 0
  · subst hc
    simp [eLorentzNorm_zero]
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun t ht => ?_
      have ht0 : 0 < t := ht
      have hset : {x : α | t < ‖c * F x‖} = {x : α | t / ‖c‖ < ‖F x‖} := by
        ext x
        simp only [mem_setOf_eq, norm_mul, div_lt_iff₀ hcpos, mul_comm]
      have ht_eq : ENNReal.ofReal t = ENNReal.ofReal ‖c‖ * ENNReal.ofReal (t / ‖c‖) := by
        rw [← ENNReal.ofReal_mul hcpos.le]
        congr 1
        field_simp
      rw [hset, ht_eq, mul_assoc]
      exact mul_le_mul le_rfl
        (le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
          ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) (t / ‖c‖) (div_pos ht0 hcpos))
        zero_le zero_le
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun s => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun hs => ?_
      have hs0 : 0 < s := hs
      have hset : {x : α | s < ‖F x‖} = {x : α | ‖c‖ * s < ‖c * F x‖} := by
        ext x
        simp only [mem_setOf_eq, norm_mul]
        constructor
        · intro h; exact mul_lt_mul_of_pos_left h hcpos
        · intro h; exact lt_of_mul_lt_mul_left h hcpos.le
      rw [hset, ← mul_assoc, ← ENNReal.ofReal_mul hcpos.le]
      exact le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
        ENNReal.ofReal t * (μ {x : α | t < ‖c * F x‖}) ^ (1 / p)) (‖c‖ * s) (mul_pos hcpos hs0)

private lemma eLorentzNorm_top_add_le {α : Type*} [MeasurableSpace α]
    (F G : α → ℂ) {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    eLorentzNorm (fun x => F x + G x) p ⊤ μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
        (eLorentzNorm F p ⊤ μ + eLorentzNorm G p ⊤ μ) := by
  rw [eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp]
  refine iSup₂_le fun t ht => ?_
  have ht0 : 0 < t := ht
  have hsub : {x : α | t < ‖F x + G x‖} ⊆
      {x : α | t / 2 < ‖F x‖} ∪ {x : α | t / 2 < ‖G x‖} := by
    intro x hx
    simp only [mem_setOf_eq, mem_union] at hx ⊢
    by_contra h
    push_neg at h
    have htri := norm_add_le (F x) (G x)
    linarith
  have hmeas : μ {x : α | t < ‖F x + G x‖} ≤
      μ {x : α | t / 2 < ‖F x‖} + μ {x : α | t / 2 < ‖G x‖} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hpow : (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
        ((μ {x : α | t / 2 < ‖F x‖}) ^ (1 / p) + (μ {x : α | t / 2 < ‖G x‖}) ^ (1 / p)) :=
    (ENNReal.rpow_le_rpow hmeas (by positivity)).trans (ennreal_add_rpow_le _ _ (by positivity))
  have h2t : ENNReal.ofReal t = ENNReal.ofReal 2 * ENNReal.ofReal (t / 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hconst : ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hF : ENNReal.ofReal (t / 2) * (μ {x : α | t / 2 < ‖F x‖}) ^ (1 / p) ≤
      ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p) :=
    le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
      ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) (t / 2) (mem_Ioi.mpr (half_pos ht0))
  have hG : ENNReal.ofReal (t / 2) * (μ {x : α | t / 2 < ‖G x‖}) ^ (1 / p) ≤
      ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s * (μ {x : α | s < ‖G x‖}) ^ (1 / p) :=
    le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
      ENNReal.ofReal s * (μ {x : α | s < ‖G x‖}) ^ (1 / p)) (t / 2) (mem_Ioi.mpr (half_pos ht0))
  calc ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)
      ≤ ENNReal.ofReal t *
          (ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
            ((μ {x : α | t / 2 < ‖F x‖}) ^ (1 / p) +
             (μ {x : α | t / 2 < ‖G x‖}) ^ (1 / p))) :=
        mul_le_mul le_rfl hpow zero_le zero_le
    _ = (ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ) ^ (1 / p))) *
          (ENNReal.ofReal (t / 2) * (μ {x : α | t / 2 < ‖F x‖}) ^ (1 / p) +
           ENNReal.ofReal (t / 2) * (μ {x : α | t / 2 < ‖G x‖}) ^ (1 / p)) := by
        rw [h2t]; ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          (ENNReal.ofReal (t / 2) * (μ {x : α | t / 2 < ‖F x‖}) ^ (1 / p) +
           ENNReal.ofReal (t / 2) * (μ {x : α | t / 2 < ‖G x‖}) ^ (1 / p)) := by
        rw [hconst]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
          ((⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) +
           (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s * (μ {x : α | s < ‖G x‖}) ^ (1 / p))) :=
        mul_le_mul le_rfl (add_le_add hF hG) zero_le zero_le

private lemma eLorentzNorm_of_le_const {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (μ : Measure α) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ x, ‖F x‖ ≤ M) :
    eLorentzNorm F p q μ ≤ ENNReal.ofReal M * (μ univ) ^ (1 / p) := by
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · have hzero : eLorentzNorm F p q μ ≤ eLorentzNorm (fun _ : α => (0 : ℂ)) p q μ :=
      eLorentzNorm_mono_norm fun x => by simpa using hF x
    rw [eLorentzNorm_zero] at hzero
    exact hzero.trans zero_le
  · have hq0 : q ≠ 0 := by
      intro h
      rw [h] at hq1
      exact absurd hq1 (by norm_num)
    have hnot : ¬ (p ≤ 0 ∨ q = 0) := by simp [not_le.mpr hp, hq0]
    by_cases hqt : q = ⊤
    · subst hqt
      unfold eLorentzNorm
      rw [if_neg hnot, if_pos rfl]
      refine iSup₂_le fun t _ => ?_
      by_cases htM : t < M
      · exact mul_le_mul (ENNReal.ofReal_le_ofReal htM.le)
          (ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) (by positivity)) zero_le zero_le
      · have hemp : {x : α | t < ‖F x‖} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hF x).trans (not_lt.mp htM)
        rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
        exact zero_le
    · set r := q.toReal
      have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hqt hq1
      have hrpos : 0 < r := lt_of_lt_of_le one_pos hr1
      unfold eLorentzNorm
      rw [if_neg hnot, if_neg hqt]
      set U : ℝ≥0∞ := (μ univ) ^ (1 / p)
      have hmeas : (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) ≤
          (volume : Measure ℝ).restrict (Ioc 0 M) + (volume : Measure ℝ).restrict (Ioi M) := by
        refine Measure.le_iff.mpr fun s hs => ?_
        rw [Measure.add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
          Measure.restrict_apply hs]
        have hsub : s ∩ Ioi (0 : ℝ) ⊆ (s ∩ Ioc 0 M) ∪ (s ∩ Ioi M) := by
          intro t ⟨hts, ht0⟩
          rcases le_or_gt t M with htM | htM
          · exact Or.inl ⟨hts, ht0, htM⟩
          · exact Or.inr ⟨hts, htM⟩
        exact (measure_mono hsub).trans (measure_union_le _ _)
      have htail : ∫⁻ t in Ioi M,
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹ = 0 := by
        have hcongr : ∫⁻ t in Ioi M,
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹ = ∫⁻ _ in Ioi M, (0 : ℝ≥0∞) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have hemp : {x : α | t < ‖F x‖} = ∅ := by
            ext x
            simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hF x).trans (le_of_lt ht)
          rw [hemp, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero,
            ENNReal.zero_rpow_of_pos hrpos, zero_mul]
        rw [hcongr, lintegral_zero]
      have hmain : ∫⁻ t in Ioc 0 M,
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹ ≤
          ENNReal.ofReal M ^ (r - 1) * U ^ r * ENNReal.ofReal M := by
        calc ∫⁻ t in Ioc 0 M,
              (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹
            ≤ ∫⁻ _ in Ioc 0 M, ENNReal.ofReal M ^ (r - 1) * U ^ r := by
              refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
              have ht0 : 0 < t := ht.1
              have htne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht0).ne'
              have htp : ENNReal.ofReal t ^ r * (ENNReal.ofReal t)⁻¹ =
                  ENNReal.ofReal t ^ (r - 1) := by
                have hsp : ENNReal.ofReal t ^ r =
                    ENNReal.ofReal t ^ (r - 1) * ENNReal.ofReal t := by
                  conv_lhs => rw [show r = (r - 1) + 1 by ring]
                  rw [ENNReal.rpow_add_of_nonneg (r - 1) 1 (sub_nonneg.mpr hr1) zero_le_one,
                    ENNReal.rpow_one]
                rw [hsp, mul_assoc, mul_comm (ENNReal.ofReal t) (ENNReal.ofReal t)⁻¹,
                  ENNReal.inv_mul_cancel htne0 ENNReal.ofReal_ne_top, mul_one]
              rw [ENNReal.mul_rpow_of_nonneg _ _ hrpos.le]
              calc ENNReal.ofReal t ^ r * ((μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                    (ENNReal.ofReal t)⁻¹
                  = (ENNReal.ofReal t ^ r * (ENNReal.ofReal t)⁻¹) *
                      ((μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r := by ring
                _ = ENNReal.ofReal t ^ (r - 1) * ((μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r := by
                    rw [htp]
                _ ≤ ENNReal.ofReal M ^ (r - 1) * U ^ r :=
                    mul_le_mul
                      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht.2) (sub_nonneg.mpr hr1))
                      (ENNReal.rpow_le_rpow
                        (ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) (by positivity))
                        hrpos.le)
                      zero_le zero_le
          _ = ENNReal.ofReal M ^ (r - 1) * U ^ r * volume (Ioc 0 M) := by rw [setLIntegral_const]
          _ = ENNReal.ofReal M ^ (r - 1) * U ^ r * ENNReal.ofReal M := by
              rw [Real.volume_Ioc, sub_zero]
      have hint : ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹ ≤ (ENNReal.ofReal M * U) ^ r := by
        calc ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹
            ≤ ∫⁻ t, (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹
                ∂((volume : Measure ℝ).restrict (Ioc 0 M) +
                  (volume : Measure ℝ).restrict (Ioi M)) := lintegral_mono' hmeas le_rfl
          _ = (∫⁻ t in Ioc 0 M,
                (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                  (ENNReal.ofReal t)⁻¹) +
              (∫⁻ t in Ioi M,
                (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                  (ENNReal.ofReal t)⁻¹) := by rw [lintegral_add_measure]
          _ ≤ ENNReal.ofReal M ^ (r - 1) * U ^ r * ENNReal.ofReal M + 0 := by
              rw [htail]; exact add_le_add hmain le_rfl
          _ = (ENNReal.ofReal M ^ (r - 1) * ENNReal.ofReal M) * U ^ r := by ring
          _ = ENNReal.ofReal M ^ r * U ^ r := by
              have hMpow : ENNReal.ofReal M ^ (r - 1) * ENNReal.ofReal M =
                  ENNReal.ofReal M ^ r := by
                conv_rhs => rw [show r = (r - 1) + 1 by ring]
                rw [ENNReal.rpow_add_of_nonneg (r - 1) 1 (sub_nonneg.mpr hr1) zero_le_one,
                  ENNReal.rpow_one]
              rw [hMpow]
          _ = (ENNReal.ofReal M * U) ^ r := (ENNReal.mul_rpow_of_nonneg _ _ hrpos.le).symm
      calc (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹) ^ (1 / r)
          ≤ ((ENNReal.ofReal M * U) ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow hint (by positivity)
        _ = ENNReal.ofReal M * U := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hrpos.ne', ENNReal.rpow_one]

private lemma eLorentzNorm_measure_add_le {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] (F : α → ℂ) (μ₁ μ₂ : Measure α),
        eLorentzNorm F p q (μ₁ + μ₂) ≤
          ENNReal.ofReal C * (eLorentzNorm F p q μ₁ + eLorentzNorm F p q μ₂) := by
  by_cases hqt : q = ⊤
  · subst hqt
    refine ⟨(2 : ℝ) ^ (1 / p), by positivity, ?_⟩
    intro α _ F μ₁ μ₂
    rw [eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp]
    refine iSup₂_le fun t ht => ?_
    have h1 : ENNReal.ofReal t * ((μ₁ + μ₂) {x : α | t < ‖F x‖}) ^ (1 / p) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
          (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) +
           ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) := by
      rw [Measure.add_apply]
      calc ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖} + μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)
          ≤ ENNReal.ofReal t *
              (ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
                ((μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) + (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p))) :=
            mul_le_mul le_rfl (ennreal_add_rpow_le _ _ (by positivity)) zero_le zero_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
              (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) +
               ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) := by ring
    refine h1.trans (mul_le_mul le_rfl (add_le_add ?_ ?_) zero_le zero_le)
    · exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
        ENNReal.ofReal s * (μ₁ {x : α | s < ‖F x‖}) ^ (1 / p)) t ht
    · exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
        ENNReal.ofReal s * (μ₂ {x : α | s < ‖F x‖}) ^ (1 / p)) t ht
  · set r := q.toReal
    have hrpos : 0 < r := ENNReal.toReal_pos hq hqt
    refine ⟨(2 : ℝ) ^ (1 / p + 1 + 1 / r), by positivity, ?_⟩
    intro α _ F μ₁ μ₂
    rw [eLorentzNorm_finite_eq _ hp hq hqt, eLorentzNorm_finite_eq _ hp hq hqt,
      eLorentzNorm_finite_eq _ hp hq hqt]
    set a : ℝ → ℝ≥0∞ := fun t =>
      (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r * (ENNReal.ofReal t)⁻¹
    set b : ℝ → ℝ≥0∞ := fun t =>
      (ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r * (ENNReal.ofReal t)⁻¹
    have ha_meas : Measurable a :=
      ((ENNReal.continuous_ofReal.measurable.mul
        ((eLorentzNorm_measurable_dist F μ₁).pow_const (1 / p))).pow_const r).mul
        ENNReal.continuous_ofReal.measurable.inv
    have hpt : ∀ t : ℝ,
        (ENNReal.ofReal t * ((μ₁ + μ₂) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
          (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) * (a t + b t) := by
      intro t
      rw [Measure.add_apply]
      have h1 : ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖} + μ₂ {x : α | t < ‖F x‖}) ^ (1 / p) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
            (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) +
             ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) := by
        calc ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖} + μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)
            ≤ ENNReal.ofReal t *
                (ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
                  ((μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) + (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p))) :=
              mul_le_mul le_rfl (ennreal_add_rpow_le _ _ (by positivity)) zero_le zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
                (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) +
                 ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) := by ring
      have h2 : (ENNReal.ofReal t *
            (μ₁ {x : α | t < ‖F x‖} + μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r ≤
          ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
            ((ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r +
             (ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r) := by
        calc (ENNReal.ofReal t *
              (μ₁ {x : α | t < ‖F x‖} + μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r
            ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
                (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) +
                 ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p))) ^ r :=
              ENNReal.rpow_le_rpow h1 hrpos.le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p) +
                 ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r :=
              ENNReal.mul_rpow_of_nonneg _ _ hrpos.le
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) ^ r *
                (ENNReal.ofReal ((2 : ℝ) ^ r) *
                  ((ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r +
                   (ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r)) :=
              mul_le_mul le_rfl (ennreal_add_rpow_le _ _ hrpos.le) zero_le zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
                ((ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r +
                 (ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r) := by
              rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hrpos.le,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
      calc (ENNReal.ofReal t *
            (μ₁ {x : α | t < ‖F x‖} + μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
              ((ENNReal.ofReal t * (μ₁ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r +
               (ENNReal.ofReal t * (μ₂ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r) *
              (ENNReal.ofReal t)⁻¹ :=
            mul_le_mul h2 le_rfl zero_le zero_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) * (a t + b t) := by
            simp only [a, b]; ring
    have hint : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * ((μ₁ + μ₂) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
          (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
          ((∫⁻ t in Ioi (0 : ℝ), a t) + (∫⁻ t in Ioi (0 : ℝ), b t)) := by
      calc ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * ((μ₁ + μ₂) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹
          ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) * (a t + b t) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
              ∫⁻ t in Ioi (0 : ℝ), (a t + b t) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
              ((∫⁻ t in Ioi (0 : ℝ), a t) + (∫⁻ t in Ioi (0 : ℝ), b t)) := by
            rw [lintegral_add_left ha_meas]
    calc (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * ((μ₁ + μ₂) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹) ^ (1 / r)
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) *
            ((∫⁻ t in Ioi (0 : ℝ), a t) + (∫⁻ t in Ioi (0 : ℝ), b t))) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) ^ (1 / r) *
            ((∫⁻ t in Ioi (0 : ℝ), a t) + (∫⁻ t in Ioi (0 : ℝ), b t)) ^ (1 / r) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (r / p + r)) ^ (1 / r) *
            (ENNReal.ofReal ((2 : ℝ) ^ (1 / r)) *
              ((∫⁻ t in Ioi (0 : ℝ), a t) ^ (1 / r) + (∫⁻ t in Ioi (0 : ℝ), b t) ^ (1 / r))) :=
          mul_le_mul le_rfl (ennreal_add_rpow_le _ _ (by positivity)) zero_le zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p + 1 + 1 / r)) *
            ((∫⁻ t in Ioi (0 : ℝ), a t) ^ (1 / r) + (∫⁻ t in Ioi (0 : ℝ), b t) ^ (1 / r)) := by
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hrne : r ≠ 0 := hrpos.ne'
          field_simp

private lemma eLorentzNorm_restrict_union_le {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] (F : α → ℂ) (μ : Measure α) (s t : Set α),
        eLorentzNorm F p q (μ.restrict (s ∪ t)) ≤
          ENNReal.ofReal C *
            (eLorentzNorm F p q (μ.restrict s) + eLorentzNorm F p q (μ.restrict t)) := by
  obtain ⟨C, hC, hadd⟩ := eLorentzNorm_measure_add_le hp hq
  refine ⟨C, hC, fun F μ s t => ?_⟩
  have hle : μ.restrict (s ∪ t) ≤ μ.restrict s + μ.restrict t := by
    refine Measure.le_iff.mpr fun u hu => ?_
    rw [Measure.add_apply, Measure.restrict_apply hu, Measure.restrict_apply hu,
      Measure.restrict_apply hu, inter_union_distrib_left]
    exact measure_union_le _ _
  exact (eLorentzNorm_measure_mono F p q hle).trans (hadd F (μ.restrict s) (μ.restrict t))

private lemma lintegral_Ioi_scale_inv {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ t in Ioi (0 : ℝ), h (c * t) * (ENNReal.ofReal t)⁻¹ =
      ∫⁻ s in Ioi (0 : ℝ), h s * (ENNReal.ofReal s)⁻¹ := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hcmul : Measurable (fun t : ℝ => c * t) :=
    (continuous_const.mul continuous_id).measurable
  have hmap : Measure.map (fun t : ℝ => c * t) μ₀ = ENNReal.ofReal c⁻¹ • μ₀ := by
    ext s hs
    rw [Measure.map_apply hcmul hs,
      Measure.restrict_apply (hcmul hs),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hset : (fun t : ℝ => c * t) ⁻¹' s ∩ Ioi (0 : ℝ) =
        (c • ·) ⁻¹' (s ∩ Ioi (0 : ℝ)) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, smul_eq_mul]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, mul_pos hc h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
      exact lt_of_mul_lt_mul_left (by simpa [mul_zero] using h2 : c * 0 < c * t) hc.le
    rw [hset, (volume : Measure ℝ).addHaar_preimage_smul hc.ne']
    simp [Module.finrank_self ℝ, abs_of_pos (inv_pos.mpr hc)]
  let g : ℝ → ℝ≥0∞ := fun s => h s * (ENNReal.ofReal s)⁻¹
  have hg : Measurable g := hh.mul ENNReal.continuous_ofReal.measurable.inv
  have h1 : ENNReal.ofReal c⁻¹ * ∫⁻ s, g s ∂μ₀ = ∫⁻ t, g (c * t) ∂μ₀ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hg hcmul]
  have h2 : ∫⁻ t, g (c * t) ∂μ₀ =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ t, h (c * t) * (ENNReal.ofReal t)⁻¹ ∂μ₀ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne')]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have hinv_eq : (ENNReal.ofReal (c * t))⁻¹ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal t)⁻¹ := by
      calc (ENNReal.ofReal (c * t))⁻¹
          = (ENNReal.ofReal (c * t))⁻¹ *
              (((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) *
               ((ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t)) := by
            rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top,
              mul_one, mul_one]
        _ = ((ENNReal.ofReal (c * t))⁻¹ * ENNReal.ofReal (c * t)) *
              ((ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal t)⁻¹) := by
            rw [ENNReal.ofReal_mul hc.le]; ring
        _ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal t)⁻¹ := by
            rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos hc ht0)).ne'
              ENNReal.ofReal_ne_top, one_mul]
    show h (c * t) * (ENNReal.ofReal (c * t))⁻¹ =
      (ENNReal.ofReal c)⁻¹ * (h (c * t) * (ENNReal.ofReal t)⁻¹)
    rw [hinv_eq]
    ring
  have h3 : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ s, g s ∂μ₀) =
      ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * ∫⁻ t, h (c * t) * (ENNReal.ofReal t)⁻¹ ∂μ₀) := by
    rw [h1, h2]
  have hcc1 : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hcc2 : ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹ = 1 := by
    rw [mul_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  rw [← mul_assoc, hcc1, one_mul, ← mul_assoc, hcc2, one_mul] at h3
  exact h3.symm

private lemma eLorentzNorm_const_mul {α : Type*} [MeasurableSpace α]
    (c : ℂ) (F : α → ℂ) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun x => c * F x) p q μ =
      ENNReal.ofReal ‖c‖ * eLorentzNorm F p q μ := by
  by_cases hc : c = 0
  · subst hc
    simp [eLorentzNorm_zero]
  · by_cases hq0 : q = 0
    · subst hq0
      unfold eLorentzNorm
      simp
    · by_cases hqt : q = ⊤
      · subst hqt
        exact eLorentzNorm_top_const_mul c F hp μ
      · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        set r := q.toReal
        have hrpos : 0 < r := ENNReal.toReal_pos hq0 hqt
        rw [eLorentzNorm_finite_eq _ hp hq0 hqt, eLorentzNorm_finite_eq _ hp hq0 hqt]
        set h : ℝ → ℝ≥0∞ := fun s =>
          (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r
        have hh_meas : Measurable h :=
          (ENNReal.continuous_ofReal.measurable.mul
            ((eLorentzNorm_measurable_dist F μ).pow_const (1 / p))).pow_const r
        have hint : ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖c * F x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹ =
            ENNReal.ofReal ‖c‖ ^ r * ∫⁻ s in Ioi (0 : ℝ), h s * (ENNReal.ofReal s)⁻¹ := by
          have hcongr : ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal t * (μ {x : α | t < ‖c * F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹ =
              ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal ‖c‖ ^ r * (h (‖c‖⁻¹ * t) * (ENNReal.ofReal t)⁻¹) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            have hset : {x : α | t < ‖c * F x‖} = {x : α | ‖c‖⁻¹ * t < ‖F x‖} := by
              ext x
              simp only [mem_setOf_eq, norm_mul]
              constructor
              · intro hx
                have := mul_lt_mul_of_pos_left hx (inv_pos.mpr hcpos)
                rwa [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] at this
              · intro hx
                have := mul_lt_mul_of_pos_left hx hcpos
                rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
            have ht_eq : ENNReal.ofReal t = ENNReal.ofReal ‖c‖ * ENNReal.ofReal (‖c‖⁻¹ * t) := by
              rw [← ENNReal.ofReal_mul hcpos.le, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
            rw [hset, ht_eq, mul_assoc, ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ‖c‖) _ hrpos.le]
            simp only [h]
            ring
          rw [hcongr,
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hrpos.le ENNReal.ofReal_ne_top),
            lintegral_Ioi_scale_inv (inv_pos.mpr hcpos) hh_meas]
        change (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖c * F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹) ^ (1 / r) =
          ENNReal.ofReal ‖c‖ * (∫⁻ s in Ioi (0 : ℝ), h s * (ENNReal.ofReal s)⁻¹) ^ (1 / r)
        rw [hint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hrpos.ne', ENNReal.rpow_one]

private lemma eLorentzNorm_add_le {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {α : Type*} [MeasurableSpace α] (F G : α → ℂ) (μ : Measure α),
        eLorentzNorm (fun x => F x + G x) p q μ ≤
          ENNReal.ofReal C * (eLorentzNorm F p q μ + eLorentzNorm G p q μ) := by
  by_cases hqt : q = ⊤
  · subst hqt
    refine ⟨(2 : ℝ) ^ (1 + 1 / p),
      Real.one_le_rpow (by norm_num) (by positivity),
      fun F G μ => eLorentzNorm_top_add_le F G hp μ⟩
  · set r := q.toReal
    have hrpos : 0 < r := ENNReal.toReal_pos hq hqt
    refine ⟨(2 : ℝ) ^ (2 + 1 / p + 1 / r),
      Real.one_le_rpow (by norm_num) (by positivity), ?_⟩
    intro α _ F G μ
    rw [eLorentzNorm_finite_eq _ hp hq hqt, eLorentzNorm_finite_eq _ hp hq hqt,
      eLorentzNorm_finite_eq _ hp hq hqt]
    set hF : ℝ → ℝ≥0∞ := fun s =>
      (ENNReal.ofReal s * (μ {x : α | s < ‖F x‖}) ^ (1 / p)) ^ r
    set hG : ℝ → ℝ≥0∞ := fun s =>
      (ENNReal.ofReal s * (μ {x : α | s < ‖G x‖}) ^ (1 / p)) ^ r
    have hhF : Measurable hF :=
      (ENNReal.continuous_ofReal.measurable.mul
        ((eLorentzNorm_measurable_dist F μ).pow_const (1 / p))).pow_const r
    have hhG : Measurable hG :=
      (ENNReal.continuous_ofReal.measurable.mul
        ((eLorentzNorm_measurable_dist G μ).pow_const (1 / p))).pow_const r
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r *
          (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
          (hF ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹ +
           hG ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹) := by
      intro t _
      have hsub : {x : α | t < ‖F x + G x‖} ⊆
          {x : α | (1 / 2 : ℝ) * t < ‖F x‖} ∪ {x : α | (1 / 2 : ℝ) * t < ‖G x‖} := by
        intro x hx
        simp only [mem_setOf_eq, mem_union] at hx ⊢
        by_contra h
        push_neg at h
        have htri := norm_add_le (F x) (G x)
        linarith
      have hmeas : μ {x : α | t < ‖F x + G x‖} ≤
          μ {x : α | (1 / 2 : ℝ) * t < ‖F x‖} + μ {x : α | (1 / 2 : ℝ) * t < ‖G x‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have h2t : ENNReal.ofReal t = ENNReal.ofReal 2 * ENNReal.ofReal ((1 / 2 : ℝ) * t) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hconst1 : ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) =
          ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have h1 : ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
            (ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖F x‖}) ^ (1 / p) +
             ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖G x‖}) ^ (1 / p)) := by
        calc ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)
            ≤ ENNReal.ofReal t *
                (ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) *
                  ((μ {x : α | (1 / 2 : ℝ) * t < ‖F x‖}) ^ (1 / p) +
                   (μ {x : α | (1 / 2 : ℝ) * t < ‖G x‖}) ^ (1 / p))) :=
              mul_le_mul le_rfl
                ((ENNReal.rpow_le_rpow hmeas (by positivity)).trans
                  (ennreal_add_rpow_le _ _ (by positivity))) zero_le zero_le
          _ = (ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ) ^ (1 / p))) *
                (ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖F x‖}) ^ (1 / p) +
                 ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖G x‖}) ^ (1 / p)) := by
              rw [h2t]; ring
          _ = _ := by rw [hconst1]
      have h2 : (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
            (hF ((1 / 2 : ℝ) * t) + hG ((1 / 2 : ℝ) * t)) := by
        calc (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r
            ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) *
                (ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖F x‖}) ^ (1 / p) +
                 ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖G x‖}) ^ (1 / p))) ^ r :=
              ENNReal.rpow_le_rpow h1 hrpos.le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) ^ r *
                (ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖F x‖}) ^ (1 / p) +
                 ENNReal.ofReal ((1 / 2 : ℝ) * t) * (μ {x : α | (1 / 2 : ℝ) * t < ‖G x‖}) ^ (1 / p)) ^ r :=
              ENNReal.mul_rpow_of_nonneg _ _ hrpos.le
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 1 / p)) ^ r *
                (ENNReal.ofReal ((2 : ℝ) ^ r) * (hF ((1 / 2 : ℝ) * t) + hG ((1 / 2 : ℝ) * t))) :=
              mul_le_mul le_rfl (ennreal_add_rpow_le _ _ hrpos.le) zero_le zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
                (hF ((1 / 2 : ℝ) * t) + hG ((1 / 2 : ℝ) * t)) := by
              rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hrpos.le,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
      calc (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
              (hF ((1 / 2 : ℝ) * t) + hG ((1 / 2 : ℝ) * t)) * (ENNReal.ofReal t)⁻¹ :=
            mul_le_mul h2 le_rfl zero_le zero_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
              (hF ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹ +
               hG ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹) := by ring
    have hmeas_F : Measurable (fun t : ℝ => hF ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹) :=
      (hhF.comp (continuous_const.mul continuous_id).measurable).mul
        ENNReal.continuous_ofReal.measurable.inv
    have hint : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r *
          (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
          ((∫⁻ s in Ioi (0 : ℝ), hF s * (ENNReal.ofReal s)⁻¹) +
           (∫⁻ s in Ioi (0 : ℝ), hG s * (ENNReal.ofReal s)⁻¹)) := by
      calc ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
                (hF ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹ +
                 hG ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
              ∫⁻ t in Ioi (0 : ℝ),
                (hF ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹ +
                 hG ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
              ((∫⁻ t in Ioi (0 : ℝ), hF ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹) +
               (∫⁻ t in Ioi (0 : ℝ), hG ((1 / 2 : ℝ) * t) * (ENNReal.ofReal t)⁻¹)) := by
            rw [lintegral_add_left hmeas_F]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
              ((∫⁻ s in Ioi (0 : ℝ), hF s * (ENNReal.ofReal s)⁻¹) +
               (∫⁻ s in Ioi (0 : ℝ), hG s * (ENNReal.ofReal s)⁻¹)) := by
            rw [lintegral_Ioi_scale_inv (by norm_num : (0 : ℝ) < 1 / 2) hhF,
              lintegral_Ioi_scale_inv (by norm_num : (0 : ℝ) < 1 / 2) hhG]
    calc (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x + G x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹) ^ (1 / r)
        ≤ (ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) *
            ((∫⁻ s in Ioi (0 : ℝ), hF s * (ENNReal.ofReal s)⁻¹) +
             (∫⁻ s in Ioi (0 : ℝ), hG s * (ENNReal.ofReal s)⁻¹))) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) ^ (1 / r) *
            ((∫⁻ s in Ioi (0 : ℝ), hF s * (ENNReal.ofReal s)⁻¹) +
             (∫⁻ s in Ioi (0 : ℝ), hG s * (ENNReal.ofReal s)⁻¹)) ^ (1 / r) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * r + r / p)) ^ (1 / r) *
            (ENNReal.ofReal ((2 : ℝ) ^ (1 / r)) *
              ((∫⁻ s in Ioi (0 : ℝ), hF s * (ENNReal.ofReal s)⁻¹) ^ (1 / r) +
               (∫⁻ s in Ioi (0 : ℝ), hG s * (ENNReal.ofReal s)⁻¹) ^ (1 / r))) :=
          mul_le_mul le_rfl (ennreal_add_rpow_le _ _ (by positivity)) zero_le zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 + 1 / p + 1 / r)) *
            ((∫⁻ s in Ioi (0 : ℝ), hF s * (ENNReal.ofReal s)⁻¹) ^ (1 / r) +
             (∫⁻ s in Ioi (0 : ℝ), hG s * (ENNReal.ofReal s)⁻¹) ^ (1 / r)) := by
          rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hrne : r ≠ 0 := hrpos.ne'
          have hpne : p ≠ 0 := hp.ne'
          field_simp <;> ring

private lemma eLorentzNorm_finset_sum_le {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (F : ι → α → ℂ) (μ : Measure α),
        eLorentzNorm (fun x => ∑ i ∈ s, F i x) p q μ ≤
          ENNReal.ofReal (C ^ s.card) * ∑ i ∈ s, eLorentzNorm (F i) p q μ := by
  obtain ⟨C, hC1, hadd⟩ := eLorentzNorm_add_le hp hq
  refine ⟨C, hC1, ?_⟩
  intro α ι _ s F μ
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [eLorentzNorm_zero]
  | insert a s ha ih =>
    have hcard : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hcard, Finset.sum_insert ha]
    have hstep : eLorentzNorm (fun x => ∑ i ∈ insert a s, F i x) p q μ =
        eLorentzNorm (fun x => F a x + ∑ i ∈ s, F i x) p q μ := by
      congr 1; ext x; exact Finset.sum_insert ha
    rw [hstep]
    have hC0 : 0 ≤ C := by linarith
    have h1le : (1 : ℝ) ≤ C ^ s.card := one_le_pow₀ hC1
    calc eLorentzNorm (fun x => F a x + ∑ i ∈ s, F i x) p q μ
        ≤ ENNReal.ofReal C *
            (eLorentzNorm (F a) p q μ + eLorentzNorm (fun x => ∑ i ∈ s, F i x) p q μ) :=
          hadd _ _ _
      _ ≤ ENNReal.ofReal C *
            (ENNReal.ofReal (C ^ s.card) * eLorentzNorm (F a) p q μ +
             ENNReal.ofReal (C ^ s.card) * ∑ i ∈ s, eLorentzNorm (F i) p q μ) := by
          refine mul_le_mul le_rfl (add_le_add ?_ ih) zero_le zero_le
          calc eLorentzNorm (F a) p q μ
              = ENNReal.ofReal 1 * eLorentzNorm (F a) p q μ := by simp
            _ ≤ ENNReal.ofReal (C ^ s.card) * eLorentzNorm (F a) p q μ :=
                mul_le_mul (ENNReal.ofReal_le_ofReal h1le) le_rfl zero_le zero_le
      _ = ENNReal.ofReal (C ^ (s.card + 1)) *
            (eLorentzNorm (F a) p q μ + ∑ i ∈ s, eLorentzNorm (F i) p q μ) := by
          rw [pow_succ', ENNReal.ofReal_mul hC0]; ring

private lemma eLorentzNorm_comp_sub_right {d : ℕ} (F : Space d → ℂ) (a : Space d)
    (p : ℝ) (q : ℝ≥0∞) :
    eLorentzNorm (fun x : Space d => F (x - a)) p q volume = eLorentzNorm F p q volume := by
  refine eLorentzNorm_comp_preimage F (fun x : Space d => x - a) p q volume volume fun s => ?_
  have hpre : (fun x : Space d => x - a) ⁻¹' s = (fun x : Space d => x + (-a)) ⁻¹' s := by
    ext x; simp [sub_eq_add_neg]
  rw [hpre]
  exact measure_preimage_add_right volume (-a) s

private lemma eLorentzNorm_comp_smul {d : ℕ} (F : Space d → ℂ) {t : ℝ} (ht : 0 < t)
    {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) :
    eLorentzNorm (fun x : Space d => F (t • x)) p q volume =
      ENNReal.ofReal (t ^ (-(d : ℝ) / p)) * eLorentzNorm F p q volume := by
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hpre : ∀ s : Set (Space d),
      (volume : Measure (Space d)) ((t • ·) ⁻¹' s) =
        (ENNReal.ofReal ((t ^ d)⁻¹) • (volume : Measure (Space d))) s := by
    intro s
    rw [(volume : Measure (Space d)).addHaar_preimage_smul ht.ne', hdim,
      abs_of_pos (inv_pos.mpr (pow_pos ht d)), Measure.smul_apply, smul_eq_mul]
  rw [eLorentzNorm_comp_preimage F (t • ·) p q volume _ hpre,
    eLorentzNorm_smul_measure F hp q volume ENNReal.ofReal_ne_top]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast t d, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
  congr 1
  ring

private lemma ennreal_iSup_rpow_le (a : ℕ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ n : ℕ, a n) ^ r ≤ ⨆ n : ℕ, (a n) ^ r := by
  set S : ℝ≥0∞ := ⨆ n : ℕ, (a n) ^ r
  have h1 : ⨆ n : ℕ, a n ≤ S ^ (1 / r) := by
    refine iSup_le fun n => ?_
    calc a n = ((a n) ^ r) ^ (1 / r) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      _ ≤ S ^ (1 / r) := ENNReal.rpow_le_rpow (le_iSup (fun k => (a k) ^ r) n) (by positivity)
  calc (⨆ n : ℕ, a n) ^ r ≤ (S ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow h1 hr.le
    _ = S := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

private lemma eLorentzNorm_iSup_withDensity {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) (hF : Measurable F) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞)
    (μ : Measure α) (w : ℕ → α → ℝ≥0∞) (hw_meas : ∀ n, Measurable (w n))
    (hw_mono : Monotone w) :
    eLorentzNorm F p q (μ.withDensity (fun x => ⨆ n : ℕ, w n x)) =
      ⨆ n : ℕ, eLorentzNorm F p q (μ.withDensity (w n)) := by
  have hle_m : ∀ n : ℕ, μ.withDensity (w n) ≤ μ.withDensity (fun x => ⨆ k : ℕ, w k x) := by
    intro n
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact lintegral_mono fun x => le_iSup (fun k => w k x) n
  refine le_antisymm ?_ (iSup_le fun n => eLorentzNorm_measure_mono F p q (hle_m n))
  by_cases hq0 : q = 0
  · subst hq0; unfold eLorentzNorm; simp
  · have hdist : ∀ t : ℝ,
        (μ.withDensity (fun x => ⨆ n : ℕ, w n x)) {x : α | t < ‖F x‖} =
          ⨆ n : ℕ, (μ.withDensity (w n)) {x : α | t < ‖F x‖} := by
      intro t
      have hs : MeasurableSet {x : α | t < ‖F x‖} := measurableSet_lt measurable_const hF.norm
      rw [withDensity_apply _ hs, lintegral_iSup hw_meas hw_mono]
      refine iSup_congr fun n => ?_
      rw [withDensity_apply _ hs]
    by_cases hqt : q = ⊤
    · subst hqt
      rw [eLorentzNorm_top_eq _ hp]
      refine iSup₂_le fun t ht => ?_
      rw [hdist t]
      calc ENNReal.ofReal t * (⨆ n : ℕ, (μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p)
          ≤ ENNReal.ofReal t *
              ⨆ n : ℕ, ((μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p) :=
            mul_le_mul le_rfl (ennreal_iSup_rpow_le _ (by positivity)) zero_le zero_le
        _ = ⨆ n : ℕ, ENNReal.ofReal t *
              ((μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p) := by
            rw [ENNReal.mul_iSup]
        _ ≤ ⨆ n : ℕ, eLorentzNorm F p ⊤ (μ.withDensity (w n)) :=
            iSup_mono fun n => le_eLorentzNorm_top F hp _ ht
    · set r := q.toReal
      have hrpos : 0 < r := ENNReal.toReal_pos hq0 hqt
      rw [eLorentzNorm_finite_eq _ hp hq0 hqt]
      set g : ℕ → ℝ → ℝ≥0∞ := fun n t =>
        (ENNReal.ofReal t * ((μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
          (ENNReal.ofReal t)⁻¹
      have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
        ((ENNReal.continuous_ofReal.measurable.mul
          ((eLorentzNorm_measurable_dist F _).pow_const (1 / p))).pow_const r).mul
          ENNReal.continuous_ofReal.measurable.inv
      have hg_mono : Monotone g := by
        intro m n hmn t
        have hμmn : μ.withDensity (w m) ≤ μ.withDensity (w n) :=
          Measure.le_iff.mpr fun s hs => by
            rw [withDensity_apply _ hs, withDensity_apply _ hs]
            exact lintegral_mono fun x => hw_mono hmn x
        exact mul_le_mul
          (ENNReal.rpow_le_rpow
            (mul_le_mul le_rfl (ENNReal.rpow_le_rpow (hμmn _) (by positivity)) zero_le zero_le)
            hrpos.le)
          le_rfl zero_le zero_le
      have hpt : ∀ t : ℝ,
          (ENNReal.ofReal t *
            ((μ.withDensity (fun x => ⨆ n : ℕ, w n x)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹ ≤ ⨆ n : ℕ, g n t := by
        intro t
        rw [hdist t]
        calc (ENNReal.ofReal t *
              (⨆ n : ℕ, (μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹
            ≤ (ENNReal.ofReal t *
                ⨆ n : ℕ, ((μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹ :=
              mul_le_mul
                (ENNReal.rpow_le_rpow
                  (mul_le_mul le_rfl (ennreal_iSup_rpow_le _ (by positivity)) zero_le zero_le)
                  hrpos.le)
                le_rfl zero_le zero_le
          _ = (⨆ n : ℕ, ENNReal.ofReal t *
                ((μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹ := by
              rw [ENNReal.mul_iSup]
          _ ≤ (⨆ n : ℕ, (ENNReal.ofReal t *
                ((μ.withDensity (w n)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r) *
                (ENNReal.ofReal t)⁻¹ :=
              mul_le_mul (ennreal_iSup_rpow_le _ hrpos) le_rfl zero_le zero_le
          _ = ⨆ n : ℕ, g n t := by
              rw [mul_comm, ENNReal.mul_iSup]
              refine iSup_congr fun n => ?_
              simp only [g, mul_comm]
      have hint : ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t *
            ((μ.withDensity (fun x => ⨆ n : ℕ, w n x)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
            (ENNReal.ofReal t)⁻¹ ≤ ⨆ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), g n t := by
        calc ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal t *
                ((μ.withDensity (fun x => ⨆ n : ℕ, w n x)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
                (ENNReal.ofReal t)⁻¹
            ≤ ∫⁻ t in Ioi (0 : ℝ), ⨆ n : ℕ, g n t := lintegral_mono hpt
          _ = ⨆ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), g n t := lintegral_iSup hg_meas hg_mono
      calc (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t *
              ((μ.withDensity (fun x => ⨆ n : ℕ, w n x)) {x : α | t < ‖F x‖}) ^ (1 / p)) ^ r *
              (ENNReal.ofReal t)⁻¹) ^ (1 / r)
          ≤ (⨆ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), g n t) ^ (1 / r) :=
            ENNReal.rpow_le_rpow hint (by positivity)
        _ ≤ ⨆ n : ℕ, (∫⁻ t in Ioi (0 : ℝ), g n t) ^ (1 / r) :=
            ennreal_iSup_rpow_le _ (by positivity)
        _ = ⨆ n : ℕ, eLorentzNorm F p q (μ.withDensity (w n)) :=
            iSup_congr fun n => (eLorentzNorm_finite_eq _ hp hq0 hqt _).symm

/-! ### Fourier Transform & Radial Multiplier Basics -/

private lemma fourierTransform_eq_fourier {d : ℕ} (f : Space d → ℂ) (ξ : Space d) :
    fourierTransform f ξ = 𝓕 f ξ := by
  simp only [fourierTransform, Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 1
  congr 1
  push_cast
  ring

private lemma invFourierTransform_eq_fourierInv {d : ℕ} (g : Space d → ℂ) (x : Space d) :
    invFourierTransform g x = 𝓕⁻ g x := by
  simp only [invFourierTransform, Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply,
    ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, real_inner_comm]
  congr 1
  congr 1
  push_cast
  ring

private lemma continuous_invFourierTransform {d : ℕ} {g : Space d → ℂ}
    (hg1 : Integrable g volume) : Continuous (invFourierTransform g) := by
  have heq : invFourierTransform g = 𝓕⁻ g := funext (invFourierTransform_eq_fourierInv g)
  rw [heq]
  have hcont_bilin : Continuous (fun p : Space d × Space d => ((-innerₗ (Space d)) p.1) p.2) := by
    change Continuous (fun p : Space d × Space d => -(inner ℝ p.1 p.2))
    exact continuous_inner.neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hcont_bilin hg1

private lemma radialMultiplierOp_integrable {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (f : 𝓢(Space d, ℂ)) (x : Space d) :
    Integrable (fun ξ : Space d => m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) volume := by
  have hfhat : (fun ξ : Space d => m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) =
      fun ξ => m₀ ‖ξ‖ * (𝓕 f) ξ * ePhase (inner ℝ x ξ) := by
    ext ξ; rw [fourierTransform_eq_fourier]; rfl
  rw [hfhat]
  have hmeas : AEStronglyMeasurable
      (fun ξ : Space d => m₀ ‖ξ‖ * (𝓕 f) ξ * ePhase (inner ℝ x ξ)) volume := by
    have hm1 : Measurable (fun ξ : Space d => m₀ ‖ξ‖) := hm_meas.comp continuous_norm.measurable
    have hm2 : Continuous (fun ξ : Space d => (𝓕 f) ξ) := (𝓕 f).continuous
    have hm3 : Continuous (fun ξ : Space d => ePhase (inner ℝ x ξ)) := by unfold ePhase; fun_prop
    exact (hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).mul hm3.aestronglyMeasurable
  refine ((𝓕 f).integrable (μ := volume)).norm.const_mul (max M 0) |>.mono' hmeas ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [norm_mul, norm_mul, norm_ePhase, mul_one]
  exact mul_le_mul_of_nonneg_right (le_trans (hm_bdd ‖ξ‖) (le_max_left _ _)) (norm_nonneg _)

private lemma radialMultiplierOp_continuous {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (f : 𝓢(Space d, ℂ)) : Continuous (radialMultiplierOp m₀ f) := by
  refine continuous_invFourierTransform ?_
  have hfhat : (fun ξ : Space d => m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) =
      fun ξ => m₀ ‖ξ‖ * (𝓕 f) ξ := by
    ext ξ; rw [fourierTransform_eq_fourier]; rfl
  rw [hfhat]
  refine ((𝓕 f).integrable (μ := volume)).norm.const_mul (max M 0) |>.mono'
    ((hm_meas.comp continuous_norm.measurable).aestronglyMeasurable.mul
      (𝓕 f).continuous.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (hm_bdd ‖ξ‖) (le_max_left _ _)) (norm_nonneg _)

private lemma radialMultiplierOp_add {d : ℕ} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (f₁ f₂ : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (f₁ + f₂) x =
      radialMultiplierOp m₀ f₁ x + radialMultiplierOp m₀ f₂ x := by
  have hadd_f : ∀ ξ : Space d, fourierTransform (fun y => (f₁ + f₂) y) ξ =
      fourierTransform (fun y => f₁ y) ξ + fourierTransform (fun y => f₂ y) ξ := by
    intro ξ
    rw [fourierTransform_eq_fourier, fourierTransform_eq_fourier, fourierTransform_eq_fourier]
    change (𝓕 (f₁ + f₂)) ξ = (𝓕 f₁) ξ + (𝓕 f₂) ξ
    rw [FourierAdd.fourier_add]; rfl
  simp only [radialMultiplierOp, invFourierTransform]
  rw [← integral_add (radialMultiplierOp_integrable m₀ hm_meas M hm_bdd f₁ x)
      (radialMultiplierOp_integrable m₀ hm_meas M hm_bdd f₂ x)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hadd_f ξ]
  ring

private lemma radialMultiplierOp_smul {d : ℕ} (m₀ : ℝ → ℂ)
    (c : ℂ) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (c • f) x = c * radialMultiplierOp m₀ f x := by
  have hsmul_f : ∀ ξ : Space d, fourierTransform (fun y => (c • f) y) ξ =
      c * fourierTransform (fun y => f y) ξ := by
    intro ξ
    rw [fourierTransform_eq_fourier, fourierTransform_eq_fourier]
    change (𝓕 (c • f)) ξ = c * (𝓕 f) ξ
    rw [FourierSMul.fourier_smul]; rfl
  simp only [radialMultiplierOp, invFourierTransform]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hsmul_f ξ]
  ring

private lemma radialMultiplierOp_sum {d : ℕ} {ι : Type*} (m₀ : ℝ → ℂ)
    (hm_meas : Measurable m₀) (M : ℝ) (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (s : Finset ι) (F : ι → 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (∑ i ∈ s, F i) x = ∑ i ∈ s, radialMultiplierOp m₀ (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [radialMultiplierOp, invFourierTransform, fourierTransform]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, radialMultiplierOp_add m₀ hm_meas M hm_bdd, ih, Finset.sum_insert ha]

private lemma radialMultiplierOp_translate {d : ℕ} (m₀ : ℝ → ℂ)
    (a : Space d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierOp m₀ (SchwartzMap.compSubConstCLM ℂ a f) x =
      radialMultiplierOp m₀ f (x - a) := by
  have hft : ∀ ξ : Space d,
      fourierTransform (fun y => (SchwartzMap.compSubConstCLM ℂ a f) y) ξ =
        ePhase (-inner ℝ a ξ) * fourierTransform (fun y => f y) ξ := by
    intro ξ
    simp only [fourierTransform, SchwartzMap.compSubConstCLM_apply]
    have hch := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : Space d => f y * ePhase (-inner ℝ (y + a) ξ)) a
    have heq : (fun y : Space d => f (y - a) * ePhase (-inner ℝ y ξ)) =
        fun y => f (y - a) * ePhase (-inner ℝ ((y - a) + a) ξ) := by
      ext y; simp
    rw [heq]
    have hch' : (∫ y : Space d, f (y - a) * ePhase (-inner ℝ (y - a + a) ξ)) =
        ∫ y : Space d, f y * ePhase (-inner ℝ (y + a) ξ) := hch
    rw [hch', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [inner_add_left, neg_add, ePhase_add]
    ring
  simp only [radialMultiplierOp, invFourierTransform]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hft ξ, inner_sub_left, sub_eq_add_neg, ePhase_add]
  ring

/-! ### Lorentz Schur Test, Geometric Series, Bernstein Bound, and Geometry Helpers -/

private lemma real_young_rpow_le {x y α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    x ^ α * y ^ β ≤ α * x + β * y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Real.zero_rpow hα.ne', zero_mul]; positivity
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · rw [Real.zero_rpow hβ.ne', mul_zero]; positivity
    · set a := Real.log x
      set b := Real.log y
      set c := α * a + β * b
      have h1 : a - c + 1 ≤ Real.exp (a - c) := Real.add_one_le_exp (a - c)
      have h2 : b - c + 1 ≤ Real.exp (b - c) := Real.add_one_le_exp (b - c)
      have h3 : (1 : ℝ) ≤ α * Real.exp (a - c) + β * Real.exp (b - c) := by
        have hlin : α * (a - c + 1) + β * (b - c + 1) = 1 := by
          have hcdef : α * a + β * b = c := rfl
          calc α * (a - c + 1) + β * (b - c + 1)
              = (α * a + β * b) + (α + β) * (1 - c) := by ring
            _ = c + 1 * (1 - c) := by rw [hcdef, hαβ]
            _ = 1 := by ring
        linarith [mul_le_mul_of_nonneg_left h1 hα.le, mul_le_mul_of_nonneg_left h2 hβ.le]
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos c).le
      rw [mul_one, mul_add] at h4
      have he1 : Real.exp c * (α * Real.exp (a - c)) = α * x := by
        rw [show Real.exp c * (α * Real.exp (a - c)) = α * (Real.exp c * Real.exp (a - c)) by ring,
          ← Real.exp_add, add_sub_cancel, Real.exp_log hxpos]
      have he2 : Real.exp c * (β * Real.exp (b - c)) = β * y := by
        rw [show Real.exp c * (β * Real.exp (b - c)) = β * (Real.exp c * Real.exp (b - c)) by ring,
          ← Real.exp_add, add_sub_cancel, Real.exp_log hypos]
      have hec : Real.exp c = x ^ α * y ^ β := by
        rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hypos, ← Real.exp_add]
        congr 1; simp only [c, a, b]; ring
      linarith

private lemma ennreal_young_le (a : ℝ≥0∞) {c r : ℝ} (hc : 0 < c) (hr : 1 < r) :
    a ≤ ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * a ^ r +
      ENNReal.ofReal ((1 - 1 / r) * c) := by
  by_cases hat : a = ⊤
  · subst hat
    rw [ENNReal.top_rpow_of_pos (by linarith : (0 : ℝ) < r),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]
  · have hα : 0 < 1 / r := by positivity
    have hβ : 0 < 1 - 1 / r := by
      rw [sub_pos, div_lt_one (by linarith)]; exact hr
    have hαβ : 1 / r + (1 - 1 / r) = 1 := by ring
    set x := a.toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    have hreal : x ≤ (1 / r) * c ^ (1 - r) * x ^ r + (1 - 1 / r) * c := by
      have hy := real_young_rpow_le (x := (x / c) ^ r) (y := 1) (by positivity) zero_le_one
        hα hβ hαβ
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by linarith : r ≠ 0), Real.rpow_one] at hy
      have hmul := mul_le_mul_of_nonneg_right hy hc.le
      rw [div_mul_cancel₀ _ hc.ne', add_mul, Real.div_rpow hx hc.le] at hmul
      have hcr : (1 / r) * (x ^ r / c ^ r) * c = (1 / r) * c ^ (1 - r) * x ^ r := by
        have hc1 : c ^ (1 - r) = c / c ^ r := by
          rw [Real.rpow_sub hc, Real.rpow_one]
        rw [hc1]; ring
      linarith
    have ha_eq : a = ENNReal.ofReal x := (ENNReal.ofReal_toReal hat).symm
    rw [ha_eq]
    calc ENNReal.ofReal x
        ≤ ENNReal.ofReal ((1 / r) * c ^ (1 - r) * x ^ r + (1 - 1 / r) * c) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * (ENNReal.ofReal x) ^ r +
          ENNReal.ofReal ((1 - 1 / r) * c) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg hx (by linarith)]

private lemma lintegral_mul_rpow_le_of_weight {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {w h : α → ℝ≥0∞} (hw : Measurable w) (hh : Measurable h)
    (hW : ∫⁻ x, w x ∂μ ≠ ⊤) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, w x * h x ∂μ) ^ r ≤
      (∫⁻ x, w x ∂μ) ^ (r - 1) * ∫⁻ x, w x * (h x) ^ r ∂μ := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp
  · set I := ∫⁻ x, w x * (h x) ^ r ∂μ
    set W := ∫⁻ x, w x ∂μ
    by_cases hW0 : W = 0
    · have hw0 : w =ᵐ[μ] 0 := (lintegral_eq_zero_iff hw).mp hW0
      have hwh0 : (fun x => w x * h x) =ᵐ[μ] (fun _ => 0) := hw0.mono fun x hx => by simp [hx]
      rw [lintegral_congr_ae hwh0, lintegral_zero, ENNReal.zero_rpow_of_pos (by linarith)]
      exact zero_le
    · by_cases hIt : I = ⊤
      · have hWpow : W ^ (r - 1) ≠ 0 := by
          intro h0
          have : W = 0 := by
            rw [← ENNReal.rpow_one W, ← mul_one_div_cancel (sub_pos.mpr hr1).ne',
              ENNReal.rpow_mul, h0, ENNReal.zero_rpow_of_pos (by positivity)]
          exact hW0 this
        rw [hIt, ENNReal.mul_top hWpow]
        exact le_top
      · have hbound : ∀ c : ℝ, 0 < c →
            ∫⁻ x, w x * h x ∂μ ≤
              ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * I +
                ENNReal.ofReal ((1 - 1 / r) * c) * W := by
          intro c hc
          calc ∫⁻ x, w x * h x ∂μ
              ≤ ∫⁻ x, (ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * (w x * (h x) ^ r) +
                  ENNReal.ofReal ((1 - 1 / r) * c) * w x) ∂μ := by
                refine lintegral_mono fun x => ?_
                have h1 : w x * h x ≤
                    w x * (ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * (h x) ^ r +
                      ENNReal.ofReal ((1 - 1 / r) * c)) :=
                  mul_le_mul (le_refl (w x)) (ennreal_young_le (h x) hc hr1) zero_le zero_le
                exact h1.trans_eq (by ring)
            _ = (∫⁻ x, ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * (w x * (h x) ^ r) ∂μ) +
                  ∫⁻ x, ENNReal.ofReal ((1 - 1 / r) * c) * w x ∂μ :=
                lintegral_add_left (measurable_const.mul (hw.mul (hh.pow_const r))) _
            _ = ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * I +
                  ENNReal.ofReal ((1 - 1 / r) * c) * W := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        by_cases hI0 : I = 0
        · have hzero : ∫⁻ x, w x * h x ∂μ = 0 := by
            refine le_antisymm ?_ zero_le
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
            rw [zero_add]
            have hWpos : 0 < W.toReal := ENNReal.toReal_pos hW0 hW
            have hβ : 0 < 1 - 1 / r := by rw [sub_pos, div_lt_one (by linarith)]; exact hr1
            set c := (ε : ℝ) / ((1 - 1 / r) * W.toReal)
            have hc : 0 < c := div_pos (NNReal.coe_pos.mpr hε) (mul_pos hβ hWpos)
            have hb := hbound c hc
            rw [hI0, mul_zero, zero_add] at hb
            refine hb.trans ?_
            rw [← ENNReal.ofReal_toReal hW, ← ENNReal.ofReal_mul (by positivity)]
            have hcalc : (1 - 1 / r) * c * W.toReal = (ε : ℝ) := by
              have hne : (1 - 1 / r) * W.toReal ≠ 0 := (mul_pos hβ hWpos).ne'
              calc (1 - 1 / r) * c * W.toReal
                  = (ε : ℝ) / ((1 - 1 / r) * W.toReal) * ((1 - 1 / r) * W.toReal) := by
                    simp only [c]; ring
                _ = (ε : ℝ) := div_mul_cancel₀ _ hne
            rw [hcalc, ENNReal.ofReal_coe_nnreal]
          rw [hzero, ENNReal.zero_rpow_of_pos (by linarith)]
          exact zero_le
        · have hIpos : 0 < I.toReal := ENNReal.toReal_pos hI0 hIt
          have hWpos : 0 < W.toReal := ENNReal.toReal_pos hW0 hW
          set c := (I.toReal / W.toReal) ^ (1 / r)
          have hc : 0 < c := by positivity
          have hrne : r ≠ 0 := by linarith
          have h1 : (1 / r) * c ^ (1 - r) * I.toReal + (1 - 1 / r) * c * W.toReal =
              W.toReal ^ (1 - 1 / r) * I.toReal ^ (1 / r) := by
            have hc1 : c ^ (1 - r) * I.toReal = c * W.toReal := by
              have hpow : c ^ (1 - r) = (I.toReal / W.toReal) ^ (1 / r - 1) := by
                simp only [c, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ I.toReal / W.toReal)]
                congr 1; field_simp
              rw [hpow, Real.rpow_sub (div_pos hIpos hWpos), Real.rpow_one]
              change (c / (I.toReal / W.toReal)) * I.toReal = c * W.toReal
              have hI0' : I.toReal ≠ 0 := hIpos.ne'
              have hW0' : W.toReal ≠ 0 := hWpos.ne'
              field_simp
            have hcW : c * W.toReal = W.toReal ^ (1 - 1 / r) * I.toReal ^ (1 / r) := by
              simp only [c, Real.div_rpow hIpos.le hWpos.le, Real.rpow_sub hWpos, Real.rpow_one]
              have hW0' : W.toReal ^ (1 / r) ≠ 0 := by positivity
              field_simp
            calc (1 / r) * c ^ (1 - r) * I.toReal + (1 - 1 / r) * c * W.toReal
                = (1 / r) * (c ^ (1 - r) * I.toReal) + (1 - 1 / r) * (c * W.toReal) := by ring
              _ = (1 / r) * (c * W.toReal) + (1 - 1 / r) * (c * W.toReal) := by rw [hc1]
              _ = c * W.toReal := by ring
              _ = W.toReal ^ (1 - 1 / r) * I.toReal ^ (1 / r) := hcW
          have hβ0 : 0 ≤ 1 - 1 / r := by
            rw [sub_nonneg, div_le_one (by linarith)]; exact hr
          have hle : ∫⁻ x, w x * h x ∂μ ≤ W ^ (1 - 1 / r) * I ^ (1 / r) := by
            calc ∫⁻ x, w x * h x ∂μ
                ≤ ENNReal.ofReal ((1 / r) * c ^ (1 - r)) * I +
                    ENNReal.ofReal ((1 - 1 / r) * c) * W := hbound c hc
              _ = ENNReal.ofReal ((1 / r) * c ^ (1 - r) * I.toReal +
                    (1 - 1 / r) * c * W.toReal) := by
                  conv_lhs => rw [← ENNReal.ofReal_toReal hIt, ← ENNReal.ofReal_toReal hW]
                  rw [← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (mul_nonneg hβ0 hc.le),
                    ← ENNReal.ofReal_add (by positivity)
                      (mul_nonneg (mul_nonneg hβ0 hc.le) hWpos.le)]
              _ = ENNReal.ofReal (W.toReal ^ (1 - 1 / r) * I.toReal ^ (1 / r)) := by rw [h1]
              _ = W ^ (1 - 1 / r) * I ^ (1 / r) := by
                  rw [ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_rpow_of_nonneg hWpos.le hβ0,
                    ← ENNReal.ofReal_rpow_of_nonneg hIpos.le (by positivity),
                    ENNReal.ofReal_toReal hW, ENNReal.ofReal_toReal hIt]
          calc (∫⁻ x, w x * h x ∂μ) ^ r
              ≤ (W ^ (1 - 1 / r) * I ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow hle (by linarith)
            _ = W ^ ((1 - 1 / r) * r) * I ^ ((1 / r) * r) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            _ = W ^ (r - 1) * I := by
                rw [show (1 - 1 / r) * r = r - 1 by field_simp,
                  one_div_mul_cancel hrne, ENNReal.rpow_one]

private lemma sum_range_pow_le_inv {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, a ^ n ≤ (1 - a)⁻¹ := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hmul : (1 - a) * ∑ n ∈ Finset.range N, a ^ n = 1 - a ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle : (1 - a) * ∑ n ∈ Finset.range N, a ^ n ≤ 1 := by
    rw [hmul]; linarith [pow_nonneg ha0 N]
  have hle2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1a.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1a.ne', one_mul, mul_one] at hle2
  exact hle2

private lemma tsum_ofReal_pow_le_inv {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∑' n : ℕ, ENNReal.ofReal (a ^ n) ≤ ENNReal.ofReal ((1 - a)⁻¹) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => pow_nonneg ha0 n]
  exact ENNReal.ofReal_le_ofReal (sum_range_pow_le_inv ha0 ha1 N)

private lemma lintegral_Ioi_one_rpow_neg_le {p : ℝ} (hp1 : 1 < p) :
    ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - p))⁻¹) := by
  have hcover : Ioi (1 : ℝ) ⊆ ⋃ n : ℕ, Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)) := by
    intro u hu
    have hu1 : (1 : ℝ) < u := hu
    have hpow_ge : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    have hex : ∃ m : ℕ, u ≤ (2 : ℝ) ^ m := by
      obtain ⟨K, hK⟩ := exists_nat_gt u
      exact ⟨K, (le_of_lt hK).trans (hpow_ge K)⟩
    classical
    let m := Nat.find hex
    have hm_spec : u ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hm_spec
      linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hlt : (2 : ℝ) ^ n < u := by
      by_contra hle
      push_neg at hle
      have hnm : n < Nat.find hex := by
        change n < m
        rw [hn]
        exact Nat.lt_succ_self n
      exact Nat.find_min hex hnm hle
    exact Set.mem_iUnion.mpr ⟨n, hlt, by simpa [hn] using hm_spec⟩
  have hmeas : (volume : Measure ℝ).restrict (Ioi (1 : ℝ)) ≤
      Measure.sum (fun n : ℕ => (volume : Measure ℝ).restrict (Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)))) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
    calc volume (s ∩ Ioi (1 : ℝ))
        ≤ volume (⋃ n : ℕ, s ∩ Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := by
          refine measure_mono fun u ⟨hus, hu1⟩ => ?_
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hu1)
          exact Set.mem_iUnion.mpr ⟨n, hus, hn⟩
      _ ≤ ∑' n : ℕ, volume (s ∩ Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := measure_iUnion_le _
      _ = ∑' n : ℕ, ((volume : Measure ℝ).restrict (Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)))) s :=
          tsum_congr fun n => (Measure.restrict_apply hs).symm
  have hq0 : 0 ≤ (2 : ℝ) ^ (1 - p) := by positivity
  have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  calc ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p))
      ≤ ∫⁻ u, ENNReal.ofReal (u ^ (-p))
          ∂Measure.sum (fun n : ℕ =>
            (volume : Measure ℝ).restrict (Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)))) :=
        lintegral_mono' hmeas le_rfl
    _ = ∑' n : ℕ, ∫⁻ u in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (u ^ (-p)) :=
        lintegral_sum_measure _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (1 - p)) ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hshell : ((2 : ℝ) ^ n) ^ (-p) * ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n) =
            ((2 : ℝ) ^ (1 - p)) ^ n := by
          have hsub : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [pow_succ]; ring
          rw [hsub, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 - p)) n,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        calc ∫⁻ u in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)), ENNReal.ofReal (u ^ (-p))
            ≤ ∫⁻ _ in Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1)),
                ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-p)) := by
              refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_)
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos (by positivity) hu.1.le (by linarith))
          _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-p)) *
                volume (Ioc ((2 : ℝ) ^ n) ((2 : ℝ) ^ (n + 1))) := setLIntegral_const _ _
          _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-p)) *
                ENNReal.ofReal ((2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n) := by rw [Real.volume_Ioc]
          _ = ENNReal.ofReal (((2 : ℝ) ^ (1 - p)) ^ n) := by
              rw [← ENNReal.ofReal_mul (by positivity), hshell]
    _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - p))⁻¹) := tsum_ofReal_pow_le_inv hq0 hq1

private lemma lintegral_Ioi_mul_left {c a : ℝ} (hc : 0 < c) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ s in Ioi (c * a), h s = ENNReal.ofReal c * ∫⁻ u in Ioi a, h (c * u) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi a)
  let μ₂ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (c * a))
  have hcmul : Measurable (fun u : ℝ => c * u) :=
    (continuous_const.mul continuous_id).measurable
  have hmap : Measure.map (fun u : ℝ => c * u) μ₁ = ENNReal.ofReal c⁻¹ • μ₂ := by
    ext s hs
    rw [Measure.map_apply hcmul hs, Measure.restrict_apply (hcmul hs),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hset : (fun u : ℝ => c * u) ⁻¹' s ∩ Ioi a = (c • ·) ⁻¹' (s ∩ Ioi (c * a)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, smul_eq_mul]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, mul_lt_mul_of_pos_left h2 hc⟩,
        fun ⟨h1, h2⟩ => ⟨h1, lt_of_mul_lt_mul_left h2 hc.le⟩⟩
    rw [hset, (volume : Measure ℝ).addHaar_preimage_smul hc.ne']
    simp [Module.finrank_self ℝ, abs_of_pos (inv_pos.mpr hc)]
  have h1 : ENNReal.ofReal c⁻¹ * ∫⁻ s, h s ∂μ₂ = ∫⁻ u, h (c * u) ∂μ₁ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hh hcmul]
  have h2 : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ s, h s ∂μ₂) =
      ENNReal.ofReal c * ∫⁻ u, h (c * u) ∂μ₁ := by rw [h1]
  have hcc : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hcc, one_mul] at h2
  exact h2

private lemma lintegral_ofReal_norm_sub_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F : α → ℂ} (hF : Measurable F) (lam : ℝ) :
    ∫⁻ y : α, ENNReal.ofReal (‖F y‖ - lam) ∂μ =
      ∫⁻ s in Ioi lam, μ {y : α | s < ‖F y‖} := by
  let S_lt : Set (α × ℝ) := {z : α × ℝ | z.2 < ‖F z.1‖}
  have hS_lt : MeasurableSet S_lt :=
    measurableSet_lt measurable_snd (hF.norm.comp measurable_fst)
  let ind : α → ℝ → ℝ≥0∞ := fun y s => S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (y, s)
  have hind_meas : AEMeasurable (Function.uncurry ind)
      (μ.prod ((volume : Measure ℝ).restrict (Ioi lam))) :=
    ((measurable_const : Measurable (1 : α × ℝ → ℝ≥0∞)).indicator hS_lt).aemeasurable
  have hinner : ∀ y : α, ENNReal.ofReal (‖F y‖ - lam) = ∫⁻ s in Ioi lam, ind y s := by
    intro y
    have hs_meas : MeasurableSet {s : ℝ | s < ‖F y‖} := measurableSet_Iio
    have heq : ∀ s : ℝ, ind y s = Set.indicator {s : ℝ | s < ‖F y‖} (1 : ℝ → ℝ≥0∞) s := fun s => by
      simp [ind, S_lt, Set.indicator]
    simp_rw [heq]
    rw [lintegral_indicator_one hs_meas, Measure.restrict_apply hs_meas]
    have hioo : {s : ℝ | s < ‖F y‖} ∩ Ioi lam = Ioo lam ‖F y‖ := by
      ext s; simp [Set.mem_Ioo, and_comm]
    rw [hioo, Real.volume_Ioo]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap hind_meas]
  refine lintegral_congr fun s => ?_
  have hs_meas : MeasurableSet {y : α | s < ‖F y‖} := measurableSet_lt measurable_const hF.norm
  have heq : ∀ y : α, ind y s = Set.indicator {y : α | s < ‖F y‖} (1 : α → ℝ≥0∞) y := fun y => by
    simp [ind, S_lt, Set.indicator]
  simp_rw [heq]
  rw [lintegral_indicator_one hs_meas]

private lemma eLorentzNorm_eq_zero_of_meas_eq_zero {α : Type*} [MeasurableSpace α]
    {F : α → ℂ} {p : ℝ} {q : ℝ≥0∞} {μ : Measure α}
    (h : ∀ t : ℝ, 0 < t → μ {x : α | t < ‖F x‖} = 0) :
    eLorentzNorm F p q μ = 0 := by
  unfold eLorentzNorm
  split_ifs with h1 h2
  · rfl
  · have hp : 0 < p := not_le.mp (not_or.mp h1).1
    refine le_antisymm (iSup₂_le fun t ht => ?_) zero_le
    rw [h t ht, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
  · have hp : 0 < p := not_le.mp (not_or.mp h1).1
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos (not_or.mp h1).2 h2
    have hlint : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ = ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [h t ht, ENNReal.zero_rpow_of_pos (by positivity), mul_zero,
        ENNReal.zero_rpow_of_pos hqpos, zero_mul]
    rw [hlint, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]

private lemma eLorentzNorm_schur_le
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : ℝ} (hp1 : 1 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    {w : α → β → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hwA : ∀ x : α, ∫⁻ y : β, w x y ∂ν ≤ ENNReal.ofReal A)
    (hwB : ∀ y : β, ∫⁻ x : α, w x y ∂μ ≤ ENNReal.ofReal B)
    {G : α → ℂ} {F : β → ℂ} (hF : Measurable F)
    (hGF : ∀ x : α, ENNReal.ofReal ‖G x‖ ≤ ∫⁻ y : β, w x y * ENNReal.ofReal ‖F y‖ ∂ν) :
    eLorentzNorm G p q μ ≤
      ENNReal.ofReal (2 * ((1 - (2 : ℝ) ^ (1 - p))⁻¹) ^ (1 / p) *
        A ^ (1 - 1 / p) * B ^ (1 / p)) * eLorentzNorm F p q ν := by
  have hp : 0 < p := by linarith
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hq
    exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have hG0 : ∀ x : α, G x = 0 := by
      intro x
      have hwx : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
      have h0 : ∫⁻ y : β, w x y ∂ν = 0 := le_antisymm (by simpa using hwA x) zero_le
      have hae : w x =ᵐ[ν] 0 := (lintegral_eq_zero_iff hwx).mp h0
      have hmul0 : (fun y : β => w x y * ENNReal.ofReal ‖F y‖) =ᵐ[ν] (fun _ => 0) :=
        hae.mono fun y hy => by simp [hy]
      have hGx0 : ENNReal.ofReal ‖G x‖ = 0 :=
        le_antisymm ((hGF x).trans (by rw [lintegral_congr_ae hmul0, lintegral_zero])) zero_le
      exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hGx0) (norm_nonneg _))
    have hzero : eLorentzNorm G p q μ = 0 := by
      have : G = fun _ => 0 := funext hG0
      rw [this, eLorentzNorm_zero]
    rw [hzero]
    exact zero_le
  · have hdist : ∀ t : ℝ, 0 < t →
        μ {x : α | t < ‖G x‖} ≤
          ENNReal.ofReal (B / A) *
            ∫⁻ u in Ioi (1 : ℝ), ν {y : β | (t / (2 * A)) * u < ‖F y‖} := by
      intro t ht
      set lam := t / (2 * A)
      have hlam : 0 < lam := by positivity
      set H : α → ℝ≥0∞ := fun x =>
        ∫⁻ y : β, w x y * ENNReal.ofReal (‖F y‖ - lam) ∂ν
      have hH_meas : Measurable H := by
        have hprod : Measurable (fun z : α × β => w z.1 z.2 * ENNReal.ofReal (‖F z.2‖ - lam)) :=
          hw.mul (ENNReal.continuous_ofReal.measurable.comp
            ((hF.norm.comp measurable_snd).sub measurable_const))
        exact hprod.lintegral_prod_right'
      have hsub : {x : α | t < ‖G x‖} ⊆ {x : α | ENNReal.ofReal (t / 2) ≤ H x} := by
        intro x hx
        have h1 : ENNReal.ofReal t ≤ ∫⁻ y : β, w x y * ENNReal.ofReal ‖F y‖ ∂ν :=
          (ENNReal.ofReal_le_ofReal (le_of_lt hx)).trans (hGF x)
        have h2 : ∫⁻ y : β, w x y * ENNReal.ofReal ‖F y‖ ∂ν ≤
            ENNReal.ofReal (t / 2) + H x := by
          have hwx : Measurable (w x) := hw.comp (measurable_const.prodMk measurable_id)
          calc ∫⁻ y : β, w x y * ENNReal.ofReal ‖F y‖ ∂ν
              ≤ ∫⁻ y : β, (w x y * ENNReal.ofReal lam +
                  w x y * ENNReal.ofReal (‖F y‖ - lam)) ∂ν := by
                refine lintegral_mono fun y => ?_
                rw [← mul_add]
                refine mul_le_mul le_rfl ?_ zero_le zero_le
                rcases le_or_gt ‖F y‖ lam with hle | hgt
                · exact (ENNReal.ofReal_le_ofReal hle).trans (le_add_right le_rfl)
                · rw [← ENNReal.ofReal_add hlam.le (sub_nonneg.mpr hgt.le), add_sub_cancel]
            _ = (∫⁻ y : β, w x y * ENNReal.ofReal lam ∂ν) + H x :=
                lintegral_add_left (hwx.mul measurable_const) _
            _ = (∫⁻ y : β, w x y ∂ν) * ENNReal.ofReal lam + H x := by
                rw [lintegral_mul_const _ hwx]
            _ ≤ ENNReal.ofReal A * ENNReal.ofReal lam + H x :=
                add_le_add (mul_le_mul (hwA x) le_rfl zero_le zero_le) le_rfl
            _ = ENNReal.ofReal (t / 2) + H x := by
                rw [← ENNReal.ofReal_mul hApos.le]
                congr 2; simp only [lam]; field_simp
        have ht_split : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        rw [ht_split] at h1
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (h1.trans h2)
      have hmarkov : ENNReal.ofReal (t / 2) * μ {x : α | t < ‖G x‖} ≤ ∫⁻ x : α, H x ∂μ := by
        have hsH : MeasurableSet {x : α | ENNReal.ofReal (t / 2) ≤ H x} :=
          measurableSet_le measurable_const hH_meas
        calc ENNReal.ofReal (t / 2) * μ {x : α | t < ‖G x‖}
            ≤ ENNReal.ofReal (t / 2) * μ {x : α | ENNReal.ofReal (t / 2) ≤ H x} :=
              mul_le_mul le_rfl (measure_mono hsub) zero_le zero_le
          _ = ∫⁻ _ in {x : α | ENNReal.ofReal (t / 2) ≤ H x}, ENNReal.ofReal (t / 2) ∂μ :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in {x : α | ENNReal.ofReal (t / 2) ≤ H x}, H x ∂μ :=
              lintegral_mono_ae ((ae_restrict_mem hsH).mono fun _ hx => hx)
          _ ≤ ∫⁻ x : α, H x ∂μ := setLIntegral_le_lintegral _ _
      have hswap1 : ∫⁻ x : α, H x ∂μ ≤
          ENNReal.ofReal B * ∫⁻ y : β, ENNReal.ofReal (‖F y‖ - lam) ∂ν := by
        have hprod : AEMeasurable
            (Function.uncurry fun x y => w x y * ENNReal.ofReal (‖F y‖ - lam)) (μ.prod ν) :=
          (hw.mul (ENNReal.continuous_ofReal.measurable.comp
            ((hF.norm.comp measurable_snd).sub measurable_const))).aemeasurable
        calc ∫⁻ x : α, H x ∂μ
            = ∫⁻ y : β, ∫⁻ x : α, w x y * ENNReal.ofReal (‖F y‖ - lam) ∂μ ∂ν :=
              lintegral_lintegral_swap hprod
          _ = ∫⁻ y : β, (∫⁻ x : α, w x y ∂μ) * ENNReal.ofReal (‖F y‖ - lam) ∂ν := by
              refine lintegral_congr fun y => ?_
              exact lintegral_mul_const _ (hw.comp (measurable_id.prodMk measurable_const))
          _ ≤ ∫⁻ y : β, ENNReal.ofReal B * ENNReal.ofReal (‖F y‖ - lam) ∂ν :=
              lintegral_mono fun y => mul_le_mul (hwB y) le_rfl zero_le zero_le
          _ = ENNReal.ofReal B * ∫⁻ y : β, ENNReal.ofReal (‖F y‖ - lam) ∂ν :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hscale : ∫⁻ s in Ioi lam, ν {y : β | s < ‖F y‖} =
          ENNReal.ofReal lam * ∫⁻ u in Ioi (1 : ℝ), ν {y : β | lam * u < ‖F y‖} := by
        have h1 := lintegral_Ioi_mul_left (c := lam) (a := 1) hlam (eLorentzNorm_measurable_dist F ν)
        simpa only [mul_one] using h1
      have hcomb : ENNReal.ofReal (t / 2) * μ {x : α | t < ‖G x‖} ≤
          ENNReal.ofReal (t / 2) *
            (ENNReal.ofReal (B / A) * ∫⁻ u in Ioi (1 : ℝ), ν {y : β | lam * u < ‖F y‖}) := by
        calc ENNReal.ofReal (t / 2) * μ {x : α | t < ‖G x‖}
            ≤ ENNReal.ofReal B * (ENNReal.ofReal lam *
                ∫⁻ u in Ioi (1 : ℝ), ν {y : β | lam * u < ‖F y‖}) := by
              rw [← hscale, ← lintegral_ofReal_norm_sub_eq hF lam]
              exact hmarkov.trans hswap1
          _ = ENNReal.ofReal (t / 2) *
                (ENNReal.ofReal (B / A) * ∫⁻ u in Ioi (1 : ℝ), ν {y : β | lam * u < ‖F y‖}) := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hB,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2; simp only [lam]; field_simp
      have ht2ne0 : ENNReal.ofReal (t / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hcancel := mul_le_mul (le_refl (ENNReal.ofReal (t / 2))⁻¹) hcomb zero_le zero_le
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel ht2ne0 ENNReal.ofReal_ne_top,
        one_mul, one_mul] at hcancel
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · have hzero : eLorentzNorm G p q μ = 0 :=
        eLorentzNorm_eq_zero_of_meas_eq_zero fun t ht =>
          le_antisymm (by simpa using hdist t ht) zero_le
      rw [hzero]; exact zero_le
    · set Kp := (1 - (2 : ℝ) ^ (1 - p))⁻¹
      have hKp_pos : 0 < Kp := by
        have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact Real.exp_lt_one_iff.mpr
            (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
        exact inv_pos.mpr (sub_pos.mpr hq1)
      by_cases hqt : q = ⊤
      · subst hqt
        rw [eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp]
        set M := ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)
        refine iSup₂_le fun t ht => ?_
        have ht0 : 0 < t := ht
        have hinner : ∫⁻ u in Ioi (1 : ℝ), ν {y : β | (t / (2 * A)) * u < ‖F y‖} ≤
            ENNReal.ofReal ((t / (2 * A)) ^ (-p) * Kp) * M ^ p := by
          have hpt : ∀ u ∈ Ioi (1 : ℝ),
              ν {y : β | (t / (2 * A)) * u < ‖F y‖} ≤
                ENNReal.ofReal ((t / (2 * A)) ^ (-p)) * M ^ p * ENNReal.ofReal (u ^ (-p)) := by
            intro u hu
            have hu0 : 0 < u := lt_trans zero_lt_one hu
            set s := (t / (2 * A)) * u
            have hs0 : 0 < s := by positivity
            have hleM : ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p) ≤ M :=
              le_iSup₂ (f := fun r (_ : r ∈ Ioi (0 : ℝ)) =>
                ENNReal.ofReal r * (ν {y : β | r < ‖F y‖}) ^ (1 / p)) s hs0
            have hpow := ENNReal.rpow_le_rpow hleM hp.le
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hp.ne', ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_nonneg hs0.le hp.le] at hpow
            have hmul := mul_le_mul (le_refl (ENNReal.ofReal (s ^ (-p)))) hpow zero_le zero_le
            have hinv : ENNReal.ofReal (s ^ (-p)) * ENNReal.ofReal (s ^ p) = 1 := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs0,
                neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
            rw [← mul_assoc, hinv, one_mul] at hmul
            refine hmul.trans_eq ?_
            have hsp : s ^ (-p) = (t / (2 * A)) ^ (-p) * u ^ (-p) := by
              simp only [s, Real.mul_rpow (by positivity : (0 : ℝ) ≤ t / (2 * A)) hu0.le]
            rw [hsp, ENNReal.ofReal_mul (by positivity)]
            ring
          calc ∫⁻ u in Ioi (1 : ℝ), ν {y : β | (t / (2 * A)) * u < ‖F y‖}
              ≤ ∫⁻ u in Ioi (1 : ℝ),
                  ENNReal.ofReal ((t / (2 * A)) ^ (-p)) * M ^ p * ENNReal.ofReal (u ^ (-p)) :=
                lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt)
            _ = (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p))) *
                  (ENNReal.ofReal ((t / (2 * A)) ^ (-p)) * M ^ p) := by
                have hcomm : (fun u : ℝ =>
                    ENNReal.ofReal ((t / (2 * A)) ^ (-p)) * M ^ p * ENNReal.ofReal (u ^ (-p))) =
                    fun u => ENNReal.ofReal (u ^ (-p)) *
                      (ENNReal.ofReal ((t / (2 * A)) ^ (-p)) * M ^ p) := by
                  ext u; ring
                rw [hcomm]
                exact lintegral_mul_const _
                  (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-p)))
            _ ≤ ENNReal.ofReal Kp * (ENNReal.ofReal ((t / (2 * A)) ^ (-p)) * M ^ p) :=
                mul_le_mul (lintegral_Ioi_one_rpow_neg_le hp1) le_rfl zero_le zero_le
            _ = ENNReal.ofReal ((t / (2 * A)) ^ (-p) * Kp) * M ^ p := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hKp_pos.le, mul_comm Kp]
        have hμle : μ {x : α | t < ‖G x‖} ≤
            ENNReal.ofReal ((B / A) * ((t / (2 * A)) ^ (-p) * Kp)) * M ^ p := by
          calc μ {x : α | t < ‖G x‖}
              ≤ ENNReal.ofReal (B / A) *
                  (ENNReal.ofReal ((t / (2 * A)) ^ (-p) * Kp) * M ^ p) :=
                (hdist t ht0).trans (mul_le_mul le_rfl hinner zero_le zero_le)
            _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hconst : t * ((B / A) * ((t / (2 * A)) ^ (-p) * Kp)) ^ (1 / p) =
            2 * Kp ^ (1 / p) * A ^ (1 - 1 / p) * B ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hKp_pos.le,
            Real.div_rpow hBpos.le hApos.le,
            ← Real.rpow_mul (by positivity),
            show -p * (1 / p) = -1 by field_simp,
            Real.rpow_neg_one, inv_div, Real.rpow_sub hApos, Real.rpow_one]
          have hAp : A ^ (1 / p) ≠ 0 := by positivity
          have htne : t ≠ 0 := ht0.ne'
          field_simp
        calc ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)
            ≤ ENNReal.ofReal t *
                (ENNReal.ofReal ((B / A) * ((t / (2 * A)) ^ (-p) * Kp)) * M ^ p) ^ (1 / p) :=
              mul_le_mul le_rfl (ENNReal.rpow_le_rpow hμle (by positivity)) zero_le zero_le
          _ = ENNReal.ofReal (t * ((B / A) * ((t / (2 * A)) ^ (-p) * Kp)) ^ (1 / p)) * M := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                ← mul_assoc, ← ENNReal.ofReal_mul ht0.le]
          _ = ENNReal.ofReal (2 * Kp ^ (1 / p) * A ^ (1 - 1 / p) * B ^ (1 / p)) * M := by
              rw [hconst]
      · set qR := q.toReal
        have hqR_pos : 0 < qR := ENNReal.toReal_pos hq0 hqt
        have hp_le_qR : p ≤ qR := by
          have := ENNReal.toReal_mono hqt hq
          rwa [ENNReal.toReal_ofReal hp.le] at this
        set r := qR / p
        have hr1 : 1 ≤ r := (one_le_div hp).mpr hp_le_qR
        have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
        rw [eLorentzNorm_finite_eq _ hp hq0 hqt, eLorentzNorm_finite_eq _ hp hq0 hqt]
        set ϕ : ℝ → ℝ≥0∞ := fun s => (ENNReal.ofReal s) ^ p * ν {y : β | s < ‖F y‖}
        have hϕ_meas : Measurable ϕ :=
          (ENNReal.continuous_ofReal.measurable.pow_const p).mul
            (eLorentzNorm_measurable_dist F ν)
        have hϕ_eq : ∀ s : ℝ, (ϕ s) ^ r =
            (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR := fun s => by
          simp only [ϕ]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show p * r = qR by simp only [r]; field_simp,
            show (1 / p) * qR = r by simp only [r]; ring]
        set W : ℝ≥0∞ := ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p))
        have hW_le : W ≤ ENNReal.ofReal Kp := lintegral_Ioi_one_rpow_neg_le hp1
        have hW_ne_top : W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_le
        have ht_step : ∀ t ∈ Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ qR ≤
              ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ (r - 1) *
                ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * (ϕ ((t / (2 * A)) * u)) ^ r := by
          intro t ht
          have ht0 : 0 < t := ht
          have hlhs : (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ qR =
              (ENNReal.ofReal t ^ p * μ {x : α | t < ‖G x‖}) ^ r := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              show p * r = qR by simp only [r]; field_simp,
              show (1 / p) * qR = r by simp only [r]; ring]
          rw [hlhs]
          have hinner : ENNReal.ofReal t ^ p * μ {x : α | t < ‖G x‖} ≤
              ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) *
                ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * ϕ ((t / (2 * A)) * u) := by
            have hcongr : ENNReal.ofReal t ^ p *
                (ENNReal.ofReal (B / A) *
                  ∫⁻ u in Ioi (1 : ℝ), ν {y : β | (t / (2 * A)) * u < ‖F y‖}) =
                ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) *
                  ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * ϕ ((t / (2 * A)) * u) := by
              rw [← mul_assoc, ← lintegral_const_mul' _ _
                  (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
                    ENNReal.ofReal_ne_top),
                ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
              have hu0 : 0 < u := lt_trans zero_lt_one hu
              have h1 : t ^ p * (B / A) =
                  (2 : ℝ) ^ p * A ^ (p - 1) * B * u ^ (-p) * ((t / (2 * A)) * u) ^ p := by
                rw [Real.mul_rpow (by positivity) hu0.le, Real.div_rpow ht0.le (by positivity),
                  Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hApos.le,
                  Real.rpow_sub hApos, Real.rpow_one, Real.rpow_neg hu0.le]
                have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
                have hAp : A ^ p ≠ 0 := by positivity
                have hup : u ^ p ≠ 0 := by positivity
                field_simp
              simp only [ϕ]
              calc ENNReal.ofReal t ^ p * ENNReal.ofReal (B / A) *
                    ν {y : β | (t / (2 * A)) * u < ‖F y‖}
                  = ENNReal.ofReal (t ^ p * (B / A)) * ν {y : β | (t / (2 * A)) * u < ‖F y‖} := by
                    rw [ENNReal.ofReal_rpow_of_nonneg ht0.le hp.le,
                      ← ENNReal.ofReal_mul (by positivity)]
                _ = ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B * u ^ (-p) *
                      ((t / (2 * A)) * u) ^ p) * ν {y : β | (t / (2 * A)) * u < ‖F y‖} := by
                    rw [h1]
                _ = ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) *
                      (ENNReal.ofReal (u ^ (-p)) *
                        (ENNReal.ofReal ((t / (2 * A)) * u) ^ p *
                          ν {y : β | (t / (2 * A)) * u < ‖F y‖})) := by
                    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
                    ring
            calc ENNReal.ofReal t ^ p * μ {x : α | t < ‖G x‖}
                ≤ ENNReal.ofReal t ^ p *
                    (ENNReal.ofReal (B / A) *
                      ∫⁻ u in Ioi (1 : ℝ), ν {y : β | (t / (2 * A)) * u < ‖F y‖}) :=
                  mul_le_mul le_rfl (hdist t ht0) zero_le zero_le
              _ = _ := hcongr
          have hjensen := lintegral_mul_rpow_le_of_weight
            ((volume : Measure ℝ).restrict (Ioi (1 : ℝ)))
            (w := fun u : ℝ => ENNReal.ofReal (u ^ (-p)))
            (h := fun u : ℝ => ϕ ((t / (2 * A)) * u))
            (hw := ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-p)))
            (hh := hϕ_meas.comp
              (continuous_const.mul continuous_id : Continuous (fun u : ℝ => (t / (2 * A)) * u)).measurable)
            hW_ne_top hr1
          calc (ENNReal.ofReal t ^ p * μ {x : α | t < ‖G x‖}) ^ r
              ≤ (ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) *
                  ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * ϕ ((t / (2 * A)) * u)) ^ r :=
                ENNReal.rpow_le_rpow hinner hr_pos.le
            _ = ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r *
                  (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * ϕ ((t / (2 * A)) * u)) ^ r :=
                ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r *
                  (W ^ (r - 1) *
                    ∫⁻ u in Ioi (1 : ℝ),
                      ENNReal.ofReal (u ^ (-p)) * (ϕ ((t / (2 * A)) * u)) ^ r) :=
                mul_le_mul le_rfl hjensen zero_le zero_le
            _ = _ := by ring
        have hswap : ∫⁻ t in Ioi (0 : ℝ),
            (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * (ϕ ((t / (2 * A)) * u)) ^ r) *
              (ENNReal.ofReal t)⁻¹ =
            W * ∫⁻ s in Ioi (0 : ℝ), (ϕ s) ^ r * (ENNReal.ofReal s)⁻¹ := by
          have hpush : ∫⁻ t in Ioi (0 : ℝ),
              (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) * (ϕ ((t / (2 * A)) * u)) ^ r) *
                (ENNReal.ofReal t)⁻¹ =
              ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (1 : ℝ),
                ENNReal.ofReal (u ^ (-p)) * ((ϕ ((t / (2 * A)) * u)) ^ r * (ENNReal.ofReal t)⁻¹) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            rw [mul_comm,
              ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
            refine lintegral_congr fun u => by ring
          have hprod_meas : AEMeasurable
              (Function.uncurry fun t u : ℝ =>
                ENNReal.ofReal (u ^ (-p)) * ((ϕ ((t / (2 * A)) * u)) ^ r * (ENNReal.ofReal t)⁻¹))
              (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod
                ((volume : Measure ℝ).restrict (Ioi (1 : ℝ)))) := by
            have hm1 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (z.2 ^ (-p))) :=
              ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const (-p))
            have hm2 : Measurable (fun z : ℝ × ℝ => (ϕ ((z.1 / (2 * A)) * z.2)) ^ r) :=
              (hϕ_meas.comp ((measurable_fst.div_const (2 * A)).mul measurable_snd)).pow_const r
            have hm3 : Measurable (fun z : ℝ × ℝ => (ENNReal.ofReal z.1)⁻¹) :=
              (ENNReal.continuous_ofReal.measurable.comp measurable_fst).inv
            exact (hm1.mul (hm2.mul hm3)).aemeasurable
          rw [hpush, lintegral_lintegral_swap hprod_meas]
          have hinner_u : ∫⁻ u in Ioi (1 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (u ^ (-p)) * ((ϕ ((t / (2 * A)) * u)) ^ r * (ENNReal.ofReal t)⁻¹) =
              ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) *
                ∫⁻ s in Ioi (0 : ℝ), (ϕ s) ^ r * (ENNReal.ofReal s)⁻¹ := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
            have hu0 : 0 < u := lt_trans zero_lt_one hu
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have hcomm : (fun t : ℝ => (ϕ ((t / (2 * A)) * u)) ^ r * (ENNReal.ofReal t)⁻¹) =
                fun t => (ϕ ((u / (2 * A)) * t)) ^ r * (ENNReal.ofReal t)⁻¹ := by
              ext t; congr 2; ring
            rw [hcomm]
            exact lintegral_Ioi_scale_inv (c := u / (2 * A)) (by positivity) (hϕ_meas.pow_const r)
          have hw_meas : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ (-p))) :=
            ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-p))
          rw [hinner_u, lintegral_mul_const _ hw_meas]
        have hWpow : W ^ (r - 1) * W = W ^ r := by
          conv_rhs => rw [show r = (r - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg (r - 1) 1 (sub_nonneg.mpr hr1) zero_le_one,
            ENNReal.rpow_one]
        have hint : ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ qR *
              (ENNReal.ofReal t)⁻¹ ≤
            (ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) * ENNReal.ofReal Kp) ^ r *
              ∫⁻ s in Ioi (0 : ℝ),
                (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                  (ENNReal.ofReal s)⁻¹ := by
          have hctop : ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ (r - 1) ≠ ⊤ :=
            ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)
              (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr1) hW_ne_top)
          calc ∫⁻ t in Ioi (0 : ℝ),
                (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ qR *
                  (ENNReal.ofReal t)⁻¹
              ≤ ∫⁻ t in Ioi (0 : ℝ),
                  (ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ (r - 1)) *
                    ((∫⁻ u in Ioi (1 : ℝ),
                        ENNReal.ofReal (u ^ (-p)) * (ϕ ((t / (2 * A)) * u)) ^ r) *
                      (ENNReal.ofReal t)⁻¹) := by
                refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
                calc (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ qR *
                      (ENNReal.ofReal t)⁻¹
                    ≤ (ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ (r - 1) *
                        ∫⁻ u in Ioi (1 : ℝ),
                          ENNReal.ofReal (u ^ (-p)) * (ϕ ((t / (2 * A)) * u)) ^ r) *
                        (ENNReal.ofReal t)⁻¹ :=
                      mul_le_mul (ht_step t ht) le_rfl zero_le zero_le
                  _ = _ := by ring
            _ = (ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ (r - 1)) *
                  (W * ∫⁻ s in Ioi (0 : ℝ), (ϕ s) ^ r * (ENNReal.ofReal s)⁻¹) := by
                rw [lintegral_const_mul' _ _ hctop, hswap]
            _ = ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ r *
                  ∫⁻ s in Ioi (0 : ℝ),
                    (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                      (ENNReal.ofReal s)⁻¹ := by
                simp_rw [hϕ_eq]
                calc ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * W ^ (r - 1) *
                      (W * ∫⁻ s in Ioi (0 : ℝ),
                        (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                          (ENNReal.ofReal s)⁻¹)
                    = ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) ^ r * (W ^ (r - 1) * W) *
                        ∫⁻ s in Ioi (0 : ℝ),
                          (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                            (ENNReal.ofReal s)⁻¹ := by ring
                  _ = _ := by rw [hWpow]
            _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) * ENNReal.ofReal Kp) ^ r *
                  ∫⁻ s in Ioi (0 : ℝ),
                    (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                      (ENNReal.ofReal s)⁻¹ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
                exact mul_le_mul
                  (mul_le_mul le_rfl (ENNReal.rpow_le_rpow hW_le hr_pos.le) zero_le zero_le)
                  le_rfl zero_le zero_le
        have hconst : ((2 : ℝ) ^ p * A ^ (p - 1) * B * Kp) ^ (1 / p) =
            2 * Kp ^ (1 / p) * A ^ (1 - 1 / p) * B ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) hKp_pos.le,
            Real.mul_rpow (by positivity) hBpos.le,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul hApos.le,
            mul_one_div_cancel hp.ne', Real.rpow_one,
            show (p - 1) * (1 / p) = 1 - 1 / p by field_simp]
          ring
        calc (∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal t * (μ {x : α | t < ‖G x‖}) ^ (1 / p)) ^ qR *
                (ENNReal.ofReal t)⁻¹) ^ (1 / qR)
            ≤ ((ENNReal.ofReal ((2 : ℝ) ^ p * A ^ (p - 1) * B) * ENNReal.ofReal Kp) ^ r *
                ∫⁻ s in Ioi (0 : ℝ),
                  (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                    (ENNReal.ofReal s)⁻¹) ^ (1 / qR) :=
              ENNReal.rpow_le_rpow hint (by positivity)
          _ = ENNReal.ofReal (((2 : ℝ) ^ p * A ^ (p - 1) * B * Kp) ^ (1 / p)) *
                (∫⁻ s in Ioi (0 : ℝ),
                  (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                    (ENNReal.ofReal s)⁻¹) ^ (1 / qR) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ← ENNReal.rpow_mul,
                show r * (1 / qR) = 1 / p by simp only [r]; field_simp,
                ← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          _ = ENNReal.ofReal (2 * Kp ^ (1 / p) * A ^ (1 - 1 / p) * B ^ (1 / p)) *
                (∫⁻ s in Ioi (0 : ℝ),
                  (ENNReal.ofReal s * (ν {y : β | s < ‖F y‖}) ^ (1 / p)) ^ qR *
                    (ENNReal.ofReal s)⁻¹) ^ (1 / qR) := by
              rw [hconst]

private lemma ennreal_add_rpow_le_of_le_one (a b : ℝ≥0∞) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · by_cases hat : a = ⊤
      · subst hat; simp [ENNReal.top_rpow_of_pos hα0]
      · by_cases hbt : b = ⊤
        · subst hbt; simp [ENNReal.top_rpow_of_pos hα0]
        · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha hat
          have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb hbt
          have hab_pos : 0 < a.toReal + b.toReal := add_pos ha_pos hb_pos
          have hsub_le : ∀ u : ℝ, 0 < u → u ≤ 1 → u ≤ u ^ α := fun u hu0 hu1 => by
            rw [Real.rpow_def_of_pos hu0]
            have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
            have hmul : Real.log u * 1 ≤ Real.log u * α := mul_le_mul_of_nonpos_left hα1 hlog
            rw [mul_one] at hmul
            calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
              _ ≤ Real.exp (Real.log u * α) := Real.exp_le_exp.mpr hmul
          have hle1 := hsub_le (a.toReal / (a.toReal + b.toReal))
            (div_pos ha_pos hab_pos) ((div_le_one hab_pos).mpr (by linarith))
          have hle2 := hsub_le (b.toReal / (a.toReal + b.toReal))
            (div_pos hb_pos hab_pos) ((div_le_one hab_pos).mpr (by linarith))
          have hreal : (a.toReal + b.toReal) ^ α ≤ a.toReal ^ α + b.toReal ^ α := by
            have hsum : (1 : ℝ) ≤ (a.toReal / (a.toReal + b.toReal)) ^ α +
                (b.toReal / (a.toReal + b.toReal)) ^ α := by
              have hadd : a.toReal / (a.toReal + b.toReal) +
                  b.toReal / (a.toReal + b.toReal) = 1 := by
                rw [← add_div, div_self hab_pos.ne']
              linarith
            rw [Real.div_rpow ha_pos.le hab_pos.le, Real.div_rpow hb_pos.le hab_pos.le,
              ← add_div] at hsum
            have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hab_pos α)).mp hsum
            linarith
          rw [← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_toReal hbt,
            ← ENNReal.ofReal_add ha_pos.le hb_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hab_pos.le hα0.le,
            ENNReal.ofReal_rpow_of_nonneg ha_pos.le hα0.le,
            ENNReal.ofReal_rpow_of_nonneg hb_pos.le hα0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal hreal

private lemma ennreal_tsum_rpow_le_of_le_one (u : ℕ → ℝ≥0∞) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑' n : ℕ, u n) ^ α ≤ ∑' n : ℕ, (u n) ^ α := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine (ennreal_iSup_rpow_le _ hα0).trans (iSup_le fun N => ?_)
  have hfin : (∑ n ∈ Finset.range N, u n) ^ α ≤ ∑ n ∈ Finset.range N, (u n) ^ α := by
    induction N with
    | zero => simp [ENNReal.zero_rpow_of_pos hα0]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ennreal_add_rpow_le_of_le_one _ _ hα0 hα1).trans (add_le_add ih le_rfl)
  exact hfin.trans (ENNReal.sum_le_tsum (Finset.range N))

private lemma eLorentzNorm_tsum_geom_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp1 : 1 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : ℕ → α → ℂ) (F : α → ℂ) (M : ℝ≥0∞),
        (∀ x : α, ENNReal.ofReal ‖F x‖ ≤ ∑' n : ℕ, ENNReal.ofReal ‖G n x‖) →
        (∀ n : ℕ, eLorentzNorm (G n) p q μ ≤ ENNReal.ofReal (ρ ^ n) * M) →
        eLorentzNorm F p q μ ≤ ENNReal.ofReal C * M := by
  have hp : 0 < p := by linarith
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hq
    exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  set γ : ℝ := 1 / (2 * (1 + 1 / p))
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    simp only [γ]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) < 1 / p := by positivity
    linarith
  set δ : ℝ := ρ ^ γ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    simp only [δ, Real.rpow_def_of_pos hρ0]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlogρ hγ0)
  let a : ℕ → ℝ := fun n => (1 - δ) * δ ^ n
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n => mul_pos (sub_pos.mpr hδ1) (pow_pos hδ0 n)
  have ha_sum : ∑' n : ℕ, ENNReal.ofReal (a n) ≤ 1 := by
    calc ∑' n : ℕ, ENNReal.ofReal (a n)
        = ∑' n : ℕ, ENNReal.ofReal (1 - δ) * ENNReal.ofReal (δ ^ n) :=
          tsum_congr fun n => ENNReal.ofReal_mul (sub_nonneg.mpr hδ1.le)
      _ = ENNReal.ofReal (1 - δ) * ∑' n : ℕ, ENNReal.ofReal (δ ^ n) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ)⁻¹) :=
          mul_le_mul le_rfl (tsum_ofReal_pow_le_inv hδ0.le hδ1) zero_le zero_le
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1.le),
            mul_inv_cancel₀ (sub_pos.mpr hδ1).ne', ENNReal.ofReal_one]
  have hmeas_union : ∀ (G : ℕ → α → ℂ) (F : α → ℂ),
      (∀ x : α, ENNReal.ofReal ‖F x‖ ≤ ∑' n : ℕ, ENNReal.ofReal ‖G n x‖) →
      ∀ t : ℝ, 0 < t →
        μ {x : α | t < ‖F x‖} ≤ ∑' n : ℕ, μ {x : α | a n * t < ‖G n x‖} := by
    intro G F hF t ht
    refine (measure_mono ?_).trans (measure_iUnion_le _)
    intro x hx
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
    have hle : ∑' n : ℕ, ENNReal.ofReal ‖G n x‖ ≤ ENNReal.ofReal t := by
      calc ∑' n : ℕ, ENNReal.ofReal ‖G n x‖
          ≤ ∑' n : ℕ, ENNReal.ofReal (a n * t) :=
            ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hnot n)
        _ = (∑' n : ℕ, ENNReal.ofReal (a n)) * ENNReal.ofReal t := by
            simp_rw [ENNReal.ofReal_mul (ha_pos _).le]
            exact ENNReal.tsum_mul_right
        _ ≤ 1 * ENNReal.ofReal t := mul_le_mul ha_sum le_rfl zero_le zero_le
        _ = ENNReal.ofReal t := one_mul _
    have hlt : ENNReal.ofReal t < ENNReal.ofReal ‖F x‖ :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hx)).mpr hx
    exact not_lt_of_ge ((hF x).trans hle) hlt
  by_cases hqt : q = ⊤
  · subst hqt
    have hρδ_lt : ρ / δ < 1 := by
      have h1 : ρ / δ = ρ ^ (1 - γ) := by
        simp only [δ, Real.rpow_sub hρ0, Real.rpow_one]
      rw [h1, Real.rpow_def_of_pos hρ0]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlogρ (sub_pos.mpr hγ1))
    refine ⟨(1 - δ)⁻¹ * (1 - ρ / δ)⁻¹,
      mul_pos (inv_pos.mpr (sub_pos.mpr hδ1)) (inv_pos.mpr (sub_pos.mpr hρδ_lt)), ?_⟩
    intro G F M hF hG
    rw [eLorentzNorm_top_eq _ hp]
    refine iSup₂_le fun t ht => ?_
    have ht0 : 0 < t := ht
    have h1p_le : 1 / p ≤ 1 := (div_le_one hp).mpr hp1.le
    calc ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)
        ≤ ENNReal.ofReal t * (∑' n : ℕ, μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p) :=
          mul_le_mul le_rfl (ENNReal.rpow_le_rpow (hmeas_union G F hF t ht0) (by positivity))
            zero_le zero_le
      _ ≤ ENNReal.ofReal t * ∑' n : ℕ, (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p) :=
          mul_le_mul le_rfl (ennreal_tsum_rpow_le_of_le_one _ (by positivity) h1p_le)
            zero_le zero_le
      _ = ∑' n : ℕ, ENNReal.ofReal t * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ((a n)⁻¹ * ρ ^ n) * M := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          have han := ha_pos n
          have ht_eq : ENNReal.ofReal t = ENNReal.ofReal (a n)⁻¹ * ENNReal.ofReal (a n * t) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr han.le), ← mul_assoc,
              inv_mul_cancel₀ han.ne', one_mul]
          calc ENNReal.ofReal t * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)
              = ENNReal.ofReal (a n)⁻¹ *
                  (ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) := by
                rw [ht_eq, mul_assoc]
            _ ≤ ENNReal.ofReal (a n)⁻¹ * eLorentzNorm (G n) p ⊤ μ :=
                mul_le_mul le_rfl (le_eLorentzNorm_top (G n) hp μ (mul_pos han ht0))
                  zero_le zero_le
            _ ≤ ENNReal.ofReal (a n)⁻¹ * (ENNReal.ofReal (ρ ^ n) * M) :=
                mul_le_mul le_rfl (hG n) zero_le zero_le
            _ = ENNReal.ofReal ((a n)⁻¹ * ρ ^ n) * M := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr han.le)]
      _ = (∑' n : ℕ, ENNReal.ofReal ((a n)⁻¹ * ρ ^ n)) * M := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal ((1 - δ)⁻¹ * (1 - ρ / δ)⁻¹) * M := by
          refine mul_le_mul ?_ le_rfl zero_le zero_le
          have hterm : ∀ n : ℕ, ENNReal.ofReal ((a n)⁻¹ * ρ ^ n) =
              ENNReal.ofReal (1 - δ)⁻¹ * ENNReal.ofReal ((ρ / δ) ^ n) := fun n => by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hδ1).le)]
            congr 1
            simp only [a, mul_inv, div_pow, div_eq_mul_inv, inv_pow]
            ring
          simp_rw [hterm]
          rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hδ1).le)]
          exact mul_le_mul le_rfl (tsum_ofReal_pow_le_inv (by positivity) hρδ_lt) zero_le zero_le
  · set qR := q.toReal
    have hqR_pos : 0 < qR := ENNReal.toReal_pos hq0 hqt
    have hp_le_qR : p ≤ qR := by
      have := ENNReal.toReal_mono hqt hq
      rwa [ENNReal.toReal_ofReal hp.le] at this
    set r := qR / p
    have hr1 : 1 ≤ r := (one_le_div hp).mpr hp_le_qR
    have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
    set θ : ℝ := ρ ^ (qR / 2)
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := by
      simp only [θ, Real.rpow_def_of_pos hρ0]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hlogρ (by positivity))
    set C0 : ℝ := (1 - δ) ^ (1 - r - qR) * (1 - θ)⁻¹
    have hC0 : 0 < C0 := mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _)
      (inv_pos.mpr (sub_pos.mpr hθ1))
    refine ⟨C0 ^ (1 / qR), by positivity, ?_⟩
    intro G F M hF hG
    rw [eLorentzNorm_finite_eq _ hp hq0 hqt]
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR ≤
          ∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
            (ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) ^ qR := by
      intro t ht
      have ht0 : 0 < t := ht
      have hlhs : (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR =
          (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show p * r = qR by simp only [r]; field_simp,
          show (1 / p) * qR = r by simp only [r]; ring]
      rw [hlhs]
      let h_n : ℕ → ℝ≥0∞ := fun n =>
        ENNReal.ofReal (a n)⁻¹ * ENNReal.ofReal t ^ p * μ {x : α | a n * t < ‖G n x‖}
      have hsum_le : ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖} ≤
          ∫⁻ n : ℕ, ENNReal.ofReal (a n) * h_n n ∂Measure.count := by
        rw [lintegral_count]
        calc ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}
            ≤ ENNReal.ofReal t ^ p * ∑' n : ℕ, μ {x : α | a n * t < ‖G n x‖} :=
              mul_le_mul le_rfl (hmeas_union G F hF t ht0) zero_le zero_le
          _ = ∑' n : ℕ, ENNReal.ofReal t ^ p * μ {x : α | a n * t < ‖G n x‖} :=
              ENNReal.tsum_mul_left.symm
          _ = ∑' n : ℕ, ENNReal.ofReal (a n) * h_n n := by
              refine tsum_congr fun n => ?_
              have han := ha_pos n
              have hinv : ENNReal.ofReal (a n) * ENNReal.ofReal (a n)⁻¹ = 1 := by
                rw [← ENNReal.ofReal_mul han.le, mul_inv_cancel₀ han.ne', ENNReal.ofReal_one]
              simp only [h_n]
              rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
      have hW_le : ∫⁻ n : ℕ, ENNReal.ofReal (a n) ∂Measure.count ≤ 1 := by
        rw [lintegral_count]; exact ha_sum
      have hjensen := lintegral_mul_rpow_le_of_weight Measure.count
        (w := fun n : ℕ => ENNReal.ofReal (a n))
        (h := h_n)
        (measurable_of_countable _) (measurable_of_countable _)
        (ne_top_of_le_ne_top ENNReal.one_ne_top hW_le) hr1
      have hWpow_le : (∫⁻ n : ℕ, ENNReal.ofReal (a n) ∂Measure.count) ^ (r - 1) ≤ 1 := by
        calc (∫⁻ n : ℕ, ENNReal.ofReal (a n) ∂Measure.count) ^ (r - 1)
            ≤ (1 : ℝ≥0∞) ^ (r - 1) := ENNReal.rpow_le_rpow hW_le (sub_nonneg.mpr hr1)
          _ = 1 := ENNReal.one_rpow _
      have hterm : ∀ n : ℕ, ENNReal.ofReal (a n) * (h_n n) ^ r =
          ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
            (ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) ^ qR := by
        intro n
        have han := ha_pos n
        simp only [h_n]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show p * r = qR by simp only [r]; field_simp,
          show (1 / p) * qR = r by simp only [r]; ring,
          ENNReal.ofReal_mul han.le,
          ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (a n)) (ENNReal.ofReal t) hqR_pos.le]
        have hcoeff : ENNReal.ofReal (a n) * (ENNReal.ofReal (a n)⁻¹) ^ r =
            ENNReal.ofReal ((a n) ^ (1 - r - qR)) * (ENNReal.ofReal (a n)) ^ qR := by
          rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr han.le) hr_pos.le,
            ENNReal.ofReal_rpow_of_nonneg han.le hqR_pos.le,
            ← ENNReal.ofReal_mul han.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1 : a n * ((a n)⁻¹) ^ r = (a n) ^ (1 - r) := by
            rw [Real.inv_rpow han.le, Real.rpow_sub han, Real.rpow_one, div_eq_mul_inv]
          have h2 : (a n) ^ (1 - r - qR) * (a n) ^ qR = (a n) ^ (1 - r) := by
            rw [← Real.rpow_add han, sub_add_cancel]
          rw [h1, h2]
        calc ENNReal.ofReal (a n) *
              ((ENNReal.ofReal (a n)⁻¹) ^ r * ENNReal.ofReal t ^ qR *
                (μ {x : α | a n * t < ‖G n x‖}) ^ r)
            = (ENNReal.ofReal (a n) * (ENNReal.ofReal (a n)⁻¹) ^ r) *
                (ENNReal.ofReal t ^ qR * (μ {x : α | a n * t < ‖G n x‖}) ^ r) := by ring
          _ = (ENNReal.ofReal ((a n) ^ (1 - r - qR)) * (ENNReal.ofReal (a n)) ^ qR) *
                (ENNReal.ofReal t ^ qR * (μ {x : α | a n * t < ‖G n x‖}) ^ r) := by rw [hcoeff]
          _ = _ := by ring
      calc (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r
          ≤ (∫⁻ n : ℕ, ENNReal.ofReal (a n) * h_n n ∂Measure.count) ^ r :=
            ENNReal.rpow_le_rpow hsum_le hr_pos.le
        _ ≤ (∫⁻ n : ℕ, ENNReal.ofReal (a n) ∂Measure.count) ^ (r - 1) *
              ∫⁻ n : ℕ, ENNReal.ofReal (a n) * (h_n n) ^ r ∂Measure.count := hjensen
        _ ≤ 1 * ∫⁻ n : ℕ, ENNReal.ofReal (a n) * (h_n n) ^ r ∂Measure.count :=
            mul_le_mul hWpow_le le_rfl zero_le zero_le
        _ = ∑' n : ℕ, ENNReal.ofReal (a n) * (h_n n) ^ r := by rw [one_mul, lintegral_count]
        _ = _ := tsum_congr hterm
    have hcoeff_sum : ∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR) ≤
        ENNReal.ofReal C0 := by
      have hterm_le : ∀ n : ℕ,
          (a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR ≤ (1 - δ) ^ (1 - r - qR) * θ ^ n := by
        intro n
        have hδ_pow : δ ^ (1 - r - qR) * ρ ^ qR ≤ θ := by
          have hexp_le : -(qR * (1 + 1 / p)) ≤ 1 - r - qR := by
            have : r = qR / p := rfl
            rw [this]; ring_nf; linarith
          have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 hδ1
          have hδ_le : δ ^ (1 - r - qR) ≤ δ ^ (-(qR * (1 + 1 / p))) := by
            rw [Real.rpow_def_of_pos hδ0, Real.rpow_def_of_pos hδ0]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hexp_le hlogδ.le)
          have hδ_eq : δ ^ (-(qR * (1 + 1 / p))) * ρ ^ qR = θ := by
            simp only [δ, θ, ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0]
            congr 1
            simp only [γ]
            have h1p : (1 : ℝ) + 1 / p ≠ 0 := by positivity
            field_simp; ring
          exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_eq hδ_eq
        calc (a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR
            = (1 - δ) ^ (1 - r - qR) * ((δ ^ n) ^ (1 - r - qR) * (ρ ^ n) ^ qR) := by
              simp only [a, Real.mul_rpow (sub_pos.mpr hδ1).le (pow_pos hδ0 n).le]; ring
          _ = (1 - δ) ^ (1 - r - qR) * (δ ^ (1 - r - qR) * ρ ^ qR) ^ n := by
              congr 1
              rw [mul_pow]
              congr 1
              · rw [← Real.rpow_natCast δ n, ← Real.rpow_natCast (δ ^ (1 - r - qR)) n,
                  ← Real.rpow_mul hδ0.le, ← Real.rpow_mul hδ0.le, mul_comm]
              · rw [← Real.rpow_natCast ρ n, ← Real.rpow_natCast (ρ ^ qR) n,
                  ← Real.rpow_mul hρ0.le, ← Real.rpow_mul hρ0.le, mul_comm]
          _ ≤ (1 - δ) ^ (1 - r - qR) * θ ^ n :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδ_pow n) (by positivity)
      calc ∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((1 - δ) ^ (1 - r - qR) * θ ^ n) :=
            ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm_le n)
        _ = ENNReal.ofReal ((1 - δ) ^ (1 - r - qR)) * ∑' n : ℕ, ENNReal.ofReal (θ ^ n) := by
            simp_rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _).le]
            exact ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal ((1 - δ) ^ (1 - r - qR)) * ENNReal.ofReal ((1 - θ)⁻¹) :=
            mul_le_mul le_rfl (tsum_ofReal_pow_le_inv hθ0.le hθ1) zero_le zero_le
        _ = ENNReal.ofReal C0 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _).le]
    have hint : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹ ≤
        ENNReal.ofReal C0 * M ^ qR := by
      have hmeas_n : ∀ n : ℕ,
          AEMeasurable (fun t : ℝ =>
            ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
              (ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) ^ qR *
              (ENNReal.ofReal t)⁻¹) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := fun n =>
        ((measurable_const.mul
          (((ENNReal.continuous_ofReal.measurable.comp (continuous_const.mul continuous_id).measurable).mul
            (((eLorentzNorm_measurable_dist (G n) μ).comp
              (continuous_const.mul continuous_id).measurable).pow_const (1 / p))).pow_const qR)).mul
          ENNReal.continuous_ofReal.measurable.inv).aemeasurable
      calc ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              ∑' n : ℕ,
                ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
                  (ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) ^ qR *
                  (ENNReal.ofReal t)⁻¹ := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
            calc (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR *
                  (ENNReal.ofReal t)⁻¹
                ≤ (∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
                    (ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) ^ qR) *
                    (ENNReal.ofReal t)⁻¹ := mul_le_mul (hpt t ht) le_rfl zero_le zero_le
              _ = _ := ENNReal.tsum_mul_right.symm
        _ = ∑' n : ℕ, ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
                ((ENNReal.ofReal (a n * t) * (μ {x : α | a n * t < ‖G n x‖}) ^ (1 / p)) ^ qR *
                  (ENNReal.ofReal t)⁻¹) := by
            rw [lintegral_tsum hmeas_n]
            refine tsum_congr fun n => lintegral_congr fun t => by ring
        _ = ∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
              (eLorentzNorm (G n) p q μ) ^ qR := by
            refine tsum_congr fun n => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have hhh : Measurable (fun s : ℝ =>
                (ENNReal.ofReal s * (μ {x : α | s < ‖G n x‖}) ^ (1 / p)) ^ qR) :=
              (ENNReal.continuous_ofReal.measurable.mul
                ((eLorentzNorm_measurable_dist (G n) μ).pow_const (1 / p))).pow_const qR
            rw [lintegral_Ioi_scale_inv (ha_pos n) hhh, eLorentzNorm_finite_eq _ hp hq0 hqt,
              ← ENNReal.rpow_mul, one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR) * M ^ qR := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            have hGn := ENNReal.rpow_le_rpow (hG n) hqR_pos.le
            rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hρ0.le n) hqR_pos.le] at hGn
            calc ENNReal.ofReal ((a n) ^ (1 - r - qR)) * (eLorentzNorm (G n) p q μ) ^ qR
                ≤ ENNReal.ofReal ((a n) ^ (1 - r - qR)) *
                    (ENNReal.ofReal ((ρ ^ n) ^ qR) * M ^ qR) :=
                  mul_le_mul le_rfl hGn zero_le zero_le
              _ = ENNReal.ofReal ((a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR) * M ^ qR := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ = (∑' n : ℕ, ENNReal.ofReal ((a n) ^ (1 - r - qR) * (ρ ^ n) ^ qR)) * M ^ qR :=
            ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal C0 * M ^ qR := mul_le_mul hcoeff_sum le_rfl zero_le zero_le
    calc (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR *
            (ENNReal.ofReal t)⁻¹) ^ (1 / qR)
        ≤ (ENNReal.ofReal C0 * M ^ qR) ^ (1 / qR) := ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal (C0 ^ (1 / qR)) * M := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hC0.le (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one]

private lemma lintegral_mul_le_eLorentzNorm_top
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {p : ℝ} (hp1 : 1 < p)
    {k : α → ℝ≥0∞} (hk : Measurable k)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hkA : ∫⁻ y : α, k y ∂μ ≤ ENNReal.ofReal A)
    (hkB : ∀ y : α, k y ≤ ENNReal.ofReal B)
    {F : α → ℂ} (hF : Measurable F) :
    ∫⁻ y : α, k y * ENNReal.ofReal ‖F y‖ ∂μ ≤
      ENNReal.ofReal (A + B * (1 - (2 : ℝ) ^ (1 - p))⁻¹) * eLorentzNorm F p ⊤ μ := by
  have hp : 0 < p := by linarith
  set Kp := (1 - (2 : ℝ) ^ (1 - p))⁻¹
  have hKp_pos : 0 < Kp := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    exact inv_pos.mpr (sub_pos.mpr hq1)
  set M := eLorentzNorm F p ⊤ μ
  by_cases hMtop : M = ⊤
  · by_cases hAB0 : A + B * Kp = 0
    · have hB0 : B = 0 := by nlinarith
      have hk0 : ∀ y : α, k y = 0 := fun y => le_antisymm (by simpa [hB0] using hkB y) zero_le
      simp [hk0]
    · have hAB_pos : 0 < A + B * Kp := lt_of_le_of_ne (by positivity) (Ne.symm hAB0)
      rw [hMtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hAB_pos).ne']
      exact le_top
  · by_cases hM0 : M = 0
    · have hmeas0 : ∀ s : ℝ, 0 < s → μ {y : α | s < ‖F y‖} = 0 := by
        intro s hs
        have h1 : ENNReal.ofReal s * (μ {y : α | s < ‖F y‖}) ^ (1 / p) ≤ 0 := by
          rw [← hM0]; exact le_eLorentzNorm_top F hp μ hs
        have h2 : (μ {y : α | s < ‖F y‖}) ^ (1 / p) = 0 := by
          rcases mul_eq_zero.mp (le_antisymm h1 zero_le) with hs0 | hμ0
          · exact absurd hs0 (ENNReal.ofReal_pos.mpr hs).ne'
          · exact hμ0
        rw [← ENNReal.rpow_one (μ {y : α | s < ‖F y‖}), ← one_div_mul_cancel hp.ne',
          ENNReal.rpow_mul, h2, ENNReal.zero_rpow_of_pos hp]
      have hF0 : ∫⁻ y : α, ENNReal.ofReal ‖F y‖ ∂μ = 0 := by
        have h1 := lintegral_ofReal_norm_sub_eq (μ := μ) hF 0
        simp only [sub_zero] at h1
        rw [h1]
        have hcongr : ∫⁻ s in Ioi (0 : ℝ), μ {y : α | s < ‖F y‖} =
            ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) :=
          setLIntegral_congr_fun measurableSet_Ioi fun s hs => hmeas0 s hs
        rw [hcongr, lintegral_zero]
      have hle : ∫⁻ y : α, k y * ENNReal.ofReal ‖F y‖ ∂μ ≤ 0 := by
        calc ∫⁻ y : α, k y * ENNReal.ofReal ‖F y‖ ∂μ
            ≤ ∫⁻ y : α, ENNReal.ofReal B * ENNReal.ofReal ‖F y‖ ∂μ :=
              lintegral_mono fun y => mul_le_mul (hkB y) le_rfl zero_le zero_le
          _ = ENNReal.ofReal B * ∫⁻ y : α, ENNReal.ofReal ‖F y‖ ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = 0 := by rw [hF0, mul_zero]
      exact hle.trans zero_le
    · set lam := M.toReal
      have hlam : 0 < lam := ENNReal.toReal_pos hM0 hMtop
      have hM_eq : ENNReal.ofReal lam = M := ENNReal.ofReal_toReal hMtop
      have htail : ∫⁻ y : α, ENNReal.ofReal (‖F y‖ - lam) ∂μ ≤ M * ENNReal.ofReal Kp := by
        rw [lintegral_ofReal_norm_sub_eq hF lam]
        have hscale : ∫⁻ s in Ioi lam, μ {y : α | s < ‖F y‖} =
            ENNReal.ofReal lam * ∫⁻ u in Ioi (1 : ℝ), μ {y : α | lam * u < ‖F y‖} := by
          simpa only [mul_one] using
            lintegral_Ioi_mul_left (c := lam) (a := 1) hlam (eLorentzNorm_measurable_dist F μ)
        rw [hscale, hM_eq]
        refine mul_le_mul le_rfl ?_ zero_le zero_le
        calc ∫⁻ u in Ioi (1 : ℝ), μ {y : α | lam * u < ‖F y‖}
            ≤ ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-p)) := by
              refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
              have hu0 : 0 < u := lt_trans zero_lt_one hu
              have hleM : ENNReal.ofReal (lam * u) * (μ {x : α | lam * u < ‖F x‖}) ^ (1 / p) ≤ M :=
                le_eLorentzNorm_top F hp μ (mul_pos hlam hu0)
              have hpow := ENNReal.rpow_le_rpow hleM hp.le
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp.ne', ENNReal.rpow_one,
                ← hM_eq, ENNReal.ofReal_rpow_of_nonneg (mul_pos hlam hu0).le hp.le,
                ENNReal.ofReal_rpow_of_nonneg hlam.le hp.le] at hpow
              have hmul := mul_le_mul
                (le_refl (ENNReal.ofReal ((lam * u) ^ (-p)))) hpow zero_le zero_le
              have hinv : ENNReal.ofReal ((lam * u) ^ (-p)) * ENNReal.ofReal ((lam * u) ^ p) = 1 := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (mul_pos hlam hu0),
                  neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
              rw [← mul_assoc, hinv, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
              refine hmul.trans_eq ?_
              congr 1
              rw [Real.mul_rpow hlam.le hu0.le, Real.rpow_neg hlam.le]
              have hlp : lam ^ p ≠ 0 := by positivity
              field_simp
          _ ≤ ENNReal.ofReal Kp := lintegral_Ioi_one_rpow_neg_le hp1
      calc ∫⁻ y : α, k y * ENNReal.ofReal ‖F y‖ ∂μ
          ≤ ∫⁻ y : α, (k y * ENNReal.ofReal lam + k y * ENNReal.ofReal (‖F y‖ - lam)) ∂μ := by
            refine lintegral_mono fun y => ?_
            rw [← mul_add]
            refine mul_le_mul le_rfl ?_ zero_le zero_le
            rcases le_or_gt ‖F y‖ lam with hle | hgt
            · exact (ENNReal.ofReal_le_ofReal hle).trans (le_add_right le_rfl)
            · rw [← ENNReal.ofReal_add hlam.le (sub_nonneg.mpr hgt.le), add_sub_cancel]
        _ = (∫⁻ y : α, k y * ENNReal.ofReal lam ∂μ) +
              ∫⁻ y : α, k y * ENNReal.ofReal (‖F y‖ - lam) ∂μ :=
            lintegral_add_left (hk.mul measurable_const) _
        _ ≤ (∫⁻ y : α, k y ∂μ) * M +
              ENNReal.ofReal B * ∫⁻ y : α, ENNReal.ofReal (‖F y‖ - lam) ∂μ := by
            rw [lintegral_mul_const _ hk, hM_eq]
            refine add_le_add le_rfl ?_
            calc ∫⁻ y : α, k y * ENNReal.ofReal (‖F y‖ - lam) ∂μ
                ≤ ∫⁻ y : α, ENNReal.ofReal B * ENNReal.ofReal (‖F y‖ - lam) ∂μ :=
                  lintegral_mono fun y => mul_le_mul (hkB y) le_rfl zero_le zero_le
              _ = ENNReal.ofReal B * ∫⁻ y : α, ENNReal.ofReal (‖F y‖ - lam) ∂μ :=
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal A * M + ENNReal.ofReal B * (M * ENNReal.ofReal Kp) :=
            add_le_add (mul_le_mul hkA le_rfl zero_le zero_le)
              (mul_le_mul le_rfl htail zero_le zero_le)
        _ = ENNReal.ofReal (A + B * Kp) * M := by
            rw [ENNReal.ofReal_add hA (by positivity), ENNReal.ofReal_mul hB]
            ring

private def householderEquiv {d : ℕ} (u v : Space d) (huv : ‖u‖ = ‖v‖) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  if h : u = v then
    LinearIsometryEquiv.refl ℝ (Space d)
  else
    let w : Space d := (‖u - v‖)⁻¹ • (u - v)
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have hww : inner ℝ w w = 1 := by
      rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    let f : Space d →ₗ[ℝ] Space d :=
      { toFun := fun x => x - (2 * inner ℝ x w) • w
        map_add' := fun x y => by
          rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, smul_sub]
          congr 1
          calc (2 * (c * inner ℝ x w)) • w
              = (c * (2 * inner ℝ x w)) • w := by congr 1; ring
            _ = c • ((2 * inner ℝ x w) • w) := mul_smul c (2 * inner ℝ x w) w }
    have hf_invol : ∀ x : Space d, f (f x) = x := fun x => by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww, mul_one]
      have h1 : 2 * (inner ℝ x w - 2 * inner ℝ x w) = -(2 * inner ℝ x w) := by ring
      rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x : Space d, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hw_norm, mul_one,
          sq_abs]
        ring
      have h1 : (‖f x‖ - ‖x‖) * (‖f x‖ + ‖x‖) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with hsub | hadd
      · linarith
      · linarith [norm_nonneg (f x), norm_nonneg x]
    { toLinearEquiv := LinearEquiv.ofLinear f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
      norm_map' := hf_norm }

private lemma householderEquiv_apply {d : ℕ} (u v : Space d) (huv : ‖u‖ = ‖v‖) :
    householderEquiv u v huv u = v := by
  unfold householderEquiv
  split_ifs with h
  · simp [h]
  · change u - (2 * inner ℝ u ((‖u - v‖)⁻¹ • (u - v))) • ((‖u - v‖)⁻¹ • (u - v)) = v
    have hne : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hinner : 2 * inner ℝ u (u - v) = ‖u - v‖ ^ 2 := by
      have hsq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [congrArg (· ^ 2) huv]
    have hcoeff : 2 * inner ℝ u ((‖u - v‖)⁻¹ • (u - v)) = ‖u - v‖ := by
      rw [inner_smul_right]
      have h1 : 2 * ((‖u - v‖)⁻¹ * inner ℝ u (u - v)) = (‖u - v‖)⁻¹ * (2 * inner ℝ u (u - v)) := by
        ring
      rw [h1, hinner, sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hcoeff, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_sub_cancel]

private lemma householderEquiv_invol {d : ℕ} (u v : Space d) (huv : ‖u‖ = ‖v‖) (x : Space d) :
    householderEquiv u v huv (householderEquiv u v huv x) = x := by
  unfold householderEquiv
  split_ifs with h
  · simp
  · set w : Space d := (‖u - v‖)⁻¹ • (u - v)
    have hne : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hne
    have hww : inner ℝ w w = 1 := by
      rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    change (x - (2 * inner ℝ x w) • w) -
      (2 * inner ℝ (x - (2 * inner ℝ x w) • w) w) • w = x
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww, mul_one]
    have h1 : 2 * (inner ℝ x w - 2 * inner ℝ x w) = -(2 * inner ℝ x w) := by ring
    rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma telescoping_partition_sum {α : Type*} (n : ℕ) (b : ℕ → α → ℝ) (x : α) :
    (∑ i ∈ Finset.range n, (∏ j ∈ Finset.range i, (1 - b j x)) * b i x) +
      (∏ i ∈ Finset.range n, (1 - b i x)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    linarith

private lemma integral_comp_smul_space {d : ℕ} (f : Space d → ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ x : Space d, f (t • x) = (((t ^ d)⁻¹ : ℝ) : ℂ) * ∫ y : Space d, f y := by
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hmeas_smul : Measurable (fun x : Space d => t • x) :=
    (continuous_const_smul t).measurable
  have hmap : Measure.map (fun x : Space d => t • x) (volume : Measure (Space d)) =
      ENNReal.ofReal ((t ^ d)⁻¹) • (volume : Measure (Space d)) := by
    ext s hs
    rw [Measure.map_apply hmeas_smul hs,
      (volume : Measure (Space d)).addHaar_preimage_smul ht.ne', hdim,
      abs_of_pos (inv_pos.mpr (pow_pos ht d)), Measure.smul_apply, smul_eq_mul]
  by_cases hf : AEStronglyMeasurable f volume
  · have hf' : AEStronglyMeasurable f (Measure.map (fun x : Space d => t • x) volume) := by
      refine ⟨hf.mk f, hf.stronglyMeasurable_mk, ?_⟩
      rw [Filter.EventuallyEq, ae_iff, hmap, Measure.smul_apply, smul_eq_mul,
        show (volume : Measure (Space d)) {x : Space d | ¬ f x = hf.mk f x} = 0 from
          ae_iff.mp hf.ae_eq_mk, mul_zero]
    have hint := MeasureTheory.integral_map hmeas_smul.aemeasurable hf'
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ht.le d)),
      Complex.real_smul] at hint
    exact hint.symm
  · have hfe_not : ¬ AEStronglyMeasurable (fun x : Space d => f (t • x)) volume := by
      intro hfe
      have hsm : StronglyMeasurable (fun y : Space d => hfe.mk (fun x => f (t • x)) (t⁻¹ • y)) :=
        hfe.stronglyMeasurable_mk.comp_measurable (continuous_const_smul t⁻¹).measurable
      have hae : f =ᵐ[volume] fun y : Space d => hfe.mk (fun x => f (t • x)) (t⁻¹ • y) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {y : Space d | ¬ f y = hfe.mk (fun x => f (t • x)) (t⁻¹ • y)} =
            ((t⁻¹ : ℝ) • ·) ⁻¹' {x : Space d | ¬ f (t • x) = hfe.mk (fun z => f (t • z)) x} := by
          ext y
          simp [smul_smul, mul_inv_cancel₀ ht.ne']
        rw [hsub, (volume : Measure (Space d)).addHaar_preimage_smul (inv_ne_zero ht.ne'),
          show (volume : Measure (Space d))
            {x : Space d | ¬ f (t • x) = hfe.mk (fun z => f (t • z)) x} = 0 from
            ae_iff.mp hfe.ae_eq_mk, mul_zero]
      exact hf ⟨_, hsm, hae⟩
    rw [integral_undef (fun h => hfe_not h.aestronglyMeasurable),
      integral_undef (fun h => hf h.aestronglyMeasurable), mul_zero]

private lemma fourierTransform_comp_smul {d : ℕ} (f : Space d → ℂ) {t : ℝ} (ht : 0 < t)
    (ξ : Space d) :
    fourierTransform (fun x : Space d => f (t • x)) ξ =
      (((t ^ d)⁻¹ : ℝ) : ℂ) * fourierTransform f (t⁻¹ • ξ) := by
  unfold fourierTransform
  have heq : (fun x : Space d => f (t • x) * ePhase (-inner ℝ x ξ)) =
      fun x => f (t • x) * ePhase (-inner ℝ (t • x) (t⁻¹ • ξ)) := by
    ext x
    have hinner : inner ℝ (t • x) (t⁻¹ • ξ) = inner ℝ x ξ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
        mul_inv_cancel₀ ht.ne', one_mul]
    rw [hinner]
  rw [heq]
  exact integral_comp_smul_space (fun y : Space d => f y * ePhase (-inner ℝ y (t⁻¹ • ξ))) ht

private lemma radialMultiplierDilatedOp_comp_inv_smul {d : ℕ} (m₀ : ℝ → ℂ) {t : ℝ} (ht : 0 < t)
    (g : 𝓢(Space d, ℂ)) (x : Space d) :
    radialMultiplierDilatedOp m₀ t g (t⁻¹ • x) =
      invFourierTransform (fun ξ => m₀ (t * ‖ξ‖) * fourierTransform (fun y => g y) ξ) x := by
  unfold radialMultiplierDilatedOp invFourierTransform
  have hft : ∀ η : Space d,
      m₀ ‖η‖ * fourierTransform (fun y => g (t • y)) η * ePhase (inner ℝ (t⁻¹ • x) η) =
        (((t ^ d)⁻¹ : ℝ) : ℂ) *
          (m₀ (t * ‖t⁻¹ • η‖) * fourierTransform (fun y => g y) (t⁻¹ • η) *
            ePhase (inner ℝ x (t⁻¹ • η))) := by
    intro η
    rw [fourierTransform_comp_smul (fun y => g y) ht η]
    have hnorm : t * ‖t⁻¹ • η‖ = ‖η‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
        ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    have hinner : inner ℝ (t⁻¹ • x) η = inner ℝ x (t⁻¹ • η) := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hnorm, hinner]
    ring
  simp_rw [hft]
  rw [integral_const_mul,
    integral_comp_smul_space
      (fun ξ : Space d => m₀ (t * ‖ξ‖) * fourierTransform (fun y => g y) ξ * ePhase (inner ℝ x ξ))
      (inv_pos.mpr ht),
    inv_pow, inv_inv, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos ht d).ne',
    Complex.ofReal_one, one_mul]

private lemma eLorentzNorm_radialMultiplierDilatedOp {d : ℕ} (m₀ : ℝ → ℂ) {t : ℝ} (ht : 0 < t)
    (g : 𝓢(Space d, ℂ)) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) :
    ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume =
      eLorentzNorm
        (invFourierTransform (fun ξ => m₀ (t * ‖ξ‖) * fourierTransform (fun y => g y) ξ))
        p q volume := by
  have heq : invFourierTransform (fun ξ => m₀ (t * ‖ξ‖) * fourierTransform (fun y => g y) ξ) =
      fun x : Space d => radialMultiplierDilatedOp m₀ t g (t⁻¹ • x) :=
    funext fun x => (radialMultiplierDilatedOp_comp_inv_smul m₀ ht g x).symm
  rw [heq, eLorentzNorm_comp_smul _ (inv_pos.mpr ht) hp q]
  have hexp : (t⁻¹) ^ (-(d : ℝ) / p) = t ^ ((d : ℝ) / p) := by
    rw [Real.inv_rpow ht.le, neg_div, Real.rpow_neg ht.le, inv_inv]
  rw [hexp]

/-! ### Section 9.1 Building Blocks: Marcinkiewicz–Lorentz Interpolation & Weak Radial Pairing -/

private lemma lintegral_Ioo_zero_one_rpow_le {β : ℝ} (hβ : -1 < β) :
    ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ β) ≤
      ENNReal.ofReal ((2 : ℝ) ^ |β| * (1 - (2 : ℝ) ^ (-(1 + β)))⁻¹) := by
  have hcover : Ioo (0 : ℝ) 1 ⊆
      ⋃ n : ℕ, Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))) := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have hv1 : v < 1 := hv.2
    have hpow_ge : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih => rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    have hex : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) < v := by
      obtain ⟨K, hK⟩ := exists_nat_gt v⁻¹
      refine ⟨K, ?_⟩
      have h1 : v⁻¹ < (2 : ℝ) ^ K := lt_of_lt_of_le hK (hpow_ge K)
      rw [zpow_neg, zpow_natCast]
      exact (inv_lt_comm₀ (pow_pos (by norm_num) K) hv0).mpr h1
    classical
    let m := Nat.find hex
    have hm_spec : (2 : ℝ) ^ (-(m : ℤ)) < v := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0; rw [h0] at hm_spec; simp at hm_spec; linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hle : v ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      by_contra hgt; push_neg at hgt
      have hnm : n < Nat.find hex := by change n < m; rw [hn]; exact Nat.lt_succ_self n
      exact Nat.find_min hex hnm hgt
    refine Set.mem_iUnion.mpr ⟨n, ?_, hle⟩
    simpa [hn] using hm_spec
  have hmeas : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) ≤
      Measure.sum (fun n : ℕ =>
        (volume : Measure ℝ).restrict (Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))))) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
    calc volume (s ∩ Ioo (0 : ℝ) 1)
        ≤ volume (⋃ n : ℕ, s ∩ Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))) := by
          refine measure_mono fun v ⟨hvs, hv⟩ => ?_
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcover hv)
          exact Set.mem_iUnion.mpr ⟨n, hvs, hn⟩
      _ ≤ ∑' n : ℕ, volume (s ∩ Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))) :=
          measure_iUnion_le _
      _ = ∑' n : ℕ, ((volume : Measure ℝ).restrict
            (Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))))) s :=
          tsum_congr fun n => (Measure.restrict_apply hs).symm
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(1 + β)) := by positivity
  have hq1 : (2 : ℝ) ^ (-(1 + β)) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  calc ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ β)
      ≤ ∫⁻ v, ENNReal.ofReal (v ^ β)
          ∂Measure.sum (fun n : ℕ =>
            (volume : Measure ℝ).restrict (Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))))) :=
        lintegral_mono' hmeas le_rfl
    _ = ∑' n : ℕ, ∫⁻ v in Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))), ENNReal.ofReal (v ^ β) :=
        lintegral_sum_measure _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ |β| * ((2 : ℝ) ^ (-(1 + β))) ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hlen : (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
          linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n + 1 : ℤ))]
        have hshell : ∀ v ∈ Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))),
            v ^ β ≤ (2 : ℝ) ^ |β| * ((2 : ℝ) ^ (-(n : ℤ))) ^ β := by
          intro v hv
          have hv0 : 0 < v := lt_trans (zpow_pos (by norm_num) _) hv.1
          rcases le_or_gt 0 β with hβ0 | hβ0
          · have h1 : v ^ β ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ β := Real.rpow_le_rpow hv0.le hv.2 hβ0
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ |β| := Real.one_le_rpow (by norm_num) (abs_nonneg β)
            nlinarith [Real.rpow_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℤ))).le β]
          · have h1 : v ^ β ≤ ((2 : ℝ) ^ (-(n + 1 : ℤ))) ^ β :=
              Real.rpow_le_rpow_of_nonpos (zpow_pos (by norm_num) _) hv.1.le hβ0.le
            have h2 : (2 : ℝ) ^ (-(n + 1 : ℤ)) = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ (-(n : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            rw [h2, Real.mul_rpow (zpow_pos (by norm_num) _).le (zpow_pos (by norm_num) _).le] at h1
            have h3 : ((2 : ℝ) ^ (-1 : ℤ)) ^ β = (2 : ℝ) ^ |β| := by
              rw [zpow_neg_one, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), abs_of_neg hβ0]
            rwa [h3] at h1
        have hprod_eq : ((2 : ℝ) ^ (-(n : ℤ))) ^ β * (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ (-(1 + β))) ^ n := by
          rw [← Real.rpow_intCast (2 : ℝ) (-(n : ℤ)),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 + β))) n,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        calc ∫⁻ v in Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))), ENNReal.ofReal (v ^ β)
            ≤ ∫⁻ _ in Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))),
                ENNReal.ofReal ((2 : ℝ) ^ |β| * ((2 : ℝ) ^ (-(n : ℤ))) ^ β) :=
              lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
                ENNReal.ofReal_le_ofReal (hshell v hv))
          _ = ENNReal.ofReal ((2 : ℝ) ^ |β| * ((2 : ℝ) ^ (-(n : ℤ))) ^ β) *
                volume (Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ |β| * ((2 : ℝ) ^ (-(n : ℤ))) ^ β) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) := by
              rw [Real.volume_Ioc]
              exact mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hlen) zero_le zero_le
          _ = ENNReal.ofReal ((2 : ℝ) ^ |β| * ((2 : ℝ) ^ (-(1 + β))) ^ n) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, hprod_eq]
    _ = ENNReal.ofReal ((2 : ℝ) ^ |β|) * ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(1 + β))) ^ n) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ |β|)]
        exact ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ |β|) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 + β)))⁻¹) :=
        mul_le_mul le_rfl (tsum_ofReal_pow_le_inv hq0 hq1) zero_le zero_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ |β| * (1 - (2 : ℝ) ^ (-(1 + β)))⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_Ioo_zero_mul_left {c : ℝ} (hc : 0 < c) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ s in Ioo (0 : ℝ) c, h s = ENNReal.ofReal c * ∫⁻ u in Ioo (0 : ℝ) 1, h (c * u) := by
  let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  let μ₂ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) c)
  have hcmul : Measurable (fun u : ℝ => c * u) := (continuous_const.mul continuous_id).measurable
  have hmap : Measure.map (fun u : ℝ => c * u) μ₁ = ENNReal.ofReal c⁻¹ • μ₂ := by
    ext s hs
    rw [Measure.map_apply hcmul hs, Measure.restrict_apply (hcmul hs),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hset : (fun u : ℝ => c * u) ⁻¹' s ∩ Ioo (0 : ℝ) 1 = (c • ·) ⁻¹' (s ∩ Ioo (0 : ℝ) c) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, smul_eq_mul]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, mul_pos hc h2, by nlinarith⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, ?_⟩⟩
      · exact lt_of_mul_lt_mul_left (by simpa [mul_zero] using h2 : c * 0 < c * u) hc.le
      · exact lt_of_mul_lt_mul_left (by simpa [mul_one] using h3 : c * u < c * 1) hc.le
    rw [hset, (volume : Measure ℝ).addHaar_preimage_smul hc.ne']
    simp [abs_of_pos (inv_pos.mpr hc)]
  have h1 : ENNReal.ofReal c⁻¹ * ∫⁻ s, h s ∂μ₂ = ∫⁻ u, h (c * u) ∂μ₁ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hh hcmul]
  have h2 : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ s, h s ∂μ₂) =
      ENNReal.ofReal c * ∫⁻ u, h (c * u) ∂μ₁ := by rw [h1]
  have hcc : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hcc, one_mul] at h2
  exact h2

/-- **Section 9.1(iii), eq. (9.1) — Marcinkiewicz–Lorentz real interpolation**:
If a sublinear operator `𝒜` maps `L^1(μ) → L^1(ν)` with norm `≤ A` and `L^u(μ) → L^u(ν)`
with norm `≤ B` (`1 < p < u`), then `𝒜` maps `L^{p,q}(μ) → L^{p,q}(ν)` with norm
`≲_{p,u} A^θ B^{1-θ}` for all `p ≤ q ≤ ∞`, where `θ = (1/p - 1/u) / (1 - 1/u)`. -/
private lemma eLorentzNorm_marcinkiewicz_interp
    {p u : ℝ} (hp1 : 1 < p) (hpu : p < u)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q) :
    let θ : ℝ := (1 / p - 1 / u) / (1 - 1 / u)
    ∃ C : ℝ, 0 < C ∧
      ∀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
        {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
        {A B : ℝ}, 0 < A → 0 < B →
        ∀ (𝒜 : (α → ℂ) → (β → ℂ)),
          (∀ f : α → ℂ, Measurable f → Measurable (𝒜 f)) →
          (∀ f₁ f₂ : α → ℂ, Integrable f₁ μ → Integrable f₂ μ →
            ∀ y, ‖𝒜 (fun x => f₁ x + f₂ x) y‖ ≤ ‖𝒜 f₁ y‖ + ‖𝒜 f₂ y‖) →
          (∀ f : α → ℂ, Measurable f → Integrable f μ → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
            (∫⁻ y : β, ENNReal.ofReal ‖𝒜 f y‖ ∂ν) ≤
              ENNReal.ofReal A * ∫⁻ x : α, ENNReal.ofReal ‖f x‖ ∂μ) →
          (∀ f : α → ℂ, Measurable f → Integrable f μ → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
            (∫⁻ y : β, ENNReal.ofReal ‖𝒜 f y‖ ^ u ∂ν) ≤
              ENNReal.ofReal (B ^ u) * ∫⁻ x : α, ENNReal.ofReal ‖f x‖ ^ u ∂μ) →
          ∀ {F : α → ℂ}, Measurable F → Integrable F μ → (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) →
            eLorentzNorm (𝒜 F) p q ν ≤
              ENNReal.ofReal (C * A ^ θ * B ^ (1 - θ)) * eLorentzNorm F p q μ := by
  intro θ
  have hp : 0 < p := by linarith
  have hu1 : 1 < u := lt_trans hp1 hpu
  have hu0 : 0 < u := by linarith
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  -- Integrable weight `w(v)` on `(0, ∞)`: `v^{u - 1 - p}` on `(0, 1]` and `v^{-p}` on `(1, ∞)`
  let w : ℝ → ℝ≥0∞ := fun v =>
    if v ≤ 1 then ENNReal.ofReal (v ^ (u - 1 - p)) else ENNReal.ofReal (v ^ (-p))
  have hw_meas : Measurable w :=
    Measurable.ite measurableSet_Iic
      (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (u - 1 - p)))
      (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-p)))
  set K_lo : ℝ := (2 : ℝ) ^ |u - 1 - p| * (1 - (2 : ℝ) ^ (-(u - p)))⁻¹
  set K_hi : ℝ := (1 - (2 : ℝ) ^ (1 - p))⁻¹
  have hK_lo_pos : 0 < K_lo := by
    have hq1 : (2 : ℝ) ^ (-(u - p)) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (-(u - p)))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    positivity
  have hK_hi_pos : 0 < K_hi := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    exact inv_pos.mpr (sub_pos.mpr hq1)
  set W : ℝ≥0∞ := ∫⁻ v in Ioi (0 : ℝ), w v
  have hW_le : W ≤ ENNReal.ofReal (K_lo + K_hi) := by
    have hmeas : (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) ≤
        (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) +
        (volume : Measure ℝ).restrict {(1 : ℝ)} +
        (volume : Measure ℝ).restrict (Ioi (1 : ℝ)) := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [add_apply, add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs,
        Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hsub : s ∩ Ioi (0 : ℝ) ⊆ (s ∩ Ioo (0 : ℝ) 1) ∪ (s ∩ {(1 : ℝ)}) ∪ (s ∩ Ioi (1 : ℝ)) := by
        intro v ⟨hvs, hv0⟩
        rcases lt_trichotomy v 1 with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hvs, hv0, hlt⟩)
        · exact Or.inl (Or.inr ⟨hvs, rfl⟩)
        · exact Or.inr ⟨hvs, hgt⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    have h1 : ∫⁻ v in Ioo (0 : ℝ) 1, w v ≤ ENNReal.ofReal K_lo := by
      have hcongr : ∫⁻ v in Ioo (0 : ℝ) 1, w v = ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1 - p)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun v hv => by simp [w, hv.2.le]
      rw [hcongr]
      have hle := lintegral_Ioo_zero_one_rpow_le (β := u - 1 - p) (by linarith)
      have heq : 1 + (u - 1 - p) = u - p := by ring
      rwa [heq] at hle
    have h2 : ∫⁻ v in {(1 : ℝ)}, w v = 0 := by simp [Measure.restrict_singleton]
    have h3 : ∫⁻ v in Ioi (1 : ℝ), w v ≤ ENNReal.ofReal K_hi := by
      have hcongr : ∫⁻ v in Ioi (1 : ℝ), w v = ∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (v ^ (-p)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun v hv => by simp [w, not_le.mpr hv]
      rw [hcongr]
      exact lintegral_Ioi_one_rpow_neg_le hp1
    calc W ≤ ∫⁻ v, w v ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) +
            (volume : Measure ℝ).restrict {(1 : ℝ)} + (volume : Measure ℝ).restrict (Ioi (1 : ℝ))) :=
          lintegral_mono' hmeas le_rfl
      _ = (∫⁻ v in Ioo (0 : ℝ) 1, w v) + (∫⁻ v in {(1 : ℝ)}, w v) + (∫⁻ v in Ioi (1 : ℝ), w v) := by
          rw [lintegral_add_measure, lintegral_add_measure]
      _ ≤ ENNReal.ofReal K_lo + 0 + ENNReal.ofReal K_hi := by
          rw [h2]; exact add_le_add (add_le_add h1 le_rfl) h3
      _ = ENNReal.ofReal (K_lo + K_hi) := by
          rw [add_zero, ENNReal.ofReal_add hK_lo_pos.le hK_hi_pos.le]
  have hW_ne_top : W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW_le
  -- Constant `C_pre` before taking `1/p`-th root
  set C_pre : ℝ := 2 * (2 ^ (p + 1 + |u - 1 - p|) + 1) + 4 ^ u
  have hC_pre_pos : 0 < C_pre := by positivity
  set C_tot : ℝ := (C_pre * (K_lo + K_hi)) ^ (1 / p)
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro α β _ _ μ ν _ _ A B hA hB 𝒜 h𝒜_meas h𝒜_sub h𝒜_1 h𝒜_u F hF hF_int hF_bdd
  set s : ℝ := (A / B ^ u) ^ (1 / (u - 1))
  have hs : 0 < s := by positivity
  -- Key exponent identities: `A * s^{1 - p} = B^u * s^{u - p} = (A^θ * B^{1-θ})^p`
  have hexp_A : A * s ^ (1 - p) = (A ^ θ * B ^ (1 - θ)) ^ p := by
    have hu1_ne : u - 1 ≠ 0 := by linarith
    have h1 : A * s ^ (1 - p) = A ^ (1 + (1 - p) / (u - 1)) * B ^ (-(u * (1 - p) / (u - 1))) := by
      have hs_eq : s ^ (1 - p) = A ^ ((1 - p) / (u - 1)) * B ^ (-(u * (1 - p) / (u - 1))) := by
        dsimp only [s]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ A / B ^ u),
          Real.div_rpow hA.le (by positivity : (0 : ℝ) ≤ B ^ u),
          ← Real.rpow_mul hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le]
        congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hs_eq, ← mul_assoc]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA]
    have h2 : (A ^ θ * B ^ (1 - θ)) ^ p = A ^ (θ * p) * B ^ ((1 - θ) * p) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le]
    have hθ1 : θ * p = 1 + (1 - p) / (u - 1) := by
      simp only [θ]; field_simp [hp.ne', hu0.ne', hu1_ne]; ring
    have hθ2 : (1 - θ) * p = -(u * (1 - p) / (u - 1)) := by
      simp only [θ]; field_simp [hp.ne', hu0.ne', hu1_ne]; ring
    rw [h1, h2, hθ1, hθ2]
  have hexp_B : B ^ u * s ^ (u - p) = (A ^ θ * B ^ (1 - θ)) ^ p := by
    have hu1_ne : u - 1 ≠ 0 := by linarith
    have hs_eq : s ^ (u - 1) = A / B ^ u := by
      simp only [s, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ A / B ^ u),
        one_div_mul_cancel hu1_ne, Real.rpow_one]
    have h1 : B ^ u * s ^ (u - p) = A * s ^ (1 - p) := by
      have hsp : s ^ (u - p) = s ^ (u - 1) * s ^ (1 - p) := by
        rw [← Real.rpow_add hs]; congr 1; ring
      rw [hsp, hs_eq, ← mul_assoc, mul_div_cancel₀ _ (by positivity : B ^ u ≠ 0)]
    rw [h1, hexp_A]
  set M_AB : ℝ := A ^ θ * B ^ (1 - θ)
  have hM_AB_pos : 0 < M_AB := by positivity
  set ϕ : ℝ → ℝ≥0∞ := fun τ => (ENNReal.ofReal τ) ^ p * μ {x : α | τ < ‖F x‖}
  have hϕ_meas : Measurable ϕ :=
    (ENNReal.continuous_ofReal.measurable.pow_const p).mul (eLorentzNorm_measurable_dist F μ)
  -- Key pointwise distribution bound for all `t > 0`!
  have hdist : ∀ t : ℝ, 0 < t →
      (ENNReal.ofReal t) ^ p * ν {y : β | t < ‖𝒜 F y‖} ≤
        ENNReal.ofReal (C_pre * M_AB ^ p) *
          ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (s * t * v) := by
    intro t ht
    set lam := s * t
    have hlam : 0 < lam := mul_pos hs ht
    let S_hi : Set α := {x : α | lam < ‖F x‖}
    have hS_hi : MeasurableSet S_hi := measurableSet_lt measurable_const hF.norm
    let F_hi : α → ℂ := S_hi.indicator F
    let F_lo : α → ℂ := S_hiᶜ.indicator F
    have hF_hi_meas : Measurable F_hi := hF.indicator hS_hi
    have hF_lo_meas : Measurable F_lo := hF.indicator hS_hi.compl
    have hF_hi_int : Integrable F_hi μ := hF_int.indicator hS_hi
    have hF_lo_int : Integrable F_lo μ := hF_int.indicator hS_hi.compl
    have hF_hi_bdd : ∃ M : ℝ, ∀ x, ‖F_hi x‖ ≤ M := by
      obtain ⟨M, hM⟩ := hF_bdd
      exact ⟨max M 0, fun x => by by_cases hx : x ∈ S_hi <;> simp [F_hi, hx, (hM x).trans (le_max_left _ _)]⟩
    have hF_lo_bdd : ∃ M : ℝ, ∀ x, ‖F_lo x‖ ≤ M := by
      obtain ⟨M, hM⟩ := hF_bdd
      exact ⟨max M 0, fun x => by by_cases hx : x ∈ S_hi <;> simp [F_lo, hx, (hM x).trans (le_max_left _ _)]⟩
    have hF_sum : (fun x : α => F_hi x + F_lo x) = F := by
      ext x; by_cases hx : x ∈ S_hi <;> simp [F_hi, F_lo, hx]
    have hsub : {y : β | t < ‖𝒜 F y‖} ⊆
        {y : β | t / 2 < ‖𝒜 F_hi y‖} ∪ {y : β | t / 2 < ‖𝒜 F_lo y‖} := by
      intro y hy
      simp only [Set.mem_setOf_eq, Set.mem_union] at hy ⊢
      by_contra h; push_neg at h
      have htri : ‖𝒜 F y‖ ≤ ‖𝒜 F_hi y‖ + ‖𝒜 F_lo y‖ := by
        rw [← hF_sum]; exact h𝒜_sub F_hi F_lo hF_hi_int hF_lo_int y
      linarith
    have hν_le : ν {y : β | t < ‖𝒜 F y‖} ≤
        ν {y : β | t / 2 < ‖𝒜 F_hi y‖} + ν {y : β | t / 2 < ‖𝒜 F_lo y‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    -- 1. High part via `L^1` Markov
    have hmarkov1 : ENNReal.ofReal (t / 2) * ν {y : β | t / 2 < ‖𝒜 F_hi y‖} ≤
        ENNReal.ofReal A * ∫⁻ x : α, ENNReal.ofReal ‖F_hi x‖ ∂μ := by
      have hm_hi : MeasurableSet {y : β | t / 2 < ‖𝒜 F_hi y‖} :=
        measurableSet_lt measurable_const (h𝒜_meas F_hi hF_hi_meas).norm
      calc ENNReal.ofReal (t / 2) * ν {y : β | t / 2 < ‖𝒜 F_hi y‖}
          = ∫⁻ _ in {y : β | t / 2 < ‖𝒜 F_hi y‖}, ENNReal.ofReal (t / 2) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in {y : β | t / 2 < ‖𝒜 F_hi y‖}, ENNReal.ofReal ‖𝒜 F_hi y‖ ∂ν :=
            lintegral_mono_ae ((ae_restrict_mem hm_hi).mono fun y hy => ENNReal.ofReal_le_ofReal (le_of_lt hy))
        _ ≤ ∫⁻ y : β, ENNReal.ofReal ‖𝒜 F_hi y‖ ∂ν := setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal A * ∫⁻ x : α, ENNReal.ofReal ‖F_hi x‖ ∂μ := h𝒜_1 F_hi hF_hi_meas hF_hi_int hF_hi_bdd
    have hF_hi_int : ∫⁻ x : α, ENNReal.ofReal ‖F_hi x‖ ∂μ =
        ENNReal.ofReal lam * μ {x : α | lam < ‖F x‖} +
          ENNReal.ofReal lam * ∫⁻ v in Ioi (1 : ℝ), μ {x : α | lam * v < ‖F x‖} := by
      have hpt : ∀ x : α, ENNReal.ofReal ‖F_hi x‖ =
          S_hi.indicator (fun _ => ENNReal.ofReal lam) x + ENNReal.ofReal (‖F x‖ - lam) := by
        intro x
        by_cases hx : x ∈ S_hi
        · have hlt : lam < ‖F x‖ := hx
          simp only [F_hi, Set.indicator_of_mem hx]
          rw [← ENNReal.ofReal_add hlam.le (sub_nonneg.mpr hlt.le), add_sub_cancel]
        · have hle : ‖F x‖ ≤ lam := not_lt.mp hx
          simp only [F_hi, Set.indicator_of_notMem hx, norm_zero, ENNReal.ofReal_zero, zero_add]
          exact (ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle)).symm
      simp_rw [hpt]
      rw [lintegral_add_left (measurable_const.indicator hS_hi),
        lintegral_indicator hS_hi, setLIntegral_const,
        lintegral_ofReal_norm_sub_eq hF lam]
      have hscale := lintegral_Ioi_mul_left (c := lam) (a := 1) hlam (eLorentzNorm_measurable_dist F μ)
      simpa only [mul_one] using congrArg (ENNReal.ofReal lam * μ S_hi + ·) hscale
    have hhi_bound : (ENNReal.ofReal t) ^ p * ν {y : β | t / 2 < ‖𝒜 F_hi y‖} ≤
        ENNReal.ofReal (2 * (2 ^ (p + 1 + |u - 1 - p|) + 1) * M_AB ^ p) *
          ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v) := by
      have ht2ne0 : ENNReal.ofReal (t / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos ht)).ne'
      have hν1 : ν {y : β | t / 2 < ‖𝒜 F_hi y‖} ≤
          ENNReal.ofReal (2 * A * lam / t) *
            (μ {x : α | lam < ‖F x‖} + ∫⁻ v in Ioi (1 : ℝ), μ {x : α | lam * v < ‖F x‖}) := by
        have h1 := mul_le_mul (le_refl (ENNReal.ofReal (t / 2))⁻¹) hmarkov1 zero_le zero_le
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht2ne0 ENNReal.ofReal_ne_top, one_mul,
          hF_hi_int, ← mul_add, ← mul_assoc, ← mul_assoc,
          mul_assoc (ENNReal.ofReal (t / 2))⁻¹ (ENNReal.ofReal A), ← ENNReal.ofReal_mul hA.le] at h1
        refine h1.trans_eq ?_
        congr 1
        rw [← ENNReal.ofReal_inv_of_pos (half_pos ht), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      -- Bound boundary term `ϕ lam` by `2^{p + 1 + |u - 1 - p|} * ∫_{Ioo 0 1} w v * ϕ (lam * v)`
      have hbdry : ϕ lam ≤
          ENNReal.ofReal ((2 : ℝ) ^ (p + 1 + |u - 1 - p|)) * ∫⁻ v in Ioo (0 : ℝ) 1, w v * ϕ (lam * v) := by
        have hsub_Ioo : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := fun v hv => ⟨lt_trans (by norm_num) hv.1, hv.2⟩
        have hpt_b : ∀ v ∈ Ioo (1 / 2 : ℝ) 1,
            ϕ lam ≤ ENNReal.ofReal ((2 : ℝ) ^ (p + |u - 1 - p|)) * (w v * ϕ (lam * v)) := by
          intro v hv
          have hv0 : 0 < v := lt_trans (by norm_num) hv.1
          have hlv : lam * v < lam := by nlinarith [hv.2]
          have hμ_le : μ {x : α | lam < ‖F x‖} ≤ μ {x : α | lam * v < ‖F x‖} :=
            measure_mono fun x hx => lt_trans hlv hx
          have hpow1 : lam ^ p ≤ (2 : ℝ) ^ p * (lam * v) ^ p := by
            rw [Real.mul_rpow hlam.le hv0.le, ← mul_assoc, mul_comm ((2 : ℝ) ^ p), mul_assoc]
            have h2v : (1 : ℝ) ≤ (2 : ℝ) ^ p * v ^ p := by
              rw [← Real.mul_rpow (by norm_num) hv0.le]
              exact Real.one_le_rpow (by linarith [hv.1]) hp.le
            nlinarith [Real.rpow_nonneg hlam.le p]
          have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ |u - 1 - p| * v ^ (u - 1 - p) := by
            rcases le_or_gt 0 (u - 1 - p) with hge | hlt
            · rw [abs_of_nonneg hge, ← Real.mul_rpow (by norm_num) hv0.le]
              exact Real.one_le_rpow (by linarith [hv.1]) hge
            · have hv_ge : (1 : ℝ) ≤ v ^ (u - 1 - p) := by
                have := Real.rpow_le_rpow_of_nonpos hv0 hv.2.le hlt.le
                simpa using this
              have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ |u - 1 - p| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
              nlinarith
          simp only [ϕ, w, if_pos hv.2.le]
          rw [ENNReal.ofReal_rpow_of_nonneg hlam.le hp.le,
            ENNReal.ofReal_rpow_of_nonneg (mul_pos hlam hv0).le hp.le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) hμ_le zero_le zero_le
          have hcomb : lam ^ p ≤ (2 : ℝ) ^ (p + |u - 1 - p|) * v ^ (u - 1 - p) * (lam * v) ^ p := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            calc lam ^ p ≤ (2 : ℝ) ^ p * (lam * v) ^ p := hpow1
              _ = 1 * ((2 : ℝ) ^ p * (lam * v) ^ p) := (one_mul _).symm
              _ ≤ ((2 : ℝ) ^ |u - 1 - p| * v ^ (u - 1 - p)) * ((2 : ℝ) ^ p * (lam * v) ^ p) :=
                  mul_le_mul_of_nonneg_right hpow2 (by positivity)
              _ = _ := by ring
          exact hcomb
        have hvol : ENNReal.ofReal (1 / 2) * ϕ lam ≤
            ENNReal.ofReal ((2 : ℝ) ^ (p + |u - 1 - p|)) * ∫⁻ v in Ioo (0 : ℝ) 1, w v * ϕ (lam * v) := by
          calc ENNReal.ofReal (1 / 2) * ϕ lam
              = ϕ lam * volume (Ioo (1 / 2 : ℝ) 1) := by
                rw [Real.volume_Ioo, mul_comm]; congr 1; norm_num
            _ = ∫⁻ _ in Ioo (1 / 2 : ℝ) 1, ϕ lam := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ v in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((2 : ℝ) ^ (p + |u - 1 - p|)) * (w v * ϕ (lam * v)) :=
                lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt_b)
            _ = ENNReal.ofReal ((2 : ℝ) ^ (p + |u - 1 - p|)) * ∫⁻ v in Ioo (1 / 2 : ℝ) 1, w v * ϕ (lam * v) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p + |u - 1 - p|)) * ∫⁻ v in Ioo (0 : ℝ) 1, w v * ϕ (lam * v) :=
                mul_le_mul le_rfl (lintegral_mono_set hsub_Ioo) zero_le zero_le
        have h2mul := mul_le_mul (le_refl (ENNReal.ofReal 2)) hvol zero_le zero_le
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
          ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2mul
        refine h2mul.trans_eq ?_
        congr 2
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
      -- Tail integral over `Ioi 1`
      have htail_hi : (ENNReal.ofReal lam) ^ p * ∫⁻ v in Ioi (1 : ℝ), μ {x : α | lam * v < ‖F x‖} =
          ∫⁻ v in Ioi (1 : ℝ), w v * ϕ (lam * v) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hv0 : 0 < v := lt_trans zero_lt_one hv
        simp only [w, if_neg (not_le.mpr hv), ϕ]
        rw [ENNReal.ofReal_rpow_of_nonneg hlam.le hp.le,
          ENNReal.ofReal_rpow_of_nonneg (mul_pos hlam hv0).le hp.le,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow hlam.le hv0.le, ← mul_assoc, mul_comm (v ^ (-p)), mul_assoc,
          ← Real.rpow_add hv0, neg_add_cancel, Real.rpow_zero, mul_one]
      have hcoeff : t ^ p * (2 * A * lam / t) = 2 * M_AB ^ p * lam ^ p := by
        have hlam_p : lam ^ p = s ^ p * t ^ p := Real.mul_rpow hs.le ht.le
        have h1 : A * s ^ (1 - p) = M_AB ^ p := hexp_A
        have hsp : s ^ (1 - p) = s * (s ^ p)⁻¹ := by
          rw [Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
        have hsne : s ^ p ≠ 0 := by positivity
        have htne : t ≠ 0 := ht.ne'
        rw [hlam_p, ← h1, hsp]
        dsimp only [lam]
        field_simp
      calc (ENNReal.ofReal t) ^ p * ν {y : β | t / 2 < ‖𝒜 F_hi y‖}
          ≤ (ENNReal.ofReal t) ^ p * (ENNReal.ofReal (2 * A * lam / t) *
              (μ {x : α | lam < ‖F x‖} + ∫⁻ v in Ioi (1 : ℝ), μ {x : α | lam * v < ‖F x‖})) :=
            mul_le_mul le_rfl hν1 zero_le zero_le
        _ = ENNReal.ofReal (2 * M_AB ^ p) *
              (ϕ lam + (ENNReal.ofReal lam) ^ p * ∫⁻ v in Ioi (1 : ℝ), μ {x : α | lam * v < ‖F x‖}) := by
            rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg ht.le hp.le,
              ← ENNReal.ofReal_mul (by positivity), hcoeff,
              ENNReal.ofReal_mul (by positivity), mul_assoc,
              ← ENNReal.ofReal_rpow_of_nonneg hlam.le hp.le, mul_add]
        _ ≤ ENNReal.ofReal (2 * M_AB ^ p) *
              ((ENNReal.ofReal ((2 : ℝ) ^ (p + 1 + |u - 1 - p|)) * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v)) +
               (ENNReal.ofReal 1 * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v))) := by
            rw [htail_hi, ENNReal.ofReal_one, one_mul]
            refine mul_le_mul le_rfl (add_le_add ?_ ?_) zero_le zero_le
            · exact hbdry.trans (mul_le_mul le_rfl (lintegral_mono_set fun v hv => hv.1) zero_le zero_le)
            · exact lintegral_mono_set fun v hv => lt_trans zero_lt_one hv
        _ = ENNReal.ofReal (2 * (2 ^ (p + 1 + |u - 1 - p|) + 1) * M_AB ^ p) *
              ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v) := by
            rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) zero_le_one,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    -- 2. Low part via `L^u` Markov + dyadic layer-cake bound
    have hmarkov2 : ENNReal.ofReal ((t / 2) ^ u) * ν {y : β | t / 2 < ‖𝒜 F_lo y‖} ≤
        ENNReal.ofReal (B ^ u) * ∫⁻ x : α, ENNReal.ofReal ‖F_lo x‖ ^ u ∂μ := by
      have hm_lo : MeasurableSet {y : β | t / 2 < ‖𝒜 F_lo y‖} :=
        measurableSet_lt measurable_const (h𝒜_meas F_lo hF_lo_meas).norm
      calc ENNReal.ofReal ((t / 2) ^ u) * ν {y : β | t / 2 < ‖𝒜 F_lo y‖}
          = ∫⁻ _ in {y : β | t / 2 < ‖𝒜 F_lo y‖}, ENNReal.ofReal ((t / 2) ^ u) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in {y : β | t / 2 < ‖𝒜 F_lo y‖}, ENNReal.ofReal ‖𝒜 F_lo y‖ ^ u ∂ν := by
            refine lintegral_mono_ae ((ae_restrict_mem hm_lo).mono fun y hy => ?_)
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hu0.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (half_pos ht).le (le_of_lt hy) hu0.le)
        _ ≤ ∫⁻ y : β, ENNReal.ofReal ‖𝒜 F_lo y‖ ^ u ∂ν := setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (B ^ u) * ∫⁻ x : α, ENNReal.ofReal ‖F_lo x‖ ^ u ∂μ := h𝒜_u F_lo hF_lo_meas hF_lo_int hF_lo_bdd
    have hF_lo_int : ∫⁻ x : α, ENNReal.ofReal ‖F_lo x‖ ^ u ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ u * lam ^ u) *
          ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖} := by
      let S_lt : Set (α × ℝ) := {z : α × ℝ | z.2 < ‖F z.1‖}
      have hS_lt : MeasurableSet S_lt := measurableSet_lt measurable_snd (hF.norm.comp measurable_fst)
      have hpt_lo : ∀ x : α, ENNReal.ofReal ‖F_lo x‖ ^ u ≤
          ENNReal.ofReal ((2 : ℝ) ^ u) *
            ∫⁻ τ in Ioo (0 : ℝ) lam, ENNReal.ofReal (τ ^ (u - 1)) * S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ) := by
        intro x
        by_cases hx : x ∈ S_hi
        · simp [F_lo, hx, ENNReal.zero_rpow_of_pos hu0]
        · have hle : ‖F x‖ ≤ lam := not_lt.mp hx
          have hxc : x ∈ S_hiᶜ := hx
          simp only [F_lo, Set.indicator_of_mem hxc]
          rcases eq_or_lt_of_le (norm_nonneg (F x)) with h0 | hpos
          · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hu0]; exact zero_le
          · have hsub_I : Ioo (‖F x‖ / 2) ‖F x‖ ⊆ Ioo (0 : ℝ) lam :=
              fun τ hτ => ⟨lt_trans (half_pos hpos) hτ.1, lt_of_lt_of_le hτ.2 hle⟩
            have hlb : ENNReal.ofReal ((‖F x‖ / 2) ^ (u - 1)) * ENNReal.ofReal (‖F x‖ / 2) ≤
                ∫⁻ τ in Ioo (0 : ℝ) lam, ENNReal.ofReal (τ ^ (u - 1)) * S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ) := by
              calc ENNReal.ofReal ((‖F x‖ / 2) ^ (u - 1)) * ENNReal.ofReal (‖F x‖ / 2)
                  = ENNReal.ofReal ((‖F x‖ / 2) ^ (u - 1)) * volume (Ioo (‖F x‖ / 2) ‖F x‖) := by
                    rw [Real.volume_Ioo]; congr 1; ring_nf
                _ = ∫⁻ _ in Ioo (‖F x‖ / 2) ‖F x‖, ENNReal.ofReal ((‖F x‖ / 2) ^ (u - 1)) := (setLIntegral_const _ _).symm
                _ ≤ ∫⁻ τ in Ioo (‖F x‖ / 2) ‖F x‖,
                      ENNReal.ofReal (τ ^ (u - 1)) * S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ) := by
                    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => ?_)
                    have hmem : (x, τ) ∈ S_lt := hτ.2
                    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
                    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (half_pos hpos).le hτ.1.le (by linarith))
                _ ≤ _ := lintegral_mono_set hsub_I
            have hmul := mul_le_mul (le_refl (ENNReal.ofReal ((2 : ℝ) ^ u))) hlb zero_le zero_le
            refine le_trans ?_ hmul
            rw [ENNReal.ofReal_rpow_of_nonneg hpos.le hu0.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (‖F x‖ / 2) ^ (u - 1) * (‖F x‖ / 2) = (‖F x‖ / 2) ^ u := by
              conv_rhs => rw [show u = (u - 1) + 1 by ring]
              rw [Real.rpow_add (half_pos hpos), Real.rpow_one]
            rw [h1, Real.div_rpow hpos.le (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ (by positivity)]
      have hprod_meas : AEMeasurable
          (Function.uncurry fun (x : α) (τ : ℝ) =>
            ENNReal.ofReal (τ ^ (u - 1)) * S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ))
          (μ.prod ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) lam))) :=
        ((ENNReal.continuous_ofReal.measurable.comp (measurable_snd.pow_const (u - 1))).mul
          ((measurable_const : Measurable (1 : α × ℝ → ℝ≥0∞)).indicator hS_lt)).aemeasurable
      calc ∫⁻ x : α, ENNReal.ofReal ‖F_lo x‖ ^ u ∂μ
          ≤ ∫⁻ x : α, (ENNReal.ofReal ((2 : ℝ) ^ u) *
              ∫⁻ τ in Ioo (0 : ℝ) lam, ENNReal.ofReal (τ ^ (u - 1)) *
                S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ)) ∂μ := lintegral_mono hpt_lo
        _ = ENNReal.ofReal ((2 : ℝ) ^ u) *
              ∫⁻ x : α, (∫⁻ τ in Ioo (0 : ℝ) lam,
                ENNReal.ofReal (τ ^ (u - 1)) * S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ)) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((2 : ℝ) ^ u) *
              ∫⁻ τ in Ioo (0 : ℝ) lam, ∫⁻ x : α,
                ENNReal.ofReal (τ ^ (u - 1)) * S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ) ∂μ := by
            rw [lintegral_lintegral_swap hprod_meas]
        _ = ENNReal.ofReal ((2 : ℝ) ^ u) *
              ∫⁻ τ in Ioo (0 : ℝ) lam, ENNReal.ofReal (τ ^ (u - 1)) * μ {x : α | τ < ‖F x‖} := by
            congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have hs_m : MeasurableSet {x : α | τ < ‖F x‖} := measurableSet_lt measurable_const hF.norm
            have heq : ∀ x : α, S_lt.indicator (1 : α × ℝ → ℝ≥0∞) (x, τ) =
                {x : α | τ < ‖F x‖}.indicator (1 : α → ℝ≥0∞) x := fun x => by simp [S_lt, Set.indicator]
            simp_rw [heq]; exact lintegral_indicator_one hs_m
        _ = ENNReal.ofReal ((2 : ℝ) ^ u * lam ^ u) *
              ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖} := by
            have hm_h : Measurable (fun τ : ℝ => ENNReal.ofReal (τ ^ (u - 1)) * μ {x : α | τ < ‖F x‖}) :=
              (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (u - 1))).mul
                (eLorentzNorm_measurable_dist F μ)
            rw [lintegral_Ioo_zero_mul_left hlam hm_h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have hcongr : ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal ((lam * v) ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖} =
                ENNReal.ofReal (lam ^ (u - 1)) *
                  ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖} := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
              rw [Real.mul_rpow hlam.le hv.1.le, ENNReal.ofReal_mul (by positivity), mul_assoc]
            rw [hcongr, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have h1 : lam * lam ^ (u - 1) = lam ^ u := by
              conv_rhs => rw [show u = 1 + (u - 1) by ring]
              rw [Real.rpow_add hlam, Real.rpow_one]
            calc (2 : ℝ) ^ u * lam * lam ^ (u - 1) = (2 : ℝ) ^ u * (lam * lam ^ (u - 1)) := by ring
              _ = (2 : ℝ) ^ u * lam ^ u := by rw [h1]
    have hlo_bound : (ENNReal.ofReal t) ^ p * ν {y : β | t / 2 < ‖𝒜 F_lo y‖} ≤
        ENNReal.ofReal ((4 : ℝ) ^ u * M_AB ^ p) *
          ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v) := by
      have ht2u_ne0 : ENNReal.ofReal ((t / 2) ^ u) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hν2 : ν {y : β | t / 2 < ‖𝒜 F_lo y‖} ≤
          ENNReal.ofReal ((4 : ℝ) ^ u * B ^ u * lam ^ u / t ^ u) *
            ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖} := by
        have h1 := mul_le_mul (le_refl (ENNReal.ofReal ((t / 2) ^ u))⁻¹)
          (hmarkov2.trans (mul_le_mul le_rfl hF_lo_int zero_le zero_le)) zero_le zero_le
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht2u_ne0 ENNReal.ofReal_ne_top, one_mul,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h1
        refine h1.trans_eq ?_
        congr 2
        rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), inv_div,
          show (4 : ℝ) ^ u = (2 : ℝ) ^ u * (2 : ℝ) ^ u by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
        ring
      have hcoeff : t ^ p * ((4 : ℝ) ^ u * B ^ u * lam ^ u / t ^ u) = (4 : ℝ) ^ u * M_AB ^ p * lam ^ p := by
        have hlam_u : lam ^ u = s ^ u * t ^ u := Real.mul_rpow hs.le ht.le
        have hlam_p : lam ^ p = s ^ p * t ^ p := Real.mul_rpow hs.le ht.le
        have hsp : s ^ u = s ^ (u - p) * s ^ p := by rw [← Real.rpow_add hs]; congr 1; ring
        have htu : t ^ u ≠ 0 := by positivity
        rw [hlam_u, hlam_p, hsp, ← hexp_B]
        field_simp
      have hint_eq : (ENNReal.ofReal lam) ^ p *
            ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖} =
          ∫⁻ v in Ioo (0 : ℝ) 1, w v * ϕ (lam * v) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
        have hv0 : 0 < v := hv.1
        simp only [w, if_pos hv.2.le, ϕ]
        rw [ENNReal.ofReal_rpow_of_nonneg hlam.le hp.le,
          ENNReal.ofReal_rpow_of_nonneg (mul_pos hlam hv0).le hp.le,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.mul_rpow hlam.le hv0.le, ← mul_assoc, mul_comm (v ^ (u - 1 - p)), mul_assoc,
          ← Real.rpow_add hv0]
        congr 1; congr 1; ring
      calc (ENNReal.ofReal t) ^ p * ν {y : β | t / 2 < ‖𝒜 F_lo y‖}
          ≤ (ENNReal.ofReal t) ^ p * (ENNReal.ofReal ((4 : ℝ) ^ u * B ^ u * lam ^ u / t ^ u) *
              ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖}) :=
            mul_le_mul le_rfl hν2 zero_le zero_le
        _ = ENNReal.ofReal ((4 : ℝ) ^ u * M_AB ^ p) *
              ((ENNReal.ofReal lam) ^ p *
                ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (v ^ (u - 1)) * μ {x : α | lam * v < ‖F x‖}) := by
            rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg ht.le hp.le,
              ← ENNReal.ofReal_mul (by positivity), hcoeff,
              ENNReal.ofReal_mul (by positivity), mul_assoc,
              ← ENNReal.ofReal_rpow_of_nonneg hlam.le hp.le]
        _ = ENNReal.ofReal ((4 : ℝ) ^ u * M_AB ^ p) * ∫⁻ v in Ioo (0 : ℝ) 1, w v * ϕ (lam * v) := by rw [hint_eq]
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ u * M_AB ^ p) * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v) :=
            mul_le_mul le_rfl (lintegral_mono_set fun v hv => hv.1) zero_le zero_le
    -- 3. Combine high and low parts!
    calc (ENNReal.ofReal t) ^ p * ν {y : β | t < ‖𝒜 F y‖}
        ≤ (ENNReal.ofReal t) ^ p * (ν {y : β | t / 2 < ‖𝒜 F_hi y‖} + ν {y : β | t / 2 < ‖𝒜 F_lo y‖}) :=
          mul_le_mul le_rfl hν_le zero_le zero_le
      _ = (ENNReal.ofReal t) ^ p * ν {y : β | t / 2 < ‖𝒜 F_hi y‖} +
            (ENNReal.ofReal t) ^ p * ν {y : β | t / 2 < ‖𝒜 F_lo y‖} := mul_add _ _ _
      _ ≤ (ENNReal.ofReal (2 * (2 ^ (p + 1 + |u - 1 - p|) + 1) * M_AB ^ p) *
              ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v)) +
            (ENNReal.ofReal ((4 : ℝ) ^ u * M_AB ^ p) * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v)) :=
          add_le_add hhi_bound hlo_bound
      _ = ENNReal.ofReal (C_pre * M_AB ^ p) * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (lam * v) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; dsimp only [C_pre]; ring
  -- Now finish both cases `q = ⊤` and `q < ⊤`!
  by_cases hqt : q = ⊤
  · subst hqt
    rw [eLorentzNorm_top_eq _ hp, eLorentzNorm_top_eq _ hp]
    set M := ⨆ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)
    refine iSup₂_le fun t ht => ?_
    have ht0 : 0 < t := ht
    have hϕ_le : ∀ τ : ℝ, 0 < τ → ϕ τ ≤ M ^ p := fun τ hτ => by
      have h1 : ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p) ≤ M :=
        le_iSup₂ (f := fun r (_ : r ∈ Ioi (0 : ℝ)) =>
          ENNReal.ofReal r * (μ {x : α | r < ‖F x‖}) ^ (1 / p)) τ hτ
      have h2 := ENNReal.rpow_le_rpow h1 hp.le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h2
    have hpow : ((ENNReal.ofReal t) * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ p ≤
        (ENNReal.ofReal (C_tot * M_AB) * M) ^ p := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      conv_rhs => rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
      calc (ENNReal.ofReal t) ^ p * ν {y : β | t < ‖𝒜 F y‖}
          ≤ ENNReal.ofReal (C_pre * M_AB ^ p) * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (s * t * v) := hdist t ht0
        _ ≤ ENNReal.ofReal (C_pre * M_AB ^ p) * ∫⁻ v in Ioi (0 : ℝ), w v * M ^ p := by
            refine mul_le_mul le_rfl ?_ zero_le zero_le
            exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
              mul_le_mul le_rfl (hϕ_le (s * t * v) (mul_pos (mul_pos hs ht0) hv)) zero_le zero_le)
        _ = ENNReal.ofReal (C_pre * M_AB ^ p) * (W * M ^ p) := by rw [lintegral_mul_const _ hw_meas]
        _ ≤ ENNReal.ofReal (C_pre * M_AB ^ p) * (ENNReal.ofReal (K_lo + K_hi) * M ^ p) :=
            mul_le_mul le_rfl (mul_le_mul hW_le le_rfl zero_le zero_le) zero_le zero_le
        _ = ENNReal.ofReal ((C_tot * M_AB) ^ p) * M ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            simp only [C_tot, Real.mul_rpow (by positivity : (0 : ℝ) ≤ (C_pre * (K_lo + K_hi)) ^ (1 / p)) hM_AB_pos.le,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ C_pre * (K_lo + K_hi)),
              one_div_mul_cancel hp.ne', Real.rpow_one]
            ring
    have hroot := ENNReal.rpow_le_rpow hpow (show (0 : ℝ) ≤ 1 / p by positivity)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hroot
    rwa [show C_tot * M_AB = C_tot * A ^ θ * B ^ (1 - θ) by simp only [M_AB]; ring] at hroot
  · set qR := q.toReal
    have hqR_pos : 0 < qR := ENNReal.toReal_pos hq0 hqt
    have hp_le_qR : p ≤ qR := by
      have := ENNReal.toReal_mono hqt hq
      rwa [ENNReal.toReal_ofReal hp.le] at this
    set r := qR / p
    have hr1 : 1 ≤ r := (one_le_div hp).mpr hp_le_qR
    have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
    rw [eLorentzNorm_finite_eq _ hp hq0 hqt, eLorentzNorm_finite_eq _ hp hq0 hqt]
    have hϕ_eq : ∀ τ : ℝ, (ϕ τ) ^ r = (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR := fun τ => by
      simp only [ϕ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show p * r = qR by simp only [r]; field_simp,
        show (1 / p) * qR = r by simp only [r]; ring]
    have ht_step : ∀ t ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal t * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ qR ≤
          ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ (r - 1) *
            ∫⁻ v in Ioi (0 : ℝ), w v * (ϕ (s * t * v)) ^ r := by
      intro t ht
      have ht0 : 0 < t := ht
      have hlhs : (ENNReal.ofReal t * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ qR =
          ((ENNReal.ofReal t) ^ p * ν {y : β | t < ‖𝒜 F y‖}) ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show p * r = qR by simp only [r]; field_simp,
          show (1 / p) * qR = r by simp only [r]; ring]
      rw [hlhs]
      have hjensen := lintegral_mul_rpow_le_of_weight
        ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
        (w := w) (h := fun v : ℝ => ϕ (s * t * v)) hw_meas
        (hϕ_meas.comp (continuous_const.mul continuous_id).measurable) hW_ne_top hr1
      calc ((ENNReal.ofReal t) ^ p * ν {y : β | t < ‖𝒜 F y‖}) ^ r
          ≤ (ENNReal.ofReal (C_pre * M_AB ^ p) * ∫⁻ v in Ioi (0 : ℝ), w v * ϕ (s * t * v)) ^ r :=
            ENNReal.rpow_le_rpow (hdist t ht0) hr_pos.le
        _ = ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * (∫⁻ v in Ioi (0 : ℝ), w v * ϕ (s * t * v)) ^ r :=
            ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le
        _ ≤ ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * (W ^ (r - 1) * ∫⁻ v in Ioi (0 : ℝ), w v * (ϕ (s * t * v)) ^ r) :=
            mul_le_mul le_rfl hjensen zero_le zero_le
        _ = _ := by ring
    have hswap : ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ v in Ioi (0 : ℝ), w v * (ϕ (s * t * v)) ^ r) * (ENNReal.ofReal t)⁻¹ =
        W * ∫⁻ τ in Ioi (0 : ℝ), (ϕ τ) ^ r * (ENNReal.ofReal τ)⁻¹ := by
      have hpush : ∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ v in Ioi (0 : ℝ), w v * (ϕ (s * t * v)) ^ r) * (ENNReal.ofReal t)⁻¹ =
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
            w v * ((ϕ (s * t * v)) ^ r * (ENNReal.ofReal t)⁻¹) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [mul_comm, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
        refine lintegral_congr fun v => by ring
      have hprod_meas : AEMeasurable
          (Function.uncurry fun t v : ℝ => w v * ((ϕ (s * t * v)) ^ r * (ENNReal.ofReal t)⁻¹))
          (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
        ((hw_meas.comp measurable_snd).mul
          (((hϕ_meas.comp ((measurable_const.mul measurable_fst).mul measurable_snd)).pow_const r).mul
            (ENNReal.continuous_ofReal.measurable.comp measurable_fst).inv)).aemeasurable
      rw [hpush, lintegral_lintegral_swap hprod_meas]
      have hinner_v : ∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          w v * ((ϕ (s * t * v)) ^ r * (ENNReal.ofReal t)⁻¹) =
          ∫⁻ v in Ioi (0 : ℝ), w v * ∫⁻ τ in Ioi (0 : ℝ), (ϕ τ) ^ r * (ENNReal.ofReal τ)⁻¹ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        have hwf : w v ≠ ⊤ := by
          dsimp only [w]; split_ifs <;> exact ENNReal.ofReal_ne_top
        rw [lintegral_const_mul' _ _ hwf]
        congr 1
        have hcomm : (fun t : ℝ => (ϕ (s * t * v)) ^ r * (ENNReal.ofReal t)⁻¹) =
            fun t => (ϕ ((s * v) * t)) ^ r * (ENNReal.ofReal t)⁻¹ := by ext t; congr 2; ring
        rw [hcomm]
        exact lintegral_Ioi_scale_inv (c := s * v) (mul_pos hs hv) (hϕ_meas.pow_const r)
      rw [hinner_v, lintegral_mul_const _ hw_meas]
    have hWpow : W ^ (r - 1) * W = W ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg (r - 1) 1 (sub_nonneg.mpr hr1) zero_le_one, ENNReal.rpow_one]
    have hint : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹ ≤
        (ENNReal.ofReal (C_pre * M_AB ^ p) * ENNReal.ofReal (K_lo + K_hi)) ^ r *
          ∫⁻ τ in Ioi (0 : ℝ), (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR *
            (ENNReal.ofReal τ)⁻¹ := by
      have hctop : ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ (r - 1) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr1) hW_ne_top)
      calc ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ (r - 1)) *
                ((∫⁻ v in Ioi (0 : ℝ), w v * (ϕ (s * t * v)) ^ r) * (ENNReal.ofReal t)⁻¹) := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
            calc (ENNReal.ofReal t * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹
                ≤ (ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ (r - 1) *
                    ∫⁻ v in Ioi (0 : ℝ), w v * (ϕ (s * t * v)) ^ r) * (ENNReal.ofReal t)⁻¹ :=
                  mul_le_mul (ht_step t ht) le_rfl zero_le zero_le
              _ = _ := by ring
        _ = (ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ (r - 1)) *
              (W * ∫⁻ τ in Ioi (0 : ℝ), (ϕ τ) ^ r * (ENNReal.ofReal τ)⁻¹) := by
            rw [lintegral_const_mul' _ _ hctop, hswap]
        _ = ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ r *
              ∫⁻ τ in Ioi (0 : ℝ), (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR *
                (ENNReal.ofReal τ)⁻¹ := by
            simp_rw [hϕ_eq]
            calc ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * W ^ (r - 1) *
                  (W * ∫⁻ τ in Ioi (0 : ℝ),
                    (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal τ)⁻¹)
                = ENNReal.ofReal (C_pre * M_AB ^ p) ^ r * (W ^ (r - 1) * W) *
                    ∫⁻ τ in Ioi (0 : ℝ),
                      (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal τ)⁻¹ := by ring
              _ = _ := by rw [hWpow]
        _ ≤ (ENNReal.ofReal (C_pre * M_AB ^ p) * ENNReal.ofReal (K_lo + K_hi)) ^ r *
              ∫⁻ τ in Ioi (0 : ℝ), (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR *
                (ENNReal.ofReal τ)⁻¹ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
            exact mul_le_mul (mul_le_mul le_rfl (ENNReal.rpow_le_rpow hW_le hr_pos.le) zero_le zero_le)
              le_rfl zero_le zero_le
    calc (∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (ν {y : β | t < ‖𝒜 F y‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹) ^ (1 / qR)
        ≤ ((ENNReal.ofReal (C_pre * M_AB ^ p) * ENNReal.ofReal (K_lo + K_hi)) ^ r *
            ∫⁻ τ in Ioi (0 : ℝ), (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR *
              (ENNReal.ofReal τ)⁻¹) ^ (1 / qR) := ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal (C_tot * A ^ θ * B ^ (1 - θ)) *
            (∫⁻ τ in Ioi (0 : ℝ), (ENNReal.ofReal τ * (μ {x : α | τ < ‖F x‖}) ^ (1 / p)) ^ qR *
              (ENNReal.ofReal τ)⁻¹) ^ (1 / qR) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, show r * (1 / qR) = 1 / p by simp only [r]; field_simp,
            ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 2
          simp only [C_tot, M_AB]
          rw [show C_pre * (A ^ θ * B ^ (1 - θ)) ^ p * (K_lo + K_hi) =
              (C_pre * (K_lo + K_hi)) * (A ^ θ * B ^ (1 - θ)) ^ p by ring,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one, mul_assoc]

/-- **Section 9.2, eq. (9.6) — Weak-`L^p` radial pairing bound**:
For `d ≥ 3`, `1 < p < pCrit d`, and `a > 0`,
`∫ |H(x)| (1 + a |x|)^{-s} dx ≲_{p,d} a^{-d/p'} ‖H‖_{L^{p,∞}}`. -/
private lemma weak_radial_pair_bound
    (d : ℕ) (hd : 3 ≤ d) {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ), 0 < a → ∀ (H : Space d → ℂ), Measurable H →
        ∫⁻ x : Space d, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d)) ≤
          ENNReal.ofReal (C * a ^ (-(d : ℝ) * (1 - 1 / p))) * eLorentzNorm H p ⊤ volume := by
  have hp : 0 < p := by linarith
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  have hdual : (d : ℝ) * (1 - 1 / p) < sDecay d := dual_sDecay_gt_dim hd hp1 hpc
  have h1p : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp]; exact hp1
  set Kp : ℝ := 1 + (1 - (2 : ℝ) ^ (1 - p))⁻¹
  have hKp_pos : 0 < Kp := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (1 - p))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    linarith
  have hball_fin : volume (Metric.closedBall (0 : Space d) 1) < ⊤ :=
    (isCompact_closedBall (0 : Space d) 1).measure_lt_top
  let v1 : ℝ := (volume (Metric.closedBall (0 : Space d) 1)).toReal
  have hv1_nn : 0 ≤ v1 := ENNReal.toReal_nonneg
  have hball_vol : ∀ R : ℝ, 0 < R →
      volume (Metric.closedBall (0 : Space d) R) = ENNReal.ofReal (R ^ d * v1) := by
    intro R hR
    have hpre : Metric.closedBall (0 : Space d) R = (R⁻¹ • ·) ⁻¹' Metric.closedBall (0 : Space d) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_preimage, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact ⟨fun h => (inv_mul_le_one₀ hR).mpr h, fun h => (inv_mul_le_one₀ hR).mp h⟩
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    rw [hpre, (volume : Measure (Space d)).addHaar_preimage_smul (inv_ne_zero hR.ne'),
      hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hR d), ← ENNReal.ofReal_toReal hball_fin.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le d)]
  -- Set-restriction bound: `∫_E |H| ≤ Kp * (volume E)^{1 - 1/p} * ‖H‖_{L^{p,∞}}`
  have hset_bound : ∀ (E : Set (Space d)), MeasurableSet E → volume E < ⊤ →
      ∀ (H : Space d → ℂ), Measurable H →
        ∫⁻ x in E, ENNReal.ofReal ‖H x‖ ≤
          ENNReal.ofReal Kp * (volume E) ^ (1 - 1 / p) * eLorentzNorm H p ⊤ volume := by
    intro E hE_meas hE_fin H hH
    by_cases hE0 : volume E = 0
    · have h0 : (volume : Measure (Space d)).restrict E = 0 := Measure.restrict_eq_zero.mpr hE0
      rw [h0, lintegral_zero_measure]; exact zero_le
    · let c : ℝ≥0∞ := (volume E)⁻¹
      have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hE0
      have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hE_fin.ne
      let μE : Measure (Space d) := c • (volume : Measure (Space d)).restrict E
      have hμE_univ : μE univ = 1 := by
        simp only [μE, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, c]
        exact ENNReal.inv_mul_cancel hE0 hE_fin.ne
      haveI : IsFiniteMeasure μE := ⟨by rw [hμE_univ]; exact ENNReal.one_lt_top⟩
      have hpair := lintegral_mul_le_eLorentzNorm_top (μ := μE) hp1
        (k := fun _ : Space d => (1 : ℝ≥0∞)) measurable_const zero_le_one zero_le_one
        (by rw [lintegral_one, hμE_univ, ENNReal.ofReal_one]) (fun _ => by simp) hH
      simp only [one_mul, ENNReal.ofReal_one] at hpair
      rw [lintegral_smul_measure, smul_eq_mul, eLorentzNorm_smul_measure H hp ⊤ _ hc_ne_top] at hpair
      have hmul := mul_le_mul (le_refl (volume E)) hpair zero_le zero_le
      have hcancel : volume E * (c * ∫⁻ x in E, ENNReal.ofReal ‖H x‖) = ∫⁻ x in E, ENNReal.ofReal ‖H x‖ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hE0 hE_fin.ne, one_mul]
      rw [hcancel] at hmul
      refine hmul.trans ?_
      have hpow_E : volume E * c ^ (1 / p) = (volume E) ^ (1 - 1 / p) := by
        have hv_pos : 0 < (volume E).toReal := ENNReal.toReal_pos hE0 hE_fin.ne
        set vE := (volume E).toReal
        have hvE_eq : volume E = ENNReal.ofReal vE := (ENNReal.ofReal_toReal hE_fin.ne).symm
        have hc_eq : c = ENNReal.ofReal vE⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hv_pos, ← hvE_eq]
        rw [hvE_eq, hc_eq,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hv_pos.le) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hv_pos.le h1p.le,
          ← ENNReal.ofReal_mul hv_pos.le]
        congr 1
        rw [Real.inv_rpow hv_pos.le, Real.rpow_sub hv_pos, Real.rpow_one, div_eq_mul_inv]
        ring
      calc volume E * (ENNReal.ofReal Kp * (c ^ (1 / p) * eLorentzNorm H p ⊤ (volume.restrict E)))
          = ENNReal.ofReal Kp * (volume E * c ^ (1 / p)) * eLorentzNorm H p ⊤ (volume.restrict E) := by ring
        _ ≤ ENNReal.ofReal Kp * (volume E) ^ (1 - 1 / p) * eLorentzNorm H p ⊤ volume := by
            rw [hpow_E]
            exact mul_le_mul le_rfl (eLorentzNorm_restrict_le H p ⊤ volume E) zero_le zero_le
  -- Geometric series constant from `d * (1 - 1/p) < sDecay d`
  set ρ : ℝ := (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p) - sDecay d)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    simp only [ρ, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  let C_tot : ℝ := Kp * v1 ^ (1 - 1 / p) * (1 + (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) * (1 - ρ)⁻¹) + 1
  have hC_pos : 0 < C_tot := by
    have : 0 ≤ Kp * v1 ^ (1 - 1 / p) * (1 + (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) * (1 - ρ)⁻¹) := by
      have : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (sub_pos.mpr hρ1)
      positivity
    dsimp only [C_tot]; linarith
  refine ⟨C_tot, hC_pos, fun a ha H hH => ?_⟩
  let B0 : Set (Space d) := Metric.closedBall 0 a⁻¹
  let Shell : ℕ → Set (Space d) := fun l =>
    {x : Space d | (2 : ℝ) ^ l * a⁻¹ < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (l + 1) * a⁻¹}
  have hmeas : (volume : Measure (Space d)) ≤
      volume.restrict B0 + Measure.sum (fun l : ℕ => volume.restrict (Shell l)) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [add_apply, Measure.restrict_apply hs, Measure.sum_apply _ hs]
    have hcov : s ⊆ (s ∩ B0) ∪ ⋃ l : ℕ, s ∩ Shell l := by
      intro x hxs
      by_cases hx : ‖x‖ ≤ a⁻¹
      · exact Or.inl ⟨hxs, by simpa [B0, Metric.mem_closedBall, dist_zero_right] using hx⟩
      · push_neg at hx
        have hax : 1 < a * ‖x‖ := by
          have := mul_lt_mul_of_pos_left hx ha; rwa [mul_inv_cancel₀ ha.ne'] at this
        -- Find smallest `m` with `a * ‖x‖ ≤ 2^m`
        have hpow_ge : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k := by
          intro k; induction k with
          | zero => norm_num
          | succ k ih => rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
        have hex : ∃ m : ℕ, ‖x‖ ≤ (2 : ℝ) ^ m * a⁻¹ := by
          obtain ⟨K, hK⟩ := exists_nat_gt (a * ‖x‖)
          refine ⟨K, ?_⟩
          have h1 : a * ‖x‖ ≤ (2 : ℝ) ^ K := (le_of_lt hK).trans (hpow_ge K)
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ha.le)
          rwa [mul_comm a, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one] at h2
        classical
        let m := Nat.find hex
        have hm_spec : ‖x‖ ≤ (2 : ℝ) ^ m * a⁻¹ := Nat.find_spec hex
        have hm_ne : m ≠ 0 := by intro h0; rw [h0, pow_zero, one_mul] at hm_spec; linarith
        obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
        have hlt : (2 : ℝ) ^ l * a⁻¹ < ‖x‖ := by
          by_contra hle; push_neg at hle
          exact Nat.find_min hex (by change l < m; rw [hl]; exact Nat.lt_succ_self l) hle
        exact Or.inr (Set.mem_iUnion.mpr ⟨l, hxs, hlt, by simpa [hl] using hm_spec⟩)
    calc volume s ≤ volume ((s ∩ B0) ∪ ⋃ l : ℕ, s ∩ Shell l) := measure_mono hcov
      _ ≤ volume (s ∩ B0) + volume (⋃ l : ℕ, s ∩ Shell l) := measure_union_le _ _
      _ ≤ volume (s ∩ B0) + ∑' l : ℕ, volume (s ∩ Shell l) := add_le_add le_rfl (measure_iUnion_le _)
      _ = volume (s ∩ B0) + ∑' l : ℕ, (volume.restrict (Shell l)) s := by
          congr 1; exact tsum_congr fun l => (Measure.restrict_apply hs).symm
  -- Bound B0 contribution
  have hB0_le : ∫⁻ x in B0, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d)) ≤
      ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * a ^ (-(d : ℝ) * (1 - 1 / p))) * eLorentzNorm H p ⊤ volume := by
    have hpt : ∀ x : Space d, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d)) ≤
        ENNReal.ofReal ‖H x‖ := fun x => by
      have h1 : (1 + a * ‖x‖) ^ (-sDecay d) ≤ 1 := by
        have := Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [norm_nonneg x] : (1 : ℝ) ≤ 1 + a * ‖x‖) (by linarith : -sDecay d ≤ 0)
        simpa using this
      calc ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d))
          ≤ ENNReal.ofReal ‖H x‖ * ENNReal.ofReal 1 := mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal h1) zero_le zero_le
        _ = ENNReal.ofReal ‖H x‖ := by simp
    have hvol := hball_vol a⁻¹ (inv_pos.mpr ha)
    calc ∫⁻ x in B0, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d))
        ≤ ∫⁻ x in B0, ENNReal.ofReal ‖H x‖ := lintegral_mono hpt
      _ ≤ ENNReal.ofReal Kp * (volume B0) ^ (1 - 1 / p) * eLorentzNorm H p ⊤ volume :=
          hset_bound B0 Metric.isClosed_closedBall.measurableSet (by rw [show B0 = _ from rfl, hvol]; exact ENNReal.ofReal_lt_top) H hH
      _ = ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * a ^ (-(d : ℝ) * (1 - 1 / p))) * eLorentzNorm H p ⊤ volume := by
          rw [show B0 = Metric.closedBall 0 a⁻¹ from rfl, hvol,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) h1p.le,
            ← ENNReal.ofReal_mul hKp_pos.le]
          congr 2
          rw [Real.mul_rpow (by positivity) hv1_nn, ← Real.rpow_natCast a⁻¹ d,
            Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le]
          ring
  -- Bound each shell `l : ℕ`
  have hShell_le : ∀ l : ℕ,
      ∫⁻ x in Shell l, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d)) ≤
        ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) *
          a ^ (-(d : ℝ) * (1 - 1 / p)) * ρ ^ l) * eLorentzNorm H p ⊤ volume := by
    intro l
    have hShell_meas : MeasurableSet (Shell l) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hShell_sub : Shell l ⊆ Metric.closedBall (0 : Space d) ((2 : ℝ) ^ (l + 1) * a⁻¹) := fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hvol_le : volume (Shell l) ≤ ENNReal.ofReal (((2 : ℝ) ^ (l + 1) * a⁻¹) ^ d * v1) := by
      rw [← hball_vol ((2 : ℝ) ^ (l + 1) * a⁻¹) (by positivity)]
      exact measure_mono hShell_sub
    have hpt : ∀ x ∈ Shell l,
        ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d)) ≤
          ENNReal.ofReal (((2 : ℝ) ^ l) ^ (-sDecay d)) * ENNReal.ofReal ‖H x‖ := by
      intro x hx
      rw [mul_comm]
      refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
      have h1 : (2 : ℝ) ^ l ≤ 1 + a * ‖x‖ := by
        have := mul_lt_mul_of_pos_left hx.1 ha
        rw [mul_comm a, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one] at this
        linarith
      exact Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) l) h1 (by linarith)
    calc ∫⁻ x in Shell l, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d))
        ≤ ∫⁻ x in Shell l, ENNReal.ofReal (((2 : ℝ) ^ l) ^ (-sDecay d)) * ENNReal.ofReal ‖H x‖ :=
          lintegral_mono_ae ((ae_restrict_mem hShell_meas).mono hpt)
      _ = ENNReal.ofReal (((2 : ℝ) ^ l) ^ (-sDecay d)) * ∫⁻ x in Shell l, ENNReal.ofReal ‖H x‖ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ l) ^ (-sDecay d)) *
            (ENNReal.ofReal Kp * (volume (Shell l)) ^ (1 - 1 / p) * eLorentzNorm H p ⊤ volume) :=
          mul_le_mul le_rfl (hset_bound (Shell l) hShell_meas (lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top) H hH)
            zero_le zero_le
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ l) ^ (-sDecay d)) *
            (ENNReal.ofReal Kp * (ENNReal.ofReal (((2 : ℝ) ^ (l + 1) * a⁻¹) ^ d * v1)) ^ (1 - 1 / p) *
              eLorentzNorm H p ⊤ volume) :=
          mul_le_mul le_rfl (mul_le_mul (mul_le_mul le_rfl (ENNReal.rpow_le_rpow hvol_le h1p.le) zero_le zero_le)
            le_rfl zero_le zero_le) zero_le zero_le
      _ = ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) *
            a ^ (-(d : ℝ) * (1 - 1 / p)) * ρ ^ l) * eLorentzNorm H p ⊤ volume := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h1p.le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [mul_pow, Real.mul_rpow (by positivity) hv1_nn, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast a⁻¹ d, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (l + 1)) d, ← Real.rpow_natCast (2 : ℝ) (l + 1),
            ← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ρ l]
          simp only [ρ, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2_eq : (2 : ℝ) ^ ((l : ℝ) * -sDecay d) * (2 : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (d : ℝ) * (1 - 1 / p)) =
              (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) * (2 : ℝ) ^ (((d : ℝ) * (1 - 1 / p) - sDecay d) * (l : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          calc (2 : ℝ) ^ ((l : ℝ) * -sDecay d) * Kp *
                ((2 : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (d : ℝ) * (1 - 1 / p)) * a ^ (-(d : ℝ) * (1 - 1 / p)) * v1 ^ (1 - 1 / p))
              = Kp * v1 ^ (1 - 1 / p) * a ^ (-(d : ℝ) * (1 - 1 / p)) *
                  ((2 : ℝ) ^ ((l : ℝ) * -sDecay d) * (2 : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (d : ℝ) * (1 - 1 / p))) := by ring
            _ = Kp * v1 ^ (1 - 1 / p) * a ^ (-(d : ℝ) * (1 - 1 / p)) *
                  ((2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) * (2 : ℝ) ^ (((d : ℝ) * (1 - 1 / p) - sDecay d) * (l : ℝ))) := by
                rw [h2_eq]
            _ = _ := by ring
  -- Sum B0 + all shells!
  calc ∫⁻ x : Space d, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d))
      ≤ ∫⁻ x : Space d, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d))
          ∂(volume.restrict B0 + Measure.sum (fun l : ℕ => volume.restrict (Shell l))) :=
        lintegral_mono' hmeas le_rfl
    _ = (∫⁻ x in B0, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d))) +
          ∑' l : ℕ, ∫⁻ x in Shell l, ENNReal.ofReal ‖H x‖ * ENNReal.ofReal ((1 + a * ‖x‖) ^ (-sDecay d)) := by
        rw [lintegral_add_measure, lintegral_sum_measure]
    _ ≤ ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * a ^ (-(d : ℝ) * (1 - 1 / p))) * eLorentzNorm H p ⊤ volume +
          ∑' l : ℕ, ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) *
            a ^ (-(d : ℝ) * (1 - 1 / p)) * ρ ^ l) * eLorentzNorm H p ⊤ volume :=
        add_le_add hB0_le (ENNReal.tsum_le_tsum hShell_le)
    _ ≤ ENNReal.ofReal (C_tot * a ^ (-(d : ℝ) * (1 - 1 / p))) * eLorentzNorm H p ⊤ volume := by
        rw [ENNReal.tsum_mul_right, ← add_mul]
        refine mul_le_mul ?_ le_rfl zero_le zero_le
        have hsum_ρ : ∑' l : ℕ, ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) *
              a ^ (-(d : ℝ) * (1 - 1 / p)) * ρ ^ l) ≤
            ENNReal.ofReal (Kp * v1 ^ (1 - 1 / p) * (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) *
              a ^ (-(d : ℝ) * (1 - 1 / p)) * (1 - ρ)⁻¹) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Kp * v1 ^ (1 - 1 / p) *
            (2 : ℝ) ^ ((d : ℝ) * (1 - 1 / p)) * a ^ (-(d : ℝ) * (1 - 1 / p)))]
          rw [ENNReal.tsum_mul_left]
          exact mul_le_mul le_rfl (tsum_ofReal_pow_le_inv hρ0 hρ1) zero_le zero_le
        refine (add_le_add le_rfl hsum_ρ).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [C_tot]
        have ha_nn : 0 ≤ a ^ (-(d : ℝ) * (1 - 1 / p)) := by positivity
        nlinarith

/-! ### Core Four-Way Decomposition Lemmas (Sections 9.1–9.3) -/

private lemma householderEquiv_preimage_volume {d : ℕ} (u v : Space d) (huv : ‖u‖ = ‖v‖)
    (s : Set (Space d)) :
    (volume : Measure (Space d)) (householderEquiv u v huv ⁻¹' s) = volume s := by
  let U := householderEquiv u v huv
  have hcomp : U.toLinearEquiv.toLinearMap.comp U.toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => householderEquiv_invol u v huv x
  have hdet_sq : LinearMap.det U.toLinearEquiv.toLinearMap *
      LinearMap.det U.toLinearEquiv.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs_det : |LinearMap.det U.toLinearEquiv.toLinearMap| = 1 := by
    have h1 : |LinearMap.det U.toLinearEquiv.toLinearMap| *
        |LinearMap.det U.toLinearEquiv.toLinearMap| = 1 := by
      rw [← abs_mul, hdet_sq, abs_one]
    nlinarith [abs_nonneg (LinearMap.det U.toLinearEquiv.toLinearMap)]
  have hpre_eq_img : U ⁻¹' s = U.toLinearEquiv.toLinearMap '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨U x, hx, householderEquiv_invol u v huv x⟩
    · rintro ⟨y, hy, rfl⟩
      change U (U y) ∈ s
      rwa [householderEquiv_invol u v huv y]
  change (volume : Measure (Space d)) (U ⁻¹' s) = volume s
  rw [hpre_eq_img,
    (volume : Measure (Space d)).addHaar_image_linearMap U.toLinearEquiv.toLinearMap s,
    habs_det, ENNReal.ofReal_one, one_mul]

private lemma integral_comp_householderEquiv {d : ℕ} (u v : Space d) (huv : ‖u‖ = ‖v‖)
    (f : Space d → ℂ) :
    ∫ x : Space d, f (householderEquiv u v huv x) = ∫ y : Space d, f y := by
  let U := householderEquiv u v huv
  have hmeas : Measurable U := U.continuous.measurable
  have hmap : Measure.map U (volume : Measure (Space d)) = volume := by
    ext s hs
    rw [Measure.map_apply hmeas hs]
    exact householderEquiv_preimage_volume u v huv s
  by_cases hf : AEStronglyMeasurable f volume
  · have hf' : AEStronglyMeasurable f (Measure.map U volume) := by rwa [hmap]
    have hint := MeasureTheory.integral_map hmeas.aemeasurable hf'
    rw [hmap] at hint
    exact hint.symm
  · have hfe_not : ¬ AEStronglyMeasurable (fun x : Space d => f (U x)) volume := by
      intro hfe
      have hsm : StronglyMeasurable (fun y : Space d => hfe.mk (fun x => f (U x)) (U y)) :=
        hfe.stronglyMeasurable_mk.comp_measurable hmeas
      have hae : f =ᵐ[volume] fun y : Space d => hfe.mk (fun x => f (U x)) (U y) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub : {y : Space d | ¬ f y = hfe.mk (fun x => f (U x)) (U y)} =
            U ⁻¹' {x : Space d | ¬ f (U x) = hfe.mk (fun z => f (U z)) x} := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_preimage]
          rw [householderEquiv_invol u v huv y]
        rw [hsub, householderEquiv_preimage_volume u v huv,
          show (volume : Measure (Space d))
            {x : Space d | ¬ f (U x) = hfe.mk (fun z => f (U z)) x} = 0 from
            ae_iff.mp hfe.ae_eq_mk]
      exact hf ⟨_, hsm, hae⟩
    rw [integral_undef (fun h => hfe_not h.aestronglyMeasurable),
      integral_undef (fun h => hf h.aestronglyMeasurable)]

private def compactSupportToSchwartz {d : ℕ} (f : Space d → ℂ)
    (hf_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hf_cpt : HasCompactSupport f) :
    𝓢(Space d, ℂ) where
  toFun := f
  smooth' := hf_smooth
  decay' k n := by
    have hcont_d : Continuous (iteratedFDeriv ℝ n f) :=
      hf_smooth.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    have hcont : Continuous (fun x : Space d => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow k).mul hcont_d.norm
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hf_cpt hcont.continuousOn
    have hderiv_zero : ∀ m : ℕ, ∀ x : Space d, x ∉ tsupport f → iteratedFDeriv ℝ m f x = 0 := by
      intro m
      induction m with
      | zero =>
        intro x hx
        have hfx : f x = 0 := by
          by_contra hne
          exact hx (subset_closure hne)
        ext v
        simp [iteratedFDeriv_zero_apply, hfx]
      | succ m ih =>
        intro x hx
        have hev : iteratedFDeriv ℝ m f =ᶠ[𝓝 x] fun _ : Space d => 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
          exact ih y hy
        have hfderiv : fderiv ℝ (iteratedFDeriv ℝ m f) x = 0 :=
          ((hasFDerivAt_const
            (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => Space d) ℂ) x).congr_of_eventuallyEq
            hev).fderiv
        ext v
        simp [iteratedFDeriv_succ_apply_left, hfderiv]
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · have hxle := hC x hx
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (norm_nonneg _))] at hxle
      exact hxle.trans (le_max_left C 0)
    · rw [hderiv_zero n x hx, norm_zero, mul_zero]
      exact le_max_right C 0

private lemma invFourierTransform_mul_eq_conv {d : ℕ}
    (Ψ : 𝓢(Space d, ℂ)) {H : Space d → ℂ} (hH : Integrable H volume) (x : Space d) :
    invFourierTransform (fun ξ => Ψ ξ * H ξ) x =
      ∫ y : Space d, invFourierTransform (fun ξ => Ψ ξ) (x - y) * invFourierTransform H y := by
  let K : Space d → ℂ := invFourierTransform (fun ξ => Ψ ξ)
  have hK_eq : K = fun y => (𝓕⁻ Ψ) y := funext fun y => by
    change invFourierTransform (fun ξ => Ψ ξ) y = (𝓕⁻ Ψ) y
    rw [invFourierTransform_eq_fourierInv]
    exact (congrFun (SchwartzMap.fourierInv_coe Ψ) y).symm
  have hK_int : Integrable K volume := hK_eq ▸ (𝓕⁻ Ψ).integrable (μ := volume)
  have hK_cont : Continuous K := hK_eq ▸ (𝓕⁻ Ψ).continuous
  have hmeas : AEStronglyMeasurable
      (fun p : Space d × Space d => K (x - p.1) * (H p.2 * ePhase (inner ℝ p.1 p.2)))
      (volume.prod volume) := by
    have hm1 : Continuous (fun p : Space d × Space d => K (x - p.1)) :=
      hK_cont.comp (continuous_const.sub continuous_fst)
    have hm2 : AEStronglyMeasurable (fun p : Space d × Space d => H p.2) (volume.prod volume) :=
      hH.aestronglyMeasurable.comp_snd
    have hm3 : Continuous (fun p : Space d × Space d => ePhase (inner ℝ p.1 p.2)) := by
      unfold ePhase; fun_prop
    exact hm1.aestronglyMeasurable.mul (hm2.mul hm3.aestronglyMeasurable)
  have hprod_int : Integrable
      (fun p : Space d × Space d => K (x - p.1) * (H p.2 * ePhase (inner ℝ p.1 p.2)))
      (volume.prod volume) := by
    refine ((hK_int.comp_sub_left x).norm.mul_prod hH.norm).mono' hmeas
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_ePhase, mul_one]
  symm
  calc ∫ y : Space d, K (x - y) * invFourierTransform H y
      = ∫ y : Space d, ∫ ξ : Space d, K (x - y) * (H ξ * ePhase (inner ℝ y ξ)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [invFourierTransform, integral_const_mul]
    _ = ∫ ξ : Space d, ∫ y : Space d, K (x - y) * (H ξ * ePhase (inner ℝ y ξ)) :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ ξ : Space d, Ψ ξ * H ξ * ePhase (inner ℝ x ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        have h1 : (fun y : Space d => K (x - y) * (H ξ * ePhase (inner ℝ y ξ))) =
            fun y => (H ξ * ePhase (inner ℝ x ξ)) * (K (x - y) * ePhase (-inner ℝ (x - y) ξ)) := by
          ext y
          have hph : ePhase (inner ℝ y ξ) = ePhase (inner ℝ x ξ) * ePhase (-inner ℝ (x - y) ξ) := by
            rw [← ePhase_add, inner_sub_left]
            congr 1; ring
          rw [hph]; ring
        rw [h1, integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self (μ := volume)
            (fun z : Space d => K z * ePhase (-inner ℝ z ξ)) x]
        have hft : ∫ z : Space d, K z * ePhase (-inner ℝ z ξ) = Ψ ξ := by
          change fourierTransform K ξ = Ψ ξ
          rw [fourierTransform_eq_fourier, hK_eq]
          change (𝓕 (𝓕⁻ Ψ)) ξ = Ψ ξ
          rw [FourierInvPair.fourier_fourierInv_eq]
        rw [hft]; ring

private lemma eLorentzNorm_invFourierTransform_mul_le {d : ℕ}
    {p : ℝ} (hp1 : 1 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    (Ψ : 𝓢(Space d, ℂ)) {H : Space d → ℂ} (hH : Integrable H volume) :
    eLorentzNorm (invFourierTransform (fun ξ => Ψ ξ * H ξ)) p q volume ≤
      ENNReal.ofReal (2 * ((1 - (2 : ℝ) ^ (1 - p))⁻¹) ^ (1 / p) *
        ∫ z : Space d, ‖invFourierTransform (fun ξ => Ψ ξ) z‖) *
        eLorentzNorm (invFourierTransform H) p q volume := by
  let K : Space d → ℂ := invFourierTransform (fun ξ => Ψ ξ)
  let F : Space d → ℂ := invFourierTransform H
  have hK_eq : K = fun z => (𝓕⁻ Ψ) z := funext fun z => by
    change invFourierTransform (fun ξ => Ψ ξ) z = (𝓕⁻ Ψ) z
    rw [invFourierTransform_eq_fourierInv]
    exact (congrFun (SchwartzMap.fourierInv_coe Ψ) z).symm
  have hK_int : Integrable K volume := hK_eq ▸ (𝓕⁻ Ψ).integrable (μ := volume)
  have hK_cont : Continuous K := hK_eq ▸ (𝓕⁻ Ψ).continuous
  have hF_cont : Continuous F := continuous_invFourierTransform hH
  have hF_bdd : ∀ y : Space d, ‖F y‖ ≤ ∫ ξ : Space d, ‖H ξ‖ := fun y => by
    calc ‖F y‖ ≤ ∫ ξ : Space d, ‖H ξ * ePhase (inner ℝ y ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : Space d, ‖H ξ‖ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, norm_ePhase, mul_one]
  set A : ℝ := ∫ z : Space d, ‖K z‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hA_lint : ∫⁻ z : Space d, ENNReal.ofReal ‖K z‖ = ENNReal.ofReal A :=
    (ofReal_integral_eq_lintegral_ofReal hK_int.norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
  let w : Space d → Space d → ℝ≥0∞ := fun x y => ENNReal.ofReal ‖K (x - y)‖
  have hw : Measurable (Function.uncurry w) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hK_cont.comp (continuous_fst.sub continuous_snd)).norm.measurable)
  have hwA : ∀ x : Space d, ∫⁻ y : Space d, w x y ≤ ENNReal.ofReal A := fun x => by
    simp only [w]
    rw [MeasureTheory.lintegral_sub_left_eq_self (fun z => ENNReal.ofReal ‖K z‖) x, hA_lint]
  have hwB : ∀ y : Space d, ∫⁻ x : Space d, w x y ≤ ENNReal.ofReal A := fun y => by
    simp only [w]
    rw [MeasureTheory.lintegral_sub_right_eq_self (fun z => ENNReal.ofReal ‖K z‖) y, hA_lint]
  have hGF : ∀ x : Space d,
      ENNReal.ofReal ‖invFourierTransform (fun ξ => Ψ ξ * H ξ) x‖ ≤
        ∫⁻ y : Space d, w x y * ENNReal.ofReal ‖F y‖ := fun x => by
    rw [invFourierTransform_mul_eq_conv Ψ hH x]
    have hKF_int : Integrable (fun y : Space d => K (x - y) * F y) volume := by
      refine ((hK_int.comp_sub_left x).norm.mul_const (∫ ξ : Space d, ‖H ξ‖)).mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hF_cont.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF_bdd y) (norm_nonneg _)
    calc ENNReal.ofReal ‖∫ y : Space d, K (x - y) * F y‖
        ≤ ENNReal.ofReal (∫ y : Space d, ‖K (x - y) * F y‖) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ y : Space d, ENNReal.ofReal ‖K (x - y) * F y‖ :=
          ofReal_integral_eq_lintegral_ofReal hKF_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫⁻ y : Space d, w x y * ENNReal.ofReal ‖F y‖ := by
          refine lintegral_congr fun y => ?_
          simp only [w, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  have hschur := eLorentzNorm_schur_le hp1 hq hw hA hA hwA hwB hF_cont.measurable hGF
  have hA_pow : A ^ (1 - 1 / p) * A ^ (1 / p) = A := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have h1p : (1 : ℝ) - 1 / p ≠ 0 := by
        have : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp1
        linarith
      rw [← hA0, Real.zero_rpow h1p, zero_mul]
    · rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
  refine hschur.trans_eq ?_
  congr 2
  rw [mul_assoc, hA_pow]

private lemma bound_L2_le_L3
    (d : ℕ) (hd : 3 ≤ d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (q : ℝ≥0∞) (hq : ENNReal.ofReal p ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        (⨆ k : ℤ,
          eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
            p q volume) ≤
          ENNReal.ofReal C *
            ⨆ t ∈ Ioi (0 : ℝ),
              ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
                eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume := by
  have hp : 0 < p := by linarith
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0] at hq
    exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  have hd0 : 0 < d := by omega
  let e₀ : Space d := EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have htend : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) • e₀) atTop (𝓝 (0 : Space d)) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have h1 : ε⁻¹ < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact (inv_lt_comm₀ (by positivity) hε).mpr h1
    simpa using h0.smul_const e₀
  have hξ₀ : ∃ ξ₀ : Space d, ξ₀ ≠ 0 ∧ fourierTransform (fun y => g y) ξ₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hft0 : ∀ ξ : Space d, (𝓕 g) ξ = 0 := by
      intro ξ
      by_cases hξ : ξ = 0
      · subst hξ
        have h1 : Tendsto (fun n : ℕ => (𝓕 g) ((((n : ℝ) + 1)⁻¹) • e₀)) atTop (𝓝 ((𝓕 g) 0)) :=
          (𝓕 g).continuous.continuousAt.tendsto.comp htend
        have h2 : (fun n : ℕ => (𝓕 g) ((((n : ℝ) + 1)⁻¹) • e₀)) = fun _ => 0 := by
          ext n
          have hne : (((n : ℝ) + 1)⁻¹) • e₀ ≠ 0 := by
            rw [← norm_ne_zero_iff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
              abs_of_pos (by positivity)]
            positivity
          have hval := hall _ hne
          rwa [fourierTransform_eq_fourier] at hval
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      · have hval := hall ξ hξ
        rwa [fourierTransform_eq_fourier] at hval
    have hFg_zero : 𝓕 g = 0 := SchwartzMap.ext hft0
    have hg_zero : g = 0 := by
      have hinv : (𝓕⁻ (𝓕 g : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ)) = g :=
        FourierPair.fourierInv_fourier_eq g
      rw [hFg_zero] at hinv
      rw [← hinv]
      ext x
      change (𝓕⁻ (0 : 𝓢(Space d, ℂ))) x = 0
      rw [congrFun (SchwartzMap.fourierInv_coe (0 : 𝓢(Space d, ℂ))) x,
        ← invFourierTransform_eq_fourierInv]
      simp [invFourierTransform]
    obtain ⟨x, hx⟩ := hg_ne
    exact hx (by rw [hg_zero]; rfl)
  obtain ⟨ξ₀, hξ₀_ne, hghat_ne⟩ := hξ₀
  have hFg_ne : (𝓕 g) ξ₀ ≠ 0 := by rwa [fourierTransform_eq_fourier] at hghat_ne
  set r₀ : ℝ := ‖ξ₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hξ₀_ne
  let K : Set (Space d) := {ξ : Space d | (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : Space d) 2 := fun ξ hξ => by
    simp [Metric.mem_closedBall, hξ.2]
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset hK_closed hK_sub
  have hsupp_K : tsupport part.η ⊆ K := fun ξ hξ =>
    let ⟨h1, h2⟩ := part.supp_annulus hξ
    ⟨h1.le, h2.le⟩
  let sOf : K → ℝ := fun ξ => ‖(ξ : Space d)‖ / r₀
  have hsOf_pos : ∀ ξ : K, 0 < sOf ξ := fun ξ =>
    div_pos (lt_of_lt_of_le (by norm_num) ξ.2.1) hr₀
  have hnorm_scaled : ∀ ξ : K, ‖(sOf ξ)⁻¹ • (ξ : Space d)‖ = ‖ξ₀‖ := fun ξ => by
    have hξpos : 0 < ‖(ξ : Space d)‖ := lt_of_lt_of_le (by norm_num) ξ.2.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsOf_pos ξ))]
    simp only [sOf, r₀]
    have h1 : ‖(ξ : Space d)‖ ≠ 0 := hξpos.ne'
    have h2 : ‖ξ₀‖ ≠ 0 := hr₀.ne'
    field_simp
  let UOf : K → (Space d ≃ₗᵢ[ℝ] Space d) := fun ξ =>
    householderEquiv ((sOf ξ)⁻¹ • (ξ : Space d)) ξ₀ (hnorm_scaled ξ)
  have hδ_ex : ∀ ξ : K, ∃ δ : ℝ, 0 < δ ∧
      ∀ η ∈ Metric.ball (ξ : Space d) (2 * δ), (𝓕 g) (UOf ξ ((sOf ξ)⁻¹ • η)) ≠ 0 := by
    intro ξ
    have hf_cont : Continuous (fun η : Space d => (𝓕 g) (UOf ξ ((sOf ξ)⁻¹ • η))) :=
      (𝓕 g).continuous.comp ((UOf ξ).continuous.comp (continuous_const_smul (sOf ξ)⁻¹))
    have hf_at : (𝓕 g) (UOf ξ ((sOf ξ)⁻¹ • (ξ : Space d))) ≠ 0 := by
      simp only [UOf]
      rwa [householderEquiv_apply]
    have hnhds : {η : Space d | (𝓕 g) (UOf ξ ((sOf ξ)⁻¹ • η)) ≠ 0} ∈ 𝓝 (ξ : Space d) :=
      (isOpen_ne.preimage hf_cont).mem_nhds hf_at
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ρ / 2, half_pos hρ, fun η hη => hball ?_⟩
    simpa [show 2 * (ρ / 2) = ρ by ring] using hη
  classical
  let δOf : K → ℝ := fun ξ => Classical.choose (hδ_ex ξ)
  have hδOf_pos : ∀ ξ : K, 0 < δOf ξ := fun ξ => (Classical.choose_spec (hδ_ex ξ)).1
  have hδOf_spec : ∀ ξ : K, ∀ η ∈ Metric.ball (ξ : Space d) (2 * δOf ξ),
      (𝓕 g) (UOf ξ ((sOf ξ)⁻¹ • η)) ≠ 0 := fun ξ => (Classical.choose_spec (hδ_ex ξ)).2
  obtain ⟨S, hScov⟩ := hK_cpt.elim_finite_subcover
    (fun ξ : K => Metric.ball (ξ : Space d) (δOf ξ / 2))
    (fun _ => Metric.isOpen_ball)
    (fun ξ hξ => Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, Metric.mem_ball_self (half_pos (hδOf_pos ⟨ξ, hξ⟩))⟩)
  let N : ℕ := S.card
  let pt : Fin N → K := fun i => (S.equivFin.symm i).1
  let bBump : Fin N → ContDiffBump (0 : Space d) := fun _ =>
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let bRaw : ∀ i : Fin N, ContDiffBump (pt i : Space d) := fun i =>
    { rIn := δOf (pt i) / 2
      rOut := δOf (pt i)
      rIn_pos := half_pos (hδOf_pos (pt i))
      rIn_lt_rOut := half_lt_self (hδOf_pos (pt i)) }
  let b : ℕ → Space d → ℝ := fun i η => if h : i < N then (bRaw ⟨i, h⟩) η else 0
  have hb_smooth : ∀ i : ℕ, i < N → ContDiff ℝ (∞ : WithTop ℕ∞) (b i) := by
    intro i hi
    have heq : b i = fun η => (bRaw ⟨i, hi⟩) η := funext fun η => dif_pos hi
    rw [heq]
    exact (bRaw ⟨i, hi⟩).contDiff
  have hb_zero : ∀ i : Fin N, ∀ η : Space d, η ∉ Metric.closedBall (pt i : Space d) (δOf (pt i)) →
      b i.val η = 0 := by
    intro i η hnot
    simp only [b, dif_pos i.isLt]
    by_contra hne
    have hmem : η ∈ Function.support (bRaw i) := hne
    rw [(bRaw i).support_eq] at hmem
    exact hnot (Metric.ball_subset_closedBall hmem)
  let χ : Fin N → Space d → ℝ := fun i η =>
    (∏ j ∈ Finset.range i.val, (1 - b j η)) * b i.val η
  have hχ_sum : ∀ η ∈ K, ∑ i : Fin N, χ i η = 1 := by
    intro η hη
    have hcov := hScov hη
    simp only [Set.mem_iUnion] at hcov
    obtain ⟨ξ, hξS, hball⟩ := hcov
    let i₀ : Fin N := S.equivFin ⟨ξ, hξS⟩
    have hpt_i₀ : pt i₀ = ξ := by
      simp only [pt, i₀, Equiv.symm_apply_apply]
    have hb1 : b i₀.val η = 1 := by
      simp only [b, dif_pos i₀.isLt]
      refine (bRaw i₀).one_of_mem_closedBall ?_
      change η ∈ Metric.closedBall (pt i₀ : Space d) (δOf (pt i₀) / 2)
      rw [hpt_i₀]
      exact Metric.ball_subset_closedBall hball
    have hprod0 : ∏ j ∈ Finset.range N, (1 - b j η) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr i₀.isLt) (by rw [hb1, sub_self])
    have htel := telescoping_partition_sum N b η
    rw [hprod0, add_zero] at htel
    have hsum_eq : ∑ i : Fin N, χ i η =
        ∑ j ∈ Finset.range N, (∏ l ∈ Finset.range j, (1 - b l η)) * b j η :=
      Fin.sum_univ_eq_sum_range (fun j => (∏ l ∈ Finset.range j, (1 - b l η)) * b j η) N
    rw [hsum_eq, htel]
  have hχ_smooth : ∀ i : Fin N, ContDiff ℝ (∞ : WithTop ℕ∞) (χ i) := by
    intro i
    have hprod_smooth : ∀ (s : Finset ℕ), (∀ j ∈ s, j < N) →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun η : Space d => ∏ j ∈ s, (1 - b j η)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        simpa using (contDiff_const : ContDiff ℝ (∞ : WithTop ℕ∞) (fun _ : Space d => (1 : ℝ)))
      | insert a s ha ih =>
        have heq : (fun η : Space d => ∏ j ∈ insert a s, (1 - b j η)) =
            fun η => (1 - b a η) * ∏ j ∈ s, (1 - b j η) := by
          ext η; exact Finset.prod_insert ha
        rw [heq]
        exact (contDiff_const.sub (hb_smooth a (hs a (Finset.mem_insert_self a s)))).mul
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact (hprod_smooth (Finset.range i.val) fun j hj =>
      lt_trans (Finset.mem_range.mp hj) i.isLt).mul (hb_smooth i.val i.isLt)
  let fFn : Fin N → Space d → ℂ := fun i η => (𝓕 g) (UOf (pt i) ((sOf (pt i))⁻¹ • η))
  have hfFn_smooth : ∀ i : Fin N, ContDiff ℝ (∞ : WithTop ℕ∞) (fFn i) := fun i =>
    (𝓕 g).smooth'.comp
      (((UOf (pt i)).toContinuousLinearMap.comp
        ((sOf (pt i))⁻¹ • ContinuousLinearMap.id ℝ (Space d))).contDiff)
  let ψFn : Fin N → Space d → ℂ := fun i η => part.η η * (χ i η : ℂ) * (fFn i η)⁻¹
  have hψ_smooth : ∀ i : Fin N, ContDiff ℝ (∞ : WithTop ℕ∞) (ψFn i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro η
    by_cases hball : η ∈ Metric.ball (pt i : Space d) (2 * δOf (pt i))
    · have hne : fFn i η ≠ 0 := hδOf_spec (pt i) η hball
      have hinv_contDiffAt : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y => (fFn i y)⁻¹) η := by
        have hnsq_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => Complex.normSq (fFn i y)) := by
          have heq : (fun y => Complex.normSq (fFn i y)) =
              fun y => (Complex.reCLM (fFn i y)) ^ 2 + (Complex.imCLM (fFn i y)) ^ 2 := by
            ext y; simp [Complex.normSq_apply, sq]
          rw [heq]
          exact ((Complex.reCLM.contDiff.comp (hfFn_smooth i)).pow 2).add
            ((Complex.imCLM.contDiff.comp (hfFn_smooth i)).pow 2)
        have hnsq_ne : Complex.normSq (fFn i η) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
        have hconj_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => Complex.conjCLE (fFn i y)) :=
          Complex.conjCLE.contDiff.comp (hfFn_smooth i)
        have heq_inv : (fun y => (fFn i y)⁻¹) =
            fun y => (Complex.normSq (fFn i y))⁻¹ • Complex.conjCLE (fFn i y) := by
          ext y
          by_cases hy : fFn i y = 0
          · simp [hy]
          · have hns : (Complex.normSq (fFn i y) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hy).ne'
            rw [Complex.real_smul, Complex.ofReal_inv]
            apply mul_left_cancel₀ hy
            rw [mul_inv_cancel₀ hy]
            have hmc : fFn i y * Complex.conjCLE (fFn i y) = (Complex.normSq (fFn i y) : ℂ) :=
              Complex.mul_conj (fFn i y)
            calc (1 : ℂ) = (Complex.normSq (fFn i y) : ℂ)⁻¹ * (Complex.normSq (fFn i y) : ℂ) :=
                  (inv_mul_cancel₀ hns).symm
              _ = (Complex.normSq (fFn i y) : ℂ)⁻¹ * (fFn i y * Complex.conjCLE (fFn i y)) := by
                  rw [hmc]
              _ = fFn i y * ((Complex.normSq (fFn i y) : ℂ)⁻¹ * Complex.conjCLE (fFn i y)) := by
                  ring
        rw [heq_inv]
        exact (hnsq_smooth.contDiffAt.inv hnsq_ne).smul hconj_smooth.contDiffAt
      have hnum : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => part.η y * (χ i y : ℂ)) :=
        part.smooth.mul (Complex.ofRealCLM.contDiff.comp (hχ_smooth i))
      exact hnum.contDiffAt.mul hinv_contDiffAt
    · have hnot_closed : η ∉ Metric.closedBall (pt i : Space d) (δOf (pt i)) := by
        intro hc
        apply hball
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hc
        linarith [hδOf_pos (pt i)]
      have hev : ψFn i =ᶠ[𝓝 η] fun _ => (0 : ℂ) := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot_closed] with y hy
        have hb0 : b i.val y = 0 := hb_zero i y hy
        simp [ψFn, χ, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ_cpt : ∀ i : Fin N, HasCompactSupport (ψFn i) := by
    intro i
    have hsub : tsupport (ψFn i) ⊆ Metric.closedBall (pt i : Space d) (δOf (pt i)) := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro η hη
      by_contra hnot
      have hb0 : b i.val η = 0 := hb_zero i η hnot
      exact hη (by simp [ψFn, χ, hb0])
    exact (isCompact_closedBall (pt i : Space d) (δOf (pt i))).of_isClosed_subset
      (isClosed_tsupport _) hsub
  let Ψ : Fin N → 𝓢(Space d, ℂ) := fun i =>
    compactSupportToSchwartz (ψFn i) (hψ_smooth i) (hψ_cpt i)
  have hdecomp : ∀ η : Space d, part.η η = ∑ i : Fin N, Ψ i η * fFn i η := by
    intro η
    have hterm : ∀ i : Fin N, Ψ i η * fFn i η = part.η η * (χ i η : ℂ) := by
      intro i
      change part.η η * (χ i η : ℂ) * (fFn i η)⁻¹ * fFn i η = part.η η * (χ i η : ℂ)
      by_cases hc : η ∈ Metric.closedBall (pt i : Space d) (δOf (pt i))
      · have hball : η ∈ Metric.ball (pt i : Space d) (2 * δOf (pt i)) := by
          rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hc; linarith [hδOf_pos (pt i)]
        have hne : fFn i η ≠ 0 := hδOf_spec (pt i) η hball
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      · have hb0 : b i.val η = 0 := hb_zero i η hc
        simp [χ, hb0]
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hηK : η ∈ K
    · have hsum1 : ∑ i : Fin N, (χ i η : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hχ_sum η hηK, Complex.ofReal_one]
      rw [hsum1, mul_one]
    · have hη0 : part.η η = 0 := by
        by_contra hne
        exact hηK (hsupp_K (subset_closure hne))
      rw [hη0, zero_mul]
  obtain ⟨C_sum, hC_sum1, hfin_sum⟩ := eLorentzNorm_finset_sum_le hp hq0
  let Kp : ℝ := 2 * ((1 - (2 : ℝ) ^ (1 - p))⁻¹) ^ (1 / p)
  have hKp_nonneg : 0 ≤ Kp := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (1 - p))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    positivity
  let Ci : Fin N → ℝ := fun i =>
    Kp * (∫ z : Space d, ‖invFourierTransform (fun ξ => Ψ i ξ) z‖) *
      ((sOf (pt i)) ^ d * (sOf (pt i)) ^ (-(d : ℝ) / p))
  have hCi_nonneg : ∀ i : Fin N, 0 ≤ Ci i := fun i =>
    mul_nonneg (mul_nonneg hKp_nonneg (integral_nonneg fun _ => norm_nonneg _))
      (mul_nonneg (pow_nonneg (hsOf_pos (pt i)).le d)
        (Real.rpow_nonneg (hsOf_pos (pt i)).le _))
  let C_tot : ℝ := max 1 (C_sum ^ N * ∑ i : Fin N, Ci i)
  refine ⟨C_tot, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro m₀ hm₀ ⟨M, hm_bdd⟩
  set L3 : ℝ≥0∞ := ⨆ t ∈ Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
      eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume
  refine iSup_le fun k => ?_
  let H : Fin N → Space d → ℂ := fun i η => m₀ ((2 : ℝ) ^ k * ‖η‖) * fFn i η
  have hH_int : ∀ i : Fin N, Integrable (H i) volume := by
    intro i
    let T : Space d → Space d := fun η => UOf (pt i) ((sOf (pt i))⁻¹ • η)
    have hT_meas : Measurable T :=
      ((UOf (pt i)).continuous.comp (continuous_const_smul (sOf (pt i))⁻¹)).measurable
    have hT_map : Measure.map T (volume : Measure (Space d)) =
        ENNReal.ofReal ((sOf (pt i)) ^ d) • (volume : Measure (Space d)) := by
      have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
      ext s hs
      rw [Measure.map_apply hT_meas hs, Measure.smul_apply, smul_eq_mul]
      have hpre : T ⁻¹' s = ((sOf (pt i))⁻¹ • ·) ⁻¹' ((UOf (pt i)) ⁻¹' s) := rfl
      rw [hpre, (volume : Measure (Space d)).addHaar_preimage_smul (inv_ne_zero (hsOf_pos (pt i)).ne'),
        hdim, inv_pow, inv_inv, abs_of_pos (pow_pos (hsOf_pos (pt i)) d),
        householderEquiv_preimage_volume]
    have hf_int : Integrable (fFn i) volume := by
      have hFg_smul : Integrable (fun ζ : Space d => (𝓕 g) ζ) (Measure.map T volume) := by
        rw [hT_map]
        exact ((𝓕 g).integrable (μ := volume)).smul_measure ENNReal.ofReal_ne_top
      exact (integrable_map_measure (𝓕 g).continuous.aestronglyMeasurable
        hT_meas.aemeasurable).mp hFg_smul
    have hH_meas : AEStronglyMeasurable (H i) volume :=
      ((hm₀.comp (continuous_const.mul continuous_norm).measurable).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable
    refine (hf_int.norm.const_mul (max M 0)).mono' hH_meas (Eventually.of_forall fun η => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hm_bdd _).trans (le_max_left _ _)) (norm_nonneg _)
  have hterm_int : ∀ i : Fin N, ∀ x : Space d,
      Integrable (fun η : Space d => Ψ i η * H i η * ePhase (inner ℝ x η)) volume := by
    intro i x
    obtain ⟨BΨ, hBΨ⟩ := (Ψ i).decay' 0 0
    have hBΨ' : ∀ η : Space d, ‖Ψ i η‖ ≤ max BΨ 0 := fun η => by
      have h1 := hBΨ η
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
      exact h1.trans (le_max_left _ _)
    have hm : AEStronglyMeasurable
        (fun η : Space d => Ψ i η * H i η * ePhase (inner ℝ x η)) volume :=
      ((Ψ i).continuous.aestronglyMeasurable.mul (hH_int i).aestronglyMeasurable).mul
        (by unfold ePhase; fun_prop : Continuous fun η : Space d => ePhase (inner ℝ x η)).aestronglyMeasurable
    refine ((hH_int i).norm.const_mul (max BΨ 0)).mono' hm (Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_mul, norm_ePhase, mul_one]
    exact mul_le_mul_of_nonneg_right (hBΨ' η) (norm_nonneg _)
  have hsplit : invFourierTransform (fun η => part.η η * m₀ ((2 : ℝ) ^ k * ‖η‖)) =
      fun x => ∑ i : Fin N, invFourierTransform (fun η => Ψ i η * H i η) x := by
    ext x
    unfold invFourierTransform
    have heq : (fun η : Space d => part.η η * m₀ ((2 : ℝ) ^ k * ‖η‖) * ePhase (inner ℝ x η)) =
        fun η => ∑ i : Fin N, Ψ i η * H i η * ePhase (inner ℝ x η) := by
      ext η
      rw [hdecomp η, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [H]; ring
    rw [heq, integral_finsetSum _ fun i _ => hterm_int i x]
  have hH_lorentz : ∀ i : Fin N,
      eLorentzNorm (invFourierTransform (H i)) p q volume ≤
        ENNReal.ofReal ((sOf (pt i)) ^ d * (sOf (pt i)) ^ (-(d : ℝ) / p)) * L3 := by
    intro i
    set s := sOf (pt i)
    have hs : 0 < s := hsOf_pos (pt i)
    let U := UOf (pt i)
    have hU_inner : ∀ a b : Space d, inner ℝ (U a) (U b) = inner ℝ a b := fun a b => by
      have h1 := norm_sub_sq_real (U a) (U b)
      have h2 := norm_sub_sq_real a b
      rw [← map_sub, U.norm_map, U.norm_map, U.norm_map] at h1
      linarith
    set t_i : ℝ := (2 : ℝ) ^ k * s
    have ht_i : 0 < t_i := mul_pos (zpow_pos (by norm_num) k) hs
    let Gt : Space d → ℂ :=
      invFourierTransform (fun ζ => m₀ (t_i * ‖ζ‖) * fourierTransform (fun y => g y) ζ)
    have hinv_eq : invFourierTransform (H i) =
        fun x : Space d => (((s ^ d : ℝ) : ℂ)) * Gt (s • U x) := by
      ext x
      unfold invFourierTransform
      let Φ : Space d → ℂ := fun ζ =>
        m₀ (t_i * ‖ζ‖) * fourierTransform (fun y => g y) ζ * ePhase (inner ℝ (s • U x) ζ)
      have hintegrand : (fun η : Space d => H i η * ePhase (inner ℝ x η)) =
          fun η => Φ (U (s⁻¹ • η)) := by
        ext η
        have hnorm : (2 : ℝ) ^ k * ‖η‖ = t_i * ‖U (s⁻¹ • η)‖ := by
          rw [U.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
          simp only [t_i]
          have hsne : s ≠ 0 := hs.ne'
          field_simp
        have hinner : inner ℝ x η = inner ℝ (s • U x) (U (s⁻¹ • η)) := by
          rw [inner_smul_left, hU_inner, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
            mul_inv_cancel₀ hs.ne', one_mul]
        simp only [H, fFn, Φ]
        rw [hnorm, hinner, fourierTransform_eq_fourier]
        rfl
      rw [hintegrand,
        integral_comp_smul_space (fun y : Space d => Φ (U y)) (inv_pos.mpr hs),
        inv_pow, inv_inv, integral_comp_householderEquiv _ _ _ Φ]
      rfl
    rw [hinv_eq, eLorentzNorm_const_mul _ _ hp q volume]
    have hnorm_sd : ‖((s ^ d : ℝ) : ℂ)‖ = s ^ d := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs d)]
    rw [hnorm_sd]
    have hU_eq : eLorentzNorm (fun x : Space d => Gt (s • U x)) p q volume =
        eLorentzNorm (fun z : Space d => Gt (s • z)) p q volume :=
      eLorentzNorm_comp_preimage (fun z : Space d => Gt (s • z)) U p q volume volume
        (householderEquiv_preimage_volume _ _ _)
    rw [hU_eq, eLorentzNorm_comp_smul Gt hs hp q, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hs.le d)]
    have hGt_eq : eLorentzNorm Gt p q volume =
        ENNReal.ofReal (t_i ^ ((d : ℝ) / p)) *
          eLorentzNorm (radialMultiplierDilatedOp m₀ t_i g) p q volume :=
      (eLorentzNorm_radialMultiplierDilatedOp m₀ ht_i g hp q).symm
    rw [hGt_eq]
    refine mul_le_mul le_rfl ?_ zero_le zero_le
    exact le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
      ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
        eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume) t_i ht_i
  have hterm_lorentz : ∀ i : Fin N,
      eLorentzNorm (invFourierTransform (fun η => Ψ i η * H i η)) p q volume ≤
        ENNReal.ofReal (Ci i) * L3 := by
    intro i
    calc eLorentzNorm (invFourierTransform (fun η => Ψ i η * H i η)) p q volume
        ≤ ENNReal.ofReal (Kp * ∫ z : Space d, ‖invFourierTransform (fun ξ => Ψ i ξ) z‖) *
            eLorentzNorm (invFourierTransform (H i)) p q volume :=
          eLorentzNorm_invFourierTransform_mul_le hp1 hq (Ψ i) (hH_int i)
      _ ≤ ENNReal.ofReal (Kp * ∫ z : Space d, ‖invFourierTransform (fun ξ => Ψ i ξ) z‖) *
            (ENNReal.ofReal ((sOf (pt i)) ^ d * (sOf (pt i)) ^ (-(d : ℝ) / p)) * L3) :=
          mul_le_mul le_rfl (hH_lorentz i) zero_le zero_le
      _ = ENNReal.ofReal (Ci i) * L3 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hKp_nonneg
            (integral_nonneg fun _ => norm_nonneg _))]
  rw [hsplit]
  calc eLorentzNorm (fun x => ∑ i : Fin N, invFourierTransform (fun η => Ψ i η * H i η) x) p q volume
      ≤ ENNReal.ofReal (C_sum ^ (Finset.univ : Finset (Fin N)).card) *
          ∑ i : Fin N, eLorentzNorm (invFourierTransform (fun η => Ψ i η * H i η)) p q volume :=
        hfin_sum Finset.univ (fun i => invFourierTransform (fun η => Ψ i η * H i η)) volume
    _ ≤ ENNReal.ofReal (C_sum ^ N) * ∑ i : Fin N, ENNReal.ofReal (Ci i) * L3 := by
        rw [Finset.card_fin]
        exact mul_le_mul le_rfl (Finset.sum_le_sum fun i _ => hterm_lorentz i) zero_le zero_le
    _ = ENNReal.ofReal (C_sum ^ N * ∑ i : Fin N, Ci i) * L3 := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hCi_nonneg i,
          ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) N)]
    _ ≤ ENNReal.ofReal C_tot * L3 :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl zero_le zero_le

private lemma nontrivial_space_of_le {d : ℕ} (hd : 3 ≤ d) : Nontrivial (Space d) := by
  have hd0 : 0 < d := by omega
  refine ⟨⟨EuclideanSpace.single (⟨0, hd0⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
  have h1 : ‖EuclideanSpace.single (⟨0, hd0⟩ : Fin d) (1 : ℝ)‖ = ‖(0 : Space d)‖ := congrArg norm h
  simp at h1

private lemma eLorentzNorm_comp_preimage_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {F : β → ℂ} (hF : Measurable F) (f : α → β) (p : ℝ) (q : ℝ≥0∞)
    (μ : Measure α) (ν : Measure β)
    (hf : ∀ s : Set β, MeasurableSet s → μ (f ⁻¹' s) = ν s) :
    eLorentzNorm (fun x => F (f x)) p q μ = eLorentzNorm F p q ν := by
  unfold eLorentzNorm
  have hset : ∀ t : ℝ, μ {x : α | t < ‖F (f x)‖} = ν {y : β | t < ‖F y‖} := fun t =>
    hf {y : β | t < ‖F y‖} (measurableSet_lt measurable_const hF.norm)
  simp_rw [hset]

private lemma eLorentzNorm_radial_restrict {d : ℕ} (hd : 3 ≤ d)
    {f : ℝ → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_pos : A ⊆ Ioi (0 : ℝ)) :
    eLorentzNorm (fun x : Space d => f ‖x‖) p q (volume.restrict {x : Space d | ‖x‖ ∈ A}) =
      ((volume : Measure (Space d)).toSphere univ) ^ (1 / p) *
        eLorentzNorm f p q
          (((volume : Measure ℝ).restrict A).withDensity
            (fun r => ENNReal.ofReal (r ^ (d - 1)))) := by
  haveI : Nontrivial (Space d) := nontrivial_space_of_le hd
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere univ
  have hω_top : ω_sph ≠ (⊤ : ℝ≥0∞) := (measure_lt_top (volume : Measure (Space d)).toSphere univ).ne
  let ν : Measure ℝ := ((volume : Measure ℝ).restrict A).withDensity
    (fun r => ENNReal.ofReal (r ^ (d - 1)))
  have hmap_sub : Measure.map (Subtype.val : Ioi (0 : ℝ) → ℝ)
      ((volume : Measure ℝ).comap Subtype.val) = (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) := by
    ext u hu
    rw [Measure.map_apply measurable_subtype_coe hu,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ ht => (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image' ht)
        volume (measurable_subtype_coe hu),
      Subtype.image_preimage_coe, Measure.restrict_apply hu, inter_comm]
  have hpre : ∀ s : Set ℝ, MeasurableSet s →
      ((volume : Measure (Space d)).restrict {x : Space d | ‖x‖ ∈ A}) (norm ⁻¹' s) =
        (ω_sph • ν) s := by
    intro s hs
    have hSA_meas : MeasurableSet (s ∩ A) := hs.inter hA_meas
    have hSA_pos : s ∩ A ⊆ Ioi (0 : ℝ) := fun r hr => hA_pos hr.2
    have hnorm_s : MeasurableSet (norm ⁻¹' s : Set (Space d)) := continuous_norm.measurable hs
    rw [Measure.restrict_apply hnorm_s, Measure.smul_apply, smul_eq_mul]
    have hset_eq : (norm ⁻¹' s : Set (Space d)) ∩ {x : Space d | ‖x‖ ∈ A} =
        {x : Space d | ‖x‖ ∈ s ∩ A} := by
      ext x; simp [Set.mem_inter_iff]
    rw [hset_eq]
    have hcompl_meas : MeasurableSet (({(0 : Space d)}ᶜ : Set (Space d))) :=
      (measurableSet_singleton _).compl
    have hsub_eq : Subtype.val '' {x : ({(0 : Space d)}ᶜ : Set (Space d)) | ‖x.1‖ ∈ s ∩ A} =
        {x : Space d | ‖x‖ ∈ s ∩ A} := by
      ext x
      constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx
        have hx0 : x ≠ 0 := by
          intro h0
          have hx' : ‖x‖ ∈ s ∩ A := hx
          rw [h0, norm_zero] at hx'
          exact (lt_irrefl (0 : ℝ)) (hSA_pos hx')
        exact ⟨⟨x, hx0⟩, hx, rfl⟩
    have hpre_sph : homeomorphUnitSphereProd (Space d) ⁻¹'
        ((univ : Set (Metric.sphere (0 : Space d) 1)) ×ˢ (Subtype.val ⁻¹' (s ∩ A))) =
        {x : ({(0 : Space d)}ᶜ : Set (Space d)) | ‖x.1‖ ∈ s ∩ A} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, Set.mem_setOf_eq,
        homeomorphUnitSphereProd_apply_snd_coe]
    have hmeas_prod : MeasurableSet
        ((univ : Set (Metric.sphere (0 : Space d) 1)) ×ˢ (Subtype.val ⁻¹' (s ∩ A) : Set (Set.Ioi (0 : ℝ)))) :=
      MeasurableSet.univ.prod (measurable_subtype_coe hSA_meas)
    have hvol_eq : (volume : Measure (Space d)) {x : Space d | ‖x‖ ∈ s ∩ A} =
        ω_sph * (Measure.volumeIoiPow (d - 1)) (Subtype.val ⁻¹' (s ∩ A)) := by
      have hset_meas : MeasurableSet {x : ({(0 : Space d)}ᶜ : Set (Space d)) | ‖x.1‖ ∈ s ∩ A} :=
        (continuous_norm.measurable.comp measurable_subtypeVal) hSA_meas
      rw [← hsub_eq,
        ← Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ ht => (MeasurableEmbedding.subtype_coe hcompl_meas).measurableSet_image' ht)
          volume hset_meas,
        ← hpre_sph,
        ← Measure.map_apply (homeomorphUnitSphereProd (Space d)).continuous.measurable hmeas_prod,
        (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd.map_eq,
        hdim, Measure.prod_prod]
    rw [hvol_eq]
    congr 1
    rw [Measure.volumeIoiPow, withDensity_apply _ (measurable_subtype_coe hSA_meas),
      ← lintegral_indicator (measurable_subtype_coe hSA_meas)]
    have hind : (Subtype.val ⁻¹' (s ∩ A)).indicator
        (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) =
        fun r : Ioi (0 : ℝ) =>
          (s ∩ A).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (d - 1))) r.1 :=
      funext fun _ => rfl
    rw [hind]
    have hg_meas : Measurable ((s ∩ A).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (d - 1)))) :=
      (ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (d - 1))).indicator
        hSA_meas
    rw [← lintegral_map hg_meas measurable_subtype_coe, hmap_sub,
      lintegral_indicator hSA_meas, Measure.restrict_restrict hSA_meas,
      inter_eq_left.mpr hSA_pos]
    change ∫⁻ t in s ∩ A, ENNReal.ofReal (t ^ (d - 1)) =
      (((volume : Measure ℝ).restrict A).withDensity (fun r => ENNReal.ofReal (r ^ (d - 1)))) s
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  rw [eLorentzNorm_comp_preimage_measurable hf norm p q _ (ω_sph • ν) hpre,
    eLorentzNorm_smul_measure f hp q ν hω_top]

private lemma lintegral_one_add_abs_rpow_neg_le {α : ℝ} (hα : 1 < α) :
    ∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-α)) ≤
      ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (1 - α))⁻¹) := by
  have hmeas : (volume : Measure ℝ) ≤
      (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) +
        (volume : Measure ℝ).restrict (Iic (0 : ℝ)) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.add_apply, Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hsub : s ⊆ (s ∩ Ioi (0 : ℝ)) ∪ (s ∩ Iic (0 : ℝ)) := by
      intro u hu
      rcases lt_or_ge (0 : ℝ) u with hpos | hle
      · exact Or.inl ⟨hu, hpos⟩
      · exact Or.inr ⟨hu, hle⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hpos : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |u|) ^ (-α)) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - α))⁻¹) := by
    have hcongr : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |u|) ^ (-α)) =
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 + u) ^ (-α)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos hu]
    rw [hcongr]
    have hshift : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 + u) ^ (-α)) =
        ∫⁻ v in Ioi (1 : ℝ), ENNReal.ofReal (v ^ (-α)) := by
      let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
      let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
      have hadd : Measurable (fun u : ℝ => 1 + u) := (continuous_const.add continuous_id).measurable
      have hmap : Measure.map (fun u : ℝ => 1 + u) μ₀ = μ₁ := by
        ext s hs
        rw [Measure.map_apply hadd hs, Measure.restrict_apply (hadd hs), Measure.restrict_apply hs]
        have hpre : (fun u : ℝ => 1 + u) ⁻¹' s ∩ Ioi (0 : ℝ) =
            (fun u : ℝ => u + 1) ⁻¹' (s ∩ Ioi (1 : ℝ)) := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
          constructor <;> intro ⟨h1, h2⟩
          · exact ⟨by simpa [add_comm] using h1, by linarith⟩
          · exact ⟨by simpa [add_comm] using h1, by linarith⟩
        rw [hpre, measure_preimage_add_right]
      have hg : Measurable (fun v : ℝ => ENNReal.ofReal (v ^ (-α))) :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (-α))
      change ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u) ^ (-α)) ∂μ₀ =
          ∫⁻ v : ℝ, ENNReal.ofReal (v ^ (-α)) ∂μ₁
      rw [← hmap, lintegral_map hg hadd]
    rw [hshift]
    exact lintegral_Ioi_one_rpow_neg_le hα
  have hneg : ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal ((1 + |u|) ^ (-α)) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - α))⁻¹) := by
    have hIio : (volume : Measure ℝ).restrict (Iic (0 : ℝ)) ≤
        (volume : Measure ℝ).restrict (Iio (0 : ℝ)) := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hsub : s ∩ Iic (0 : ℝ) ⊆ (s ∩ Iio (0 : ℝ)) ∪ {(0 : ℝ)} := by
        intro u ⟨hu, hle⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨hu, hlt⟩
        · exact Or.inr rfl
      calc volume (s ∩ Iic (0 : ℝ))
          ≤ volume ((s ∩ Iio (0 : ℝ)) ∪ {(0 : ℝ)}) := measure_mono hsub
        _ ≤ volume (s ∩ Iio (0 : ℝ)) + volume {(0 : ℝ)} := measure_union_le _ _
        _ = volume (s ∩ Iio (0 : ℝ)) := by simp
    have hmap : Measure.map (fun u : ℝ => -u) ((volume : Measure ℝ).restrict (Iio (0 : ℝ))) =
        (volume : Measure ℝ).restrict (Ioi (0 : ℝ)) := by
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : Neg.neg ⁻¹' s ∩ Iio (0 : ℝ) = ((-1 : ℝ) • ·) ⁻¹' (s ∩ Ioi (0 : ℝ)) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi,
          smul_eq_mul, neg_one_mul]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      rw [hpre, (volume : Measure ℝ).addHaar_preimage_smul (by norm_num : (-1 : ℝ) ≠ 0)]
      simp [Module.finrank_self ℝ]
    have hg : Measurable (fun v : ℝ => ENNReal.ofReal ((1 + |v|) ^ (-α))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.add continuous_abs.measurable).pow_const (-α))
    have hnegeq : ∫⁻ u in Iio (0 : ℝ), ENNReal.ofReal ((1 + |u|) ^ (-α)) =
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |v|) ^ (-α)) := by
      rw [← hmap, lintegral_map hg measurable_neg]
      refine setLIntegral_congr_fun measurableSet_Iio fun u _ => by rw [abs_neg]
    exact (lintegral_mono' hIio le_rfl).trans (hnegeq.le.trans hpos)
  have hKpos : 0 < (1 - (2 : ℝ) ^ (1 - α))⁻¹ := by
    have hq1 : (2 : ℝ) ^ (1 - α) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    exact inv_pos.mpr (sub_pos.mpr hq1)
  calc ∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-α))
      ≤ ∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ (-α))
          ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ)) +
            (volume : Measure ℝ).restrict (Iic (0 : ℝ))) := lintegral_mono' hmeas le_rfl
    _ = (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 + |u|) ^ (-α))) +
          ∫⁻ u in Iic (0 : ℝ), ENNReal.ofReal ((1 + |u|) ^ (-α)) := by rw [lintegral_add_measure]
    _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - α))⁻¹) +
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - α))⁻¹) := add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * (1 - (2 : ℝ) ^ (1 - α))⁻¹) := by
          rw [← ENNReal.ofReal_add hKpos.le hKpos.le, two_mul]

private lemma sigmaFinite_withDensity_of_continuous
    {μ : Measure ℝ} (hμ : μ ≤ volume) {g : ℝ → ℝ} (hg : Continuous g) :
    SigmaFinite (μ.withDensity (fun x => ENNReal.ofReal (g x))) := by
  refine ⟨⟨{
    set := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
    set_mem := fun _ => Set.mem_univ _
    finite := fun n => by
      have hs : MeasurableSet (Icc (-(n : ℝ)) (n : ℝ)) := measurableSet_Icc
      rw [withDensity_apply _ hs]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
      have hle : ∫⁻ x in Icc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (g x) ∂μ ≤
          ENNReal.ofReal (max M 0) * volume (Icc (-(n : ℝ)) (n : ℝ)) := by
        calc ∫⁻ x in Icc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (g x) ∂μ
            ≤ ∫⁻ _ in Icc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (max M 0) ∂μ := by
              refine lintegral_mono_ae ((ae_restrict_mem hs).mono fun x hx => ?_)
              have hgx : g x ≤ max M 0 :=
                ((le_abs_self (g x)).trans (by simpa [Real.norm_eq_abs] using hM x hx)).trans
                  (le_max_left M 0)
              exact ENNReal.ofReal_le_ofReal hgx
          _ = ENNReal.ofReal (max M 0) * μ (Icc (-(n : ℝ)) (n : ℝ)) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (max M 0) * volume (Icc (-(n : ℝ)) (n : ℝ)) :=
              mul_le_mul le_rfl (hμ _) zero_le zero_le
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.mp hn⟩
  }⟩⟩

private def compactSupportToSchwartz1D (f : ℝ → ℂ)
    (hf_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hf_cpt : HasCompactSupport f) :
    𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := hf_smooth
  decay' k n := by
    have hcont_d : Continuous (iteratedFDeriv ℝ n f) :=
      hf_smooth.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    have hcont : Continuous (fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow k).mul hcont_d.norm
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hf_cpt hcont.continuousOn
    have hderiv_zero : ∀ m : ℕ, ∀ x : ℝ, x ∉ tsupport f → iteratedFDeriv ℝ m f x = 0 := by
      intro m
      induction m with
      | zero =>
        intro x hx
        have hfx : f x = 0 := by
          by_contra hne
          exact hx (subset_closure hne)
        ext v
        simp [iteratedFDeriv_zero_apply, hfx]
      | succ m ih =>
        intro x hx
        have hev : iteratedFDeriv ℝ m f =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
          filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
          exact ih y hy
        have hfderiv : fderiv ℝ (iteratedFDeriv ℝ m f) x = 0 :=
          ((hasFDerivAt_const
            (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℂ) x).congr_of_eventuallyEq
            hev).fderiv
        ext v
        simp [iteratedFDeriv_succ_apply_left, hfderiv]
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · have hxle := hC x hx
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (norm_nonneg _))] at hxle
      exact hxle.trans (le_max_left C 0)
    · rw [hderiv_zero n x hx, norm_zero, mul_zero]
      exact le_max_right C 0

private lemma fourierInv_1D_eq (A : 𝓢(ℝ, ℂ)) (v : ℝ) :
    (𝓕⁻ A) v = ∫ ρ : ℝ, A ρ * ePhase (v * ρ) := by
  rw [congrFun (SchwartzMap.fourierInv_coe A) v]
  simp only [Real.fourierInv_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 1; congr 1; push_cast; ring

private lemma fourier_1D_eq (A : 𝓢(ℝ, ℂ)) (ρ : ℝ) :
    (𝓕 A) ρ = ∫ v : ℝ, A v * ePhase (-(v * ρ)) := by
  change (𝓕 (A : ℝ → ℂ)) ρ = _
  simp only [Real.fourier_eq, Circle.smul_def, Real.fourierChar_apply, ePhase]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
  congr 1; congr 1; push_cast; ring

private lemma integral_mul_ePhase_eq_conv_kappa1D
    {A φ m₀ : ℝ → ℂ}
    (hA_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) A) (hA_cpt : HasCompactSupport A)
    (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hm₀ : Measurable m₀) {M : ℝ} (hm_bdd : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (t r : ℝ) :
    ∫ ρ in Ioi (0 : ℝ), A ρ * φ ρ * m₀ (t * ρ) * ePhase (r * ρ) =
      ∫ u : ℝ, (∫ ρ : ℝ, A ρ * ePhase ((r - u) * ρ)) * kappa1D φ m₀ t u := by
  let A_S : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D A hA_smooth hA_cpt
  let K : ℝ → ℂ := fun v => (𝓕⁻ A_S) v
  have hK_eq : ∀ v : ℝ, K v = ∫ ρ : ℝ, A ρ * ePhase (v * ρ) := fun v => fourierInv_1D_eq A_S v
  have hK_int : Integrable K volume := (𝓕⁻ A_S).integrable (μ := volume)
  have hK_cont : Continuous K := (𝓕⁻ A_S).continuous
  let H : ℝ → ℂ := fun ρ => φ ρ * m₀ (t * ρ)
  have hH_int : Integrable H volume := by
    let φ_S : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D φ hφ_smooth hφ_cpt
    have hH_meas : AEStronglyMeasurable H volume :=
      hφ_smooth.continuous.aestronglyMeasurable.mul
        (hm₀.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable
    refine ((φ_S.integrable (μ := volume)).norm.const_mul (max M 0)).mono' hH_meas
      (Eventually.of_forall fun ρ => ?_)
    rw [norm_mul, mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left ((hm_bdd _).trans (le_max_left _ _)) (norm_nonneg _)
  have hH_zero : ∀ ρ : ℝ, ρ ∉ Ioi (0 : ℝ) → H ρ = 0 := by
    intro ρ hρ
    have hφ0 : φ ρ = 0 := by
      by_contra hne
      exact hρ (hφ_supp (subset_closure hne))
    simp [H, hφ0]
  have hkappa_eq : ∀ u : ℝ, kappa1D φ m₀ t u = ∫ ρ : ℝ, H ρ * ePhase (u * ρ) := by
    intro u
    unfold kappa1D
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
    change H ρ * ePhase (u * ρ) = 0
    rw [hH_zero ρ hρ, zero_mul]
  have hprod_int : Integrable
      (fun p : ℝ × ℝ => K (r - p.1) * (H p.2 * ePhase (p.1 * p.2)))
      (volume.prod volume) := by
    have hm1 : Continuous (fun p : ℝ × ℝ => K (r - p.1)) :=
      hK_cont.comp (continuous_const.sub continuous_fst)
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => H p.2) (volume.prod volume) :=
      hH_int.aestronglyMeasurable.comp_snd
    have hm3 : Continuous (fun p : ℝ × ℝ => ePhase (p.1 * p.2)) := by
      unfold ePhase; fun_prop
    refine ((hK_int.comp_sub_left r).norm.mul_prod hH_int.norm).mono'
      (hm1.aestronglyMeasurable.mul (hm2.mul hm3.aestronglyMeasurable))
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_ePhase, mul_one]
  have hlhs_eq : ∫ ρ in Ioi (0 : ℝ), A ρ * φ ρ * m₀ (t * ρ) * ePhase (r * ρ) =
      ∫ ρ : ℝ, A ρ * H ρ * ePhase (r * ρ) := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_).trans ?_
    · have hφ0 : φ ρ = 0 := by
        by_contra hne
        exact hρ (hφ_supp (subset_closure hne))
      simp [hφ0]
    · refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      dsimp only [H]; ring
  rw [hlhs_eq]
  symm
  calc ∫ u : ℝ, (∫ ρ : ℝ, A ρ * ePhase ((r - u) * ρ)) * kappa1D φ m₀ t u
      = ∫ u : ℝ, K (r - u) * ∫ ρ : ℝ, H ρ * ePhase (u * ρ) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [← hK_eq (r - u), hkappa_eq u]
    _ = ∫ u : ℝ, ∫ ρ : ℝ, K (r - u) * (H ρ * ePhase (u * ρ)) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        exact (integral_const_mul _ _).symm
    _ = ∫ ρ : ℝ, ∫ u : ℝ, K (r - u) * (H ρ * ePhase (u * ρ)) :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ ρ : ℝ, A ρ * H ρ * ePhase (r * ρ) := by
        refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
        dsimp only
        have h1 : (fun u : ℝ => K (r - u) * (H ρ * ePhase (u * ρ))) =
            fun u => (H ρ * ePhase (r * ρ)) * (K (r - u) * ePhase (-((r - u) * ρ))) := by
          ext u
          have hph : ePhase (u * ρ) = ePhase (r * ρ) * ePhase (-((r - u) * ρ)) := by
            rw [← ePhase_add]; congr 1; ring
          rw [hph]; ring
        rw [h1, integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self (μ := volume)
            (fun v : ℝ => K v * ePhase (-(v * ρ))) r]
        have hft : ∫ v : ℝ, K v * ePhase (-(v * ρ)) = A ρ := by
          rw [← fourier_1D_eq (𝓕⁻ A_S) ρ]
          change (𝓕 (𝓕⁻ A_S)) ρ = A_S ρ
          rw [FourierInvPair.fourier_fourierInv_eq]
        rw [hft]; ring

/-! ### Polar Integration, Uniform 1D Stationary-Phase IBP, and Radial/1D Schur Kernel -/

private lemma hasCompactSupport_of_support_subset {E F : Type*}
    [TopologicalSpace E] [T2Space E] [Zero F] {f : E → F} {K : Set E}
    (hK : IsCompact K) (hsupp : ∀ x, f x ≠ 0 → x ∈ K) :
    HasCompactSupport f :=
  hK.of_isClosed_subset (isClosed_tsupport f) (closure_minimal hsupp hK.isClosed)

private lemma apply_eq_zero_of_not_mem_tsupport {E F : Type*}
    [TopologicalSpace E] [Zero F] {f : E → F} {x : E} (hx : x ∉ tsupport f) :
    f x = 0 := by
  by_contra hne
  exact hx (subset_tsupport f hne)

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma invFourierTransform_comp_smul {d : ℕ} (h : Space d → ℂ) {s : ℝ} (hs : 0 < s)
    (x : Space d) :
    invFourierTransform (fun ξ => h (s • ξ)) x =
      (((s ^ d)⁻¹ : ℝ) : ℂ) * invFourierTransform h (s⁻¹ • x) := by
  unfold invFourierTransform
  have h1 : ∀ ξ : Space d,
      h (s • ξ) * ePhase (inner ℝ x ξ) =
        h (s • ξ) * ePhase (inner ℝ (s⁻¹ • x) (s • ξ)) := by
    intro ξ
    congr 2
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  simp_rw [h1]
  exact integral_comp_smul_space (fun ζ : Space d => h ζ * ePhase (inner ℝ (s⁻¹ • x) ζ)) hs

private lemma polar_lintegral_eq {d : ℕ} (hd : 3 ≤ d) {g : Space d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : Space d, g z =
      ∫⁻ u : Metric.sphere (0 : Space d) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g (r • (u : Space d)))
          ∂(volume : Measure (Space d)).toSphere := by
  have : Nontrivial (Space d) := nontrivial_space_of_le hd
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have h1 : ∫⁻ z : Space d, g z =
      ∫⁻ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (Space d))
      ((volume : Measure (Space d)).comap Subtype.val)
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [hdim] using (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  let F : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => g (p.2.1 • p.1.1)
  have hF_meas : Measurable F :=
    hg.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  have h2 : ∫⁻ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) =
      ∫⁻ p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ), F p
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    have hcomp : (fun z : ({(0 : Space d)}ᶜ : Set (Space d)) => g z.1) =
        F ∘ homeomorphUnitSphereProd (Space d) := by
      funext z
      simp only [F, Function.comp, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2)]
    rw [hcomp]
    exact hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) F
  rw [h1, h2, lintegral_prod _ hF_meas.aemeasurable]
  refine lintegral_congr fun u => ?_
  change ∫⁻ y : Ioi (0 : ℝ), g (y.1 • (u : Space d)) ∂(Measure.volumeIoiPow (d - 1)) = _
  have hw' : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_subtypeVal.pow (d - 1)).measurable
  have hg' : Measurable (fun y : Ioi (0 : ℝ) => g (y.1 • (u : Space d))) :=
    hg.comp (continuous_subtypeVal.smul continuous_const).measurable
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hw' hg']
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) * g (r • (u : Space d)))

private lemma polar_integral_eq {d : ℕ} (hd : 3 ≤ d) {g : Space d → ℂ} (hg : Integrable g volume) :
    ∫ z : Space d, g z =
      ∫ r in Ioi (0 : ℝ), (r ^ (d - 1)) •
        (∫ u : Metric.sphere (0 : Space d) 1, g (r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere) := by
  have : Nontrivial (Space d) := nontrivial_space_of_le hd
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have h1 : ∫ z : Space d, g z =
      ∫ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (Space d))
      ((volume : Measure (Space d)).comap Subtype.val)
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [hdim] using (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  let F : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) → ℂ := fun p => g (p.2.1 • p.1.1)
  have hcomp : (fun z : ({(0 : Space d)}ᶜ : Set (Space d)) => g z.1) =
      F ∘ homeomorphUnitSphereProd (Space d) := by
    funext z
    simp only [F, Function.comp, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_inv_smul₀ (norm_ne_zero_iff.mpr z.2)]
  have hg_comap : Integrable (fun z : ({(0 : Space d)}ᶜ : Set (Space d)) => g z.1)
      ((volume : Measure (Space d)).comap Subtype.val) := by
    change Integrable (g ∘ Subtype.val) ((volume : Measure (Space d)).comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  have hF_int : Integrable F
      ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [hcomp] at hg_comap
    exact (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp hg_comap
  have h2 : ∫ z : ({(0 : Space d)}ᶜ : Set (Space d)), g z.1
        ∂((volume : Measure (Space d)).comap Subtype.val) =
      ∫ p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ), F p
        ∂((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [hcomp]
    exact hmp.integral_comp (Homeomorph.measurableEmbedding _) F
  rw [h1, h2, integral_prod_symm _ hF_int]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul ((measurable_subtypeVal.pow_const (d - 1)).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) •
          ∫ u : Metric.sphere (0 : Space d) 1, g (r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]

private lemma integral_space_eq_sphereMeasure {d : ℕ} (hd : 3 ≤ d)
    {F : Space d → ℂ} (hF : Integrable F volume) :
    ∫ x : Space d, F x =
      ∫ r in Ioi (0 : ℝ), ∫ z : Space d, F z ∂(sphereMeasure d r) := by
  rw [polar_integral_eq hd hF]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [sphereMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.out.le _)]
  congr 1
  have hemb : MeasurableEmbedding (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d)) :=
    ((Homeomorph.smul (Units.mk0 r hr.out.ne')).measurableEmbedding).comp
      (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet)
  exact (hemb.integral_map F).symm

private lemma one_add_pow_mul_norm_invFourier_1D_le {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f) (h_int : ∀ k ≤ n, Integrable (iteratedDeriv k f) volume) (u : ℝ) :
    (1 + |u| ^ n) * ‖∫ ρ : ℝ, f ρ * ePhase (u * ρ)‖ ≤
      (∫ ρ : ℝ, ‖f ρ‖) + ((2 * Real.pi) ^ n)⁻¹ * ∫ ρ : ℝ, ‖iteratedDeriv n f ρ‖ := by
  have heq : (∫ ρ : ℝ, f ρ * ePhase (u * ρ)) = FourierTransform.fourier f (-u) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext ρ
    simp only [ePhase, smul_eq_mul, mul_comm (f ρ)]
    congr 2
    push_cast; ring
  rw [heq, ← abs_neg u]
  exact Real.one_add_pow_mul_norm_fourier_le hf h_int (-u)

private lemma rpow_inv_pow_one_div {s : ℝ} (hs : 0 < s) (d : ℕ) {p : ℝ} :
    ((s ^ d)⁻¹) ^ (1 / p) = s ^ (-(d : ℝ) / p) := by
  rw [← Real.rpow_natCast s d, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le, neg_div]
  ring_nf

private lemma eLpNorm_comp_smul_space {d : ℕ} {f : Space d → ℂ}
    (hf : AEStronglyMeasurable f volume) {s : ℝ} (hs : 0 < s) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x => f (s • x)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (s ^ (-(d : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfs : AEStronglyMeasurable (fun x => f (s • x)) volume :=
    hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hs.ne')
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hfs,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf, ENNReal.toReal_ofReal hp.le]
  let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 s hs.ne')).toMeasurableEquiv
  have h_coe : (e : Space d → Space d) = (s • ·) := by ext x; simp [e, Units.smul_def]
  have h_int : ∫⁻ x : Space d, ‖f (s • x)‖ₑ ^ p =
      ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ y : Space d, ‖f y‖ₑ ^ p := by
    change ∫⁻ x : Space d, (fun y : Space d => ‖f y‖ₑ ^ p) (e x) = _
    rw [← lintegral_map_equiv (fun y : Space d => ‖f y‖ₑ ^ p) e, h_coe,
      Measure.map_addHaar_smul (volume : Measure (Space d)) hs.ne',
      hdim, abs_of_pos (inv_pos.mpr (pow_pos hs d)),
      lintegral_smul_measure, smul_eq_mul]
  rw [h_int, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le d)) (one_div_nonneg.mpr hp.le),
    rpow_inv_pow_one_div hs d]

private lemma eLorentzNorm_radialMultiplierOp_le {d : ℕ}
    (m₀ : ℝ → ℂ) (f : SchwartzMap (Space d) ℂ) {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) :
    eLorentzNorm (radialMultiplierOp m₀ f) p q volume ≤
      radialMultiplierOpNorm d m₀ p q * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
  by_cases hf0 : 0 < eLpNorm (fun x => f x) (ENNReal.ofReal p) volume
  · have hft : eLpNorm (fun x => f x) (ENNReal.ofReal p) volume < ⊤ :=
      f.eLpNorm_lt_top (ENNReal.ofReal p) volume
    calc
      eLorentzNorm (radialMultiplierOp m₀ f) p q volume
        = (eLorentzNorm (radialMultiplierOp m₀ f) p q volume /
            eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) *
            eLpNorm (fun x => f x) (ENNReal.ofReal p) volume :=
          (ENNReal.div_mul_cancel hf0.ne' hft.ne).symm
      _ ≤ radialMultiplierOpNorm d m₀ p q *
            eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
          refine mul_le_mul ?_ le_rfl zero_le zero_le
          unfold radialMultiplierOpNorm
          exact le_iSup₂ (f := fun (g : 𝓢(Space d, ℂ))
            (_ : 0 < eLpNorm (fun x => g x) (ENNReal.ofReal p) volume) =>
            eLorentzNorm (radialMultiplierOp m₀ g) p q volume /
              eLpNorm (fun x => g x) (ENNReal.ofReal p) volume) f hf0
  · have hzero : eLpNorm (fun x => f x) (ENNReal.ofReal p) volume = 0 :=
      le_antisymm (not_lt.mp hf0) zero_le
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hfae : (fun x : Space d => f x) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff hp0).mp hzero
    have hf_eq : ∀ x : Space d, f x = 0 := by
      have hcont := hfae.mono fun x hx => (hx : f x = 0)
      intro x
      by_contra hne
      have hU_open : IsOpen {y : Space d | f y ≠ 0} :=
        isOpen_compl_singleton.preimage f.continuous
      have hpos : 0 < (volume : Measure (Space d)) {y : Space d | f y ≠ 0} :=
        hU_open.measure_pos volume ⟨x, hne⟩
      have hnull : (volume : Measure (Space d)) {y : Space d | f y ≠ 0} = 0 :=
        ae_iff.mp hcont
      exact hpos.ne' hnull
    have hTf : radialMultiplierOp m₀ f = fun _ => 0 := by
      ext x
      unfold radialMultiplierOp invFourierTransform fourierTransform
      simp [hf_eq]
    rw [hTf, eLorentzNorm_zero, hzero, mul_zero]

private lemma compact_freq_test_le_L1 {d : ℕ}
    {Ψ : Space d → ℂ} (hΨ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) Ψ)
    (hΨ_cpt : HasCompactSupport Ψ)
    {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞) :
    let f_Ψ : SchwartzMap (Space d) ℂ :=
      FourierTransformInv.fourierInv (compactSupportToSchwartz Ψ hΨ_smooth hΨ_cpt)
    ∀ (m₀ : ℝ → ℂ) {t : ℝ}, 0 < t →
      eLorentzNorm (invFourierTransform (fun ζ => Ψ ζ * m₀ (t * ‖ζ‖))) p q volume ≤
        radialMultiplierOpNorm d m₀ p q *
          eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume := by
  intro f_Ψ m₀ t ht
  let Ψ_t : Space d → ℂ := fun ξ => (((t ^ d)⁻¹ : ℝ) : ℂ) * Ψ (t⁻¹ • ξ)
  have hΨ_t_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) Ψ_t :=
    contDiff_const.mul (hΨ_smooth.comp (contDiff_id.const_smul t⁻¹))
  have hΨ_t_cpt : HasCompactSupport Ψ_t := by
    refine hasCompactSupport_of_support_subset
      (hΨ_cpt.image (continuous_const_smul t)) fun ξ hne => ?_
    have hΨ_ne : Ψ (t⁻¹ • ξ) ≠ 0 := fun h0 => by simp [Ψ_t, h0] at hne
    exact ⟨t⁻¹ • ξ, subset_tsupport Ψ hΨ_ne, smul_inv_smul₀ ht.ne' ξ⟩
  let f_t : SchwartzMap (Space d) ℂ :=
    FourierTransformInv.fourierInv (compactSupportToSchwartz Ψ_t hΨ_t_smooth hΨ_t_cpt)
  have hf_t_ft : ∀ ξ : Space d, fourierTransform (fun y => f_t y) ξ = Ψ_t ξ := by
    intro ξ
    rw [fourierTransform_eq_fourier]
    change (FourierTransform.fourier
      (FourierTransformInv.fourierInv (compactSupportToSchwartz Ψ_t hΨ_t_smooth hΨ_t_cpt) : 𝓢(Space d, ℂ))) ξ = Ψ_t ξ
    rw [FourierInvPair.fourier_fourierInv_eq]
    rfl
  have hf_t_eq : (fun x : Space d => f_t x) = fun x : Space d => f_Ψ (t • x) := by
    ext x
    have h1 : f_t x = invFourierTransform Ψ_t x := by
      change (FourierTransformInv.fourierInv (compactSupportToSchwartz Ψ_t hΨ_t_smooth hΨ_t_cpt)) x = _
      rw [SchwartzMap.fourierInv_coe, ← invFourierTransform_eq_fourierInv]
      rfl
    have h2 : f_Ψ (t • x) = invFourierTransform Ψ (t • x) := by
      change (FourierTransformInv.fourierInv (compactSupportToSchwartz Ψ hΨ_smooth hΨ_cpt)) (t • x) = _
      rw [SchwartzMap.fourierInv_coe, ← invFourierTransform_eq_fourierInv]
      rfl
    rw [h1, h2]
    have hpull : invFourierTransform Ψ_t x =
        (((t ^ d)⁻¹ : ℝ) : ℂ) * invFourierTransform (fun ξ => Ψ (t⁻¹ • ξ)) x := by
      unfold invFourierTransform Ψ_t
      simp_rw [mul_assoc (((t ^ d)⁻¹ : ℝ) : ℂ)]
      exact MeasureTheory.integral_const_mul _ _
    rw [hpull, invFourierTransform_comp_smul Ψ (inv_pos.mpr ht) x, inv_pow, inv_inv, inv_inv, ← mul_assoc]
    have hcancel : (((t ^ d)⁻¹ : ℝ) : ℂ) * ((t ^ d : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero d ht.ne'), Complex.ofReal_one]
    rw [hcancel, one_mul]
  have hT_eq : radialMultiplierOp m₀ f_t = fun x : Space d =>
      invFourierTransform (fun ζ => Ψ ζ * m₀ (t * ‖ζ‖)) (t • x) := by
    ext x
    unfold radialMultiplierOp
    simp_rw [hf_t_ft]
    have h1 : ∀ ξ : Space d, m₀ ‖ξ‖ * Ψ_t ξ =
        (((t ^ d)⁻¹ : ℝ) : ℂ) * (Ψ (t⁻¹ • ξ) * m₀ (t * ‖t⁻¹ • ξ‖)) := by
      intro ξ
      dsimp only [Ψ_t]
      have hnorm : t * ‖t⁻¹ • ξ‖ = ‖ξ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← mul_assoc,
          mul_inv_cancel₀ ht.ne', one_mul]
      rw [hnorm]; ring
    simp_rw [h1]
    have hpull : invFourierTransform
        (fun ξ => (((t ^ d)⁻¹ : ℝ) : ℂ) * (Ψ (t⁻¹ • ξ) * m₀ (t * ‖t⁻¹ • ξ‖))) x =
        (((t ^ d)⁻¹ : ℝ) : ℂ) *
          invFourierTransform (fun ξ => (fun ζ => Ψ ζ * m₀ (t * ‖ζ‖)) (t⁻¹ • ξ)) x := by
      unfold invFourierTransform
      simp_rw [mul_assoc (((t ^ d)⁻¹ : ℝ) : ℂ)]
      exact MeasureTheory.integral_const_mul _ _
    rw [hpull, invFourierTransform_comp_smul (fun ζ => Ψ ζ * m₀ (t * ‖ζ‖)) (inv_pos.mpr ht) x,
      inv_pow, inv_inv, inv_inv, ← mul_assoc]
    have hcancel : (((t ^ d)⁻¹ : ℝ) : ℂ) * ((t ^ d : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero d ht.ne'), Complex.ofReal_one]
    rw [hcancel, one_mul]
  have h_op := eLorentzNorm_radialMultiplierOp_le m₀ f_t hp q
  rw [hT_eq, eLorentzNorm_comp_smul _ ht hp q, hf_t_eq,
    eLpNorm_comp_smul_space f_Ψ.continuous.aestronglyMeasurable ht hp] at h_op
  have h_mult := mul_le_mul (le_refl (ENNReal.ofReal (t ^ ((d : ℝ) / p)))) h_op zero_le zero_le
  have h_lhs : ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
      (ENNReal.ofReal (t ^ (-(d : ℝ) / p)) *
        eLorentzNorm (invFourierTransform (fun ζ => Ψ ζ * m₀ (t * ‖ζ‖))) p q volume) =
      eLorentzNorm (invFourierTransform (fun ζ => Ψ ζ * m₀ (t * ‖ζ‖))) p q volume := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
    have h0 : (d : ℝ) / p + -(d : ℝ) / p = 0 := by ring
    rw [h0, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have h_rhs : ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
      (radialMultiplierOpNorm d m₀ p q *
        (ENNReal.ofReal (t ^ (-(d : ℝ) / p)) *
          eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume)) =
      radialMultiplierOpNorm d m₀ p q *
        eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume := by
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (t ^ ((d : ℝ) / p))) (radialMultiplierOpNorm d m₀ p q),
      mul_assoc (radialMultiplierOpNorm d m₀ p q), ← mul_assoc (ENNReal.ofReal (t ^ ((d : ℝ) / p))),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]
    have h0 : (d : ℝ) / p + -(d : ℝ) / p = 0 := by ring
    rw [h0, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rwa [h_lhs, h_rhs] at h_mult

private lemma contDiff_normSq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℂ} (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => Complex.normSq (h x)) := by
  have heq : (fun x => Complex.normSq (h x)) =
      fun x => (Complex.reCLM (h x)) * (Complex.reCLM (h x)) +
        (Complex.imCLM (h x)) * (Complex.imCLM (h x)) := by
    ext x; simp [Complex.normSq_apply]
  rw [heq]
  exact ((Complex.reCLM.contDiff.comp hh).mul (Complex.reCLM.contDiff.comp hh)).add
    ((Complex.imCLM.contDiff.comp hh).mul (Complex.imCLM.contDiff.comp hh))

private lemma contDiff_conj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℂ} (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (starRingEnd ℂ) (h x)) :=
  Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp hh

private def stdAnnularCutoff (ρ : ℝ) : ℂ :=
  ((Real.smoothTransition (4 * ρ - 1) * Real.smoothTransition (4 - ρ) : ℝ) : ℂ)

private lemma stdAnnularCutoff_props :
    ContDiff ℝ (∞ : WithTop ℕ∞) stdAnnularCutoff ∧
    HasCompactSupport stdAnnularCutoff ∧
    tsupport stdAnnularCutoff ⊆ Icc (1 / 4 : ℝ) 4 ∧
    (∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ ≤ 2 → stdAnnularCutoff ρ = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold stdAnnularCutoff
    exact Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
  · refine hasCompactSupport_of_support_subset (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 4)) fun ρ hne => ?_
    unfold stdAnnularCutoff at hne
    constructor
    · by_contra hlt
      have h0 : Real.smoothTransition (4 * ρ - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [h0] at hne
    · by_contra hgt
      have h0 : Real.smoothTransition (4 - ρ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [h0] at hne
  · refine closure_minimal (fun ρ hne => ?_) isClosed_Icc
    unfold stdAnnularCutoff at hne
    constructor
    · by_contra hlt
      have h0 : Real.smoothTransition (4 * ρ - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [h0] at hne
    · by_contra hgt
      have h0 : Real.smoothTransition (4 - ρ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [h0] at hne
  · intro ρ h1 h2
    unfold stdAnnularCutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one, Complex.ofReal_one]

private def posSmoothClamp (c u : ℝ) : ℝ :=
  Real.smoothTransition ((2 / c) * u) * u + (1 - Real.smoothTransition ((2 / c) * u))

private lemma posSmoothClamp_smooth (c : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (posSmoothClamp c) := by
  unfold posSmoothClamp
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => Real.smoothTransition ((2 / c) * u)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (hs.mul contDiff_id).add (contDiff_const.sub hs)

private lemma posSmoothClamp_pos {c : ℝ} (hc : 0 < c) (u : ℝ) :
    0 < posSmoothClamp c u := by
  unfold posSmoothClamp
  set s := Real.smoothTransition ((2 / c) * u)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt u 0 with hu | hu
  · have h_arg : (2 / c) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    have hs_zero : s = 0 := Real.smoothTransition.zero_of_nonpos h_arg
    rw [hs_zero]; norm_num
  · rcases eq_or_lt_of_le hs1 with h_eq | h_lt
    · rw [h_eq]; linarith
    · have h1 : 0 ≤ s * u := mul_nonneg hs0 hu.le
      linarith

private lemma posSmoothClamp_eq_self {c u : ℝ} (hc : 0 < c) (hu : c / 2 ≤ u) :
    posSmoothClamp c u = u := by
  unfold posSmoothClamp
  have h1 : 1 ≤ (2 / c) * u := by
    calc (1 : ℝ) = (2 / c) * (c / 2) := by field_simp [hc.ne']
      _ ≤ (2 / c) * u := mul_le_mul_of_nonneg_left hu (by positivity)
  rw [Real.smoothTransition.one_of_one_le h1]
  ring

private lemma exists_phi_dilation_partition (d : ℕ)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ)) (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (γ : Fin n → ℝ → ℂ),
      (∀ j : Fin n, 0 < a j) ∧
      (∀ j : Fin n, ContDiff ℝ (∞ : WithTop ℕ∞) (γ j) ∧
        HasCompactSupport (γ j) ∧ tsupport (γ j) ⊆ Ioi (0 : ℝ)) ∧
      (∀ ρ : ℝ, stdAnnularCutoff ρ =
        ∑ j : Fin n, (((a j * ρ) ^ sDecay d : ℝ) : ℂ) * γ j (a j * ρ) * φ (a j * ρ)) := by
  obtain ⟨ρ₀, hφ₀_ne⟩ := hφ_ne
  have hρ₀_pos : 0 < ρ₀ := hφ_supp (subset_tsupport φ hφ₀_ne)
  set c₁ := ‖φ ρ₀‖
  have hc₁ : 0 < c₁ := norm_pos_iff.mpr hφ₀_ne
  obtain ⟨hχ_smooth, _, hχ_tsupp, _⟩ := stdAnnularCutoff_props
  let K₁ : Set ℝ := Icc (1 / 4 : ℝ) 4
  have hK₁_cpt : IsCompact K₁ := isCompact_Icc
  let aFn : K₁ → ℝ := fun z => ρ₀ / (z : ℝ)
  have haFn_pos : ∀ z : K₁, 0 < aFn z := fun z =>
    div_pos hρ₀_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) z.2.1)
  let U₁ : K₁ → Set ℝ := fun z => {ρ : ℝ | c₁ / 2 < ‖φ (aFn z * ρ)‖}
  have hU₁_open : ∀ z : K₁, IsOpen (U₁ z) := fun z =>
    isOpen_lt continuous_const (hφ_smooth.continuous.comp (continuous_const.mul continuous_id)).norm
  have h_cov₁ : K₁ ⊆ ⋃ z : K₁, U₁ z := by
    intro ρ hρ
    refine mem_iUnion.mpr ⟨⟨ρ, hρ⟩, ?_⟩
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hρ.1
    simp only [U₁, aFn, mem_setOf_eq, div_mul_cancel₀ ρ₀ hρ_pos.ne']
    exact half_lt_self hc₁
  classical
  obtain ⟨I₁, hI₁_cov⟩ := hK₁_cpt.elim_finite_subcover U₁ hU₁_open h_cov₁
  let e_fin := I₁.equivFin
  let n := I₁.card
  let idx : Fin n → K₁ := fun j => (e_fin.symm j : K₁)
  let a : Fin n → ℝ := fun j => aFn (idx j)
  have ha_pos : ∀ j : Fin n, 0 < a j := fun j => haFn_pos (idx j)
  let D₁ : ℝ → ℝ := fun ρ => ∑ j : Fin n, Complex.normSq (φ (a j * ρ))
  have hD₁_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) D₁ :=
    ContDiff.sum fun j _ => contDiff_normSq_comp
      (hφ_smooth.comp (contDiff_const.mul contDiff_id))
  have hD₁_nn : ∀ ρ : ℝ, 0 ≤ D₁ ρ := fun ρ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hD₁_on_K : ∀ ρ ∈ K₁, c₁ ^ 2 / 4 ≤ D₁ ρ := by
    intro ρ hρ
    have hmem := hI₁_cov hρ
    rw [mem_iUnion₂] at hmem
    obtain ⟨z, hzI, hzU⟩ := hmem
    let j₀ : Fin n := e_fin ⟨z, hzI⟩
    have hj₀ : idx j₀ = z := by simp [idx, j₀]
    have h_sq : c₁ ^ 2 / 4 ≤ Complex.normSq (φ (a j₀ * ρ)) := by
      dsimp only [a]
      rw [hj₀, ← Complex.norm_mul_self_eq_normSq]
      have hgt : c₁ / 2 < ‖φ (aFn z * ρ)‖ := hzU
      nlinarith
    dsimp only [D₁]
    exact h_sq.trans (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (φ (a j * ρ))) (Finset.mem_univ j₀))
  let D₁_pos : ℝ → ℝ := fun ρ => D₁ ρ + expNegInvGlue (c₁ ^ 2 / 4 - D₁ ρ)
  have hD₁_pos_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) D₁_pos :=
    hD₁_smooth.add (expNegInvGlue.contDiff.comp (contDiff_const.sub hD₁_smooth))
  have hD₁_pos_gt : ∀ ρ : ℝ, 0 < D₁_pos ρ := by
    intro ρ
    dsimp only [D₁_pos]
    rcases le_or_gt (c₁ ^ 2 / 4) (D₁ ρ) with hge | hlt
    · have : 0 < c₁ ^ 2 / 4 := by positivity
      linarith [expNegInvGlue.nonneg (c₁ ^ 2 / 4 - D₁ ρ)]
    · have : 0 < expNegInvGlue (c₁ ^ 2 / 4 - D₁ ρ) := expNegInvGlue.pos_of_pos (sub_pos.mpr hlt)
      linarith [hD₁_nn ρ]
  have hD₁_pos_eq : ∀ ρ ∈ K₁, D₁_pos ρ = D₁ ρ := by
    intro ρ hρ
    dsimp only [D₁_pos]
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (hD₁_on_K ρ hρ)), add_zero]
  let γ : Fin n → ℝ → ℂ := fun j u =>
    (((posSmoothClamp (a j / 4) u) ^ (-sDecay d) * (D₁_pos ((a j)⁻¹ * u))⁻¹ : ℝ) : ℂ) *
      stdAnnularCutoff ((a j)⁻¹ * u) * (starRingEnd ℂ) (φ u)
  refine ⟨n, a, γ, ha_pos, ?_, ?_⟩
  · intro j
    have hcj : 0 < a j / 4 := div_pos (ha_pos j) (by norm_num)
    have hγ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (γ j) := by
      dsimp only [γ]
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun u : ℝ => (posSmoothClamp (a j / 4) u) ^ (-sDecay d)) :=
        (posSmoothClamp_smooth _).rpow_const_of_ne fun u => (posSmoothClamp_pos hcj u).ne'
      have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : ℝ => (D₁_pos ((a j)⁻¹ * u))⁻¹) :=
        (hD₁_pos_smooth.comp (contDiff_const.mul contDiff_id)).inv fun u => (hD₁_pos_gt _).ne'
      exact ((Complex.ofRealCLM.contDiff.comp (h1.mul h2)).mul
        (hχ_smooth.comp (contDiff_const.mul contDiff_id))).mul (contDiff_conj_comp hφ_smooth)
    have h_supp_sub : ∀ u : ℝ, γ j u ≠ 0 → u ∈ Icc (a j / 4) (4 * a j) := by
      intro u hne
      have hχ_ne : stdAnnularCutoff ((a j)⁻¹ * u) ≠ 0 := by
        intro h0; simp [γ, h0] at hne
      have hmem : (a j)⁻¹ * u ∈ K₁ := hχ_tsupp (subset_tsupport _ hχ_ne)
      have hu_eq : u = a j * ((a j)⁻¹ * u) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ha_pos j).ne', one_mul]
      constructor
      · calc a j / 4 = a j * (1 / 4) := by ring
          _ ≤ a j * ((a j)⁻¹ * u) := mul_le_mul_of_nonneg_left hmem.1 (ha_pos j).le
          _ = u := hu_eq.symm
      · calc u = a j * ((a j)⁻¹ * u) := hu_eq
          _ ≤ a j * 4 := mul_le_mul_of_nonneg_left hmem.2 (ha_pos j).le
          _ = 4 * a j := by ring
    refine ⟨hγ_sm, hasCompactSupport_of_support_subset isCompact_Icc h_supp_sub, ?_⟩
    refine (closure_minimal (fun u hu => h_supp_sub u (Function.mem_support.mp hu)) isClosed_Icc).trans ?_
    intro u hu
    exact lt_of_lt_of_le hcj hu.1
  · intro ρ
    by_cases hρ : ρ ∈ K₁
    · have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hρ.1
      have hterm : ∀ j : Fin n,
          (((a j * ρ) ^ sDecay d : ℝ) : ℂ) * γ j (a j * ρ) * φ (a j * ρ) =
            stdAnnularCutoff ρ * (((D₁ ρ)⁻¹ : ℝ) : ℂ) *
              ((Complex.normSq (φ (a j * ρ)) : ℝ) : ℂ) := by
        intro j
        have haj_pos : 0 < a j := ha_pos j
        have hcj : 0 < a j / 4 := div_pos haj_pos (by norm_num)
        have h_inv : (a j)⁻¹ * (a j * ρ) = ρ := by
          rw [← mul_assoc, inv_mul_cancel₀ haj_pos.ne', one_mul]
        have h_clamp : posSmoothClamp (a j / 4) (a j * ρ) = a j * ρ := by
          apply posSmoothClamp_eq_self hcj
          have h1 : a j / 4 / 2 ≤ a j * (1 / 4) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hρ.1 haj_pos.le)
        have h_rpow : (a j * ρ) ^ sDecay d * (a j * ρ) ^ (-sDecay d) = 1 := by
          rw [← Real.rpow_add (mul_pos haj_pos hρ_pos), add_neg_cancel, Real.rpow_zero]
        have h_conj : (starRingEnd ℂ) (φ (a j * ρ)) * φ (a j * ρ) =
            ((Complex.normSq (φ (a j * ρ)) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        dsimp only [γ]
        rw [h_inv, h_clamp, hD₁_pos_eq ρ hρ]
        calc
          (((a j * ρ) ^ sDecay d : ℝ) : ℂ) *
              ((((a j * ρ) ^ (-sDecay d) * (D₁ ρ)⁻¹ : ℝ) : ℂ) *
                stdAnnularCutoff ρ * (starRingEnd ℂ) (φ (a j * ρ))) * φ (a j * ρ)
            = ((((a j * ρ) ^ sDecay d : ℝ) : ℂ) * (((a j * ρ) ^ (-sDecay d) : ℝ) : ℂ)) *
                stdAnnularCutoff ρ * (((D₁ ρ)⁻¹ : ℝ) : ℂ) *
                ((starRingEnd ℂ) (φ (a j * ρ)) * φ (a j * ρ)) := by
              push_cast; ring
          _ = stdAnnularCutoff ρ * (((D₁ ρ)⁻¹ : ℝ) : ℂ) *
                ((Complex.normSq (φ (a j * ρ)) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, h_rpow, Complex.ofReal_one, one_mul, h_conj]
      simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
      have hD₁_ne : D₁ ρ ≠ 0 := by
        have := hD₁_pos_gt ρ
        rw [hD₁_pos_eq ρ hρ] at this
        exact this.ne'
      dsimp only [D₁]
      rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hD₁_ne, Complex.ofReal_one, mul_one]
    · have h0 : stdAnnularCutoff ρ = 0 :=
        apply_eq_zero_of_not_mem_tsupport fun hmem => hρ (hχ_tsupp hmem)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have h_inv : (a j)⁻¹ * (a j * ρ) = ρ := by
        rw [← mul_assoc, inv_mul_cancel₀ (ha_pos j).ne', one_mul]
      dsimp only [γ]
      rw [h_inv, h0]
      ring

private lemma radial_profile_contDiff_cpt {d : ℕ}
    {ψ : ℝ → ℂ} (hψ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψ_cpt : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => ψ ‖ξ‖) ∧
    HasCompactSupport (fun ξ : Space d => ψ ‖ξ‖) := by
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ ≠ 0
    · exact hψ_smooth.contDiffAt.comp ξ (contDiffAt_norm ℝ hξ)
    · push_neg at hξ
      subst hξ
      have h0_not : (0 : ℝ) ∉ tsupport ψ := fun h0 => lt_irrefl (0 : ℝ) (hψ_supp h0)
      let V : Set (Space d) := (fun y : Space d => ‖y‖) ⁻¹' (tsupport ψ)ᶜ
      have hV_open : IsOpen V := (isClosed_tsupport ψ).isOpen_compl.preimage continuous_norm
      have h0_mem : (0 : Space d) ∈ V := by simp [V, h0_not]
      have hev : (fun y : Space d => ψ ‖y‖) =ᶠ[nhds (0 : Space d)] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨V, hV_open.mem_nhds h0_mem, fun y hy => apply_eq_zero_of_not_mem_tsupport hy⟩
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hψ_cpt.isBounded
    refine hasCompactSupport_of_support_subset (isCompact_closedBall (0 : Space d) R) fun ξ hne => ?_
    have hmem : ‖ξ‖ ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg ξ)] at hmem
    rwa [Metric.mem_closedBall, dist_zero_right]

/-- Symmetric radial/1D Schur kernel `(1 + ‖x‖)^{-s} (1 + |u|)^{-s} ((1 + |u + ‖x‖|)^{-(d+2)} + (1 + |u - ‖x‖|)^{-(d+2)})`. -/
private def radialHankelKernel (d : ℕ) (x : Space d) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((1 + ‖x‖) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d) *
      ((1 + |u + ‖x‖|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - ‖x‖|) ^ (-((d + 2 : ℕ) : ℝ))))

private lemma radialHankelKernel_measurable (d : ℕ) :
    Measurable (Function.uncurry (radialHankelKernel d)) ∧
    Measurable (Function.uncurry fun u x => radialHankelKernel d x u) := by
  have hm1 : Measurable (Function.uncurry (radialHankelKernel d)) := by
    unfold Function.uncurry radialHankelKernel
    have hm_x : Measurable (fun p : Space d × ℝ => ‖p.1‖) :=
      continuous_norm.measurable.comp measurable_fst
    have hm_u : Measurable (fun p : Space d × ℝ => p.2) := measurable_snd
    have hm_1 : Measurable (fun p : Space d × ℝ => (1 + ‖p.1‖) ^ (-sDecay d)) :=
      (measurable_const.add hm_x).pow_const (-sDecay d)
    have hm_2 : Measurable (fun p : Space d × ℝ => (1 + |p.2|) ^ (-sDecay d)) :=
      (measurable_const.add (continuous_abs.measurable.comp hm_u)).pow_const (-sDecay d)
    have hm_3 : Measurable (fun p : Space d × ℝ => (1 + |p.2 + ‖p.1‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
      (measurable_const.add (continuous_abs.measurable.comp (hm_u.add hm_x))).pow_const (-((d + 2 : ℕ) : ℝ))
    have hm_4 : Measurable (fun p : Space d × ℝ => (1 + |p.2 - ‖p.1‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
      (measurable_const.add (continuous_abs.measurable.comp (hm_u.sub hm_x))).pow_const (-((d + 2 : ℕ) : ℝ))
    exact ENNReal.continuous_ofReal.measurable.comp ((hm_1.mul hm_2).mul (hm_3.add hm_4))
  have hm2 : Measurable (Function.uncurry fun u x => radialHankelKernel d x u) := by
    unfold Function.uncurry radialHankelKernel
    have hm_x : Measurable (fun p : ℝ × Space d => ‖p.2‖) :=
      continuous_norm.measurable.comp measurable_snd
    have hm_u : Measurable (fun p : ℝ × Space d => p.1) := measurable_fst
    have hm_1 : Measurable (fun p : ℝ × Space d => (1 + ‖p.2‖) ^ (-sDecay d)) :=
      (measurable_const.add hm_x).pow_const (-sDecay d)
    have hm_2 : Measurable (fun p : ℝ × Space d => (1 + |p.1|) ^ (-sDecay d)) :=
      (measurable_const.add (continuous_abs.measurable.comp hm_u)).pow_const (-sDecay d)
    have hm_3 : Measurable (fun p : ℝ × Space d => (1 + |p.1 + ‖p.2‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
      (measurable_const.add (continuous_abs.measurable.comp (hm_u.add hm_x))).pow_const (-((d + 2 : ℕ) : ℝ))
    have hm_4 : Measurable (fun p : ℝ × Space d => (1 + |p.1 - ‖p.2‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
      (measurable_const.add (continuous_abs.measurable.comp (hm_u.sub hm_x))).pow_const (-((d + 2 : ℕ) : ℝ))
    exact ENNReal.continuous_ofReal.measurable.comp ((hm_1.mul hm_2).mul (hm_3.add hm_4))
  exact ⟨hm1, hm2⟩

private lemma radialHankelKernel_schur_bounds (d : ℕ) (hd : 3 ≤ d) :
    let μ_w : Measure ℝ :=
      volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ x : Space d, ∫⁻ u : ℝ, radialHankelKernel d x u ∂μ_w ≤ ENNReal.ofReal A) ∧
      (∀ u : ℝ, ∫⁻ x : Space d, radialHankelKernel d x u ≤ ENNReal.ofReal B) := by
  intro μ_w
  set α : ℝ := ((d + 2 : ℕ) : ℝ) - sDecay d
  have hα : 1 < α := by
    simp only [α, sDecay]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    push_cast; linarith
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  have h2s : (d : ℝ) - 1 = 2 * sDecay d := by unfold sDecay; ring
  set Kα : ℝ := 2 * (1 - (2 : ℝ) ^ (1 - α))⁻¹
  have hKα_pos : 0 < Kα := by
    have hq1 : (2 : ℝ) ^ (1 - α) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (1 - α))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    positivity
  have hshift_int : ∀ c : ℝ,
      ∫⁻ v : ℝ, ENNReal.ofReal ((1 + |v + c|) ^ (-α)) ≤ ENNReal.ofReal Kα := fun c => by
    rw [MeasureTheory.lintegral_add_right_eq_self (fun v : ℝ => ENNReal.ofReal ((1 + |v|) ^ (-α))) c]
    exact lintegral_one_add_abs_rpow_neg_le hα
  have hshift_sub_int : ∀ c : ℝ,
      ∫⁻ v : ℝ, ENNReal.ofReal ((1 + |v - c|) ^ (-α)) ≤ ENNReal.ofReal Kα := fun c => by
    rw [MeasureTheory.lintegral_sub_right_eq_self (fun v : ℝ => ENNReal.ofReal ((1 + |v|) ^ (-α))) c]
    exact lintegral_one_add_abs_rpow_neg_le hα
  have hpeetre : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (1 + a) ^ sDecay d * (1 + b) ^ (-sDecay d) *
        (1 + |a - b|) ^ (-((d + 2 : ℕ) : ℝ)) ≤ (1 + |a - b|) ^ (-α) := by
    intro a b ha hb
    have h1a : 0 < 1 + a := by linarith
    have h1b : 0 < 1 + b := by linarith
    have h1ab : 0 < 1 + |a - b| := by linarith [abs_nonneg (a - b)]
    have htri : 1 + a ≤ (1 + b) * (1 + |a - b|) := by
      have hab : a - b ≤ |a - b| := le_abs_self _
      nlinarith [abs_nonneg (a - b)]
    have hpow : (1 + a) ^ sDecay d ≤ (1 + b) ^ sDecay d * (1 + |a - b|) ^ sDecay d := by
      calc (1 + a) ^ sDecay d
          ≤ ((1 + b) * (1 + |a - b|)) ^ sDecay d := Real.rpow_le_rpow h1a.le htri hs_pos.le
        _ = (1 + b) ^ sDecay d * (1 + |a - b|) ^ sDecay d :=
            Real.mul_rpow h1b.le h1ab.le
    calc (1 + a) ^ sDecay d * (1 + b) ^ (-sDecay d) * (1 + |a - b|) ^ (-((d + 2 : ℕ) : ℝ))
        ≤ ((1 + b) ^ sDecay d * (1 + |a - b|) ^ sDecay d) * (1 + b) ^ (-sDecay d) *
            (1 + |a - b|) ^ (-((d + 2 : ℕ) : ℝ)) := by
          gcongr
      _ = ((1 + b) ^ sDecay d * (1 + b) ^ (-sDecay d)) *
            ((1 + |a - b|) ^ sDecay d * (1 + |a - b|) ^ (-((d + 2 : ℕ) : ℝ))) := by ring
      _ = 1 * (1 + |a - b|) ^ (-α) := by
          rw [← Real.rpow_add h1b, add_neg_cancel, Real.rpow_zero,
            ← Real.rpow_add h1ab]
          congr 2; simp only [α]; ring
      _ = (1 + |a - b|) ^ (-α) := one_mul _
  have hpeetre_abs : ∀ u r : ℝ, 0 ≤ r →
      (1 + |u|) ^ sDecay d * (1 + r) ^ (-sDecay d) *
        ((1 + |u + r|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - r|) ^ (-((d + 2 : ℕ) : ℝ))) ≤
      (1 + |u + r|) ^ (-α) + (1 + |u - r|) ^ (-α) := by
    intro u r hr
    have hle1 : |(|u| - r)| ≤ |u + r| := by
      rw [abs_le]
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith)]
        constructor <;> linarith
      · rw [abs_of_neg hu]
        have h1 := neg_le_abs (u + r)
        have h2 := le_abs_self (u + r)
        constructor <;> linarith
    have hle2 : |(|u| - r)| ≤ |u - r| := by
      rw [abs_le]
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
        have h1 := neg_le_abs (u - r)
        have h2 := le_abs_self (u - r)
        constructor <;> linarith
      · rw [abs_of_neg hu, abs_of_nonpos (by linarith)]
        constructor <;> linarith
    have hbound : ∀ v : ℝ, |(|u| - r)| ≤ |v| →
        (1 + |u|) ^ sDecay d * (1 + r) ^ (-sDecay d) * (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ)) ≤
          (1 + |v|) ^ (-α) := by
      intro v hv
      have h1u : 0 < 1 + |u| := by linarith [abs_nonneg u]
      have h1r : 0 < 1 + r := by linarith
      have h1v : 0 < 1 + |v| := by linarith [abs_nonneg v]
      have htri : 1 + |u| ≤ (1 + r) * (1 + |v|) := by
        have h1 : |u| - r ≤ |v| := (le_abs_self _).trans hv
        nlinarith [abs_nonneg v]
      have hpow : (1 + |u|) ^ sDecay d ≤ (1 + r) ^ sDecay d * (1 + |v|) ^ sDecay d := by
        calc (1 + |u|) ^ sDecay d
            ≤ ((1 + r) * (1 + |v|)) ^ sDecay d := Real.rpow_le_rpow h1u.le htri hs_pos.le
          _ = (1 + r) ^ sDecay d * (1 + |v|) ^ sDecay d := Real.mul_rpow h1r.le h1v.le
      calc (1 + |u|) ^ sDecay d * (1 + r) ^ (-sDecay d) * (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ))
          ≤ ((1 + r) ^ sDecay d * (1 + |v|) ^ sDecay d) * (1 + r) ^ (-sDecay d) *
              (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ)) := by gcongr
        _ = ((1 + r) ^ sDecay d * (1 + r) ^ (-sDecay d)) *
              ((1 + |v|) ^ sDecay d * (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ))) := by ring
        _ = (1 + |v|) ^ (-α) := by
            rw [← Real.rpow_add h1r, add_neg_cancel, Real.rpow_zero, one_mul,
              ← Real.rpow_add h1v]
            congr 1; simp only [α]; ring
    rw [mul_add]
    exact add_le_add (hbound (u + r) hle1) (hbound (u - r) hle2)
  have hpeetre_r : ∀ u r : ℝ, 0 ≤ r →
      (1 + r) ^ sDecay d * (1 + |u|) ^ (-sDecay d) *
        ((1 + |u + r|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - r|) ^ (-((d + 2 : ℕ) : ℝ))) ≤
      (1 + |u + r|) ^ (-α) + (1 + |u - r|) ^ (-α) := by
    intro u r hr
    have hbound : ∀ v : ℝ, r - |u| ≤ |v| →
        (1 + r) ^ sDecay d * (1 + |u|) ^ (-sDecay d) * (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ)) ≤
          (1 + |v|) ^ (-α) := by
      intro v hv
      have h1u : 0 < 1 + |u| := by linarith [abs_nonneg u]
      have h1r : 0 < 1 + r := by linarith
      have h1v : 0 < 1 + |v| := by linarith [abs_nonneg v]
      have htri : 1 + r ≤ (1 + |u|) * (1 + |v|) := by nlinarith [abs_nonneg u, abs_nonneg v]
      have hpow : (1 + r) ^ sDecay d ≤ (1 + |u|) ^ sDecay d * (1 + |v|) ^ sDecay d := by
        calc (1 + r) ^ sDecay d
            ≤ ((1 + |u|) * (1 + |v|)) ^ sDecay d := Real.rpow_le_rpow h1r.le htri hs_pos.le
          _ = (1 + |u|) ^ sDecay d * (1 + |v|) ^ sDecay d := Real.mul_rpow h1u.le h1v.le
      calc (1 + r) ^ sDecay d * (1 + |u|) ^ (-sDecay d) * (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ))
          ≤ ((1 + |u|) ^ sDecay d * (1 + |v|) ^ sDecay d) * (1 + |u|) ^ (-sDecay d) *
              (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ)) := by gcongr
        _ = ((1 + |u|) ^ sDecay d * (1 + |u|) ^ (-sDecay d)) *
              ((1 + |v|) ^ sDecay d * (1 + |v|) ^ (-((d + 2 : ℕ) : ℝ))) := by ring
        _ = (1 + |v|) ^ (-α) := by
            rw [← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero, one_mul,
              ← Real.rpow_add h1v]
            congr 1; simp only [α]; ring
    rw [mul_add]
    refine add_le_add (hbound (u + r) ?_) (hbound (u - r) ?_)
    · have h1 := le_abs_self (u + r)
      have h2 := neg_le_abs u
      linarith
    · have h1 := neg_le_abs (u - r)
      have h2 := le_abs_self u
      linarith
  let ω_sph : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
  have hω_fin : (volume : Measure (Space d)).toSphere univ ≠ ⊤ :=
    (measure_lt_top _ _).ne
  refine ⟨2 * Kα, ω_sph * (2 * Kα), by positivity, by positivity, ?_, ?_⟩
  · intro x
    have hmeas_w : Measurable (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.add continuous_abs.measurable).pow_const ((d : ℝ) - 1))
    have hmeas_k : Measurable (fun u : ℝ => radialHankelKernel d x u) := by
      unfold radialHankelKernel
      have hm_1 : Measurable (fun u : ℝ => (1 + |u|) ^ (-sDecay d)) :=
        (measurable_const.add continuous_abs.measurable).pow_const (-sDecay d)
      have hm_2 : Measurable (fun u : ℝ => (1 + |u + ‖x‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
        (measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const))).pow_const (-((d + 2 : ℕ) : ℝ))
      have hm_3 : Measurable (fun u : ℝ => (1 + |u - ‖x‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
        (measurable_const.add (continuous_abs.measurable.comp (measurable_id.sub measurable_const))).pow_const (-((d + 2 : ℕ) : ℝ))
      exact ENNReal.continuous_ofReal.measurable.comp ((measurable_const.mul hm_1).mul (hm_2.add hm_3))
    dsimp only [μ_w]
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_w hmeas_k]
    have hpt : ∀ u : ℝ,
        ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)) * radialHankelKernel d x u ≤
          ENNReal.ofReal ((1 + |u + ‖x‖|) ^ (-α)) + ENNReal.ofReal ((1 + |u - ‖x‖|) ^ (-α)) := by
      intro u
      unfold radialHankelKernel
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1u : 0 < 1 + |u| := by linarith [abs_nonneg u]
      have hcomb : (1 + |u|) ^ ((d : ℝ) - 1) * ((1 + ‖x‖) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d)) =
          (1 + |u|) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
        have hpow : (1 + |u|) ^ ((d : ℝ) - 1) * (1 + |u|) ^ (-sDecay d) = (1 + |u|) ^ sDecay d := by
          rw [← Real.rpow_add h1u, h2s]; congr 1; ring
        calc (1 + |u|) ^ ((d : ℝ) - 1) * ((1 + ‖x‖) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d))
            = ((1 + |u|) ^ ((d : ℝ) - 1) * (1 + |u|) ^ (-sDecay d)) * (1 + ‖x‖) ^ (-sDecay d) := by ring
          _ = (1 + |u|) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by rw [hpow]
      rw [← mul_assoc, hcomb]
      exact hpeetre_abs u ‖x‖ (norm_nonneg x)
    have hm_add : Measurable (fun u : ℝ => ENNReal.ofReal ((1 + |u + ‖x‖|) ^ (-α))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const))).pow_const (-α))
    calc ∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)) * radialHankelKernel d x u
        ≤ ∫⁻ u : ℝ, (ENNReal.ofReal ((1 + |u + ‖x‖|) ^ (-α)) +
            ENNReal.ofReal ((1 + |u - ‖x‖|) ^ (-α))) := lintegral_mono hpt
      _ = (∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u + ‖x‖|) ^ (-α))) +
            ∫⁻ u : ℝ, ENNReal.ofReal ((1 + |u - ‖x‖|) ^ (-α)) :=
          lintegral_add_left hm_add _
      _ ≤ ENNReal.ofReal Kα + ENNReal.ofReal Kα :=
          add_le_add (hshift_int ‖x‖) (hshift_sub_int ‖x‖)
      _ = ENNReal.ofReal (2 * Kα) := by
          rw [← ENNReal.ofReal_add hKα_pos.le hKα_pos.le, two_mul]
  · intro u
    have hmeas_k : Measurable (fun x : Space d => radialHankelKernel d x u) := by
      unfold radialHankelKernel
      have hm_1 : Measurable (fun x : Space d => (1 + ‖x‖) ^ (-sDecay d)) :=
        (measurable_const.add continuous_norm.measurable).pow_const (-sDecay d)
      have hm_2 : Measurable (fun x : Space d => (1 + |u + ‖x‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
        (measurable_const.add (continuous_abs.measurable.comp (measurable_const.add continuous_norm.measurable))).pow_const (-((d + 2 : ℕ) : ℝ))
      have hm_3 : Measurable (fun x : Space d => (1 + |u - ‖x‖|) ^ (-((d + 2 : ℕ) : ℝ))) :=
        (measurable_const.add (continuous_abs.measurable.comp (measurable_const.sub continuous_norm.measurable))).pow_const (-((d + 2 : ℕ) : ℝ))
      exact ENNReal.continuous_ofReal.measurable.comp ((hm_1.mul measurable_const).mul (hm_2.add hm_3))
    rw [polar_lintegral_eq hd hmeas_k]
    have hinner : ∀ θ : Metric.sphere (0 : Space d) 1,
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * radialHankelKernel d (r • (θ : Space d)) u ≤
          ENNReal.ofReal (2 * Kα) := by
      intro θ
      have hpt : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) * radialHankelKernel d (r • (θ : Space d)) u ≤
            ENNReal.ofReal ((1 + |r + u|) ^ (-α)) + ENNReal.ofReal ((1 + |r - u|) ^ (-α)) := by
        intro r hr
        have hr0 : 0 < r := hr
        have hnorm : ‖r • (θ : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
        unfold radialHankelKernel
        rw [hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1r : 0 < 1 + r := by linarith
        have hrpow : r ^ (d - 1) ≤ (1 + r) ^ ((d : ℝ) - 1) := by
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [← hcast, Real.rpow_natCast]
          exact pow_le_pow_left₀ hr0.le (by linarith) (d - 1)
        have hcomb : (1 + r) ^ ((d : ℝ) - 1) * (1 + r) ^ (-sDecay d) = (1 + r) ^ sDecay d := by
          rw [← Real.rpow_add h1r, h2s]; congr 1; ring
        have habs1 : |u + r| = |r + u| := by rw [add_comm]
        have habs2 : |u - r| = |r - u| := abs_sub_comm u r
        rw [← habs1, ← habs2]
        calc r ^ (d - 1) * ((1 + r) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d) *
              ((1 + |u + r|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - r|) ^ (-((d + 2 : ℕ) : ℝ))))
            ≤ (1 + r) ^ ((d : ℝ) - 1) * ((1 + r) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d) *
                ((1 + |u + r|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - r|) ^ (-((d + 2 : ℕ) : ℝ)))) := by
              gcongr
          _ = ((1 + r) ^ ((d : ℝ) - 1) * (1 + r) ^ (-sDecay d)) * (1 + |u|) ^ (-sDecay d) *
                ((1 + |u + r|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - r|) ^ (-((d + 2 : ℕ) : ℝ))) := by
              ring
          _ = (1 + r) ^ sDecay d * (1 + |u|) ^ (-sDecay d) *
                ((1 + |u + r|) ^ (-((d + 2 : ℕ) : ℝ)) + (1 + |u - r|) ^ (-((d + 2 : ℕ) : ℝ))) := by
              rw [hcomb]
          _ ≤ (1 + |u + r|) ^ (-α) + (1 + |u - r|) ^ (-α) := hpeetre_r u r hr0.le
      calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * radialHankelKernel d (r • (θ : Space d)) u
          ≤ ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal ((1 + |r + u|) ^ (-α)) +
              ENNReal.ofReal ((1 + |r - u|) ^ (-α))) :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt)
        _ ≤ ∫⁻ r : ℝ, (ENNReal.ofReal ((1 + |r + u|) ^ (-α)) +
              ENNReal.ofReal ((1 + |r - u|) ^ (-α))) := setLIntegral_le_lintegral _ _
        _ = (∫⁻ r : ℝ, ENNReal.ofReal ((1 + |r + u|) ^ (-α))) +
              ∫⁻ r : ℝ, ENNReal.ofReal ((1 + |r - u|) ^ (-α)) := by
            have hm_r : Measurable (fun r : ℝ => ENNReal.ofReal ((1 + |r + u|) ^ (-α))) :=
              ENNReal.continuous_ofReal.measurable.comp
                ((measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const))).pow_const (-α))
            exact lintegral_add_left hm_r _
        _ ≤ ENNReal.ofReal Kα + ENNReal.ofReal Kα :=
            add_le_add (hshift_int u) (hshift_sub_int u)
        _ = ENNReal.ofReal (2 * Kα) := by
            rw [← ENNReal.ofReal_add hKα_pos.le hKα_pos.le, two_mul]
    calc ∫⁻ θ : Metric.sphere (0 : Space d) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * radialHankelKernel d (r • (θ : Space d)) u)
            ∂(volume : Measure (Space d)).toSphere
        ≤ ∫⁻ _ : Metric.sphere (0 : Space d) 1, ENNReal.ofReal (2 * Kα)
            ∂(volume : Measure (Space d)).toSphere := lintegral_mono hinner
      _ = ENNReal.ofReal (2 * Kα) * (volume : Measure (Space d)).toSphere univ := lintegral_const _
      _ = ENNReal.ofReal (ω_sph * (2 * Kα)) := by
          rw [mul_comm, ← ENNReal.ofReal_toReal hω_fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

private lemma iteratedDeriv_comp_mul_pos {b : ℝ → ℂ} (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b (Ioi (0 : ℝ)))
    {r : ℝ} (hr : 0 < r) (j : ℕ) :
    ∀ ρ : ℝ, 0 < ρ →
      iteratedDeriv j (fun u : ℝ => b (r * u)) ρ = ((r ^ j : ℝ) : ℂ) * iteratedDeriv j b (r * ρ) := by
  induction j with
  | zero =>
    intro ρ _; simp
  | succ j ih =>
    intro ρ hρ
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun u : ℝ => b (r * u)) =ᶠ[𝓝 ρ]
        fun u : ℝ => ((r ^ j : ℝ) : ℂ) * iteratedDeriv j b (r * u) := by
      filter_upwards [isOpen_Ioi.mem_nhds hρ] with u hu
      exact ih u hu
    rw [hev.deriv_eq]
    have hdb_diff : DifferentiableAt ℝ (iteratedDeriv j b) (r * ρ) := by
      have h1 : DifferentiableOn ℝ (iteratedDerivWithin j b (Ioi (0 : ℝ))) (Ioi (0 : ℝ)) :=
        hb.differentiableOn_iteratedDerivWithin (by exact_mod_cast WithTop.coe_lt_top j)
          isOpen_Ioi.uniqueDiffOn
      have h2 : DifferentiableAt ℝ (iteratedDerivWithin j b (Ioi (0 : ℝ))) (r * ρ) :=
        h1.differentiableAt (isOpen_Ioi.mem_nhds (mul_pos hr hρ))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (mul_pos hr hρ)] with u hu
      exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hu).symm
    have hcomp : HasDerivAt (fun u : ℝ => iteratedDeriv j b (r * u))
        (r • deriv (iteratedDeriv j b) (r * ρ)) ρ := by
      have h1 : HasDerivAt (fun u : ℝ => r * u) r ρ := by
        simpa using (hasDerivAt_id ρ).const_mul r
      exact hdb_diff.hasDerivAt.scomp ρ h1
    have hfinal : HasDerivAt (fun u : ℝ => ((r ^ j : ℝ) : ℂ) * iteratedDeriv j b (r * u))
        (((r ^ j : ℝ) : ℂ) * (r • deriv (iteratedDeriv j b) (r * ρ))) ρ :=
      hcomp.const_mul _
    rw [hfinal.deriv, Complex.real_smul, pow_succ, Complex.ofReal_mul]
    ring

private lemma uniform_ibp_b_dilation (N : ℕ)
    {b : ℝ → ℂ} (hb_sm : ContDiffOn ℝ (∞ : WithTop ℕ∞) b (Ioi (0 : ℝ)))
    (hb_deriv : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v →
      ‖iteratedDeriv j b v‖ ≤ C * v ^ (-(j : ℝ)))
    {a_fn : ℝ → ℂ} (ha_sm : ContDiff ℝ (∞ : WithTop ℕ∞) a_fn)
    (ha_cpt : HasCompactSupport a_fn) (ha_supp : tsupport a_fn ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ), 1 ≤ r →
        ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => a_fn ρ * b (r * ρ)) ∧
        HasCompactSupport (fun ρ : ℝ => a_fn ρ * b (r * ρ)) ∧
        ∀ v : ℝ, ‖∫ ρ : ℝ, (a_fn ρ * b (r * ρ)) * ePhase (v * ρ)‖ ≤
          C * (1 + |v|) ^ (-(N : ℝ)) := by
  by_cases hne : (tsupport a_fn).Nonempty
  · obtain ⟨ρ_min, hmin_mem, hmin_le⟩ := ha_cpt.exists_isMinOn hne continuousOn_id
    obtain ⟨ρ_max, hmax_mem, hmax_ge⟩ := ha_cpt.exists_isMaxOn hne continuousOn_id
    have hρ_min : 0 < ρ_min := ha_supp hmin_mem
    have hρ_le : ρ_min ≤ ρ_max := hmin_le hmax_mem
    have hK_sub : tsupport a_fn ⊆ Icc ρ_min ρ_max := fun ρ hρ => ⟨hmin_le hρ, hmax_ge hρ⟩
    choose Cb hCb_pos hCb_le using hb_deriv
    have ha_bdd : ∀ j : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ ρ : ℝ, ‖iteratedDeriv j a_fn ρ‖ ≤ Ca := by
      intro j
      have hcont : Continuous (fun ρ : ℝ => ‖iteratedDeriv j a_fn ρ‖) :=
        (ha_sm.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm
      obtain ⟨M, hM⟩ := ha_cpt.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ρ => ?_⟩
      by_cases hρ : ρ ∈ tsupport a_fn
      · have h1 := hM ρ hρ
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · have hev : a_fn =ᶠ[𝓝 ρ] fun _ => (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport a_fn).isOpen_compl.mem_nhds hρ] with u hu
          exact apply_eq_zero_of_not_mem_tsupport hu
        have h0 : iteratedDeriv j a_fn ρ = 0 := by
          rw [hev.iteratedDeriv_eq j]; simp [iteratedDeriv_const]
        rw [h0, norm_zero]
        exact le_trans zero_le_one (le_max_right _ _)
    choose Ca hCa_pos hCa_le using ha_bdd
    let M₀ : ℝ := Ca 0 * Cb 0
    let MN : ℝ := ∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) * Ca (N - j) * Cb j * ρ_min ^ (-(j : ℝ))
    have hM₀_pos : 0 < M₀ := mul_pos (hCa_pos 0) (hCb_pos 0)
    have hMN_nonneg : 0 ≤ MN := Finset.sum_nonneg fun j _ => by
      have := hCa_pos (N - j); have := hCb_pos j; positivity
    let len : ℝ := ρ_max - ρ_min + 1
    have hlen_pos : 0 < len := by linarith
    let C_tot : ℝ := (2 : ℝ) ^ N * (len * M₀ + ((2 * Real.pi) ^ N)⁻¹ * (len * MN))
    have hC_tot_pos : 0 < C_tot := by
      have hpi : 0 < ((2 * Real.pi) ^ N)⁻¹ := by positivity
      have h1 : 0 < len * M₀ := mul_pos hlen_pos hM₀_pos
      have h2 : 0 ≤ ((2 * Real.pi) ^ N)⁻¹ * (len * MN) := by positivity
      exact mul_pos (by positivity) (by linarith)
    refine ⟨C_tot, hC_tot_pos, fun r hr => ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let f : ℝ → ℂ := fun ρ => a_fn ρ * b (r * ρ)
    have hf_sm : ContDiff ℝ (∞ : WithTop ℕ∞) f := by
      rw [contDiff_iff_contDiffAt]
      intro ρ
      by_cases hρ : 0 < ρ
      · exact ha_sm.contDiffAt.mul
          ((hb_sm.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hr_pos hρ))).comp ρ
            (contDiff_const.mul contDiff_id).contDiffAt)
      · have hnot : ρ ∉ tsupport a_fn := fun hm => hρ (ha_supp hm)
        have hev : f =ᶠ[𝓝 ρ] fun _ => (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport a_fn).isOpen_compl.mem_nhds hnot] with u hu
          simp [f, apply_eq_zero_of_not_mem_tsupport hu]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hf_supp : tsupport f ⊆ Icc ρ_min ρ_max :=
      (closure_minimal (fun ρ hρ => subset_tsupport a_fn fun h0 => (Function.mem_support.mp hρ) (by simp [f, h0]))
        (isClosed_tsupport a_fn)).trans hK_sub
    have hf_cpt : HasCompactSupport f :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hf_supp
    have hf_int : ∀ k ≤ N, Integrable (iteratedDeriv k f) volume := fun k _ => by
      have hcont : Continuous (iteratedDeriv k f) :=
        hf_sm.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      have hcpt_k : HasCompactSupport (iteratedDeriv k f) :=
        hasCompactSupport_of_support_subset hf_cpt fun ρ hρ => by
          by_contra hnot
          have hev : f =ᶠ[𝓝 ρ] fun _ => (0 : ℂ) := by
            filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with u hu
            exact apply_eq_zero_of_not_mem_tsupport hu
          have h0 : iteratedDeriv k f ρ = 0 := by
            rw [hev.iteratedDeriv_eq k]; simp [iteratedDeriv_const]
          exact hρ h0
      exact hcont.integrable_of_hasCompactSupport hcpt_k
    have hf0_le : ∀ ρ : ℝ, ‖f ρ‖ ≤ (Icc ρ_min ρ_max).indicator (fun _ => M₀) ρ := by
      intro ρ
      by_cases hρ : ρ ∈ Icc ρ_min ρ_max
      · rw [Set.indicator_of_mem hρ]
        have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ_min hρ.1
        have h1 : ‖a_fn ρ‖ ≤ Ca 0 := by simpa using hCa_le 0 ρ
        have h2 : ‖b (r * ρ)‖ ≤ Cb 0 := by
          have := hCb_le 0 (r * ρ) (mul_pos hr_pos hρ_pos)
          simpa using this
        simpa [f, M₀, norm_mul] using mul_le_mul h1 h2 (norm_nonneg _) (hCa_pos 0).le
      · rw [Set.indicator_of_notMem hρ]
        have h0 : f ρ = 0 := apply_eq_zero_of_not_mem_tsupport fun hm => hρ (hf_supp hm)
        rw [h0, norm_zero]
    have hfN_le : ∀ ρ : ℝ, ‖iteratedDeriv N f ρ‖ ≤ (Icc ρ_min ρ_max).indicator (fun _ => MN) ρ := by
      intro ρ
      by_cases hρ : ρ ∈ Icc ρ_min ρ_max
      · rw [Set.indicator_of_mem hρ]
        have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ_min hρ.1
        have hca1 : ContDiffAt ℝ N a_fn ρ := ha_sm.contDiffAt.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
        have hcb1 : ContDiffAt ℝ N (fun u : ℝ => b (r * u)) ρ :=
          ((hb_sm.contDiffAt (isOpen_Ioi.mem_nhds (mul_pos hr_pos hρ_pos))).comp ρ
            (contDiff_const.mul contDiff_id).contDiffAt).of_le
            (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
        have hleib := iteratedDeriv_mul hca1 hcb1
        change ‖iteratedDeriv N (a_fn * fun u => b (r * u)) ρ‖ ≤ MN
        rw [hleib]
        refine (norm_sum_le _ _).trans ?_
        have hrev : ∑ j ∈ Finset.range (N + 1),
              ‖(N.choose j : ℂ) * iteratedDeriv j a_fn ρ *
                iteratedDeriv (N - j) (fun u => b (r * u)) ρ‖ =
            ∑ j ∈ Finset.range (N + 1),
              ‖(N.choose (N - j) : ℂ) * iteratedDeriv (N - j) a_fn ρ *
                iteratedDeriv j (fun u => b (r * u)) ρ‖ := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub1 : N + 1 - 1 - j = N - j := by omega
          have hsub2 : N - (N - j) = j := Nat.sub_sub_self hjle
          rw [hsub1, hsub2]
        rw [hrev]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.choose_symm hjle, iteratedDeriv_comp_mul_pos hb_sm hr_pos j ρ hρ_pos]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hr_pos.le j)]
        have h1 : ‖iteratedDeriv (N - j) a_fn ρ‖ ≤ Ca (N - j) := hCa_le (N - j) ρ
        have h2 : r ^ j * ‖iteratedDeriv j b (r * ρ)‖ ≤ Cb j * ρ_min ^ (-(j : ℝ)) := by
          have hb_j := hCb_le j (r * ρ) (mul_pos hr_pos hρ_pos)
          calc r ^ j * ‖iteratedDeriv j b (r * ρ)‖
              ≤ r ^ j * (Cb j * (r * ρ) ^ (-(j : ℝ))) :=
                mul_le_mul_of_nonneg_left hb_j (pow_nonneg hr_pos.le j)
            _ = Cb j * (r ^ j * r ^ (-(j : ℝ))) * ρ ^ (-(j : ℝ)) := by
                rw [Real.mul_rpow hr_pos.le hρ_pos.le]; ring
            _ = Cb j * ρ ^ (-(j : ℝ)) := by
                rw [← Real.rpow_natCast r j, ← Real.rpow_add hr_pos, add_neg_cancel,
                  Real.rpow_zero, mul_one]
            _ ≤ Cb j * ρ_min ^ (-(j : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hρ_min hρ.1 (neg_nonpos.mpr (Nat.cast_nonneg j)))
                  (hCb_pos j).le
        have hCa_nn : 0 ≤ Ca (N - j) := (hCa_pos (N - j)).le
        calc (N.choose j : ℝ) * ‖iteratedDeriv (N - j) a_fn ρ‖ *
              (r ^ j * ‖iteratedDeriv j b (r * ρ)‖)
            ≤ (N.choose j : ℝ) * Ca (N - j) * (Cb j * ρ_min ^ (-(j : ℝ))) := by gcongr
          _ = (N.choose j : ℝ) * Ca (N - j) * Cb j * ρ_min ^ (-(j : ℝ)) := by ring
      · rw [Set.indicator_of_notMem hρ]
        have hev : f =ᶠ[𝓝 ρ] fun _ => (0 : ℂ) := by
          filter_upwards [(isClosed_Icc (a := ρ_min) (b := ρ_max)).isOpen_compl.mem_nhds hρ]
            with u hu
          exact apply_eq_zero_of_not_mem_tsupport fun hm => hu (hf_supp hm)
        have h0 : iteratedDeriv N f ρ = 0 := by
          rw [hev.iteratedDeriv_eq N]; simp [iteratedDeriv_const]
        rw [h0, norm_zero]
    have hIcc_ne_top : volume (Icc ρ_min ρ_max) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hint0 : ∫ ρ : ℝ, ‖f ρ‖ ≤ len * M₀ := by
      calc ∫ ρ : ℝ, ‖f ρ‖
          ≤ ∫ ρ : ℝ, (Icc ρ_min ρ_max).indicator (fun _ => M₀) ρ :=
            MeasureTheory.integral_mono (hf_int 0 (Nat.zero_le N)).norm
              ((integrableOn_const (C := M₀) (hs := hIcc_ne_top)).integrable_indicator measurableSet_Icc) hf0_le
        _ = (volume (Icc ρ_min ρ_max)).toReal * M₀ := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real_def]
        _ ≤ len * M₀ := by
            rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ_le)]
            exact mul_le_mul_of_nonneg_right (by dsimp only [len]; linarith) hM₀_pos.le
    have hintN : ∫ ρ : ℝ, ‖iteratedDeriv N f ρ‖ ≤ len * MN := by
      calc ∫ ρ : ℝ, ‖iteratedDeriv N f ρ‖
          ≤ ∫ ρ : ℝ, (Icc ρ_min ρ_max).indicator (fun _ => MN) ρ :=
            MeasureTheory.integral_mono (hf_int N le_rfl).norm
              ((integrableOn_const (C := MN) (hs := hIcc_ne_top)).integrable_indicator measurableSet_Icc) hfN_le
        _ = (volume (Icc ρ_min ρ_max)).toReal * MN := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real_def]
        _ ≤ len * MN := by
            rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ_le)]
            exact mul_le_mul_of_nonneg_right (by dsimp only [len]; linarith) hMN_nonneg
    refine ⟨hf_sm, hf_cpt, fun v => ?_⟩
    have hibp := one_add_pow_mul_norm_invFourier_1D_le
      (hf_sm.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) hf_int v
    have hpow_le : (1 + |v|) ^ N ≤ (2 : ℝ) ^ N * (1 + |v| ^ N) := by
      have h1 : 1 + |v| ≤ 2 * max 1 |v| := by
        calc 1 + |v| ≤ max 1 |v| + max 1 |v| := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max 1 |v| := (two_mul _).symm
      calc (1 + |v|) ^ N
          ≤ (2 * max 1 |v|) ^ N := pow_le_pow_left₀ (by linarith [abs_nonneg v]) h1 N
        _ = (2 : ℝ) ^ N * (max 1 |v|) ^ N := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ N * (1 + |v| ^ N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (1 : ℝ) |v| with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg v) N]
    have h1v_pos : 0 < (1 + |v|) ^ N := by positivity
    have hmul : ‖∫ ρ : ℝ, f ρ * ePhase (v * ρ)‖ * (1 + |v|) ^ N ≤ C_tot := by
      rw [mul_comm]
      calc (1 + |v|) ^ N * ‖∫ ρ : ℝ, f ρ * ePhase (v * ρ)‖
          ≤ ((2 : ℝ) ^ N * (1 + |v| ^ N)) * ‖∫ ρ : ℝ, f ρ * ePhase (v * ρ)‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ N * ((1 + |v| ^ N) * ‖∫ ρ : ℝ, f ρ * ePhase (v * ρ)‖) := by ring
        _ ≤ (2 : ℝ) ^ N * ((∫ ρ : ℝ, ‖f ρ‖) + ((2 * Real.pi) ^ N)⁻¹ * ∫ ρ : ℝ, ‖iteratedDeriv N f ρ‖) :=
            mul_le_mul_of_nonneg_left hibp (by positivity)
        _ ≤ C_tot := by
            dsimp only [C_tot]
            gcongr
    have hdiv := (le_div_iff₀ h1v_pos).mpr hmul
    rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + |v|) N,
      ← Real.rpow_neg (by linarith [abs_nonneg v])] at hdiv
    exact hdiv
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have ha0 : ∀ ρ : ℝ, a_fn ρ = 0 := fun ρ =>
      apply_eq_zero_of_not_mem_tsupport (by rw [hne]; simp)
    refine ⟨1, one_pos, fun r _ => ?_⟩
    have hf0 : (fun ρ : ℝ => a_fn ρ * b (r * ρ)) = fun _ => 0 := by ext ρ; simp [ha0]
    rw [hf0]
    refine ⟨contDiff_const, HasCompactSupport.zero, fun v => ?_⟩
    simp only [ha0, zero_mul, integral_zero, norm_zero]
    positivity

private lemma single_radial_profile_le_L4
    (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d)
    (p : ℝ) (hp1 : 1 < p)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (γ : ℝ → ℂ) (hγ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) γ)
    (hγ_cpt : HasCompactSupport γ) (hγ_supp : tsupport γ ⊆ Ioi (0 : ℝ))
    (q : ℝ≥0∞) (hq : ENNReal.ofReal p ≤ q) :
    ∃ C_prof : ℝ, 0 < C_prof ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        let μ_w : Measure ℝ :=
          volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
        (⨆ s ∈ Ioi (0 : ℝ),
          eLorentzNorm
            (invFourierTransform (fun ζ : Space d =>
              (((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖)))
            p q volume) ≤
        ENNReal.ofReal C_prof *
          (⨆ t ∈ Ioi (0 : ℝ),
            eLorentzNorm
              (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
              p q μ_w) := by
  have hp : 0 < p := by linarith
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  obtain ⟨b_pos, b_neg, hb_pos_sm, hb_neg_sm, hsig_eq, hsig_deriv, _⟩ := hSig
  let N : ℕ := d + 2
  let a_hi : ℝ → ℂ := fun ρ => ((ρ ^ (2 * sDecay d) : ℝ) : ℂ) * γ ρ
  have ha_hi_sm : ContDiff ℝ (∞ : WithTop ℕ∞) a_hi := by
    rw [contDiff_iff_contDiffAt]; intro ρ
    by_cases hρ : ρ ≠ 0
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (contDiffAt_id.rpow_const_of_ne hρ)).mul
        hγ_smooth.contDiffAt
    · push_neg at hρ; subst hρ
      have h0 : (0 : ℝ) ∉ tsupport γ := fun h => lt_irrefl (0 : ℝ) (hγ_supp h)
      have hev : a_hi =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport γ).isOpen_compl.mem_nhds h0] with u hu
        simp [a_hi, apply_eq_zero_of_not_mem_tsupport hu]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have ha_hi_supp : tsupport a_hi ⊆ Ioi (0 : ℝ) :=
    (closure_minimal (fun ρ hne => subset_tsupport γ fun h0 => (Function.mem_support.mp hne) (by simp [a_hi, h0]))
      (isClosed_tsupport γ)).trans hγ_supp
  have ha_hi_cpt : HasCompactSupport a_hi :=
    hγ_cpt.of_isClosed_subset (isClosed_tsupport a_hi)
      (closure_minimal (fun ρ hne => subset_tsupport γ fun h0 => (Function.mem_support.mp hne) (by simp [a_hi, h0]))
        (isClosed_tsupport γ))
  let a_lo : ℝ → ℂ := fun ρ => ((ρ ^ (sDecay d + ((d : ℝ) - 1)) : ℝ) : ℂ) * γ ρ
  have ha_lo_sm : ContDiff ℝ (∞ : WithTop ℕ∞) a_lo := by
    rw [contDiff_iff_contDiffAt]; intro ρ
    by_cases hρ : ρ ≠ 0
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (contDiffAt_id.rpow_const_of_ne hρ)).mul
        hγ_smooth.contDiffAt
    · push_neg at hρ; subst hρ
      have h0 : (0 : ℝ) ∉ tsupport γ := fun h => lt_irrefl (0 : ℝ) (hγ_supp h)
      have hev : a_lo =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport γ).isOpen_compl.mem_nhds h0] with u hu
        simp [a_lo, apply_eq_zero_of_not_mem_tsupport hu]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have ha_lo_cpt : HasCompactSupport a_lo :=
    hγ_cpt.of_isClosed_subset (isClosed_tsupport a_lo)
      (closure_minimal (fun ρ hne => subset_tsupport γ fun h0 => (Function.mem_support.mp hne) (by simp [a_lo, h0]))
        (isClosed_tsupport γ))
  obtain ⟨C_bp, hC_bp_pos, h_bp⟩ := uniform_ibp_b_dilation N hb_pos_sm
    (fun j => let ⟨C, hC, h⟩ := hsig_deriv j; ⟨C, hC, fun v hv => (h v hv).1⟩)
    ha_hi_sm ha_hi_cpt ha_hi_supp
  obtain ⟨C_bn, hC_bn_pos, h_bn⟩ := uniform_ibp_b_dilation N hb_neg_sm
    (fun j => let ⟨C, hC, h⟩ := hsig_deriv j; ⟨C, hC, fun v hv => (h v hv).2⟩)
    ha_hi_sm ha_hi_cpt ha_hi_supp
  -- Decay for `a_lo` (used on `‖x‖ ≤ 1`)
  let a_lo_S : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D a_lo ha_lo_sm ha_lo_cpt
  obtain ⟨C_lo0, hC_lo0⟩ := (𝓕⁻ a_lo_S).decay' 0 0
  obtain ⟨C_loN, hC_loN⟩ := (𝓕⁻ a_lo_S).decay' N 0
  let C_lo_raw : ℝ := (2 : ℝ) ^ N * (max C_lo0 0 + max C_loN 0 + 1)
  have hC_lo_bound : ∀ v : ℝ, ‖∫ ρ : ℝ, a_lo ρ * ePhase (v * ρ)‖ ≤ C_lo_raw * (1 + |v|) ^ (-(N : ℝ)) := by
    intro v
    change ‖∫ ρ : ℝ, a_lo_S ρ * ePhase (v * ρ)‖ ≤ _
    rw [← fourierInv_1D_eq a_lo_S v]
    have h0 : ‖(𝓕⁻ a_lo_S) v‖ ≤ max C_lo0 0 := by
      have := hC_lo0 v; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hN : |v| ^ N * ‖(𝓕⁻ a_lo_S) v‖ ≤ max C_loN 0 := by
      have := hC_loN v; simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hpow_le : (1 + |v|) ^ N ≤ (2 : ℝ) ^ N * (1 + |v| ^ N) := by
      have h1 : 1 + |v| ≤ 2 * max 1 |v| := by
        calc 1 + |v| ≤ max 1 |v| + max 1 |v| := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max 1 |v| := (two_mul _).symm
      calc (1 + |v|) ^ N ≤ (2 * max 1 |v|) ^ N := pow_le_pow_left₀ (by linarith [abs_nonneg v]) h1 N
        _ = (2 : ℝ) ^ N * (max 1 |v|) ^ N := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ N * (1 + |v| ^ N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (1 : ℝ) |v| with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg v) N]
    have h1v_pos : 0 < (1 + |v|) ^ N := by positivity
    have hmul : ‖(𝓕⁻ a_lo_S) v‖ * (1 + |v|) ^ N ≤ C_lo_raw := by
      rw [mul_comm]
      calc (1 + |v|) ^ N * ‖(𝓕⁻ a_lo_S) v‖
          ≤ ((2 : ℝ) ^ N * (1 + |v| ^ N)) * ‖(𝓕⁻ a_lo_S) v‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ N * (‖(𝓕⁻ a_lo_S) v‖ + |v| ^ N * ‖(𝓕⁻ a_lo_S) v‖) := by ring
        _ ≤ C_lo_raw := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdiv := (le_div_iff₀ h1v_pos).mpr hmul
    rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + |v|) N,
      ← Real.rpow_neg (by linarith [abs_nonneg v])] at hdiv
    exact hdiv
  let ω_sph : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
  have hω_fin : (volume : Measure (Space d)).toSphere univ ≠ ⊤ := (measure_lt_top _ _).ne
  let C_ker : ℝ := max (ω_sph * C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N)
    ((2 : ℝ) ^ sDecay d * (C_bp + C_bn)) + 1
  have hC_ker_pos : 0 < C_ker := by
    have : 0 ≤ max (ω_sph * C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N)
      ((2 : ℝ) ^ sDecay d * (C_bp + C_bn)) :=
      le_trans (by positivity) (le_max_right _ _)
    dsimp only [C_ker]; linarith
  obtain ⟨A_sch, B_sch, hA_nn, hB_nn, hA_le, hB_le⟩ := radialHankelKernel_schur_bounds d hd
  let Kp : ℝ := 2 * ((1 - (2 : ℝ) ^ (1 - p))⁻¹) ^ (1 / p)
  have hKp_pos : 0 < Kp := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (1 - p))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    positivity
  let C_prof : ℝ := max 1 (Kp * (C_ker * A_sch) ^ (1 - 1 / p) * (C_ker * B_sch) ^ (1 / p))
  refine ⟨C_prof, lt_of_lt_of_le one_pos (le_max_left _ _), fun m₀ hm₀_meas hm₀_bdd => ?_⟩
  obtain ⟨M_raw, hM_raw⟩ := hm₀_bdd
  let M₀ : ℝ := max M_raw 0
  have hm₀_le : ∀ r : ℝ, ‖m₀ r‖ ≤ M₀ := fun r => (hM_raw r).trans (le_max_left _ _)
  let μ_w : Measure ℝ :=
    volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
  haveI : SigmaFinite μ_w := sigmaFinite_withDensity_of_continuous le_rfl
    ((continuous_const.add continuous_abs).rpow_const fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u])))
  refine iSup₂_le fun s (hs : 0 < s) => ?_
  let F : Space d → ℂ := invFourierTransform (fun ζ =>
    (((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖))
  let G_u : ℝ → ℂ := fun u => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ s u
  have hG_meas : Measurable G_u := by
    have h1 : Continuous (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add continuous_abs).rpow_const
          fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u])))
    let hφ_S : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D φ hφ_smooth hφ_cpt
    have hH_int : Integrable (fun ρ : ℝ => φ ρ * m₀ (s * ρ)) volume := by
      refine ((hφ_S.integrable (μ := volume)).norm.mul_const M₀).mono'
        (hφ_smooth.continuous.aestronglyMeasurable.mul
          (hm₀_meas.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable)
        (Eventually.of_forall fun ρ => ?_)
      change ‖φ ρ * m₀ (s * ρ)‖ ≤ ‖φ ρ‖ * M₀
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
    have hkappa_cont : Continuous (kappa1D φ m₀ s) := by
      have heq : kappa1D φ m₀ s = fun u => ∫ ρ : ℝ, (φ ρ * m₀ (s * ρ)) * ePhase (u * ρ) := by
        ext u; unfold kappa1D
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_
        simp [apply_eq_zero_of_not_mem_tsupport fun hm => hρ (hφ_supp hm)]
      rw [heq]
      refine MeasureTheory.continuous_of_dominated (bound := fun ρ => ‖φ ρ * m₀ (s * ρ)‖) ?_ ?_ hH_int.norm ?_
      · intro u
        exact hH_int.aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · intro u
        exact Eventually.of_forall fun ρ => by rw [norm_mul, norm_ePhase, mul_one]
      · exact Eventually.of_forall fun ρ =>
          continuous_const.mul (continuous_ePhase.comp (continuous_id.mul continuous_const))
    exact (h1.mul hkappa_cont).measurable
  -- Pointwise Schur bound for `F x`
  have hψ_prof : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => ((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ) ∧
      HasCompactSupport (fun ρ : ℝ => ((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ) ∧
      tsupport (fun ρ : ℝ => ((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ) ⊆ Ioi (0 : ℝ) := by
    have hsm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ρ : ℝ => ((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ) := by
      rw [contDiff_iff_contDiffAt]; intro ρ
      by_cases hρ : ρ ≠ 0
      · exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (contDiffAt_id.rpow_const_of_ne hρ)).mul
          hγ_smooth.contDiffAt).mul hφ_smooth.contDiffAt
      · push_neg at hρ; subst hρ
        have h0 : (0 : ℝ) ∉ tsupport γ := fun h => lt_irrefl (0 : ℝ) (hγ_supp h)
        have hev : (fun ρ : ℝ => ((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport γ).isOpen_compl.mem_nhds h0] with u hu
          simp [apply_eq_zero_of_not_mem_tsupport hu]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hsupp : tsupport (fun ρ : ℝ => ((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ) ⊆ tsupport γ :=
      closure_minimal (fun ρ hne => subset_tsupport γ fun h0 => (Function.mem_support.mp hne) (by simp [h0]))
        (isClosed_tsupport γ)
    exact ⟨hsm, hγ_cpt.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hγ_supp⟩
  have hrad := radial_profile_contDiff_cpt (d := d) hψ_prof.1 hψ_prof.2.1 hψ_prof.2.2
  let ΨS : 𝓢(Space d, ℂ) := compactSupportToSchwartz _ hrad.1 hrad.2
  have hF_int : ∀ x : Space d,
      Integrable (fun ζ : Space d =>
        (((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖) * ePhase (inner ℝ x ζ)) volume := by
    intro x
    refine ((ΨS.integrable (μ := volume)).norm.mul_const M₀).mono' ?_ (Eventually.of_forall fun ζ => ?_)
    · exact ((ΨS.continuous.aestronglyMeasurable.mul
        (hm₀_meas.comp (continuous_const.mul continuous_norm).measurable).aestronglyMeasurable).mul
        (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
    · change ‖(((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖) * ePhase (inner ℝ x ζ)‖ ≤
        ‖((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖‖ * M₀
      rw [norm_mul, norm_mul, norm_ePhase, mul_one]
      exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
  have hkappa_bdd : ∃ Mk : ℝ, ∀ u : ℝ, ‖kappa1D φ m₀ s u‖ ≤ Mk := by
    let φS : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D φ hφ_smooth hφ_cpt
    refine ⟨(∫ ρ : ℝ, ‖φ ρ‖) * M₀, fun u => ?_⟩
    unfold kappa1D
    calc ‖∫ ρ in Ioi (0 : ℝ), φ ρ * m₀ (s * ρ) * ePhase (u * ρ)‖
        ≤ ∫ ρ in Ioi (0 : ℝ), ‖φ ρ * m₀ (s * ρ) * ePhase (u * ρ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ρ in Ioi (0 : ℝ), ‖φ ρ‖ * M₀ := by
          refine MeasureTheory.integral_mono_ae ?_ ((φS.integrable (μ := volume)).norm.mul_const M₀).integrableOn
            (Eventually.of_forall fun ρ => ?_)
          · refine (((φS.integrable (μ := volume)).norm.mul_const M₀).mono' ?_ (Eventually.of_forall fun ρ => ?_)).integrableOn.norm
            · exact ((hφ_smooth.continuous.aestronglyMeasurable.mul
                (hm₀_meas.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable).mul
                (continuous_ePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
            · change ‖φ ρ * m₀ (s * ρ) * ePhase (u * ρ)‖ ≤ ‖φ ρ‖ * M₀
              rw [norm_mul, norm_mul, norm_ePhase, mul_one]
              exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
          · change ‖φ ρ * m₀ (s * ρ) * ePhase (u * ρ)‖ ≤ ‖φ ρ‖ * M₀
            rw [norm_mul, norm_mul, norm_ePhase, mul_one]
            exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
      _ ≤ ∫ ρ : ℝ, ‖φ ρ‖ * M₀ :=
          MeasureTheory.setIntegral_le_integral ((φS.integrable (μ := volume)).norm.mul_const M₀)
            (Eventually.of_forall fun _ => by positivity)
      _ = (∫ ρ : ℝ, ‖φ ρ‖) * M₀ := MeasureTheory.integral_mul_const _ _
  have hGF : ∀ x : Space d,
      ENNReal.ofReal ‖F x‖ ≤
        ∫⁻ u : ℝ, (ENNReal.ofReal C_ker * radialHankelKernel d x u) * ENNReal.ofReal ‖G_u u‖ ∂μ_w := by
    intro x
    have hint_ker : Integrable (fun u : ℝ =>
        ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) * ‖kappa1D φ m₀ s u‖) volume := by
      obtain ⟨Mk, hMk⟩ := hkappa_bdd
      have hN1 : (1 : ℝ) < (N : ℝ) := by simp only [N]; exact_mod_cast (by omega : 1 < d + 2)
      have hint1 : Integrable (fun u : ℝ => (1 + |u + ‖x‖|) ^ (-(N : ℝ))) volume := by
        have hcont : Continuous (fun u : ℝ => (1 + |u + ‖x‖|) ^ (-(N : ℝ))) :=
          (continuous_const.add (continuous_abs.comp (continuous_id.add continuous_const))).rpow_const
            fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u + ‖x‖|; linarith [abs_nonneg (u + ‖x‖)]))
        refine ⟨hcont.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => by positivity)]
        rw [MeasureTheory.lintegral_add_right_eq_self (fun v : ℝ => ENNReal.ofReal ((1 + |v|) ^ (-(N : ℝ)))) ‖x‖]
        exact lt_of_le_of_lt (lintegral_one_add_abs_rpow_neg_le hN1) ENNReal.ofReal_lt_top
      have hint2 : Integrable (fun u : ℝ => (1 + |u - ‖x‖|) ^ (-(N : ℝ))) volume := by
        have hcont : Continuous (fun u : ℝ => (1 + |u - ‖x‖|) ^ (-(N : ℝ))) :=
          (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const))).rpow_const
            fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u - ‖x‖|; linarith [abs_nonneg (u - ‖x‖)]))
        refine ⟨hcont.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => by positivity)]
        rw [MeasureTheory.lintegral_sub_right_eq_self (fun v : ℝ => ENNReal.ofReal ((1 + |v|) ^ (-(N : ℝ)))) ‖x‖]
        exact lt_of_le_of_lt (lintegral_one_add_abs_rpow_neg_le hN1) ENNReal.ofReal_lt_top
      refine ((hint1.add hint2).mul_const (max Mk 0)).mono' ?_ (Eventually.of_forall fun u => ?_)
      · have hcont : Continuous (fun u : ℝ => (1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) :=
          ((continuous_const.add (continuous_abs.comp (continuous_id.add continuous_const))).rpow_const
            fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u + ‖x‖|; linarith [abs_nonneg (u + ‖x‖)]))).add
          ((continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const))).rpow_const
            fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u - ‖x‖|; linarith [abs_nonneg (u - ‖x‖)])))
        exact hcont.aestronglyMeasurable.mul
          (by
            have hkn : Measurable (fun u : ℝ => ‖kappa1D φ m₀ s u‖) := by
              have heq : (fun u : ℝ => ‖kappa1D φ m₀ s u‖) =
                  fun u => (1 + |u|) ^ sDecay d * ‖G_u u‖ := by
                ext u
                simp only [G_u, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |u|) ^ (-sDecay d))]
                have h1u : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
                rw [← mul_assoc, ← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero, one_mul]
              rw [heq]
              exact ((continuous_const.add continuous_abs).rpow_const
                fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u]))).measurable.mul hG_meas.norm
            exact hkn.aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((hMk u).trans (le_max_left _ _)) (by positivity)
    -- Helper: convert `∫ u, (1+‖x‖)^{-s} ((1+|u+‖x‖|)^{-N} + (1+|u-‖x‖|)^{-N}) * ‖kappa1D u‖` to `μ_w` lintegral
    have hconv_muw : ∀ (c : ℝ), 0 ≤ c → c ≤ C_ker →
        ENNReal.ofReal (c * (1 + ‖x‖) ^ (-sDecay d) *
          ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
            ‖kappa1D φ m₀ s u‖) ≤
          ∫⁻ u : ℝ, (ENNReal.ofReal C_ker * radialHankelKernel d x u) * ENNReal.ofReal ‖G_u u‖ ∂μ_w := by
      intro c hc0 hc_le
      have hmeas_w : Measurable (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1))) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.add continuous_abs).rpow_const
            fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u]))).measurable
      have hmeas_rhs : Measurable (fun u : ℝ =>
          (ENNReal.ofReal C_ker * radialHankelKernel d x u) * ENNReal.ofReal ‖G_u u‖) := by
        have hm_k : Measurable (fun u : ℝ => radialHankelKernel d x u) := by
          unfold radialHankelKernel
          exact ENNReal.continuous_ofReal.measurable.comp
            ((measurable_const.mul ((measurable_const.add continuous_abs.measurable).pow_const (-sDecay d))).mul
              (((measurable_const.add (continuous_abs.measurable.comp (measurable_id.add measurable_const))).pow_const (-((d + 2 : ℕ) : ℝ))).add
               ((measurable_const.add (continuous_abs.measurable.comp (measurable_id.sub measurable_const))).pow_const (-((d + 2 : ℕ) : ℝ)))))
        exact (measurable_const.mul hm_k).mul (ENNReal.continuous_ofReal.measurable.comp hG_meas.norm)
      rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_w hmeas_rhs]
      rw [← MeasureTheory.integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint_ker.const_mul _) (Eventually.of_forall fun u => by positivity)]
      refine lintegral_mono fun u => ?_
      simp only [Pi.mul_apply]
      have h1u : 0 < 1 + |u| := by linarith [abs_nonneg u]
      have h2s : (d : ℝ) - 1 = 2 * sDecay d := by unfold sDecay; ring
      have hGnorm : ‖G_u u‖ = (1 + |u|) ^ (-sDecay d) * ‖kappa1D φ m₀ s u‖ := by
        simp only [G_u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |u|) ^ (-sDecay d))]
      have hpow_u : (1 + |u|) ^ ((d : ℝ) - 1) * ((1 + |u|) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d)) = 1 := by
        rw [← Real.rpow_add h1u, ← Real.rpow_add h1u, h2s]
        have : 2 * sDecay d + (-sDecay d + -sDecay d) = 0 := by ring
        rw [this, Real.rpow_zero]
      unfold radialHankelKernel
      rw [hGnorm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (1 + |u|) ^ ((d : ℝ) - 1) *
          (C_ker * ((1 + ‖x‖) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d) *
            ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) *
            ((1 + |u|) ^ (-sDecay d) * ‖kappa1D φ m₀ s u‖)) =
          C_ker * (1 + ‖x‖) ^ (-sDecay d) *
            (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
              ‖kappa1D φ m₀ s u‖) := by
        calc (1 + |u|) ^ ((d : ℝ) - 1) *
              (C_ker * ((1 + ‖x‖) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) *
                ((1 + |u|) ^ (-sDecay d) * ‖kappa1D φ m₀ s u‖))
            = ((1 + |u|) ^ ((d : ℝ) - 1) * ((1 + |u|) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d))) *
                (C_ker * (1 + ‖x‖) ^ (-sDecay d) *
                  (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                    ‖kappa1D φ m₀ s u‖)) := by ring
          _ = _ := by rw [hpow_u, one_mul]
      rw [heq]
      gcongr
    by_cases hx1 : ‖x‖ ≤ 1
    · -- Small `‖x‖ ≤ 1`: polar integral + Fubini + `integral_mul_ePhase_eq_conv_kappa1D`
      have hF_pol : F x = ∫ θ : Metric.sphere (0 : Space d) 1,
          (∫ ρ in Ioi (0 : ℝ), a_lo ρ * φ ρ * m₀ (s * ρ) * ePhase (inner ℝ x (θ : Space d) * ρ))
            ∂(volume : Measure (Space d)).toSphere := by
        change ∫ ζ : Space d,
          (((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖) * ePhase (inner ℝ x ζ) = _
        rw [polar_integral_eq hd (hF_int x)]
        have hstep : ∫ r in Ioi (0 : ℝ), (r ^ (d - 1)) •
            (∫ θ : Metric.sphere (0 : Space d) 1,
              (((‖r • (θ : Space d)‖ ^ sDecay d : ℝ) : ℂ) * γ ‖r • (θ : Space d)‖ *
                φ ‖r • (θ : Space d)‖) * m₀ (s * ‖r • (θ : Space d)‖) *
                ePhase (inner ℝ x (r • (θ : Space d))) ∂(volume : Measure (Space d)).toSphere) =
            ∫ r in Ioi (0 : ℝ), ∫ θ : Metric.sphere (0 : Space d) 1,
              a_lo r * φ r * m₀ (s * r) * ePhase (inner ℝ x (θ : Space d) * r)
                ∂(volume : Measure (Space d)).toSphere := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hr0 : 0 < r := hr
          rw [← integral_smul]
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          dsimp only
          have hnorm : ‖r • (θ : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have hrpow : r ^ (d - 1) * r ^ sDecay d = r ^ (sDecay d + ((d : ℝ) - 1)) := by
            rw [← Real.rpow_natCast r (d - 1), hcast, ← Real.rpow_add hr0, add_comm]
          rw [hnorm, inner_smul_right, Complex.real_smul]
          dsimp only [a_lo]
          calc ((r ^ (d - 1) : ℝ) : ℂ) *
                ((((r ^ sDecay d : ℝ) : ℂ) * γ r * φ r) * m₀ (s * r) * ePhase (r * inner ℝ x (θ : Space d)))
              = (((r ^ (d - 1) * r ^ sDecay d : ℝ) : ℂ) * γ r) * φ r * m₀ (s * r) *
                  ePhase (inner ℝ x (θ : Space d) * r) := by
                push_cast; ring_nf
            _ = _ := by rw [hrpow]
        rw [hstep]
        -- Swap `r ∈ Ioi 0` and `θ ∈ S^{d-1}`
        have hprod_int : Integrable (Function.uncurry fun (r : ℝ) (θ : Metric.sphere (0 : Space d) 1) =>
            a_lo r * φ r * m₀ (s * r) * ePhase (inner ℝ x (θ : Space d) * r))
            (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space d)).toSphere) := by
          have ha_lo_int : Integrable a_lo volume := a_lo_S.integrable (μ := volume)
          obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuousOn hφ_smooth.continuous.norm.continuousOn
          have hφ_le : ∀ r : ℝ, ‖φ r‖ ≤ max Mφ 0 := fun r => by
            by_cases hr : r ∈ tsupport φ
            · have := hMφ r hr; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
              exact this.trans (le_max_left _ _)
            · rw [apply_eq_zero_of_not_mem_tsupport hr, norm_zero]; exact le_max_right _ _
          have hbound : Integrable (fun p : ℝ × Metric.sphere (0 : Space d) 1 =>
              ‖a_lo p.1‖ * (max Mφ 0 * M₀))
              (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space d)).toSphere) := by
            have h1 : Integrable (fun r : ℝ => ‖a_lo r‖ * (max Mφ 0 * M₀))
                ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
              (ha_lo_int.norm.mul_const _).integrableOn
            have h2 : Integrable (fun _ : Metric.sphere (0 : Space d) 1 => (1 : ℝ))
                (volume : Measure (Space d)).toSphere := integrable_const 1
            simpa using h1.mul_prod h2
          refine hbound.mono' ?_ (Eventually.of_forall fun p => ?_)
          · exact ((((ha_lo_sm.continuous.comp continuous_fst).aestronglyMeasurable.mul
              (hφ_smooth.continuous.comp continuous_fst).aestronglyMeasurable).mul
              (hm₀_meas.comp ((continuous_const.mul continuous_fst).measurable)).aestronglyMeasurable).mul
              (continuous_ePhase.comp
                ((continuous_const.inner (continuous_subtypeVal.comp continuous_snd)).mul continuous_fst)).aestronglyMeasurable)
          · simp only [Function.uncurry, norm_mul, norm_ePhase, mul_one]
            calc ‖a_lo p.1‖ * ‖φ p.1‖ * ‖m₀ (s * p.1)‖
                ≤ ‖a_lo p.1‖ * (max Mφ 0) * M₀ := by gcongr; exact hφ_le p.1; exact hm₀_le _
              _ = ‖a_lo p.1‖ * (max Mφ 0 * M₀) := by ring
        exact MeasureTheory.integral_integral_swap hprod_int
      have hFx_le : ‖F x‖ ≤ (ω_sph * C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
          ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
            ‖kappa1D φ m₀ s u‖ := by
        rw [hF_pol]
        have hinner_le : ∀ θ : Metric.sphere (0 : Space d) 1,
            ‖∫ ρ in Ioi (0 : ℝ), a_lo ρ * φ ρ * m₀ (s * ρ) * ePhase (inner ℝ x (θ : Space d) * ρ)‖ ≤
              (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                  ‖kappa1D φ m₀ s u‖ := by
          intro θ
          rw [integral_mul_ePhase_eq_conv_kappa1D ha_lo_sm ha_lo_cpt hφ_smooth hφ_cpt hφ_supp
            hm₀_meas hm₀_le s (inner ℝ x (θ : Space d))]
          have hix : |inner ℝ x (θ : Space d)| ≤ 1 := by
            calc |inner ℝ x (θ : Space d)| ≤ ‖x‖ * ‖(θ : Space d)‖ := abs_real_inner_le_norm _ _
              _ = ‖x‖ := by rw [norm_eq_of_mem_sphere θ, mul_one]
              _ ≤ 1 := hx1
          have h1x : 1 ≤ (2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
            have h1xp : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
            have h1 : (1 + ‖x‖) ^ sDecay d ≤ (2 : ℝ) ^ sDecay d :=
              Real.rpow_le_rpow h1xp.le (by linarith) hs_pos.le
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1xp.le (-sDecay d))
            rw [← Real.rpow_add h1xp, add_neg_cancel, Real.rpow_zero] at h2
            exact h2
          have hpt : ∀ u : ℝ,
              ‖(∫ ρ : ℝ, a_lo ρ * ePhase ((inner ℝ x (θ : Space d) - u) * ρ)) * kappa1D φ m₀ s u‖ ≤
                (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                  (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                    ‖kappa1D φ m₀ s u‖) := by
            intro u
            rw [norm_mul]
            have hdist : 1 + |u - ‖x‖| ≤ 3 * (1 + |inner ℝ x (θ : Space d) - u|) := by
              have h1 : |u - ‖x‖| ≤ |u| + ‖x‖ := by simpa [abs_of_nonneg (norm_nonneg x)] using abs_sub u ‖x‖
              have h2 : |u| ≤ |inner ℝ x (θ : Space d) - u| + |inner ℝ x (θ : Space d)| := by
                have := abs_sub (inner ℝ x (θ : Space d)) (inner ℝ x (θ : Space d) - u)
                rw [sub_sub_cancel] at this; linarith
              linarith [abs_nonneg (inner ℝ x (θ : Space d) - u)]
            have hrp : (1 + |inner ℝ x (θ : Space d) - u|) ^ (-(N : ℝ)) ≤
                (3 : ℝ) ^ N * (1 + |u - ‖x‖|) ^ (-(N : ℝ)) := by
              have h2 := Real.rpow_le_rpow_of_nonpos
                (by linarith [abs_nonneg (u - ‖x‖)] : (0 : ℝ) < (1 + |u - ‖x‖|) / 3)
                (show (1 + |u - ‖x‖|) / 3 ≤ 1 + |inner ℝ x (θ : Space d) - u| by linarith)
                (neg_nonpos.mpr (Nat.cast_nonneg N))
              rw [Real.div_rpow (by linarith [abs_nonneg (u - ‖x‖)]) (by norm_num : (0 : ℝ) ≤ 3),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, div_inv_eq_mul,
                mul_comm] at h2
              exact h2
            calc ‖∫ ρ : ℝ, a_lo ρ * ePhase ((inner ℝ x (θ : Space d) - u) * ρ)‖ * ‖kappa1D φ m₀ s u‖
                ≤ (C_lo_raw * (1 + |inner ℝ x (θ : Space d) - u|) ^ (-(N : ℝ))) * ‖kappa1D φ m₀ s u‖ :=
                  mul_le_mul_of_nonneg_right (hC_lo_bound _) (norm_nonneg _)
              _ ≤ (C_lo_raw * ((3 : ℝ) ^ N * (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) * ‖kappa1D φ m₀ s u‖ := by
                  gcongr
              _ ≤ (C_lo_raw * ((3 : ℝ) ^ N *
                    ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))))) *
                    ‖kappa1D φ m₀ s u‖ := by
                  gcongr; linarith [Real.rpow_nonneg (by linarith [abs_nonneg (u + ‖x‖)] : (0 : ℝ) ≤ 1 + |u + ‖x‖|) (-(N : ℝ))]
              _ = 1 * (C_lo_raw * (3 : ℝ) ^ N *
                    (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                      ‖kappa1D φ m₀ s u‖)) := by ring
              _ ≤ ((2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d)) *
                    (C_lo_raw * (3 : ℝ) ^ N *
                      (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                        ‖kappa1D φ m₀ s u‖)) :=
                  mul_le_mul_of_nonneg_right h1x (by positivity)
              _ = _ := by ring
          calc ‖∫ u : ℝ, (∫ ρ : ℝ, a_lo ρ * ePhase ((inner ℝ x (θ : Space d) - u) * ρ)) * kappa1D φ m₀ s u‖
              ≤ ∫ u : ℝ, ‖(∫ ρ : ℝ, a_lo ρ * ePhase ((inner ℝ x (θ : Space d) - u) * ρ)) * kappa1D φ m₀ s u‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ u : ℝ, (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                  (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                    ‖kappa1D φ m₀ s u‖) := by
                have h_rhs := hint_ker.const_mul ((C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d))
                refine MeasureTheory.integral_mono_ae ?_ h_rhs (Eventually.of_forall hpt)
                have h1_c : Continuous (fun u : ℝ => (((1 + |u|) ^ sDecay d : ℝ) : ℂ)) :=
                  Complex.continuous_ofReal.comp
                    ((continuous_const.add continuous_abs).rpow_const
                      fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u])))
                have hkeq : kappa1D φ m₀ s = fun u => (((1 + |u|) ^ sDecay d : ℝ) : ℂ) * G_u u := by
                  ext u
                  have h1u : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
                  simp only [G_u, ← mul_assoc, ← Complex.ofReal_mul,
                    ← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
                have hmeas_lhs : AEStronglyMeasurable (fun u : ℝ =>
                    ‖(∫ ρ : ℝ, a_lo ρ * ePhase ((inner ℝ x (θ : Space d) - u) * ρ)) * kappa1D φ m₀ s u‖) volume := by
                  have hm1 : AEStronglyMeasurable (fun u : ℝ => (𝓕⁻ a_lo_S) (inner ℝ x (θ : Space d) - u)) volume :=
                    ((𝓕⁻ a_lo_S).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
                  have hm2 : AEStronglyMeasurable (kappa1D φ m₀ s) volume := by
                    rw [hkeq]; exact (h1_c.measurable.mul hG_meas).aestronglyMeasurable
                  exact (hm1.mul hm2).norm.congr (Eventually.of_forall fun u => by simp only [Pi.mul_apply]; rw [fourierInv_1D_eq]; rfl)
                exact h_rhs.mono' hmeas_lhs (Eventually.of_forall fun u => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
            _ = _ := MeasureTheory.integral_const_mul _ _
        calc ‖∫ θ : Metric.sphere (0 : Space d) 1,
              (∫ ρ in Ioi (0 : ℝ), a_lo ρ * φ ρ * m₀ (s * ρ) * ePhase (inner ℝ x (θ : Space d) * ρ))
                ∂(volume : Measure (Space d)).toSphere‖
            ≤ ∫ θ : Metric.sphere (0 : Space d) 1,
                ‖∫ ρ in Ioi (0 : ℝ), a_lo ρ * φ ρ * m₀ (s * ρ) * ePhase (inner ℝ x (θ : Space d) * ρ)‖
                  ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1,
                ((C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                  ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                    ‖kappa1D φ m₀ s u‖)
                  ∂(volume : Measure (Space d)).toSphere := by
              haveI : IsFiniteMeasure (volume : Measure (Space d)).toSphere := ⟨lt_top_iff_ne_top.mpr hω_fin⟩
              have h_rhs : Integrable (fun _ : Metric.sphere (0 : Space d) 1 =>
                  (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                    ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                      ‖kappa1D φ m₀ s u‖) (volume : Measure (Space d)).toSphere := integrable_const _
              refine MeasureTheory.integral_mono_ae ?_ h_rhs (Eventually.of_forall hinner_le)
              have hcont_θ : Continuous (fun θ : Metric.sphere (0 : Space d) 1 =>
                  ∫ ρ in Ioi (0 : ℝ), a_lo ρ * φ ρ * m₀ (s * ρ) * ePhase (inner ℝ x (θ : Space d) * ρ)) := by
                have ha_lo_int : Integrable a_lo volume := a_lo_S.integrable (μ := volume)
                obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuousOn hφ_smooth.continuous.norm.continuousOn
                have hφ_le : ∀ r : ℝ, ‖φ r‖ ≤ max Mφ 0 := fun r => by
                  by_cases hr : r ∈ tsupport φ
                  · have := hMφ r hr; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
                    exact this.trans (le_max_left _ _)
                  · rw [apply_eq_zero_of_not_mem_tsupport hr, norm_zero]; exact le_max_right _ _
                refine MeasureTheory.continuous_of_dominated
                  (bound := fun ρ : ℝ => ‖a_lo ρ‖ * (max Mφ 0 * M₀)) ?_ ?_
                  (ha_lo_int.norm.mul_const _).integrableOn ?_
                · intro θ
                  exact (((ha_lo_sm.continuous.aestronglyMeasurable.mul
                    hφ_smooth.continuous.aestronglyMeasurable).mul
                    (hm₀_meas.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable).mul
                    (continuous_ePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
                · intro θ
                  refine Eventually.of_forall fun ρ => ?_
                  rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
                  calc ‖a_lo ρ‖ * ‖φ ρ‖ * ‖m₀ (s * ρ)‖
                      ≤ ‖a_lo ρ‖ * max Mφ 0 * M₀ := by gcongr; exact hφ_le ρ; exact hm₀_le _
                    _ = ‖a_lo ρ‖ * (max Mφ 0 * M₀) := by ring
                · exact Eventually.of_forall fun ρ =>
                    continuous_const.mul (continuous_ePhase.comp
                      ((continuous_const.inner continuous_subtypeVal).mul continuous_const))
              exact h_rhs.mono' hcont_θ.norm.aestronglyMeasurable (Eventually.of_forall fun θ => by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hinner_le θ)
          _ = ω_sph * ((C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                  ‖kappa1D φ m₀ s u‖) := by
              rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def]
          _ = _ := by ring
      exact (ENNReal.ofReal_le_ofReal hFx_le).trans
        (hconv_muw _ (by positivity) (by dsimp only [C_ker]; linarith [le_max_left (ω_sph * C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) ((2 : ℝ) ^ sDecay d * (C_bp + C_bn))]))
    · -- Large `‖x‖ > 1`: `integral_space_eq_sphereMeasure` + `hSig` + `uniform_ibp_b_dilation`
      push_neg at hx1
      have hr1 : 1 ≤ ‖x‖ := hx1.le
      have hr0 : 0 < ‖x‖ := lt_trans zero_lt_one hx1
      have hnegx_ne : (-x : Space d) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp hr0)
      obtain ⟨hfp_sm, hfp_cpt, hfp_ibp⟩ := h_bp ‖x‖ hr1
      obtain ⟨hfn_sm, hfn_cpt, hfn_ibp⟩ := h_bn ‖x‖ hr1
      let fp : ℝ → ℂ := fun ρ => a_hi ρ * b_pos (‖x‖ * ρ)
      let fn : ℝ → ℂ := fun ρ => a_hi ρ * b_neg (‖x‖ * ρ)
      have hF_split : F x = (((‖x‖ ^ (-sDecay d) : ℝ) : ℂ)) *
          ((∫ ρ in Ioi (0 : ℝ), fp ρ * φ ρ * m₀ (s * ρ) * ePhase (‖x‖ * ρ)) +
           (∫ ρ in Ioi (0 : ℝ), fn ρ * φ ρ * m₀ (s * ρ) * ePhase ((-‖x‖) * ρ))) := by
        change ∫ ζ : Space d,
          (((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖) * ePhase (inner ℝ x ζ) = _
        rw [integral_space_eq_sphereMeasure hd (hF_int x)]
        have hstep : ∀ ρ ∈ Ioi (0 : ℝ),
            (∫ z : Space d,
              (((‖z‖ ^ sDecay d : ℝ) : ℂ) * γ ‖z‖ * φ ‖z‖) * m₀ (s * ‖z‖) * ePhase (inner ℝ x z)
                ∂(sphereMeasure d ρ)) =
            (((‖x‖ ^ (-sDecay d) : ℝ) : ℂ)) *
              (fp ρ * φ ρ * m₀ (s * ρ) * ePhase (‖x‖ * ρ) +
               fn ρ * φ ρ * m₀ (s * ρ) * ePhase ((-‖x‖) * ρ)) := by
          intro ρ hρ
          have hρ0 : 0 < ρ := hρ
          have hsph_eq : ∫ z : Space d,
              (((‖z‖ ^ sDecay d : ℝ) : ℂ) * γ ‖z‖ * φ ‖z‖) * m₀ (s * ‖z‖) * ePhase (inner ℝ x z)
                ∂(sphereMeasure d ρ) =
              (((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ * m₀ (s * ρ)) *
                ∫ z : Space d, ePhase (-inner ℝ z (-x)) ∂(sphereMeasure d ρ) := by
            have hcongr : ∫ z : Space d,
                (((‖z‖ ^ sDecay d : ℝ) : ℂ) * γ ‖z‖ * φ ‖z‖) * m₀ (s * ‖z‖) * ePhase (inner ℝ x z)
                  ∂(sphereMeasure d ρ) =
                ∫ z : Space d,
                  (((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ * m₀ (s * ρ)) * ePhase (-inner ℝ z (-x))
                  ∂(sphereMeasure d ρ) := by
              unfold sphereMeasure
              rw [integral_smul_measure, integral_smul_measure]
              congr 1
              have hemb : MeasurableEmbedding (fun u : Metric.sphere (0 : Space d) 1 => ρ • (u : Space d)) :=
                ((Homeomorph.smul (Units.mk0 ρ hρ0.ne')).measurableEmbedding).comp
                  (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet)
              rw [hemb.integral_map, hemb.integral_map]
              refine integral_congr_ae (Eventually.of_forall fun u => ?_)
              dsimp only
              have hnu : ‖ρ • (u : Space d)‖ = ρ := by
                rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere u, mul_one]
              rw [hnu, inner_neg_right, neg_neg, real_inner_comm]
            rw [hcongr, integral_const_mul]
          rw [hsph_eq, hsig_eq ρ hρ0 (-x) hnegx_ne, norm_neg]
          have hpow1 : ρ ^ sDecay d * (ρ / ‖x‖) ^ sDecay d = ‖x‖ ^ (-sDecay d) * ρ ^ (2 * sDecay d) := by
            rw [Real.div_rpow hρ0.le hr0.le, Real.rpow_neg hr0.le, div_eq_mul_inv,
              show 2 * sDecay d = sDecay d + sDecay d by ring, Real.rpow_add hρ0]
            ring
          dsimp only [fp, fn, a_hi]
          have hmul_comm : ρ * ‖x‖ = ‖x‖ * ρ := mul_comm _ _
          have hneg_comm : -(‖x‖ * ρ) = (-‖x‖) * ρ := by ring
          rw [hmul_comm, hneg_comm]
          calc (((ρ ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ * m₀ (s * ρ)) *
                ((((ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
                  (ePhase (‖x‖ * ρ) * b_pos (‖x‖ * ρ) + ePhase ((-‖x‖) * ρ) * b_neg (‖x‖ * ρ)))
              = (((ρ ^ sDecay d * (ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ) * γ ρ * φ ρ * m₀ (s * ρ)) *
                  (ePhase (‖x‖ * ρ) * b_pos (‖x‖ * ρ) + ePhase ((-‖x‖) * ρ) * b_neg (‖x‖ * ρ)) := by
                push_cast; ring
            _ = (((‖x‖ ^ (-sDecay d) * ρ ^ (2 * sDecay d) : ℝ) : ℂ) * γ ρ * φ ρ * m₀ (s * ρ)) *
                  (ePhase (‖x‖ * ρ) * b_pos (‖x‖ * ρ) + ePhase ((-‖x‖) * ρ) * b_neg (‖x‖ * ρ)) := by
                rw [hpow1]
            _ = _ := by push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hstep, integral_const_mul]
        congr 1
        have hint_fn : ∀ (g_f : ℝ → ℂ), ContDiff ℝ (∞ : WithTop ℕ∞) g_f → HasCompactSupport g_f →
            ∀ v : ℝ, IntegrableOn (fun ρ : ℝ => g_f ρ * φ ρ * m₀ (s * ρ) * ePhase (v * ρ)) (Ioi (0 : ℝ)) volume := by
          intro g_f hg_sm hg_cpt v
          let gS : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D g_f hg_sm hg_cpt
          obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuousOn hφ_smooth.continuous.norm.continuousOn
          have hφ_le : ∀ r : ℝ, ‖φ r‖ ≤ max Mφ 0 := fun r => by
            by_cases hr : r ∈ tsupport φ
            · have := hMφ r hr; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
              exact this.trans (le_max_left _ _)
            · rw [apply_eq_zero_of_not_mem_tsupport hr, norm_zero]; exact le_max_right _ _
          refine ((gS.integrable (μ := volume)).norm.mul_const (max Mφ 0 * M₀)).integrableOn.mono' ?_
            (Eventually.of_forall fun ρ => ?_)
          · exact (((hg_sm.continuous.aestronglyMeasurable.mul
              hφ_smooth.continuous.aestronglyMeasurable).mul
              (hm₀_meas.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable).mul
              (continuous_ePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          · rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
            calc ‖g_f ρ‖ * ‖φ ρ‖ * ‖m₀ (s * ρ)‖ ≤ ‖g_f ρ‖ * max Mφ 0 * M₀ := by gcongr; exact hφ_le ρ; exact hm₀_le _
              _ = ‖g_f ρ‖ * (max Mφ 0 * M₀) := by ring
        exact integral_add (hint_fn fp hfp_sm hfp_cpt ‖x‖) (hint_fn fn hfn_sm hfn_cpt (-‖x‖))
      have hterm_le : ∀ (g_f : ℝ → ℂ) (Cg : ℝ) (sgn : ℝ),
          ContDiff ℝ (∞ : WithTop ℕ∞) g_f → HasCompactSupport g_f → 0 < Cg →
          (∀ v : ℝ, ‖∫ ρ : ℝ, g_f ρ * ePhase (v * ρ)‖ ≤ Cg * (1 + |v|) ^ (-(N : ℝ))) →
          (sgn = ‖x‖ ∨ sgn = -‖x‖) →
          ‖∫ ρ in Ioi (0 : ℝ), g_f ρ * φ ρ * m₀ (s * ρ) * ePhase (sgn * ρ)‖ ≤
            Cg * ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
              ‖kappa1D φ m₀ s u‖ := by
        intro g_f Cg sgn hg_sm hg_cpt hCg_pos hg_ibp hsgn
        rw [integral_mul_ePhase_eq_conv_kappa1D hg_sm hg_cpt hφ_smooth hφ_cpt hφ_supp hm₀_meas hm₀_le s sgn]
        have hpt : ∀ u : ℝ,
            ‖(∫ ρ : ℝ, g_f ρ * ePhase ((sgn - u) * ρ)) * kappa1D φ m₀ s u‖ ≤
              Cg * (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) * ‖kappa1D φ m₀ s u‖) := by
          intro u
          rw [norm_mul]
          have h1 := hg_ibp (sgn - u)
          have h2 : (1 + |sgn - u|) ^ (-(N : ℝ)) ≤
              (1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)) := by
            rcases hsgn with rfl | rfl
            · rw [abs_sub_comm ‖x‖ u]
              linarith [Real.rpow_nonneg (by linarith [abs_nonneg (u + ‖x‖)] : (0 : ℝ) ≤ 1 + |u + ‖x‖|) (-(N : ℝ))]
            · have : |-‖x‖ - u| = |u + ‖x‖| := by
                rw [show -‖x‖ - u = -(u + ‖x‖) by ring, abs_neg]
              rw [this]
              linarith [Real.rpow_nonneg (by linarith [abs_nonneg (u - ‖x‖)] : (0 : ℝ) ≤ 1 + |u - ‖x‖|) (-(N : ℝ))]
          calc ‖∫ ρ : ℝ, g_f ρ * ePhase ((sgn - u) * ρ)‖ * ‖kappa1D φ m₀ s u‖
              ≤ (Cg * (1 + |sgn - u|) ^ (-(N : ℝ))) * ‖kappa1D φ m₀ s u‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ (Cg * ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) * ‖kappa1D φ m₀ s u‖ := by
                gcongr
            _ = _ := by ring
        let gS : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D g_f hg_sm hg_cpt
        calc ‖∫ u : ℝ, (∫ ρ : ℝ, g_f ρ * ePhase ((sgn - u) * ρ)) * kappa1D φ m₀ s u‖
            ≤ ∫ u : ℝ, ‖(∫ ρ : ℝ, g_f ρ * ePhase ((sgn - u) * ρ)) * kappa1D φ m₀ s u‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, Cg * (((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) * ‖kappa1D φ m₀ s u‖) := by
              have h_rhs := hint_ker.const_mul Cg
              refine MeasureTheory.integral_mono_ae ?_ h_rhs (Eventually.of_forall hpt)
              have h1_c : Continuous (fun u : ℝ => (((1 + |u|) ^ sDecay d : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.comp
                  ((continuous_const.add continuous_abs).rpow_const
                    fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u])))
              have hkeq : kappa1D φ m₀ s = fun u => (((1 + |u|) ^ sDecay d : ℝ) : ℂ) * G_u u := by
                ext u
                have h1u : (0 : ℝ) < 1 + |u| := by linarith [abs_nonneg u]
                simp only [G_u, ← mul_assoc, ← Complex.ofReal_mul,
                  ← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
              have hmeas_lhs : AEStronglyMeasurable (fun u : ℝ =>
                  ‖(∫ ρ : ℝ, g_f ρ * ePhase ((sgn - u) * ρ)) * kappa1D φ m₀ s u‖) volume := by
                have hm1 : AEStronglyMeasurable (fun u : ℝ => (𝓕⁻ gS) (sgn - u)) volume :=
                  ((𝓕⁻ gS).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
                have hm2 : AEStronglyMeasurable (kappa1D φ m₀ s) volume := by
                  rw [hkeq]; exact (h1_c.measurable.mul hG_meas).aestronglyMeasurable
                exact (hm1.mul hm2).norm.congr (Eventually.of_forall fun u => by simp only [Pi.mul_apply]; rw [fourierInv_1D_eq]; rfl)
              exact h_rhs.mono' hmeas_lhs (Eventually.of_forall fun u => by
                rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
          _ = _ := MeasureTheory.integral_const_mul _ _
      have hr_pow : ‖x‖ ^ (-sDecay d) ≤ (2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
        have h1xp : (0 : ℝ) < 1 + ‖x‖ := by linarith
        have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
        have h2 := Real.rpow_le_rpow h1xp.le h1 hs_pos.le
        rw [Real.mul_rpow (by norm_num) hr0.le] at h2
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le (-sDecay d)))
          (Real.rpow_nonneg h1xp.le (-sDecay d))
        have hcancel1 : (1 + ‖x‖) ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d) = ‖x‖ ^ (-sDecay d) := by
          calc (1 + ‖x‖) ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d)
              = ((1 + ‖x‖) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d)) * ‖x‖ ^ (-sDecay d) := by ring
            _ = ‖x‖ ^ (-sDecay d) := by
                rw [← Real.rpow_add h1xp, add_neg_cancel, Real.rpow_zero, one_mul]
        have hcancel2 : (2 : ℝ) ^ sDecay d * ‖x‖ ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d) =
            (2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
          calc (2 : ℝ) ^ sDecay d * ‖x‖ ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d)
              = (2 : ℝ) ^ sDecay d * (‖x‖ ^ sDecay d * ‖x‖ ^ (-sDecay d)) * (1 + ‖x‖) ^ (-sDecay d) := by ring
            _ = _ := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one]
        rwa [hcancel1, hcancel2] at h3
      have hFx_le : ‖F x‖ ≤ ((2 : ℝ) ^ sDecay d * (C_bp + C_bn)) * (1 + ‖x‖) ^ (-sDecay d) *
          ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
            ‖kappa1D φ m₀ s u‖ := by
        rw [hF_split, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hp_le := hterm_le fp C_bp ‖x‖ hfp_sm hfp_cpt hC_bp_pos hfp_ibp (Or.inl rfl)
        have hn_le := hterm_le fn C_bn (-‖x‖) hfn_sm hfn_cpt hC_bn_pos hfn_ibp (Or.inr rfl)
        have hsum : ‖(∫ ρ in Ioi (0 : ℝ), fp ρ * φ ρ * m₀ (s * ρ) * ePhase (‖x‖ * ρ)) +
              (∫ ρ in Ioi (0 : ℝ), fn ρ * φ ρ * m₀ (s * ρ) * ePhase ((-‖x‖) * ρ))‖ ≤
            (C_bp + C_bn) * ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
              ‖kappa1D φ m₀ s u‖ := by
          calc _ ≤ ‖∫ ρ in Ioi (0 : ℝ), fp ρ * φ ρ * m₀ (s * ρ) * ePhase (‖x‖ * ρ)‖ +
                  ‖∫ ρ in Ioi (0 : ℝ), fn ρ * φ ρ * m₀ (s * ρ) * ePhase ((-‖x‖) * ρ)‖ := norm_add_le _ _
            _ ≤ C_bp * _ + C_bn * _ := add_le_add hp_le hn_le
            _ = _ := by ring
        calc ‖x‖ ^ (-sDecay d) *
              ‖(∫ ρ in Ioi (0 : ℝ), fp ρ * φ ρ * m₀ (s * ρ) * ePhase (‖x‖ * ρ)) +
               (∫ ρ in Ioi (0 : ℝ), fn ρ * φ ρ * m₀ (s * ρ) * ePhase ((-‖x‖) * ρ))‖
            ≤ ((2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d)) *
                ((C_bp + C_bn) * ∫ u : ℝ, ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) *
                  ‖kappa1D φ m₀ s u‖) :=
              mul_le_mul hr_pow hsum (norm_nonneg _) (by positivity)
          _ = _ := by ring
      exact (ENNReal.ofReal_le_ofReal hFx_le).trans
        (hconv_muw _ (by positivity) (by dsimp only [C_ker]; linarith [le_max_right (ω_sph * C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) ((2 : ℝ) ^ sDecay d * (C_bp + C_bn))]))
  -- Apply Lorentz Schur test!
  have hsch := eLorentzNorm_schur_le hp1 hq
    (w := fun x u => ENNReal.ofReal C_ker * radialHankelKernel d x u)
    (measurable_const.mul (radialHankelKernel_measurable d).1)
    (mul_nonneg hC_ker_pos.le hA_nn) (mul_nonneg hC_ker_pos.le hB_nn)
    (fun x => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC_ker_pos.le]
      exact mul_le_mul le_rfl (hA_le x) zero_le zero_le)
    (fun u => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC_ker_pos.le]
      exact mul_le_mul le_rfl (hB_le u) zero_le zero_le)
    hG_meas hGF
  refine hsch.trans ?_
  refine mul_le_mul ?_ (le_iSup₂ (f := fun t (_ : t ∈ Ioi (0 : ℝ)) =>
    eLorentzNorm (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u) p q μ_w) s hs)
    zero_le zero_le
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Dyadic Littlewood–Paley reduction of `L3` (for Schwartz `g`) to the standard radial annular
cutoff `stdAnnularCutoff`. -/
private lemma bound_L3_le_stdAnnular
    (d : ℕ) (hd : 3 ≤ d) (p : ℝ) (hp1 : 1 < p)
    (part : RadialDyadicPartition d) (g : SchwartzMap (Space d) ℂ)
    (q : ℝ≥0∞) (hq : ENNReal.ofReal p ≤ q) :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        (⨆ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
            eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume) ≤
        ENNReal.ofReal C_dyad *
          (⨆ s ∈ Ioi (0 : ℝ),
            eLorentzNorm (invFourierTransform (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖)))
              p q volume) := by
  have hp : 0 < p := by linarith
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  obtain ⟨hχ_sm, hχ_cpt, hχ_tsupp, hχ_one⟩ := stdAnnularCutoff_props
  have hχ_supp_pos : tsupport stdAnnularCutoff ⊆ Ioi (0 : ℝ) :=
    hχ_tsupp.trans fun ρ hρ => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hρ.1
  have hχ_rad := radial_profile_contDiff_cpt (d := d) hχ_sm hχ_cpt hχ_supp_pos
  let χS : 𝓢(Space d, ℂ) := compactSupportToSchwartz (fun ζ => stdAnnularCutoff ‖ζ‖) hχ_rad.1 hχ_rad.2
  -- High-frequency `k ≥ 0` decay via `P_K(ξ) = ‖ξ‖^{2(d+1)} (𝓕 g)(ξ)` and Young `L^1 * L^1 → L^1`!
  let K_hi : ℕ := d + 1
  have hnormsq_tg : Function.HasTemperateGrowth (fun ξ : Space d => (((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ K_hi)) := by
    have heq : (fun ξ : Space d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) =
        fun ξ => ∑ i : Fin d, ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)) ξ) ^ 2 := by
      ext ξ
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : Function.HasTemperateGrowth (fun ξ : Space d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [heq]
      refine Function.HasTemperateGrowth.sum fun i _ => ?_
      exact ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth).pow 2
    exact h1.pow K_hi
  let P_K : 𝓢(Space d, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ : Space d => (((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ K_hi)) (𝓕 g)
  have hPK_apply : ∀ ξ : Space d, P_K ξ = (((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ K_hi) * (𝓕 g) ξ := fun ξ => by
    dsimp only [P_K]
    rw [SchwartzMap.smulLeftCLM_apply_apply hnormsq_tg, smul_eq_mul]
  let φ_K : ℝ → ℂ := fun ρ => stdAnnularCutoff ρ * (((ρ ^ (2 * K_hi))⁻¹ : ℝ) : ℂ)
  have hφ_K_sm : ContDiff ℝ (∞ : WithTop ℕ∞) φ_K := by
    rw [contDiff_iff_contDiffAt]; intro ρ
    by_cases hρ : ρ ≠ 0
    · exact hχ_sm.contDiffAt.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ ((contDiffAt_id.pow (2 * K_hi)).inv (pow_ne_zero _ hρ)))
    · push_neg at hρ; subst hρ
      have h0 : (0 : ℝ) ∉ tsupport stdAnnularCutoff := fun h => lt_irrefl (0 : ℝ) (hχ_supp_pos h)
      have hev : φ_K =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport stdAnnularCutoff).isOpen_compl.mem_nhds h0] with u hu
        simp [φ_K, apply_eq_zero_of_not_mem_tsupport hu]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_K_supp : tsupport φ_K ⊆ Ioi (0 : ℝ) :=
    (closure_minimal (fun ρ hne => subset_tsupport stdAnnularCutoff fun h0 => (Function.mem_support.mp hne) (by simp [φ_K, h0]))
      (isClosed_tsupport stdAnnularCutoff)).trans hχ_supp_pos
  have hφ_K_cpt : HasCompactSupport φ_K :=
    hχ_cpt.of_isClosed_subset (isClosed_tsupport φ_K)
      (closure_minimal (fun ρ hne => subset_tsupport stdAnnularCutoff fun h0 => (Function.mem_support.mp hne) (by simp [φ_K, h0]))
        (isClosed_tsupport stdAnnularCutoff))
  have hΦ_K_rad := radial_profile_contDiff_cpt (d := d) hφ_K_sm hφ_K_cpt hφ_K_supp
  let Φ_KS : 𝓢(Space d, ℂ) := compactSupportToSchwartz (fun ζ => φ_K ‖ζ‖) hΦ_K_rad.1 hΦ_K_rad.2
  let Ψ_hi : ℕ → 𝓢(Space d, ℂ) := fun n =>
    let f : Space d → ℂ := fun ζ => stdAnnularCutoff ‖ζ‖ * (𝓕 g) ((2 : ℝ) ^ n • ζ)
    have hf_sm : ContDiff ℝ (∞ : WithTop ℕ∞) f := by
      have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ζ : Space d => (𝓕 g) ((2 : ℝ) ^ n • ζ)) :=
        (𝓕 g).smooth'.comp (contDiff_id.const_smul ((2 : ℝ) ^ n))
      exact hχ_rad.1.mul h2
    have hf_cpt : HasCompactSupport f :=
      hχ_rad.2.of_isClosed_subset (isClosed_tsupport f)
        (closure_minimal (fun ζ hne => subset_tsupport (fun y => stdAnnularCutoff ‖y‖)
          fun h0 => (Function.mem_support.mp hne) (by simp [f, h0])) (isClosed_tsupport _))
    compactSupportToSchwartz f hf_sm hf_cpt
  have hΨ_hi_decay : ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ n : ℕ,
      ∫ z : Space d, ‖invFourierTransform (fun ζ => Ψ_hi n ζ) z‖ ≤ C_hi * (2 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1))) := by
    let C_hi : ℝ := (∫ z : Space d, ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖) *
      (∫ z : Space d, ‖invFourierTransform (fun ζ => P_K ζ) z‖) + 1
    have hC_hi_pos : 0 < C_hi := by
      have h1 : 0 ≤ ∫ z : Space d, ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖ := integral_nonneg fun _ => norm_nonneg _
      have h2 : 0 ≤ ∫ z : Space d, ‖invFourierTransform (fun ζ => P_K ζ) z‖ := integral_nonneg fun _ => norm_nonneg _
      dsimp only [C_hi]; nlinarith
    refine ⟨C_hi, hC_hi_pos, fun n => ?_⟩
    let c_n : ℝ := (2 : ℝ) ^ (2 * K_hi * n)
    have hc_n : 0 < c_n := by positivity
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfact : ∀ ζ : Space d, Ψ_hi n ζ = ((c_n⁻¹ : ℝ) : ℂ) * (Φ_KS ζ * P_K ((2 : ℝ) ^ n • ζ)) := by
      intro ζ
      change stdAnnularCutoff ‖ζ‖ * (𝓕 g) ((2 : ℝ) ^ n • ζ) =
        ((c_n⁻¹ : ℝ) : ℂ) * ((stdAnnularCutoff ‖ζ‖ * (((‖ζ‖ ^ (2 * K_hi))⁻¹ : ℝ) : ℂ)) * P_K ((2 : ℝ) ^ n • ζ))
      by_cases hζ0 : stdAnnularCutoff ‖ζ‖ = 0
      · simp [hζ0]
      · have hnorm_pos : 0 < ‖ζ‖ := hχ_supp_pos (subset_tsupport stdAnnularCutoff hζ0)
        rw [hPK_apply, norm_smul, Real.norm_of_nonneg h2n_pos.le]
        have hpow_eq : ((((2 : ℝ) ^ n * ‖ζ‖) ^ 2 : ℝ) : ℂ) ^ K_hi =
            ((c_n : ℝ) : ℂ) * (((‖ζ‖ ^ (2 * K_hi) : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
          congr 1
          dsimp only [c_n]
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1; congr 1; ring
        rw [hpow_eq]
        have hcancel1 : ((c_n⁻¹ : ℝ) : ℂ) * ((c_n : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc_n.ne', Complex.ofReal_one]
        have hcancel2 : (((‖ζ‖ ^ (2 * K_hi))⁻¹ : ℝ) : ℂ) * (((‖ζ‖ ^ (2 * K_hi) : ℝ) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos hnorm_pos _).ne', Complex.ofReal_one]
        calc stdAnnularCutoff ‖ζ‖ * (𝓕 g) ((2 : ℝ) ^ n • ζ)
            = 1 * (stdAnnularCutoff ‖ζ‖ * (1 * (𝓕 g) ((2 : ℝ) ^ n • ζ))) := by ring
          _ = (((c_n⁻¹ : ℝ) : ℂ) * ((c_n : ℝ) : ℂ)) *
                (stdAnnularCutoff ‖ζ‖ *
                  (((((‖ζ‖ ^ (2 * K_hi))⁻¹ : ℝ) : ℂ) * (((‖ζ‖ ^ (2 * K_hi) : ℝ) : ℂ))) *
                    (𝓕 g) ((2 : ℝ) ^ n • ζ))) := by rw [hcancel1, hcancel2]
          _ = _ := by ring
    have hPK_dil_int : Integrable (fun ζ : Space d => P_K ((2 : ℝ) ^ n • ζ)) volume := by
      let e_n : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ n) h2n_pos.ne')).toMeasurableEquiv
      have he_coe : (e_n : Space d → Space d) = ((2 : ℝ) ^ n • ·) := by ext ζ; simp [e_n, Units.smul_def]
      have hmap : Integrable (fun ζ : Space d => P_K ζ) (Measure.map e_n volume) := by
        rw [he_coe, Measure.map_addHaar_smul volume h2n_pos.ne']
        exact P_K.integrable.smul_measure ENNReal.ofReal_ne_top
      exact e_n.measurableEmbedding.integrable_map_iff.mp hmap
    have hconv : ∀ z : Space d, invFourierTransform (fun ζ => Ψ_hi n ζ) z =
        ((c_n⁻¹ : ℝ) : ℂ) * ∫ y : Space d,
          invFourierTransform (fun ζ => Φ_KS ζ) (z - y) *
            invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y := by
      intro z
      have hpull : invFourierTransform (fun ζ => Ψ_hi n ζ) z =
          ((c_n⁻¹ : ℝ) : ℂ) * invFourierTransform (fun ζ => Φ_KS ζ * P_K ((2 : ℝ) ^ n • ζ)) z := by
        unfold invFourierTransform
        simp_rw [hfact, mul_assoc ((c_n⁻¹ : ℝ) : ℂ)]
        exact MeasureTheory.integral_const_mul _ _
      rw [hpull, invFourierTransform_mul_eq_conv Φ_KS hPK_dil_int z]
    have hPK_ift_L1 : ∫ y : Space d, ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖ =
        ∫ y : Space d, ‖invFourierTransform (fun ζ => P_K ζ) y‖ := by
      have hift : ∀ y : Space d, invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y =
          (((((2 : ℝ) ^ n) ^ d)⁻¹ : ℝ) : ℂ) * invFourierTransform (fun ζ => P_K ζ) (((2 : ℝ) ^ n)⁻¹ • y) :=
        fun y => invFourierTransform_comp_smul (fun ζ => P_K ζ) h2n_pos y
      have hnorm : (fun y : Space d => ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖) =
          fun y => (((2 : ℝ) ^ n) ^ d)⁻¹ * ‖invFourierTransform (fun ζ => P_K ζ) (((2 : ℝ) ^ n)⁻¹ • y)‖ := by
        ext y; rw [hift y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg h2n_pos.le d))]
      rw [hnorm, MeasureTheory.integral_const_mul]
      have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
      rw [Measure.integral_comp_smul volume (fun y : Space d => ‖invFourierTransform (fun ζ => P_K ζ) y‖) ((2 : ℝ) ^ n)⁻¹,
        hdim, inv_pow, inv_inv, abs_of_pos (pow_pos h2n_pos d), smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (pow_pos h2n_pos d).ne', one_mul]
    have hΦ_int : Integrable (fun z : Space d => ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖) volume := by
      have heq : (fun z : Space d => ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖) = fun z => ‖(𝓕⁻ Φ_KS) z‖ := by
        ext z; rw [invFourierTransform_eq_fourierInv]; congr 1
        exact (congrFun (SchwartzMap.fourierInv_coe Φ_KS) z).symm
      rw [heq]; exact (𝓕⁻ Φ_KS).integrable.norm
    have hP_int : Integrable (fun y : Space d => ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖) volume := by
      have hP0 : Integrable (fun y : Space d => ‖invFourierTransform (fun ζ => P_K ζ) y‖) volume := by
        have heq : (fun y : Space d => ‖invFourierTransform (fun ζ => P_K ζ) y‖) = fun y => ‖(𝓕⁻ P_K) y‖ := by
          ext y; rw [invFourierTransform_eq_fourierInv]; congr 1
          exact (congrFun (SchwartzMap.fourierInv_coe P_K) y).symm
        rw [heq]; exact (𝓕⁻ P_K).integrable.norm
      let e_n : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 (((2 : ℝ) ^ n)⁻¹) (inv_pos.mpr h2n_pos).ne')).toMeasurableEquiv
      have he_coe : (e_n : Space d → Space d) = (((2 : ℝ) ^ n)⁻¹ • ·) := by ext y; simp [e_n, Units.smul_def]
      have hmap : Integrable (fun y : Space d => ‖invFourierTransform (fun ζ => P_K ζ) y‖) (Measure.map e_n volume) := by
        rw [he_coe, Measure.map_addHaar_smul volume (inv_pos.mpr h2n_pos).ne']
        exact hP0.smul_measure ENNReal.ofReal_ne_top
      have hcomp := (e_n.measurableEmbedding.integrable_map_iff.mp hmap).const_mul ((((2 : ℝ) ^ n) ^ d)⁻¹)
      refine hcomp.congr (Eventually.of_forall fun y => ?_)
      dsimp only; rw [invFourierTransform_comp_smul (fun ζ => P_K ζ) h2n_pos y, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg h2n_pos.le d))]
      rfl
    have hprod_int : Integrable (fun p : Space d × Space d =>
        ‖invFourierTransform (fun ζ => Φ_KS ζ) (p.1 - p.2)‖ *
          ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) p.2‖) (volume.prod volume) := by
      have heq_m := MeasureTheory.measurePreserving_sub_prod (G := Space d) volume volume
      have h1 := hΦ_int.mul_prod hP_int
      exact (heq_m.integrable_comp h1.aestronglyMeasurable).mpr h1
    have hΨ_int : Integrable (fun z : Space d => ‖invFourierTransform (fun ζ => Ψ_hi n ζ) z‖) volume := by
      have heq : (fun z : Space d => ‖invFourierTransform (fun ζ => Ψ_hi n ζ) z‖) = fun z => ‖(𝓕⁻ (Ψ_hi n)) z‖ := by
        ext z; rw [invFourierTransform_eq_fourierInv]; congr 1
        exact (congrFun (SchwartzMap.fourierInv_coe (Ψ_hi n)) z).symm
      rw [heq]; exact (𝓕⁻ (Ψ_hi n)).integrable.norm
    have hcn_le : c_n⁻¹ ≤ (2 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1))) := by
      dsimp only [c_n, K_hi]
      rw [← Real.rpow_natCast (2 : ℝ) (2 * (d + 1) * n), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      push_cast; nlinarith
    calc ∫ z : Space d, ‖invFourierTransform (fun ζ => Ψ_hi n ζ) z‖
        ≤ ∫ z : Space d, c_n⁻¹ * ∫ y : Space d,
            ‖invFourierTransform (fun ζ => Φ_KS ζ) (z - y)‖ *
              ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖ := by
          refine MeasureTheory.integral_mono hΨ_int (hprod_int.integral_prod_left.const_mul c_n⁻¹) fun z => ?_
          rw [hconv z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_n.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc_n.le)
          calc ‖∫ y : Space d, invFourierTransform (fun ζ => Φ_KS ζ) (z - y) *
                  invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖
              ≤ ∫ y : Space d, ‖invFourierTransform (fun ζ => Φ_KS ζ) (z - y) *
                  invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖ :=
                norm_integral_le_integral_norm _
            _ = _ := integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [norm_mul])
      _ = c_n⁻¹ * ∫ y : Space d, ∫ z : Space d,
            ‖invFourierTransform (fun ζ => Φ_KS ζ) (z - y)‖ *
              ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖ := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hprod_int]
      _ = c_n⁻¹ * ((∫ z : Space d, ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖) *
            (∫ y : Space d, ‖invFourierTransform (fun ζ => P_K ζ) y‖)) := by
          congr 1
          have hinner : ∀ y : Space d,
              ∫ z : Space d, ‖invFourierTransform (fun ζ => Φ_KS ζ) (z - y)‖ *
                ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖ =
                (∫ z : Space d, ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖) *
                  ‖invFourierTransform (fun ζ => P_K ((2 : ℝ) ^ n • ζ)) y‖ := fun y => by
            rw [MeasureTheory.integral_mul_const,
              MeasureTheory.integral_sub_right_eq_self (μ := volume)
                (fun z : Space d => ‖invFourierTransform (fun ζ => Φ_KS ζ) z‖) y]
          simp_rw [hinner, MeasureTheory.integral_const_mul, hPK_ift_L1]
      _ ≤ C_hi * (2 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1))) := by
          rw [mul_comm c_n⁻¹]
          exact mul_le_mul (by dsimp only [C_hi]; linarith) hcn_le (inv_nonneg.mpr hc_n.le) hC_hi_pos.le
  obtain ⟨C_hi, hC_hi_pos, hC_hi_le⟩ := hΨ_hi_decay
  -- Low-frequency `k < 0` uniform L^1 bound: `‖𝓕⁻¹ (χ(2^{-k} ·) * 𝓕 g)‖_{L^1} ≤ ‖𝓕⁻¹ χ‖_{L^1} * ‖g‖_{L^1}`
  let C_lo : ℝ := (∫ z : Space d, ‖invFourierTransform (fun ζ => χS ζ) z‖) * (∫ y : Space d, ‖g y‖) + 1
  have hC_lo_pos : 0 < C_lo := by
    have h1 : 0 ≤ ∫ z : Space d, ‖invFourierTransform (fun ζ => χS ζ) z‖ := integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ y : Space d, ‖g y‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp only [C_lo]; nlinarith
  -- Also `part.η` is a Schwartz multiplier on `stdAnnularCutoff ‖·‖`
  have hη_cpt : HasCompactSupport part.η := by
    refine hasCompactSupport_of_support_subset (isCompact_closedBall (0 : Space d) 2) fun ξ hne => ?_
    have hmem := part.supp_annulus (subset_tsupport part.η hne)
    rw [Metric.mem_closedBall, dist_zero_right]; exact hmem.2.le
  let ηS : 𝓢(Space d, ℂ) := compactSupportToSchwartz part.η part.smooth hη_cpt
  let Kp : ℝ := 2 * ((1 - (2 : ℝ) ^ (1 - p))⁻¹) ^ (1 / p)
  have hKp_pos : 0 < Kp := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (1 - p))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    positivity
  let C_η : ℝ := Kp * (∫ z : Space d, ‖invFourierTransform (fun ζ => ηS ζ) z‖) + 1
  have hC_η_pos : 0 < C_η := by
    have : 0 ≤ ∫ z : Space d, ‖invFourierTransform (fun ζ => ηS ζ) z‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp only [C_η]; nlinarith
  -- Geometric decay ratio `ρ`
  have hd_pos : (0 : ℝ) < (d : ℝ) * (1 - 1 / p) := by
    have h1 : (0 : ℝ) < 1 - 1 / p := by rw [sub_pos, div_lt_one hp]; exact hp1
    have h2 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  let ρ₀ : ℝ := max ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) (1 / 2)
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ₀_lt1 : ρ₀ < 1 := by
    refine max_lt ?_ (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  let ρ : ℝ := Real.sqrt ρ₀
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρ₀_pos
  have hρ_lt1 : ρ < 1 := by
    have h := Real.sqrt_lt_sqrt hρ₀_pos.le hρ₀_lt1
    simpa [ρ] using h
  obtain ⟨C_geom, hC_geom_pos, h_geom⟩ := eLorentzNorm_tsum_geom_le (α := Space d) (μ := volume) hp1 hq hρ_pos hρ_lt1
  let C_unit : ℝ := (max (Kp * C_hi * C_η) (Kp * C_lo * C_η)) * ρ⁻¹
  have hC_unit_pos : 0 < C_unit := mul_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (inv_pos.mpr hρ_pos)
  refine ⟨C_geom * C_unit, mul_pos hC_geom_pos hC_unit_pos, fun m₀ hm₀_meas hm₀_bdd => ?_⟩
  obtain ⟨M_raw, hM_raw⟩ := hm₀_bdd
  let M₀ : ℝ := max M_raw 0
  have hm₀_le : ∀ r : ℝ, ‖m₀ r‖ ≤ M₀ := fun r => (hM_raw r).trans (le_max_left _ _)
  set L_ann : ℝ≥0∞ := ⨆ s ∈ Ioi (0 : ℝ),
    eLorentzNorm (invFourierTransform (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖))) p q volume
  refine iSup₂_le fun t (ht : 0 < t) => ?_
  rw [eLorentzNorm_radialMultiplierDilatedOp m₀ ht g hp q]
  let F : Space d → ℂ := invFourierTransform (fun ξ => m₀ (t * ‖ξ‖) * fourierTransform (fun y => g y) ξ)
  let G_k : ℤ → Space d → ℂ := fun k =>
    invFourierTransform (fun ξ => part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖) * (𝓕 g) ξ)
  -- Pointwise convergence `∑_{k ∈ [-N, N]} G_k x → F x` via dominated convergence
  have hF_dom : ∀ x : Space d,
      ENNReal.ofReal ‖F x‖ ≤
        ∑' m : ℕ, ENNReal.ofReal ‖(if m % 2 = 0 then G_k ((m / 2 : ℕ) : ℤ) else G_k (-((m / 2 + 1 : ℕ) : ℤ))) x‖ := by
    intro x
    obtain ⟨Bη, hBη⟩ := hη_cpt.exists_bound_of_continuousOn part.smooth.continuous.norm.continuousOn
    have hη_le : ∀ ξ : Space d, ‖part.η ξ‖ ≤ max Bη 0 := fun ξ => by
      by_cases hξ : ξ ∈ tsupport part.η
      · have := hBη ξ hξ; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)
      · rw [apply_eq_zero_of_not_mem_tsupport hξ, norm_zero]; exact le_max_right _ _
    have h_at_most_3 : ∀ ξ : Space d, ξ ≠ 0 →
        ∀ (S : Finset ℤ), ‖∑ k ∈ S, part.η ((2 : ℝ) ^ (-k) • ξ)‖ ≤ 3 * max Bη 0 := by
      intro ξ hξ S
      let S' := S.filter fun k => part.η ((2 : ℝ) ^ (-k) • ξ) ≠ 0
      have hsum_eq : ∑ k ∈ S, part.η ((2 : ℝ) ^ (-k) • ξ) = ∑ k ∈ S', part.η ((2 : ℝ) ^ (-k) • ξ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : part.η ((2 : ℝ) ^ (-k) • ξ) = 0 <;> simp [h]
      rw [hsum_eq]
      have hcard : S'.card ≤ 3 := by
        by_cases hne : S'.Nonempty
        · let k₀ := S'.min' hne
          have hsub : S' ⊆ Finset.Icc k₀ (k₀ + 2) := by
            intro k hk
            have hk_ge : k₀ ≤ k := Finset.min'_le S' k hk
            have hk₀_mem : k₀ ∈ S' := Finset.min'_mem S' hne
            have h1 := part.supp_annulus (subset_tsupport part.η (Finset.mem_filter.mp hk).2)
            have h0 := part.supp_annulus (subset_tsupport part.η (Finset.mem_filter.mp hk₀_mem).2)
            rw [Set.mem_setOf_eq, norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)] at h1
            rw [Set.mem_setOf_eq, norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)] at h0
            have hlt : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ (k₀ + 1) := by
              have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
              have ha : (2 : ℝ) ^ (k - 1) < ‖ξ‖ := by
                have := mul_lt_mul_of_pos_left h1.1 (zpow_pos (by norm_num : (0 : ℝ) < 2) k)
                rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul] at this
                have h2 : (2 : ℝ) ^ k * (1 / 2 : ℝ) = (2 : ℝ) ^ (k - 1) := by
                  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
                linarith
              have hb : ‖ξ‖ < (2 : ℝ) ^ (k₀ + 1) := by
                have := mul_lt_mul_of_pos_left h0.2 (zpow_pos (by norm_num : (0 : ℝ) < 2) k₀)
                rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul] at this
                have h2 : (2 : ℝ) ^ k₀ * 2 = (2 : ℝ) ^ (k₀ + 1) := by
                  rw [zpow_add₀ (by norm_num), zpow_one]
                linarith
              linarith
            have hkle : k - 1 < k₀ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
            exact Finset.mem_Icc.mpr ⟨hk_ge, by omega⟩
          have hle := Finset.card_le_card hsub
          have hcard3 : (Finset.Icc k₀ (k₀ + 2)).card = 3 := by simp; omega
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      calc ‖∑ k ∈ S', part.η ((2 : ℝ) ^ (-k) • ξ)‖
          ≤ ∑ k ∈ S', ‖part.η ((2 : ℝ) ^ (-k) • ξ)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ S', max Bη 0 := Finset.sum_le_sum fun k _ => hη_le _
        _ = (S'.card : ℝ) * max Bη 0 := by simp
        _ ≤ 3 * max Bη 0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_max_right _ _)
    have h_int_k : ∀ k : ℤ,
        Integrable (fun ξ : Space d => part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖) * (𝓕 g) ξ * ePhase (inner ℝ x ξ)) volume := by
      intro k
      refine (((𝓕 g).integrable (μ := volume)).norm.const_mul (max Bη 0 * M₀)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((((part.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul
          (hm₀_meas.comp (continuous_const.mul continuous_norm).measurable).aestronglyMeasurable).mul
          (𝓕 g).continuous.aestronglyMeasurable).mul
          (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
      · rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hη_le _) (hm₀_le _) (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
    have h_tend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G_k k x) atTop (𝓝 (F x)) := by
      have hsum_int : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G_k k x =
          ∫ ξ : Space d, (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), part.η ((2 : ℝ) ^ (-k) • ξ)) *
            m₀ (t * ‖ξ‖) * (𝓕 g) ξ * ePhase (inner ℝ x ξ) := by
        intro N
        unfold G_k invFourierTransform
        rw [← integral_finsetSum _ fun k _ => h_int_k k]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [Finset.sum_mul]
      simp_rw [hsum_int]
      have hF_eq : F x = ∫ ξ : Space d, m₀ (t * ‖ξ‖) * (𝓕 g) ξ * ePhase (inner ℝ x ξ) := by
        unfold F invFourierTransform
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [fourierTransform_eq_fourier]; rfl
      rw [hF_eq]
      have : Nontrivial (Space d) := nontrivial_space_of_le hd
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun ξ : Space d => (3 * max Bη 0 * M₀) * ‖(𝓕 g) ξ‖) ?_ ?_ ?_ ?_
      · intro N
        exact (Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
          fun k _ => (h_int_k k).aestronglyMeasurable).congr
          (Eventually.of_forall fun ξ => by dsimp only; simp only [Finset.sum_mul])
      · exact ((𝓕 g).integrable (μ := volume)).norm.const_mul _
      · intro N
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space d))] with ξ hξ
        rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
        have h1 := h_at_most_3 ξ hξ (Finset.Icc (-(N : ℤ)) (N : ℤ))
        have h2 := hm₀_le (t * ‖ξ‖)
        calc ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), part.η ((2 : ℝ) ^ (-k) • ξ)‖ * ‖m₀ (t * ‖ξ‖)‖ * ‖(𝓕 g) ξ‖
            ≤ (3 * max Bη 0) * M₀ * ‖(𝓕 g) ξ‖ := by gcongr
          _ = 3 * max Bη 0 * M₀ * ‖(𝓕 g) ξ‖ := by ring
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Space d))] with ξ hξ
        have hhs := part.partition ξ hξ
        have hfin_supp : (Function.support fun k : ℤ => part.η ((2 : ℝ) ^ (-k) • ξ)).Finite := by
          have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          obtain ⟨K, hK⟩ := exists_nat_gt (max ‖ξ‖ ‖ξ‖⁻¹ + 2)
          refine (Set.finite_Icc (-(K : ℤ) - 2) ((K : ℤ) + 2)).subset fun k hk => ?_
          have h1 := part.supp_annulus (subset_tsupport part.η hk)
          rw [Set.mem_setOf_eq, norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)] at h1
          have hpow_ge : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
            intro m; induction m with
            | zero => norm_num
            | succ m ih => rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
          constructor
          · by_contra hlt; push_neg at hlt
            have hle : (2 : ℝ) ^ (K + 2) ≤ (2 : ℝ) ^ (-k) := by
              rw [← zpow_natCast]
              exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            have : (2 : ℝ) < (2 : ℝ) ^ (-k) * ‖ξ‖ := by
              have hK2 : ‖ξ‖⁻¹ + 2 < (K : ℝ) := lt_of_le_of_lt (by linarith [le_max_right ‖ξ‖ ‖ξ‖⁻¹]) hK
              have h2K : 2 * ‖ξ‖⁻¹ < (2 : ℝ) ^ (K + 2) := by
                have hpk := hpow_ge K
                have h4 : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by ring
                linarith
              calc (2 : ℝ) = (2 * ‖ξ‖⁻¹) * ‖ξ‖ := by field_simp
                _ < (2 : ℝ) ^ (K + 2) * ‖ξ‖ := mul_lt_mul_of_pos_right h2K hξ0
                _ ≤ (2 : ℝ) ^ (-k) * ‖ξ‖ := mul_le_mul_of_nonneg_right hle hξ0.le
            linarith [h1.2]
          · by_contra hgt; push_neg at hgt
            have hle : (2 : ℝ) ^ (K + 2) ≤ (2 : ℝ) ^ k := by
              rw [← zpow_natCast]
              exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            have : (2 : ℝ) ^ (-k) * ‖ξ‖ < 1 / 2 := by
              have hK1 : ‖ξ‖ + 2 < (K : ℝ) := lt_of_le_of_lt (by linarith [le_max_left ‖ξ‖ ‖ξ‖⁻¹]) hK
              have h2K : 2 * ‖ξ‖ < (2 : ℝ) ^ (K + 2) := by
                have hpk := hpow_ge K
                have h4 : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by ring
                linarith
              have hlt' : 2 * ‖ξ‖ < (2 : ℝ) ^ k := lt_of_lt_of_le h2K hle
              have := mul_lt_mul_of_pos_left hlt' (zpow_pos (by norm_num : (0 : ℝ) < 2) (-k))
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero] at this
              linarith
            linarith [h1.1]
        have hsum_eq1 : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), part.η ((2 : ℝ) ^ (-k) • ξ) = 1 := by
          obtain ⟨M_s, hM_s⟩ := hfin_supp.bddAbove
          obtain ⟨m_s, hm_s⟩ := hfin_supp.bddBelow
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (|M_s| : ℝ) (|m_s| : ℝ))
          refine ⟨N₀, fun N hN => ?_⟩
          have hsub : hfin_supp.toFinset ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
            intro k hk
            have hk_mem : k ∈ Function.support fun k : ℤ => part.η ((2 : ℝ) ^ (-k) • ξ) :=
              hfin_supp.mem_toFinset.mp hk
            have h1 : k ≤ M_s := hM_s hk_mem
            have h2 : m_s ≤ k := hm_s hk_mem
            have hN_gt : (max (|M_s| : ℝ) (|m_s| : ℝ)) < (N : ℝ) :=
              lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
            have h1' : M_s ≤ (N : ℤ) := by
              have : (M_s : ℝ) < (N : ℝ) := lt_of_le_of_lt ((le_abs_self _).trans (le_max_left _ _)) hN_gt
              exact_mod_cast this.le
            have h2' : -(N : ℤ) ≤ m_s := by
              have : -(m_s : ℝ) < (N : ℝ) := lt_of_le_of_lt ((neg_le_abs _).trans (le_max_right _ _)) hN_gt
              exact_mod_cast (by linarith : -(N : ℝ) ≤ (m_s : ℝ))
            exact Finset.mem_Icc.mpr ⟨le_trans h2' h2, le_trans h1 h1'⟩
          have htsum := hhs.tsum_eq
          rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))] at htsum
          · exact htsum
          · intro k hk
            by_contra hne
            exact hk (hsub (hfin_supp.mem_toFinset.mpr hne))
        obtain ⟨N₀, hN₀⟩ := hsum_eq1
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
        rw [hN₀ N hN, one_mul]
    let seq : ℕ → Space d → ℂ := fun m =>
      if m % 2 = 0 then G_k ((m / 2 : ℕ) : ℤ) else G_k (-((m / 2 + 1 : ℕ) : ℤ))
    have hle_N : ∀ N : ℕ,
        ENNReal.ofReal ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G_k k x‖ ≤
          ∑' m : ℕ, ENNReal.ofReal ‖seq m x‖ := by
      intro N
      have h1 : ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), G_k k x‖ ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖G_k k x‖ := norm_sum_le _ _
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
      let f_inj : ℤ → ℕ := fun k => if 0 ≤ k then 2 * k.toNat else 2 * ((-k - 1).toNat) + 1
      have hf_inj : Set.InjOn f_inj (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        intro a _ b _ hab
        dsimp only [f_inj] at hab
        split_ifs at hab with ha hb hb <;> omega
      have hseq_eq : ∀ k : ℤ, seq (f_inj k) x = G_k k x := by
        intro k
        dsimp only [seq, f_inj]
        split_ifs with hk hmod
        · have h1 : (2 * k.toNat) / 2 = k.toNat := by omega
          rw [h1, Int.toNat_of_nonneg hk]
        · omega
        · omega
        · have h1 : (2 * (-k - 1).toNat + 1) / 2 = (-k - 1).toNat := by omega
          rw [h1]
          have h2 : (-(((-k - 1).toNat + 1 : ℕ) : ℤ)) = k := by omega
          rw [h2]
      calc ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal ‖G_k k x‖
          = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal ‖seq (f_inj k) x‖ :=
            Finset.sum_congr rfl fun k _ => by rw [hseq_eq k]
        _ = ∑ m ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).image f_inj, ENNReal.ofReal ‖seq m x‖ :=
            (Finset.sum_image (f := fun m => ENNReal.ofReal ‖seq m x‖) (fun a ha b hb h => hf_inj ha hb h)).symm
        _ ≤ ∑' m : ℕ, ENNReal.ofReal ‖seq m x‖ := ENNReal.sum_le_tsum _
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tend.norm) (Eventually.of_forall hle_N)
  have hGk_bound : ∀ k : ℤ,
      eLorentzNorm (G_k k) p q volume ≤
        ENNReal.ofReal (if 0 ≤ k then
            (Kp * C_hi * C_η) * (2 : ℝ) ^ (-(k.toNat : ℝ))
          else
            (Kp * C_lo * C_η) * ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) ^ ((-k - 1).toNat)) * L_ann := by
    intro k
    let s_k : ℝ := (2 : ℝ) ^ k
    have hs_k : 0 < s_k := zpow_pos (by norm_num) k
    let Ψk_fn : Space d → ℂ := fun ξ => stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖ * (𝓕 g) ξ
    have hΨk_sm : ContDiff ℝ (∞ : WithTop ℕ∞) Ψk_fn := by
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖) :=
        hχ_rad.1.comp (contDiff_id.const_smul ((2 : ℝ) ^ (-k)))
      exact h1.mul (𝓕 g).smooth'
    have hΨk_cpt : HasCompactSupport Ψk_fn := by
      have h1 : HasCompactSupport (fun ξ : Space d => stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖) := by
        refine hasCompactSupport_of_support_subset (isCompact_closedBall (0 : Space d) (4 * s_k)) fun ξ hne => ?_
        have hmem := hχ_tsupp (subset_tsupport stdAnnularCutoff hne)
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)] at hmem
        rw [Metric.mem_closedBall, dist_zero_right]
        have := mul_le_mul_of_nonneg_left hmem.2 hs_k.le
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul] at this
        linarith
      exact h1.of_isClosed_subset (isClosed_tsupport Ψk_fn)
        (closure_minimal (fun ξ hne => subset_tsupport (fun y => stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • y‖)
          fun h0 => (Function.mem_support.mp hne) (by
            dsimp only at h0
            change stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖ * (𝓕 g) ξ = 0
            rw [h0, zero_mul]))
          (isClosed_tsupport _))
    let ΨkS : 𝓢(Space d, ℂ) := compactSupportToSchwartz Ψk_fn hΨk_sm hΨk_cpt
    let Hk : Space d → ℂ := fun ξ => part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖)
    have hHk_int : Integrable Hk volume := by
      have hη_dil_int : Integrable (fun ξ : Space d => ηS ((2 : ℝ) ^ (-k) • ξ)) volume := by
        let e_k : Space d ≃ᵐ Space d :=
          (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-k)) (zpow_pos (by norm_num) _).ne')).toMeasurableEquiv
        have he_coe : (e_k : Space d → Space d) = ((2 : ℝ) ^ (-k) • ·) := by ext ξ; simp [e_k, Units.smul_def]
        have hmap : Integrable (fun ζ : Space d => ηS ζ) (Measure.map e_k volume) := by
          rw [he_coe, Measure.map_addHaar_smul volume (zpow_pos (by norm_num) _).ne']
          exact ηS.integrable.smul_measure ENNReal.ofReal_ne_top
        exact e_k.measurableEmbedding.integrable_map_iff.mp hmap
      refine (hη_dil_int.norm.mul_const M₀).mono'
        (hη_dil_int.aestronglyMeasurable.mul
          (hm₀_meas.comp (continuous_const.mul continuous_norm).measurable).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
    have hGk_eq : G_k k = invFourierTransform (fun ξ => ΨkS ξ * Hk ξ) := by
      ext x; unfold G_k invFourierTransform
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      by_cases hη0 : part.η ((2 : ℝ) ^ (-k) • ξ) = 0
      · change part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖) * (𝓕 g) ξ * ePhase (inner ℝ x ξ) =
          ΨkS ξ * (part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖)) * ePhase (inner ℝ x ξ)
        rw [hη0]; ring
      · have hmem := part.supp_annulus (subset_tsupport part.η hη0)
        have hchi1 : stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖ = 1 := hχ_one _ hmem.1.le hmem.2.le
        change part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖) * (𝓕 g) ξ * ePhase (inner ℝ x ξ) =
          stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖ * (𝓕 g) ξ * (part.η ((2 : ℝ) ^ (-k) • ξ) * m₀ (t * ‖ξ‖)) *
            ePhase (inner ℝ x ξ)
        rw [hchi1, one_mul]; ring
    -- Bound `eLorentzNorm (invFourierTransform Hk)` in terms of `L_ann`
    have hHk_lor : eLorentzNorm (invFourierTransform Hk) p q volume ≤
        ENNReal.ofReal (s_k ^ ((d : ℝ) * (1 - 1 / p)) * C_η) * L_ann := by
      have hift : invFourierTransform Hk = fun x : Space d =>
          (((s_k ^ d : ℝ) : ℂ)) *
            invFourierTransform (fun ζ => part.η ζ * m₀ ((s_k * t) * ‖ζ‖)) (s_k • x) := by
        ext x
        have h1 : Hk = fun ξ => (fun ζ => part.η ζ * m₀ ((s_k * t) * ‖ζ‖)) (s_k⁻¹ • ξ) := by
          ext ξ
          dsimp only [Hk]
          have h2k : (2 : ℝ) ^ (-k) = s_k⁻¹ := zpow_neg 2 k
          rw [h2k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_k.le)]
          have harg : s_k * t * (s_k⁻¹ * ‖ξ‖) = t * ‖ξ‖ := by
            have hne : s_k ≠ 0 := hs_k.ne'
            field_simp
          rw [harg]
        rw [h1, invFourierTransform_comp_smul (fun ζ => part.η ζ * m₀ ((s_k * t) * ‖ζ‖)) (inv_pos.mpr hs_k) x,
          inv_pow, inv_inv, inv_inv]
      rw [hift, eLorentzNorm_const_mul _ _ hp q volume,
        eLorentzNorm_comp_smul _ hs_k hp q, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hs_k.le d), ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hs_k.le d)]
      have hpow : s_k ^ d * s_k ^ (-(d : ℝ) / p) = s_k ^ ((d : ℝ) * (1 - 1 / p)) := by
        rw [← Real.rpow_natCast s_k d, ← Real.rpow_add hs_k]
        congr 1; ring
      rw [hpow]
      have hη_mul : (fun ζ : Space d => part.η ζ * m₀ ((s_k * t) * ‖ζ‖)) =
          fun ζ => ηS ζ * (stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖)) := by
        ext ζ
        by_cases h0 : part.η ζ = 0
        · change part.η ζ * m₀ ((s_k * t) * ‖ζ‖) = part.η ζ * (stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖))
          rw [h0, zero_mul, zero_mul]
        · have hmem := part.supp_annulus (subset_tsupport part.η h0)
          have h1 : stdAnnularCutoff ‖ζ‖ = 1 := hχ_one _ hmem.1.le hmem.2.le
          change part.η ζ * m₀ ((s_k * t) * ‖ζ‖) = part.η ζ * (stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖))
          rw [h1, one_mul]
      have hχm_int : Integrable (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖)) volume := by
        refine (χS.integrable.norm.mul_const M₀).mono'
          (χS.continuous.aestronglyMeasurable.mul
            (hm₀_meas.comp (continuous_const.mul continuous_norm).measurable).aestronglyMeasurable)
          (Eventually.of_forall fun ζ => ?_)
        change ‖stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖)‖ ≤ ‖stdAnnularCutoff ‖ζ‖‖ * M₀
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
      rw [hη_mul]
      calc ENNReal.ofReal (s_k ^ ((d : ℝ) * (1 - 1 / p))) *
            eLorentzNorm (invFourierTransform (fun ζ => ηS ζ * (stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖)))) p q volume
          ≤ ENNReal.ofReal (s_k ^ ((d : ℝ) * (1 - 1 / p))) *
              (ENNReal.ofReal (Kp * ∫ z : Space d, ‖invFourierTransform (fun ζ => ηS ζ) z‖) *
                eLorentzNorm (invFourierTransform (fun ζ => stdAnnularCutoff ‖ζ‖ * m₀ ((s_k * t) * ‖ζ‖))) p q volume) :=
            mul_le_mul le_rfl (eLorentzNorm_invFourierTransform_mul_le hp1 hq ηS hχm_int) zero_le zero_le
        _ ≤ ENNReal.ofReal (s_k ^ ((d : ℝ) * (1 - 1 / p))) * (ENNReal.ofReal C_η * L_ann) := by
            refine mul_le_mul le_rfl (mul_le_mul (ENNReal.ofReal_le_ofReal (by dsimp only [C_η]; linarith))
              (le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
                eLorentzNorm (invFourierTransform (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖))) p q volume)
                (s_k * t) (mul_pos hs_k ht)) zero_le zero_le) zero_le zero_le
        _ = ENNReal.ofReal (s_k ^ ((d : ℝ) * (1 - 1 / p)) * C_η) * L_ann := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_k.le _)]
    rw [hGk_eq]
    refine (eLorentzNorm_invFourierTransform_mul_le hp1 hq ΨkS hHk_int).trans ?_
    refine (mul_le_mul le_rfl hHk_lor zero_le zero_le).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by
      have : 0 ≤ ∫ z : Space d, ‖invFourierTransform (fun ζ => ΨkS ζ) z‖ := integral_nonneg fun _ => norm_nonneg _
      positivity)]
    refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
    split_ifs with hk0
    · -- `0 ≤ k`: rescale `ΨkS` to `Ψ_hi k.toNat`
      let n := k.toNat
      have hk_eq : k = (n : ℤ) := (Int.toNat_of_nonneg hk0).symm
      have hsk_eq : s_k = (2 : ℝ) ^ n := by simp [s_k, hk_eq]
      have hL1_eq : ∫ z : Space d, ‖invFourierTransform (fun ζ => ΨkS ζ) z‖ =
          ∫ z : Space d, ‖invFourierTransform (fun ζ => Ψ_hi n ζ) z‖ := by
        have hift : ∀ z : Space d, invFourierTransform (fun ζ => ΨkS ζ) z =
            (((s_k ^ d : ℝ) : ℂ)) * invFourierTransform (fun ζ => Ψ_hi n ζ) (s_k • z) := by
          intro z
          have h1 : (fun ζ : Space d => ΨkS ζ) = fun ζ => (fun u => Ψ_hi n u) (s_k⁻¹ • ζ) := by
            ext ζ
            change stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ζ‖ * (𝓕 g) ζ =
              stdAnnularCutoff ‖s_k⁻¹ • ζ‖ * (𝓕 g) ((2 : ℝ) ^ n • (s_k⁻¹ • ζ))
            rw [hsk_eq, show (2 : ℝ) ^ (-k) = ((2 : ℝ) ^ n)⁻¹ by rw [hk_eq, zpow_neg, zpow_natCast],
              smul_inv_smul₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
          rw [h1, invFourierTransform_comp_smul _ (inv_pos.mpr hs_k) z, inv_pow, inv_inv, inv_inv]
        have hnorm : (fun z : Space d => ‖invFourierTransform (fun ζ => ΨkS ζ) z‖) =
            fun z => s_k ^ d * ‖invFourierTransform (fun ζ => Ψ_hi n ζ) (s_k • z)‖ := by
          ext z; rw [hift z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs_k.le d)]
        rw [hnorm, MeasureTheory.integral_const_mul]
        have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
        rw [Measure.integral_comp_smul volume (fun y : Space d => ‖invFourierTransform (fun ζ => Ψ_hi n ζ) y‖) s_k,
          hdim, abs_of_pos (inv_pos.mpr (pow_pos hs_k d)), smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (pow_pos hs_k d).ne', one_mul]
      rw [hL1_eq]
      have hpow_hi : (2 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1))) * s_k ^ ((d : ℝ) * (1 - 1 / p)) ≤
          (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [hsk_eq, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hdp : 0 ≤ (n : ℝ) * ((d : ℝ) / p) := by positivity
        have hexp_eq : -((n : ℝ) * ((d : ℝ) + 1)) + (n : ℝ) * ((d : ℝ) * (1 - 1 / p)) =
            -(n : ℝ) - (n : ℝ) * ((d : ℝ) / p) := by ring
        linarith
      calc Kp * (∫ z : Space d, ‖invFourierTransform (fun ζ => Ψ_hi n ζ) z‖) *
            (s_k ^ ((d : ℝ) * (1 - 1 / p)) * C_η)
          ≤ Kp * (C_hi * (2 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1)))) *
              (s_k ^ ((d : ℝ) * (1 - 1 / p)) * C_η) := by gcongr; exact hC_hi_le n
        _ = (Kp * C_hi * C_η) * ((2 : ℝ) ^ (-((n : ℝ) * ((d : ℝ) + 1))) * s_k ^ ((d : ℝ) * (1 - 1 / p))) := by ring
        _ ≤ (Kp * C_hi * C_η) * (2 : ℝ) ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left hpow_hi (by positivity)
    · -- `k < 0`: Young `L^1 * L^1` bound on `ΨkS` + `s_k^{d (1 - 1/p)}` geometric decay!
      have hL1_lo : ∫ z : Space d, ‖invFourierTransform (fun ζ => ΨkS ζ) z‖ ≤ C_lo := by
        have hχk_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d => stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖) :=
          hχ_rad.1.comp (contDiff_id.const_smul ((2 : ℝ) ^ (-k)))
        have hχk_cpt : HasCompactSupport (fun ξ : Space d => stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ξ‖) := by
          refine hasCompactSupport_of_support_subset (isCompact_closedBall (0 : Space d) (4 * s_k)) fun ξ hne => ?_
          have hmem := hχ_tsupp (subset_tsupport stdAnnularCutoff hne)
          rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)] at hmem
          rw [Metric.mem_closedBall, dist_zero_right]
          have := mul_le_mul_of_nonneg_left hmem.2 hs_k.le
          rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul] at this
          linarith
        let χkS : 𝓢(Space d, ℂ) := compactSupportToSchwartz _ hχk_sm hχk_cpt
        have hconv : ∀ z : Space d, invFourierTransform (fun ζ => ΨkS ζ) z =
            ∫ y : Space d, invFourierTransform (fun ζ => χkS ζ) (z - y) * g y := by
          intro z
          have h1 := invFourierTransform_mul_eq_conv χkS (𝓕 g).integrable z
          have h2 : invFourierTransform (fun ζ => (𝓕 g) ζ) = fun y => g y := by
            ext y
            rw [invFourierTransform_eq_fourierInv, ← SchwartzMap.fourierInv_coe]
            change (𝓕⁻ (𝓕 g)) y = g y
            rw [FourierPair.fourierInv_fourier_eq]
          rw [h2] at h1
          exact h1
        have hK_L1 : ∫ z : Space d, ‖invFourierTransform (fun ζ => χkS ζ) z‖ =
            ∫ z : Space d, ‖invFourierTransform (fun ζ => χS ζ) z‖ := by
          have hift : ∀ z : Space d, invFourierTransform (fun ζ => χkS ζ) z =
              (((s_k ^ d : ℝ) : ℂ)) * invFourierTransform (fun ζ => χS ζ) (s_k • z) := by
            intro z
            have h1 : (fun ζ : Space d => χkS ζ) = fun ζ => (fun u => χS u) (s_k⁻¹ • ζ) := by
              ext ζ
              change stdAnnularCutoff ‖(2 : ℝ) ^ (-k) • ζ‖ = stdAnnularCutoff ‖s_k⁻¹ • ζ‖
              rw [show (2 : ℝ) ^ (-k) = s_k⁻¹ from zpow_neg 2 k]
            rw [h1, invFourierTransform_comp_smul (fun u => χS u) (inv_pos.mpr hs_k) z, inv_pow, inv_inv, inv_inv]
          have hnorm : (fun z : Space d => ‖invFourierTransform (fun ζ => χkS ζ) z‖) =
              fun z => s_k ^ d * ‖invFourierTransform (fun ζ => χS ζ) (s_k • z)‖ := by
            ext z; rw [hift z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs_k.le d)]
          rw [hnorm, MeasureTheory.integral_const_mul]
          have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
          rw [Measure.integral_comp_smul volume (fun y : Space d => ‖invFourierTransform (fun ζ => χS ζ) y‖) s_k,
            hdim, abs_of_pos (inv_pos.mpr (pow_pos hs_k d)), smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos hs_k d).ne', one_mul]
        have hprod_int : Integrable (fun p : Space d × Space d =>
            ‖invFourierTransform (fun ζ => χkS ζ) (p.1 - p.2)‖ * ‖g p.2‖) (volume.prod volume) := by
          have hK_int : Integrable (fun z : Space d => ‖invFourierTransform (fun ζ => χkS ζ) z‖) volume := by
            have heq : (fun z : Space d => ‖invFourierTransform (fun ζ => χkS ζ) z‖) = fun z => ‖(𝓕⁻ χkS) z‖ := by
              ext z; rw [invFourierTransform_eq_fourierInv]; congr 1
              exact (congrFun (SchwartzMap.fourierInv_coe χkS) z).symm
            rw [heq]; exact (𝓕⁻ χkS).integrable.norm
          have heq_m : MeasurePreserving (fun p : Space d × Space d => (p.1 - p.2, p.2))
              (volume.prod volume) (volume.prod volume) :=
            MeasureTheory.measurePreserving_sub_prod volume volume
          have h1 := hK_int.mul_prod (g.integrable (μ := volume)).norm
          exact (heq_m.integrable_comp h1.aestronglyMeasurable).mpr h1
        have hift_int : Integrable (fun z : Space d => ‖invFourierTransform (fun ζ => ΨkS ζ) z‖) volume := by
          have heq : (fun z : Space d => ‖invFourierTransform (fun ζ => ΨkS ζ) z‖) = fun z => ‖(𝓕⁻ ΨkS) z‖ := by
            ext z; rw [invFourierTransform_eq_fourierInv]; congr 1
            exact (congrFun (SchwartzMap.fourierInv_coe ΨkS) z).symm
          rw [heq]; exact (𝓕⁻ ΨkS).integrable.norm
        calc ∫ z : Space d, ‖invFourierTransform (fun ζ => ΨkS ζ) z‖
            ≤ ∫ z : Space d, ∫ y : Space d, ‖invFourierTransform (fun ζ => χkS ζ) (z - y)‖ * ‖g y‖ := by
              refine MeasureTheory.integral_mono hift_int hprod_int.integral_prod_left fun z => ?_
              rw [hconv z]
              calc ‖∫ y : Space d, invFourierTransform (fun ζ => χkS ζ) (z - y) * g y‖
                  ≤ ∫ y : Space d, ‖invFourierTransform (fun ζ => χkS ζ) (z - y) * g y‖ :=
                    norm_integral_le_integral_norm _
                _ = _ := integral_congr_ae (Eventually.of_forall fun y => norm_mul _ _)
          _ = ∫ y : Space d, ∫ z : Space d, ‖invFourierTransform (fun ζ => χkS ζ) (z - y)‖ * ‖g y‖ :=
              MeasureTheory.integral_integral_swap hprod_int
          _ = (∫ z : Space d, ‖invFourierTransform (fun ζ => χS ζ) z‖) * (∫ y : Space d, ‖g y‖) := by
              have hinner : ∀ y : Space d,
                  ∫ z : Space d, ‖invFourierTransform (fun ζ => χkS ζ) (z - y)‖ * ‖g y‖ =
                    (∫ z : Space d, ‖invFourierTransform (fun ζ => χS ζ) z‖) * ‖g y‖ := fun y => by
                rw [MeasureTheory.integral_mul_const,
                  MeasureTheory.integral_sub_right_eq_self (μ := volume)
                    (fun z : Space d => ‖invFourierTransform (fun ζ => χkS ζ) z‖) y, hK_L1]
              simp_rw [hinner, MeasureTheory.integral_const_mul]
          _ ≤ C_lo := by dsimp only [C_lo]; linarith
      have hk_neg : k ≤ -1 := by omega
      let m := (-k - 1).toNat
      have hsk_le : s_k ^ ((d : ℝ) * (1 - 1 / p)) ≤
          ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) ^ m := by
        have hk_m : k = -((m : ℤ) + 1) := by omega
        have hsk_eq : s_k = (2 : ℝ) ^ (-((m : ℝ) + 1)) := by
          simp only [s_k, hk_m]
          rw [← Real.rpow_intCast (2 : ℝ) (-((m : ℤ) + 1))]
          congr 1; push_cast; ring
        rw [hsk_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) m,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        nlinarith
      calc Kp * (∫ z : Space d, ‖invFourierTransform (fun ζ => ΨkS ζ) z‖) *
            (s_k ^ ((d : ℝ) * (1 - 1 / p)) * C_η)
          ≤ Kp * C_lo * (((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) ^ m * C_η) := by gcongr
        _ = (Kp * C_lo * C_η) * ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) ^ m := by ring
  -- Combine via `eLorentzNorm_tsum_geom_le`!
  let seq : ℕ → Space d → ℂ := fun m =>
    if m % 2 = 0 then G_k ((m / 2 : ℕ) : ℤ) else G_k (-((m / 2 + 1 : ℕ) : ℤ))
  have hseq_bound : ∀ m : ℕ, eLorentzNorm (seq m) p q volume ≤
      ENNReal.ofReal (ρ ^ m) * (ENNReal.ofReal C_unit * L_ann) := by
    intro m
    dsimp only [seq]
    split_ifs with hm
    · have hk := hGk_bound ((m / 2 : ℕ) : ℤ)
      rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast] at hk
      refine hk.trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le m)]
      refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
      have hm_eq : m = 2 * (m / 2) := by omega
      have hρ_pow : ρ ^ m = ρ₀ ^ (m / 2) := by
        conv_lhs => rw [hm_eq]
        rw [pow_mul, Real.sq_sqrt hρ₀_pos.le]
      have h2_le : (2 : ℝ) ^ (-((m / 2 : ℕ) : ℝ)) ≤ ρ₀ ^ (m / 2) := by
        have h1 : (2 : ℝ) ^ (-((m / 2 : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ (m / 2) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
        rw [h1]
        exact pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
      have h1le : (1 : ℝ) ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_lt1.le
      have hmax_nn : 0 ≤ max (Kp * C_hi * C_η) (Kp * C_lo * C_η) := by positivity
      have hpow_nn : 0 ≤ ρ₀ ^ (m / 2) := pow_nonneg hρ₀_pos.le _
      rw [hρ_pow]
      calc (Kp * C_hi * C_η) * (2 : ℝ) ^ (-((m / 2 : ℕ) : ℝ))
          ≤ (max (Kp * C_hi * C_η) (Kp * C_lo * C_η)) * ρ₀ ^ (m / 2) :=
            mul_le_mul (le_max_left _ _) h2_le (by positivity) (by positivity)
        _ = (max (Kp * C_hi * C_η) (Kp * C_lo * C_η)) * (1 * ρ₀ ^ (m / 2)) := by ring
        _ ≤ (max (Kp * C_hi * C_η) (Kp * C_lo * C_η)) * (ρ⁻¹ * ρ₀ ^ (m / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1le hpow_nn) hmax_nn
        _ = ρ₀ ^ (m / 2) * C_unit := by dsimp only [C_unit]; ring
    · have hneg : ¬ (0 ≤ (-((m / 2 + 1 : ℕ) : ℤ))) := by omega
      have hk := hGk_bound (-((m / 2 + 1 : ℕ) : ℤ))
      rw [if_neg hneg] at hk
      have hnat : (-(-((m / 2 + 1 : ℕ) : ℤ)) - 1).toNat = m / 2 := by omega
      rw [hnat] at hk
      refine hk.trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le m)]
      refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      have hρ_pow : ρ ^ m = ρ₀ ^ (m / 2) * ρ := by
        conv_lhs => rw [hm_eq]
        rw [pow_succ, pow_mul, Real.sq_sqrt hρ₀_pos.le]
      have h2_le : ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) ^ (m / 2) ≤ ρ₀ ^ (m / 2) :=
        pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
      rw [hρ_pow]
      calc (Kp * C_lo * C_η) * ((2 : ℝ) ^ (-((d : ℝ) * (1 - 1 / p)))) ^ (m / 2)
          ≤ (max (Kp * C_hi * C_η) (Kp * C_lo * C_η)) * ρ₀ ^ (m / 2) :=
            mul_le_mul (le_max_right _ _) h2_le (by positivity) (by positivity)
        _ = (ρ₀ ^ (m / 2) * ρ) * ((max (Kp * C_hi * C_η) (Kp * C_lo * C_η)) * ρ⁻¹) := by
            have hne : ρ ≠ 0 := hρ_pos.ne'
            field_simp
        _ = (ρ₀ ^ (m / 2) * ρ) * C_unit := rfl
  have hres := h_geom seq F (ENNReal.ofReal C_unit * L_ann) hF_dom hseq_bound
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hC_geom_pos.le] at hres

private lemma bound_L3_le_L4
    (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (p : ℝ) (hp1 : 1 < p) (_hpc : p < pCrit d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0)
    (q : ℝ≥0∞) (hq : ENNReal.ofReal p ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        let μ_w : Measure ℝ :=
          volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
        (⨆ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
            eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume) ≤
          ENNReal.ofReal C *
            ⨆ t ∈ Ioi (0 : ℝ),
              eLorentzNorm
                (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
                p q μ_w := by
  have hp : 0 < p := lt_trans zero_lt_one hp1
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  obtain ⟨C_dyad, hC_dyad_pos, h_dyad⟩ := bound_L3_le_stdAnnular d hd p hp1 part g q hq
  obtain ⟨n, a, γ, ha_pos, hγ_props, h_part⟩ :=
    exists_phi_dilation_partition d φ hφ_smooth hφ_supp hφ_ne
  have h_each_prof : ∀ j : Fin n, ∃ C_j : ℝ, 0 < C_j ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        let μ_w : Measure ℝ :=
          volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
        (⨆ s ∈ Ioi (0 : ℝ),
          eLorentzNorm
            (invFourierTransform (fun ζ =>
              (((‖ζ‖ ^ sDecay d : ℝ) : ℂ) * γ j ‖ζ‖ * φ ‖ζ‖) * m₀ (s * ‖ζ‖)))
            p q volume) ≤
        ENNReal.ofReal C_j *
          (⨆ t ∈ Ioi (0 : ℝ),
            eLorentzNorm
              (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
              p q μ_w) :=
    fun j => single_radial_profile_le_L4 d hd hSig p hp1 φ hφ_smooth hφ_cpt hφ_supp
      (γ j) (hγ_props j).1 (hγ_props j).2.1 (hγ_props j).2.2 q hq
  choose C_prof hC_prof_pos hC_prof_le using h_each_prof
  obtain ⟨C_sum_base, hC_sum1, h_sum_le⟩ := eLorentzNorm_finset_sum_le hp hq0
  let C_sum : ℝ := C_sum_base ^ n
  have hC_sum_pos : 0 < C_sum := pow_pos (lt_of_lt_of_le zero_lt_one hC_sum1) n
  let C_ann : ℝ := 1 + C_sum * ∑ j : Fin n, (a j) ^ ((d : ℝ) / p - (d : ℝ)) * C_prof j
  have hC_ann_pos : 0 < C_ann := by
    refine add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hC_sum_pos.le ?_)
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (ha_pos j).le _) (hC_prof_pos j).le
  refine ⟨C_dyad * C_ann, mul_pos hC_dyad_pos hC_ann_pos, fun m₀ hm₀_meas hm₀_bdd => ?_⟩
  obtain ⟨M_raw, hM_raw⟩ := hm₀_bdd
  let M₀ : ℝ := max M_raw 0
  have hm₀_le : ∀ r : ℝ, ‖m₀ r‖ ≤ M₀ := fun r => (hM_raw r).trans (le_max_left _ _)
  let μ_w : Measure ℝ :=
    volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
  set L4 := ⨆ t ∈ Ioi (0 : ℝ),
    eLorentzNorm (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u) p q μ_w
  have h_ann_le : (⨆ s ∈ Ioi (0 : ℝ),
      eLorentzNorm (invFourierTransform (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖)))
        p q volume) ≤ ENNReal.ofReal C_ann * L4 := by
    refine iSup₂_le fun s (hs : 0 < s) => ?_
    let ψ_j : Fin n → ℝ → ℂ := fun j u => ((u ^ sDecay d : ℝ) : ℂ) * γ j u * φ u
    have hψ_j_props : ∀ j : Fin n,
        ContDiff ℝ (∞ : WithTop ℕ∞) (ψ_j j) ∧ HasCompactSupport (ψ_j j) ∧
          tsupport (ψ_j j) ⊆ Ioi (0 : ℝ) := by
      intro j
      have hγ_j := hγ_props j
      have h_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (ψ_j j) := by
        rw [contDiff_iff_contDiffAt]; intro u
        by_cases hu : u ≠ 0
        · exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp u
            (contDiffAt_id.rpow_const_of_ne hu)).mul hγ_j.1.contDiffAt).mul hφ_smooth.contDiffAt
        · push_neg at hu; subst hu
          have h0_not : (0 : ℝ) ∉ tsupport (γ j) := fun h0 => lt_irrefl (0 : ℝ) (hγ_j.2.2 h0)
          have hev : ψ_j j =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℂ) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (γ j))ᶜ, (isClosed_tsupport (γ j)).isOpen_compl.mem_nhds h0_not,
               fun v hv => by simp [ψ_j, apply_eq_zero_of_not_mem_tsupport hv]⟩
          exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
      have h_supp : ∀ u : ℝ, ψ_j j u ≠ 0 → u ∈ tsupport (γ j) := fun u hne => by
        by_contra hnot
        simp [ψ_j, apply_eq_zero_of_not_mem_tsupport hnot] at hne
      exact ⟨h_sm, hasCompactSupport_of_support_subset hγ_j.2.1 h_supp,
        (closure_minimal (fun u hu => h_supp u (Function.mem_support.mp hu)) (isClosed_tsupport (γ j))).trans hγ_j.2.2⟩
    let H_j : Fin n → Space d → ℂ := fun j ζ =>
      ψ_j j ‖a j • ζ‖ * m₀ ((s / a j) * ‖a j • ζ‖)
    have h_decomp_x : ∀ x : Space d,
        invFourierTransform (fun ζ => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖)) x =
          ∑ j : Fin n, invFourierTransform (H_j j) x := by
      intro x
      have h_pt : (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖) * ePhase (inner ℝ x ζ)) =
          fun ζ : Space d => ∑ j : Fin n, (H_j j ζ * ePhase (inner ℝ x ζ)) := by
        ext ζ
        rw [h_part ‖ζ‖, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [H_j, ψ_j]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha_pos j)]
        have harg : (s / a j) * (a j * ‖ζ‖) = s * ‖ζ‖ := by
          have hne : a j ≠ 0 := (ha_pos j).ne'
          field_simp
        rw [harg]
      have h_int_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun ζ : Space d => H_j j ζ * ePhase (inner ℝ x ζ)) volume := by
        intro j _
        have hrad := radial_profile_contDiff_cpt (d := d) (hψ_j_props j).1 (hψ_j_props j).2.1
          (hψ_j_props j).2.2
        let ΨSch : SchwartzMap (Space d) ℂ := hrad.2.toSchwartzMap hrad.1
        have hΨ_dil_int : Integrable (fun ζ : Space d => ΨSch (a j • ζ)) volume := by
          let e_a : Space d ≃ᵐ Space d :=
            (Homeomorph.smul (Units.mk0 (a j) (ha_pos j).ne')).toMeasurableEquiv
          have he_coe : (e_a : Space d → Space d) = (a j • ·) := by
            ext ζ; simp [e_a, Units.smul_def]
          have h_map : Integrable (fun ω_v : Space d => ΨSch ω_v) (Measure.map e_a volume) := by
            rw [he_coe, Measure.map_addHaar_smul volume (ha_pos j).ne']
            exact ΨSch.integrable.smul_measure ENNReal.ofReal_ne_top
          exact e_a.measurableEmbedding.integrable_map_iff.mp h_map
        refine (hΨ_dil_int.norm.mul_const M₀).mono' ?_ ?_
        · exact ((hΨ_dil_int.aestronglyMeasurable).mul
            (hm₀_meas.comp (measurable_const.mul
              (continuous_norm.comp (continuous_const_smul (a j))).measurable)).aestronglyMeasurable).mul
            (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
        · filter_upwards with ζ
          dsimp only [H_j]
          rw [norm_mul, norm_mul, norm_ePhase, mul_one]
          exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
      unfold invFourierTransform
      rw [h_pt, integral_finsetSum Finset.univ h_int_j]
    rw [funext h_decomp_x]
    calc
      eLorentzNorm (fun x : Space d => ∑ j : Fin n, invFourierTransform (H_j j) x) p q volume
        ≤ ENNReal.ofReal C_sum * ∑ j : Fin n,
            eLorentzNorm (invFourierTransform (H_j j)) p q volume := by
          simpa [C_sum] using h_sum_le (Finset.univ : Finset (Fin n)) (fun j => invFourierTransform (H_j j)) volume
      _ ≤ ENNReal.ofReal C_sum * ∑ j : Fin n,
            (ENNReal.ofReal ((a j) ^ ((d : ℝ) / p - (d : ℝ))) *
              (ENNReal.ofReal (C_prof j) * L4)) := by
          refine mul_le_mul le_rfl (Finset.sum_le_sum fun j _ => ?_) zero_le zero_le
          have haj : 0 < a j := ha_pos j
          have hsj : 0 < s / a j := div_pos hs haj
          have h_ift : invFourierTransform (H_j j) = fun x : Space d =>
              ((((a j) ^ d)⁻¹ : ℝ) : ℂ) *
                invFourierTransform (fun ζ : Space d => ψ_j j ‖ζ‖ * m₀ ((s / a j) * ‖ζ‖))
                  ((a j)⁻¹ • x) := by
            ext x
            exact invFourierTransform_comp_smul
              (fun ζ : Space d => ψ_j j ‖ζ‖ * m₀ ((s / a j) * ‖ζ‖)) haj x
          rw [h_ift, eLorentzNorm_const_mul _ _ hp q volume,
            eLorentzNorm_comp_smul _ (inv_pos.mpr haj) hp q, ← mul_assoc]
          have h_coeff : ENNReal.ofReal ‖((((a j) ^ d)⁻¹ : ℝ) : ℂ)‖ *
              ENNReal.ofReal ((a j)⁻¹ ^ (-(d : ℝ) / p)) =
              ENNReal.ofReal ((a j) ^ ((d : ℝ) / p - (d : ℝ))) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos haj d)),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg haj.le d))]
            congr 1
            rw [← Real.rpow_natCast (a j) d, ← Real.rpow_neg haj.le (d : ℝ),
              Real.inv_rpow haj.le, ← Real.rpow_neg haj.le, ← Real.rpow_add haj]
            congr 1
            ring
          rw [h_coeff]
          refine mul_le_mul le_rfl ?_ zero_le zero_le
          exact (le_iSup₂ (s / a j) hsj).trans (hC_prof_le j m₀ hm₀_meas ⟨M_raw, hM_raw⟩)
      _ ≤ ENNReal.ofReal C_ann * L4 := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← mul_assoc]
          refine mul_le_mul ?_ le_rfl zero_le zero_le
          have h_coe : ENNReal.ofReal C_sum * ∑ j : Fin n,
              ENNReal.ofReal ((a j) ^ ((d : ℝ) / p - (d : ℝ))) * ENNReal.ofReal (C_prof j) =
              ENNReal.ofReal (C_sum * ∑ j : Fin n,
                (a j) ^ ((d : ℝ) / p - (d : ℝ)) * C_prof j) := by
            rw [ENNReal.ofReal_mul hC_sum_pos.le]
            congr 1
            rw [ENNReal.ofReal_sum_of_nonneg]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ha_pos j).le _)]
            · intro j _
              exact mul_nonneg (Real.rpow_nonneg (ha_pos j).le _) (hC_prof_pos j).le
          rw [h_coe]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C_ann]; linarith)
  calc
    (⨆ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ ((d : ℝ) / p)) *
          eLorentzNorm (radialMultiplierDilatedOp m₀ t g) p q volume)
      ≤ ENNReal.ofReal C_dyad *
          (⨆ s ∈ Ioi (0 : ℝ),
            eLorentzNorm (invFourierTransform (fun ζ : Space d => stdAnnularCutoff ‖ζ‖ * m₀ (s * ‖ζ‖)))
              p q volume) :=
        h_dyad m₀ hm₀_meas ⟨M_raw, hM_raw⟩
    _ ≤ ENNReal.ofReal C_dyad * (ENNReal.ofReal C_ann * L4) :=
        mul_le_mul le_rfl h_ann_le zero_le zero_le
    _ = ENNReal.ofReal (C_dyad * C_ann) * L4 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_dyad_pos.le]

private lemma bound_L4_le_L1
    (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    (p : ℝ) (hp1 : 1 < p) (_hpc : p < pCrit d)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0)
    (q : ℝ≥0∞) (hq : ENNReal.ofReal p ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        let μ_w : Measure ℝ :=
          volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
        (⨆ t ∈ Ioi (0 : ℝ),
          eLorentzNorm
            (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u)
            p q μ_w) ≤
          ENNReal.ofReal C * radialMultiplierOpNorm d m₀ p q := by
  have hp : 0 < p := by linarith
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  obtain ⟨b_pos, b_neg, hb_pos_sm, hb_neg_sm, hsig_eq, hsig_deriv, _⟩ := hSig
  -- Construct smooth cutoff `χ₁ ∈ C_c^∞((0, ∞))` equal to `1` on `tsupport φ`
  obtain ⟨ρ₀, hφ₀_ne⟩ := hφ_ne
  have hne_supp : (tsupport φ).Nonempty := ⟨ρ₀, subset_tsupport φ hφ₀_ne⟩
  obtain ⟨ρ_min, hmin_mem, hmin_le⟩ := hφ_cpt.exists_isMinOn hne_supp continuousOn_id
  obtain ⟨ρ_max, hmax_mem, hmax_ge⟩ := hφ_cpt.exists_isMaxOn hne_supp continuousOn_id
  have hρ_min : 0 < ρ_min := hφ_supp hmin_mem
  have hρ_le : ρ_min ≤ ρ_max := hmin_le hmax_mem
  have hρ_max : 0 < ρ_max := lt_of_lt_of_le hρ_min hρ_le
  let χ₁ : ℝ → ℂ := fun ρ =>
    ((Real.smoothTransition ((2 / ρ_min) * (ρ - ρ_min / 2)) *
      Real.smoothTransition ((1 / ρ_max) * (2 * ρ_max - ρ)) : ℝ) : ℂ)
  have hχ₁_sm : ContDiff ℝ (∞ : WithTop ℕ∞) χ₁ :=
    Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))
  have hχ₁_tsupp : tsupport χ₁ ⊆ Icc (ρ_min / 2) (2 * ρ_max) := by
    refine closure_minimal (fun ρ hne => ?_) isClosed_Icc
    replace hne : χ₁ ρ ≠ 0 := Function.mem_support.mp hne
    constructor
    · by_contra hlt
      push_neg at hlt
      have h0 : Real.smoothTransition ((2 / ρ_min) * (ρ - ρ_min / 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      simp [χ₁, h0] at hne
    · by_contra hgt
      push_neg at hgt
      have h0 : Real.smoothTransition ((1 / ρ_max) * (2 * ρ_max - ρ)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
      rw [one_div] at h0
      simp [χ₁, h0] at hne
  have hχ₁_cpt : HasCompactSupport χ₁ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ₁) hχ₁_tsupp
  have hχ₁_supp_pos : tsupport χ₁ ⊆ Ioi (0 : ℝ) :=
    hχ₁_tsupp.trans fun ρ hρ => lt_of_lt_of_le (half_pos hρ_min) hρ.1
  have hχ₁_one : ∀ ρ ∈ tsupport φ, χ₁ ρ = 1 := by
    intro ρ hρ
    have hge : ρ_min ≤ ρ := hmin_le hρ
    have hle : ρ ≤ ρ_max := hmax_ge hρ
    have h1 : 1 ≤ (2 / ρ_min) * (ρ - ρ_min / 2) := by
      calc (1 : ℝ) = (2 / ρ_min) * (ρ_min / 2) := by field_simp [hρ_min.ne']
        _ ≤ (2 / ρ_min) * (ρ - ρ_min / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 1 ≤ (1 / ρ_max) * (2 * ρ_max - ρ) := by
      calc (1 : ℝ) = (1 / ρ_max) * ρ_max := by field_simp [hρ_max.ne']
        _ ≤ (1 / ρ_max) * (2 * ρ_max - ρ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp only [χ₁]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
      mul_one, Complex.ofReal_one]
  -- Sphere surface area `ω_sph > 0`
  have : Nontrivial (Space d) := nontrivial_space_of_le hd
  let ω_sph : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
  have hω_fin : (volume : Measure (Space d)).toSphere univ ≠ ⊤ := (measure_lt_top _ _).ne
  have hω_ne0 : (volume : Measure (Space d)).toSphere univ ≠ 0 := by
    intro h0
    exact (Measure.toSphere_ne_zero (μ := (volume : Measure (Space d))))
      ((Measure.measure_univ_eq_zero (μ := (volume : Measure (Space d)).toSphere)).mp h0)
  have hω_pos : 0 < ω_sph := ENNReal.toReal_pos hω_ne0 hω_fin
  -- Uniform IBP for `a_hi(ρ) = ρ^{s - (d - 1)} * χ₁(ρ)` and `b_±(r * ρ)` (`r ≥ 1`)
  let N : ℕ := d + 2
  let a_hi : ℝ → ℂ := fun ρ => ((ρ ^ (sDecay d - ((d : ℝ) - 1)) : ℝ) : ℂ) * χ₁ ρ
  have ha_hi_sm : ContDiff ℝ (∞ : WithTop ℕ∞) a_hi := by
    rw [contDiff_iff_contDiffAt]; intro ρ
    by_cases hρ : ρ ≠ 0
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (contDiffAt_id.rpow_const_of_ne hρ)).mul
        hχ₁_sm.contDiffAt
    · push_neg at hρ; subst hρ
      have h0 : (0 : ℝ) ∉ tsupport χ₁ := fun h => lt_irrefl (0 : ℝ) (hχ₁_supp_pos h)
      have hev : a_hi =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport χ₁).isOpen_compl.mem_nhds h0] with u hu
        simp [a_hi, apply_eq_zero_of_not_mem_tsupport hu]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have ha_hi_supp : tsupport a_hi ⊆ Ioi (0 : ℝ) :=
    (closure_minimal (fun ρ hne => subset_tsupport χ₁ fun h0 => (Function.mem_support.mp hne) (by simp [a_hi, h0]))
      (isClosed_tsupport χ₁)).trans hχ₁_supp_pos
  have ha_hi_cpt : HasCompactSupport a_hi :=
    hχ₁_cpt.of_isClosed_subset (isClosed_tsupport a_hi)
      (closure_minimal (fun ρ hne => subset_tsupport χ₁ fun h0 => (Function.mem_support.mp hne) (by simp [a_hi, h0]))
        (isClosed_tsupport χ₁))
  obtain ⟨C_bp, hC_bp_pos, h_bp⟩ := uniform_ibp_b_dilation N hb_pos_sm
    (fun j => let ⟨C, hC, h⟩ := hsig_deriv j; ⟨C, hC, fun v hv => (h v hv).1⟩)
    ha_hi_sm ha_hi_cpt ha_hi_supp
  obtain ⟨C_bn, hC_bn_pos, h_bn⟩ := uniform_ibp_b_dilation N hb_neg_sm
    (fun j => let ⟨C, hC, h⟩ := hsig_deriv j; ⟨C, hC, fun v hv => (h v hv).2⟩)
    ha_hi_sm ha_hi_cpt ha_hi_supp
  -- Decay for `χ₁` (used on `‖x‖ ≤ 1`)
  let χ₁_S : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D χ₁ hχ₁_sm hχ₁_cpt
  obtain ⟨C_lo0, hC_lo0⟩ := (𝓕⁻ χ₁_S).decay' 0 0
  obtain ⟨C_loN, hC_loN⟩ := (𝓕⁻ χ₁_S).decay' N 0
  let C_lo_raw : ℝ := (2 : ℝ) ^ N * (max C_lo0 0 + max C_loN 0 + 1)
  have hC_lo_bound : ∀ v : ℝ, ‖∫ ρ : ℝ, χ₁ ρ * ePhase (v * ρ)‖ ≤ C_lo_raw * (1 + |v|) ^ (-(N : ℝ)) := by
    intro v
    change ‖∫ ρ : ℝ, χ₁_S ρ * ePhase (v * ρ)‖ ≤ _
    rw [← fourierInv_1D_eq χ₁_S v]
    have h0 : ‖(𝓕⁻ χ₁_S) v‖ ≤ max C_lo0 0 := by
      have := hC_lo0 v; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hN : |v| ^ N * ‖(𝓕⁻ χ₁_S) v‖ ≤ max C_loN 0 := by
      have := hC_loN v; simp only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hpow_le : (1 + |v|) ^ N ≤ (2 : ℝ) ^ N * (1 + |v| ^ N) := by
      have h1 : 1 + |v| ≤ 2 * max 1 |v| := by
        calc 1 + |v| ≤ max 1 |v| + max 1 |v| := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max 1 |v| := (two_mul _).symm
      calc (1 + |v|) ^ N ≤ (2 * max 1 |v|) ^ N := pow_le_pow_left₀ (by linarith [abs_nonneg v]) h1 N
        _ = (2 : ℝ) ^ N * (max 1 |v|) ^ N := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ N * (1 + |v| ^ N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (1 : ℝ) |v| with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg v) N]
    have h1v_pos : 0 < (1 + |v|) ^ N := by positivity
    have hmul : ‖(𝓕⁻ χ₁_S) v‖ * (1 + |v|) ^ N ≤ C_lo_raw := by
      rw [mul_comm]
      calc (1 + |v|) ^ N * ‖(𝓕⁻ χ₁_S) v‖
          ≤ ((2 : ℝ) ^ N * (1 + |v| ^ N)) * ‖(𝓕⁻ χ₁_S) v‖ :=
            mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ N * (‖(𝓕⁻ χ₁_S) v‖ + |v| ^ N * ‖(𝓕⁻ χ₁_S) v‖) := by ring
        _ ≤ C_lo_raw := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdiv := (le_div_iff₀ h1v_pos).mpr hmul
    rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + |v|) N,
      ← Real.rpow_neg (by linarith [abs_nonneg v])] at hdiv
    exact hdiv
  -- Build radial test function `Ψ(ξ) = φ ‖ξ‖`
  have hΨ_rad := radial_profile_contDiff_cpt (d := d) hφ_smooth hφ_cpt hφ_supp
  let f_Ψ : 𝓢(Space d, ℂ) := FourierTransformInv.fourierInv (compactSupportToSchwartz (fun ξ => φ ‖ξ‖) hΨ_rad.1 hΨ_rad.2)
  have hf_Ψ_fin : eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume < ⊤ :=
    f_Ψ.eLpNorm_lt_top (ENNReal.ofReal p) volume
  let N_Ψ : ℝ := (eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume).toReal
  -- Kernel constant `C_ker` for `‖fourierTransform G_u x‖`
  let C_ker : ℝ := max (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N)
    (ω_sph⁻¹ * (2 : ℝ) ^ sDecay d * (C_bp + C_bn)) + 1
  have hC_ker_pos : 0 < C_ker := by
    have : 0 ≤ max (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N)
      (ω_sph⁻¹ * (2 : ℝ) ^ sDecay d * (C_bp + C_bn)) :=
      le_trans (by positivity) (le_max_right _ _)
    dsimp only [C_ker]; linarith
  obtain ⟨A_sch, B_sch, hA_nn, hB_nn, hA_le, hB_le⟩ := radialHankelKernel_schur_bounds d hd
  let Kp : ℝ := 2 * ((1 - (2 : ℝ) ^ (1 - p))⁻¹) ^ (1 / p)
  have hKp_pos : 0 < Kp := by
    have hq1 : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr
        (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
    have : 0 < (1 - (2 : ℝ) ^ (1 - p))⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    positivity
  let C_sch : ℝ := Kp * (C_ker * B_sch) ^ (1 - 1 / p) * (C_ker * A_sch) ^ (1 / p) + 1
  have hC_sch_pos : 0 < C_sch := by
    have : 0 ≤ Kp * (C_ker * B_sch) ^ (1 - 1 / p) * (C_ker * A_sch) ^ (1 / p) := by positivity
    dsimp only [C_sch]; linarith
  let C_tot : ℝ := C_sch * (N_Ψ + 1)
  have hC_tot_pos : 0 < C_tot := mul_pos hC_sch_pos (by linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume)])
  refine ⟨C_tot, hC_tot_pos, fun m₀ hm₀_meas hm₀_bdd => ?_⟩
  obtain ⟨M_raw, hM_raw⟩ := hm₀_bdd
  let M₀ : ℝ := max M_raw 0
  have hm₀_le : ∀ r : ℝ, ‖m₀ r‖ ≤ M₀ := fun r => (hM_raw r).trans (le_max_left _ _)
  let μ_w : Measure ℝ :=
    volume.withDensity (fun u : ℝ => ENNReal.ofReal ((1 + |u|) ^ ((d : ℝ) - 1)))
  haveI : SigmaFinite μ_w := sigmaFinite_withDensity_of_continuous le_rfl
    ((continuous_const.add continuous_abs).rpow_const fun u => Or.inl (ne_of_gt (by show (0 : ℝ) < 1 + |u|; linarith [abs_nonneg u])))
  refine iSup₂_le fun t (ht : 0 < t) => ?_
  let V : Space d → ℂ := fun ξ => φ ‖ξ‖ * m₀ (t * ‖ξ‖)
  let ΨS : 𝓢(Space d, ℂ) := compactSupportToSchwartz (fun ξ => φ ‖ξ‖) hΨ_rad.1 hΨ_rad.2
  have hV_int : Integrable V volume := by
    refine (ΨS.integrable.norm.mul_const M₀).mono'
      (ΨS.continuous.aestronglyMeasurable.mul
        (hm₀_meas.comp (continuous_const.mul continuous_norm).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    change ‖φ ‖ξ‖ * m₀ (t * ‖ξ‖)‖ ≤ ‖φ ‖ξ‖‖ * M₀
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hm₀_le _) (norm_nonneg _)
  let K : Space d → ℂ := invFourierTransform V
  have hK_cont : Continuous K := continuous_invFourierTransform hV_int
  have hK_bdd : ∀ x : Space d, ‖K x‖ ≤ ∫ ξ : Space d, ‖V ξ‖ := fun x => by
    calc ‖K x‖ ≤ ∫ ξ : Space d, ‖V ξ * ePhase (inner ℝ x ξ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ : Space d, ‖V ξ‖ := integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [norm_mul, norm_ePhase, mul_one])
  -- For each `u : ℝ`, build the radial Schwartz function `G_u(ξ) = ω_sph⁻¹ ‖ξ‖^{-(d-1)} χ₁ ‖ξ‖ e(u ‖ξ‖)`
  have hGF : ∀ u : ℝ,
      ENNReal.ofReal ‖(((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u‖ ≤
        ∫⁻ x : Space d, (ENNReal.ofReal C_ker * radialHankelKernel d x u) * ENNReal.ofReal ‖K x‖ := by
    intro u
    let g_rad : ℝ → ℂ := fun ρ =>
      (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ)) * χ₁ ρ * ePhase (u * ρ)
    have hg_sm : ContDiff ℝ (∞ : WithTop ℕ∞) g_rad := by
      rw [contDiff_iff_contDiffAt]; intro ρ
      by_cases hρ : ρ ≠ 0
      · have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => ω_sph⁻¹ * (r ^ (d - 1))⁻¹) ρ :=
          contDiffAt_const.mul ((contDiffAt_id.pow (d - 1)).inv (pow_ne_zero (d - 1) hρ))
        have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun r : ℝ => ePhase (u * r)) ρ := by
          unfold ePhase
          exact Complex.contDiff_exp.contDiffAt.comp _
            (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (contDiffAt_const.mul contDiffAt_id)))
        exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ h1).mul hχ₁_sm.contDiffAt).mul h2
      · push_neg at hρ; subst hρ
        have h0 : (0 : ℝ) ∉ tsupport χ₁ := fun h => lt_irrefl (0 : ℝ) (hχ₁_supp_pos h)
        have hev : g_rad =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) := by
          filter_upwards [(isClosed_tsupport χ₁).isOpen_compl.mem_nhds h0] with r hr
          simp [g_rad, apply_eq_zero_of_not_mem_tsupport hr]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_supp : tsupport g_rad ⊆ Ioi (0 : ℝ) :=
      (closure_minimal (fun ρ hne => subset_tsupport χ₁ fun h0 => (Function.mem_support.mp hne) (by simp [g_rad, h0]))
        (isClosed_tsupport χ₁)).trans hχ₁_supp_pos
    have hg_cpt : HasCompactSupport g_rad :=
      hχ₁_cpt.of_isClosed_subset (isClosed_tsupport g_rad)
        (closure_minimal (fun ρ hne => subset_tsupport χ₁ fun h0 => (Function.mem_support.mp hne) (by simp [g_rad, h0]))
          (isClosed_tsupport χ₁))
    have hGu_rad := radial_profile_contDiff_cpt (d := d) hg_sm hg_cpt hg_supp
    let GuS : 𝓢(Space d, ℂ) := compactSupportToSchwartz (fun ξ => g_rad ‖ξ‖) hGu_rad.1 hGu_rad.2
    -- Identity 1: `kappa1D φ m₀ t u = ∫ ξ, V ξ * GuS ξ`
    have hVG_int : Integrable (fun ξ : Space d => V ξ * GuS ξ) volume := by
      obtain ⟨BGu, hBGu⟩ := GuS.decay' 0 0
      refine (hV_int.norm.mul_const (max BGu 0)).mono'
        (hV_int.aestronglyMeasurable.mul GuS.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]
      have h1 := hBGu ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
      exact mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (norm_nonneg _)
    have hid1 : kappa1D φ m₀ t u = ∫ ξ : Space d, V ξ * GuS ξ := by
      rw [polar_integral_eq hd hVG_int]
      unfold kappa1D
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      have hρ0 : 0 < ρ := hρ
      have hconst_θ : ∀ θ : Metric.sphere (0 : Space d) 1,
          V (ρ • (θ : Space d)) * GuS (ρ • (θ : Space d)) =
            (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ)) * (φ ρ * χ₁ ρ * m₀ (t * ρ) * ePhase (u * ρ)) := by
        intro θ
        have hnorm : ‖ρ • (θ : Space d)‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere θ, mul_one]
        change φ ‖ρ • (θ : Space d)‖ * m₀ (t * ‖ρ • (θ : Space d)‖) * g_rad ‖ρ • (θ : Space d)‖ = _
        rw [hnorm]; dsimp only [g_rad]; ring
      have h_inner : ∫ θ : Metric.sphere (0 : Space d) 1, V (ρ • (θ : Space d)) * GuS (ρ • (θ : Space d))
          ∂(volume : Measure (Space d)).toSphere =
          ((ω_sph : ℝ) : ℂ) * ((((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ)) * (φ ρ * χ₁ ρ * m₀ (t * ρ) * ePhase (u * ρ))) := by
        simp_rw [hconst_θ]
        rw [MeasureTheory.integral_const, Complex.real_smul, Measure.real_def]
      rw [h_inner, Complex.real_smul]
      have hcancel : ((ρ ^ (d - 1) : ℝ) : ℂ) * (((ω_sph : ℝ) : ℂ) * (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ))) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h1 : ρ ^ (d - 1) * (ω_sph * (ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹)) = 1 := by
          have hne1 : ω_sph ≠ 0 := hω_pos.ne'
          have hne2 : ρ ^ (d - 1) ≠ 0 := (pow_pos hρ0 _).ne'
          field_simp
        rw [h1, Complex.ofReal_one]
      have hφχ : φ ρ * χ₁ ρ = φ ρ := by
        by_cases h0 : φ ρ = 0
        · simp [h0]
        · rw [hχ₁_one ρ (subset_tsupport φ h0), mul_one]
      calc φ ρ * m₀ (t * ρ) * ePhase (u * ρ)
          = 1 * (φ ρ * χ₁ ρ * m₀ (t * ρ) * ePhase (u * ρ)) := by rw [one_mul, hφχ]
        _ = ((ρ ^ (d - 1) : ℝ) : ℂ) * (((ω_sph : ℝ) : ℂ) * (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ))) *
              (φ ρ * χ₁ ρ * m₀ (t * ρ) * ePhase (u * ρ)) := by rw [hcancel]
        _ = _ := by ring
    -- Identity 2: `∫ ξ, V ξ * GuS ξ = ∫ x, fourierTransform (fun ξ => GuS ξ) x * K x`
    have hid2 : ∫ ξ : Space d, V ξ * GuS ξ = ∫ x : Space d, fourierTransform (fun ξ => GuS ξ) x * K x := by
      have hGu_inv : ∀ ξ : Space d, GuS ξ = ∫ x : Space d, fourierTransform (fun ζ => GuS ζ) x * ePhase (inner ℝ x ξ) := by
        intro ξ
        have h1 : (fun x : Space d => fourierTransform (fun ζ => GuS ζ) x * ePhase (inner ℝ x ξ)) =
            fun x => (𝓕 GuS) x * ePhase (inner ℝ ξ x) := by
          ext x; rw [fourierTransform_eq_fourier, real_inner_comm]; rfl
        rw [h1]
        change GuS ξ = invFourierTransform (fun x => (𝓕 GuS) x) ξ
        rw [invFourierTransform_eq_fourierInv, ← SchwartzMap.fourierInv_coe]
        change GuS ξ = (𝓕⁻ (𝓕 GuS)) ξ
        rw [FourierPair.fourierInv_fourier_eq]
      have hFGu_int : Integrable (fun x : Space d => fourierTransform (fun ζ => GuS ζ) x) volume := by
        have heq : (fun x : Space d => fourierTransform (fun ζ => GuS ζ) x) = fun x => (𝓕 GuS) x := by
          ext x; rw [fourierTransform_eq_fourier]; rfl
        rw [heq]; exact (𝓕 GuS).integrable
      have hprod_int : Integrable
          (Function.uncurry fun (ξ x : Space d) => V ξ * (fourierTransform (fun ζ => GuS ζ) x * ePhase (inner ℝ x ξ)))
          (volume.prod volume) := by
        refine (hV_int.norm.mul_prod hFGu_int.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (hV_int.aestronglyMeasurable.comp_fst.mul
            (hFGu_int.aestronglyMeasurable.comp_snd.mul
              (continuous_ePhase.comp (continuous_snd.inner continuous_fst)).aestronglyMeasurable))
        · simp only [Function.uncurry, norm_mul, norm_ePhase, mul_one]; exact le_rfl
      calc ∫ ξ : Space d, V ξ * GuS ξ
          = ∫ ξ : Space d, ∫ x : Space d, V ξ * (fourierTransform (fun ζ => GuS ζ) x * ePhase (inner ℝ x ξ)) := by
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only; rw [hGu_inv ξ, integral_const_mul]
        _ = ∫ x : Space d, ∫ ξ : Space d, V ξ * (fourierTransform (fun ζ => GuS ζ) x * ePhase (inner ℝ x ξ)) :=
            MeasureTheory.integral_integral_swap hprod_int
        _ = ∫ x : Space d, fourierTransform (fun ζ => GuS ζ) x * K x := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            have h1 : (fun ξ : Space d => V ξ * (fourierTransform (fun ζ => GuS ζ) x * ePhase (inner ℝ x ξ))) =
                fun ξ => fourierTransform (fun ζ => GuS ζ) x * (V ξ * ePhase (inner ℝ x ξ)) := by
              ext ξ; ring
            rw [h1, integral_const_mul]; rfl
    -- Pointwise bound on `‖fourierTransform (fun ζ => GuS ζ) x‖` for all `x : Space d`!
    have hFGu_le : ∀ x : Space d,
        ‖fourierTransform (fun ζ => GuS ζ) x‖ ≤
          C_ker * (1 + ‖x‖) ^ (-sDecay d) *
            ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
      intro x
      have hGu_e_int : Integrable (fun ζ : Space d => GuS ζ * ePhase (-inner ℝ ζ x)) volume := by
        refine GuS.integrable.norm.mono'
          (GuS.continuous.aestronglyMeasurable.mul
            (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable)
          (Eventually.of_forall fun ζ => by rw [norm_mul, norm_ePhase, mul_one])
      by_cases hx1 : ‖x‖ ≤ 1
      · -- Small `‖x‖ ≤ 1`: polar integral + Fubini
        have hpol : fourierTransform (fun ζ => GuS ζ) x =
            ((ω_sph⁻¹ : ℝ) : ℂ) * ∫ θ : Metric.sphere (0 : Space d) 1,
              (∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ))
                ∂(volume : Measure (Space d)).toSphere := by
          unfold fourierTransform
          rw [polar_integral_eq hd hGu_e_int]
          have hstep : ∀ ρ ∈ Ioi (0 : ℝ),
              (ρ ^ (d - 1)) • (∫ θ : Metric.sphere (0 : Space d) 1,
                GuS (ρ • (θ : Space d)) * ePhase (-inner ℝ (ρ • (θ : Space d)) x)
                  ∂(volume : Measure (Space d)).toSphere) =
              ((ω_sph⁻¹ : ℝ) : ℂ) * ∫ θ : Metric.sphere (0 : Space d) 1,
                χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ)
                  ∂(volume : Measure (Space d)).toSphere := by
            intro ρ hρ
            have hρ0 : 0 < ρ := hρ
            rw [← integral_smul, ← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
            have hnorm : ‖ρ • (θ : Space d)‖ = ρ := by
              rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere θ, mul_one]
            change ((ρ ^ (d - 1) : ℝ) : ℂ) * (g_rad ‖ρ • (θ : Space d)‖ * ePhase (-inner ℝ (ρ • (θ : Space d)) x)) = _
            rw [hnorm, inner_smul_left, RCLike.conj_to_real]
            dsimp only [g_rad]
            have hph : ePhase (u * ρ) * ePhase (-(ρ * inner ℝ (θ : Space d) x)) =
                ePhase ((u - inner ℝ (θ : Space d) x) * ρ) := by
              rw [← ePhase_add]; congr 1; ring
            have hcancel : ((ρ ^ (d - 1) : ℝ) : ℂ) * (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ)) =
                ((ω_sph⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]
              congr 1
              have hne : ρ ^ (d - 1) ≠ 0 := (pow_pos hρ0 _).ne'
              field_simp
            calc ((ρ ^ (d - 1) : ℝ) : ℂ) *
                  ((((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ) * χ₁ ρ * ePhase (u * ρ)) *
                    ePhase (-(ρ * inner ℝ (θ : Space d) x)))
                = (((ρ ^ (d - 1) : ℝ) : ℂ) * (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ))) *
                    χ₁ ρ * (ePhase (u * ρ) * ePhase (-(ρ * inner ℝ (θ : Space d) x))) := by ring
              _ = _ := by rw [hcancel, hph]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hstep, integral_const_mul]
          congr 1
          have hprod_int : Integrable (Function.uncurry fun (ρ : ℝ) (θ : Metric.sphere (0 : Space d) 1) =>
              χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ))
              (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space d)).toSphere) := by
            have h1 : Integrable (fun ρ : ℝ => ‖χ₁ ρ‖) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
              (χ₁_S.integrable.norm).integrableOn
            have h2 : Integrable (fun _ : Metric.sphere (0 : Space d) 1 => (1 : ℝ))
                (volume : Measure (Space d)).toSphere := integrable_const 1
            have h12 : Integrable (fun p : ℝ × Metric.sphere (0 : Space d) 1 => ‖χ₁ p.1‖)
                (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Space d)).toSphere) := by
              simpa using h1.mul_prod h2
            refine h12.mono' ?_ (Eventually.of_forall fun p => ?_)
            · exact ((hχ₁_sm.continuous.comp continuous_fst).aestronglyMeasurable.mul
                (continuous_ePhase.comp
                  ((continuous_const.sub ((continuous_subtypeVal.comp continuous_snd).inner continuous_const)).mul continuous_fst)).aestronglyMeasurable)
            · simp only [Function.uncurry, norm_mul, norm_ePhase, mul_one]; exact le_rfl
          rw [MeasureTheory.integral_integral_swap hprod_int]
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
            simp [apply_eq_zero_of_not_mem_tsupport fun hm => hρ (hχ₁_supp_pos hm)]
        rw [hpol, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le)]
        have h1x : 1 ≤ (2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
          have h1xp : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
          have h1 : (1 + ‖x‖) ^ sDecay d ≤ (2 : ℝ) ^ sDecay d :=
            Real.rpow_le_rpow h1xp.le (by linarith) hs_pos.le
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1xp.le (-sDecay d))
          rw [← Real.rpow_add h1xp, add_neg_cancel, Real.rpow_zero] at h2
          exact h2
        have hinner_le : ∀ θ : Metric.sphere (0 : Space d) 1,
            ‖∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ)‖ ≤
              (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
          intro θ
          have hix : |inner ℝ (θ : Space d) x| ≤ 1 := by
            calc |inner ℝ (θ : Space d) x| ≤ ‖(θ : Space d)‖ * ‖x‖ := abs_real_inner_le_norm _ _
              _ = ‖x‖ := by rw [norm_eq_of_mem_sphere θ, one_mul]
              _ ≤ 1 := hx1
          have hdist : 1 + |u - ‖x‖| ≤ 3 * (1 + |u - inner ℝ (θ : Space d) x|) := by
            have h1 : |u - ‖x‖| ≤ |u| + ‖x‖ := by simpa [abs_of_nonneg (norm_nonneg x)] using abs_sub u ‖x‖
            have h2 : |u| ≤ |u - inner ℝ (θ : Space d) x| + |inner ℝ (θ : Space d) x| := by
              have := abs_add_le (u - inner ℝ (θ : Space d) x) (inner ℝ (θ : Space d) x)
              simpa using this
            linarith [abs_nonneg (u - inner ℝ (θ : Space d) x)]
          have hrp : (1 + |u - inner ℝ (θ : Space d) x|) ^ (-(N : ℝ)) ≤
              (3 : ℝ) ^ N * (1 + |u - ‖x‖|) ^ (-(N : ℝ)) := by
            have h2 := Real.rpow_le_rpow_of_nonpos
              (by linarith [abs_nonneg (u - ‖x‖)] : (0 : ℝ) < (1 + |u - ‖x‖|) / 3)
              (show (1 + |u - ‖x‖|) / 3 ≤ 1 + |u - inner ℝ (θ : Space d) x| by linarith)
              (neg_nonpos.mpr (Nat.cast_nonneg N))
            rw [Real.div_rpow (by linarith [abs_nonneg (u - ‖x‖)]) (by norm_num : (0 : ℝ) ≤ 3),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, div_inv_eq_mul, mul_comm] at h2
            exact h2
          calc ‖∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ)‖
              ≤ C_lo_raw * (1 + |u - inner ℝ (θ : Space d) x|) ^ (-(N : ℝ)) := hC_lo_bound _
            _ ≤ C_lo_raw * ((3 : ℝ) ^ N * (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by gcongr
            _ ≤ C_lo_raw * ((3 : ℝ) ^ N *
                  ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) := by
                gcongr; linarith [Real.rpow_nonneg (by linarith [abs_nonneg (u + ‖x‖)] : (0 : ℝ) ≤ 1 + |u + ‖x‖|) (-(N : ℝ))]
            _ = 1 * (C_lo_raw * (3 : ℝ) ^ N * ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) := by ring
            _ ≤ ((2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d)) *
                  (C_lo_raw * (3 : ℝ) ^ N * ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) :=
                mul_le_mul_of_nonneg_right h1x (by positivity)
            _ = _ := by ring
        haveI : IsFiniteMeasure (volume : Measure (Space d)).toSphere := ⟨lt_top_iff_ne_top.mpr hω_fin⟩
        have hint_le : ‖∫ θ : Metric.sphere (0 : Space d) 1,
              (∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ))
                ∂(volume : Measure (Space d)).toSphere‖ ≤
            ω_sph * ((C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
              ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) := by
          calc _ ≤ ∫ θ : Metric.sphere (0 : Space d) 1,
                  ‖∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ)‖
                    ∂(volume : Measure (Space d)).toSphere := norm_integral_le_integral_norm _
            _ ≤ ∫ _ : Metric.sphere (0 : Space d) 1,
                  ((C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                    ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))))
                    ∂(volume : Measure (Space d)).toSphere := by
                have h_rhs : Integrable (fun _ : Metric.sphere (0 : Space d) 1 =>
                    (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                      ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))))
                    (volume : Measure (Space d)).toSphere := integrable_const _
                refine MeasureTheory.integral_mono_ae ?_ h_rhs (Eventually.of_forall hinner_le)
                have hcont : Continuous (fun θ : Metric.sphere (0 : Space d) 1 =>
                    (𝓕⁻ χ₁_S) (u - inner ℝ (θ : Space d) x)) :=
                  (𝓕⁻ χ₁_S).continuous.comp (continuous_const.sub (continuous_subtypeVal.inner continuous_const))
                have hmeas_lhs : AEStronglyMeasurable (fun θ : Metric.sphere (0 : Space d) 1 =>
                    ‖∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ)‖)
                    (volume : Measure (Space d)).toSphere :=
                  hcont.norm.aestronglyMeasurable.congr
                    (Eventually.of_forall fun θ => by dsimp only; rw [fourierInv_1D_eq]; rfl)
                exact h_rhs.mono' hmeas_lhs (Eventually.of_forall fun θ => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hinner_le θ)
            _ = _ := by rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def]
        calc ω_sph⁻¹ * ‖∫ θ : Metric.sphere (0 : Space d) 1,
              (∫ ρ : ℝ, χ₁ ρ * ePhase ((u - inner ℝ (θ : Space d) x) * ρ))
                ∂(volume : Measure (Space d)).toSphere‖
            ≤ ω_sph⁻¹ * (ω_sph * ((C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))))) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hω_pos.le)
          _ = (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N) * (1 + ‖x‖) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hω_pos.ne', one_mul]
          _ ≤ C_ker * (1 + ‖x‖) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
              gcongr
              dsimp only [C_ker]
              linarith [le_max_left (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N)
                (ω_sph⁻¹ * (2 : ℝ) ^ sDecay d * (C_bp + C_bn))]
      · -- Large `‖x‖ > 1`: `integral_space_eq_sphereMeasure` + `hSig` + `uniform_ibp_b_dilation`
        push_neg at hx1
        have hr1 : 1 ≤ ‖x‖ := hx1.le
        have hr0 : 0 < ‖x‖ := lt_trans zero_lt_one hx1
        have hx_ne : x ≠ 0 := norm_pos_iff.mp hr0
        obtain ⟨hfp_sm, hfp_cpt, hfp_ibp⟩ := h_bp ‖x‖ hr1
        obtain ⟨hfn_sm, hfn_cpt, hfn_ibp⟩ := h_bn ‖x‖ hr1
        let fp : ℝ → ℂ := fun ρ => a_hi ρ * b_pos (‖x‖ * ρ)
        let fn : ℝ → ℂ := fun ρ => a_hi ρ * b_neg (‖x‖ * ρ)
        have hsplit : fourierTransform (fun ζ => GuS ζ) x =
            ((ω_sph⁻¹ : ℝ) : ℂ) * (((‖x‖ ^ (-sDecay d) : ℝ) : ℂ)) *
              ((∫ ρ : ℝ, fp ρ * ePhase ((u + ‖x‖) * ρ)) +
               (∫ ρ : ℝ, fn ρ * ePhase ((u - ‖x‖) * ρ))) := by
          unfold fourierTransform
          rw [integral_space_eq_sphereMeasure hd hGu_e_int]
          have hstep : ∀ ρ ∈ Ioi (0 : ℝ),
              (∫ z : Space d, GuS z * ePhase (-inner ℝ z x) ∂(sphereMeasure d ρ)) =
              ((ω_sph⁻¹ : ℝ) : ℂ) * (((‖x‖ ^ (-sDecay d) : ℝ) : ℂ)) *
                (fp ρ * ePhase ((u + ‖x‖) * ρ) + fn ρ * ePhase ((u - ‖x‖) * ρ)) := by
            intro ρ hρ
            have hρ0 : 0 < ρ := hρ
            have hsph_eq : ∫ z : Space d, GuS z * ePhase (-inner ℝ z x) ∂(sphereMeasure d ρ) =
                g_rad ρ * ∫ z : Space d, ePhase (-inner ℝ z x) ∂(sphereMeasure d ρ) := by
              have hcongr : ∫ z : Space d, GuS z * ePhase (-inner ℝ z x) ∂(sphereMeasure d ρ) =
                  ∫ z : Space d, g_rad ρ * ePhase (-inner ℝ z x) ∂(sphereMeasure d ρ) := by
                unfold sphereMeasure
                rw [integral_smul_measure, integral_smul_measure]
                congr 1
                have hemb : MeasurableEmbedding (fun θ : Metric.sphere (0 : Space d) 1 => ρ • (θ : Space d)) :=
                  ((Homeomorph.smul (Units.mk0 ρ hρ0.ne')).measurableEmbedding).comp
                    (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet)
                rw [hemb.integral_map, hemb.integral_map]
                refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
                have hnu : ‖ρ • (θ : Space d)‖ = ρ := by
                  rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere θ, mul_one]
                change g_rad ‖ρ • (θ : Space d)‖ * _ = _
                rw [hnu]
              rw [hcongr, integral_const_mul]
            rw [hsph_eq, hsig_eq ρ hρ0 x hx_ne]
            have hpow : (ρ ^ (d - 1))⁻¹ * (ρ / ‖x‖) ^ sDecay d =
                ‖x‖ ^ (-sDecay d) * ρ ^ (sDecay d - ((d : ℝ) - 1)) := by
              have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              rw [Real.div_rpow hρ0.le hr0.le, Real.rpow_neg hr0.le, div_eq_mul_inv,
                ← Real.rpow_natCast ρ (d - 1), hcast, ← Real.rpow_neg hρ0.le,
                Real.rpow_sub hρ0, div_eq_mul_inv, ← Real.rpow_neg hρ0.le]
              ring
            have hph1 : ePhase (u * ρ) * ePhase (ρ * ‖x‖) = ePhase ((u + ‖x‖) * ρ) := by
              rw [← ePhase_add]; congr 1; ring
            have hph2 : ePhase (u * ρ) * ePhase (-(ρ * ‖x‖)) = ePhase ((u - ‖x‖) * ρ) := by
              rw [← ePhase_add]; congr 1; ring
            have hmul_c : ρ * ‖x‖ = ‖x‖ * ρ := mul_comm _ _
            dsimp only [g_rad, fp, fn, a_hi]
            rw [hmul_c]
            calc (((ω_sph⁻¹ * (ρ ^ (d - 1))⁻¹ : ℝ) : ℂ) * χ₁ ρ * ePhase (u * ρ)) *
                  ((((ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ) *
                    (ePhase (‖x‖ * ρ) * b_pos (‖x‖ * ρ) + ePhase (-(‖x‖ * ρ)) * b_neg (‖x‖ * ρ)))
                = ((ω_sph⁻¹ : ℝ) : ℂ) * ((((ρ ^ (d - 1))⁻¹ * (ρ / ‖x‖) ^ sDecay d : ℝ) : ℂ)) * χ₁ ρ *
                    ((ePhase (u * ρ) * ePhase (ρ * ‖x‖)) * b_pos (‖x‖ * ρ) +
                     (ePhase (u * ρ) * ePhase (-(ρ * ‖x‖))) * b_neg (‖x‖ * ρ)) := by
                  rw [hmul_c]; push_cast; ring
              _ = ((ω_sph⁻¹ : ℝ) : ℂ) * (((‖x‖ ^ (-sDecay d) * ρ ^ (sDecay d - ((d : ℝ) - 1)) : ℝ) : ℂ)) * χ₁ ρ *
                    (ePhase ((u + ‖x‖) * ρ) * b_pos (‖x‖ * ρ) + ePhase ((u - ‖x‖) * ρ) * b_neg (‖x‖ * ρ)) := by
                  rw [hpow, hph1, hph2]
              _ = _ := by push_cast; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hstep, integral_const_mul]
          congr 1
          let fpS : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D fp hfp_sm hfp_cpt
          let fnS : 𝓢(ℝ, ℂ) := compactSupportToSchwartz1D fn hfn_sm hfn_cpt
          have hint_p : IntegrableOn (fun ρ : ℝ => fp ρ * ePhase ((u + ‖x‖) * ρ)) (Ioi (0 : ℝ)) volume :=
            (fpS.integrable.norm.mono'
              (hfp_sm.continuous.aestronglyMeasurable.mul
                (continuous_ePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
              (Eventually.of_forall fun ρ => by change ‖fp ρ * ePhase ((u + ‖x‖) * ρ)‖ ≤ ‖fp ρ‖; rw [norm_mul, norm_ePhase, mul_one])).integrableOn
          have hint_n : IntegrableOn (fun ρ : ℝ => fn ρ * ePhase ((u - ‖x‖) * ρ)) (Ioi (0 : ℝ)) volume :=
            (fnS.integrable.norm.mono'
              (hfn_sm.continuous.aestronglyMeasurable.mul
                (continuous_ePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
              (Eventually.of_forall fun ρ => by change ‖fn ρ * ePhase ((u - ‖x‖) * ρ)‖ ≤ ‖fn ρ‖; rw [norm_mul, norm_ePhase, mul_one])).integrableOn
          rw [integral_add hint_p hint_n]
          congr 1
          · exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
              simp [fp, apply_eq_zero_of_not_mem_tsupport fun hm => hρ (ha_hi_supp hm)]
          · exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => by
              simp [fn, apply_eq_zero_of_not_mem_tsupport fun hm => hρ (ha_hi_supp hm)]
        have hr_pow : ‖x‖ ^ (-sDecay d) ≤ (2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
          have h1xp : (0 : ℝ) < 1 + ‖x‖ := by linarith
          have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
          have h2 := Real.rpow_le_rpow h1xp.le h1 hs_pos.le
          rw [Real.mul_rpow (by norm_num) hr0.le] at h2
          have h3 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le (-sDecay d)))
            (Real.rpow_nonneg h1xp.le (-sDecay d))
          have hcancel1 : (1 + ‖x‖) ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d) = ‖x‖ ^ (-sDecay d) := by
            calc (1 + ‖x‖) ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d)
                = ((1 + ‖x‖) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d)) * ‖x‖ ^ (-sDecay d) := by ring
              _ = ‖x‖ ^ (-sDecay d) := by
                  rw [← Real.rpow_add h1xp, add_neg_cancel, Real.rpow_zero, one_mul]
          have hcancel2 : (2 : ℝ) ^ sDecay d * ‖x‖ ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d) =
              (2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d) := by
            calc (2 : ℝ) ^ sDecay d * ‖x‖ ^ sDecay d * ‖x‖ ^ (-sDecay d) * (1 + ‖x‖) ^ (-sDecay d)
                = (2 : ℝ) ^ sDecay d * (‖x‖ ^ sDecay d * ‖x‖ ^ (-sDecay d)) * (1 + ‖x‖) ^ (-sDecay d) := by ring
              _ = _ := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, mul_one]
          rwa [hcancel1, hcancel2] at h3
        rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hω_pos.le),
          Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
        have hsum_ibp : ‖(∫ ρ : ℝ, fp ρ * ePhase ((u + ‖x‖) * ρ)) +
              (∫ ρ : ℝ, fn ρ * ePhase ((u - ‖x‖) * ρ))‖ ≤
            (C_bp + C_bn) * ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
          have hp1' := hfp_ibp (u + ‖x‖)
          have hn1' := hfn_ibp (u - ‖x‖)
          have hnn1 : 0 ≤ (1 + |u + ‖x‖|) ^ (-(N : ℝ)) := by positivity
          have hnn2 : 0 ≤ (1 + |u - ‖x‖|) ^ (-(N : ℝ)) := by positivity
          calc _ ≤ ‖∫ ρ : ℝ, fp ρ * ePhase ((u + ‖x‖) * ρ)‖ +
                  ‖∫ ρ : ℝ, fn ρ * ePhase ((u - ‖x‖) * ρ)‖ := norm_add_le _ _
            _ ≤ C_bp * (1 + |u + ‖x‖|) ^ (-(N : ℝ)) + C_bn * (1 + |u - ‖x‖|) ^ (-(N : ℝ)) :=
                add_le_add hp1' hn1'
            _ ≤ (C_bp + C_bn) * ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
                nlinarith [hC_bp_pos, hC_bn_pos]
        calc ω_sph⁻¹ * ‖x‖ ^ (-sDecay d) *
              ‖(∫ ρ : ℝ, fp ρ * ePhase ((u + ‖x‖) * ρ)) + (∫ ρ : ℝ, fn ρ * ePhase ((u - ‖x‖) * ρ))‖
            ≤ ω_sph⁻¹ * ((2 : ℝ) ^ sDecay d * (1 + ‖x‖) ^ (-sDecay d)) *
                ((C_bp + C_bn) * ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) := by
              gcongr
          _ = (ω_sph⁻¹ * (2 : ℝ) ^ sDecay d * (C_bp + C_bn)) * (1 + ‖x‖) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by ring
          _ ≤ C_ker * (1 + ‖x‖) ^ (-sDecay d) *
                ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ))) := by
              gcongr
              dsimp only [C_ker]
              linarith [le_max_right (C_lo_raw * (2 : ℝ) ^ sDecay d * (3 : ℝ) ^ N)
                (ω_sph⁻¹ * (2 : ℝ) ^ sDecay d * (C_bp + C_bn))]
    -- Combine `hid1`, `hid2`, `hFGu_le` into the `ℝ≥0∞` Schur inequality!
    have hnorm_G : ‖(((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u‖ ≤
        ∫ x : Space d, ((1 + |u|) ^ (-sDecay d) * ‖fourierTransform (fun ζ => GuS ζ) x‖) * ‖K x‖ := by
      rw [hid1, hid2, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + |u|) ^ (-sDecay d))]
      calc (1 + |u|) ^ (-sDecay d) * ‖∫ x : Space d, fourierTransform (fun ζ => GuS ζ) x * K x‖
          ≤ (1 + |u|) ^ (-sDecay d) * ∫ x : Space d, ‖fourierTransform (fun ζ => GuS ζ) x * K x‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ x : Space d, ((1 + |u|) ^ (-sDecay d) * ‖fourierTransform (fun ζ => GuS ζ) x‖) * ‖K x‖ := by
            rw [← MeasureTheory.integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only; rw [norm_mul, mul_assoc]
    have hint_FGuK : Integrable (fun x : Space d =>
        ((1 + |u|) ^ (-sDecay d) * ‖fourierTransform (fun ζ => GuS ζ) x‖) * ‖K x‖) volume := by
      have hFGu_int : Integrable (fun x : Space d => ‖fourierTransform (fun ζ => GuS ζ) x‖) volume := by
        have heq : (fun x : Space d => ‖fourierTransform (fun ζ => GuS ζ) x‖) = fun x => ‖(𝓕 GuS) x‖ := by
          ext x; rw [fourierTransform_eq_fourier]; rfl
        rw [heq]; exact (𝓕 GuS).integrable.norm
      refine ((hFGu_int.const_mul ((1 + |u|) ^ (-sDecay d))).mul_const (∫ ξ : Space d, ‖V ξ‖)).mono'
        ((hFGu_int.aestronglyMeasurable.const_mul _).mul hK_cont.norm.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hK_bdd x) (by positivity)
    refine (ENNReal.ofReal_le_ofReal hnorm_G).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_FGuK (Eventually.of_forall fun x => by positivity)]
    refine lintegral_mono fun x => ?_
    unfold radialHankelKernel
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + |u|) ^ (-sDecay d) * ‖fourierTransform (fun ζ => GuS ζ) x‖ * ‖K x‖
        ≤ (1 + |u|) ^ (-sDecay d) * (C_ker * (1 + ‖x‖) ^ (-sDecay d) *
            ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) * ‖K x‖ := by
          gcongr; exact hFGu_le x
      _ = C_ker * ((1 + ‖x‖) ^ (-sDecay d) * (1 + |u|) ^ (-sDecay d) *
            ((1 + |u + ‖x‖|) ^ (-(N : ℝ)) + (1 + |u - ‖x‖|) ^ (-(N : ℝ)))) * ‖K x‖ := by ring
  -- Apply `eLorentzNorm_schur_le` and `compact_freq_test_le_L1`!
  have hsch := eLorentzNorm_schur_le hp1 hq
    (w := fun u x => ENNReal.ofReal C_ker * radialHankelKernel d x u)
    (measurable_const.mul (radialHankelKernel_measurable d).2)
    (mul_nonneg hC_ker_pos.le hB_nn) (mul_nonneg hC_ker_pos.le hA_nn)
    (fun u => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC_ker_pos.le]
      exact mul_le_mul le_rfl (hB_le u) zero_le zero_le)
    (fun x => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC_ker_pos.le]
      exact mul_le_mul le_rfl (hA_le x) zero_le zero_le)
    hK_cont.measurable hGF
  have htest := compact_freq_test_le_L1 hΨ_rad.1 hΨ_rad.2 hp q m₀ ht
  calc eLorentzNorm (fun u : ℝ => (((1 + |u|) ^ (-sDecay d) : ℝ) : ℂ) * kappa1D φ m₀ t u) p q μ_w
      ≤ ENNReal.ofReal C_sch * eLorentzNorm K p q volume :=
        hsch.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (by dsimp only [C_sch]; linarith)) le_rfl zero_le zero_le)
    _ ≤ ENNReal.ofReal C_sch * (radialMultiplierOpNorm d m₀ p q * eLpNorm (fun x => f_Ψ x) (ENNReal.ofReal p) volume) :=
        mul_le_mul le_rfl htest zero_le zero_le
    _ ≤ ENNReal.ofReal C_tot * radialMultiplierOpNorm d m₀ p q := by
        rw [← ENNReal.ofReal_toReal hf_Ψ_fin.ne, mul_comm (radialMultiplierOpNorm d m₀ p q),
          ← mul_assoc, ← ENNReal.ofReal_mul hC_sch_pos.le]
        refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
        change C_sch * N_Ψ ≤ C_sch * (N_Ψ + 1)
        nlinarith [hC_sch_pos]

private lemma continuous_fourierTransform {d : ℕ} {f : Space d → ℂ} (hf : Integrable f volume) :
    Continuous (fourierTransform f) := by
  refine continuous_of_dominated
    (bound := fun x => ‖f x‖)
    (fun ξ => hf.aestronglyMeasurable.mul
      (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun x => by simp [norm_ePhase])
    hf.norm
    (Eventually.of_forall fun x =>
      continuous_const.mul (continuous_ePhase.comp (continuous_const.inner continuous_id).neg))

/-! ### NEW CODE FOR PART 1: Plancherel on L1 ∩ L2, Convolution, Vanishing Bump ψ, Companion β -/

/-- If `f ∈ L²(ℝ^d)` has `∫ f(x) * g(x) dx = 0` for all Schwartz `g`, then `f = 0` a.e. -/
private lemma ae_eq_zero_of_memLp_two_forall_schwartz {d : ℕ} {f : Space d → ℂ}
    (hf : MemLp f 2 volume)
    (h0 : ∀ g : 𝓢(Space d, ℂ), ∫ x : Space d, f x * g x = 0) :
    f =ᵐ[volume] 0 := by
  let F : Lp (α := Space d) ℂ 2 volume := hf.toLp f
  have hinner0 : ∀ g : 𝓢(Space d, ℂ), inner ℂ F (g.toLp 2 volume) = 0 := by
    intro g
    rw [L2.inner_def]
    have hconj_eq : ∫ x : Space d, inner ℂ (F x) ((g.toLp 2 volume) x) =
        starRingEnd ℂ (∫ x : Space d, f x * starRingEnd ℂ (g x)) := by
      rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, g.coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with x hFx hgx
      rw [hFx, hgx, RCLike.inner_apply', map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    let gc : 𝓢(Space d, ℂ) :=
      { toFun := fun x => starRingEnd ℂ (g x)
        smooth' := contDiff_conj_comp g.smooth'
        decay' := fun k n => by
          obtain ⟨C, hC⟩ := g.decay' k n
          refine ⟨C, fun x => ?_⟩
          have heq : iteratedFDeriv ℝ n (fun y => Complex.conjLIE.toContinuousLinearEquiv (g y)) x =
              Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
                (iteratedFDeriv ℝ n g x) :=
            ContinuousLinearMap.iteratedFDeriv_comp_left
              Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
              (g.smooth'.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
              (i := n) le_rfl
          have hnorm : ‖iteratedFDeriv ℝ n (fun y => starRingEnd ℂ (g y)) x‖ ≤
              ‖iteratedFDeriv ℝ n g x‖ := by
            change ‖iteratedFDeriv ℝ n (fun y => Complex.conjLIE.toContinuousLinearEquiv (g y)) x‖ ≤ _
            rw [heq]
            refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
            simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
            have hiso : ‖Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
                (iteratedFDeriv ℝ n g x v)‖ = ‖iteratedFDeriv ℝ n g x v‖ :=
              Complex.conjLIE.norm_map _
            rw [hiso]
            exact ContinuousMultilinearMap.le_opNorm _ v
          exact (mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg x) k)).trans (hC x) }
    rw [hconj_eq, show (∫ x : Space d, f x * starRingEnd ℂ (g x)) = ∫ x : Space d, f x * gc x from rfl,
      h0 gc, map_zero]
  have hF0 : F = 0 := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := Space d) (F := ℂ)
      (p := 2) (μ := volume) ENNReal.ofNat_ne_top
    have hcont : Continuous (fun u : Lp (α := Space d) ℂ 2 volume => inner ℂ F u) :=
      continuous_const.inner continuous_id
    have hall : ∀ u : Lp (α := Space d) ℂ 2 volume, inner ℂ F u = 0 := fun u =>
      hdense.induction_on u (isClosed_eq hcont continuous_const) fun g => by
        simpa [SchwartzMap.toLpCLM_apply] using hinner0 g
    exact inner_self_eq_zero.mp (hall F)
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))] with x hFx h0x
  rw [← hFx]
  change (F : Space d → ℂ) x = 0
  rw [hF0]
  exact h0x

/-- Plancherel identification for `f ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`: the classical Fourier integral
`fourierTransform f` agrees a.e. with the `L²` Fourier transform `𝓕 (hf2.toLp f)`. -/
private lemma plancherel_ae_eq {d : ℕ} {f : Space d → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    fourierTransform f =ᵐ[volume] ((𝓕 (hf2.toLp f) : Lp (α := Space d) ℂ 2 volume) : Space d → ℂ) := by
  let F : Lp (α := Space d) ℂ 2 volume := 𝓕 (hf2.toLp f)
  have hF_pair : ∀ g : 𝓢(Space d, ℂ),
      ∫ ξ : Space d, F ξ * g ξ = ∫ ξ : Space d, fourierTransform f ξ * g ξ := by
    intro g
    have h1 : (Lp.toTemperedDistribution F) g = ∫ ξ : Space d, g ξ • F ξ :=
      Lp.toTemperedDistribution_apply F g
    have h2 : (Lp.toTemperedDistribution F) g = (𝓕 (Lp.toTemperedDistribution (hf2.toLp f))) g := by
      simp only [F, Lp.fourier_toTemperedDistribution_eq]
    have h3 : (𝓕 (Lp.toTemperedDistribution (hf2.toLp f))) g =
        (Lp.toTemperedDistribution (hf2.toLp f)) (𝓕 g) := rfl
    have h4 : (Lp.toTemperedDistribution (hf2.toLp f)) (𝓕 g) =
        ∫ x : Space d, (𝓕 g) x * f x := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      simp [hx]
    have h5 : ∫ x : Space d, (𝓕 g) x * f x = ∫ ξ : Space d, fourierTransform f ξ * g ξ := by
      have hmeas : AEStronglyMeasurable
          (fun p : Space d × Space d => (g p.2 * f p.1) * ePhase (-inner ℝ p.1 p.2))
          (volume.prod volume) := by
        have h1' : AEStronglyMeasurable (fun p : Space d × Space d => g p.2) (volume.prod volume) :=
          g.continuous.aestronglyMeasurable.comp_snd
        have h2' : AEStronglyMeasurable (fun p : Space d × Space d => f p.1) (volume.prod volume) :=
          hf1.aestronglyMeasurable.comp_fst
        have h3' : Continuous (fun p : Space d × Space d => ePhase (-inner ℝ p.1 p.2)) :=
          continuous_ePhase.comp (continuous_fst.inner continuous_snd).neg
        exact (h1'.mul h2').mul h3'.aestronglyMeasurable
      have hint : Integrable
          (fun p : Space d × Space d => (g p.2 * f p.1) * ePhase (-inner ℝ p.1 p.2))
          (volume.prod volume) := by
        refine (hf1.norm.mul_prod (g.integrable (μ := volume)).norm).mono' hmeas
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm]
      calc ∫ x : Space d, (𝓕 g) x * f x
          = ∫ x : Space d, ∫ ξ : Space d, (g ξ * f x) * ePhase (-inner ℝ x ξ) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            have hFg : (𝓕 g) x = fourierTransform (fun ξ => g ξ) x := by
              rw [fourierTransform_eq_fourier]; exact (congrFun (SchwartzMap.fourier_coe g) x).symm
            rw [hFg, fourierTransform, ← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only; rw [real_inner_comm]; ring
        _ = ∫ ξ : Space d, ∫ x : Space d, (g ξ * f x) * ePhase (-inner ℝ x ξ) :=
            MeasureTheory.integral_integral_swap hint
        _ = ∫ ξ : Space d, fourierTransform f ξ * g ξ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only; unfold fourierTransform; rw [← integral_mul_const]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_); dsimp only; ring
    have hlhs : ∫ ξ : Space d, F ξ * g ξ = ∫ ξ : Space d, g ξ • F ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_); simp [mul_comm]
    rw [hlhs, ← h1, h2, h3, h4, h5]
  have hft_cont : Continuous (fourierTransform f) := continuous_fourierTransform hf1
  have hft_bdd : ∀ ξ : Space d, ‖fourierTransform f ξ‖ ≤ ∫ x : Space d, ‖f x‖ := fun ξ => by
    calc ‖fourierTransform f ξ‖ ≤ ∫ x : Space d, ‖f x * ePhase (-inner ℝ x ξ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : Space d, ‖f x‖ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; simp [norm_ePhase]
  have hloc : ∀ R : ℕ, ∀ᵐ ξ : Space d ∂volume,
      ξ ∈ Metric.closedBall (0 : Space d) (R + 1 : ℝ) → fourierTransform f ξ = F ξ := by
    intro R
    let b : ContDiffBump (0 : Space d) :=
      { rIn := (R : ℝ) + 1
        rOut := (R : ℝ) + 2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    have hχ_cpt : HasCompactSupport (fun ξ : Space d => (b ξ : ℂ)) :=
      hasCompactSupport_of_support_subset (isCompact_closedBall (0 : Space d) ((R : ℝ) + 2)) fun ξ hne => by
        have hmem : ξ ∈ Function.support b := by intro h0; exact hne (by simp [h0])
        rw [b.support_eq] at hmem; exact Metric.ball_subset_closedBall hmem
    let χ : 𝓢(Space d, ℂ) := compactSupportToSchwartz (fun ξ => (b ξ : ℂ))
      (Complex.ofRealCLM.contDiff.comp b.contDiff) hχ_cpt
    have hdiff_mem : MemLp (fun ξ : Space d => χ ξ * (fourierTransform f ξ - F ξ)) 2 volume := by
      have h1 : MemLp (fun ξ : Space d => χ ξ * fourierTransform f ξ) 2 volume := by
        refine ((χ.memLp 2 (by norm_num) volume).norm.const_mul (∫ x : Space d, ‖f x‖)).mono'
          (χ.continuous.aestronglyMeasurable.mul hft_cont.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        change ‖χ ξ * fourierTransform f ξ‖ ≤ (∫ x : Space d, ‖f x‖) * ‖χ ξ‖
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hft_bdd ξ) (norm_nonneg _)
      have h2 : MemLp (fun ξ : Space d => χ ξ * F ξ) 2 volume := by
        refine ((Lp.memLp F).norm.const_mul (1 : ℝ)).mono'
          (χ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
          (Eventually.of_forall fun ξ => ?_)
        change ‖χ ξ * F ξ‖ ≤ 1 * ‖F ξ‖
        rw [norm_mul]
        have hb1 : ‖χ ξ‖ ≤ 1 := by
          change ‖(b ξ : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
          exact b.le_one
        exact mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
      have heq : (fun ξ : Space d => χ ξ * (fourierTransform f ξ - F ξ)) =
          (fun ξ => χ ξ * fourierTransform f ξ) - (fun ξ => χ ξ * F ξ) := by
        ext ξ; simp [mul_sub]
      rw [heq]; exact h1.sub h2
    have hzero := ae_eq_zero_of_memLp_two_forall_schwartz hdiff_mem fun g => by
      let χg : 𝓢(Space d, ℂ) := compactSupportToSchwartz (fun ξ => χ ξ * g ξ)
        (χ.smooth'.mul g.smooth') hχ_cpt.mul_right
      have hint1 : Integrable (fun ξ : Space d => fourierTransform f ξ * χg ξ) volume := by
        refine ((χg.integrable (μ := volume)).norm.const_mul (∫ x : Space d, ‖f x‖)).mono'
          (hft_cont.aestronglyMeasurable.mul χg.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        change ‖fourierTransform f ξ * χg ξ‖ ≤ (∫ x : Space d, ‖f x‖) * ‖χg ξ‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hft_bdd ξ) (norm_nonneg _)
      have hint2 : Integrable (fun ξ : Space d => F ξ * χg ξ) volume :=
        (Lp.memLp F).integrable_mul (χg.memLp 2 (by norm_num) volume)
      have heq : (fun ξ : Space d => χ ξ * (fourierTransform f ξ - F ξ) * g ξ) =
          fun ξ => fourierTransform f ξ * χg ξ - F ξ * χg ξ := by
        ext ξ; change χ ξ * (fourierTransform f ξ - F ξ) * g ξ =
          fourierTransform f ξ * (χ ξ * g ξ) - F ξ * (χ ξ * g ξ); ring
      rw [heq, integral_sub hint1 hint2, hF_pair χg, sub_self]
    filter_upwards [hzero] with ξ hξ hball
    have hb1 : χ ξ = 1 := by
      change (b ξ : ℂ) = 1
      rw [b.one_of_mem_closedBall hball, Complex.ofReal_one]
    simp only [Pi.zero_apply, hb1, one_mul, sub_eq_zero] at hξ
    exact hξ
  filter_upwards [ae_all_iff.mpr hloc] with ξ hξ
  obtain ⟨R, hR⟩ := exists_nat_gt ‖ξ‖
  have hmem : ξ ∈ Metric.closedBall (0 : Space d) ((R : ℝ) + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  exact hξ R hmem

/-- `L²` Plancherel equality for `f ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`. -/
private lemma plancherel_lintegral_sq {d : ℕ} {f : Space d → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∫⁻ ξ : Space d, ENNReal.ofReal ‖fourierTransform f ξ‖ ^ (2 : ℝ) =
      ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ (2 : ℝ) := by
  have hae := plancherel_ae_eq hf1 hf2
  have hnorm : ‖(𝓕 (hf2.toLp f) : Lp (α := Space d) ℂ 2 volume)‖ = ‖hf2.toLp f‖ :=
    Lp.norm_fourier_eq (hf2.toLp f)
  have heLp : eLpNorm (fourierTransform f) 2 volume = eLpNorm f 2 volume := by
    rw [eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hf2.coeFn_toLp]
    have h1 : eLpNorm ((𝓕 (hf2.toLp f) : Lp (α := Space d) ℂ 2 volume) : Space d → ℂ) 2 volume =
        ENNReal.ofReal ‖(𝓕 (hf2.toLp f) : Lp (α := Space d) ℂ 2 volume)‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have h2 : eLpNorm ((hf2.toLp f : Lp (α := Space d) ℂ 2 volume) : Space d → ℂ) 2 volume =
        ENNReal.ofReal ‖hf2.toLp f‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [h1, h2, hnorm]
  have hsq : ∀ g : Space d → ℂ, AEStronglyMeasurable g volume →
      (eLpNorm g 2 volume) ^ (2 : ℝ) = ∫⁻ x : Space d, ENNReal.ofReal ‖g x‖ ^ (2 : ℝ) := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [← enorm_norm, Real.enorm_eq_ofReal (norm_nonneg _)]
  rw [← hsq (fourierTransform f) (continuous_fourierTransform hf1).aestronglyMeasurable,
    ← hsq f hf1.aestronglyMeasurable, heLp]

/-- Convolution formula `𝓕(K * g)(ξ) = 𝓕 K(ξ) * 𝓕 g(ξ)` for `K, g ∈ L¹(ℝ^d)`. -/
private lemma fourierTransform_conv_eq_mul {d : ℕ} {K g : Space d → ℂ}
    (hK : Integrable K volume) (hg : Integrable g volume) (ξ : Space d) :
    fourierTransform (fun x => ∫ y : Space d, K (x - y) * g y) ξ =
      fourierTransform K ξ * fourierTransform g ξ := by
  have hK_sub : AEStronglyMeasurable (fun p : Space d × Space d => K (p.1 - p.2)) (volume.prod volume) :=
    (hK.aestronglyMeasurable.comp_fst).comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_prod volume volume)
  have hmeas : AEStronglyMeasurable
      (fun p : Space d × Space d => (K (p.1 - p.2) * g p.2) * ePhase (-inner ℝ p.1 ξ))
      (volume.prod volume) := by
    have hg_snd : AEStronglyMeasurable (fun p : Space d × Space d => g p.2) (volume.prod volume) :=
      hg.aestronglyMeasurable.comp_snd
    have hph : Continuous (fun p : Space d × Space d => ePhase (-inner ℝ p.1 ξ)) :=
      continuous_ePhase.comp (continuous_fst.inner continuous_const).neg
    exact (hK_sub.mul hg_snd).mul hph.aestronglyMeasurable
  have hint : Integrable
      (fun p : Space d × Space d => (K (p.1 - p.2) * g p.2) * ePhase (-inner ℝ p.1 ξ))
      (volume.prod volume) := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have h1 : ∀ y : Space d,
        ∫⁻ x : Space d, ‖(K (x - y) * g y) * ePhase (-inner ℝ x ξ)‖ₑ =
          ‖g y‖ₑ * ∫⁻ z : Space d, ‖K z‖ₑ := fun y => by
      have heq : (fun x : Space d => ‖(K (x - y) * g y) * ePhase (-inner ℝ x ξ)‖ₑ) =
          fun x => ‖g y‖ₑ * ‖K (x - y)‖ₑ := by
        ext x
        rw [eNorm_mul, eNorm_mul, ← enorm_norm (ePhase _), norm_ePhase,
          Real.enorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, mul_one, mul_comm]
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top,
        MeasureTheory.lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ) y]
    simp_rw [h1]
    rw [lintegral_mul_const' _ _ hK.2.ne]
    exact ENNReal.mul_lt_top hg.2 hK.2
  unfold fourierTransform
  calc ∫ x : Space d, (∫ y : Space d, K (x - y) * g y) * ePhase (-inner ℝ x ξ)
      = ∫ x : Space d, ∫ y : Space d, (K (x - y) * g y) * ePhase (-inner ℝ x ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [← integral_mul_const]
    _ = ∫ y : Space d, ∫ x : Space d, (K (x - y) * g y) * ePhase (-inner ℝ x ξ) :=
        MeasureTheory.integral_integral_swap hint
    _ = ∫ y : Space d, (∫ z : Space d, K z * ePhase (-inner ℝ z ξ)) * (g y * ePhase (-inner ℝ y ξ)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        have h1 : (fun x : Space d => (K (x - y) * g y) * ePhase (-inner ℝ x ξ)) =
            fun x => (K (x - y) * ePhase (-inner ℝ (x - y) ξ)) * (g y * ePhase (-inner ℝ y ξ)) := by
          ext x
          have hph : ePhase (-inner ℝ x ξ) = ePhase (-inner ℝ (x - y) ξ) * ePhase (-inner ℝ y ξ) := by
            rw [← ePhase_add, inner_sub_left]; congr 1; ring
          rw [hph]; ring
        rw [h1, integral_mul_const,
          MeasureTheory.integral_sub_right_eq_self (μ := volume)
            (fun z : Space d => K z * ePhase (-inner ℝ z ξ)) y]
    _ = (∫ z : Space d, K z * ePhase (-inner ℝ z ξ)) * ∫ y : Space d, g y * ePhase (-inner ℝ y ξ) :=
        integral_const_mul _ _

/-- Young `L¹ * L¹ → L¹` and `L¹ * L² → L²` integrability for convolutions `K * g`. -/
private lemma integrable_conv {d : ℕ} {K g : Space d → ℂ}
    (hK : Integrable K volume) (hg : Integrable g volume) :
    Integrable (fun x : Space d => ∫ y : Space d, K (x - y) * g y) volume := by
  have hmeas : AEStronglyMeasurable (fun p : Space d × Space d => K (p.1 - p.2) * g p.2)
      (volume.prod volume) :=
    ((hK.aestronglyMeasurable.comp_fst).comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_prod volume volume)).mul
      hg.aestronglyMeasurable.comp_snd
  have hint : Integrable (fun p : Space d × Space d => K (p.1 - p.2) * g p.2) (volume.prod volume) := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have h1 : ∀ y : Space d, ∫⁻ x : Space d, ‖K (x - y) * g y‖ₑ = ‖g y‖ₑ * ∫⁻ z : Space d, ‖K z‖ₑ := by
      intro y
      have heq : (fun x : Space d => ‖K (x - y) * g y‖ₑ) = fun x => ‖g y‖ₑ * ‖K (x - y)‖ₑ := by
        ext x; rw [eNorm_mul, mul_comm]
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top,
        MeasureTheory.lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ) y]
    simp_rw [h1]
    rw [lintegral_mul_const' _ _ hK.2.ne]
    exact ENNReal.mul_lt_top hg.2 hK.2
  exact hint.integral_prod_left

private lemma memLp_two_conv {d : ℕ} {K g : Space d → ℂ}
    (hK : Integrable K volume) (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    MemLp (fun x : Space d => ∫ y : Space d, K (x - y) * g y) 2 volume := by
  have hconv_int := integrable_conv hK hg1
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hconv_int.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hK1 : ∫⁻ z : Space d, ‖K z‖ₑ < ⊤ := hK.2
  have hpt : ∀ x : Space d,
      ‖∫ y : Space d, K (x - y) * g y‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ z : Space d, ‖K z‖ₑ) * ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
    intro x
    have h1 : ‖∫ y : Space d, K (x - y) * g y‖ₑ ≤ ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ := by
      calc ‖∫ y : Space d, K (x - y) * g y‖ₑ
          ≤ ∫⁻ y : Space d, ‖K (x - y) * g y‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ := lintegral_congr fun y => eNorm_mul _ _
    have hcs : (∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ) ^ (2 : ℝ) ≤
        (∫⁻ y : Space d, ‖K (x - y)‖ₑ) * ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
      have hrewrite : ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ =
          ∫⁻ y : Space d, ‖K (x - y)‖ₑ ^ ((1 : ℝ) / 2) * (‖K (x - y)‖ₑ ^ ((1 : ℝ) / 2) * ‖g y‖ₑ) := by
        refine lintegral_congr fun y => ?_
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
      rw [hrewrite]
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := volume)
        (Real.HolderConjugate.two_two)
        ((hK.comp_sub_left x).aestronglyMeasurable.eNorm.pow_const ((1 : ℝ) / 2))
        (((hK.comp_sub_left x).aestronglyMeasurable.eNorm.pow_const ((1 : ℝ) / 2)).mul
          hg1.aestronglyMeasurable.eNorm)
      have h2 := ENNReal.rpow_le_rpow hho (by positivity : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h2
      refine h2.trans_eq ?_
      congr 1
      · refine lintegral_congr fun y => ?_
        rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
      · refine lintegral_congr fun y => ?_
        rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc ‖∫ y : Space d, K (x - y) * g y‖ₑ ^ (2 : ℝ)
        ≤ (∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by positivity)
      _ ≤ (∫⁻ y : Space d, ‖K (x - y)‖ₑ) * ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := hcs
      _ = (∫⁻ z : Space d, ‖K z‖ₑ) * ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
          rw [MeasureTheory.lintegral_sub_left_eq_self (fun z => ‖K z‖ₑ) x]
  have hmeas_p : AEMeasurable (fun p : Space d × Space d => ‖K (p.1 - p.2)‖ₑ * ‖g p.2‖ₑ ^ (2 : ℝ))
      (volume.prod volume) :=
    (((hK.aestronglyMeasurable.comp_fst).comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_prod volume volume)).eNorm).mul
      (hg1.aestronglyMeasurable.comp_snd.eNorm.pow_const 2)
  have hg2_fin : ∫⁻ y : Space d, ‖g y‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hlt := hg2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg2.aestronglyMeasurable] at hlt
    simp only [ENNReal.toReal_ofNat, one_div] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  calc ∫⁻ x : Space d, ‖∫ y : Space d, K (x - y) * g y‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x : Space d, (∫⁻ z : Space d, ‖K z‖ₑ) * ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) :=
        lintegral_mono hpt
    _ = (∫⁻ z : Space d, ‖K z‖ₑ) * ∫⁻ x : Space d, ∫⁻ y : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ hK1.ne
    _ = (∫⁻ z : Space d, ‖K z‖ₑ) * ∫⁻ y : Space d, ∫⁻ x : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_lintegral_swap hmeas_p]
    _ = (∫⁻ z : Space d, ‖K z‖ₑ) * ((∫⁻ z : Space d, ‖K z‖ₑ) * ∫⁻ y : Space d, ‖g y‖ₑ ^ (2 : ℝ)) := by
        congr 1
        have hinner : ∀ y : Space d,
            ∫⁻ x : Space d, ‖K (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) =
              (∫⁻ z : Space d, ‖K z‖ₑ) * ‖g y‖ₑ ^ (2 : ℝ) := fun y => by
          rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) eNorm_ne_top),
            MeasureTheory.lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ) y, mul_comm]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ hK1.ne]
    _ < ⊤ := ENNReal.mul_lt_top hK1 (ENNReal.mul_lt_top hK1 hg2_fin)

/-- Plancherel `L²` bound for a finite sum of convolutions `∑ k ∈ K, Φ k * G k`. -/
private lemma plancherel_finset_conv_L2_le {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (Φ G : ι → Space d → ℂ)
    (hΦ : ∀ i ∈ s, Integrable (Φ i) volume)
    (hG1 : ∀ i ∈ s, Integrable (G i) volume)
    (hG2 : ∀ i ∈ s, MemLp (G i) 2 volume)
    {B : ℝ} (hB : 0 ≤ B)
    (hmult : ∀ ξ : Space d, ∑ i ∈ s, ‖fourierTransform (Φ i) ξ‖ ^ 2 ≤ B) :
    ∫⁻ x : Space d, ENNReal.ofReal ‖∑ i ∈ s, ∫ y : Space d, Φ i (x - y) * G i y‖ ^ (2 : ℝ) ≤
      ENNReal.ofReal B * ∑ i ∈ s, ∫⁻ x : Space d, ENNReal.ofReal ‖G i x‖ ^ (2 : ℝ) := by
  let S : Space d → ℂ := fun x => ∑ i ∈ s, ∫ y : Space d, Φ i (x - y) * G i y
  have hS1 : Integrable S volume := by
    have : ∀ t : Finset ι, (∀ i ∈ t, Integrable (fun x => ∫ y : Space d, Φ i (x - y) * G i y) volume) →
        Integrable (fun x => ∑ i ∈ t, ∫ y : Space d, Φ i (x - y) * G i y) volume := by
      intro t; induction t using Finset.induction_on with
      | empty => intro _; simpa using (integrable_zero (Space d) ℂ volume)
      | insert a t ha iht =>
        intro ht
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
    exact this s fun i hi => integrable_conv (hΦ i hi) (hG1 i hi)
  have hS2 : MemLp S 2 volume := by
    have : ∀ t : Finset ι, (∀ i ∈ t, MemLp (fun x => ∫ y : Space d, Φ i (x - y) * G i y) 2 volume) →
        MemLp (fun x => ∑ i ∈ t, ∫ y : Space d, Φ i (x - y) * G i y) 2 volume := by
      intro t; induction t using Finset.induction_on with
      | empty => intro _; simpa using (MemLp.zero (p := 2) (μ := volume))
      | insert a t ha iht =>
        intro ht
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
    exact this s fun i hi => memLp_two_conv (hΦ i hi) (hG1 i hi) (hG2 i hi)
  rw [← plancherel_lintegral_sq hS1 hS2]
  have hft_S : ∀ ξ : Space d,
      fourierTransform S ξ = ∑ i ∈ s, fourierTransform (Φ i) ξ * fourierTransform (G i) ξ := by
    intro ξ
    unfold fourierTransform
    have heq : (fun x : Space d => S x * ePhase (-inner ℝ x ξ)) =
        fun x => ∑ i ∈ s, (∫ y : Space d, Φ i (x - y) * G i y) * ePhase (-inner ℝ x ξ) := by
      ext x; simp only [S, Finset.sum_mul]
    rw [heq, integral_finsetSum s]
    · refine Finset.sum_congr rfl fun i hi => fourierTransform_conv_eq_mul (hΦ i hi) (hG1 i hi) ξ
    · intro i hi
      refine (integrable_conv (hΦ i hi) (hG1 i hi)).norm.mono'
        ((integrable_conv (hΦ i hi) (hG1 i hi)).aestronglyMeasurable.mul
          (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      simp [norm_ePhase]
  have hpow2 : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r hr => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow hr]
  have hcs : ∀ ξ : Space d,
      ENNReal.ofReal ‖fourierTransform S ξ‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal B * ∑ i ∈ s, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) := by
    intro ξ
    rw [hft_S ξ]
    have hnorm : ‖∑ i ∈ s, fourierTransform (Φ i) ξ * fourierTransform (G i) ξ‖ ^ 2 ≤
        B * ∑ i ∈ s, ‖fourierTransform (G i) ξ‖ ^ 2 := by
      have h1 : ‖∑ i ∈ s, fourierTransform (Φ i) ξ * fourierTransform (G i) ξ‖ ≤
          ∑ i ∈ s, ‖fourierTransform (Φ i) ξ‖ * ‖fourierTransform (G i) ξ‖ := by
        simpa [norm_mul] using norm_sum_le s fun i => fourierTransform (Φ i) ξ * fourierTransform (G i) ξ
      calc ‖∑ i ∈ s, fourierTransform (Φ i) ξ * fourierTransform (G i) ξ‖ ^ 2
          ≤ (∑ i ∈ s, ‖fourierTransform (Φ i) ξ‖ * ‖fourierTransform (G i) ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ i ∈ s, ‖fourierTransform (Φ i) ξ‖ ^ 2) * ∑ i ∈ s, ‖fourierTransform (G i) ξ‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq s _ _
        _ ≤ B * ∑ i ∈ s, ‖fourierTransform (G i) ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hmult ξ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hpow2 _ (norm_nonneg _)]
    calc ENNReal.ofReal (‖∑ i ∈ s, fourierTransform (Φ i) ξ * fourierTransform (G i) ξ‖ ^ 2)
        ≤ ENNReal.ofReal (B * ∑ i ∈ s, ‖fourierTransform (G i) ξ‖ ^ 2) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal B * ENNReal.ofReal (∑ i ∈ s, ‖fourierTransform (G i) ξ‖ ^ 2) :=
          ENNReal.ofReal_mul hB
      _ = ENNReal.ofReal B * ∑ i ∈ s, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          congr 1; refine Finset.sum_congr rfl fun i _ => (hpow2 _ (norm_nonneg _)).symm
  calc ∫⁻ ξ : Space d, ENNReal.ofReal ‖fourierTransform S ξ‖ ^ (2 : ℝ)
      ≤ ∫⁻ ξ : Space d, ENNReal.ofReal B * ∑ i ∈ s, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) :=
        lintegral_mono hcs
    _ = ENNReal.ofReal B * ∫⁻ ξ : Space d, ∑ i ∈ s, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal B * ∑ i ∈ s, ∫⁻ ξ : Space d, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) := by
        congr 1
        have hsum_lint : ∀ t : Finset ι, (∀ i ∈ t, Measurable (fun ξ : Space d => ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ))) →
            ∫⁻ ξ : Space d, ∑ i ∈ t, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) =
              ∑ i ∈ t, ∫⁻ ξ : Space d, ENNReal.ofReal ‖fourierTransform (G i) ξ‖ ^ (2 : ℝ) := by
          intro t; induction t using Finset.induction_on with
          | empty => intro _; simp
          | insert a t ha iht =>
            intro ht
            simp_rw [Finset.sum_insert ha]
            rw [lintegral_add_left (ht a (Finset.mem_insert_self a t)),
              iht fun i hi => ht i (Finset.mem_insert_of_mem hi)]
        exact hsum_lint s fun i hi =>
          (ENNReal.continuous_ofReal.measurable.comp
            (continuous_fourierTransform (hG1 i hi)).norm.measurable).pow_const 2
    _ = ENNReal.ofReal B * ∑ i ∈ s, ∫⁻ x : Space d, ENNReal.ofReal ‖G i x‖ ^ (2 : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun i hi => plancherel_lintegral_sq (hG1 i hi) (hG2 i hi)

/-! ### Laplacian & Vanishing Bump `ψ` -/

private def laplacian {d : ℕ} (f : Space d → ℂ) (x : Space d) : ℂ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
    (EuclideanSpace.single i (1 : ℝ))

private lemma contDiff_laplacian {d : ℕ} {f : Space d → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (laplacian f) := by
  unfold laplacian
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp (h1.fderiv_right (by simp))

private lemma tsupport_fderiv_apply_subset {d : ℕ} {f : Space d → ℂ} {K : Set (Space d)}
    (hK : IsClosed K) (hsupp : tsupport f ⊆ K) (v : Space d) :
    tsupport (fun y => fderiv ℝ f y v) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hnot] with y hy
    by_contra hne; exact hy (hsupp (subset_closure hne))
  have hfd : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq]; simp
  exact hx (by simp [hfd])

private lemma tsupport_laplacian_subset {d : ℕ} {f : Space d → ℂ} {K : Set (Space d)}
    (hK : IsClosed K) (hsupp : tsupport f ⊆ K) :
    tsupport (laplacian f) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  by_contra hnot
  have h0 : laplacian f x = 0 := by
    unfold laplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub1 := tsupport_fderiv_apply_subset hK hsupp (EuclideanSpace.single i (1 : ℝ))
    have hsub2 := tsupport_fderiv_apply_subset hK hsub1 (EuclideanSpace.single i (1 : ℝ))
    by_contra hne; exact hnot (hsub2 (subset_closure hne))
  exact hx h0

private lemma fourierTransform_fderiv_apply {d : ℕ} {f : Space d → ℂ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hcpt : HasCompactSupport f) (v ξ : Space d) :
    fourierTransform (fun y => fderiv ℝ f y v) ξ =
      ((2 * Real.pi * inner ℝ ξ v : ℝ) : ℂ) * Complex.I * fourierTransform f ξ := by
  have hf_int : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hcpt
  have hfd_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hfd_cpt : HasCompactSupport (fderiv ℝ f) :=
    hcpt.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by
      by_contra hnot
      have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        by_contra hne; exact hy (subset_closure hne)
      exact hx (by rw [hev.fderiv_eq]; simp)) (isClosed_tsupport f))
  have hfd_int : Integrable (fderiv ℝ f) volume := hfd_cont.integrable_of_hasCompactSupport hfd_cpt
  have hformula := Real.fourier_fderiv hf_int (hf.differentiable (by simp)) hfd_int
  have hval := congrArg (fun F => F ξ v) hformula
  have hlhs : (𝓕 (fderiv ℝ f)) ξ v = fourierTransform (fun y => fderiv ℝ f y v) ξ := by
    rw [Real.fourier_eq, fourierTransform]
    let ev : (Space d →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
    have hint_smul : Integrable (fun y : Space d => (Real.fourierChar (-inner ℝ y ξ)) • fderiv ℝ f y) volume := by
      refine hfd_int.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable.smul
          hfd_cont.aestronglyMeasurable
      · rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    have hclm := ev.integral_comp_comm hint_smul
    have hev_lhs : (∫ y : Space d, (Real.fourierChar (-inner ℝ y ξ)) • fderiv ℝ f y) v =
        ev (∫ y : Space d, (Real.fourierChar (-inner ℝ y ξ)) • fderiv ℝ f y) := rfl
    rw [hev_lhs, ← hclm]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ((Real.fourierChar (-inner ℝ y ξ)) • fderiv ℝ f y) v = fderiv ℝ f y v * ePhase (-inner ℝ y ξ)
    rw [Circle.smul_def, mul_comm (fderiv ℝ f y v)]
    change (Real.fourierChar (-inner ℝ y ξ) : ℂ) * fderiv ℝ f y v = ePhase (-inner ℝ y ξ) * fderiv ℝ f y v
    congr 1
    simp only [ePhase, Real.fourierChar_apply]
    congr 1; push_cast; ring
  rw [← hlhs, hval, fourierTransform_eq_fourier]
  simp only [VectorFourier.fourierSMulRight]
  change (-(2 * (Real.pi : ℂ) * Complex.I)) * ((-(inner ℝ ξ v) : ℝ) • (𝓕 f) ξ) = _
  rw [Complex.real_smul]; push_cast; ring

private lemma fourierTransform_laplacian {d : ℕ} {f : Space d → ℂ}
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hcpt : HasCompactSupport f) (ξ : Space d) :
    fourierTransform (laplacian f) ξ =
      ((-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * fourierTransform f ξ := by
  have h1 : ∀ i : Fin d,
      fourierTransform (fun y => fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) y
          (EuclideanSpace.single i (1 : ℝ))) ξ =
        ((-4 * Real.pi ^ 2 * (ξ i) ^ 2 : ℝ) : ℂ) * fourierTransform f ξ := by
    intro i
    let e := EuclideanSpace.single i (1 : ℝ)
    have hfi_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => fderiv ℝ f z e) :=
      (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (hf.fderiv_right (by simp))
    have hfi_cpt : HasCompactSupport (fun z => fderiv ℝ f z e) :=
      hcpt.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset (isClosed_tsupport f) subset_rfl e)
    rw [fourierTransform_fderiv_apply hfi_smooth hfi_cpt e ξ,
      fourierTransform_fderiv_apply hf hcpt e ξ]
    have hinner : inner ℝ ξ e = ξ i := by simp [e, EuclideanSpace.inner_single_right]
    rw [hinner]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ξ i : ℂ) ^ 2 * fourierTransform f ξ) * hI2
  have hint_i : ∀ i : Fin d,
      Integrable (fun x : Space d =>
        fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ)) * ePhase (-inner ℝ x ξ)) volume := by
    intro i
    let e := EuclideanSpace.single i (1 : ℝ)
    have hfi_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => fderiv ℝ f z e) :=
      (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (hf.fderiv_right (by simp))
    have hfi_cpt : HasCompactSupport (fun z => fderiv ℝ f z e) :=
      hcpt.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset (isClosed_tsupport f) subset_rfl e)
    have h2_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => fderiv ℝ (fun z => fderiv ℝ f z e) y e) :=
      (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (hfi_smooth.fderiv_right (by simp))
    have h2_cpt : HasCompactSupport (fun y => fderiv ℝ (fun z => fderiv ℝ f z e) y e) :=
      hfi_cpt.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset (isClosed_tsupport _) subset_rfl e)
    exact (h2_smooth.continuous.mul (continuous_ePhase.comp (continuous_id.inner continuous_const).neg)).integrable_of_hasCompactSupport h2_cpt.mul_right
  unfold fourierTransform laplacian
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum Finset.univ fun i _ => hint_i i]
  have hsum : ∑ i : Fin d, ∫ x : Space d,
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) * ePhase (-inner ℝ x ξ) =
      ∑ i : Fin d, ((-4 * Real.pi ^ 2 * (ξ i) ^ 2 : ℝ) : ℂ) * fourierTransform f ξ :=
    Finset.sum_congr rfl fun i _ => h1 i
  rw [hsum, ← Finset.sum_mul]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => Real.norm_eq_abs _ ▸ sq_abs _
  rw [hnorm_sq, Finset.mul_sum]

/-- Degree-`m` vanishing at `0`: a smooth function of the form `∑_j (∏_{u ∈ l_j} ⟨ξ, u⟩) * g_j(ξ)`
with every list `l_j` of length `≥ m` has `iteratedFDeriv ℝ k f 0 = 0` for all `k < m`. -/
private def IsVanishOrder {d : ℕ} (m : ℕ) (f : Space d → ℂ) : Prop :=
  ∃ (terms : List (List (Space d) × (Space d → ℂ))),
    (∀ t ∈ terms, m ≤ t.1.length ∧ ContDiff ℝ (∞ : WithTop ℕ∞) t.2) ∧
    (∀ ξ : Space d, f ξ = (terms.map fun t =>
      ((t.1.map fun u => (inner ℝ ξ u : ℂ)).prod) * t.2 ξ).sum)

private lemma isVanishOrder_zero_at_origin {d : ℕ} {m : ℕ} (hm : 1 ≤ m) {f : Space d → ℂ}
    (hf : IsVanishOrder m f) : f 0 = 0 := by
  obtain ⟨terms, hterms, heq⟩ := hf
  rw [heq 0]
  have h0 : ∀ t ∈ terms, ((t.1.map fun u => (inner ℝ (0 : Space d) u : ℂ)).prod) * t.2 0 = 0 := by
    intro t ht
    have hlen : 1 ≤ t.1.length := le_trans hm (hterms t ht).1
    cases h : t.1 with
    | nil => simp [h] at hlen
    | cons u rest => simp [inner_zero_left]
  clear heq f
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h0 t List.mem_cons_self, zero_add]
    exact ih (fun s hs => hterms s (List.mem_cons.mpr (Or.inr hs)))
      (fun s hs => h0 s (List.mem_cons.mpr (Or.inr hs)))

private lemma contDiff_list_inner_prod {d : ℕ} (l : List (Space d)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Space d => (l.map fun w => (inner ℝ y w : ℂ)).prod) := by
  induction l with
  | nil => simpa using contDiff_const
  | cons w ws ihw =>
    simp only [List.map_cons, List.prod_cons]
    exact (Complex.ofRealCLM.contDiff.comp ((innerSL ℝ (E := Space d)).flip w).contDiff).mul ihw

private lemma isVanishOrder_contDiff {d : ℕ} {m : ℕ} {f : Space d → ℂ}
    (hf : IsVanishOrder m f) : ContDiff ℝ (∞ : WithTop ℕ∞) f := by
  obtain ⟨terms, hterms, heq⟩ := hf
  have hfun : f = fun ξ => (terms.map fun t =>
    ((t.1.map fun u => (inner ℝ ξ u : ℂ)).prod) * t.2 ξ).sum := funext heq
  rw [hfun]; clear hfun heq f
  induction terms with
  | nil => simpa using contDiff_const
  | cons t ts iht =>
    simp only [List.map_cons, List.sum_cons]
    exact ((contDiff_list_inner_prod t.1).mul (hterms t List.mem_cons_self).2).add
      (iht fun s hs => hterms s (List.mem_cons_of_mem t hs))

private lemma isVanishOrder_fderiv_apply {d : ℕ} {m : ℕ} {f : Space d → ℂ}
    (hf : IsVanishOrder (m + 1) f) (v : Space d) :
    IsVanishOrder m (fun ξ => fderiv ℝ f ξ v) := by
  obtain ⟨terms, hterms, heq⟩ := hf
  have hsingle : ∀ (l : List (Space d)) (k : ℕ) (g : Space d → ℂ),
      k + 1 ≤ l.length → ContDiff ℝ (∞ : WithTop ℕ∞) g →
      IsVanishOrder k (fun ξ => fderiv ℝ (fun y => ((l.map fun u => (inner ℝ y u : ℂ)).prod) * g y) ξ v) := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons u rest ih =>
      intro k g hlen hg
      have hlen_rest : k ≤ rest.length := by simpa using hlen
      have hlin_deriv : ∀ y : Space d,
          HasFDerivAt (fun z : Space d => (inner ℝ z u : ℂ))
            (Complex.ofRealCLM.comp ((innerSL ℝ (E := Space d)).flip u)) y := fun y =>
        (Complex.ofRealCLM.hasFDerivAt).comp y (((innerSL ℝ (E := Space d)).flip u).hasFDerivAt)
      have hrest_g_smooth : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun y : Space d => (rest.map fun w => (inner ℝ y w : ℂ)).prod * g y) :=
        (contDiff_list_inner_prod rest).mul hg
      have hfderiv_eq : ∀ ξ : Space d,
          fderiv ℝ (fun y => (((u :: rest).map fun w => (inner ℝ y w : ℂ)).prod) * g y) ξ v =
            ((inner ℝ v u : ℂ) * ((rest.map fun w => (inner ℝ ξ w : ℂ)).prod) * g ξ) +
            ((inner ℝ ξ u : ℂ) * fderiv ℝ (fun y => (rest.map fun w => (inner ℝ y w : ℂ)).prod * g y) ξ v) := by
        intro ξ
        have hfun : (fun y : Space d => (((u :: rest).map fun w => (inner ℝ y w : ℂ)).prod) * g y) =
            fun y => (inner ℝ y u : ℂ) * ((rest.map fun w => (inner ℝ y w : ℂ)).prod * g y) := by
          ext y; simp [mul_assoc]
        rw [hfun]
        have hhd := (hlin_deriv ξ).fun_mul (hrest_g_smooth.differentiable (by simp) ξ).hasFDerivAt
        have hfd := congrArg (fun L => L v) hhd.fderiv
        rw [hfd]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
        rw [real_inner_comm u v]; ring
      cases k with
      | zero =>
        refine ⟨[(rest, fun ξ => (inner ℝ v u : ℂ) * g ξ),
                 ([u], fun ξ => fderiv ℝ (fun y => (rest.map fun w => (inner ℝ y w : ℂ)).prod * g y) ξ v)],
          ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨Nat.zero_le _, contDiff_const.mul hg⟩
          · rcases List.mem_singleton.mp ht' with rfl
            exact ⟨Nat.zero_le _, (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hrest_g_smooth.fderiv_right (by simp))⟩
        · intro ξ; dsimp only; rw [hfderiv_eq ξ]; simp [mul_assoc, mul_comm]
      | succ k' =>
        obtain ⟨ts_rest, hts_rest, heq_rest⟩ := ih k' g hlen_rest hg
        let ts_new : List (List (Space d) × (Space d → ℂ)) :=
          (rest, fun ξ => (inner ℝ v u : ℂ) * g ξ) ::
            ts_rest.map fun t => (u :: t.1, t.2)
        refine ⟨ts_new, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨hlen_rest, contDiff_const.mul hg⟩
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'
            exact ⟨Nat.succ_le_succ (hts_rest s hs).1, (hts_rest s hs).2⟩
        · intro ξ
          dsimp only
          have hrest_ξ := heq_rest ξ
          dsimp only at hrest_ξ
          rw [hfderiv_eq ξ, hrest_ξ]
          simp only [ts_new, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
          congr 1
          · ring
          · have hmul_sum : ∀ (L : List (List (Space d) × (Space d → ℂ))),
                (inner ℝ ξ u : ℂ) * (L.map fun t => ((t.1.map fun w => (inner ℝ ξ w : ℂ)).prod) * t.2 ξ).sum =
                  (L.map fun t => (((u :: t.1).map fun w => (inner ℝ ξ w : ℂ)).prod) * t.2 ξ).sum := by
              intro L; induction L with
              | nil => simp
              | cons a as iha => simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_add, iha, mul_assoc]
            exact hmul_sum ts_rest
  have hsum : ∀ (L : List (List (Space d) × (Space d → ℂ))),
      (∀ t ∈ L, m + 1 ≤ t.1.length ∧ ContDiff ℝ (∞ : WithTop ℕ∞) t.2) →
      IsVanishOrder m (fun ξ => fderiv ℝ (fun y => (L.map fun t =>
        ((t.1.map fun u => (inner ℝ y u : ℂ)).prod) * t.2 y).sum) ξ v) := by
    intro L hL
    induction L with
    | nil =>
      refine ⟨[], by simp, fun ξ => by simp⟩
    | cons a as iha =>
      have ha := hL a List.mem_cons_self
      have has : ∀ t ∈ as, m + 1 ≤ t.1.length ∧ ContDiff ℝ (∞ : WithTop ℕ∞) t.2 :=
        fun t ht => hL t (List.mem_cons_of_mem a ht)
      obtain ⟨ts1, hts1, heq1⟩ := hsingle a.1 m a.2 ha.1 ha.2
      obtain ⟨ts2, hts2, heq2⟩ := iha has
      have ha_smooth : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun y : Space d => ((a.1.map fun u => (inner ℝ y u : ℂ)).prod) * a.2 y) :=
        (contDiff_list_inner_prod a.1).mul ha.2
      have has_smooth : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun y : Space d => (as.map fun t => ((t.1.map fun u => (inner ℝ y u : ℂ)).prod) * t.2 y).sum) :=
        isVanishOrder_contDiff ⟨as, has, fun _ => rfl⟩
      refine ⟨ts1 ++ ts2, fun t ht => ?_, fun ξ => ?_⟩
      · rcases List.mem_append.mp ht with h1 | h2
        · exact hts1 t h1
        · exact hts2 t h2
      · dsimp only
        have hfun : (fun y : Space d => ((a :: as).map fun t =>
            ((t.1.map fun u => (inner ℝ y u : ℂ)).prod) * t.2 y).sum) =
            fun y => (((a.1.map fun u => (inner ℝ y u : ℂ)).prod) * a.2 y) +
              (as.map fun t => ((t.1.map fun u => (inner ℝ y u : ℂ)).prod) * t.2 y).sum := by
          ext y; simp
        rw [hfun, fderiv_fun_add (ha_smooth.differentiable (by simp) ξ) (has_smooth.differentiable (by simp) ξ)]
        have h1_ξ := heq1 ξ; dsimp only at h1_ξ
        have h2_ξ := heq2 ξ; dsimp only at h2_ξ
        simp [h1_ξ, h2_ξ, List.map_append, List.sum_append]
  have hfun_eq : f = fun y => (terms.map fun t =>
      ((t.1.map fun u => (inner ℝ y u : ℂ)).prod) * t.2 y).sum := funext heq
  rw [hfun_eq]
  exact hsum terms hterms

private lemma iteratedFDeriv_zero_of_isVanishOrder {d : ℕ} :
    ∀ (k m : ℕ) {f : Space d → ℂ}, k < m → IsVanishOrder m f →
      iteratedFDeriv ℝ k f 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro m f hkm hf
    ext v
    simp [iteratedFDeriv_zero_apply, isVanishOrder_zero_at_origin (by omega : 1 ≤ m) hf]
  | succ k ih =>
    intro m f hkm hf
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hf_smooth := isVanishOrder_contDiff hf
    ext v
    rw [iteratedFDeriv_succ_apply_right]
    have hcomp : iteratedFDeriv ℝ k (fun ξ => fderiv ℝ f ξ (v (Fin.last k))) 0 (Fin.init v) =
        iteratedFDeriv ℝ k (fderiv ℝ f) 0 (Fin.init v) (v (Fin.last k)) := by
      have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left
        (ContinuousLinearMap.apply ℝ ℂ (v (Fin.last k)))
        (((hf_smooth.fderiv_right (by simp)).contDiffAt (x := (0 : Space d))).of_le
          (WithTop.coe_le_coe.mpr le_top))
        (i := k) le_rfl
      exact congrArg (fun M => M (Fin.init v)) h1
    have hstep := isVanishOrder_fderiv_apply hf (v (Fin.last k))
    rw [← hcomp, ih m' (by omega) hstep]
    rfl

private lemma isVanishOrder_normSq_pow_mul {d : ℕ} (M : ℕ) {h : Space d → ℂ}
    (hh : ContDiff ℝ (∞ : WithTop ℕ∞) h) :
    IsVanishOrder (2 * M) (fun ξ : Space d => (((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M) * h ξ) := by
  induction M with
  | zero =>
    refine ⟨[([], h)], by simp [hh], fun ξ => by simp⟩
  | succ M ih =>
    obtain ⟨terms, hterms, heq⟩ := ih
    let newTerms : List (List (Space d) × (Space d → ℂ)) :=
      (List.finRange d).flatMap fun i =>
        terms.map fun t => (EuclideanSpace.single i (1 : ℝ) :: EuclideanSpace.single i (1 : ℝ) :: t.1, t.2)
    refine ⟨newTerms, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, ht'⟩ := List.mem_flatMap.mp ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht'
      exact ⟨by have := (hterms s hs).1; simp; omega, (hterms s hs).2⟩
    · intro ξ
      have hnorm_sq : ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
          ((List.finRange d).map fun i : Fin d =>
            (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ) *
            (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ)).sum := by
        have h1 : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => Real.norm_eq_abs _ ▸ sq_abs _
        rw [h1, Complex.ofReal_sum]
        have hsum_list : ∀ g : Fin d → ℂ, (∑ i : Fin d, g i) = ((List.finRange d).map g).sum := fun g =>
          Fin.sum_univ_def g
        rw [hsum_list]
        congr 1; refine List.map_congr_left fun i _ => ?_
        simp [EuclideanSpace.inner_single_right, sq]
      dsimp only
      have hih_ξ := heq ξ
      dsimp only at hih_ξ
      rw [pow_succ', mul_assoc, hih_ξ, hnorm_sq]
      simp only [newTerms, List.map_flatMap, List.map_map, Function.comp_def]
      have hsum_flatMap : ∀ (L : List (Fin d)) (F : Fin d → List ℂ),
          (L.flatMap F).sum = (L.map fun a => (F a).sum).sum := by
        intro L F; induction L with
        | nil => simp
        | cons a as iha => simp [List.flatMap_cons, List.sum_append, iha]
      rw [hsum_flatMap (List.finRange d)]
      have hdist : ∀ (L : List (Fin d)),
          (L.map fun i : Fin d => (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ) *
              (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ)).sum *
            (terms.map fun t => ((t.1.map fun u => (inner ℝ ξ u : ℂ)).prod) * t.2 ξ).sum =
          (L.map fun i : Fin d =>
            (terms.map fun t =>
              (((EuclideanSpace.single i (1 : ℝ) :: EuclideanSpace.single i (1 : ℝ) :: t.1).map
                fun u => (inner ℝ ξ u : ℂ)).prod) * t.2 ξ).sum).sum := by
        intro L; induction L with
        | nil => simp
        | cons i is ihL =>
          simp only [List.map_cons, List.sum_cons, add_mul, ihL]
          congr 1
          have hinner : ∀ (ts : List (List (Space d) × (Space d → ℂ))) (a : ℂ),
              a * (ts.map fun t => ((t.1.map fun u => (inner ℝ ξ u : ℂ)).prod) * t.2 ξ).sum =
                (ts.map fun t => a * (((t.1.map fun u => (inner ℝ ξ u : ℂ)).prod) * t.2 ξ)).sum := by
            intro ts a; induction ts with
            | nil => simp
            | cons x xs ihx => simp [mul_add, ihx]
          rw [hinner]
          congr 1; refine List.map_congr_left fun t _ => ?_
          simp [mul_assoc]
      exact hdist (List.finRange d)

/-- **Vanishing Bump Construction**: For `d ≥ 3`, there exists `ψ : 𝓢(Space d, ℂ)` such that:
1. `tsupport ψ ⊆ closedBall 0 1`,
2. `iteratedFDeriv ℝ k (𝓕 ψ) 0 = 0` for all `k < d + 2`,
3. `𝓕 ψ ξ ≠ 0` for all `1/4 ≤ ‖ξ‖ ≤ 4`,
4. `‖𝓕 ψ ξ‖ ≤ C * min (‖ξ‖^(d+2)) ((1 + ‖ξ‖)^{-(d+2)})` for all `ξ`. -/
private lemma exists_vanishing_bump (d : ℕ) (hd : 3 ≤ d) :
    ∃ (ψ : SchwartzMap (Space d) ℂ) (C_ψ : ℝ), 0 < C_ψ ∧
      tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1 ∧
      (∀ k : ℕ, k < d + 2 → iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0) ∧
      (∀ ξ : Space d, (1 / 4 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 4 → fourierTransform (fun x => ψ x) ξ ≠ 0) ∧
      (∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2)) ∧
      (∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) := by
  let b : ContDiffBump (0 : Space d) :=
    { rIn := 1 / 40, rOut := 1 / 20, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let φ₀Fun : Space d → ℂ := fun x => (b x : ℂ)
  have hφ₀_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ₀Fun :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hφ₀_supp : tsupport φ₀Fun ⊆ Metric.closedBall (0 : Space d) (1 / 20) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have hmem : x ∈ Function.support b := fun h0 => hx (by simp [φ₀Fun, h0])
    rw [b.support_eq] at hmem; exact Metric.ball_subset_closedBall hmem
  have hφ₀_cpt : HasCompactSupport φ₀Fun :=
    (isCompact_closedBall (0 : Space d) (1 / 20)).of_isClosed_subset (isClosed_tsupport _) hφ₀_supp
  let φ₀ : 𝓢(Space d, ℂ) := compactSupportToSchwartz φ₀Fun hφ₀_smooth hφ₀_cpt
  set M : ℕ := d + 2 with hM_def
  let ψFun : Space d → ℂ := (laplacian^[M]) φ₀Fun
  have hiter : ∀ n : ℕ,
      ContDiff ℝ (∞ : WithTop ℕ∞) ((laplacian^[n]) φ₀Fun) ∧
      tsupport ((laplacian^[n]) φ₀Fun) ⊆ Metric.closedBall (0 : Space d) (1 / 20) ∧
      (∀ ξ : Space d, fourierTransform ((laplacian^[n]) φ₀Fun) ξ =
        ((-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ n * fourierTransform φ₀Fun ξ) := by
    intro n; induction n with
    | zero => exact ⟨hφ₀_smooth, hφ₀_supp, fun ξ => by simp⟩
    | succ n ih =>
      obtain ⟨hsm, hsp, hft⟩ := ih
      have hcpt : HasCompactSupport ((laplacian^[n]) φ₀Fun) :=
        (isCompact_closedBall (0 : Space d) (1 / 20)).of_isClosed_subset (isClosed_tsupport _) hsp
      have hstep_eq : (laplacian^[n + 1]) φ₀Fun = laplacian ((laplacian^[n]) φ₀Fun) :=
        Function.iterate_succ_apply' laplacian n φ₀Fun
      rw [hstep_eq]
      refine ⟨contDiff_laplacian hsm, tsupport_laplacian_subset Metric.isClosed_closedBall hsp, fun ξ => ?_⟩
      rw [fourierTransform_laplacian hsm hcpt ξ, hft ξ, ← mul_assoc, ← pow_succ']
  obtain ⟨hψ_smooth, hψ_supp20, hψ_ft⟩ := hiter M
  have hψ_supp : tsupport ψFun ⊆ Metric.closedBall (0 : Space d) 1 :=
    hψ_supp20.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hψ_cpt : HasCompactSupport ψFun :=
    (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset (isClosed_tsupport _) hψ_supp
  let ψ : 𝓢(Space d, ℂ) := compactSupportToSchwartz ψFun hψ_smooth hψ_cpt
  have hφ₀_ft_pt : ∀ ξ : Space d, fourierTransform φ₀Fun ξ = (𝓕 φ₀) ξ := fun ξ => by
    rw [fourierTransform_eq_fourier]; exact (congrFun (SchwartzMap.fourier_coe φ₀) ξ).symm
  have hvan : ∀ k : ℕ, k < d + 2 → iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0 := by
    intro k hk
    have hfun : fourierTransform (fun x => ψ x) =
        fun ξ : Space d => (((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ M) *
          ((((-4 * Real.pi ^ 2 : ℝ) : ℂ) ^ M) * (𝓕 φ₀) ξ) := by
      ext ξ
      change fourierTransform ψFun ξ = _
      rw [hψ_ft ξ, hφ₀_ft_pt ξ]
      have : ((-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) =
          ((-4 * Real.pi ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, mul_pow]; ring
    rw [hfun]
    have hh : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun ξ : Space d => (((-4 * Real.pi ^ 2 : ℝ) : ℂ) ^ M) * (𝓕 φ₀) ξ) :=
      contDiff_const.mul (𝓕 φ₀).smooth'
    have hord := isVanishOrder_normSq_pow_mul M hh
    exact iteratedFDeriv_zero_of_isVanishOrder k (2 * M) (by omega) hord
  have hnonvan : ∀ ξ : Space d, (1 / 4 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 4 →
      fourierTransform (fun x => ψ x) ξ ≠ 0 := by
    intro ξ hlo hhi
    change fourierTransform ψFun ξ ≠ 0
    rw [hψ_ft ξ]
    refine mul_ne_zero (pow_ne_zero M ?_) ?_
    · rw [Complex.ofReal_ne_zero]
      have hsq : (0 : ℝ) < ‖ξ‖ ^ 2 := by nlinarith
      have hpi : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      nlinarith
    · intro h0
      have hre0 : (fourierTransform φ₀Fun ξ).re = 0 := by rw [h0]; simp
      have hint_φ : Integrable (fun x : Space d => φ₀Fun x * ePhase (-inner ℝ x ξ)) volume :=
        (hφ₀_smooth.continuous.mul (continuous_ePhase.comp (continuous_id.inner continuous_const).neg)).integrable_of_hasCompactSupport hφ₀_cpt.mul_right
      have hre_pt : ∀ x : Space d, (φ₀Fun x * ePhase (-inner ℝ x ξ)).re =
          b x * Real.cos (2 * Real.pi * inner ℝ x ξ) := fun x => by
        simp only [φ₀Fun, ePhase]
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((-inner ℝ x ξ : ℝ) : ℂ) =
            ((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re,
          show -2 * Real.pi * inner ℝ x ξ = -(2 * Real.pi * inner ℝ x ξ) by ring, Real.cos_neg]
      have hre_eq : (fourierTransform φ₀Fun ξ).re =
          ∫ x : Space d, b x * Real.cos (2 * Real.pi * inner ℝ x ξ) := by
        unfold fourierTransform
        have hre_comm := Complex.reCLM.integral_comp_comm hint_φ
        rw [← Complex.reCLM_apply, ← hre_comm]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact hre_pt x
      have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hpt_le : ∀ x : Space d,
          Real.cos (2 * Real.pi / 5) * b x ≤ b x * Real.cos (2 * Real.pi * inner ℝ x ξ) := by
        intro x
        by_cases hx : ‖x‖ ≤ 1 / 20
        · have habs : |2 * Real.pi * inner ℝ x ξ| ≤ 2 * Real.pi / 5 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
            have hcs : |inner ℝ x ξ| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
            have hprod : ‖x‖ * ‖ξ‖ ≤ (1 / 20) * 4 :=
              mul_le_mul hx hhi (norm_nonneg ξ) (by norm_num)
            nlinarith [Real.pi_pos]
          have hcos_ge : Real.cos (2 * Real.pi / 5) ≤ Real.cos (2 * Real.pi * inner ℝ x ξ) := by
            rw [← Real.cos_abs (2 * Real.pi * inner ℝ x ξ)]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
          nlinarith [b.nonneg (x := x)]
        · have hb0 : b x = 0 := by
            by_contra hne
            have hmem : x ∈ Function.support b := hne
            rw [b.support_eq] at hmem
            have hcb : ‖x‖ ≤ 1 / 20 := by
              have := Metric.ball_subset_closedBall hmem
              simpa [Metric.mem_closedBall, dist_zero_right, b] using this
            exact hx hcb
          simp [hb0]
      have hint_b : Integrable (fun x : Space d => b x) volume :=
        b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hint_cos : Integrable (fun x : Space d => b x * Real.cos (2 * Real.pi * inner ℝ x ξ)) volume :=
        hint_φ.re.congr (Eventually.of_forall hre_pt)
      have hpos_b : 0 < ∫ x : Space d, b x := by
        have hball_pos : 0 < (volume (Metric.ball (0 : Space d) (1 / 40))).toReal :=
          ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
            measure_ball_lt_top.ne
        have hle : (volume (Metric.ball (0 : Space d) (1 / 40))).toReal ≤ ∫ x : Space d, b x := by
          have hind : ∫ x : Space d, (Metric.ball (0 : Space d) (1 / 40)).indicator (fun _ => (1 : ℝ)) x =
              (volume (Metric.ball (0 : Space d) (1 / 40))).toReal := by
            rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
            rfl
          rw [← hind]
          refine integral_mono ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
            (integrableOn_const (hs := measure_ball_lt_top.ne))) hint_b fun x => ?_
          by_cases hx : x ∈ Metric.ball (0 : Space d) (1 / 40)
          · rw [Set.indicator_of_mem hx, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
          · rw [Set.indicator_of_notMem hx]; exact b.nonneg
        linarith
      have hge := integral_mono (hint_b.const_mul _) hint_cos hpt_le
      rw [integral_const_mul, ← hre_eq, hre0] at hge
      linarith [mul_pos hcos_pos hpos_b]
  obtain ⟨B0, hB0⟩ := (𝓕 ψ).decay' 0 0
  obtain ⟨B1, hB1⟩ := (𝓕 ψ).decay' M 0
  obtain ⟨B2, hB2⟩ := (𝓕 φ₀).decay' 0 0
  obtain ⟨B3, hB3⟩ := (𝓕 φ₀).decay' M 0
  have hB0' : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ max B0 0 := fun ξ => by
    have h1 := hB0 ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    rw [fourierTransform_eq_fourier, show FourierTransform.fourier (fun x => ψ x) ξ = (𝓕 ψ) ξ from
      (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm]
    exact h1.trans (le_max_left _ _)
  have hB1' : ∀ ξ : Space d, ‖ξ‖ ^ M * ‖fourierTransform (fun x => ψ x) ξ‖ ≤ max B1 0 := fun ξ => by
    have h1 := hB1 ξ; simp only [norm_iteratedFDeriv_zero] at h1
    rw [fourierTransform_eq_fourier, show FourierTransform.fourier (fun x => ψ x) ξ = (𝓕 ψ) ξ from
      (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm]
    exact h1.trans (le_max_left _ _)
  have hB2' : ∀ ξ : Space d, ‖fourierTransform φ₀Fun ξ‖ ≤ max B2 0 := fun ξ => by
    have h1 := hB2 ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    rw [hφ₀_ft_pt ξ]; exact h1.trans (le_max_left _ _)
  have hB3' : ∀ ξ : Space d, ‖ξ‖ ^ M * ‖fourierTransform φ₀Fun ξ‖ ≤ max B3 0 := fun ξ => by
    have h1 := hB3 ξ; simp only [norm_iteratedFDeriv_zero] at h1
    rw [hφ₀_ft_pt ξ]; exact h1.trans (le_max_left _ _)
  set C_ψ : ℝ := max 1 (max ((4 * Real.pi ^ 2) ^ M * (max B2 0 + max B3 0))
    ((2 : ℝ) ^ M * (max B0 0 + max B1 0)))
  refine ⟨ψ, C_ψ, lt_of_lt_of_le one_pos (le_max_left _ _), hψ_supp, hvan, hnonvan, ?_, ?_⟩
  · intro ξ
    change ‖fourierTransform ψFun ξ‖ ≤ C_ψ * ‖ξ‖ ^ M
    have hrew : ‖fourierTransform ψFun ξ‖ =
        (4 * Real.pi ^ 2) ^ M * (‖ξ‖ ^ M * ‖ξ‖ ^ M) * ‖fourierTransform φ₀Fun ξ‖ := by
      rw [hψ_ft ξ, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by nlinarith [Real.pi_pos, sq_nonneg ‖ξ‖]),
        show -(-4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by ring,
        mul_pow, ← pow_mul, show ‖ξ‖ ^ (2 * M) = ‖ξ‖ ^ M * ‖ξ‖ ^ M by rw [two_mul, pow_add]]
    rw [hrew]
    by_cases hξ : ‖ξ‖ ≤ 1
    · have hpow_le : ‖ξ‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg ξ) hξ
      calc (4 * Real.pi ^ 2) ^ M * (‖ξ‖ ^ M * ‖ξ‖ ^ M) * ‖fourierTransform φ₀Fun ξ‖
          ≤ (4 * Real.pi ^ 2) ^ M * (‖ξ‖ ^ M * 1) * max B2 0 := by
            gcongr; exact hB2' ξ
        _ ≤ (4 * Real.pi ^ 2) ^ M * (max B2 0 + max B3 0) * ‖ξ‖ ^ M := by
            have : (0 : ℝ) ≤ (4 * Real.pi ^ 2) ^ M * ‖ξ‖ ^ M := by positivity
            have : 0 ≤ max B3 0 := le_max_right _ _
            nlinarith
        _ ≤ C_ψ * ‖ξ‖ ^ M :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg (norm_nonneg ξ) M)
    · calc (4 * Real.pi ^ 2) ^ M * (‖ξ‖ ^ M * ‖ξ‖ ^ M) * ‖fourierTransform φ₀Fun ξ‖
          = (4 * Real.pi ^ 2) ^ M * (‖ξ‖ ^ M * ‖fourierTransform φ₀Fun ξ‖) * ‖ξ‖ ^ M := by ring
        _ ≤ (4 * Real.pi ^ 2) ^ M * max B3 0 * ‖ξ‖ ^ M := by
            gcongr; exact hB3' ξ
        _ ≤ (4 * Real.pi ^ 2) ^ M * (max B2 0 + max B3 0) * ‖ξ‖ ^ M := by
            have : (0 : ℝ) ≤ (4 * Real.pi ^ 2) ^ M * ‖ξ‖ ^ M := by positivity
            have : 0 ≤ max B2 0 := le_max_right _ _
            nlinarith
        _ ≤ C_ψ * ‖ξ‖ ^ M :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg (norm_nonneg ξ) M)
  · intro ξ
    have hpos : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have hpow : (1 + ‖ξ‖) ^ (-(d + 2 : ℝ)) = ((1 + ‖ξ‖) ^ M)⁻¹ := by
      rw [Real.rpow_neg hpos.le, hM_def]; norm_cast
    rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos M)]
    have h1 : (1 + ‖ξ‖) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖ξ‖ ^ M) := by
      have hmax : 1 + ‖ξ‖ ≤ 2 * max 1 ‖ξ‖ := by
        rcases le_total 1 ‖ξ‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc (1 + ‖ξ‖) ^ M ≤ (2 * max 1 ‖ξ‖) ^ M := pow_le_pow_left₀ hpos.le hmax M
        _ = 2 ^ M * (max 1 ‖ξ‖) ^ M := mul_pow _ _ _
        _ ≤ 2 ^ M * (1 + ‖ξ‖ ^ M) := by
            gcongr
            rcases le_total 1 ‖ξ‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg ξ) M]
    calc ‖fourierTransform (fun x => ψ x) ξ‖ * (1 + ‖ξ‖) ^ M
        ≤ ‖fourierTransform (fun x => ψ x) ξ‖ * ((2 : ℝ) ^ M * (1 + ‖ξ‖ ^ M)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (2 : ℝ) ^ M * (‖fourierTransform (fun x => ψ x) ξ‖ + ‖ξ‖ ^ M * ‖fourierTransform (fun x => ψ x) ξ‖) := by ring
      _ ≤ (2 : ℝ) ^ M * (max B0 0 + max B1 0) := by gcongr; exact hB0' ξ; exact hB1' ξ
      _ ≤ C_ψ := (le_max_right _ _).trans (le_max_right _ _)

/-- **Companion Cutoff `β`**: Given `part : RadialDyadicPartition d` and `ψ` with
`𝓕 ψ ξ ≠ 0` on `1/4 ≤ ‖ξ‖ ≤ 4`, construct `β : 𝓢(Space d, ℂ)` with
`tsupport β ⊆ {1/4 ≤ ‖ξ‖ ≤ 4}` and `(𝓕 ψ ξ)^2 * β ξ = 1` on `tsupport part.η`. -/
private lemma exists_companion_beta {d : ℕ}
    (part : RadialDyadicPartition d) (ψ : SchwartzMap (Space d) ℂ)
    (hψ_nv : ∀ ξ : Space d, (1 / 4 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 4 → fourierTransform (fun x => ψ x) ξ ≠ 0) :
    ∃ β : SchwartzMap (Space d) ℂ,
      tsupport (fun ξ => β ξ) ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4} ∧
      (∀ ξ ∈ tsupport part.η, (fourierTransform (fun x => ψ x) ξ) ^ 2 * β ξ = 1) := by
  let χ₀ : Space d → ℂ := fun ξ => stdAnnularCutoff ‖ξ‖
  obtain ⟨hstd_sm, _, hstd_supp, hstd_one⟩ := stdAnnularCutoff_props
  have hχ₀_supp : tsupport χ₀ ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4} := by
    refine closure_minimal (fun ξ hne => ?_)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    exact hstd_supp (subset_closure hne)
  have hχ₀_sm : ContDiff ℝ (∞ : WithTop ℕ∞) χ₀ := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ‖ξ‖ < 1 / 8
    · have hev : χ₀ =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with y hy
        by_contra hne
        have hmem := hstd_supp (subset_closure hne)
        linarith [hmem.1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : ξ ≠ 0 := by intro h0; subst h0; norm_num at hξ
      exact hstd_sm.contDiffAt.comp ξ (contDiffAt_norm ℝ hne)
  let gFun : Space d → ℂ := fun ξ => (fourierTransform (fun x => ψ x) ξ) ^ 2
  have hgFun_sm : ContDiff ℝ (∞ : WithTop ℕ∞) gFun := by
    have heq : gFun = fun ξ => ((𝓕 ψ) ξ) ^ 2 := by
      ext ξ; simp only [gFun]; rw [fourierTransform_eq_fourier]
      exact congrArg (· ^ 2) (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
    rw [heq]; exact (𝓕 ψ).smooth'.pow 2
  let βFun : Space d → ℂ := fun ξ => χ₀ ξ * (gFun ξ)⁻¹
  have hβ_supp : tsupport βFun ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4} := by
    refine closure_minimal (fun ξ hne => ?_)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    have hχne : χ₀ ξ ≠ 0 := fun h0 => hne (by simp [βFun, h0])
    exact hχ₀_supp (subset_closure hχne)
  have hβ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) βFun := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hmem : (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4
    · have hne : gFun ξ ≠ 0 := pow_ne_zero 2 (hψ_nv ξ hmem.1 hmem.2)
      have hnsq_ne : Complex.normSq (gFun ξ) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
      have hinv_eq : (fun y => (gFun y)⁻¹) =
          fun y => (Complex.normSq (gFun y))⁻¹ • (starRingEnd ℂ) (gFun y) := by
        ext y
        by_cases hy : gFun y = 0
        · simp [hy]
        · rw [Complex.real_smul, Complex.ofReal_inv]
          apply mul_left_cancel₀ hy
          rw [mul_inv_cancel₀ hy, ← mul_assoc, mul_comm (gFun y), mul_assoc, Complex.mul_conj,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hy).ne')]
      have hinv_at : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y => (gFun y)⁻¹) ξ := by
        rw [hinv_eq]
        exact ((contDiff_normSq_comp hgFun_sm).contDiffAt.inv hnsq_ne).smul
          (contDiff_conj_comp hgFun_sm).contDiffAt
      exact hχ₀_sm.contDiffAt.mul hinv_at
    · have hnot : ξ ∉ {y : Space d | (1 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 4} := hmem
      have hcl : IsClosed {y : Space d | (1 / 4 : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ 4} :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      have hev : βFun =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with y hy
        by_contra hne; exact hy (hβ_supp (subset_closure hne))
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hβ_cpt : HasCompactSupport βFun :=
    (isCompact_closedBall (0 : Space d) 4).of_isClosed_subset (isClosed_tsupport _)
      (hβ_supp.trans fun ξ hξ => by simp [Metric.mem_closedBall, hξ.2])
  refine ⟨compactSupportToSchwartz βFun hβ_sm hβ_cpt, hβ_supp, fun ξ hξ => ?_⟩
  have hann := part.supp_annulus hξ
  have h1 : χ₀ ξ = 1 := hstd_one ‖ξ‖ hann.1.le hann.2.le
  have hne : gFun ξ ≠ 0 := pow_ne_zero 2 (hψ_nv ξ (by linarith [hann.1]) (by linarith [hann.2]))
  change gFun ξ * (χ₀ ξ * (gFun ξ)⁻¹) = 1
  rw [h1, one_mul, mul_inv_cancel₀ hne]

/-! ### NEW CODE FOR PART 2A: Lorentz Property (i), Fatou, L^{p,p} = p^{-1/p} L^p, LP Synthesis -/

/-- Minkowski's inequality in `L^r` (`1 ≤ r`) for `ℝ≥0∞`-valued measurable functions. -/
private lemma lintegral_rpow_add_le_minkowski {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr : 1 ≤ r) {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, (f x + g x) ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ x, (f x) ^ r ∂μ) ^ (1 / r) + (∫⁻ x, (g x) ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp [lintegral_add_left hf]
  · set S := ∫⁻ x, (f x + g x) ^ r ∂μ
    by_cases hS0 : S = 0
    · simp only [hS0, one_div]
      rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hr0)]; exact zero_le
    · by_cases hSt : S = ⊤
      · have hle : S ≤ ENNReal.ofReal ((2 : ℝ) ^ r) *
            ((∫⁻ x, (f x) ^ r ∂μ) + (∫⁻ x, (g x) ^ r ∂μ)) := by
          calc S ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ r) * ((f x) ^ r + (g x) ^ r) ∂μ :=
                lintegral_mono fun x => ennreal_add_rpow_le (f x) (g x) hr0.le
            _ = ENNReal.ofReal ((2 : ℝ) ^ r) * ∫⁻ x, ((f x) ^ r + (g x) ^ r) ∂μ :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ = _ := by rw [lintegral_add_left (hf.pow_const r)]
        have hfg_top : (∫⁻ x, (f x) ^ r ∂μ) + (∫⁻ x, (g x) ^ r ∂μ) = ⊤ := by
          by_contra hne
          have hlt : ENNReal.ofReal ((2 : ℝ) ^ r) *
              ((∫⁻ x, (f x) ^ r ∂μ) + (∫⁻ x, (g x) ^ r ∂μ)) < ⊤ :=
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hne)
          rw [hSt] at hle; exact (lt_of_le_of_lt hle hlt).ne rfl
        rcases ENNReal.add_eq_top.mp hfg_top with hft | hgt
        · rw [hft, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr0), top_add]; exact le_top
        · rw [hgt, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr0), add_top]; exact le_top
      · set r' := r / (r - 1)
        have hconj : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr1, by
          simp only [r']; field_simp [sub_ne_zero.mpr hr1.ne']; ring⟩
        have hr1_pos : 0 < r - 1 := sub_pos.mpr hr1
        have hf_mul_meas : Measurable (fun x : α => f x * (f x + g x) ^ (r - 1)) :=
          Measurable.mul hf ((Measurable.add hf hg).pow_const (r - 1))
        have hfg_pow_meas : Measurable (fun x : α => (f x + g x) ^ (r - 1)) :=
          (Measurable.add hf hg).pow_const (r - 1)
        have hsplit : S = (∫⁻ x, f x * (f x + g x) ^ (r - 1) ∂μ) +
            (∫⁻ x, g x * (f x + g x) ^ (r - 1) ∂μ) := by
          rw [← lintegral_add_left hf_mul_meas]
          refine lintegral_congr fun x => ?_
          rw [← add_mul]
          conv_lhs => rw [show r = 1 + (r - 1) by ring]
          rw [ENNReal.rpow_add_of_nonneg 1 (r - 1) zero_le_one hr1_pos.le, ENNReal.rpow_one]
        have hho1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.aemeasurable hfg_pow_meas.aemeasurable
        have hho2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hg.aemeasurable hfg_pow_meas.aemeasurable
        have hpow_r' : ∫⁻ x, ((f x + g x) ^ (r - 1)) ^ r' ∂μ = S := by
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul]
          congr 1; simp only [r']; field_simp [hr1_pos.ne']
        change (∫⁻ x, f x * (f x + g x) ^ (r - 1) ∂μ) ≤
          (∫⁻ x, f x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, ((f x + g x) ^ (r - 1)) ^ r' ∂μ) ^ (1 / r') at hho1
        change (∫⁻ x, g x * (f x + g x) ^ (r - 1) ∂μ) ≤
          (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, ((f x + g x) ^ (r - 1)) ^ r' ∂μ) ^ (1 / r') at hho2
        rw [hpow_r'] at hho1 hho2
        have hS_le : S ≤ ((∫⁻ x, (f x) ^ r ∂μ) ^ (1 / r) + (∫⁻ x, (g x) ^ r ∂μ) ^ (1 / r)) *
            S ^ (1 / r') := by
          rw [add_mul]; exact hsplit.le.trans (add_le_add hho1 hho2)
        have hSr'_ne0 : S ^ (1 / r') ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hSt).ne'
        have hSr'_net : S ^ (1 / r') ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) hSt
        have hS_eq : S ^ (1 / r) * S ^ (1 / r') = S := by
          rw [← ENNReal.rpow_add _ _ hS0 hSt]
          simp only [one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
        conv_lhs at hS_le => rw [← hS_eq]
        have hmul := mul_le_mul hS_le (le_refl (S ^ (1 / r'))⁻¹) zero_le zero_le
        rwa [mul_assoc, ENNReal.mul_inv_cancel hSr'_ne0 hSr'_net, mul_one,
          mul_assoc, ENNReal.mul_inv_cancel hSr'_ne0 hSr'_net, mul_one] at hmul

end

end ZeroLossLocalSmoothing.Proofs
