-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.RadialMultKernel
import all ZeroLossLocalSmoothing.Proofs.RadialMultKernel
public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

open Finset MeasureTheory Set Filter Topology SchwartzMap FourierTransform
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- **Section 9.1(i) — Lorentz Minkowski inequality across countable decompositions**:
For `0 < p`, `p ≤ q ≤ ∞`, and any countable family with
`μ {|F| > t} ≤ ∑' i, ν_i {|G_i| > t}` for all `t > 0`,
`‖F‖_{L^{p,q}(μ)}^p ≤ ∑' i, ‖G_i‖_{L^{p,q}(ν_i)}^p`. -/
private lemma eLorentzNorm_rpow_le_tsum_of_dist_le
    {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    (F : α → ℂ) (μ : Measure α) (G : ι → β → ℂ) (ν : ι → Measure β)
    (hdist : ∀ t : ℝ, 0 < t → μ {x : α | t < ‖F x‖} ≤ ∑' i : ι, ν i {y : β | t < ‖G i y‖}) :
    (eLorentzNorm F p q μ) ^ p ≤ ∑' i : ι, (eLorentzNorm (G i) p q (ν i)) ^ p := by
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  by_cases hqt : q = ⊤
  · subst hqt
    rw [eLorentzNorm_top_eq F hp μ]
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ p ≤
          ∑' i : ι, (eLorentzNorm (G i) p ⊤ (ν i)) ^ p := by
      intro t ht
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        ENNReal.rpow_one]
      calc ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}
          ≤ ENNReal.ofReal t ^ p * ∑' i : ι, ν i {y : β | t < ‖G i y‖} :=
            mul_le_mul le_rfl (hdist t ht) zero_le zero_le
        _ = ∑' i : ι, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖} := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' i : ι, (eLorentzNorm (G i) p ⊤ (ν i)) ^ p := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            have hle : ENNReal.ofReal t * (ν i {y : β | t < ‖G i y‖}) ^ (1 / p) ≤
                eLorentzNorm (G i) p ⊤ (ν i) := by
              rw [eLorentzNorm_top_eq (G i) hp (ν i)]
              exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
                ENNReal.ofReal s * (ν i {y : β | s < ‖G i y‖}) ^ (1 / p)) t ht
            calc ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}
                = (ENNReal.ofReal t * (ν i {y : β | t < ‖G i y‖}) ^ (1 / p)) ^ p := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
                    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
              _ ≤ (eLorentzNorm (G i) p ⊤ (ν i)) ^ p := ENNReal.rpow_le_rpow hle hp.le
    have hsup : (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ≤
        (∑' i : ι, (eLorentzNorm (G i) p ⊤ (ν i)) ^ p) ^ (1 / p) := by
      refine iSup₂_le fun t ht => ?_
      calc ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)
          = ((ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        _ ≤ (∑' i : ι, (eLorentzNorm (G i) p ⊤ (ν i)) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (h1 t ht) (by positivity)
    calc (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ p
        ≤ ((∑' i : ι, (eLorentzNorm (G i) p ⊤ (ν i)) ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hsup hp.le
      _ = ∑' i : ι, (eLorentzNorm (G i) p ⊤ (ν i)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · set qR := q.toReal
    have hqR_pos : 0 < qR := ENNReal.toReal_pos hq0 hqt
    have hp_le_qR : p ≤ qR := by
      have := ENNReal.toReal_mono hqt hq
      rwa [ENNReal.toReal_ofReal hp.le] at this
    set r := qR / p
    have hr1 : 1 ≤ r := (one_le_div hp).mpr hp_le_qR
    have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
    let w : Measure ℝ :=
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity (fun t => (ENNReal.ofReal t)⁻¹)
    have hw_meas : Measurable (fun t : ℝ => (ENNReal.ofReal t)⁻¹) :=
      ENNReal.continuous_ofReal.measurable.inv
    have hnorm_eq_F : (eLorentzNorm F p q μ) ^ p =
        (∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * μ {z : α | t < ‖F z‖}) ^ r ∂w) ^ (1 / r) := by
      rw [eLorentzNorm_finite_eq F hp hq0 hqt μ, ← ENNReal.rpow_mul,
        show (1 / qR) * p = 1 / r by simp only [r]; field_simp [hp.ne', hqR_pos.ne']]
      congr 1
      have hmeas_g : Measurable (fun t : ℝ => (ENNReal.ofReal t ^ p * μ {z : α | t < ‖F z‖}) ^ r) :=
        ((ENNReal.continuous_ofReal.measurable.pow_const p).mul
          (eLorentzNorm_measurable_dist F μ)).pow_const r
      rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hmeas_g]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal t) _ hqR_pos.le,
        ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal t ^ p) _ hr0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show p * r = qR by simp only [r]; field_simp [hp.ne'],
        show (1 / p) * qR = r by simp only [r]; ring, mul_comm]
    have hnorm_eq_G : ∀ i : ι, (eLorentzNorm (G i) p q (ν i)) ^ p =
        (∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * ν i {z : β | t < ‖G i z‖}) ^ r ∂w) ^ (1 / r) := by
      intro i
      rw [eLorentzNorm_finite_eq (G i) hp hq0 hqt (ν i), ← ENNReal.rpow_mul,
        show (1 / qR) * p = 1 / r by simp only [r]; field_simp [hp.ne', hqR_pos.ne']]
      congr 1
      have hmeas_g : Measurable (fun t : ℝ => (ENNReal.ofReal t ^ p * ν i {z : β | t < ‖G i z‖}) ^ r) :=
        ((ENNReal.continuous_ofReal.measurable.pow_const p).mul
          (eLorentzNorm_measurable_dist (G i) (ν i))).pow_const r
      rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hmeas_g]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal t) _ hqR_pos.le,
        ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal t ^ p) _ hr0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show p * r = qR by simp only [r]; field_simp [hp.ne'],
        show (1 / p) * qR = r by simp only [r]; ring, mul_comm]
    rw [hnorm_eq_F]
    simp_rw [hnorm_eq_G]
    have hfin : ∀ s : Finset ι,
        (∫⁻ t : ℝ, (∑ i ∈ s, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r ∂w) ^ (1 / r) ≤
          ∑ i ∈ s, (∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r ∂w) ^ (1 / r) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, one_div]
        rw [ENNReal.zero_rpow_of_pos hr0, lintegral_zero, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr0)]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hma : Measurable (fun t : ℝ => ENNReal.ofReal t ^ p * ν a {y : β | t < ‖G a y‖}) :=
          (ENNReal.continuous_ofReal.measurable.pow_const p).mul (eLorentzNorm_measurable_dist (G a) (ν a))
        have hms : Measurable (fun t : ℝ => ∑ i ∈ s, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) :=
          Finset.measurable_sum s fun i _ =>
            (ENNReal.continuous_ofReal.measurable.pow_const p).mul (eLorentzNorm_measurable_dist (G i) (ν i))
        exact (lintegral_rpow_add_le_minkowski hr1 hma hms).trans (add_le_add le_rfl ih)
    by_cases hι : IsEmpty ι
    · have h0 : ∀ t ∈ Ioi (0 : ℝ), μ {x : α | t < ‖F x‖} = 0 := fun t ht => by
        have := hdist t ht; simp [tsum_empty] at this; exact this
      have hmeas_F : Measurable (fun t : ℝ => (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r) :=
        ((ENNReal.continuous_ofReal.measurable.pow_const p).mul
          (eLorentzNorm_measurable_dist F μ)).pow_const r
      have hint0 : ∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r ∂w = 0 := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hmeas_F]
        trans ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞)
        · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          simp [h0 t ht, ENNReal.zero_rpow_of_pos hr0]
        · simp
      rw [hint0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)]; exact zero_le
    · rw [not_isEmpty_iff] at hι
      obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat ι
      classical
      let S_n : ℕ → Finset ι := fun n =>
        (Finset.range n).biUnion fun k =>
          if h : ∃ i : ι, e i = k then {Classical.choose h} else ∅
      have hS_mono : Monotone S_n := by
        intro m n hmn i hi
        simp only [S_n, Finset.mem_biUnion, Finset.mem_range] at hi ⊢
        obtain ⟨k, hk, hmem⟩ := hi
        exact ⟨k, lt_of_lt_of_le hk hmn, hmem⟩
      have hS_cov : ∀ i : ι, ∃ n : ℕ, i ∈ S_n n := fun i => by
        refine ⟨e i + 1, ?_⟩
        simp only [S_n, Finset.mem_biUnion, Finset.mem_range]
        refine ⟨e i, Nat.lt_succ_self _, ?_⟩
        have hex : ∃ j : ι, e j = e i := ⟨i, rfl⟩
        rw [dif_pos hex, Finset.mem_singleton]
        exact (he_inj (Classical.choose_spec hex)).symm
      have hpt_sup : ∀ t : ℝ, 0 < t →
          (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r ≤
            ⨆ n : ℕ, (∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r := by
        intro t ht
        have h1 : ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖} ≤
            ⨆ n : ℕ, ∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖} := by
          calc ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}
              ≤ ENNReal.ofReal t ^ p * ∑' i : ι, ν i {y : β | t < ‖G i y‖} :=
                mul_le_mul le_rfl (hdist t ht) zero_le zero_le
            _ = ∑' i : ι, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖} := ENNReal.tsum_mul_left.symm
            _ = ⨆ s : Finset ι, ∑ i ∈ s, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖} :=
                ENNReal.tsum_eq_iSup_sum
            _ ≤ ⨆ n : ℕ, ∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖} := by
                refine iSup_le fun s => ?_
                have hex_n : ∃ N : ℕ, s ⊆ S_n N := by
                  induction s using Finset.induction_on with
                  | empty => exact ⟨0, Finset.empty_subset _⟩
                  | insert a s _ ihs =>
                    obtain ⟨N1, hN1⟩ := hS_cov a
                    obtain ⟨N2, hN2⟩ := ihs
                    refine ⟨max N1 N2, Finset.insert_subset ?_ ?_⟩
                    · exact hS_mono (le_max_left _ _) hN1
                    · exact hN2.trans (hS_mono (le_max_right _ _))
                obtain ⟨N, hN⟩ := hex_n
                exact (Finset.sum_le_sum_of_subset hN).trans
                  (le_iSup (fun n => ∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) N)
        exact (ENNReal.rpow_le_rpow h1 hr0.le).trans (ennreal_iSup_rpow_le _ hr0)
      have hmeas_n : ∀ n : ℕ,
          Measurable (fun t : ℝ => (∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r) := fun n =>
        (Finset.measurable_sum (S_n n) fun i _ =>
          (ENNReal.continuous_ofReal.measurable.pow_const p).mul
            (eLorentzNorm_measurable_dist (G i) (ν i))).pow_const r
      have hmono_n : Monotone (fun n : ℕ => fun t : ℝ =>
          (∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r) := fun m n hmn t =>
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (hS_mono hmn)) hr0.le
      have hmeas_F : Measurable (fun t : ℝ => (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r) :=
        ((ENNReal.continuous_ofReal.measurable.pow_const p).mul
          (eLorentzNorm_measurable_dist F μ)).pow_const r
      have hint_le : ∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r ∂w ≤
          ⨆ n : ℕ, ∫⁻ t : ℝ, (∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r ∂w := by
        rw [← lintegral_iSup hmeas_n hmono_n,
          lintegral_withDensity_eq_lintegral_mul _ hw_meas hmeas_F,
          lintegral_withDensity_eq_lintegral_mul _ hw_meas (Measurable.iSup hmeas_n)]
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
        exact mul_le_mul le_rfl (hpt_sup t ht) zero_le zero_le
      calc (∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * μ {x : α | t < ‖F x‖}) ^ r ∂w) ^ (1 / r)
          ≤ (⨆ n : ℕ, ∫⁻ t : ℝ, (∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r ∂w) ^ (1 / r) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ ≤ ⨆ n : ℕ, (∫⁻ t : ℝ, (∑ i ∈ S_n n, ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r ∂w) ^ (1 / r) :=
            ennreal_iSup_rpow_le _ (one_div_pos.mpr hr0)
        _ ≤ ∑' i : ι, (∫⁻ t : ℝ, (ENNReal.ofReal t ^ p * ν i {y : β | t < ‖G i y‖}) ^ r ∂w) ^ (1 / r) :=
            iSup_le fun n => (hfin (S_n n)).trans (ENNReal.sum_le_tsum (S_n n))

/-- **Fatou's lemma for `eLorentzNorm`**: If `G n → F` a.e. and `eLorentzNorm (G n) p q μ ≤ B`
for all `n`, then `eLorentzNorm F p q μ ≤ B`. -/
private lemma eLorentzNorm_le_of_tendsto_ae
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) (q : ℝ≥0∞)
    {F : α → ℂ} {G : ℕ → α → ℂ}
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (F x)))
    {B : ℝ≥0∞} (hB : ∀ n : ℕ, eLorentzNorm (G n) p q μ ≤ B) :
    eLorentzNorm F p q μ ≤ B := by
  by_cases hq0 : q = 0
  · subst hq0; unfold eLorentzNorm; simp
  · have hdist_liminf : ∀ t : ℝ,
        μ {x : α | t < ‖F x‖} ≤ liminf (fun n => μ {x : α | t < ‖G n x‖}) atTop := by
      intro t
      let A : ℕ → Set α := fun m => ⋂ n ≥ m, {x : α | t < ‖G n x‖}
      have hsub : {x : α | t < ‖F x‖} ≤ᵐ[μ] ⋃ m : ℕ, A m := by
        filter_upwards [hlim] with x hx hFx
        have hnorm : Tendsto (fun n => ‖G n x‖) atTop (𝓝 ‖F x‖) := hx.norm
        have hev : ∀ᶠ n in atTop, t < ‖G n x‖ := hnorm.eventually (Ioi_mem_nhds hFx)
        obtain ⟨m, hm⟩ := eventually_atTop.mp hev
        exact Set.mem_iUnion.mpr ⟨m, Set.mem_iInter₂.mpr fun n hn => hm n hn⟩
      have hmono : Monotone A := fun m₁ m₂ h12 x hx => by
        simp only [A, Set.mem_iInter] at hx ⊢
        exact fun n hn => hx n (le_trans h12 hn)
      calc μ {x : α | t < ‖F x‖} ≤ μ (⋃ m : ℕ, A m) := measure_mono_ae hsub
        _ = ⨆ m : ℕ, μ (A m) := hmono.measure_iUnion
        _ ≤ ⨆ m : ℕ, ⨅ n ≥ m, μ {x : α | t < ‖G n x‖} := by
            refine iSup_mono fun m => le_iInf₂ fun n hn => measure_mono ?_
            exact Set.iInter₂_subset n hn
        _ = liminf (fun n => μ {x : α | t < ‖G n x‖}) atTop := by
            rw [Filter.liminf_eq_iSup_iInf_of_nat]
    by_cases hqt : q = ⊤
    · subst hqt
      rw [eLorentzNorm_top_eq F hp μ]
      refine iSup₂_le fun t ht => ?_
      have hterm : ∀ n : ℕ, ENNReal.ofReal t * (μ {x : α | t < ‖G n x‖}) ^ (1 / p) ≤ B := fun n => by
        refine le_trans ?_ (hB n)
        rw [eLorentzNorm_top_eq (G n) hp μ]
        exact le_iSup₂ (f := fun s (_ : s ∈ Ioi (0 : ℝ)) =>
          ENNReal.ofReal s * (μ {x : α | s < ‖G n x‖}) ^ (1 / p)) t ht
      have hinf_le : ⨆ m : ℕ, ⨅ n ≥ m, μ {x : α | t < ‖G n x‖} ≤
          (B / ENNReal.ofReal t) ^ p := by
        refine iSup_le fun m => ?_
        have hm := iInf₂_le m (le_refl m) (f := fun n (_ : n ≥ m) => μ {x : α | t < ‖G n x‖})
        refine hm.trans ?_
        have h1 := hterm m
        have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
        have h2 : (μ {x : α | t < ‖G m x‖}) ^ (1 / p) ≤ B / ENNReal.ofReal t := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact h1
        calc μ {x : α | t < ‖G m x‖}
            = ((μ {x : α | t < ‖G m x‖}) ^ (1 / p)) ^ p := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
          _ ≤ (B / ENNReal.ofReal t) ^ p := ENNReal.rpow_le_rpow h2 hp.le
      have hmu_le : μ {x : α | t < ‖F x‖} ≤ (B / ENNReal.ofReal t) ^ p := by
        refine (hdist_liminf t).trans ?_
        rwa [Filter.liminf_eq_iSup_iInf_of_nat]
      calc ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)
          ≤ ENNReal.ofReal t * ((B / ENNReal.ofReal t) ^ p) ^ (1 / p) :=
            mul_le_mul le_rfl (ENNReal.rpow_le_rpow hmu_le (by positivity)) zero_le zero_le
        _ = ENNReal.ofReal t * (B / ENNReal.ofReal t) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
        _ = B := ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
    · set qR := q.toReal
      have hqR_pos : 0 < qR := ENNReal.toReal_pos hq0 hqt
      rw [eLorentzNorm_finite_eq F hp hq0 hqt μ]
      let g : ℕ → ℝ → ℝ≥0∞ := fun n t =>
        (ENNReal.ofReal t * (μ {x : α | t < ‖G n x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹
      have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n =>
        ((ENNReal.continuous_ofReal.measurable.mul
          ((eLorentzNorm_measurable_dist (G n) μ).pow_const (1 / p))).pow_const qR).mul
          ENNReal.continuous_ofReal.measurable.inv
      have hpt : ∀ t : ℝ,
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹ ≤
            liminf (fun n => g n t) atTop := by
        intro t
        have h1 : (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹ =
            (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) * (μ {x : α | t < ‖F x‖}) ^ (qR / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ← ENNReal.rpow_mul,
            show (1 / p) * qR = qR / p by ring]; ring
        have h2 : ∀ n : ℕ, g n t =
            (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) * (μ {x : α | t < ‖G n x‖}) ^ (qR / p) := fun n => by
          simp only [g]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ← ENNReal.rpow_mul,
            show (1 / p) * qR = qR / p by ring]; ring
        rw [h1]
        simp_rw [h2]
        have hr_pos : 0 < qR / p := div_pos hqR_pos hp
        -- Monotonicity of `c * x^r` with `liminf`: `c * (liminf u_n)^r ≤ liminf (c * u_n^r)`
        rw [Filter.liminf_eq_iSup_iInf_of_nat]
        have hpow_liminf : (liminf (fun n => μ {x : α | t < ‖G n x‖}) atTop) ^ (qR / p) ≤
            ⨆ m : ℕ, ⨅ n ≥ m, (μ {x : α | t < ‖G n x‖}) ^ (qR / p) := by
          rw [Filter.liminf_eq_iSup_iInf_of_nat]
          refine (ennreal_iSup_rpow_le _ hr_pos).trans (iSup_mono fun m => ?_)
          exact le_iInf₂ fun n hn => ENNReal.rpow_le_rpow (iInf₂_le n hn) hr_pos.le
        calc (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) * (μ {x : α | t < ‖F x‖}) ^ (qR / p)
            ≤ (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) *
                (liminf (fun n => μ {x : α | t < ‖G n x‖}) atTop) ^ (qR / p) :=
              mul_le_mul le_rfl (ENNReal.rpow_le_rpow (hdist_liminf t) hr_pos.le) zero_le zero_le
          _ ≤ (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) *
                ⨆ m : ℕ, ⨅ n ≥ m, (μ {x : α | t < ‖G n x‖}) ^ (qR / p) :=
              mul_le_mul le_rfl hpow_liminf zero_le zero_le
          _ = ⨆ m : ℕ, (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) *
                ⨅ n ≥ m, (μ {x : α | t < ‖G n x‖}) ^ (qR / p) := ENNReal.mul_iSup _ _
          _ ≤ ⨆ m : ℕ, ⨅ n ≥ m, (ENNReal.ofReal t ^ qR * (ENNReal.ofReal t)⁻¹) *
                (μ {x : α | t < ‖G n x‖}) ^ (qR / p) :=
              iSup_mono fun m => le_iInf₂ fun n hn =>
                mul_le_mul le_rfl (iInf₂_le n hn) zero_le zero_le
      have hint : ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹ ≤
            B ^ qR := by
        calc ∫⁻ t in Ioi (0 : ℝ),
              (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹
            ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun n => g n t) atTop := lintegral_mono hpt
          _ ≤ liminf (fun n => ∫⁻ t in Ioi (0 : ℝ), g n t) atTop := lintegral_liminf_le hg_meas
          _ ≤ B ^ qR := by
              rw [Filter.liminf_eq_iSup_iInf_of_nat]
              refine iSup_le fun m => (iInf₂_le m (le_refl m)).trans ?_
              have hBm := hB m
              rw [eLorentzNorm_finite_eq (G m) hp hq0 hqt μ] at hBm
              calc ∫⁻ t in Ioi (0 : ℝ), g m t
                  = ((∫⁻ t in Ioi (0 : ℝ), g m t) ^ (1 / qR)) ^ qR := by
                    rw [← ENNReal.rpow_mul, one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one]
                _ ≤ B ^ qR := ENNReal.rpow_le_rpow hBm hqR_pos.le
      calc (∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ qR * (ENNReal.ofReal t)⁻¹) ^ (1 / qR)
          ≤ (B ^ qR) ^ (1 / qR) := ENNReal.rpow_le_rpow hint (by positivity)
        _ = B := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one]

/-- Exact diagonal Lorentz identity: `eLorentzNorm F p (ofReal p) μ = p^{-1/p} * eLpNorm F (ofReal p) μ`. -/
private lemma eLorentzNorm_diag_eq_eLpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {p : ℝ} (hp : 0 < p) {F : α → ℂ} (hF : Measurable F) :
    eLorentzNorm F p (ENNReal.ofReal p) μ =
      ENNReal.ofReal (p ^ (-(1 / p))) * eLpNorm F (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLorentzNorm_finite_eq F hp hp0 hpt μ, ENNReal.toReal_ofReal hp.le,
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

/-! ### Dyadic Dilation `psiDil` and Lemma 9.2(a) (LP Synthesis) -/

private def psiDil {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (k : ℤ) (x : Space d) : ℂ :=
  ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * ψ (((2 : ℝ) ^ k) • x)

private lemma psiDil_integrable {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (k : ℤ) :
    Integrable (psiDil ψ k) volume := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h1 : Integrable (fun x : Space d => ψ (((2 : ℝ) ^ k) • x)) volume :=
    (ψ.integrable (μ := volume)).comp_smul hs.ne'
  exact h1.const_mul _

private lemma lintegral_norm_psiDil {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (k : ℤ) :
    ∫⁻ x : Space d, ENNReal.ofReal ‖psiDil ψ k x‖ =
      ∫⁻ x : Space d, ENNReal.ofReal ‖ψ x‖ := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have h1 : ∀ x : Space d, ENNReal.ofReal ‖psiDil ψ k x‖ =
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) * ENNReal.ofReal ‖ψ (((2 : ℝ) ^ k) • x)‖ := fun x => by
    simp only [psiDil, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs.le d)]
    exact ENNReal.ofReal_mul (pow_nonneg hs.le d)
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ k) hs.ne')).toMeasurableEquiv
  have hcoe : (e : Space d → Space d) = (((2 : ℝ) ^ k) • ·) := by ext x; simp [e, Units.smul_def]
  have hchg : ∫⁻ x : Space d, ENNReal.ofReal ‖ψ (((2 : ℝ) ^ k) • x)‖ =
      ENNReal.ofReal ((((2 : ℝ) ^ k) ^ d)⁻¹) * ∫⁻ y : Space d, ENNReal.ofReal ‖ψ y‖ := by
    change ∫⁻ x : Space d, (fun y => ENNReal.ofReal ‖ψ y‖) (e x) = _
    rw [← lintegral_map_equiv (fun y => ENNReal.ofReal ‖ψ y‖) e, hcoe,
      Measure.map_addHaar_smul (volume : Measure (Space d)) hs.ne',
      hdim, abs_of_pos (inv_pos.mpr (pow_pos hs d)), lintegral_smul_measure, smul_eq_mul]
  rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le d),
    mul_inv_cancel₀ (pow_pos hs d).ne', ENNReal.ofReal_one, one_mul]

private lemma fourierTransform_psiDil {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (k : ℤ) (ξ : Space d) :
    fourierTransform (psiDil ψ k) ξ = fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  unfold fourierTransform psiDil
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have hph : ∀ x : Space d, ePhase (-inner ℝ x ξ) =
      ePhase (-inner ℝ (((2 : ℝ) ^ k) • x) (((2 : ℝ) ^ (-k)) • ξ)) := fun x => by
    congr 2
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← zpow_add₀ (by norm_num),
      add_neg_cancel, zpow_zero, one_mul]
  simp_rw [hph]
  have hchg : ∫ x : Space d, ψ (((2 : ℝ) ^ k) • x) *
        ePhase (-inner ℝ (((2 : ℝ) ^ k) • x) (((2 : ℝ) ^ (-k)) • ξ)) =
      ((((((2 : ℝ) ^ k) ^ d)⁻¹ : ℝ) : ℂ)) *
        ∫ y : Space d, ψ y * ePhase (-inner ℝ y (((2 : ℝ) ^ (-k)) • ξ)) := by
    have hsm := Measure.integral_comp_smul (μ := (volume : Measure (Space d)))
      (fun y : Space d => ψ y * ePhase (-inner ℝ y (((2 : ℝ) ^ (-k)) • ξ))) ((2 : ℝ) ^ k)
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hs d)), Complex.real_smul] at hsm
    exact hsm
  rw [hchg, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hs d).ne',
    Complex.ofReal_one, one_mul]

private lemma tsupport_psiDil_subset {d : ℕ} {ψ : SchwartzMap (Space d) ℂ}
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1) (k : ℤ) :
    tsupport (psiDil ψ k) ⊆ Metric.closedBall (0 : Space d) ((2 : ℝ) ^ (-k)) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have hψne : ψ (((2 : ℝ) ^ k) • x) ≠ 0 := fun h0 => hx (by simp [psiDil, h0])
  have hmem := hsupp (subset_closure hψne)
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le] at hmem ⊢
  have hmul := mul_le_mul_of_nonneg_left hmem (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-k))
  rwa [← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul, mul_one] at hmul

/-- Uniform Littlewood–Paley square sum `∑_{k ∈ K} |𝓕(ψ_k)(ξ)|² ≤ B_LP` from vanishing + decay of `𝓕 ψ`. -/
private lemma psiDil_sum_sq_bound {d : ℕ} {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC : 0 < C_ψ)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ B_LP : ℝ, 0 < B_LP ∧ ∀ (K : Finset ℤ) (ξ : Space d),
      ∑ k ∈ K, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2 ≤ B_LP := by
  have hsum_geom : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ m ≤ 4 / 3 := by
    intro N
    have h1 := geom_sum_eq (x := (4 : ℝ)⁻¹) (by norm_num) N
    rw [h1]
    have hnn : 0 ≤ ((4 : ℝ)⁻¹) ^ N := by positivity
    have hden : (4 : ℝ)⁻¹ - 1 = -(3 / 4) := by norm_num
    rw [hden, div_neg]
    linarith
  set B_LP : ℝ := C_ψ ^ 2 * (8 / 3)
  refine ⟨B_LP, by positivity, fun K ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ k : ℤ, fourierTransform (psiDil ψ k) 0 = 0 := fun k => by
      rw [fourierTransform_psiDil, smul_zero]
      have hle := hvan 0
      simp only [norm_zero, zero_pow (by omega : d + 2 ≠ 0), mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simp [h0, B_LP]; positivity
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    -- Find integer `k₀` with `1 ≤ 2^{-k₀} ‖ξ‖ < 2`
    set k₀ : ℤ := Int.floor (Real.log ‖ξ‖ / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk₀_le : (k₀ : ℝ) ≤ Real.log ‖ξ‖ / Real.log 2 := Int.floor_le _
    have hk₀_lt : Real.log ‖ξ‖ / Real.log 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2_le : (2 : ℝ) ^ k₀ ≤ ‖ξ‖ := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hξpos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ hlog2).mp hk₀_le)
    have h2_lt : ‖ξ‖ < (2 : ℝ) ^ (k₀ + 1) := by
      rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hξpos]
      exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hlog2).mp hk₀_lt)
    -- Split `K` into `k > k₀` (`2^{-k} ‖ξ‖ < 1`) and `k ≤ k₀` (`2^{-k} ‖ξ‖ ≥ 1`)
    let K_hi := K.filter (fun k => k₀ < k)
    let K_lo := K.filter (fun k => k ≤ k₀)
    have hsplit : ∑ k ∈ K, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2 =
        (∑ k ∈ K_hi, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2) +
        (∑ k ∈ K_lo, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not K (fun k => k₀ < k)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp [K_lo, not_lt]
    rw [hsplit]
    have hhi_term : ∀ k : ℤ, k₀ < k →
        ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2 ≤ C_ψ ^ 2 * ((4 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by
      intro k hk
      rw [fourierTransform_psiDil]
      have h1 : ‖((2 : ℝ) ^ (-k)) • ξ‖ ≤ (2 : ℝ) ^ (-(k - k₀ - 1)) := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
        calc (2 : ℝ) ^ (-k) * ‖ξ‖ ≤ (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (k₀ + 1) :=
              mul_le_mul_of_nonneg_left h2_lt.le (zpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-(k - k₀ - 1)) := by
              rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      have hpow_le : (2 : ℝ) ^ (-(k - k₀ - 1)) ≤ 1 := by
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hle1 : ‖((2 : ℝ) ^ (-k)) • ξ‖ ^ (d + 2) ≤ (2 : ℝ) ^ (-(k - k₀ - 1)) := by
        have h2 : ‖((2 : ℝ) ^ (-k)) • ξ‖ ^ (d + 2) ≤ ((2 : ℝ) ^ (-(k - k₀ - 1))) ^ (d + 2) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
        have h3 : ((2 : ℝ) ^ (-(k - k₀ - 1))) ^ (d + 2) ≤ ((2 : ℝ) ^ (-(k - k₀ - 1))) ^ 1 :=
          pow_le_pow_of_le_one (zpow_nonneg (by norm_num) _) hpow_le (by omega)
        simpa using h2.trans h3
      have hbn : ‖fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ)‖ ≤
          C_ψ * (2 : ℝ) ^ (-(k - k₀ - 1)) :=
        (hvan _).trans (mul_le_mul_of_nonneg_left hle1 hC.le)
      calc ‖fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2
          ≤ (C_ψ * (2 : ℝ) ^ (-(k - k₀ - 1))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn 2
        _ = C_ψ ^ 2 * ((4 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by
            rw [mul_pow]; congr 1
            have hnn : 0 ≤ k - k₀ - 1 := by omega
            have hcast : ((k - k₀ - 1).toNat : ℤ) = k - k₀ - 1 := Int.toNat_of_nonneg hnn
            conv_lhs => rw [← hcast]
            rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul,
              show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
    have hlo_term : ∀ k : ℤ, k ≤ k₀ →
        ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2 ≤ C_ψ ^ 2 * ((4 : ℝ)⁻¹) ^ (k₀ - k).toNat := by
      intro k hk
      rw [fourierTransform_psiDil]
      have h1 : (2 : ℝ) ^ (k₀ - k) ≤ 1 + ‖((2 : ℝ) ^ (-k)) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
        have h2 : (2 : ℝ) ^ (k₀ - k) ≤ (2 : ℝ) ^ (-k) * ‖ξ‖ := by
          calc (2 : ℝ) ^ (k₀ - k) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k₀ := by
                rw [← zpow_add₀ (by norm_num)]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (-k) * ‖ξ‖ := mul_le_mul_of_nonneg_left h2_le (zpow_nonneg (by norm_num) _)
        linarith
      have hdec1 : (1 + ‖((2 : ℝ) ^ (-k)) • ξ‖) ^ (-(d + 2 : ℝ)) ≤ (2 : ℝ) ^ (-(k₀ - k)) := by
        have hpos : 0 < (2 : ℝ) ^ (k₀ - k) := zpow_pos (by norm_num) _
        have hle1 : (1 + ‖((2 : ℝ) ^ (-k)) • ξ‖) ^ (-(d + 2 : ℝ)) ≤
            ((2 : ℝ) ^ (k₀ - k)) ^ (-(d + 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k₀ - k) := one_le_zpow₀ (by norm_num) (by omega)
        have hle2 : ((2 : ℝ) ^ (k₀ - k)) ^ (-(d + 2 : ℝ)) ≤ ((2 : ℝ) ^ (k₀ - k)) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        have h3 : ((2 : ℝ) ^ (k₀ - k)) ^ (-1 : ℝ) = (2 : ℝ) ^ (-(k₀ - k)) := by
          rw [Real.rpow_neg_one, zpow_neg]
        exact (hle1.trans hle2).trans_eq h3
      have hbn : ‖fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ)‖ ≤
          C_ψ * (2 : ℝ) ^ (-(k₀ - k)) :=
        (hdec _).trans (mul_le_mul_of_nonneg_left hdec1 hC.le)
      calc ‖fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2
          ≤ (C_ψ * (2 : ℝ) ^ (-(k₀ - k))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn 2
        _ = C_ψ ^ 2 * ((4 : ℝ)⁻¹) ^ (k₀ - k).toNat := by
            rw [mul_pow]; congr 1
            have hnn : 0 ≤ k₀ - k := by omega
            have hcast : ((k₀ - k).toNat : ℤ) = k₀ - k := Int.toNat_of_nonneg hnn
            conv_lhs => rw [← hcast]
            rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul,
              show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
    have hhi_sum : ∑ k ∈ K_hi, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2 ≤ C_ψ ^ 2 * (4 / 3) := by
      let img := K_hi.image (fun k => (k - k₀ - 1).toNat)
      set N := (img.sup id) + 1
      have hsub_rng : img ⊆ Finset.range N := fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
      have hinj : Set.InjOn (fun k : ℤ => (k - k₀ - 1).toNat) (K_hi : Set ℤ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, K_hi, Finset.mem_filter] at hk₁ hk₂
        have h1 : ((k₁ - k₀ - 1).toNat : ℤ) = k₁ - k₀ - 1 := Int.toNat_of_nonneg (by omega)
        have h2 : ((k₂ - k₀ - 1).toNat : ℤ) = k₂ - k₀ - 1 := Int.toNat_of_nonneg (by omega)
        dsimp only at heq
        omega
      calc ∑ k ∈ K_hi, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2
          ≤ ∑ k ∈ K_hi, C_ψ ^ 2 * ((4 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat :=
            Finset.sum_le_sum fun k hk => hhi_term k (Finset.mem_filter.mp hk).2
        _ = C_ψ ^ 2 * ∑ k ∈ K_hi, ((4 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := (Finset.mul_sum _ _ _).symm
        _ = C_ψ ^ 2 * ∑ m ∈ img, ((4 : ℝ)⁻¹) ^ m := by
            congr 1; exact (Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h).symm
        _ ≤ C_ψ ^ 2 * ∑ m ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity) (sq_nonneg _)
        _ ≤ C_ψ ^ 2 * (4 / 3) := mul_le_mul_of_nonneg_left (hsum_geom N) (sq_nonneg _)
    have hlo_sum : ∑ k ∈ K_lo, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2 ≤ C_ψ ^ 2 * (4 / 3) := by
      let img := K_lo.image (fun k => (k₀ - k).toNat)
      set N := (img.sup id) + 1
      have hsub_rng : img ⊆ Finset.range N := fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
      have hinj : Set.InjOn (fun k : ℤ => (k₀ - k).toNat) (K_lo : Set ℤ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, K_lo, Finset.mem_filter] at hk₁ hk₂
        have h1 : ((k₀ - k₁).toNat : ℤ) = k₀ - k₁ := Int.toNat_of_nonneg (by omega)
        have h2 : ((k₀ - k₂).toNat : ℤ) = k₀ - k₂ := Int.toNat_of_nonneg (by omega)
        dsimp only at heq
        omega
      calc ∑ k ∈ K_lo, ‖fourierTransform (psiDil ψ k) ξ‖ ^ 2
          ≤ ∑ k ∈ K_lo, C_ψ ^ 2 * ((4 : ℝ)⁻¹) ^ (k₀ - k).toNat :=
            Finset.sum_le_sum fun k hk => hlo_term k (Finset.mem_filter.mp hk).2
        _ = C_ψ ^ 2 * ∑ k ∈ K_lo, ((4 : ℝ)⁻¹) ^ (k₀ - k).toNat := (Finset.mul_sum _ _ _).symm
        _ = C_ψ ^ 2 * ∑ m ∈ img, ((4 : ℝ)⁻¹) ^ m := by
            congr 1; exact (Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h).symm
        _ ≤ C_ψ ^ 2 * ∑ m ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity) (sq_nonneg _)
        _ ≤ C_ψ ^ 2 * (4 / 3) := mul_le_mul_of_nonneg_left (hsum_geom N) (sq_nonneg _)
    dsimp only [B_LP]; linarith

private def dyadicCubeL (d : ℕ) (L : ℝ) (m : Fin d → ℤ) : Set (Space d) :=
  {x : Space d | ∀ i : Fin d, (m i : ℝ) * L ≤ x i ∧ x i < ((m i : ℝ) + 1) * L}

/-- Dyadic cube of scale `k : ℤ` (side length `2^{-k}`) and index `m : Fin d → ℤ`. -/
private abbrev dyadicCube (d : ℕ) (k : ℤ) (m : Fin d → ℤ) : Set (Space d) :=
  dyadicCubeL d ((2 : ℝ) ^ (-k)) m

/-- Center of `dyadicCubeL d L m`. -/
private def cubeCenterL (d : ℕ) (L : ℝ) (m : Fin d → ℤ) : Space d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i : Fin d => ((m i : ℝ) + 1 / 2) * L

/-- Concentric `ℓ^∞`-dilated closed cube of side `c * L` centered at `cubeCenterL d L m`. -/
private def dilCubeL (d : ℕ) (c L : ℝ) (m : Fin d → ℤ) : Set (Space d) :=
  {x : Space d | ∀ i : Fin d, |x i - cubeCenterL d L m i| ≤ (c / 2) * L}

/-- Unique dyadic index at scale `k` containing `x`. -/
private def cubeIndex (d : ℕ) (k : ℤ) (x : Space d) : Fin d → ℤ :=
  fun i => Int.floor ((2 : ℝ) ^ k * x i)

/-- Parent lattice index (floor division by 2 coordinatewise). -/
private def parentIndex {d : ℕ} (m : Fin d → ℤ) : Fin d → ℤ :=
  fun i => m i / 2

/-- `r`-step dyadic ancestor index (`r : ℕ`). -/
private def ancestorIndex {d : ℕ} (r : ℕ) (m : Fin d → ℤ) : Fin d → ℤ :=
  (parentIndex^[r]) m

private lemma measurableSet_dyadicCubeL (d : ℕ) (L : ℝ) (m : Fin d → ℤ) :
    MeasurableSet (dyadicCubeL d L m) := by
  have heq : dyadicCubeL d L m =
      ⋂ i : Fin d, {x : Space d | (m i : ℝ) * L ≤ x i ∧ x i < ((m i : ℝ) + 1) * L} := by
    ext x; simp [dyadicCubeL]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)

private lemma measurableSet_dilCubeL (d : ℕ) (c L : ℝ) (m : Fin d → ℤ) :
    MeasurableSet (dilCubeL d c L m) := by
  have heq : dilCubeL d c L m =
      ⋂ i : Fin d, {x : Space d | |x i - cubeCenterL d L m i| ≤ (c / 2) * L} := by
    ext x; simp [dilCubeL]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le
      (((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable)
      measurable_const

private lemma volume_dyadicCubeL (d : ℕ) {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) :
    volume (dyadicCubeL d L m) = ENNReal.ofReal (L ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : dyadicCubeL d L m =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun i : Fin d => Set.Ico ((m i : ℝ) * L) (((m i : ℝ) + 1) * L)) := by
    ext x; simp [dyadicCubeL, Set.mem_pi]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, show ∀ i : Fin d, ((m i : ℝ) + 1) * L - (m i : ℝ) * L = L by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hL.le]

private lemma volume_dilCubeL (d : ℕ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (m : Fin d → ℤ) :
    volume (dilCubeL d c L m) = ENNReal.ofReal ((c * L) ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : dilCubeL d c L m =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        Set.univ.pi (fun i : Fin d =>
          Set.Icc (cubeCenterL d L m i - (c / 2) * L) (cubeCenterL d L m i + (c / 2) * L)) := by
    ext x
    simp only [dilCubeL, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies, abs_le]
    refine forall_congr' fun i => ?_
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin d,
      (cubeCenterL d L m i + (c / 2) * L) - (cubeCenterL d L m i - (c / 2) * L) = c * L by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (mul_nonneg hc.le hL.le)]

private lemma dyadicCubeL_pairwiseDisjoint (d : ℕ) {L : ℝ} (hL : 0 < L) :
    Pairwise (fun m₁ m₂ : Fin d → ℤ => Disjoint (dyadicCubeL d L m₁) (dyadicCubeL d L m₂)) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i
  have h1 := hx₁ i; have h2 := hx₂ i
  have hlt1 : (m₁ i : ℝ) < (m₂ i : ℝ) + 1 := by nlinarith
  have hlt2 : (m₂ i : ℝ) < (m₁ i : ℝ) + 1 := by nlinarith
  have hi1 : m₁ i < m₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : m₂ i < m₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma mem_dyadicCube_cubeIndex (d : ℕ) (k : ℤ) (x : Space d) :
    x ∈ dyadicCube d k (cubeIndex d k x) := by
  intro i
  have hk : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
  have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have h1 : (cubeIndex d k x i : ℝ) ≤ (2 : ℝ) ^ k * x i := Int.floor_le _
  have h2 : (2 : ℝ) ^ k * x i < (cubeIndex d k x i : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hk.le
    rwa [mul_comm ((2 : ℝ) ^ k), mul_assoc, hinv, mul_one] at this
  · have := mul_lt_mul_of_pos_right h2 hk
    rwa [mul_comm ((2 : ℝ) ^ k), mul_assoc, hinv, mul_one] at this

private lemma dyadicCube_subset_parent (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    dyadicCube d (k + 1) m ⊆ dyadicCube d k (parentIndex m) := by
  intro x hx i
  have hxi := hx i
  have h2 : (2 : ℝ) ^ (-k) = 2 * (2 : ℝ) ^ (-(k + 1)) := by
    rw [show -k = 1 + -(k + 1) by ring, zpow_add₀ (by norm_num), zpow_one]
  have hpos : 0 < (2 : ℝ) ^ (-(k + 1)) := zpow_pos (by norm_num) _
  have hdiv1 : 2 * (m i / 2) ≤ m i := by omega
  have hdiv2 : m i + 1 ≤ 2 * (m i / 2 + 1) := by omega
  have hr1 : (2 : ℝ) * ((m i / 2 : ℤ) : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hdiv1
  have hr2 : (m i : ℝ) + 1 ≤ (2 : ℝ) * (((m i / 2 : ℤ) : ℝ) + 1) := by exact_mod_cast hdiv2
  simp only [parentIndex]
  rw [h2]
  constructor <;> nlinarith

private lemma dyadicCube_subset_ancestor (d : ℕ) (k : ℤ) (r : ℕ) (m : Fin d → ℤ) :
    dyadicCube d (k + r) m ⊆ dyadicCube d k (ancestorIndex r m) := by
  induction r generalizing k m with
  | zero => simp [ancestorIndex]
  | succ r ih =>
    have h1 : dyadicCube d (k + (r + 1 : ℕ)) m ⊆ dyadicCube d (k + r) (parentIndex m) := by
      have : k + ((r + 1 : ℕ) : ℤ) = (k + (r : ℤ)) + 1 := by omega
      rw [this]
      exact dyadicCube_subset_parent d (k + r) m
    have h2 : dyadicCube d (k + r) (parentIndex m) ⊆ dyadicCube d k (ancestorIndex r (parentIndex m)) :=
      ih k (parentIndex m)
    have hanc : ancestorIndex (r + 1) m = ancestorIndex r (parentIndex m) := by
      simp [ancestorIndex, Function.iterate_succ_apply]
    rw [hanc]
    exact h1.trans h2

private lemma dyadicCube_subset_or_disjoint (d : ℕ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (m₁ m₂ : Fin d → ℤ) :
    dyadicCube d k₂ m₂ ⊆ dyadicCube d k₁ m₁ ∨ Disjoint (dyadicCube d k₂ m₂) (dyadicCube d k₁ m₁) := by
  set r : ℕ := (k₂ - k₁).toNat
  have hr : k₁ + (r : ℤ) = k₂ := by
    have : ((k₂ - k₁).toNat : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (by omega)
    omega
  have hsub : dyadicCube d k₂ m₂ ⊆ dyadicCube d k₁ (ancestorIndex r m₂) := by
    rw [← hr]; exact dyadicCube_subset_ancestor d k₁ r m₂
  by_cases heq : ancestorIndex r m₂ = m₁
  · left; rwa [heq] at hsub
  · right
    exact Disjoint.mono_left hsub (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) heq)

private lemma dist_cubeCenterL_le (d : ℕ) {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ)
    {x : Space d} (hx : x ∈ dyadicCubeL d L m) :
    ‖x - cubeCenterL d L m‖ ≤ Real.sqrt (d : ℝ) * L / 2 := by
  have hsq : ‖x - cubeCenterL d L m‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * L / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin d, ‖(x - cubeCenterL d L m) i‖ ^ 2 ≤ (L / 2) ^ 2 := fun i => by
      have hi := hx i
      have hci : cubeCenterL d L m i = ((m i : ℝ) + 1 / 2) * L := rfl
      rw [PiLp.sub_apply, hci, Real.norm_eq_abs, sq_abs]
      have h1 : -(L / 2) ≤ x i - ((m i : ℝ) + 1 / 2) * L := by linarith
      have h2 : x i - ((m i : ℝ) + 1 / 2) * L ≤ L / 2 := by linarith
      nlinarith
    calc ∑ i : Fin d, ‖(x - cubeCenterL d L m) i‖ ^ 2
        ≤ ∑ _i : Fin d, (L / 2) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * (L / 2) ^ 2 := by simp
      _ = (Real.sqrt (d : ℝ) * L / 2) ^ 2 := by
          rw [mul_div_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (by positivity)

/-! ### 2. Marcinkiewicz Interpolation: Weak `(1, 1)` + Strong `(2, 2)` → Strong `(p, p)` (`1 < p < 2`) -/

private lemma marcinkiewicz_weak1_strong2
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (S : (α → ℂ) → (α → ℝ))
    (hS_nonneg : ∀ f x, 0 ≤ S f x)
    (hS_meas : ∀ f, Measurable f → Measurable (S f))
    (hS_sub : ∀ f₁ f₂, Measurable f₁ → Measurable f₂ → Integrable f₁ μ → Integrable f₂ μ →
      ∀ x, S (fun y => f₁ y + f₂ y) x ≤ S f₁ x + S f₂ x)
    (hS_weak1 : ∀ f, Measurable f → Integrable f μ → ∀ t : ℝ, 0 < t →
      μ {x | t < S f x} ≤ ENNReal.ofReal (A / t) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ)
    (hS_strong2 : ∀ f, Measurable f → Integrable f μ → MemLp f 2 μ →
      ∫⁻ x, ENNReal.ofReal (S f x) ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (B ^ 2) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ (2 : ℝ) ∂μ)
    {f : α → ℂ} (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (S f x) ^ p ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * (A * p / (p - 1) + B ^ 2 * p / (2 - p))) *
        ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ p ∂μ := by
  have hp : 0 < p := by linarith
  -- Layer-cake identity for any nonneg measurable `g : α → ℝ`
  have hlayer : ∀ (g : α → ℝ), (∀ x, 0 ≤ g x) → Measurable g →
      ∫⁻ x, ENNReal.ofReal (g x) ^ p ∂μ =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | t < g x} := by
    intro g hg_nn hg_m
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | t < g x} =
          ∫⁻ x, ({z : ℝ × α | z.1 < g z.2}).indicator
            (fun z => ENNReal.ofReal (p * z.1 ^ (p - 1))) (t, x) ∂μ := fun t _ => by
      have hset : MeasurableSet {x : α | t < g x} := measurableSet_lt measurable_const hg_m
      have hind : (fun x : α => ({z : ℝ × α | z.1 < g z.2}).indicator
          (fun z => ENNReal.ofReal (p * z.1 ^ (p - 1))) (t, x)) =
          ({x : α | t < g x}).indicator (fun _ => ENNReal.ofReal (p * t ^ (p - 1))) := by
        ext x; by_cases hx : t < g x <;> simp [hx]
      rw [hind, lintegral_indicator hset, setLIntegral_const]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hmeas_ind : Measurable (Function.uncurry fun t x =>
        ({z : ℝ × α | z.1 < g z.2}).indicator
          (fun z => ENNReal.ofReal (p * z.1 ^ (p - 1))) (t, x)) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (measurable_fst.pow_const (p - 1)))).indicator
        (measurableSet_lt measurable_fst (hg_m.comp measurable_snd))
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    refine lintegral_congr fun x => ?_
    have hind_x : ∫⁻ t in Ioi (0 : ℝ),
        ({z : ℝ × α | z.1 < g z.2}).indicator
          (fun z => ENNReal.ofReal (p * z.1 ^ (p - 1))) (t, x) =
        ∫⁻ t in Ioo (0 : ℝ) (g x), ENNReal.ofReal (p * t ^ (p - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases h1' : 0 < t <;> by_cases h2' : t < g x <;> simp [h1', h2']
    rw [hind_x]
    by_cases hgx : g x = 0
    · simp [hgx, ENNReal.zero_rpow_of_pos hp]
    · have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hgx)
      have hint_r : IntervalIntegrable (fun t : ℝ => p * t ^ (p - 1)) volume 0 (g x) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
      have hint_oo : IntegrableOn (fun t : ℝ => p * t ^ (p - 1)) (Ioo 0 (g x)) volume :=
        hint_r.1.mono_set Set.Ioo_subset_Ioc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_oo
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hgx_pos.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hp.ne', sub_zero, mul_div_cancel₀ _ hp.ne',
        ENNReal.ofReal_rpow_of_nonneg (hg_nn x) hp.le]
  -- Distribution bound at `2 * t` by splitting `f = f₁ + f₂` at height `t`
  have hdist : ∀ t : ℝ, 0 < t →
      μ {x | 2 * t < S f x} ≤
        ENNReal.ofReal (A / t) * ∫⁻ x, ({y | t < ‖f y‖}).indicator (fun y => ENNReal.ofReal ‖f y‖) x ∂μ +
        ENNReal.ofReal (B ^ 2 / t ^ 2) * ∫⁻ x, ({y | ‖f y‖ ≤ t}).indicator (fun y => ENNReal.ofReal ‖f y‖ ^ (2 : ℝ)) x ∂μ := by
    intro t ht
    let E : Set α := {y | t < ‖f y‖}
    have hE : MeasurableSet E := measurableSet_lt measurable_const hf_meas.norm
    let f₁ : α → ℂ := E.indicator f
    let f₂ : α → ℂ := Eᶜ.indicator f
    have hf₁_m : Measurable f₁ := hf_meas.indicator hE
    have hf₂_m : Measurable f₂ := hf_meas.indicator hE.compl
    have hf₁_int : Integrable f₁ μ := hf_int.indicator hE
    have hf₂_int : Integrable f₂ μ := hf_int.indicator hE.compl
    have hf₂_bdd : ∀ x : α, ‖f₂ x‖ ≤ t := fun x => by
      by_cases hx : x ∈ E
      · simp [f₂, hx, ht.le]
      · rw [show f₂ x = f x from Set.indicator_of_mem hx f]
        exact not_lt.mp hx
    have hf₂_l2 : MemLp f₂ 2 μ := by
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf₂_int.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      have hle : ∫⁻ x, ‖f₂ x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal t * ∫⁻ x, ‖f₂ x‖ₑ ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hf₂_bdd x) (norm_nonneg _))
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂_int.2)
    have hsum : (fun y => f₁ y + f₂ y) = f := by
      ext y; by_cases hy : y ∈ E <;> simp [f₁, f₂, hy]
    have hsub : {x | 2 * t < S f x} ⊆ {x | t < S f₁ x} ∪ {x | t < S f₂ x} := by
      intro x hx; simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
      by_contra h; push Not at h
      have htri : S f x ≤ S f₁ x + S f₂ x := by rw [← hsum]; exact hS_sub f₁ f₂ hf₁_m hf₂_m hf₁_int hf₂_int x
      linarith
    have hweak := hS_weak1 f₁ hf₁_m hf₁_int t ht
    have hcheb : μ {x | t < S f₂ x} ≤ ENNReal.ofReal (B ^ 2 / t ^ 2) * ∫⁻ x, ENNReal.ofReal ‖f₂ x‖ ^ (2 : ℝ) ∂μ := by
      have hm2 : MeasurableSet {x | t < S f₂ x} := measurableSet_lt measurable_const (hS_meas f₂ hf₂_m)
      have hmk : ENNReal.ofReal (t ^ 2) * μ {x | t < S f₂ x} ≤
          ∫⁻ x, ENNReal.ofReal (S f₂ x) ^ (2 : ℝ) ∂μ := by
        calc ENNReal.ofReal (t ^ 2) * μ {x | t < S f₂ x}
            = ∫⁻ _ in {x | t < S f₂ x}, ENNReal.ofReal (t ^ 2) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in {x | t < S f₂ x}, ENNReal.ofReal (S f₂ x) ^ (2 : ℝ) ∂μ := by
              refine lintegral_mono_ae ((ae_restrict_mem hm2).mono fun x hx => ?_)
              rw [ENNReal.ofReal_rpow_of_nonneg (hS_nonneg f₂ x) (by norm_num),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hx.le 2)
          _ ≤ ∫⁻ x, ENNReal.ofReal (S f₂ x) ^ (2 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
      have h1 := hmk.trans (hS_strong2 f₂ hf₂_m hf₂_int hf₂_l2)
      have ht2_ne0 : ENNReal.ofReal (t ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne'
      have hmul := mul_le_mul (le_refl (ENNReal.ofReal (t ^ 2))⁻¹) h1 zero_le zero_le
      rw [← mul_assoc, ENNReal.inv_mul_cancel ht2_ne0 ENNReal.ofReal_ne_top, one_mul,
        ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ht),
        ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div] at hmul
      exact hmul
    have hf₁_eq : (fun y => ENNReal.ofReal ‖f₁ y‖) = E.indicator (fun y => ENNReal.ofReal ‖f y‖) := by
      ext y; by_cases hy : y ∈ E <;> simp [f₁, hy]
    have hf₂_eq : (fun y => ENNReal.ofReal ‖f₂ y‖ ^ (2 : ℝ)) =
        ({y | ‖f y‖ ≤ t}).indicator (fun y => ENNReal.ofReal ‖f y‖ ^ (2 : ℝ)) := by
      ext y; by_cases hy : y ∈ E
      · have hnot : ¬ ‖f y‖ ≤ t := not_le.mpr hy
        simp [f₂, hy, hnot, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      · have hle : ‖f y‖ ≤ t := not_lt.mp hy
        simp [f₂, hy, hle]
    rw [hf₁_eq] at hweak; rw [hf₂_eq] at hcheb
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hweak hcheb)
  -- Change of variable `s = 2 * t` in layer cake
  have hchg : ∫⁻ x, ENNReal.ofReal (S f x) ^ p ∂μ =
      ENNReal.ofReal ((2 : ℝ) ^ p) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | 2 * t < S f x} := by
    rw [hlayer (S f) (hS_nonneg f) (hS_meas f hf_meas)]
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 (2 : ℝ) (by norm_num))).toMeasurableEquiv
    have hpre : ((2 : ℝ) • ·) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t; simp [smul_eq_mul, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]
    have h1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (p * s ^ (p - 1)) * μ {x | s < S f x} =
        ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * (2 * t) ^ (p - 1)) * μ {x | 2 * t < S f x} := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have hmap : Measure.map e (volume : Measure ℝ) = ENNReal.ofReal (2 : ℝ)⁻¹ • volume := by
        change Measure.map ((2 : ℝ) • ·) volume = _
        rw [Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (2 : ℝ) ≠ 0)]
        simp [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 := lintegral_map_equiv (fun s => (Ioi (0 : ℝ)).indicator
        (fun s => ENNReal.ofReal (p * s ^ (p - 1)) * μ {x | s < S f x}) s) e (μ := volume)
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at h2
      have h3 := congrArg (ENNReal.ofReal 2 * ·) h2
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_one, one_mul] at h3
      rw [h3]; congr 1; refine lintegral_congr fun t => ?_
      have he : e t = 2 * t := by simp [e, Units.smul_def]
      rw [he]
      by_cases ht : 0 < t
      · simp [ht, mul_pos (by norm_num : (0 : ℝ) < 2) ht]
      · have hnot : ¬ 0 < 2 * t := by linarith
        simp [ht, hnot]
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.out.le]
    have h2p : 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
    calc 2 * (p * ((2 : ℝ) ^ (p - 1) * t ^ (p - 1))) = (2 * (2 : ℝ) ^ (p - 1)) * (p * t ^ (p - 1)) := by ring
      _ = (2 : ℝ) ^ p * (p * t ^ (p - 1)) := by rw [h2p]
  rw [hchg]
  -- Evaluate the two Fubini integrals
  have hterm1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal (A / t) * ∫⁻ x, ({y | t < ‖f y‖}).indicator (fun y => ENNReal.ofReal ‖f y‖) x ∂μ) =
      ENNReal.ofReal (A * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ p ∂μ := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) *
          (ENNReal.ofReal (A / t) * ∫⁻ x, ({y | t < ‖f y‖}).indicator (fun y => ENNReal.ofReal ‖f y‖) x ∂μ) =
        ∫⁻ x, ({z : ℝ × α | z.1 < ‖f z.2‖}).indicator
          (fun z => ENNReal.ofReal (A * p * z.1 ^ (p - 2)) * ENNReal.ofReal ‖f z.2‖) (t, x) ∂μ := fun t ht => by
      have ht_pos : 0 < t := ht
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht_pos.le _)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      have hpow : p * t ^ (p - 1) * (A / t) = A * p * t ^ (p - 2) := by
        have : t ^ (p - 2) = t ^ (p - 1) / t := by
          rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub ht_pos, Real.rpow_one]
        rw [this]; ring
      by_cases hx : t < ‖f x‖ <;> simp [hx, hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hmeas1 : Measurable (Function.uncurry fun t x =>
        ({z : ℝ × α | z.1 < ‖f z.2‖}).indicator
          (fun z => ENNReal.ofReal (A * p * z.1 ^ (p - 2)) * ENNReal.ofReal ‖f z.2‖) (t, x)) :=
      ((ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (measurable_fst.pow_const (p - 2)))).mul
        (ENNReal.continuous_ofReal.measurable.comp (hf_meas.norm.comp measurable_snd))).indicator
        (measurableSet_lt measurable_fst (hf_meas.norm.comp measurable_snd))
    rw [lintegral_lintegral_swap hmeas1.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have hind_x : ∫⁻ t in Ioi (0 : ℝ),
        ({z : ℝ × α | z.1 < ‖f z.2‖}).indicator
          (fun z => ENNReal.ofReal (A * p * z.1 ^ (p - 2)) * ENNReal.ofReal ‖f z.2‖) (t, x) =
        (∫⁻ t in Ioo (0 : ℝ) ‖f x‖, ENNReal.ofReal (A * p * t ^ (p - 2))) * ENNReal.ofReal ‖f x‖ := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases h1' : 0 < t <;> by_cases h2' : t < ‖f x‖ <;> simp [h1', h2']
    rw [hind_x]
    by_cases hfx : ‖f x‖ = 0
    · simp [hfx, ENNReal.zero_rpow_of_pos hp]
    · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
      have hint_r : IntervalIntegrable (fun t : ℝ => A * p * t ^ (p - 2)) volume 0 ‖f x‖ :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (A * p)
      have hftc : ∫⁻ t in Ioo (0 : ℝ) ‖f x‖, ENNReal.ofReal (A * p * t ^ (p - 2)) =
          ENNReal.ofReal (A * p / (p - 1) * ‖f x‖ ^ (p - 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_r.1.mono_set Set.Ioo_subset_Ioc_self)
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hfx_pos.le,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          show p - 2 + 1 = p - 1 by ring, Real.zero_rpow (by linarith), sub_zero]
        congr 1; ring
      rw [hftc, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, show ‖f x‖ ^ (p - 1) * ‖f x‖ = ‖f x‖ ^ p by
        conv_lhs => arg 2; rw [← Real.rpow_one ‖f x‖]
        rw [← Real.rpow_add hfx_pos, sub_add_cancel]]
  have hterm2 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal (B ^ 2 / t ^ 2) * ∫⁻ x, ({y | ‖f y‖ ≤ t}).indicator (fun y => ENNReal.ofReal ‖f y‖ ^ (2 : ℝ)) x ∂μ) =
      ENNReal.ofReal (B ^ 2 * p / (2 - p)) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ p ∂μ := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) *
          (ENNReal.ofReal (B ^ 2 / t ^ 2) * ∫⁻ x, ({y | ‖f y‖ ≤ t}).indicator (fun y => ENNReal.ofReal ‖f y‖ ^ (2 : ℝ)) x ∂μ) =
        ∫⁻ x, ({z : ℝ × α | ‖f z.2‖ ≤ z.1}).indicator
          (fun z => ENNReal.ofReal (B ^ 2 * p * z.1 ^ (p - 3)) * ENNReal.ofReal ‖f z.2‖ ^ (2 : ℝ)) (t, x) ∂μ := fun t ht => by
      have ht_pos : 0 < t := ht
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ht_pos.le _)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      have hpow : p * t ^ (p - 1) * (B ^ 2 / t ^ 2) = B ^ 2 * p * t ^ (p - 3) := by
        have : t ^ (p - 3) = t ^ (p - 1) / t ^ 2 := by
          rw [show p - 3 = (p - 1) - 2 by ring, Real.rpow_sub ht_pos,
            show t ^ (2 : ℝ) = t ^ 2 by exact_mod_cast Real.rpow_natCast t 2]
        rw [this]; ring
      by_cases hx : ‖f x‖ ≤ t <;> simp [hx, hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hmeas2 : Measurable (Function.uncurry fun t x =>
        ({z : ℝ × α | ‖f z.2‖ ≤ z.1}).indicator
          (fun z => ENNReal.ofReal (B ^ 2 * p * z.1 ^ (p - 3)) * ENNReal.ofReal ‖f z.2‖ ^ (2 : ℝ)) (t, x)) :=
      ((ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (measurable_fst.pow_const (p - 3)))).mul
        ((ENNReal.continuous_ofReal.measurable.comp (hf_meas.norm.comp measurable_snd)).pow_const 2)).indicator
        (measurableSet_le (hf_meas.norm.comp measurable_snd) measurable_fst)
    rw [lintegral_lintegral_swap hmeas2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    by_cases hfx : ‖f x‖ = 0
    · have h0 : ∀ t : ℝ, ({z : ℝ × α | ‖f z.2‖ ≤ z.1}).indicator
          (fun z => ENNReal.ofReal (B ^ 2 * p * z.1 ^ (p - 3)) * ENNReal.ofReal ‖f z.2‖ ^ (2 : ℝ)) (t, x) = 0 := fun t => by
        by_cases ht : ‖f x‖ ≤ t
        · rw [Set.indicator_of_mem ht]; simp [hfx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
        · exact Set.indicator_of_notMem ht _
      simp_rw [h0]
      simp [hfx, ENNReal.zero_rpow_of_pos hp]
    · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
      have hind_x : ∫⁻ t in Ioi (0 : ℝ),
          ({z : ℝ × α | ‖f z.2‖ ≤ z.1}).indicator
            (fun z => ENNReal.ofReal (B ^ 2 * p * z.1 ^ (p - 3)) * ENNReal.ofReal ‖f z.2‖ ^ (2 : ℝ)) (t, x) =
          (∫⁻ t in Ioi ‖f x‖, ENNReal.ofReal (B ^ 2 * p * t ^ (p - 3))) * ENNReal.ofReal ‖f x‖ ^ (2 : ℝ) := by
        rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
        have hIci : ∫⁻ t in Ioi ‖f x‖, ENNReal.ofReal (B ^ 2 * p * t ^ (p - 3)) * ENNReal.ofReal ‖f x‖ ^ (2 : ℝ) =
            ∫⁻ t in Ici ‖f x‖, ENNReal.ofReal (B ^ 2 * p * t ^ (p - 3)) * ENNReal.ofReal ‖f x‖ ^ (2 : ℝ) :=
          setLIntegral_congr Ioi_ae_eq_Ici
        rw [hIci, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_congr fun t => ?_
        by_cases ht : ‖f x‖ ≤ t
        · simp [ht, lt_of_lt_of_le hfx_pos ht]
        · simp [ht]
      rw [hind_x]
      have hftc : ∫⁻ t in Ioi ‖f x‖, ENNReal.ofReal (B ^ 2 * p * t ^ (p - 3)) =
          ENNReal.ofReal (B ^ 2 * p / (2 - p) * ‖f x‖ ^ (p - 2)) := by
        have hint_ioi : IntegrableOn (fun t : ℝ => t ^ (p - 3)) (Ioi ‖f x‖) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hfx_pos
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_ioi.const_mul (B ^ 2 * p))
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (by positivity)
              (Real.rpow_nonneg (lt_trans hfx_pos ht).le _)),
          integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hfx_pos]
        congr 1
        have : p - 3 + 1 = -(2 - p) := by ring
        rw [this, show p - 2 = -(2 - p) by ring]
        field_simp [sub_ne_zero.mpr hp2.ne']
      rw [hftc, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.rpow_add hfx_pos, show p - 2 + 2 = p by ring]
  have hmeas_lhs1 : Measurable (fun t : ℝ => ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal (A / t) * ∫⁻ x, ({y | t < ‖f y‖}).indicator (fun y => ENNReal.ofReal ‖f y‖) x ∂μ)) := by
    refine (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_id.pow_const _))).mul
      ((ENNReal.continuous_ofReal.measurable.comp (measurable_const.div measurable_id)).mul ?_)
    have hmeas_ind : Measurable (Function.uncurry fun t x =>
        ({z : ℝ × α | z.1 < ‖f z.2‖}).indicator (fun z => ENNReal.ofReal ‖f z.2‖) (t, x)) :=
      (ENNReal.continuous_ofReal.measurable.comp (hf_meas.norm.comp measurable_snd)).indicator
        (measurableSet_lt measurable_fst (hf_meas.norm.comp measurable_snd))
    exact hmeas_ind.lintegral_prod_right'
  calc ENNReal.ofReal ((2 : ℝ) ^ p) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | 2 * t < S f x}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal (p * t ^ (p - 1)) *
              (ENNReal.ofReal (A / t) * ∫⁻ x, ({y | t < ‖f y‖}).indicator (fun y => ENNReal.ofReal ‖f y‖) x ∂μ) +
             ENNReal.ofReal (p * t ^ (p - 1)) *
              (ENNReal.ofReal (B ^ 2 / t ^ 2) * ∫⁻ x, ({y | ‖f y‖ ≤ t}).indicator (fun y => ENNReal.ofReal ‖f y‖ ^ (2 : ℝ)) x ∂μ)) := by
        refine mul_le_mul le_rfl (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)) zero_le zero_le
        rw [← mul_add]
        exact mul_le_mul le_rfl (hdist t ht) zero_le zero_le
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          ((ENNReal.ofReal (A * p / (p - 1)) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ p ∂μ) +
           (ENNReal.ofReal (B ^ 2 * p / (2 - p)) * ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ p ∂μ)) := by
        rw [lintegral_add_left hmeas_lhs1, hterm1, hterm2]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p * (A * p / (p - 1) + B ^ 2 * p / (2 - p))) *
          ∫⁻ x, ENNReal.ofReal ‖f x‖ ^ p ∂μ := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-! ### 3. Calderón–Zygmund Decomposition at Height `t > 0` -/

open Classical in
private lemma cz_decomposition (d : ℕ) (hd : 1 ≤ d) {h : Space d → ℂ}
    (hh_meas : Measurable h) (hh_int : Integrable h volume) {t : ℝ} (ht : 0 < t) :
    ∃ (k₀ : ℤ) (isBad : ℕ × (Fin d → ℤ) → Prop) (g b : Space d → ℂ)
      (b_cube : ℕ × (Fin d → ℤ) → Space d → ℂ),
      (∀ x, h x = g x + b x) ∧
      Measurable g ∧ Integrable g volume ∧
      (∀ᵐ x ∂volume, ‖g x‖ ≤ (2 : ℝ) ^ d * t) ∧
      (∫⁻ x, ENNReal.ofReal ‖g x‖ ≤ ∫⁻ x, ENNReal.ofReal ‖h x‖) ∧
      (MemLp g 2 volume ∧
        ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ d * t) * ∫⁻ x, ENNReal.ofReal ‖h x‖) ∧
      Measurable b ∧ Integrable b volume ∧
      (∀ idx, isBad idx → ∀ x, x ∉ dyadicCube d (k₀ + idx.1) idx.2 → b_cube idx x = 0) ∧
      (∀ idx, ¬ isBad idx → ∀ x, b_cube idx x = 0) ∧
      (∀ idx, Measurable (b_cube idx) ∧ Integrable (b_cube idx) volume) ∧
      (∀ idx, ∫ x, b_cube idx x = 0) ∧
      (∀ idx, isBad idx →
        ∫⁻ x, ENNReal.ofReal ‖b_cube idx x‖ ≤
          2 * ∫⁻ x in dyadicCube d (k₀ + idx.1) idx.2, ENNReal.ofReal ‖h x‖) ∧
      (∀ idx₁ idx₂, isBad idx₁ → isBad idx₂ → idx₁ ≠ idx₂ →
        Disjoint (dyadicCube d (k₀ + idx₁.1) idx₁.2) (dyadicCube d (k₀ + idx₂.1) idx₂.2)) ∧
      (∀ x, (∃ idx, isBad idx ∧ x ∈ dyadicCube d (k₀ + idx.1) idx.2 ∧ b x = b_cube idx x) ∨
        ((∀ idx, isBad idx → x ∉ dyadicCube d (k₀ + idx.1) idx.2) ∧ b x = 0)) ∧
      (∑' idx : ℕ × (Fin d → ℤ), (if isBad idx then volume (dyadicCube d (k₀ + idx.1) idx.2) else 0) ≤
        ENNReal.ofReal t⁻¹ * ∫⁻ x, ENNReal.ofReal ‖h x‖) := by
  set I_h : ℝ := ∫ x : Space d, ‖h x‖
  have hIh_nn : 0 ≤ I_h := integral_nonneg fun _ => norm_nonneg _
  have hIh_lint : ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ = ENNReal.ofReal I_h :=
    (ofReal_integral_eq_lintegral_ofReal hh_int.norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (I_h / t)
  set k₀ : ℤ := -(N₀ : ℤ)
  have hpow_ge : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have hvol0 : ∀ m : Fin d → ℤ,
      ENNReal.ofReal I_h ≤ ENNReal.ofReal t * volume (dyadicCube d k₀ m) := by
    intro m
    rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _), ← ENNReal.ofReal_mul ht.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2N : ((2 : ℝ) ^ (-k₀)) ^ d ≥ (2 : ℝ) ^ N₀ := by
      have h1 : (2 : ℝ) ^ (-k₀) = (2 : ℝ) ^ N₀ := by simp [k₀]
      rw [h1]
      calc (2 : ℝ) ^ N₀ = ((2 : ℝ) ^ N₀) ^ 1 := (pow_one _).symm
        _ ≤ ((2 : ℝ) ^ N₀) ^ d := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd
    have hlt : I_h / t ≤ ((2 : ℝ) ^ (-k₀)) ^ d :=
      le_trans hN₀.le ((hpow_ge N₀).trans h2N)
    exact (div_le_iff₀ ht).mp hlt |> fun h => by linarith
  let Q : ℕ × (Fin d → ℤ) → Set (Space d) := fun idx => dyadicCube d (k₀ + idx.1) idx.2
  have hQ_meas : ∀ idx, MeasurableSet (Q idx) := fun idx => measurableSet_dyadicCubeL d _ _
  have hQ_vol_pos : ∀ idx, 0 < volume (Q idx) := fun idx => by
    rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]
    exact ENNReal.ofReal_pos.mpr (pow_pos (zpow_pos (by norm_num) _) d)
  have hQ_vol_lt : ∀ idx, volume (Q idx) < ⊤ := fun idx => by
    rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top
  let isHigh : ℕ × (Fin d → ℤ) → Prop := fun idx =>
    ENNReal.ofReal t * volume (Q idx) < ∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖
  let isBad : ℕ × (Fin d → ℤ) → Prop := fun idx =>
    isHigh idx ∧ ∀ m' < idx.1, ¬ isHigh (m', ancestorIndex (idx.1 - m') idx.2)
  have hnot_high0 : ∀ m : Fin d → ℤ, ¬ isHigh (0, m) := by
    intro m hhi
    have hle : ∫⁻ x in Q (0, m), ENNReal.ofReal ‖h x‖ ≤ ENNReal.ofReal t * volume (Q (0, m)) := by
      calc ∫⁻ x in Q (0, m), ENNReal.ofReal ‖h x‖
          ≤ ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal I_h := hIh_lint
        _ ≤ ENNReal.ofReal t * volume (Q (0, m)) := by simpa [Q] using hvol0 m
    exact not_lt_of_ge hle hhi
  have hbad_pos : ∀ idx, isBad idx → 1 ≤ idx.1 := by
    intro ⟨m, ν⟩ hbad
    cases m with
    | zero => exact absurd hbad.1 (hnot_high0 ν)
    | succ m' => exact Nat.succ_le_succ (Nat.zero_le m')
  -- Pairwise disjointness of bad cubes
  have hdisj : ∀ idx₁ idx₂, isBad idx₁ → isBad idx₂ → idx₁ ≠ idx₂ → Disjoint (Q idx₁) (Q idx₂) := by
    intro ⟨m₁, ν₁⟩ ⟨m₂, ν₂⟩ hb₁ hb₂ hne
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · rcases dyadicCube_subset_or_disjoint d (by omega : k₀ + (m₁ : ℤ) ≤ k₀ + (m₂ : ℤ)) ν₁ ν₂ with hsub | hdj
      · exfalso
        have hsub2 : Q (m₂, ν₂) ⊆ Q (m₁, ancestorIndex (m₂ - m₁) ν₂) := by
          change dyadicCube d (k₀ + (m₂ : ℤ)) ν₂ ⊆ dyadicCube d (k₀ + (m₁ : ℤ)) (ancestorIndex (m₂ - m₁) ν₂)
          have heq : k₀ + (m₂ : ℤ) = (k₀ + (m₁ : ℤ)) + ((m₂ - m₁ : ℕ) : ℤ) := by omega
          rw [heq]; exact dyadicCube_subset_ancestor d (k₀ + m₁) (m₂ - m₁) ν₂
        have hnonempty : (Q (m₂, ν₂)).Nonempty := by
          refine ⟨cubeCenterL d ((2 : ℝ) ^ (-(k₀ + m₂))) ν₂, fun i => ?_⟩
          have hpos : 0 < (2 : ℝ) ^ (-(k₀ + (m₂ : ℤ))) := zpow_pos (by norm_num) _
          change (ν₂ i : ℝ) * _ ≤ ((ν₂ i : ℝ) + 1 / 2) * _ ∧ ((ν₂ i : ℝ) + 1 / 2) * _ < ((ν₂ i : ℝ) + 1) * _
          constructor <;> nlinarith
        obtain ⟨x, hx⟩ := hnonempty
        have hsame : ancestorIndex (m₂ - m₁) ν₂ = ν₁ := by
          by_contra hneq
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
            (hsub2 hx) (hsub hx)
        have hnh := hb₂.2 m₁ hlt
        rw [hsame] at hnh
        exact hnh hb₁.1
      · exact hdj.symm
    · have hν : ν₁ ≠ ν₂ := fun h => hne (by subst h; rfl)
      exact dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hν
    · rcases dyadicCube_subset_or_disjoint d (by omega : k₀ + (m₂ : ℤ) ≤ k₀ + (m₁ : ℤ)) ν₂ ν₁ with hsub | hdj
      · exfalso
        have hsub2 : Q (m₁, ν₁) ⊆ Q (m₂, ancestorIndex (m₁ - m₂) ν₁) := by
          change dyadicCube d (k₀ + (m₁ : ℤ)) ν₁ ⊆ dyadicCube d (k₀ + (m₂ : ℤ)) (ancestorIndex (m₁ - m₂) ν₁)
          have heq : k₀ + (m₁ : ℤ) = (k₀ + (m₂ : ℤ)) + ((m₁ - m₂ : ℕ) : ℤ) := by omega
          rw [heq]; exact dyadicCube_subset_ancestor d (k₀ + m₂) (m₁ - m₂) ν₁
        have hnonempty : (Q (m₁, ν₁)).Nonempty := by
          refine ⟨cubeCenterL d ((2 : ℝ) ^ (-(k₀ + m₁))) ν₁, fun i => ?_⟩
          have hpos : 0 < (2 : ℝ) ^ (-(k₀ + (m₁ : ℤ))) := zpow_pos (by norm_num) _
          change (ν₁ i : ℝ) * _ ≤ ((ν₁ i : ℝ) + 1 / 2) * _ ∧ ((ν₁ i : ℝ) + 1 / 2) * _ < ((ν₁ i : ℝ) + 1) * _
          constructor <;> nlinarith
        obtain ⟨x, hx⟩ := hnonempty
        have hsame : ancestorIndex (m₁ - m₂) ν₁ = ν₂ := by
          by_contra hneq
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
            (hsub2 hx) (hsub hx)
        have hnh := hb₁.2 m₂ hgt
        rw [hsame] at hnh
        exact hnh hb₂.1
      · exact hdj
  -- Parent average bound for bad cubes
  have hbad_upper : ∀ idx, isBad idx →
      ∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖ ≤ ENNReal.ofReal ((2 : ℝ) ^ d * t) * volume (Q idx) := by
    intro ⟨m, ν⟩ hbad
    have hm1 : 1 ≤ m := hbad_pos (m, ν) hbad
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnh : ¬ isHigh (m', parentIndex ν) := by
      have := hbad.2 m' (Nat.lt_succ_self m')
      simpa [ancestorIndex] using this
    have hle_p : ∫⁻ x in Q (m', parentIndex ν), ENNReal.ofReal ‖h x‖ ≤
        ENNReal.ofReal t * volume (Q (m', parentIndex ν)) := not_lt.mp hnh
    have hsub : Q (m' + 1, ν) ⊆ Q (m', parentIndex ν) := by
      change dyadicCube d (k₀ + ((m' + 1 : ℕ) : ℤ)) ν ⊆ dyadicCube d (k₀ + m') (parentIndex ν)
      rw [show k₀ + ((m' + 1 : ℕ) : ℤ) = (k₀ + (m' : ℤ)) + 1 by omega]
      exact dyadicCube_subset_parent d (k₀ + m') ν
    have hvol_p : volume (Q (m', parentIndex ν)) = ENNReal.ofReal ((2 : ℝ) ^ d) * volume (Q (m' + 1, ν)) := by
      have hp1 : 0 < (2 : ℝ) ^ (-(k₀ + (m' : ℤ))) := zpow_pos (by norm_num) _
      have hp2 : 0 < (2 : ℝ) ^ (-(k₀ + ((m' + 1 : ℕ) : ℤ))) := zpow_pos (by norm_num) _
      simp only [Q, volume_dyadicCubeL d hp1, volume_dyadicCubeL d hp2]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← mul_pow]
      congr 1
      rw [show -(k₀ + (m' : ℤ)) = 1 + -(k₀ + ((m' + 1 : ℕ) : ℤ)) by omega,
        zpow_add₀ (by norm_num), zpow_one]
    calc ∫⁻ x in Q (m' + 1, ν), ENNReal.ofReal ‖h x‖
        ≤ ∫⁻ x in Q (m', parentIndex ν), ENNReal.ofReal ‖h x‖ := lintegral_mono_set hsub
      _ ≤ ENNReal.ofReal t * volume (Q (m', parentIndex ν)) := hle_p
      _ = ENNReal.ofReal ((2 : ℝ) ^ d * t) * volume (Q (m' + 1, ν)) := by
          rw [hvol_p, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_comm t]
  -- Define cube averages, `b_cube`, `g`, `b`
  let avg : ℕ × (Fin d → ℤ) → ℂ := fun idx =>
    (((volume (Q idx)).toReal)⁻¹ : ℝ) • ∫ y in Q idx, h y
  have havg_norm : ∀ idx, isBad idx → ‖avg idx‖ ≤ (2 : ℝ) ^ d * t := by
    intro idx hbad
    have hv_pos : 0 < (volume (Q idx)).toReal := ENNReal.toReal_pos (hQ_vol_pos idx).ne' (hQ_vol_lt idx).ne
    have h1 : ‖avg idx‖ ≤ ((volume (Q idx)).toReal)⁻¹ * ∫ y in Q idx, ‖h y‖ := by
      simp only [avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hv_pos.le)
    have h2 : ∫ y in Q idx, ‖h y‖ ≤ ((2 : ℝ) ^ d * t) * (volume (Q idx)).toReal := by
      have hlint := hbad_upper idx hbad
      rw [← ofReal_integral_eq_lintegral_ofReal hh_int.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _),
        ← ENNReal.ofReal_toReal (hQ_vol_lt idx).ne, ← ENNReal.ofReal_mul (by positivity)] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
    calc ‖avg idx‖ ≤ ((volume (Q idx)).toReal)⁻¹ * ∫ y in Q idx, ‖h y‖ := h1
      _ ≤ ((volume (Q idx)).toReal)⁻¹ * (((2 : ℝ) ^ d * t) * (volume (Q idx)).toReal) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hv_pos.le)
      _ = (2 : ℝ) ^ d * t := by field_simp [hv_pos.ne']
  let BadUnion : Set (Space d) := ⋃ idx : ℕ × (Fin d → ℤ), if isBad idx then Q idx else ∅
  have hBadUnion_meas : MeasurableSet BadUnion :=
    MeasurableSet.iUnion fun idx => by split_ifs; exact hQ_meas idx; exact MeasurableSet.empty
  let b_cube : ℕ × (Fin d → ℤ) → Space d → ℂ := fun idx =>
    if isBad idx then (Q idx).indicator (fun y => h y - avg idx) else 0
  let g_cube : ℕ × (Fin d → ℤ) → Space d → ℂ := fun idx =>
    if isBad idx then (Q idx).indicator (fun _ => avg idx) else 0
  let g : Space d → ℂ := fun x =>
    (BadUnionᶜ).indicator h x + ∑' idx : ℕ × (Fin d → ℤ), g_cube idx x
  let b : Space d → ℂ := fun x => h x - g x
  have hg_on_bad : ∀ idx, isBad idx → ∀ x ∈ Q idx, g x = avg idx := by
    intro idx hbad x hx
    have hxU : x ∈ BadUnion := Set.mem_iUnion.mpr ⟨idx, by simp [hbad, hx]⟩
    have htsum : ∑' j : ℕ × (Fin d → ℤ), g_cube j x = g_cube idx x := by
      refine tsum_eq_single idx fun j hne => ?_
      simp only [g_cube]
      split_ifs with hjb
      · have hnot : x ∉ Q j := Set.disjoint_left.mp (hdisj idx j hbad hjb hne.symm) hx
        simp [hnot]
      · rfl
    simp [g, hxU, htsum, g_cube, hbad, hx]
  have hg_on_good : ∀ x, x ∉ BadUnion → g x = h x := by
    intro x hx
    have h0 : ∀ j : ℕ × (Fin d → ℤ), g_cube j x = 0 := fun j => by
      simp only [g_cube]; split_ifs with hjb
      · have hnot : x ∉ Q j := fun hmem => hx (Set.mem_iUnion.mpr ⟨j, by simp [hjb, hmem]⟩)
        simp [hnot]
      · rfl
    simp [g, hx, h0]
  -- Measurability of `g` via partial sums over an injective enumeration
  have hg_meas : Measurable g := by
    obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat (ℕ × (Fin d → ℤ))
    let S_n : ℕ → Finset (ℕ × (Fin d → ℤ)) := fun n =>
      (Finset.range n).biUnion fun k =>
        if hk : ∃ idx, enc idx = k then {Classical.choose hk} else ∅
    have hS_cov : ∀ idx, ∃ n, ∀ m ≥ n, idx ∈ S_n m := fun idx => by
      refine ⟨enc idx + 1, fun m hm => ?_⟩
      simp only [S_n, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨enc idx, by omega, ?_⟩
      have hex : ∃ j, enc j = enc idx := ⟨idx, rfl⟩
      rw [dif_pos hex, Finset.mem_singleton]
      exact (henc_inj (Classical.choose_spec hex)).symm
    have hpart_meas : ∀ n : ℕ, Measurable (fun x => ∑ idx ∈ S_n n, g_cube idx x) := fun n =>
      Finset.measurable_sum (S_n n) fun idx _ => by
        simp only [g_cube]; split_ifs
        · exact measurable_const.indicator (hQ_meas idx)
        · exact measurable_const
    have htend : ∀ x : Space d,
        Tendsto (fun n => ∑ idx ∈ S_n n, g_cube idx x) atTop (𝓝 (∑' idx, g_cube idx x)) := by
      intro x
      by_cases hx : x ∈ BadUnion
      · obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hx
        have hbad : isBad idx := by by_contra hn; simp [hn] at hidx
        have hmem : x ∈ Q idx := by simpa [hbad] using hidx
        obtain ⟨N, hN⟩ := hS_cov idx
        have hev : ∀ n ≥ N, ∑ j ∈ S_n n, g_cube j x = ∑' j, g_cube j x := fun n hn => by
          have hts : ∑' j, g_cube j x = g_cube idx x := tsum_eq_single idx fun j hne => by
            simp only [g_cube]; split_ifs with hjb
            · simp [Set.disjoint_left.mp (hdisj idx j hbad hjb hne.symm) hmem]
            · rfl
          rw [hts, Finset.sum_eq_single idx]
          · intro j _ hne
            simp only [g_cube]; split_ifs with hjb
            · simp [Set.disjoint_left.mp (hdisj idx j hbad hjb hne.symm) hmem]
            · rfl
          · intro hnot; exact absurd (hN n hn) hnot
        exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hev n hn).symm⟩)
      · have h0 : ∀ j, g_cube j x = 0 := fun j => by
          simp only [g_cube]; split_ifs with hjb
          · have hnot : x ∉ Q j := fun hmem => hx (Set.mem_iUnion.mpr ⟨j, by simp [hjb, hmem]⟩)
            simp [hnot]
          · rfl
        simp [h0]
    have hsum_meas : Measurable (fun x => ∑' idx, g_cube idx x) :=
      measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr htend)
    exact (hh_meas.indicator hBadUnion_meas.compl).add hsum_meas
  -- `L¹` norm of `g` ≤ `L¹` norm of `h`
  have hg_L1 : ∫⁻ x, ENNReal.ofReal ‖g x‖ ≤ ∫⁻ x, ENNReal.ofReal ‖h x‖ := by
    have hsplit_g : ∫⁻ x, ENNReal.ofReal ‖g x‖ =
        (∫⁻ x in BadUnionᶜ, ENNReal.ofReal ‖g x‖) + ∫⁻ x in BadUnion, ENNReal.ofReal ‖g x‖ := by
      rw [← lintegral_add_compl _ hBadUnion_meas, add_comm]
    have hsplit_h : ∫⁻ x, ENNReal.ofReal ‖h x‖ =
        (∫⁻ x in BadUnionᶜ, ENNReal.ofReal ‖h x‖) + ∫⁻ x in BadUnion, ENNReal.ofReal ‖h x‖ := by
      rw [← lintegral_add_compl _ hBadUnion_meas, add_comm]
    have hgood_eq : ∫⁻ x in BadUnionᶜ, ENNReal.ofReal ‖g x‖ = ∫⁻ x in BadUnionᶜ, ENNReal.ofReal ‖h x‖ :=
      setLIntegral_congr_fun hBadUnion_meas.compl fun x hx => by rw [hg_on_good x hx]
    have hpw_disj : Pairwise (fun i j : ℕ × (Fin d → ℤ) =>
        Disjoint (if isBad i then Q i else ∅) (if isBad j then Q j else ∅)) := by
      intro i j hij
      split_ifs with hi hj
      · exact hdisj i j hi hj hij
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    have hbad_g : ∫⁻ x in BadUnion, ENNReal.ofReal ‖g x‖ =
        ∑' idx, ∫⁻ x in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖g x‖ :=
      lintegral_iUnion (fun idx => by split_ifs; exact hQ_meas idx; exact MeasurableSet.empty) hpw_disj _
    have hbad_h : ∫⁻ x in BadUnion, ENNReal.ofReal ‖h x‖ =
        ∑' idx, ∫⁻ x in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h x‖ :=
      lintegral_iUnion (fun idx => by split_ifs; exact hQ_meas idx; exact MeasurableSet.empty) hpw_disj _
    rw [hsplit_g, hsplit_h, hgood_eq, hbad_g, hbad_h]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun idx => ?_)
    split_ifs with hbad
    · have hcongr : ∫⁻ x in Q idx, ENNReal.ofReal ‖g x‖ = ENNReal.ofReal ‖avg idx‖ * volume (Q idx) := by
        rw [setLIntegral_congr_fun (hQ_meas idx) fun x hx => by rw [hg_on_bad idx hbad x hx],
          setLIntegral_const]
      rw [hcongr]
      have hv_pos : 0 < (volume (Q idx)).toReal := ENNReal.toReal_pos (hQ_vol_pos idx).ne' (hQ_vol_lt idx).ne
      have h1 : ‖avg idx‖ * (volume (Q idx)).toReal ≤ ∫ y in Q idx, ‖h y‖ := by
        simp only [avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
        calc ((volume (Q idx)).toReal)⁻¹ * ‖∫ y in Q idx, h y‖ * (volume (Q idx)).toReal
            = ‖∫ y in Q idx, h y‖ := by field_simp [hv_pos.ne']
          _ ≤ ∫ y in Q idx, ‖h y‖ := norm_integral_le_integral_norm _
      rw [← ENNReal.ofReal_toReal (hQ_vol_lt idx).ne, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hh_int.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1
    · simp
  have hg_int : Integrable g volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ x, ‖g x‖ₑ = ∫⁻ x, ENNReal.ofReal ‖g x‖ :=
      lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    have heq_h : ∫⁻ x, ‖h x‖ₑ = ∫⁻ x, ENNReal.ofReal ‖h x‖ :=
      lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [HasFiniteIntegral, heq]; exact lt_of_le_of_lt hg_L1 (heq_h ▸ hh_int.2)
  -- `∀ᵐ x, ‖g x‖ ≤ 2^d * t`: on `BadUnion`, `‖avg idx‖ ≤ 2^d * t`; on `BadUnionᶜ`, `‖h x‖ ≤ t` a.e. via outer regularity!
  have hg_ae_bdd : ∀ᵐ x ∂volume, ‖g x‖ ≤ (2 : ℝ) ^ d * t := by
    have hgood_ae : ∀ᵐ x ∂volume, x ∉ BadUnion → ‖h x‖ ≤ t := by
      have hzero_eps : ∀ n : ℕ, volume {x : Space d | x ∉ BadUnion ∧ t + ((n : ℝ) + 1)⁻¹ ≤ ‖h x‖} = 0 := by
        intro n
        set ε : ℝ := ((n : ℝ) + 1)⁻¹
        have hε : 0 < ε := by positivity
        let A : Set (Space d) := {x : Space d | x ∉ BadUnion ∧ t + ε ≤ ‖h x‖}
        have hA_meas : MeasurableSet A :=
          hBadUnion_meas.compl.inter (measurableSet_le measurable_const hh_meas.norm)
        have hA_fin : volume A < ⊤ := by
          have h1 : ENNReal.ofReal (t + ε) * volume A ≤ ∫⁻ x, ENNReal.ofReal ‖h x‖ := by
            calc ENNReal.ofReal (t + ε) * volume A
                = ∫⁻ _ in A, ENNReal.ofReal (t + ε) := (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ x in A, ENNReal.ofReal ‖h x‖ :=
                  lintegral_mono_ae ((ae_restrict_mem hA_meas).mono fun x hx => ENNReal.ofReal_le_ofReal hx.2)
              _ ≤ ∫⁻ x, ENNReal.ofReal ‖h x‖ := setLIntegral_le_lintegral _ _
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne', hIh_lint] at h1
          exact ENNReal.ofReal_ne_top (top_le_iff.mp h1)
        -- For every `δ > 0`, `ENNReal.ofReal (t + ε) * volume A ≤ ENNReal.ofReal t * (volume A + δ)`
        have hstep : ∀ δ : ℝ≥0∞, 0 < δ →
            ENNReal.ofReal (t + ε) * volume A ≤ ENNReal.ofReal t * (volume A + δ) := by
          intro δ hδ
          obtain ⟨U, hAU, hU_open, hU_lt⟩ := A.exists_isOpen_lt_add hA_fin.ne hδ.ne'
          let inU : ℕ × (Fin d → ℤ) → Prop := fun idx =>
            Q idx ⊆ U ∧ ∀ m' < idx.1, ¬ (Q (m', ancestorIndex (idx.1 - m') idx.2) ⊆ U)
          have hinU_disj : Pairwise (fun i j : ℕ × (Fin d → ℤ) =>
              Disjoint (if inU i then Q i else ∅) (if inU j then Q j else ∅)) := by
            intro ⟨m₁, ν₁⟩ ⟨m₂, ν₂⟩ hne
            split_ifs with h₁ h₂
            · rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
              · rcases dyadicCube_subset_or_disjoint d (by omega : k₀ + (m₁ : ℤ) ≤ k₀ + (m₂ : ℤ)) ν₁ ν₂ with hsub | hdj
                · exfalso
                  have hsub2 : Q (m₂, ν₂) ⊆ Q (m₁, ancestorIndex (m₂ - m₁) ν₂) := by
                    change dyadicCube d (k₀ + (m₂ : ℤ)) ν₂ ⊆ dyadicCube d (k₀ + (m₁ : ℤ)) (ancestorIndex (m₂ - m₁) ν₂)
                    rw [show k₀ + (m₂ : ℤ) = (k₀ + (m₁ : ℤ)) + ((m₂ - m₁ : ℕ) : ℤ) by omega]
                    exact dyadicCube_subset_ancestor d (k₀ + m₁) (m₂ - m₁) ν₂
                  have hne_c : (Q (m₂, ν₂)).Nonempty := ⟨cubeCenterL d ((2 : ℝ) ^ (-(k₀ + m₂))) ν₂, fun i => by
                    have hpos : 0 < (2 : ℝ) ^ (-(k₀ + (m₂ : ℤ))) := zpow_pos (by norm_num) _
                    change (ν₂ i : ℝ) * _ ≤ ((ν₂ i : ℝ) + 1 / 2) * _ ∧ ((ν₂ i : ℝ) + 1 / 2) * _ < ((ν₂ i : ℝ) + 1) * _
                    constructor <;> nlinarith⟩
                  obtain ⟨x, hx⟩ := hne_c
                  have hsame : ancestorIndex (m₂ - m₁) ν₂ = ν₁ := by
                    by_contra hneq
                    exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
                      (hsub2 hx) (hsub hx)
                  have hnu := h₂.2 m₁ hlt; rw [hsame] at hnu; exact hnu h₁.1
                · exact hdj.symm
              · exact dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) (fun h => hne (by subst h; rfl))
              · rcases dyadicCube_subset_or_disjoint d (by omega : k₀ + (m₂ : ℤ) ≤ k₀ + (m₁ : ℤ)) ν₂ ν₁ with hsub | hdj
                · exfalso
                  have hsub2 : Q (m₁, ν₁) ⊆ Q (m₂, ancestorIndex (m₁ - m₂) ν₁) := by
                    change dyadicCube d (k₀ + (m₁ : ℤ)) ν₁ ⊆ dyadicCube d (k₀ + (m₂ : ℤ)) (ancestorIndex (m₁ - m₂) ν₁)
                    rw [show k₀ + (m₁ : ℤ) = (k₀ + (m₂ : ℤ)) + ((m₁ - m₂ : ℕ) : ℤ) by omega]
                    exact dyadicCube_subset_ancestor d (k₀ + m₂) (m₁ - m₂) ν₁
                  have hne_c : (Q (m₁, ν₁)).Nonempty := ⟨cubeCenterL d ((2 : ℝ) ^ (-(k₀ + m₁))) ν₁, fun i => by
                    have hpos : 0 < (2 : ℝ) ^ (-(k₀ + (m₁ : ℤ))) := zpow_pos (by norm_num) _
                    change (ν₁ i : ℝ) * _ ≤ ((ν₁ i : ℝ) + 1 / 2) * _ ∧ ((ν₁ i : ℝ) + 1 / 2) * _ < ((ν₁ i : ℝ) + 1) * _
                    constructor <;> nlinarith⟩
                  obtain ⟨x, hx⟩ := hne_c
                  have hsame : ancestorIndex (m₁ - m₂) ν₁ = ν₂ := by
                    by_contra hneq
                    exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
                      (hsub2 hx) (hsub hx)
                  have hnu := h₁.2 m₂ hgt; rw [hsame] at hnu; exact hnu h₂.1
                · exact hdj
            · exact disjoint_empty _
            · exact empty_disjoint _
            · exact disjoint_empty _
          have hcov_U : U = ⋃ idx : ℕ × (Fin d → ℤ), if inU idx then Q idx else ∅ := by
            refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun idx => by split_ifs with h; exact h.1; exact Set.empty_subset _)
            intro x hxU
            obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
            -- Find `m : ℕ` large enough that `Q (m, cubeIndex (k₀ + m) x) ⊆ ball x r ⊆ U`
            have hex_m : ∃ m : ℕ, Q (m, cubeIndex d (k₀ + m) x) ⊆ U := by
              obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-k₀) / r)
              refine ⟨M, fun y hy => hball ?_⟩
              have hLpos : 0 < (2 : ℝ) ^ (-(k₀ + (M : ℤ))) := zpow_pos (by norm_num) _
              have hx_in : x ∈ Q (M, cubeIndex d (k₀ + M) x) := mem_dyadicCube_cubeIndex d (k₀ + M) x
              have hdx := dist_cubeCenterL_le d hLpos (cubeIndex d (k₀ + M) x) hx_in
              have hdy := dist_cubeCenterL_le d hLpos (cubeIndex d (k₀ + M) x) hy
              rw [Metric.mem_ball, dist_eq_norm]
              have htri : ‖y - x‖ ≤ Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-(k₀ + (M : ℤ))) := by
                have : y - x = (y - cubeCenterL d ((2 : ℝ) ^ (-(k₀ + (M : ℤ)))) (cubeIndex d (k₀ + M) x)) -
                    (x - cubeCenterL d ((2 : ℝ) ^ (-(k₀ + (M : ℤ)))) (cubeIndex d (k₀ + M) x)) := by abel
                rw [this]
                exact (norm_sub_le _ _).trans (by linarith)
              have h2M : (2 : ℝ) ^ (-(k₀ + (M : ℤ))) = (2 : ℝ) ^ (-k₀) * ((2 : ℝ) ^ M)⁻¹ := by
                have hneg : -(k₀ + (M : ℤ)) = -k₀ + -(M : ℤ) := by omega
                rw [hneg, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) (M : ℤ), zpow_natCast]
              rw [h2M] at htri
              have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ M := hpow_ge M
              have hsqrt_nn : 0 ≤ Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-k₀) := by positivity
              have hdiv : Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-k₀) < r * (2 : ℝ) ^ M := by
                have h1 : Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-k₀) < r * (M : ℝ) := by
                  have := mul_lt_mul_of_pos_left hM hr_pos; rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
                nlinarith
              calc ‖y - x‖ ≤ Real.sqrt (d : ℝ) * ((2 : ℝ) ^ (-k₀) * ((2 : ℝ) ^ M)⁻¹) := htri
                _ = (Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-k₀)) * ((2 : ℝ) ^ M)⁻¹ := by ring
                _ < (r * (2 : ℝ) ^ M) * ((2 : ℝ) ^ M)⁻¹ :=
                    mul_lt_mul_of_pos_right hdiv (inv_pos.mpr (pow_pos (by norm_num) M))
                _ = r := by field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) M).ne']
            let m₀ := Nat.find hex_m
            have hm₀_sub : Q (m₀, cubeIndex d (k₀ + m₀) x) ⊆ U := Nat.find_spec hex_m
            have hm₀_min : ∀ m' < m₀, ¬ Q (m', ancestorIndex (m₀ - m') (cubeIndex d (k₀ + m₀) x)) ⊆ U := by
              intro m' hm' hsub'
              have hx_in : x ∈ Q (m₀, cubeIndex d (k₀ + m₀) x) := mem_dyadicCube_cubeIndex d (k₀ + m₀) x
              have hanc : Q (m₀, cubeIndex d (k₀ + m₀) x) ⊆ Q (m', ancestorIndex (m₀ - m') (cubeIndex d (k₀ + m₀) x)) := by
                change dyadicCube d (k₀ + (m₀ : ℤ)) _ ⊆ dyadicCube d (k₀ + (m' : ℤ)) _
                rw [show k₀ + (m₀ : ℤ) = (k₀ + (m' : ℤ)) + ((m₀ - m' : ℕ) : ℤ) by omega]
                exact dyadicCube_subset_ancestor d (k₀ + m') (m₀ - m') _
              have hx_m' : x ∈ Q (m', cubeIndex d (k₀ + m') x) := mem_dyadicCube_cubeIndex d (k₀ + m') x
              have hsame : ancestorIndex (m₀ - m') (cubeIndex d (k₀ + m₀) x) = cubeIndex d (k₀ + m') x := by
                by_contra hneq
                exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
                  (hanc hx_in) hx_m'
              rw [hsame] at hsub'
              exact Nat.find_min hex_m hm' hsub'
            have hin : inU (m₀, cubeIndex d (k₀ + m₀) x) := ⟨hm₀_sub, hm₀_min⟩
            exact Set.mem_iUnion.mpr ⟨(m₀, cubeIndex d (k₀ + m₀) x), by
              rw [if_pos hin]; exact mem_dyadicCube_cubeIndex d (k₀ + m₀) x⟩
          -- Any cube `Q idx` hitting `A` is NOT high (otherwise it or an ancestor is bad, contradicting `A ⊆ BadUnionᶜ`!)
          have hnot_high_hit : ∀ idx, (Q idx ∩ A).Nonempty → ¬ isHigh idx := by
            intro ⟨m, ν⟩ ⟨x₀, hxQ, hxA⟩ hhi
            have hex_hi : ∃ m' : ℕ, m' ≤ m ∧ isHigh (m', ancestorIndex (m - m') ν) :=
              ⟨m, le_rfl, by simpa [ancestorIndex] using hhi⟩
            let m₁ := Nat.find hex_hi
            have hm₁ := Nat.find_spec hex_hi
            have hbad₁ : isBad (m₁, ancestorIndex (m - m₁) ν) := by
              refine ⟨hm₁.2, fun m₂ hm₂ hhi₂ => ?_⟩
              have hanc_comp : ancestorIndex (m₁ - m₂) (ancestorIndex (m - m₁) ν) = ancestorIndex (m - m₂) ν := by
                simp only [ancestorIndex, ← Function.iterate_add_apply]
                congr 1; omega
              rw [hanc_comp] at hhi₂
              exact Nat.find_min hex_hi hm₂ ⟨le_trans hm₂.le hm₁.1, hhi₂⟩
            have hx₀_in : x₀ ∈ Q (m₁, ancestorIndex (m - m₁) ν) := by
              have hsub : Q (m, ν) ⊆ Q (m₁, ancestorIndex (m - m₁) ν) := by
                change dyadicCube d (k₀ + (m : ℤ)) ν ⊆ dyadicCube d (k₀ + (m₁ : ℤ)) _
                rw [show k₀ + (m : ℤ) = (k₀ + (m₁ : ℤ)) + ((m - m₁ : ℕ) : ℤ) by omega]
                exact dyadicCube_subset_ancestor d (k₀ + m₁) (m - m₁) ν
              exact hsub hxQ
            exact hxA.1 (Set.mem_iUnion.mpr ⟨(m₁, ancestorIndex (m - m₁) ν), by simp [hbad₁, hx₀_in]⟩)
          have hA_sub : A ⊆ ⋃ idx : ℕ × (Fin d → ℤ), if inU idx ∧ (Q idx ∩ A).Nonempty then Q idx else ∅ := by
            intro x hxA
            have hxU : x ∈ U := hAU hxA
            rw [hcov_U] at hxU
            obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hxU
            have hin : inU idx := by by_contra hn; simp [hn] at hidx
            have hxQ : x ∈ Q idx := by simpa [hin] using hidx
            have hne_QA : (Q idx ∩ A).Nonempty := ⟨x, hxQ, hxA⟩
            exact Set.mem_iUnion.mpr ⟨idx, by rw [if_pos ⟨hin, hne_QA⟩]; exact hxQ⟩
          have hvol_U : ∑' idx : ℕ × (Fin d → ℤ), volume (if inU idx then Q idx else ∅) = volume U := by
            conv_rhs => rw [hcov_U]
            exact (measure_iUnion hinU_disj fun idx => by split_ifs; exact hQ_meas idx; exact MeasurableSet.empty).symm
          calc ENNReal.ofReal (t + ε) * volume A
              = ∫⁻ _ in A, ENNReal.ofReal (t + ε) := (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ x in A, ENNReal.ofReal ‖h x‖ :=
                lintegral_mono_ae ((ae_restrict_mem hA_meas).mono fun x hx => ENNReal.ofReal_le_ofReal hx.2)
            _ ≤ ∫⁻ x in (⋃ idx, if inU idx ∧ (Q idx ∩ A).Nonempty then Q idx else ∅), ENNReal.ofReal ‖h x‖ :=
                lintegral_mono_set hA_sub
            _ ≤ ∑' idx, ∫⁻ x in (if inU idx ∧ (Q idx ∩ A).Nonempty then Q idx else ∅), ENNReal.ofReal ‖h x‖ :=
                lintegral_iUnion_le _ _
            _ ≤ ∑' idx, ENNReal.ofReal t * volume (if inU idx then Q idx else ∅) := by
                refine ENNReal.tsum_le_tsum fun idx => ?_
                by_cases h1 : inU idx ∧ (Q idx ∩ A).Nonempty
                · simp only [h1, h1.1, ite_true]
                  exact not_lt.mp (hnot_high_hit idx h1.2)
                · simp only [h1, ite_false, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
            _ = ENNReal.ofReal t * volume U := by rw [ENNReal.tsum_mul_left, hvol_U]
            _ ≤ ENNReal.ofReal t * (volume A + δ) := mul_le_mul le_rfl hU_lt.le zero_le zero_le
        by_contra hA0
        have hA_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hA0 hA_fin.ne
        set δR : ℝ := ε * (volume A).toReal / (2 * t)
        have hδ_pos : 0 < δR := by positivity
        have h1 := hstep (ENNReal.ofReal δR) (ENNReal.ofReal_pos.mpr hδ_pos)
        rw [← ENNReal.ofReal_toReal hA_fin.ne, ← ENNReal.ofReal_add hA_pos.le hδ_pos.le,
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul ht.le] at h1
        have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
        have h3 : t * δR = ε * (volume A).toReal / 2 := by simp only [δR]; field_simp [ht.ne']
        nlinarith
      have hsub_union : {x : Space d | ¬ (x ∉ BadUnion → ‖h x‖ ≤ t)} ⊆
          ⋃ n : ℕ, {x : Space d | x ∉ BadUnion ∧ t + ((n : ℝ) + 1)⁻¹ ≤ ‖h x‖} := by
        intro x hx
        simp only [Set.mem_setOf_eq, not_imp, not_le] at hx
        obtain ⟨n, hn⟩ := exists_nat_gt (‖h x‖ - t)⁻¹
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ ‖h x‖ - t := by
          have hpos : 0 < ‖h x‖ - t := sub_pos.mpr hx.2
          have hlt : (‖h x‖ - t)⁻¹ < (n : ℝ) + 1 := by linarith
          exact ((inv_lt_comm₀ (by positivity) hpos).mpr hlt).le
        exact Set.mem_iUnion.mpr ⟨n, hx.1, by linarith⟩
      rw [ae_iff]
      exact measure_mono_null hsub_union (measure_iUnion_null hzero_eps)
    filter_upwards [hgood_ae] with x hx
    by_cases hU : x ∈ BadUnion
    · obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hU
      have hbad : isBad idx := by by_contra hn; simp [hn] at hidx
      have hxQ : x ∈ Q idx := by simpa [hbad] using hidx
      rw [hg_on_bad idx hbad x hxQ]
      exact havg_norm idx hbad
    · rw [hg_on_good x hU]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith [hx hU]
  -- `L²` bound on `g` from `‖g‖ ≤ 2^d t` a.e. and `∫ ‖g‖ ≤ ∫ ‖h‖`
  have hg_L2_lint : ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * t) * ∫⁻ x, ENNReal.ofReal ‖h x‖ := by
    calc ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ (2 : ℝ)
        ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ d * t) * ENNReal.ofReal ‖g x‖ := by
          refine lintegral_mono_ae (hg_ae_bdd.mono fun x hx => ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ = ENNReal.ofReal ((2 : ℝ) ^ d * t) * ∫⁻ x, ENNReal.ofReal ‖g x‖ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d * t) * ∫⁻ x, ENNReal.ofReal ‖h x‖ :=
          mul_le_mul le_rfl hg_L1 zero_le zero_le
  have hg_memLp2 : MemLp g 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hg_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have heq : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal ‖g x‖ ^ (2 : ℝ) :=
      lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [heq]
    have hfin := hg_L2_lint
    rw [hIh_lint] at hfin
    exact lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  -- Bad-cube volume sum bound
  have hvol_sum : ∑' idx : ℕ × (Fin d → ℤ), (if isBad idx then volume (Q idx) else 0) ≤
      ENNReal.ofReal t⁻¹ * ∫⁻ x, ENNReal.ofReal ‖h x‖ := by
    have hpw_disj : Pairwise (fun i j : ℕ × (Fin d → ℤ) =>
        Disjoint (if isBad i then Q i else ∅) (if isBad j then Q j else ∅)) := by
      intro i j hij; split_ifs with hi hj
      · exact hdisj i j hi hj hij
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    have h1 : ENNReal.ofReal t * ∑' idx, (if isBad idx then volume (Q idx) else 0) ≤
        ∫⁻ x, ENNReal.ofReal ‖h x‖ := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' idx, ENNReal.ofReal t * (if isBad idx then volume (Q idx) else 0)
          ≤ ∑' idx, ∫⁻ x in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h x‖ := by
            refine ENNReal.tsum_le_tsum fun idx => ?_
            split_ifs with hbad
            · exact hbad.1.le
            · simp
        _ = ∫⁻ x in BadUnion, ENNReal.ofReal ‖h x‖ :=
            (lintegral_iUnion (fun idx => by split_ifs; exact hQ_meas idx; exact MeasurableSet.empty) hpw_disj _).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal ‖h x‖ := setLIntegral_le_lintegral _ _
    have hmul := mul_le_mul (le_refl (ENNReal.ofReal t)⁻¹) h1 zero_le zero_le
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
      one_mul, ← ENNReal.ofReal_inv_of_pos ht] at hmul
    exact hmul
  -- Assemble all conclusions!
  refine ⟨k₀, isBad, g, b, b_cube, fun x => by simp [b], hg_meas, hg_int, hg_ae_bdd, hg_L1,
    ⟨hg_memLp2, hg_L2_lint⟩, hh_meas.sub hg_meas, hh_int.sub hg_int, ?_, ?_, ?_, ?_, ?_, hdisj, ?_,
    le_trans (le_of_eq (tsum_congr fun idx => by by_cases hb : isBad idx <;> simp [hb, Q])) hvol_sum⟩
  · intro idx hbad x hx
    simp only [b_cube, if_pos hbad]
    exact Set.indicator_of_notMem hx _
  · intro idx hnb x; simp [b_cube, hnb]
  · intro idx
    simp only [b_cube]; split_ifs with hbad
    · exact ⟨(hh_meas.sub measurable_const).indicator (hQ_meas idx),
        (integrable_indicator_iff (hQ_meas idx)).mpr
          (hh_int.integrableOn.sub (integrableOn_const (hs := (hQ_vol_lt idx).ne)))⟩
    · exact ⟨measurable_const, integrable_zero _ _ _⟩
  · intro idx
    simp only [b_cube]; split_ifs with hbad
    · rw [integral_indicator (hQ_meas idx),
        integral_sub hh_int.integrableOn (integrableOn_const (hs := (hQ_vol_lt idx).ne)),
        setIntegral_const]
      have hv_pos : 0 < (volume (Q idx)).toReal := ENNReal.toReal_pos (hQ_vol_pos idx).ne' (hQ_vol_lt idx).ne
      simp only [avg, Measure.real, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hv_pos.ne', Complex.ofReal_one, one_mul, sub_self]
    · simp
  · intro idx hbad
    have hpt : ∀ x : Space d, ENNReal.ofReal ‖b_cube idx x‖ ≤
        (Q idx).indicator (fun y => ENNReal.ofReal ‖h y‖) x +
        (Q idx).indicator (fun _ => ENNReal.ofReal ‖avg idx‖) x := fun x => by
      simp only [b_cube, hbad, ite_true]
      by_cases hx : x ∈ Q idx
      · simp only [Set.indicator_of_mem hx]
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      · simp [hx]
    have havg_le : ENNReal.ofReal ‖avg idx‖ * volume (Q idx) ≤ ∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖ := by
      have hv_pos : 0 < (volume (Q idx)).toReal := ENNReal.toReal_pos (hQ_vol_pos idx).ne' (hQ_vol_lt idx).ne
      have h1 : ‖avg idx‖ * (volume (Q idx)).toReal ≤ ∫ y in Q idx, ‖h y‖ := by
        simp only [avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
        calc ((volume (Q idx)).toReal)⁻¹ * ‖∫ y in Q idx, h y‖ * (volume (Q idx)).toReal
            = ‖∫ y in Q idx, h y‖ := by field_simp [hv_pos.ne']
          _ ≤ ∫ y in Q idx, ‖h y‖ := norm_integral_le_integral_norm _
      rw [← ENNReal.ofReal_toReal (hQ_vol_lt idx).ne, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal hh_int.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal h1
    have hmeas_ind : Measurable (fun y : Space d => (Q idx).indicator (fun z => ENNReal.ofReal ‖h z‖) y) :=
      (ENNReal.continuous_ofReal.measurable.comp hh_meas.norm).indicator (hQ_meas idx)
    calc ∫⁻ x, ENNReal.ofReal ‖b_cube idx x‖
        ≤ ∫⁻ x, ((Q idx).indicator (fun y => ENNReal.ofReal ‖h y‖) x +
            (Q idx).indicator (fun _ => ENNReal.ofReal ‖avg idx‖) x) := lintegral_mono hpt
      _ = (∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖) + ENNReal.ofReal ‖avg idx‖ * volume (Q idx) := by
          rw [lintegral_add_left hmeas_ind,
            lintegral_indicator (hQ_meas idx), lintegral_indicator (hQ_meas idx), setLIntegral_const]
      _ ≤ (∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖) + ∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖ :=
          add_le_add le_rfl havg_le
      _ = 2 * ∫⁻ x in Q idx, ENNReal.ofReal ‖h x‖ := (two_mul _).symm
  · intro x
    by_cases hxU : x ∈ BadUnion
    · left
      obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hxU
      have hbad : isBad idx := by by_contra hn; simp [hn] at hidx
      have hxQ : x ∈ Q idx := by simpa [hbad] using hidx
      exact ⟨idx, hbad, hxQ, by simp [b, hg_on_bad idx hbad x hxQ, b_cube, hbad, hxQ]⟩
    · right
      refine ⟨fun idx hbad hxQ => hxU (Set.mem_iUnion.mpr ⟨idx, by simp only [hbad, ite_true]; exact hxQ⟩),
        by simp [b, hg_on_good x hxU]⟩

/-! ### NEW CODE FOR PART 3B: Lemma 9.2(b) Dyadic Square Function -/

private def unitBox (d : ℕ) : Set (Space d) :=
  {z : Space d | ∀ i : Fin d, (-1 : ℝ) ≤ z i ∧ z i ≤ 1}

private lemma measurableSet_unitBox (d : ℕ) : MeasurableSet (unitBox d) := by
  have heq : unitBox d = ⋂ i : Fin d, {z : Space d | (-1 : ℝ) ≤ z i ∧ z i ≤ 1} := by
    ext z; simp [unitBox]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
      (measurableSet_le (EuclideanSpace.proj i).continuous.measurable measurable_const)

private lemma volume_unitBox (d : ℕ) : volume (unitBox d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : unitBox d =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d => Set.Icc (-1 : ℝ) 1) := by
    ext z; simp [unitBox, Pi.le_def, forall_and]
  rw [hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by norm_num)]

private lemma norm_le_sqrt_of_mem_unitBox {d : ℕ} {z : Space d} (hz : z ∈ unitBox d) :
    ‖z‖ ≤ Real.sqrt (d : ℝ) := by
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖z i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hi := hz i
          nlinarith
      _ = (d : ℝ) := by simp
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-- Finite-scale Hilbert-valued dyadic square function `S_K h (x)`. -/
private def sqFnK {d : ℕ} (β : SchwartzMap (Space d) ℂ) (K : ℕ) (h : Space d → ℂ) (x : Space d) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    ∫ z in unitBox d, ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ 2)

/-- Bounded overlap of `β(2^{-k} ξ)` for `tsupport β ⊆ {1/4 ≤ ‖ξ‖ ≤ 4}`: at most 5 scales overlap! -/
private lemma beta_dyadic_overlap_bound {d : ℕ} (β : SchwartzMap (Space d) ℂ)
    (hβ_supp : tsupport (fun ξ => β ξ) ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}) :
    ∃ B_β : ℝ, 0 < B_β ∧ ∀ (K : Finset ℤ) (ξ : Space d),
      ∑ k ∈ K, ‖β (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 ≤ B_β := by
  obtain ⟨M, hM⟩ := β.decay' 0 0
  have hM' : ∀ η : Space d, ‖β η‖ ≤ max M 1 := fun η => by
    have h1 := hM η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
    exact h1.trans (le_max_left _ _)
  set B_β : ℝ := 5 * (max M 1) ^ 2
  refine ⟨B_β, by positivity, fun K ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ k : ℤ, β (((2 : ℝ) ^ (-k)) • (0 : Space d)) = 0 := fun k => by
      rw [smul_zero]
      by_contra hne
      have hmem := hβ_supp (subset_closure hne)
      simp at hmem; linarith
    simp_rw [h0]; simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    dsimp only [B_β]; positivity
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    set k₀ : ℤ := Int.floor (Real.log ‖ξ‖ / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2_le : (2 : ℝ) ^ k₀ ≤ ‖ξ‖ := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hξpos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ hlog2).mp (Int.floor_le _))
    have h2_lt : ‖ξ‖ < (2 : ℝ) ^ (k₀ + 1) := by
      rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hξpos]
      exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _))
    have hsupp_k : ∀ k : ℤ, β (((2 : ℝ) ^ (-k)) • ξ) ≠ 0 → k ∈ Finset.Icc (k₀ - 2) (k₀ + 2) := by
      intro k hne
      have hmem := hβ_supp (subset_closure hne)
      rw [Set.mem_setOf_eq, norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)] at hmem
      have hlo : (2 : ℝ) ^ (-2 : ℤ) < (2 : ℝ) ^ (k₀ + 1 - k) := by
        calc (2 : ℝ) ^ (-2 : ℤ) = (1 / 4 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (-k) * ‖ξ‖ := hmem.1
          _ < (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (k₀ + 1) :=
              mul_lt_mul_of_pos_left h2_lt (zpow_pos (by norm_num) _)
          _ = (2 : ℝ) ^ (k₀ + 1 - k) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      have hhi : (2 : ℝ) ^ (k₀ - k) ≤ (2 : ℝ) ^ (2 : ℤ) := by
        calc (2 : ℝ) ^ (k₀ - k) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k₀ := by
              rw [← zpow_add₀ (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-k) * ‖ξ‖ := mul_le_mul_of_nonneg_left h2_le (zpow_nonneg (by norm_num) _)
          _ ≤ 4 := hmem.2
          _ = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      have h1 : (-2 : ℤ) < k₀ + 1 - k := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlo
      have h2 : k₀ - k ≤ 2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hhi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : (Finset.Icc (k₀ - 2) (k₀ + 2)).card = 5 := by simp; omega
    calc ∑ k ∈ K, ‖β (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2
        ≤ ∑ k ∈ K ∪ Finset.Icc (k₀ - 2) (k₀ + 2), ‖β (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
      _ = ∑ k ∈ Finset.Icc (k₀ - 2) (k₀ + 2), ‖β (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 := by
          symm
          refine Finset.sum_subset Finset.subset_union_right fun k _ hk => ?_
          by_contra hne
          have hβne : β (((2 : ℝ) ^ (-k)) • ξ) ≠ 0 := fun h0 => hne (by rw [h0]; simp)
          exact hk (hsupp_k k hβne)
      _ ≤ ∑ _k ∈ Finset.Icc (k₀ - 2) (k₀ + 2), (max M 1) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hM' _) 2
      _ = B_β := by simp [B_β, hcard]

/-- Dyadic geometric sum `∑_{k ∈ K} (2^k)^{d+1} (1 + 2^k R)^{-(d+2)} ≤ 6 * R^{-(d+1)}` for `R > 0`. -/
private lemma dyadic_kernel_sum_bound (d : ℕ) (K : Finset ℤ) {R : ℝ} (hR : 0 < R) :
    ∑ k ∈ K, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤
      6 * R ^ (-(d + 1 : ℝ)) := by
  set k₀ : ℤ := Int.floor (Real.log R⁻¹ / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_le : (2 : ℝ) ^ k₀ ≤ R⁻¹ := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (inv_pos.mpr hR)]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ hlog2).mp (Int.floor_le _))
  have h2_lt : R⁻¹ < (2 : ℝ) ^ (k₀ + 1) := by
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (inv_pos.mpr hR)]
    exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _))
  have hsum_half : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ m ≤ 2 := by
    intro N
    have h1 := geom_sum_eq (x := (2 : ℝ)⁻¹) (by norm_num) N
    rw [h1]
    have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ N := by positivity
    have hden : (2 : ℝ)⁻¹ - 1 = -(1 / 2) := by norm_num
    rw [hden, div_neg]; linarith
  let K_lo := K.filter (fun k => k ≤ k₀)
  let K_hi := K.filter (fun k => k₀ < k)
  have hsplit : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) =
      (∑ k ∈ K_lo, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ))) +
      (∑ k ∈ K_hi, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun k => k ≤ k₀)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [K_hi, not_le]
  rw [hsplit]
  have hR_neg : R ^ (-(d + 1 : ℝ)) = (R⁻¹) ^ (d + 1) := by
    rw [Real.rpow_neg hR.le, show (d + 1 : ℝ) = ((d + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, inv_pow]
  have hlo_term : ∀ k : ℤ, k ≤ k₀ →
      ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤
        R ^ (-(d + 1 : ℝ)) * ((2 : ℝ)⁻¹) ^ (k₀ - k).toNat := by
    intro k hk
    have hdec1 : (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_nonpos (z := -(d + 2 : ℝ)) zero_lt_one
        (by linarith [mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k) hR] : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ k * R)
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
      simpa using this
    have h2k : (2 : ℝ) ^ k ≤ R⁻¹ * (2 : ℝ) ^ (-(k₀ - k)) := by
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (-(k₀ - k)) := by
            rw [← zpow_add₀ (by norm_num)]; congr 1; ring
        _ ≤ R⁻¹ * (2 : ℝ) ^ (-(k₀ - k)) := mul_le_mul_of_nonneg_right h2_le (zpow_nonneg (by norm_num) _)
    have hpow_le : ((2 : ℝ) ^ (-(k₀ - k))) ^ (d + 1) ≤ (2 : ℝ) ^ (-(k₀ - k)) := by
      have hle1 : (2 : ℝ) ^ (-(k₀ - k)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      simpa using pow_le_pow_of_le_one (zpow_nonneg (by norm_num) _) hle1 (by omega : 1 ≤ d + 1)
    have hcast : ((k₀ - k).toNat : ℤ) = k₀ - k := Int.toNat_of_nonneg (by omega)
    have hpow_eq : (2 : ℝ) ^ (-(k₀ - k)) = ((2 : ℝ)⁻¹) ^ (k₀ - k).toNat := by
      conv_lhs => rw [← hcast]
      rw [zpow_neg, zpow_natCast, inv_pow]
    calc ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ))
        ≤ ((2 : ℝ) ^ k) ^ (d + 1) * 1 := mul_le_mul_of_nonneg_left hdec1 (by positivity)
      _ = ((2 : ℝ) ^ k) ^ (d + 1) := mul_one _
      _ ≤ (R⁻¹ * (2 : ℝ) ^ (-(k₀ - k))) ^ (d + 1) := pow_le_pow_left₀ (by positivity) h2k _
      _ = (R⁻¹) ^ (d + 1) * ((2 : ℝ) ^ (-(k₀ - k))) ^ (d + 1) := mul_pow _ _ _
      _ ≤ (R⁻¹) ^ (d + 1) * (2 : ℝ) ^ (-(k₀ - k)) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = R ^ (-(d + 1 : ℝ)) * ((2 : ℝ)⁻¹) ^ (k₀ - k).toNat := by rw [hR_neg, hpow_eq]
  have hhi_term : ∀ k : ℤ, k₀ < k →
      ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤
        2 * R ^ (-(d + 1 : ℝ)) * ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by
    intro k hk
    have h2k_pos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have hdec1 : (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤ ((2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos h2k_pos hR) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hprod : ((2 : ℝ) ^ k) ^ (d + 1) * ((2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) =
        R ^ (-(d + 1 : ℝ)) * ((2 : ℝ) ^ (-k) * R⁻¹) := by
      rw [Real.rpow_neg (mul_pos h2k_pos hR).le,
        show (d + 2 : ℝ) = ((d + 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
        mul_pow, mul_inv, hR_neg, zpow_neg, pow_succ ((2 : ℝ) ^ k) (d + 1), pow_succ R (d + 1),
        inv_pow, mul_inv, mul_inv]
      field_simp [h2k_pos.ne', hR.ne']
    have h2_bound : (2 : ℝ) ^ (-k) * R⁻¹ ≤ ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by
      have hcast : ((k - k₀ - 1).toNat : ℤ) = k - k₀ - 1 := Int.toNat_of_nonneg (by omega)
      calc (2 : ℝ) ^ (-k) * R⁻¹ ≤ (2 : ℝ) ^ (-k) * (2 : ℝ) ^ (k₀ + 1) :=
            mul_le_mul_of_nonneg_left h2_lt.le (zpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-(k - k₀ - 1)) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
        _ = ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by
            conv_lhs => rw [← hcast]
            rw [zpow_neg, zpow_natCast, inv_pow]
    calc ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ))
        ≤ ((2 : ℝ) ^ k) ^ (d + 1) * ((2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdec1 (by positivity)
      _ = R ^ (-(d + 1 : ℝ)) * ((2 : ℝ) ^ (-k) * R⁻¹) := hprod
      _ ≤ R ^ (-(d + 1 : ℝ)) * (((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat) :=
          mul_le_mul_of_nonneg_left h2_bound (Real.rpow_nonneg hR.le _)
      _ ≤ 2 * R ^ (-(d + 1 : ℝ)) * ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by
          have : 0 ≤ R ^ (-(d + 1 : ℝ)) * ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := by positivity
          linarith
  have hlo_sum : ∑ k ∈ K_lo, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤
      2 * R ^ (-(d + 1 : ℝ)) := by
    let img := K_lo.image (fun k => (k₀ - k).toNat)
    set N := img.sup id + 1
    have hsub : img ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hinj : Set.InjOn (fun k : ℤ => (k₀ - k).toNat) (K_lo : Set ℤ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, K_lo, Finset.mem_filter] at hk₁ hk₂
      have h1 : ((k₀ - k₁).toNat : ℤ) = k₀ - k₁ := Int.toNat_of_nonneg (by omega)
      have h2 : ((k₀ - k₂).toNat : ℤ) = k₀ - k₂ := Int.toNat_of_nonneg (by omega)
      dsimp only at heq; omega
    calc ∑ k ∈ K_lo, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ))
        ≤ ∑ k ∈ K_lo, R ^ (-(d + 1 : ℝ)) * ((2 : ℝ)⁻¹) ^ (k₀ - k).toNat :=
          Finset.sum_le_sum fun k hk => hlo_term k (Finset.mem_filter.mp hk).2
      _ = R ^ (-(d + 1 : ℝ)) * ∑ k ∈ K_lo, ((2 : ℝ)⁻¹) ^ (k₀ - k).toNat := (Finset.mul_sum _ _ _).symm
      _ = R ^ (-(d + 1 : ℝ)) * ∑ m ∈ img, ((2 : ℝ)⁻¹) ^ m := by
          congr 1; exact (Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h).symm
      _ ≤ R ^ (-(d + 1 : ℝ)) * ∑ m ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
            (Real.rpow_nonneg hR.le _)
      _ ≤ R ^ (-(d + 1 : ℝ)) * 2 := mul_le_mul_of_nonneg_left (hsum_half N) (Real.rpow_nonneg hR.le _)
      _ = 2 * R ^ (-(d + 1 : ℝ)) := mul_comm _ _
  have hhi_sum : ∑ k ∈ K_hi, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ)) ≤
      4 * R ^ (-(d + 1 : ℝ)) := by
    let img := K_hi.image (fun k => (k - k₀ - 1).toNat)
    set N := img.sup id + 1
    have hsub : img ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hinj : Set.InjOn (fun k : ℤ => (k - k₀ - 1).toNat) (K_hi : Set ℤ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, K_hi, Finset.mem_filter] at hk₁ hk₂
      have h1 : ((k₁ - k₀ - 1).toNat : ℤ) = k₁ - k₀ - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : ((k₂ - k₀ - 1).toNat : ℤ) = k₂ - k₀ - 1 := Int.toNat_of_nonneg (by omega)
      dsimp only at heq; omega
    calc ∑ k ∈ K_hi, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * R) ^ (-(d + 2 : ℝ))
        ≤ ∑ k ∈ K_hi, (2 * R ^ (-(d + 1 : ℝ))) * ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat :=
          Finset.sum_le_sum fun k hk => hhi_term k (Finset.mem_filter.mp hk).2
      _ = (2 * R ^ (-(d + 1 : ℝ))) * ∑ k ∈ K_hi, ((2 : ℝ)⁻¹) ^ (k - k₀ - 1).toNat := (Finset.mul_sum _ _ _).symm
      _ = (2 * R ^ (-(d + 1 : ℝ))) * ∑ m ∈ img, ((2 : ℝ)⁻¹) ^ m := by
          congr 1; exact (Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h).symm
      _ ≤ (2 * R ^ (-(d + 1 : ℝ))) * ∑ m ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ (2 * R ^ (-(d + 1 : ℝ))) * 2 := mul_le_mul_of_nonneg_left (hsum_half N) (by positivity)
      _ = 4 * R ^ (-(d + 1 : ℝ)) := by ring
  linarith

/-- MVT Lipschitz estimate on `𝓕⁻ β`: for `‖x - c‖ > 2 √d L`, `y` with `‖y - c‖ ≤ √d L / 2`,
and `z ∈ unitBox d`, `‖(𝓕⁻ β)(2^k(x - y) + z) - (𝓕⁻ β)(2^k(x - c) + z)‖ ≤ C * (2^k L) * (1 + 2^k ‖x - c‖)^{-(d+2)}`. -/
private lemma betaCheck_mvt_bound (d : ℕ) (β : SchwartzMap (Space d) ℂ) :
    ∃ C_mvt : ℝ, 0 < C_mvt ∧
      ∀ (k : ℤ) (L : ℝ), 0 < L → ∀ (x y c z : Space d),
        2 * Real.sqrt (d : ℝ) * L < ‖x - c‖ →
        ‖y - c‖ ≤ Real.sqrt (d : ℝ) * L / 2 →
        z ∈ unitBox d →
        ‖(𝓕⁻ β) (((2 : ℝ) ^ k) • (x - y) + z) - (𝓕⁻ β) (((2 : ℝ) ^ k) • (x - c) + z)‖ ≤
          C_mvt * ((2 : ℝ) ^ k * L) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) := by
  obtain ⟨B0, hB0⟩ := (𝓕⁻ β).decay' 0 1
  obtain ⟨B1, hB1⟩ := (𝓕⁻ β).decay' (d + 2) 1
  have hfd_bound : ∀ u : Space d,
      ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ ≤
        ((2 : ℝ) ^ (d + 2) * (max B0 0 + max B1 0)) * (1 + ‖u‖) ^ (-(d + 2 : ℝ)) := by
    intro u
    have hpos : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
    have hpow : (1 + ‖u‖) ^ (-(d + 2 : ℝ)) = ((1 + ‖u‖) ^ (d + 2))⁻¹ := by
      rw [Real.rpow_neg hpos.le, show (d + 2 : ℝ) = ((d + 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos _)]
    have hnorm_fd : ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ = ‖iteratedFDeriv ℝ 1 (fun w => (𝓕⁻ β) w) u‖ :=
      (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fun w => (𝓕⁻ β) w) (x := u)).symm
    have h0 : ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ ≤ max B0 0 := by
      rw [hnorm_fd]; have := hB0 u; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_left _ _)
    have h1 : ‖u‖ ^ (d + 2) * ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ ≤ max B1 0 := by
      rw [hnorm_fd]; exact (hB1 u).trans (le_max_left _ _)
    have h2 : (1 + ‖u‖) ^ (d + 2) ≤ (2 : ℝ) ^ (d + 2) * (1 + ‖u‖ ^ (d + 2)) := by
      have hmax : 1 + ‖u‖ ≤ 2 * max 1 ‖u‖ := by
        rcases le_total 1 ‖u‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc (1 + ‖u‖) ^ (d + 2) ≤ (2 * max 1 ‖u‖) ^ (d + 2) := pow_le_pow_left₀ hpos.le hmax _
        _ = 2 ^ (d + 2) * (max 1 ‖u‖) ^ (d + 2) := mul_pow _ _ _
        _ ≤ 2 ^ (d + 2) * (1 + ‖u‖ ^ (d + 2)) := by
            gcongr
            rcases le_total 1 ‖u‖ with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg u) (d + 2)]
    calc ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ * (1 + ‖u‖) ^ (d + 2)
        ≤ ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ * ((2 : ℝ) ^ (d + 2) * (1 + ‖u‖ ^ (d + 2))) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = (2 : ℝ) ^ (d + 2) * (‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ + ‖u‖ ^ (d + 2) * ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖) := by ring
      _ ≤ (2 : ℝ) ^ (d + 2) * (max B0 0 + max B1 0) := by gcongr
  set M_fd : ℝ := (2 : ℝ) ^ (d + 2) * (max B0 0 + max B1 0)
  set C_geom : ℝ := 2 * (1 + Real.sqrt (d : ℝ))
  set C_mvt : ℝ := max 1 (M_fd * C_geom ^ (d + 2) * (Real.sqrt (d : ℝ) / 2))
  refine ⟨C_mvt, lt_of_lt_of_le one_pos (le_max_left _ _), fun k L hL x y c z hxc hyc hz => ?_⟩
  have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  set u₀ : Space d := ((2 : ℝ) ^ k) • (x - c) + z
  set u₁ : Space d := ((2 : ℝ) ^ k) • (x - y) + z
  have hdiff : u₁ - u₀ = ((2 : ℝ) ^ k) • (c - y) := by
    simp only [u₁, u₀]; rw [add_sub_add_right_eq_sub, ← smul_sub]; congr 1; abel
  have hseg_bound : ∀ u ∈ segment ℝ u₀ u₁,
      ‖fderiv ℝ (fun w => (𝓕⁻ β) w) u‖ ≤
        M_fd * C_geom ^ (d + 2) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) := by
    intro u hu
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
    have hu_eq : a • u₀ + b • u₁ - ((2 : ℝ) ^ k) • (x - c) = z + b • (((2 : ℝ) ^ k) • (c - y)) := by
      have h1 : a • u₀ + b • u₁ = u₀ + b • (u₁ - u₀) := by
        rw [smul_sub, ← add_sub_assoc, show u₀ + b • u₁ - b • u₀ = (1 - b) • u₀ + b • u₁ by
          rw [sub_smul, one_smul]; abel, show 1 - b = a by linarith]
      rw [h1, hdiff]; simp only [u₀]; abel
    have hcy : ‖c - y‖ ≤ Real.sqrt (d : ℝ) * L / 2 := by rw [norm_sub_rev]; exact hyc
    have hcy_xc : ‖c - y‖ ≤ ‖x - c‖ / 4 := by linarith
    have hz_norm : ‖z‖ ≤ Real.sqrt (d : ℝ) := norm_le_sqrt_of_mem_unitBox hz
    have hdev : ‖a • u₀ + b • u₁ - ((2 : ℝ) ^ k) • (x - c)‖ ≤
        Real.sqrt (d : ℝ) + (1 / 4) * ((2 : ℝ) ^ k * ‖x - c‖) := by
      rw [hu_eq]
      calc ‖z + b • (((2 : ℝ) ^ k) • (c - y))‖
          ≤ ‖z‖ + ‖b • (((2 : ℝ) ^ k) • (c - y))‖ := norm_add_le _ _
        _ = ‖z‖ + b * ((2 : ℝ) ^ k * ‖c - y‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg h2k.le]
        _ ≤ Real.sqrt (d : ℝ) + 1 * ((2 : ℝ) ^ k * (‖x - c‖ / 4)) := by
            have hb1 : b ≤ 1 := by linarith
            gcongr
        _ = Real.sqrt (d : ℝ) + (1 / 4) * ((2 : ℝ) ^ k * ‖x - c‖) := by ring
    have hnorm_ge : (3 / 4) * ((2 : ℝ) ^ k * ‖x - c‖) - Real.sqrt (d : ℝ) ≤ ‖a • u₀ + b • u₁‖ := by
      have htri := norm_sub_norm_le (((2 : ℝ) ^ k) • (x - c)) (a • u₀ + b • u₁)
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg h2k.le] at htri
      linarith
    have hcomp : 1 + (2 : ℝ) ^ k * ‖x - c‖ ≤ C_geom * (1 + ‖a • u₀ + b • u₁‖) := by
      dsimp only [C_geom]
      nlinarith [norm_nonneg (a • u₀ + b • u₁), Real.sqrt_nonneg (d : ℝ)]
    have hrpow : (1 + ‖a • u₀ + b • u₁‖) ^ (-(d + 2 : ℝ)) ≤
        C_geom ^ (d + 2) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) := by
      have hC_pos : 0 < C_geom := by dsimp only [C_geom]; positivity
      have h1_pos : 0 < 1 + ‖a • u₀ + b • u₁‖ := by linarith [norm_nonneg (a • u₀ + b • u₁)]
      have h2_pos : 0 < 1 + (2 : ℝ) ^ k * ‖x - c‖ := by positivity
      have hle' := Real.rpow_le_rpow_of_nonpos (z := -(d + 2 : ℝ)) h2_pos hcomp
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
      rw [Real.mul_rpow hC_pos.le h1_pos.le] at hle'
      have hmul := mul_le_mul_of_nonneg_left hle' (pow_nonneg hC_pos.le (d + 2))
      have hcancel : C_geom ^ (d + 2) * C_geom ^ (-(d + 2 : ℝ)) = 1 := by
        rw [Real.rpow_neg hC_pos.le, show (d + 2 : ℝ) = ((d + 2 : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hC_pos _).ne']
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    calc ‖fderiv ℝ (fun w => (𝓕⁻ β) w) (a • u₀ + b • u₁)‖
        ≤ M_fd * (1 + ‖a • u₀ + b • u₁‖) ^ (-(d + 2 : ℝ)) := hfd_bound _
      _ ≤ M_fd * (C_geom ^ (d + 2) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow (by dsimp only [M_fd]; positivity)
      _ = M_fd * C_geom ^ (d + 2) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => ((𝓕⁻ β).smooth'.differentiable (by simp) u))
    hseg_bound (convex_segment u₀ u₁) (left_mem_segment ℝ u₀ u₁) (right_mem_segment ℝ u₀ u₁)
  have hnorm_diff : ‖u₁ - u₀‖ ≤ (Real.sqrt (d : ℝ) / 2) * ((2 : ℝ) ^ k * L) := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg h2k.le, norm_sub_rev]
    calc (2 : ℝ) ^ k * ‖y - c‖ ≤ (2 : ℝ) ^ k * (Real.sqrt (d : ℝ) * L / 2) :=
          mul_le_mul_of_nonneg_left hyc h2k.le
      _ = (Real.sqrt (d : ℝ) / 2) * ((2 : ℝ) ^ k * L) := by ring
  calc ‖(𝓕⁻ β) u₁ - (𝓕⁻ β) u₀‖
      ≤ M_fd * C_geom ^ (d + 2) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) * ‖u₁ - u₀‖ := hmvt
    _ ≤ M_fd * C_geom ^ (d + 2) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) *
          ((Real.sqrt (d : ℝ) / 2) * ((2 : ℝ) ^ k * L)) :=
        mul_le_mul_of_nonneg_left hnorm_diff (by dsimp only [M_fd, C_geom]; positivity)
    _ = (M_fd * C_geom ^ (d + 2) * (Real.sqrt (d : ℝ) / 2)) *
          ((2 : ℝ) ^ k * L) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) := by ring
    _ ≤ C_mvt * ((2 : ℝ) ^ k * L) * (1 + (2 : ℝ) ^ k * ‖x - c‖) ^ (-(d + 2 : ℝ)) := by
        gcongr; exact le_max_right _ _

private lemma dyadicCube_nonempty (d : ℕ) (k : ℤ) (m : Fin d → ℤ) :
    (dyadicCube d k m).Nonempty := by
  refine ⟨cubeCenterL d ((2 : ℝ) ^ (-k)) m, fun i => ?_⟩
  have hpos : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
  change (m i : ℝ) * _ ≤ ((m i : ℝ) + 1 / 2) * _ ∧ ((m i : ℝ) + 1 / 2) * _ < ((m i : ℝ) + 1) * _
  constructor <;> nlinarith

private lemma dyadicCube_subset_dilCube (d : ℕ) {c L : ℝ} (hc : 1 ≤ c) (hL : 0 < L) (m : Fin d → ℤ) :
    dyadicCubeL d L m ⊆ dilCubeL d c L m := by
  intro x hx i
  have hi := hx i
  change |x i - ((m i : ℝ) + 1 / 2) * L| ≤ (c / 2) * L
  rw [abs_le]; constructor <;> nlinarith

/-! ### NEW CODE FOR PART 4A: Whitney Decomposition of a Finite-Measure Set `O` -/

open Classical in
private lemma whitney_decomposition (d : ℕ) (hd : 1 ≤ d)
    {O : Set (Space d)} (hO_fin : volume O < ⊤) :
    ∃ (isW : ℤ × (Fin d → ℤ) → Prop) (O_star : Set (Space d)),
      MeasurableSet O_star ∧
      volume O_star ≤ ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume O ∧
      (∀ k : ℤ, ∀ ν : Fin d → ℤ,
        volume (dyadicCube d k ν) < 2 * volume (dyadicCube d k ν ∩ O) →
        ∃ W : ℤ × (Fin d → ℤ), isW W ∧ W.1 ≤ k ∧ dyadicCube d k ν ⊆ dyadicCube d W.1 W.2) ∧
      (∀ W₁ W₂, isW W₁ → isW W₂ → W₁ ≠ W₂ →
        Disjoint (dyadicCube d W₁.1 W₁.2) (dyadicCube d W₂.1 W₂.2)) ∧
      (∀ W, isW W → dilCubeL d 100 ((2 : ℝ) ^ (-W.1)) W.2 ⊆ O_star) ∧
      (∑' W : ℤ × (Fin d → ℤ), (if isW W then volume (dyadicCube d W.1 W.2) else 0) ≤
        ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume O) ∧
      (volume (⋃ W : ℤ × (Fin d → ℤ), if isW W then dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 else ∅) ≤
        ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume O) ∧
      (∀ (x : Space d) (S : Finset (ℤ × (Fin d → ℤ))), (∀ W ∈ S, isW W) →
        (S.filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)).card ≤ 3 * 11 ^ d) := by
  have hpow_ge : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  -- Step 1: Lower bound `k_min0` on scales of cubes with `|Q| < 2 |Q ∩ O|`
  set vO : ℝ := (volume O).toReal
  have hvO_nn : 0 ≤ vO := ENNReal.toReal_nonneg
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * vO)
  set k_min0 : ℤ := -(N₀ : ℤ)
  have hdense_lb : ∀ (k : ℤ) (ν : Fin d → ℤ),
      volume (dyadicCube d k ν) < 2 * volume (dyadicCube d k ν ∩ O) → k_min0 ≤ k := by
    intro k ν hlt
    by_contra hlt'
    push Not at hlt'
    have hle1 : 2 * volume (dyadicCube d k ν ∩ O) ≤ 2 * volume O :=
      mul_le_mul le_rfl (measure_mono Set.inter_subset_right) zero_le zero_le
    have hlt2 : volume (dyadicCube d k ν) < 2 * volume O := lt_of_lt_of_le hlt hle1
    rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _), ← ENNReal.ofReal_toReal hO_fin.ne] at hlt2
    have h2v : (2 : ℝ≥0∞) * ENNReal.ofReal vO = ENNReal.ofReal (2 * vO) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [h2v] at hlt2
    have hreal : ((2 : ℝ) ^ (-k)) ^ d < 2 * vO :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt2
    have h2ge : (2 : ℝ) ^ N₀ ≤ ((2 : ℝ) ^ (-k)) ^ d := by
      have hk1 : (N₀ : ℤ) ≤ -k := by omega
      have h1 : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ (-k) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk1
      calc (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ (-k) := h1
        _ = ((2 : ℝ) ^ (-k)) ^ 1 := (pow_one _).symm
        _ ≤ ((2 : ℝ) ^ (-k)) ^ d := pow_le_pow_right₀ (one_le_zpow₀ (by norm_num) (by omega)) hd
    linarith [hpow_ge N₀]
  -- Maximal dense cubes `isW0`
  let isDense : ℤ × (Fin d → ℤ) → Prop := fun W =>
    volume (dyadicCube d W.1 W.2) < 2 * volume (dyadicCube d W.1 W.2 ∩ O)
  let isW0 : ℤ × (Fin d → ℤ) → Prop := fun W =>
    isDense W ∧ ∀ r : ℕ, 1 ≤ r → ¬ isDense (W.1 - r, ancestorIndex r W.2)
  have hW0_disj : Pairwise (fun W₁ W₂ : ℤ × (Fin d → ℤ) =>
      Disjoint (if isW0 W₁ then dyadicCube d W₁.1 W₁.2 else ∅)
               (if isW0 W₂ then dyadicCube d W₂.1 W₂.2 else ∅)) := by
    intro W₁ W₂ hne
    split_ifs with h₁ h₂
    · rcases lt_trichotomy W₁.1 W₂.1 with hlt | heqk | hgt
      · rcases dyadicCube_subset_or_disjoint d hlt.le W₁.2 W₂.2 with hsub | hdj
        · exfalso
          set r : ℕ := (W₂.1 - W₁.1).toNat
          have hr1 : 1 ≤ r := by omega
          have hr_eq : W₂.1 - (r : ℤ) = W₁.1 := by
            have : ((W₂.1 - W₁.1).toNat : ℤ) = W₂.1 - W₁.1 := Int.toNat_of_nonneg (by omega)
            omega
          have hsub2 : dyadicCube d W₂.1 W₂.2 ⊆ dyadicCube d W₁.1 (ancestorIndex r W₂.2) := by
            have : W₂.1 = W₁.1 + (r : ℤ) := by omega
            rw [this]; exact dyadicCube_subset_ancestor d W₁.1 r W₂.2
          obtain ⟨x, hx⟩ := dyadicCube_nonempty d W₂.1 W₂.2
          have hsame : ancestorIndex r W₂.2 = W₁.2 := by
            by_contra hneq
            exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
              (hsub2 hx) (hsub hx)
          have hnd := h₂.2 r hr1; rw [hr_eq, hsame] at hnd; exact hnd h₁.1
        · exact hdj.symm
      · have hm : W₁.2 ≠ W₂.2 := fun h => hne (Prod.ext heqk h)
        rw [heqk]; exact dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hm
      · rcases dyadicCube_subset_or_disjoint d hgt.le W₂.2 W₁.2 with hsub | hdj
        · exfalso
          set r : ℕ := (W₁.1 - W₂.1).toNat
          have hr1 : 1 ≤ r := by omega
          have hr_eq : W₁.1 - (r : ℤ) = W₂.1 := by
            have : ((W₁.1 - W₂.1).toNat : ℤ) = W₁.1 - W₂.1 := Int.toNat_of_nonneg (by omega)
            omega
          have hsub2 : dyadicCube d W₁.1 W₁.2 ⊆ dyadicCube d W₂.1 (ancestorIndex r W₁.2) := by
            have : W₁.1 = W₂.1 + (r : ℤ) := by omega
            rw [this]; exact dyadicCube_subset_ancestor d W₂.1 r W₁.2
          obtain ⟨x, hx⟩ := dyadicCube_nonempty d W₁.1 W₁.2
          have hsame : ancestorIndex r W₁.2 = W₂.2 := by
            by_contra hneq
            exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
              (hsub2 hx) (hsub hx)
          have hnd := h₁.2 r hr1; rw [hr_eq, hsame] at hnd; exact hnd h₂.1
        · exact hdj
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  have hW0_cover : ∀ (k : ℤ) (ν : Fin d → ℤ), isDense (k, ν) →
      ∃ W₀ : ℤ × (Fin d → ℤ), isW0 W₀ ∧ W₀.1 ≤ k ∧ dyadicCube d k ν ⊆ dyadicCube d W₀.1 W₀.2 := by
    intro k ν hden
    have hk_ge : k_min0 ≤ k := hdense_lb k ν hden
    have hex : ∃ n : ℕ, n ≤ (k - k_min0).toNat ∧
        isDense (k_min0 + n, ancestorIndex ((k - k_min0).toNat - n) ν) := by
      refine ⟨(k - k_min0).toNat, le_rfl, ?_⟩
      have h1 : k_min0 + ((k - k_min0).toNat : ℤ) = k := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ k - k_min0); omega
      rw [h1, Nat.sub_self]; exact hden
    let n₀ := Nat.find hex
    have hn₀ := Nat.find_spec hex
    set W₀ : ℤ × (Fin d → ℤ) := (k_min0 + n₀, ancestorIndex ((k - k_min0).toNat - n₀) ν)
    have hW₀_is : isW0 W₀ := by
      refine ⟨hn₀.2, fun r hr hden_anc => ?_⟩
      have hr_le : r ≤ n₀ := by
        have hlb := hdense_lb (W₀.1 - r) (ancestorIndex r W₀.2) hden_anc
        dsimp only [W₀] at hlb; omega
      have hanc_eq : ancestorIndex r W₀.2 = ancestorIndex ((k - k_min0).toNat - (n₀ - r)) ν := by
        simp only [W₀, ancestorIndex, ← Function.iterate_add_apply]
        congr 1; omega
      have hk_eq : W₀.1 - (r : ℤ) = k_min0 + ((n₀ - r : ℕ) : ℤ) := by dsimp only [W₀]; omega
      rw [hk_eq, hanc_eq] at hden_anc
      exact Nat.find_min hex (by omega : n₀ - r < n₀) ⟨by omega, hden_anc⟩
    have hsub : dyadicCube d k ν ⊆ dyadicCube d W₀.1 W₀.2 := by
      have hk_eq : k = W₀.1 + (((k - k_min0).toNat - n₀ : ℕ) : ℤ) := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ k - k_min0)
        dsimp only [W₀]; omega
      conv_lhs => rw [hk_eq]
      exact dyadicCube_subset_ancestor d W₀.1 ((k - k_min0).toNat - n₀) ν
    refine ⟨W₀, hW₀_is, ?_, hsub⟩
    have := Int.toNat_of_nonneg (by omega : 0 ≤ k - k_min0)
    dsimp only [W₀]; omega
  -- Step 2: `O_star := ⋃ W₀, if isW0 W₀ then dilCube 200 W₀ else ∅`
  let O_star : Set (Space d) :=
    ⋃ W₀ : ℤ × (Fin d → ℤ), if isW0 W₀ then dilCubeL d 200 ((2 : ℝ) ^ (-W₀.1)) W₀.2 else ∅
  have hOstar_meas : MeasurableSet O_star :=
    MeasurableSet.iUnion fun W₀ => by split_ifs; exact measurableSet_dilCubeL d _ _ _; exact MeasurableSet.empty
  have hW0_vol_sum : ∑' W₀ : ℤ × (Fin d → ℤ), (if isW0 W₀ then volume (dyadicCube d W₀.1 W₀.2) else 0) ≤
      2 * volume O := by
    have hdisj_O : Pairwise (fun W₁ W₂ : ℤ × (Fin d → ℤ) =>
        Disjoint ((if isW0 W₁ then dyadicCube d W₁.1 W₁.2 else ∅) ∩ O)
                 ((if isW0 W₂ then dyadicCube d W₂.1 W₂.2 else ∅) ∩ O)) := fun W₁ W₂ hne =>
      (hW0_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    calc ∑' W₀ : ℤ × (Fin d → ℤ), (if isW0 W₀ then volume (dyadicCube d W₀.1 W₀.2) else 0)
        ≤ ∑' W₀ : ℤ × (Fin d → ℤ), 2 * volume ((if isW0 W₀ then dyadicCube d W₀.1 W₀.2 else ∅) ∩ O) := by
          refine ENNReal.tsum_le_tsum fun W₀ => ?_
          split_ifs with h0
          · exact h0.1.le
          · simp
      _ = 2 * ∑' W₀ : ℤ × (Fin d → ℤ), volume ((if isW0 W₀ then dyadicCube d W₀.1 W₀.2 else ∅) ∩ O) :=
          ENNReal.tsum_mul_left
      _ ≤ 2 * volume O := by
          refine mul_le_mul le_rfl ?_ zero_le zero_le
          have hm_inter : ∀ W₀ : ℤ × (Fin d → ℤ),
              volume ((if isW0 W₀ then dyadicCube d W₀.1 W₀.2 else ∅) ∩ O) =
                (volume.restrict O) (if isW0 W₀ then dyadicCube d W₀.1 W₀.2 else ∅) := fun W₀ => by
            rw [Measure.restrict_apply (by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty)]
          simp_rw [hm_inter]
          rw [← measure_iUnion hW0_disj fun W₀ => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty]
          rw [Measure.restrict_apply (MeasurableSet.iUnion fun W₀ => by
            split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty)]
          exact measure_mono Set.inter_subset_right
  have hOstar_vol : volume O_star ≤ ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume O := by
    calc volume O_star
        ≤ ∑' W₀ : ℤ × (Fin d → ℤ), volume (if isW0 W₀ then dilCubeL d 200 ((2 : ℝ) ^ (-W₀.1)) W₀.2 else ∅) :=
          measure_iUnion_le _
      _ = ENNReal.ofReal ((200 : ℝ) ^ d) *
            ∑' W₀ : ℤ × (Fin d → ℤ), (if isW0 W₀ then volume (dyadicCube d W₀.1 W₀.2) else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun W₀ => ?_
          split_ifs
          · rw [volume_dilCubeL d (by norm_num) (zpow_pos (by norm_num) _),
              volume_dyadicCubeL d (zpow_pos (by norm_num) _), mul_pow,
              ENNReal.ofReal_mul (by positivity)]
          · simp
      _ ≤ ENNReal.ofReal ((200 : ℝ) ^ d) * (2 * volume O) :=
          mul_le_mul le_rfl hW0_vol_sum zero_le zero_le
      _ = ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume O := by
          rw [← mul_assoc]
          congr 1
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm]
  have hOstar_fin : volume O_star < ⊤ :=
    lt_of_le_of_lt hOstar_vol (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hO_fin)
  -- Step 3: Lower bound `k_min1` on scales of cubes with `dilCube 100 W ⊆ O_star`
  set vS : ℝ := (volume O_star).toReal
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt vS
  set k_min1 : ℤ := -(N₁ : ℤ)
  have h100_lb : ∀ (k : ℤ) (m : Fin d → ℤ),
      dilCubeL d 100 ((2 : ℝ) ^ (-k)) m ⊆ O_star → k_min1 ≤ k := by
    intro k m hsub
    by_contra hlt'
    push Not at hlt'
    have hvol_le : volume (dyadicCube d k m) ≤ volume O_star :=
      measure_mono ((dyadicCube_subset_dilCube d (by norm_num) (zpow_pos (by norm_num) _) m).trans hsub)
    rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _), ← ENNReal.ofReal_toReal hOstar_fin.ne] at hvol_le
    have hreal : ((2 : ℝ) ^ (-k)) ^ d ≤ vS :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hvol_le
    have h2ge : (2 : ℝ) ^ N₁ ≤ ((2 : ℝ) ^ (-k)) ^ d := by
      have hk1 : (N₁ : ℤ) ≤ -k := by omega
      have h1 : (2 : ℝ) ^ N₁ ≤ (2 : ℝ) ^ (-k) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hk1
      calc (2 : ℝ) ^ N₁ ≤ (2 : ℝ) ^ (-k) := h1
        _ = ((2 : ℝ) ^ (-k)) ^ 1 := (pow_one _).symm
        _ ≤ ((2 : ℝ) ^ (-k)) ^ d := pow_le_pow_right₀ (one_le_zpow₀ (by norm_num) (by omega)) hd
    linarith [hpow_ge N₁]
  -- Whitney family `isW`: maximal dyadic cubes with `dilCube 100 W ⊆ O_star`
  let inStar : ℤ × (Fin d → ℤ) → Prop := fun W =>
    dilCubeL d 100 ((2 : ℝ) ^ (-W.1)) W.2 ⊆ O_star
  let isW : ℤ × (Fin d → ℤ) → Prop := fun W =>
    inStar W ∧ ∀ r : ℕ, 1 ≤ r → ¬ inStar (W.1 - r, ancestorIndex r W.2)
  have hW_disj : ∀ W₁ W₂, isW W₁ → isW W₂ → W₁ ≠ W₂ →
      Disjoint (dyadicCube d W₁.1 W₁.2) (dyadicCube d W₂.1 W₂.2) := by
    intro W₁ W₂ h₁ h₂ hne
    rcases lt_trichotomy W₁.1 W₂.1 with hlt | heqk | hgt
    · rcases dyadicCube_subset_or_disjoint d hlt.le W₁.2 W₂.2 with hsub | hdj
      · exfalso
        set r : ℕ := (W₂.1 - W₁.1).toNat
        have hr1 : 1 ≤ r := by omega
        have hr_eq : W₂.1 - (r : ℤ) = W₁.1 := by
          have := Int.toNat_of_nonneg (by omega : 0 ≤ W₂.1 - W₁.1); omega
        have hsub2 : dyadicCube d W₂.1 W₂.2 ⊆ dyadicCube d W₁.1 (ancestorIndex r W₂.2) := by
          have : W₂.1 = W₁.1 + (r : ℤ) := by omega
          rw [this]; exact dyadicCube_subset_ancestor d W₁.1 r W₂.2
        obtain ⟨x, hx⟩ := dyadicCube_nonempty d W₂.1 W₂.2
        have hsame : ancestorIndex r W₂.2 = W₁.2 := by
          by_contra hneq
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
            (hsub2 hx) (hsub hx)
        have hni := h₂.2 r hr1; rw [hr_eq, hsame] at hni; exact hni h₁.1
      · exact hdj.symm
    · have hm : W₁.2 ≠ W₂.2 := fun h => hne (Prod.ext heqk h)
      rw [heqk]; exact dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hm
    · rcases dyadicCube_subset_or_disjoint d hgt.le W₂.2 W₁.2 with hsub | hdj
      · exfalso
        set r : ℕ := (W₁.1 - W₂.1).toNat
        have hr1 : 1 ≤ r := by omega
        have hr_eq : W₁.1 - (r : ℤ) = W₂.1 := by
          have := Int.toNat_of_nonneg (by omega : 0 ≤ W₁.1 - W₂.1); omega
        have hsub2 : dyadicCube d W₁.1 W₁.2 ⊆ dyadicCube d W₂.1 (ancestorIndex r W₁.2) := by
          have : W₁.1 = W₂.1 + (r : ℤ) := by omega
          rw [this]; exact dyadicCube_subset_ancestor d W₂.1 r W₁.2
        obtain ⟨x, hx⟩ := dyadicCube_nonempty d W₁.1 W₁.2
        have hsame : ancestorIndex r W₁.2 = W₂.2 := by
          by_contra hneq
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq)
            (hsub2 hx) (hsub hx)
        have hni := h₁.2 r hr1; rw [hr_eq, hsame] at hni; exact hni h₂.1
      · exact hdj
  -- Step 4: Every dense cube `Q` has `dilCube 100 Q ⊆ O_star`, hence lies in a maximal `W ∈ isW`
  have hcover : ∀ k : ℤ, ∀ ν : Fin d → ℤ, isDense (k, ν) →
      ∃ W : ℤ × (Fin d → ℤ), isW W ∧ W.1 ≤ k ∧ dyadicCube d k ν ⊆ dyadicCube d W.1 W.2 := by
    intro k ν hden
    obtain ⟨W₀, hW₀_is, hW₀_k, hQ_sub_W₀⟩ := hW0_cover k ν hden
    have h100_sub : inStar (k, ν) := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨W₀, ?_⟩
      rw [if_pos hW₀_is]
      intro i
      obtain ⟨y, hy⟩ := dyadicCube_nonempty d k ν
      have hy0 := hQ_sub_W₀ hy i
      have hyQ := hy i
      have hL_le : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-W₀.1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hxi := hx i
      change |x i - ((ν i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-k)| ≤ (100 / 2) * (2 : ℝ) ^ (-k) at hxi
      change |x i - ((W₀.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W₀.1)| ≤ (200 / 2) * (2 : ℝ) ^ (-W₀.1)
      have hpos_k : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) _
      have hpos_W : 0 < (2 : ℝ) ^ (-W₀.1) := zpow_pos (by norm_num) _
      rw [abs_le] at hxi ⊢
      constructor <;> linarith
    have hk_ge : k_min1 ≤ k := h100_lb k ν h100_sub
    have hex : ∃ n : ℕ, n ≤ (k - k_min1).toNat ∧
        inStar (k_min1 + n, ancestorIndex ((k - k_min1).toNat - n) ν) := by
      refine ⟨(k - k_min1).toNat, le_rfl, ?_⟩
      have h1 : k_min1 + ((k - k_min1).toNat : ℤ) = k := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ k - k_min1); omega
      rw [h1, Nat.sub_self]; exact h100_sub
    let n₁ := Nat.find hex
    have hn₁ := Nat.find_spec hex
    set W : ℤ × (Fin d → ℤ) := (k_min1 + n₁, ancestorIndex ((k - k_min1).toNat - n₁) ν)
    have hW_is : isW W := by
      refine ⟨hn₁.2, fun r hr hin_anc => ?_⟩
      have hr_le : r ≤ n₁ := by
        have hlb := h100_lb (W.1 - r) (ancestorIndex r W.2) hin_anc
        dsimp only [W] at hlb; omega
      have hanc_eq : ancestorIndex r W.2 = ancestorIndex ((k - k_min1).toNat - (n₁ - r)) ν := by
        simp only [W, ancestorIndex, ← Function.iterate_add_apply]
        congr 1; omega
      have hk_eq : W.1 - (r : ℤ) = k_min1 + ((n₁ - r : ℕ) : ℤ) := by dsimp only [W]; omega
      rw [hk_eq, hanc_eq] at hin_anc
      exact Nat.find_min hex (by omega : n₁ - r < n₁) ⟨by omega, hin_anc⟩
    have hsub : dyadicCube d k ν ⊆ dyadicCube d W.1 W.2 := by
      have hk_eq : k = W.1 + (((k - k_min1).toNat - n₁ : ℕ) : ℤ) := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ k - k_min1)
        dsimp only [W]; omega
      conv_lhs => rw [hk_eq]
      exact dyadicCube_subset_ancestor d W.1 ((k - k_min1).toNat - n₁) ν
    refine ⟨W, hW_is, ?_, hsub⟩
    have := Int.toNat_of_nonneg (by omega : 0 ≤ k - k_min1)
    dsimp only [W]; omega
  -- Step 5: Volume sum of Whitney cubes and `dilCube 10 W` union
  have hW_vol_sum : ∑' W : ℤ × (Fin d → ℤ), (if isW W then volume (dyadicCube d W.1 W.2) else 0) ≤
      ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume O := by
    have hpw : Pairwise (fun W₁ W₂ : ℤ × (Fin d → ℤ) =>
        Disjoint (if isW W₁ then dyadicCube d W₁.1 W₁.2 else ∅)
                 (if isW W₂ then dyadicCube d W₂.1 W₂.2 else ∅)) := fun W₁ W₂ hne => by
      dsimp only
      split_ifs with h₁ h₂
      · exact hW_disj W₁ W₂ h₁ h₂ hne
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    have hsub_star : (⋃ W : ℤ × (Fin d → ℤ), if isW W then dyadicCube d W.1 W.2 else ∅) ⊆ O_star :=
      Set.iUnion_subset fun W => by
        split_ifs with hW
        · exact (dyadicCube_subset_dilCube d (by norm_num) (zpow_pos (by norm_num) _) W.2).trans hW.1
        · exact Set.empty_subset _
    have heq : ∑' W : ℤ × (Fin d → ℤ), (if isW W then volume (dyadicCube d W.1 W.2) else 0) =
        volume (⋃ W : ℤ × (Fin d → ℤ), if isW W then dyadicCube d W.1 W.2 else ∅) := by
      rw [measure_iUnion hpw fun W => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty]
      refine tsum_congr fun W => by split_ifs <;> simp
    rw [heq]
    exact (measure_mono hsub_star).trans hOstar_vol
  have hW_dil10_vol : volume (⋃ W : ℤ × (Fin d → ℤ), if isW W then dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 else ∅) ≤
      ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume O := by
    calc volume (⋃ W : ℤ × (Fin d → ℤ), if isW W then dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 else ∅)
        ≤ ∑' W : ℤ × (Fin d → ℤ), volume (if isW W then dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 else ∅) :=
          measure_iUnion_le _
      _ = ENNReal.ofReal ((10 : ℝ) ^ d) *
            ∑' W : ℤ × (Fin d → ℤ), (if isW W then volume (dyadicCube d W.1 W.2) else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun W => ?_
          split_ifs
          · rw [volume_dilCubeL d (by norm_num) (zpow_pos (by norm_num) _),
              volume_dyadicCubeL d (zpow_pos (by norm_num) _), mul_pow,
              ENNReal.ofReal_mul (by positivity)]
          · simp
      _ ≤ ENNReal.ofReal ((10 : ℝ) ^ d) * (ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume O) :=
          mul_le_mul le_rfl hW_vol_sum zero_le zero_le
      _ = ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume O := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          calc (10 : ℝ) ^ d * (2 * (200 : ℝ) ^ d) = 2 * ((10 : ℝ) * 200) ^ d := by rw [mul_pow]; ring
            _ = 2 * (2000 : ℝ) ^ d := by norm_num
  -- Step 6: Bounded overlap of `dilCube 10 W` (`≤ 3 * 11^d`)!
  have hoverlap : ∀ (x : Space d) (S : Finset (ℤ × (Fin d → ℤ))), (∀ W ∈ S, isW W) →
      (S.filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)).card ≤ 3 * 11 ^ d := by
    intro x S hS
    let T := S.filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)
    by_cases hT : T.Nonempty
    · obtain ⟨W₀, hW₀_mem⟩ := hT
      have hW₀_is : isW W₀ := hS W₀ (Finset.mem_filter.mp hW₀_mem).1
      have hW₀_x : x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W₀.1)) W₀.2 := (Finset.mem_filter.mp hW₀_mem).2
      -- Key scale-comparison lemma: if `x ∈ dilCube 10 W₁ ∩ dilCube 10 W₂`, then `W₁.1 - W₂.1 ≤ 1`!
      have hscale_diff : ∀ W₁ W₂, isW W₁ → isW W₂ →
          x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W₁.1)) W₁.2 →
          x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W₂.1)) W₂.2 →
          W₁.1 ≤ W₂.1 + 1 := by
        intro W₁ W₂ h₁ h₂ hx₁ hx₂
        by_contra hgt
        push Not at hgt
        -- `W₂.1 + 2 ≤ W₁.1`, so `4 * ℓ(W₁) ≤ ℓ(W₂)`! Show `dilCube 100 (parent W₁) ⊆ dilCube 100 W₂ ⊆ O_star`!
        have hparent_in : inStar (W₁.1 - 1, ancestorIndex 1 W₁.2) := by
          intro z hz
          apply h₂.1
          intro i
          have hL1 : 0 < (2 : ℝ) ^ (-W₁.1) := zpow_pos (by norm_num) _
          have hL2 : 0 < (2 : ℝ) ^ (-W₂.1) := zpow_pos (by norm_num) _
          have hL_ratio : 4 * (2 : ℝ) ^ (-W₁.1) ≤ (2 : ℝ) ^ (-W₂.1) := by
            have h1 : (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-W₁.1) = (2 : ℝ) ^ (2 - W₁.1) := by
              rw [← zpow_add₀ (by norm_num), sub_eq_add_neg]
            have h2 : (2 : ℝ) ^ (2 - W₁.1) ≤ (2 : ℝ) ^ (-W₂.1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have h4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
            linarith
          have hLp : (2 : ℝ) ^ (-(W₁.1 - 1)) = 2 * (2 : ℝ) ^ (-W₁.1) := by
            rw [show -(W₁.1 - 1) = 1 + -W₁.1 by ring, zpow_add₀ (by norm_num), zpow_one]
          have hzi := hz i
          have hx1i := hx₁ i
          have hx2i := hx₂ i
          change |z i - ((W₁.2 i / 2 : ℤ) + 1 / 2) * (2 : ℝ) ^ (-(W₁.1 - 1))| ≤ (100 / 2) * (2 : ℝ) ^ (-(W₁.1 - 1)) at hzi
          change |x i - ((W₁.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W₁.1)| ≤ (10 / 2) * (2 : ℝ) ^ (-W₁.1) at hx1i
          change |x i - ((W₂.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W₂.1)| ≤ (10 / 2) * (2 : ℝ) ^ (-W₂.1) at hx2i
          change |z i - ((W₂.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W₂.1)| ≤ (100 / 2) * (2 : ℝ) ^ (-W₂.1)
          have hdiv1 : 2 * (W₁.2 i / 2) ≤ W₁.2 i := by omega
          have hdiv2 : W₁.2 i ≤ 2 * (W₁.2 i / 2) + 1 := by omega
          have hr1 : (2 : ℝ) * ((W₁.2 i / 2 : ℤ) : ℝ) ≤ (W₁.2 i : ℝ) := by exact_mod_cast hdiv1
          have hr2 : (W₁.2 i : ℝ) ≤ (2 : ℝ) * ((W₁.2 i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hdiv2
          rw [hLp] at hzi
          rw [abs_le] at hzi hx1i hx2i ⊢
          constructor <;> nlinarith
        exact h₁.2 1 le_rfl hparent_in
      -- Every `W ∈ T` has `W.1 ∈ {W₀.1 - 1, W₀.1, W₀.1 + 1}`, and at each scale `k`, `W.2 i ∈ Icc (m₀ - 5) (m₀ + 5)`!
      let m_center : ℤ → Fin d → ℤ := fun k i => Int.floor ((2 : ℝ) ^ k * x i - 1 / 2)
      let boxSet : ℤ → Finset (Fin d → ℤ) := fun k =>
        Fintype.piFinset fun i : Fin d => Finset.Icc (m_center k i - 5) (m_center k i + 5)
      let bigSet : Finset (ℤ × (Fin d → ℤ)) :=
        (Finset.Icc (W₀.1 - 1) (W₀.1 + 1)).biUnion fun k =>
          (boxSet k).map ⟨fun m => (k, m), fun _ _ h => (Prod.mk.inj h).2⟩
      have hT_sub : T ⊆ bigSet := by
        intro W hW
        have hW_is : isW W := hS W (Finset.mem_filter.mp hW).1
        have hW_x : x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 := (Finset.mem_filter.mp hW).2
        have hk_hi := hscale_diff W W₀ hW_is hW₀_is hW_x hW₀_x
        have hk_lo := hscale_diff W₀ W hW₀_is hW_is hW₀_x hW_x
        simp only [bigSet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
        refine ⟨W.1, ⟨by omega, by omega⟩, W.2, ?_, rfl⟩
        simp only [boxSet, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hxi := hW_x i
        change |x i - ((W.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W.1)| ≤ (10 / 2) * (2 : ℝ) ^ (-W.1) at hxi
        have hpos : 0 < (2 : ℝ) ^ W.1 := zpow_pos (by norm_num) _
        have hinv : (2 : ℝ) ^ W.1 * (2 : ℝ) ^ (-W.1) = 1 := by
          rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
        rw [abs_le] at hxi
        have h1 : (2 : ℝ) ^ W.1 * x i - ((W.2 i : ℝ) + 1 / 2) ≤ 5 := by
          have := mul_le_mul_of_nonneg_left hxi.2 hpos.le
          rw [mul_sub, ← mul_assoc, mul_comm ((2 : ℝ) ^ W.1) ((W.2 i : ℝ) + 1 / 2), mul_assoc, hinv, mul_one] at this
          linarith
        have h2 : -5 ≤ (2 : ℝ) ^ W.1 * x i - ((W.2 i : ℝ) + 1 / 2) := by
          have := mul_le_mul_of_nonneg_left hxi.1 hpos.le
          rw [mul_sub, ← mul_assoc, mul_comm ((2 : ℝ) ^ W.1) ((W.2 i : ℝ) + 1 / 2), mul_assoc, hinv, mul_one] at this
          linarith
        have hf1 : (m_center W.1 i : ℝ) ≤ (2 : ℝ) ^ W.1 * x i - 1 / 2 := Int.floor_le _
        have hf2 : (2 : ℝ) ^ W.1 * x i - 1 / 2 < (m_center W.1 i : ℝ) + 1 := Int.lt_floor_add_one _
        have hi1 : (m_center W.1 i : ℝ) - 5 < (W.2 i : ℝ) + 1 := by linarith
        have hi2 : (W.2 i : ℝ) < (m_center W.1 i : ℝ) + 6 := by linarith
        have hz1 : m_center W.1 i - 5 < W.2 i + 1 := by exact_mod_cast hi1
        have hz2 : W.2 i < m_center W.1 i + 6 := by exact_mod_cast hi2
        omega
      have hcard_box : ∀ k : ℤ, (boxSet k).card = 11 ^ d := fun k => by
        simp only [boxSet, Fintype.card_piFinset]
        have h11 : ∀ i : Fin d, (Finset.Icc (m_center k i - 5) (m_center k i + 5)).card = 11 := fun i => by
          rw [Int.card_Icc]; omega
        simp [h11]
      calc T.card ≤ bigSet.card := Finset.card_le_card hT_sub
        _ ≤ ∑ k ∈ Finset.Icc (W₀.1 - 1) (W₀.1 + 1),
              ((boxSet k).map ⟨fun m => (k, m), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ k ∈ Finset.Icc (W₀.1 - 1) (W₀.1 + 1), 11 ^ d := by
            refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.card_map, hcard_box k]
        _ = 3 * 11 ^ d := by
            rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
            have : (W₀.1 + 1 + 1 - (W₀.1 - 1)).toNat = 3 := by omega
            rw [this]
    · change T.card ≤ 3 * 11 ^ d
      rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]; exact Nat.zero_le _
  exact ⟨isW, O_star, hOstar_meas, hOstar_vol, hcover, hW_disj, fun W hW => hW.1,
    le_trans (le_of_eq (tsum_congr fun W => by by_cases h : isW W <;> simp [h])) hW_vol_sum,
    le_trans (le_of_eq (congrArg volume (Set.iUnion_congr fun W => by by_cases h : isW W <;> simp [h]))) hW_dil10_vol,
    hoverlap⟩


/-! ### Lemma 9.2(a): Littlewood–Paley Synthesis in `L²` and `L^{p,q}` -/

private lemma lemma_LP_synthesis_L2
    (d : ℕ) {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC : 0 < C_ψ)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ B_LP : ℝ, 0 < B_LP ∧
      ∀ (K : Finset ℤ) (G : ℤ → Space d → ℂ),
        (∀ k ∈ K, Integrable (G k) volume) →
        (∀ k ∈ K, MemLp (G k) 2 volume) →
        ∫⁻ x : Space d,
            ENNReal.ofReal ‖∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * G k y‖ ^ (2 : ℝ) ≤
          ENNReal.ofReal B_LP * ∑ k ∈ K, ∫⁻ x : Space d, ENNReal.ofReal ‖G k x‖ ^ (2 : ℝ) := by
  obtain ⟨B_LP, hB_pos, hB⟩ := psiDil_sum_sq_bound hC hvan hdec
  exact ⟨B_LP, hB_pos, fun K G hG1 hG2 =>
    plancherel_finset_conv_L2_le K (psiDil ψ) G (fun k _ => psiDil_integrable ψ k) hG1 hG2 hB_pos.le (hB K)⟩

private lemma lemma_LP_synthesis
    (d : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC : 0 < C_ψ)
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ C_syn : ℝ, 0 < C_syn ∧
      ∀ (K : Finset ℤ) (G : ℤ → Space d → ℂ),
        (∀ k ∈ K, Measurable (G k)) →
        (∀ k ∈ K, ∃ M : ℝ, ∀ y : Space d, ‖G k y‖ ≤ M) →
        (eLorentzNorm (fun x : Space d => ∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * G k y) p q volume) ^ p ≤
          ENNReal.ofReal C_syn * ∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p := by
  have hp : 0 < p := by linarith
  obtain ⟨B_LP, hB_pos, hL2⟩ := lemma_LP_synthesis_L2 d hC hvan hdec
  obtain ⟨C_int, hC_int_pos, hinterp⟩ := eLorentzNorm_marcinkiewicz_interp (p := p) (u := 2) hp1 hp2 hq
  set A_ψ : ℝ := (∫ x : Space d, ‖ψ x‖) + 1
  have hA_pos : 0 < A_ψ := by
    have : 0 ≤ ∫ x : Space d, ‖ψ x‖ := integral_nonneg fun _ => norm_nonneg _
    dsimp only [A_ψ]; linarith
  have hψ_L1 : ∫⁻ x : Space d, ENNReal.ofReal ‖ψ x‖ ≤ ENNReal.ofReal A_ψ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (ψ.integrable (μ := volume)).norm
      (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [A_ψ]; linarith)
  set θ : ℝ := (1 / p - 1 / 2) / (1 - 1 / 2)
  set C_syn : ℝ := (C_int * A_ψ ^ θ * (Real.sqrt B_LP) ^ (1 - θ)) ^ p
  refine ⟨C_syn, by positivity, fun K G hG_meas hG_bdd => ?_⟩
  let μ : Measure (ℤ × Space d) := Measure.count.prod volume
  let 𝒜 : (ℤ × Space d → ℂ) → (Space d → ℂ) := fun F x =>
    ∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * F (k, y)
  have h𝒜_meas : ∀ F : ℤ × Space d → ℂ, Measurable F → Measurable (𝒜 F) := by
    intro F hF
    refine Finset.measurable_sum K fun k _ => ?_
    have hsm : StronglyMeasurable (fun p : Space d × Space d => psiDil ψ k (p.1 - p.2) * F (k, p.2)) := by
      have h1 : Continuous (fun p : Space d × Space d => psiDil ψ k (p.1 - p.2)) :=
        continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp (continuous_fst.sub continuous_snd)))
      exact h1.stronglyMeasurable.mul (hF.comp (measurable_const.prodMk measurable_snd)).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have h𝒜_sub : ∀ F₁ F₂ : ℤ × Space d → ℂ, Integrable F₁ μ → Integrable F₂ μ →
      ∀ x, ‖𝒜 (fun z => F₁ z + F₂ z) x‖ ≤ ‖𝒜 F₁ x‖ + ‖𝒜 F₂ x‖ := by
    intro F₁ F₂ h1 h2 x
    have hint_k : ∀ (F : ℤ × Space d → ℂ), Integrable F μ → ∀ k ∈ K,
        Integrable (fun y : Space d => psiDil ψ k (x - y) * F (k, y)) volume := by
      intro F hF k _
      have hFk : Integrable (fun y : Space d => F (k, y)) volume := by
        have := hF.integral_prod_left
        have hslice := hF.prod_right_ae
        have hcount : ∀ᵐ j : ℤ ∂Measure.count, Integrable (fun y : Space d => F (j, y)) volume := hslice
        rw [ae_iff] at hcount
        by_contra hnot
        have hpos : (0 : ℝ≥0∞) < Measure.count {j : ℤ | ¬ Integrable (fun y : Space d => F (j, y)) volume} := by
          refine lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) ?_
          calc (1 : ℝ≥0∞) = Measure.count ({k} : Set ℤ) := by simp
            _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr hnot)
        exact hpos.ne' hcount
      obtain ⟨Mψ, hMψ⟩ := ψ.decay' 0 0
      have hψ_bdd : ∀ z : Space d, ‖psiDil ψ k z‖ ≤ ((2 : ℝ) ^ k) ^ d * max Mψ 0 := fun z => by
        simp only [psiDil, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le d)]
        have h0 := hMψ (((2 : ℝ) ^ k) • z); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
        exact mul_le_mul_of_nonneg_left (h0.trans (le_max_left _ _)) (by positivity)
      have hcont : Continuous (fun y : Space d => psiDil ψ k (x - y)) :=
        continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp (continuous_const.sub continuous_id)))
      refine (hFk.norm.const_mul (((2 : ℝ) ^ k) ^ d * max Mψ 0)).mono'
        (hcont.aestronglyMeasurable.mul hFk.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hψ_bdd (x - y)) (norm_nonneg _)
    have heq : 𝒜 (fun z => F₁ z + F₂ z) x = 𝒜 F₁ x + 𝒜 F₂ x := by
      simp only [𝒜, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp_rw [mul_add]
      exact integral_add (hint_k F₁ h1 k hk) (hint_k F₂ h2 k hk)
    rw [heq]; exact norm_add_le _ _
  have h𝒜_1 : ∀ F : ℤ × Space d → ℂ, Measurable F → Integrable F μ → (∃ M : ℝ, ∀ z, ‖F z‖ ≤ M) →
      (∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖) ≤ ENNReal.ofReal A_ψ * ∫⁻ z, ENNReal.ofReal ‖F z‖ ∂μ := by
    intro F hF _ _
    have hpt : ∀ x : Space d, ENNReal.ofReal ‖𝒜 F x‖ ≤
        ∑ k ∈ K, ∫⁻ y : Space d, ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖ := fun x => by
      calc ENNReal.ofReal ‖∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * F (k, y)‖
          ≤ ENNReal.ofReal (∑ k ∈ K, ‖∫ y : Space d, psiDil ψ k (x - y) * F (k, y)‖) :=
            ENNReal.ofReal_le_ofReal (norm_sum_le K _)
        _ = ∑ k ∈ K, ENNReal.ofReal ‖∫ y : Space d, psiDil ψ k (x - y) * F (k, y)‖ :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
        _ ≤ ∑ k ∈ K, ∫⁻ y : Space d, ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
            rw [eNorm_mul, ← eNorm_norm (psiDil ψ k (x - y)), ← eNorm_norm (F (k, y)),
              Real.eNorm_eq_ofReal (norm_nonneg _), Real.eNorm_eq_ofReal (norm_nonneg _)]
    have hsum_lint : ∀ (s : Finset ℤ) (g : ℤ → Space d → ℝ≥0∞), (∀ k ∈ s, Measurable (g k)) →
        ∫⁻ x : Space d, ∑ k ∈ s, g k x = ∑ k ∈ s, ∫⁻ x : Space d, g k x := by
      intro s g hg; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
          ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]
    have hmeas_k : ∀ k : ℤ, Measurable (fun x : Space d =>
        ∫⁻ y : Space d, ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖) := fun k => by
      have hm : Measurable (Function.uncurry fun x y : Space d =>
          ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖) :=
        (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp
            (continuous_fst.sub continuous_snd)))).norm.measurable)).mul
          (ENNReal.continuous_ofReal.measurable.comp (hF.comp (measurable_const.prodMk measurable_snd)).norm)
      exact hm.lintegral_prod_right'
    calc ∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖
        ≤ ∫⁻ x : Space d, ∑ k ∈ K, ∫⁻ y : Space d, ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖ :=
          lintegral_mono hpt
      _ = ∑ k ∈ K, ∫⁻ x : Space d, ∫⁻ y : Space d, ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖ :=
          hsum_lint K _ fun k _ => hmeas_k k
      _ = ∑ k ∈ K, (∫⁻ z : Space d, ENNReal.ofReal ‖ψ z‖) * ∫⁻ y : Space d, ENNReal.ofReal ‖F (k, y)‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hm : Measurable (Function.uncurry fun x y : Space d =>
              ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖) :=
            (ENNReal.continuous_ofReal.measurable.comp
              ((continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp
                (continuous_fst.sub continuous_snd)))).norm.measurable)).mul
              (ENNReal.continuous_ofReal.measurable.comp (hF.comp (measurable_const.prodMk measurable_snd)).norm)
          rw [lintegral_lintegral_swap hm.aemeasurable]
          have hinner : ∀ y : Space d,
              ∫⁻ x : Space d, ENNReal.ofReal ‖psiDil ψ k (x - y)‖ * ENNReal.ofReal ‖F (k, y)‖ =
                (∫⁻ z : Space d, ENNReal.ofReal ‖ψ z‖) * ENNReal.ofReal ‖F (k, y)‖ := fun y => by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              MeasureTheory.lintegral_sub_right_eq_self (fun z => ENNReal.ofReal ‖psiDil ψ k z‖) y,
              lintegral_norm_psiDil]
          simp_rw [hinner]
          rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hψ_L1)]
      _ = (∫⁻ z : Space d, ENNReal.ofReal ‖ψ z‖) * ∑ k ∈ K, ∫⁻ y : Space d, ENNReal.ofReal ‖F (k, y)‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal A_ψ * ∫⁻ z, ENNReal.ofReal ‖F z‖ ∂μ := by
          refine mul_le_mul hψ_L1 ?_ zero_le zero_le
          have hprod : ∫⁻ z, ENNReal.ofReal ‖F z‖ ∂μ = ∑' k : ℤ, ∫⁻ y : Space d, ENNReal.ofReal ‖F (k, y)‖ := by
            have hm : Measurable (fun z : ℤ × Space d => ENNReal.ofReal ‖F z‖) :=
              ENNReal.continuous_ofReal.measurable.comp hF.norm
            rw [show μ = Measure.count.prod volume from rfl, lintegral_prod _ hm.aemeasurable, lintegral_count]
          rw [hprod]
          exact ENNReal.sum_le_tsum K
  have h𝒜_2 : ∀ F : ℤ × Space d → ℂ, Measurable F → Integrable F μ → (∃ M : ℝ, ∀ z, ‖F z‖ ≤ M) →
      (∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖ ^ (2 : ℝ)) ≤
        ENNReal.ofReal ((Real.sqrt B_LP) ^ (2 : ℝ)) * ∫⁻ z, ENNReal.ofReal ‖F z‖ ^ (2 : ℝ) ∂μ := by
    intro F hF hF_int ⟨M, hM⟩
    have hFk_int : ∀ k ∈ K, Integrable (fun y : Space d => F (k, y)) volume := by
      intro k _
      have hcount := hF_int.prod_right_ae
      rw [ae_iff] at hcount
      by_contra hnot
      have hpos : (0 : ℝ≥0∞) < Measure.count {j : ℤ | ¬ Integrable (fun y : Space d => F (j, y)) volume} := by
        refine lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < 1) ?_
        calc (1 : ℝ≥0∞) = Measure.count ({k} : Set ℤ) := by simp
          _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr hnot)
      exact hpos.ne' hcount
    have hFk_L2 : ∀ k ∈ K, MemLp (fun y : Space d => F (k, y)) 2 volume := by
      intro k hk
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) (hFk_int k hk).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      have hle : ∫⁻ y : Space d, ‖F (k, y)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (max M 0) * ∫⁻ y : Space d, ‖F (k, y)‖ₑ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y => ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (le_max_right _ _),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((hM (k, y)).trans (le_max_left _ _)) (norm_nonneg _))
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFk_int k hk).2)
    have hsqB : (Real.sqrt B_LP) ^ (2 : ℝ) = B_LP := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hB_pos.le]
    rw [hsqB]
    refine (hL2 K (fun k y => F (k, y)) hFk_int hFk_L2).trans ?_
    refine mul_le_mul le_rfl ?_ zero_le zero_le
    have hprod : ∫⁻ z, ENNReal.ofReal ‖F z‖ ^ (2 : ℝ) ∂μ =
        ∑' k : ℤ, ∫⁻ y : Space d, ENNReal.ofReal ‖F (k, y)‖ ^ (2 : ℝ) := by
      have hm : Measurable (fun z : ℤ × Space d => ENNReal.ofReal ‖F z‖ ^ (2 : ℝ)) :=
        (ENNReal.continuous_ofReal.measurable.comp hF.norm).pow_const 2
      rw [show μ = Measure.count.prod volume from rfl, lintegral_prod _ hm.aemeasurable, lintegral_count]
    rw [hprod]
    exact ENNReal.sum_le_tsum K
  -- Truncate `G k` to `closedBall 0 N` and pass `N → ∞` via Fatou!
  classical
  let F_N : ℕ → ℤ × Space d → ℂ := fun N z =>
    if z.1 ∈ K ∧ z.2 ∈ Metric.closedBall (0 : Space d) (N : ℝ) then G z.1 z.2 else 0
  have hFN_bound : ∀ N : ℕ,
      eLorentzNorm (𝒜 (F_N N)) p q volume ≤
        (ENNReal.ofReal C_syn * ∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p) ^ (1 / p) := by
    intro N
    have hFN_meas : Measurable (F_N N) := by
      have heq : F_N N = fun z => ∑ k ∈ K,
          ({w : ℤ × Space d | w.1 = k ∧ w.2 ∈ Metric.closedBall (0 : Space d) (N : ℝ)}).indicator
            (fun w => G k w.2) z := by
        ext ⟨k, y⟩
        by_cases hmem : k ∈ K ∧ y ∈ Metric.closedBall (0 : Space d) (N : ℝ)
        · simp only [F_N, hmem, and_self, ite_true]
          symm
          rw [Finset.sum_eq_single k]
          · exact Set.indicator_of_mem (show (k, y) ∈ {w : ℤ × Space d | w.1 = k ∧ w.2 ∈ Metric.closedBall (0 : Space d) (N : ℝ)} from ⟨rfl, hmem.2⟩) _
          · intro j _ hj
            exact Set.indicator_of_notMem (show (k, y) ∉ {w : ℤ × Space d | w.1 = j ∧ w.2 ∈ Metric.closedBall (0 : Space d) (N : ℝ)} from fun h => hj h.1.symm) _
          · intro hnot; exact absurd hmem.1 hnot
        · simp only [F_N, hmem, ite_false]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          by_cases hjk : k = j
          · subst hjk; have hny : y ∉ Metric.closedBall (0 : Space d) (N : ℝ) := fun hy => hmem ⟨hj, hy⟩
            exact Set.indicator_of_notMem (show (k, y) ∉ {w : ℤ × Space d | w.1 = k ∧ w.2 ∈ Metric.closedBall (0 : Space d) (N : ℝ)} from fun h => hny h.2) _
          · exact Set.indicator_of_notMem (show (k, y) ∉ {w : ℤ × Space d | w.1 = j ∧ w.2 ∈ Metric.closedBall (0 : Space d) (N : ℝ)} from fun h => hjk h.1) _
      rw [heq]
      refine Finset.measurable_sum K fun k hk => ?_
      refine (hG_meas k hk |>.comp measurable_snd).indicator ?_
      exact (MeasurableSet.preimage (measurableSet_singleton k) measurable_fst).inter
        (MeasurableSet.preimage Metric.isClosed_closedBall.measurableSet measurable_snd)
    -- Bound on `F_N N`
    have hFN_bdd : ∃ M : ℝ, ∀ z, ‖F_N N z‖ ≤ M := by
      classical
      let M_k : ℤ → ℝ := fun k => if hk : k ∈ K then max (Classical.choose (hG_bdd k hk)) 0 else 0
      have hMk_nn : ∀ j : ℤ, 0 ≤ M_k j := fun j => by
        dsimp only [M_k]; split_ifs
        · exact le_max_right _ _
        · exact le_rfl
      refine ⟨∑ k ∈ K, M_k k, fun ⟨k, y⟩ => ?_⟩
      simp only [F_N]
      split_ifs with hmem
      · have hle : ‖G k y‖ ≤ M_k k := by
          simp only [M_k, dif_pos hmem.1]
          exact (Classical.choose_spec (hG_bdd k hmem.1) y).trans (le_max_left _ _)
        exact hle.trans (Finset.single_le_sum (fun j _ => hMk_nn j) hmem.1)
      · rw [norm_zero]; exact Finset.sum_nonneg fun j _ => hMk_nn j
    have hFN_int : Integrable (F_N N) μ := by
      obtain ⟨M, hM⟩ := hFN_bdd
      refine ⟨hFN_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hFN_meas.aemeasurable.eNorm, lintegral_count]
      have hzero : ∀ k : ℤ, k ∉ K → ∫⁻ y : Space d, ‖F_N N (k, y)‖ₑ = 0 := fun k hk => by
        have : ∀ y, F_N N (k, y) = 0 := fun y => by simp [F_N, hk]
        simp [this]
      rw [tsum_eq_sum hzero]
      refine ENNReal.sum_lt_top.mpr fun k _ => ?_
      have hle : ∫⁻ y : Space d, ‖F_N N (k, y)‖ₑ ≤ ENNReal.ofReal (max M 0) * volume (Metric.closedBall (0 : Space d) (N : ℝ)) := by
        rw [← setLIntegral_const, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Metric.closedBall (0 : Space d) (N : ℝ)
        · rw [Set.indicator_of_mem hy, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((hM (k, y)).trans (le_max_left _ _))
        · rw [Set.indicator_of_notMem hy]
          have h0 : F_N N (k, y) = 0 := if_neg (fun h => hy h.2)
          rw [h0, eNorm_zero]
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0 : Space d) (N : ℝ)).measure_lt_top)
    have hint_N := hinterp hA_pos (Real.sqrt_pos.mpr hB_pos) 𝒜 h𝒜_meas h𝒜_sub h𝒜_1 h𝒜_2 hFN_meas hFN_int hFN_bdd
    have hdist_N : ∀ t : ℝ, 0 < t →
        μ {z : ℤ × Space d | t < ‖F_N N z‖} ≤
          ∑' k : ℤ, (if k ∈ K then volume else (0 : Measure (Space d))) {y : Space d | t < ‖G k y‖} := by
      intro t ht
      have hset : MeasurableSet {z : ℤ × Space d | t < ‖F_N N z‖} :=
        measurableSet_lt measurable_const hFN_meas.norm
      rw [Measure.prod_apply hset, lintegral_count]
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : k ∈ K
      · simp only [hk, ite_true]
        refine measure_mono fun y hy => ?_
        simp only [Set.mem_preimage, Set.mem_setOf_eq, F_N, hk, true_and] at hy ⊢
        by_cases hball : y ∈ Metric.closedBall (0 : Space d) (N : ℝ)
        · simpa [hball] using hy
        · simp [hball] at hy; linarith
      · simp only [hk, ite_false, Measure.coe_zero, Pi.zero_apply]
        have hemp : Prod.mk k ⁻¹' {z : ℤ × Space d | t < ‖F_N N z‖} = ∅ := by
          ext y; simp [F_N, hk, not_lt.mpr ht.le]
        rw [hemp, measure_empty]
    have hFN_lor : (eLorentzNorm (F_N N) p q μ) ^ p ≤ ∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p := by
      have h1 := eLorentzNorm_rpow_le_tsum_of_dist_le hp hq (F_N N) μ G
        (fun k => if k ∈ K then volume else 0) hdist_N
      refine h1.trans_eq ?_
      rw [tsum_eq_sum (s := K)]
      · refine Finset.sum_congr rfl fun k hk => by simp [hk]
      · intro k hk
        have h0 : eLorentzNorm (G k) p q (0 : Measure (Space d)) = 0 :=
          eLorentzNorm_eq_zero_of_meas_eq_zero (fun _ _ => rfl)
        simp [hk, h0, ENNReal.zero_rpow_of_pos hp]
    calc eLorentzNorm (𝒜 (F_N N)) p q volume
        ≤ ENNReal.ofReal (C_int * A_ψ ^ θ * (Real.sqrt B_LP) ^ (1 - θ)) * eLorentzNorm (F_N N) p q μ := hint_N
      _ = (ENNReal.ofReal C_syn) ^ (1 / p) * ((eLorentzNorm (F_N N) p q μ) ^ p) ^ (1 / p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
          congr 2
          dsimp only [C_syn]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (ENNReal.ofReal C_syn) ^ (1 / p) * (∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p) ^ (1 / p) :=
          mul_le_mul le_rfl (ENNReal.rpow_le_rpow hFN_lor (by positivity)) zero_le zero_le
      _ = (ENNReal.ofReal C_syn * ∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p) ^ (1 / p) :=
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm
  -- Pointwise convergence `𝒜 (F_N N) x → ∑ k ∈ K, ∫ y, psiDil ψ k (x - y) * G k y` (eventually constant!)
  have hlim : ∀ x : Space d,
      Tendsto (fun N => 𝒜 (F_N N) x) atTop (𝓝 (∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * G k y)) := by
    intro x
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖x‖ + ∑ k ∈ K, (2 : ℝ) ^ (-k))
    have hev : ∀ N ≥ N₀, 𝒜 (F_N N) x = ∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * G k y := by
      intro N hN
      refine Finset.sum_congr rfl fun k hk => ?_
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hsupp_y : x - y ∈ Metric.closedBall (0 : Space d) ((2 : ℝ) ^ (-k))
      · have hny : ‖y‖ ≤ (N : ℝ) := by
          have h1 : ‖x - y‖ ≤ (2 : ℝ) ^ (-k) := by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp_y
          have h2 : (2 : ℝ) ^ (-k) ≤ ∑ j ∈ K, (2 : ℝ) ^ (-j) :=
            Finset.single_le_sum (f := fun j : ℤ => (2 : ℝ) ^ (-j)) (fun j _ => zpow_nonneg (by norm_num) _) hk
          have h3 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
            calc ‖y‖ = ‖x - (x - y)‖ := congrArg norm (by abel)
              _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          have h4 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hball : y ∈ Metric.closedBall (0 : Space d) (N : ℝ) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hny
        dsimp only [F_N]; rw [if_pos ⟨hk, hball⟩]
      · have hψ0 : psiDil ψ k (x - y) = 0 := by
          by_contra hne
          exact hsupp_y (tsupport_psiDil_subset hsupp k (subset_closure hne))
        simp [hψ0]
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN => (hev N hN).symm⟩)
  have hfatou := eLorentzNorm_le_of_tendsto_ae hp q (Eventually.of_forall hlim) hFN_bound
  calc (eLorentzNorm (fun x : Space d => ∑ k ∈ K, ∫ y : Space d, psiDil ψ k (x - y) * G k y) p q volume) ^ p
      ≤ ((ENNReal.ofReal C_syn * ∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hfatou hp.le
    _ = ENNReal.ofReal C_syn * ∑ k ∈ K, (eLorentzNorm (G k) p q volume) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]



/-! ### Lemma 9.1: Off-Cube `L^{-δ_p}` Decay from `ContinuousSphProp` + `SigmaExpansionProp` -/

private lemma isFiniteMeasure_sphereMeasure (d : ℕ) (r : ℝ) :
    IsFiniteMeasure (sphereMeasure d r) := by
  refine ⟨?_⟩
  unfold sphereMeasure
  have hm : Measurable (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d)) :=
    (continuous_const_smul r).measurable.comp continuous_subtypeVal.measurable
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma sphereMeasure_univ_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < (volume : Measure (Space d)).toSphere univ := by
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hball : volume (Metric.closedBall (0 : Space d) 1) = 0 := by
    have h1 : volume (Metric.closedBall (0 : Space d) 1) =
        ∫⁻ z : Space d, (Metric.closedBall (0 : Space d) 1).indicator (fun _ => (1 : ℝ≥0∞)) z := by
      rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, one_mul]
    rw [h1, polar_lintegral_eq hd (measurable_const.indicator Metric.isClosed_closedBall.measurableSet)]
    have hzero : (volume : Measure (Space d)).toSphere = 0 := Measure.measure_univ_eq_zero.mp h0
    rw [hzero, lintegral_zero_measure]
  exact (Metric.measure_ball_pos volume (0 : Space d) zero_lt_one).ne'
    (measure_mono_null Metric.ball_subset_closedBall hball)

private lemma sphereMeasure_integral_eq {d : ℕ} {r : ℝ} (hr : 0 < r) (f : Space d → ℂ) :
    ∫ z : Space d, f z ∂(sphereMeasure d r) =
      ((r ^ (d - 1) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Space d) 1, f (r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere := by
  unfold sphereMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le _), Complex.real_smul]
  congr 1
  have hemb : MeasurableEmbedding (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d)) :=
    ((Homeomorph.smul (Units.mk0 r hr.ne')).measurableEmbedding).comp
      (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet)
  exact hemb.integral_map f

private lemma fourierTransform_psi_conv_sphereMeasure {d : ℕ} (hd : 3 ≤ d)
    (ψ : SchwartzMap (Space d) ℂ) {r : ℝ} (hr : 0 < r) (ξ : Space d) :
    fourierTransform (fun x : Space d => ∫ z : Space d, ψ (x - z) ∂(sphereMeasure d r)) ξ =
      (∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)) *
        fourierTransform (fun x => ψ x) ξ := by
  haveI : IsFiniteMeasure (sphereMeasure d r) := isFiniteMeasure_sphereMeasure d r
  have hmeas : AEStronglyMeasurable
      (fun p : Space d × Space d => ψ (p.1 - p.2) * ePhase (-inner ℝ p.1 ξ))
      (volume.prod (sphereMeasure d r)) :=
    (ψ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      (continuous_ePhase.comp (continuous_fst.inner continuous_const).neg).aestronglyMeasurable
  have hint : Integrable
      (fun p : Space d × Space d => ψ (p.1 - p.2) * ePhase (-inner ℝ p.1 ξ))
      (volume.prod (sphereMeasure d r)) := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
    have hinner : ∀ z : Space d, ∫⁻ x : Space d, ‖ψ (x - z) * ePhase (-inner ℝ x ξ)‖ₑ =
        ∫⁻ w : Space d, ‖ψ w‖ₑ := fun z => by
      have heq : (fun x : Space d => ‖ψ (x - z) * ePhase (-inner ℝ x ξ)‖ₑ) = fun x => ‖ψ (x - z)‖ₑ := by
        ext x; rw [eNorm_mul, ← eNorm_norm (ePhase _), norm_ePhase,
          Real.eNorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, mul_one]
      rw [heq, MeasureTheory.lintegral_sub_right_eq_self (fun w => ‖ψ w‖ₑ) z]
    simp_rw [hinner]; rw [lintegral_const]
    exact ENNReal.mul_lt_top (ψ.integrable (μ := volume)).2 (measure_lt_top _ _)
  unfold fourierTransform
  calc ∫ x : Space d, (∫ z : Space d, ψ (x - z) ∂(sphereMeasure d r)) * ePhase (-inner ℝ x ξ)
      = ∫ x : Space d, ∫ z : Space d, ψ (x - z) * ePhase (-inner ℝ x ξ) ∂(sphereMeasure d r) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only; rw [← integral_mul_const]
    _ = ∫ z : Space d, (∫ x : Space d, ψ (x - z) * ePhase (-inner ℝ x ξ)) ∂(sphereMeasure d r) :=
        MeasureTheory.integral_integral_swap hint
    _ = ∫ z : Space d, (ePhase (-inner ℝ z ξ) * ∫ w : Space d, ψ w * ePhase (-inner ℝ w ξ)) ∂(sphereMeasure d r) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        have h1 : (fun x : Space d => ψ (x - z) * ePhase (-inner ℝ x ξ)) =
            fun x => ePhase (-inner ℝ z ξ) * (ψ (x - z) * ePhase (-inner ℝ (x - z) ξ)) := by
          ext x
          have hph : ePhase (-inner ℝ x ξ) = ePhase (-inner ℝ z ξ) * ePhase (-inner ℝ (x - z) ξ) := by
            rw [← ePhase_add, inner_sub_left]; congr 1; ring
          rw [hph]; ring
        rw [h1, integral_const_mul]
        congr 1
        exact MeasureTheory.integral_sub_right_eq_self (fun w : Space d => ψ w * ePhase (-inner ℝ w ξ)) z
    _ = (∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)) *
          ∫ w : Space d, ψ w * ePhase (-inner ℝ w ξ) := by
        rw [integral_mul_const]

private lemma sphereMeasure_fourier_psi_bound
    (d : ℕ) (hd : 3 ≤ d) (hSig : SigmaExpansionProp d)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC_ψ : 0 < C_ψ)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ C_sr : ℝ, 0 < C_sr ∧
      ∀ (r : ℝ), 0 < r → ∀ (ξ : Space d),
        ‖fourierTransform (fun x : Space d => ∫ z : Space d, ψ (x - z) ∂(sphereMeasure d r)) ξ‖ ≤
          C_sr * r ^ sDecay d := by
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  obtain ⟨b_pos, b_neg, _, _, hsig_eq, hsig_bdd, _⟩ := hSig
  obtain ⟨C_sig0, hC_sig0, hsig0⟩ := hsig_bdd 0
  refine ⟨2 * C_sig0 * C_ψ, by positivity, fun r hr ξ => ?_⟩
  rw [fourierTransform_psi_conv_sphereMeasure hd ψ hr ξ, norm_mul]
  by_cases hξ : ξ = 0
  · subst hξ
    have hψ0 : fourierTransform (fun x => ψ x) 0 = 0 := by
      have := hvan 0; simp only [norm_zero, zero_pow (by omega : d + 2 ≠ 0), mul_zero] at this
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    rw [hψ0, norm_zero, mul_zero]; positivity
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hsig_norm : ‖∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ ≤
        (2 * C_sig0) * (r / ‖ξ‖) ^ sDecay d := by
      rw [hsig_eq r hr ξ hξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hr.le (norm_nonneg ξ)) _)]
      have hvr : 0 < r * ‖ξ‖ := mul_pos hr hξpos
      have hbp := (hsig0 (r * ‖ξ‖) hvr).1
      have hbn := (hsig0 (r * ‖ξ‖) hvr).2
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hbp hbn
      have htri : ‖ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)‖ ≤ 2 * C_sig0 := by
        calc ‖ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)‖
            ≤ ‖ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖)‖ + ‖ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)‖ := norm_add_le _ _
          _ = ‖b_pos (r * ‖ξ‖)‖ + ‖b_neg (r * ‖ξ‖)‖ := by simp [norm_ePhase]
          _ ≤ C_sig0 + C_sig0 := add_le_add hbp hbn
          _ = 2 * C_sig0 := by ring
      calc (r / ‖ξ‖) ^ sDecay d * ‖ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)‖
          ≤ (r / ‖ξ‖) ^ sDecay d * (2 * C_sig0) :=
            mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (div_nonneg hr.le (norm_nonneg ξ)) _)
        _ = 2 * C_sig0 * (r / ‖ξ‖) ^ sDecay d := mul_comm _ _
    have hs_lt : sDecay d ≤ ((d + 2 : ℕ) : ℝ) := by
      unfold sDecay; have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      push_cast; linarith
    have hψ_s : ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ sDecay d := by
      by_cases h1 : ‖ξ‖ ≤ 1
      · have hpow : ‖ξ‖ ^ (d + 2) ≤ ‖ξ‖ ^ sDecay d := by
          rw [← Real.rpow_natCast ‖ξ‖ (d + 2)]
          exact Real.rpow_le_rpow_of_exponent_ge hξpos h1 hs_lt
        exact (hvan ξ).trans (mul_le_mul_of_nonneg_left hpow hC_ψ.le)
      · push Not at h1
        have hdec1 : (1 + ‖ξ‖) ^ (-(d + 2 : ℝ)) ≤ 1 := by
          have h1le : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith
          have hneg : -(d + 2 : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
          have := Real.rpow_le_rpow_of_nonpos zero_lt_one h1le hneg
          rwa [Real.one_rpow] at this
        have hge1 : (1 : ℝ) ≤ ‖ξ‖ ^ sDecay d := Real.one_le_rpow h1.le hs_pos.le
        exact (hdec ξ).trans ((mul_le_mul_of_nonneg_left hdec1 hC_ψ.le).trans
          (by rw [mul_one]; exact le_mul_of_one_le_right hC_ψ.le hge1))
    calc ‖∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ * ‖fourierTransform (fun x => ψ x) ξ‖
        ≤ ((2 * C_sig0) * (r / ‖ξ‖) ^ sDecay d) * (C_ψ * ‖ξ‖ ^ sDecay d) :=
          mul_le_mul hsig_norm hψ_s (norm_nonneg _) (by positivity)
      _ = (2 * C_sig0 * C_ψ) * r ^ sDecay d := by
          rw [Real.div_rpow hr.le hξpos.le]
          have hne : ‖ξ‖ ^ sDecay d ≠ 0 := (Real.rpow_pos_of_pos hξpos _).ne'
          field_simp [hne]

/-- Single-cube `L¹` bound in Lemma 9.1: for `1 ≤ L ≤ r` and `u` supported in `dyadicCubeL d L m`
with `‖u‖_{L²}² ≤ L^d`, `‖ψ * σ_r * u‖_{L¹} ≤ A_0 * L^{-s} * L^d * r^{d-1}`. -/
private lemma off_cube_single_L1_bound
    (d : ℕ) (hd : 3 ≤ d)
    {ψ : SchwartzMap (Space d) ℂ}
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1)
    {C_sr : ℝ} (hC_sr : 0 < C_sr)
    (hmult_sr : ∀ (r : ℝ), 0 < r → ∀ (ξ : Space d),
      ‖fourierTransform (fun x : Space d => ∫ z : Space d, ψ (x - z) ∂(sphereMeasure d r)) ξ‖ ≤
        C_sr * r ^ sDecay d) :
    ∃ A_0 : ℝ, 0 < A_0 ∧
      ∀ (L r : ℝ), 1 ≤ L → L ≤ r → ∀ (m : Fin d → ℤ) (u : Space d → ℂ),
        Measurable u → (∃ Mu : ℝ, ∀ y, ‖u y‖ ≤ Mu) →
        (∀ y, y ∉ dyadicCubeL d L m → u y = 0) →
        (∫⁻ y : Space d, ENNReal.ofReal ‖u y‖ ^ (2 : ℝ) ≤ ENNReal.ofReal (L ^ d)) →
        ∫⁻ x : Space d, ENNReal.ofReal ‖∫ y : Space d,
            (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u y‖ ≤
          ENNReal.ofReal (A_0 * L ^ (-sDecay d) * (L ^ d * r ^ (d - 1))) := by
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere univ
  have hω_pos : 0 < ω_sph := sphereMeasure_univ_pos d hd
  have hω_fin : ω_sph < ⊤ := measure_lt_top _ _
  set ωR : ℝ := ω_sph.toReal
  have hωR_pos : 0 < ωR := ENNReal.toReal_pos hω_pos.ne' hω_fin.ne
  set C_sh : ℝ := ωR * (2 * (1 + Real.sqrt (d : ℝ))) * (2 + Real.sqrt (d : ℝ)) ^ (d - 1)
  have hC_sh_pos : 0 < C_sh := by positivity
  set A_0 : ℝ := Real.sqrt C_sh * C_sr + 1
  refine ⟨A_0, by positivity, fun L r hL hrL m u hu_meas ⟨Mu, hMu⟩ hu_supp hu_L2 => ?_⟩
  have hL_pos : 0 < L := by linarith
  have hr : 0 < r := lt_of_lt_of_le hL_pos hrL
  haveI : IsFiniteMeasure (sphereMeasure d r) := isFiniteMeasure_sphereMeasure d r
  let Φ_r : Space d → ℂ := fun w => ∫ z : Space d, ψ (w - z) ∂(sphereMeasure d r)
  let K : Space d → ℂ := fun x => ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u y
  have hK_eq : K = fun x => ∫ y : Space d, Φ_r (x - y) * u y := by
    ext x; rfl
  have hΦ_int : Integrable Φ_r volume := by
    have hmeas : AEStronglyMeasurable (fun p : Space d × Space d => ψ (p.1 - p.2))
        (volume.prod (sphereMeasure d r)) :=
      (ψ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hprod : Integrable (fun p : Space d × Space d => ψ (p.1 - p.2))
        (volume.prod (sphereMeasure d r)) := by
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm]
      have h1 : ∀ z : Space d, ∫⁻ x : Space d, ‖ψ (x - z)‖ₑ = ∫⁻ w : Space d, ‖ψ w‖ₑ := fun z =>
        MeasureTheory.lintegral_sub_right_eq_self (fun w => ‖ψ w‖ₑ) z
      simp_rw [h1]; rw [lintegral_const]
      exact ENNReal.mul_lt_top (ψ.integrable (μ := volume)).2 (measure_lt_top _ _)
    exact hprod.integral_prod_left
  have hu_int : Integrable u volume := by
    have hvol_lt : volume (dyadicCubeL d L m) < ⊤ := by
      rw [volume_dyadicCubeL d hL_pos]; exact ENNReal.ofReal_lt_top
    refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d L m)).mpr
      (integrableOn_const (hs := hvol_lt.ne) (C := max Mu 0))).mono' hu_meas.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ dyadicCubeL d L m
    · rw [Set.indicator_of_mem hy]; exact (hMu y).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy, hu_supp y hy, norm_zero]
  have hu_memLp2 : MemLp u 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hu_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have heq : ∫⁻ y : Space d, ‖u y‖ₑ ^ (2 : ℝ) = ∫⁻ y : Space d, ENNReal.ofReal ‖u y‖ ^ (2 : ℝ) :=
      lintegral_congr fun y => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [heq]; exact lt_of_le_of_lt hu_L2 ENNReal.ofReal_lt_top
  -- `L²` bound via Plancherel
  have hK_L2 : ∫⁻ x : Space d, ENNReal.ofReal ‖K x‖ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((C_sr * r ^ sDecay d) ^ 2 * L ^ d) := by
    have hpl := plancherel_finset_conv_L2_le ({()} : Finset Unit) (fun _ => Φ_r) (fun _ => u)
      (fun _ _ => hΦ_int) (fun _ _ => hu_int) (fun _ _ => hu_memLp2) (sq_nonneg _)
      (fun ξ => by
        simp only [Finset.sum_singleton]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmult_sr r hr ξ) 2)
    simp only [Finset.sum_singleton] at hpl
    rw [hK_eq]
    refine hpl.trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul le_rfl hu_L2 zero_le zero_le
  -- Shell support around `c_m`
  let c_m : Space d := cubeCenterL d L m
  let Shell : Set (Space d) :=
    {x : Space d | r - (1 + Real.sqrt (d : ℝ)) * L ≤ ‖x - c_m‖ ∧
                   ‖x - c_m‖ ≤ r + (1 + Real.sqrt (d : ℝ)) * L}
  have hShell_meas : MeasurableSet Shell :=
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
      (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const)
  have hK_zero : ∀ x : Space d, x ∉ Shell → K x = 0 := by
    intro x hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ dyadicCubeL d L m
    · have hdist_y : ‖y - c_m‖ ≤ Real.sqrt (d : ℝ) * L / 2 := dist_cubeCenterL_le d hL_pos m hy
      have hzero_z : ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r) = 0 := by
        rw [sphereMeasure_integral_eq hr]
        have hzero_u : ∫ u_s : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u_s : Space d))
            ∂(volume : Measure (Space d)).toSphere = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun u_s => ?_)
          by_contra hne
          have hmem := hsupp (subset_closure hne)
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem
          have hzu : ‖r • (u_s : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u_s.2, mul_one]
          have htri1 : ‖x - c_m‖ ≤ r + (1 + Real.sqrt (d : ℝ)) * L := by
            have hdecomp : x - c_m = ((x - y - r • (u_s : Space d)) + (y - c_m)) + r • (u_s : Space d) := by abel
            have h1 : ‖x - c_m‖ ≤ ‖x - y - r • (u_s : Space d)‖ + ‖y - c_m‖ + ‖r • (u_s : Space d)‖ := by
              rw [hdecomp]
              exact (norm_add_le ((x - y - r • (u_s : Space d)) + (y - c_m)) (r • (u_s : Space d))).trans
                (add_le_add (norm_add_le (x - y - r • (u_s : Space d)) (y - c_m)) le_rfl)
            rw [hzu] at h1; nlinarith [Real.sqrt_nonneg (d : ℝ), hL, hdist_y, hmem]
          have htri2 : r - (1 + Real.sqrt (d : ℝ)) * L ≤ ‖x - c_m‖ := by
            have hdecomp : r • (u_s : Space d) = ((x - c_m) - (x - y - r • (u_s : Space d))) - (y - c_m) := by abel
            have h1 : ‖r • (u_s : Space d)‖ ≤ ‖x - c_m‖ + ‖x - y - r • (u_s : Space d)‖ + ‖y - c_m‖ := by
              conv_lhs => rw [hdecomp]
              exact (norm_sub_le ((x - c_m) - (x - y - r • (u_s : Space d))) (y - c_m)).trans
                (add_le_add (norm_sub_le (x - c_m) (x - y - r • (u_s : Space d))) le_rfl)
            rw [hzu] at h1; nlinarith [Real.sqrt_nonneg (d : ℝ), hL, hdist_y, hmem]
          exact hx ⟨htri2, htri1⟩
        rw [hzero_u, mul_zero]
      rw [hzero_z, zero_mul]; rfl
    · rw [hu_supp y hy, mul_zero]; rfl
  -- Shell volume bound via `polar_lintegral_eq`
  have hShell_vol : volume Shell ≤ ENNReal.ofReal (C_sh * L * r ^ (d - 1)) := by
    let Shell0 : Set (Space d) :=
      {w : Space d | r - (1 + Real.sqrt (d : ℝ)) * L ≤ ‖w‖ ∧ ‖w‖ ≤ r + (1 + Real.sqrt (d : ℝ)) * L}
    have hShell0_meas : MeasurableSet Shell0 :=
      (measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have htrans : volume Shell = volume Shell0 := by
      have hpre : Shell = (fun x => x + (-c_m)) ⁻¹' Shell0 := by ext x; simp [Shell, Shell0, sub_eq_add_neg]
      rw [hpre, measure_preimage_add_right volume (-c_m)]
    rw [htrans]
    have hvol_ind : volume Shell0 = ∫⁻ w : Space d, Shell0.indicator (fun _ => (1 : ℝ≥0∞)) w := by
      rw [lintegral_indicator hShell0_meas, setLIntegral_const, one_mul]
    rw [hvol_ind, polar_lintegral_eq hd (measurable_const.indicator hShell0_meas)]
    set a_lo : ℝ := max 0 (r - (1 + Real.sqrt (d : ℝ)) * L)
    set a_hi : ℝ := r + (1 + Real.sqrt (d : ℝ)) * L
    have ha_diff : a_hi - a_lo ≤ 2 * (1 + Real.sqrt (d : ℝ)) * L := by
      dsimp only [a_lo, a_hi]; linarith [le_max_right (0 : ℝ) (r - (1 + Real.sqrt (d : ℝ)) * L)]
    have ha_hi_le : a_hi ≤ (2 + Real.sqrt (d : ℝ)) * r := by
      dsimp only [a_hi]; nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hrad : ∀ u_s : Metric.sphere (0 : Space d) 1,
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
          Shell0.indicator (fun _ => (1 : ℝ≥0∞)) (ρ • (u_s : Space d)) ≤
        ENNReal.ofReal ((2 * (1 + Real.sqrt (d : ℝ)) * L) * ((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1)) := by
      intro u_s
      have hpt_r : ∀ ρ ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (d - 1)) * Shell0.indicator (fun _ => (1 : ℝ≥0∞)) (ρ • (u_s : Space d)) ≤
          (Icc a_lo a_hi).indicator (fun _ => ENNReal.ofReal (((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1))) ρ := by
        intro ρ hρ
        have hnorm_ρ : ‖ρ • (u_s : Space d)‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hρ.out.le, mem_sphere_zero_iff_norm.mp u_s.2, mul_one]
        by_cases hmem : ρ • (u_s : Space d) ∈ Shell0
        · have hρ_mem : ρ ∈ Icc a_lo a_hi := by
            simp only [Shell0, Set.mem_ofPred_eq, hnorm_ρ] at hmem
            exact ⟨max_le hρ.out.le hmem.1, hmem.2⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hρ_mem, mul_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.out.le (hρ_mem.2.trans ha_hi_le) (d - 1))
        · rw [Set.indicator_of_notMem hmem, mul_zero]; exact zero_le
      calc ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            Shell0.indicator (fun _ => (1 : ℝ≥0∞)) (ρ • (u_s : Space d))
          ≤ ∫⁻ ρ in Ioi (0 : ℝ),
              (Icc a_lo a_hi).indicator (fun _ => ENNReal.ofReal (((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1))) ρ :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hpt_r)
        _ ≤ ∫⁻ ρ : ℝ,
              (Icc a_lo a_hi).indicator (fun _ => ENNReal.ofReal (((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1))) ρ :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1)) * ENNReal.ofReal (a_hi - a_lo) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
        _ ≤ ENNReal.ofReal (((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1)) *
              ENNReal.ofReal (2 * (1 + Real.sqrt (d : ℝ)) * L) :=
            mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal ha_diff) zero_le zero_le
        _ = ENNReal.ofReal ((2 * (1 + Real.sqrt (d : ℝ)) * L) * ((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    calc ∫⁻ u_s : Metric.sphere (0 : Space d) 1,
          (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            Shell0.indicator (fun _ => (1 : ℝ≥0∞)) (ρ • (u_s : Space d)))
          ∂(volume : Measure (Space d)).toSphere
        ≤ ∫⁻ _u_s : Metric.sphere (0 : Space d) 1,
            ENNReal.ofReal ((2 * (1 + Real.sqrt (d : ℝ)) * L) * ((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1))
            ∂(volume : Measure (Space d)).toSphere := lintegral_mono hrad
      _ = ENNReal.ofReal ((2 * (1 + Real.sqrt (d : ℝ)) * L) * ((2 + Real.sqrt (d : ℝ)) * r) ^ (d - 1)) * ω_sph :=
          lintegral_const _
      _ = ENNReal.ofReal (C_sh * L * r ^ (d - 1)) := by
          rw [← ENNReal.ofReal_toReal hω_fin.ne, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [C_sh, ωR, mul_pow]; ring
  -- Cauchy–Schwarz on `Shell`
  have hK_meas : Measurable (fun x : Space d => ENNReal.ofReal ‖K x‖) := by
    obtain ⟨Mψ, hMψ⟩ := ψ.decay' 0 0
    have hψb : ∀ w : Space d, ‖ψ w‖ ≤ max Mψ 0 := fun w => by
      have h := hMψ w; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
    have hΦ_cont : Continuous Φ_r :=
      continuous_of_dominated (bound := fun _ => max Mψ 0)
        (fun w => (ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun w => Eventually.of_forall fun z => hψb _)
        (integrable_const _)
        (Eventually.of_forall fun z => ψ.continuous.comp (continuous_id.sub continuous_const))
    have hsm : StronglyMeasurable (fun p : Space d × Space d => Φ_r (p.1 - p.2) * u p.2) :=
      (hΦ_cont.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.mul
        (hu_meas.comp measurable_snd).stronglyMeasurable
    rw [hK_eq]
    exact ENNReal.continuous_ofReal.measurable.comp hsm.integral_prod_right'.measurable.norm
  have hpt_K : ∀ x : Space d, ENNReal.ofReal ‖K x‖ =
      ENNReal.ofReal ‖K x‖ * Shell.indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
    by_cases hx : x ∈ Shell
    · simp [hx]
    · simp [hK_zero x hx]
  have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hK_meas.aemeasurable ((measurable_const (a := (1 : ℝ≥0∞))).indicator hShell_meas).aemeasurable
  have hind_sq : ∫⁻ x : Space d, (Shell.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ) = volume Shell := by
    have h1 : ∀ x : Space d, (Shell.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ) =
        Shell.indicator (fun _ => (1 : ℝ≥0∞)) x := fun x => by
      by_cases hx : x ∈ Shell <;> simp [hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp_rw [h1]; rw [lintegral_indicator hShell_meas, setLIntegral_const, one_mul]
  calc ∫⁻ x : Space d, ENNReal.ofReal ‖K x‖
      = ∫⁻ x : Space d, ENNReal.ofReal ‖K x‖ * Shell.indicator (fun _ => (1 : ℝ≥0∞)) x := lintegral_congr hpt_K
    _ ≤ (∫⁻ x : Space d, ENNReal.ofReal ‖K x‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
          (∫⁻ x : Space d, (Shell.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hho
    _ ≤ (ENNReal.ofReal ((C_sr * r ^ sDecay d) ^ 2 * L ^ d)) ^ ((1 : ℝ) / 2) *
          (ENNReal.ofReal (C_sh * L * r ^ (d - 1))) ^ ((1 : ℝ) / 2) := by
        rw [hind_sq]
        exact mul_le_mul (ENNReal.rpow_le_rpow hK_L2 (by positivity))
          (ENNReal.rpow_le_rpow hShell_vol (by positivity)) zero_le zero_le
    _ ≤ ENNReal.ofReal (A_0 * L ^ (-sDecay d) * (L ^ d * r ^ (d - 1))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
        have hinside : ((C_sr * r ^ sDecay d) ^ 2 * L ^ d) * (C_sh * L * r ^ (d - 1)) =
            (Real.sqrt C_sh * C_sr * L ^ (-sDecay d) * (L ^ d * r ^ (d - 1))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC_sh_pos.le,
            ← Real.rpow_natCast (L ^ (-sDecay d)) 2, ← Real.rpow_mul hL_pos.le,
            ← Real.rpow_natCast (r ^ sDecay d) 2, ← Real.rpow_mul hr.le]
          have h2s : sDecay d * (2 : ℕ) = (d : ℝ) - 1 := by unfold sDecay; push_cast; ring
          have h2ns : -sDecay d * (2 : ℕ) = 1 - (d : ℝ) := by unfold sDecay; push_cast; ring
          rw [h2s, h2ns]
          have hr_eq : r ^ ((d : ℝ) - 1) = r ^ (d - 1) := by
            rw [← Real.rpow_natCast r (d - 1)]; congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
          have hL_eq : L ^ (1 - (d : ℝ)) * (L ^ d) ^ 2 = L ^ d * L := by
            rw [← Real.rpow_natCast (L ^ d) 2, ← Real.rpow_natCast L d, ← Real.rpow_mul hL_pos.le,
              ← Real.rpow_add hL_pos, show 1 - (d : ℝ) + (d : ℝ) * ((2 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring,
              Real.rpow_add hL_pos, Real.rpow_one, Real.rpow_natCast]
          rw [hr_eq]
          calc C_sr ^ 2 * r ^ (d - 1) * L ^ d * (C_sh * L * r ^ (d - 1))
              = C_sh * C_sr ^ 2 * (L ^ d * L) * (r ^ (d - 1)) ^ 2 := by ring
            _ = C_sh * C_sr ^ 2 * (L ^ (1 - (d : ℝ)) * (L ^ d) ^ 2) * (r ^ (d - 1)) ^ 2 := by rw [hL_eq]
            _ = _ := by ring
        rw [hinside, Real.sqrt_sq (by positivity)]
        have hnn : 0 ≤ L ^ (-sDecay d) * (L ^ d * r ^ (d - 1)) := by positivity
        dsimp only [A_0]; nlinarith

/-- Truncated off-cube bound (`0 < L < R₁ < R₂`) for normalized cube functions `u_m` and weights `b_m`. -/
private lemma off_cube_trunc_bound
    (d : ℕ) (hd : 3 ≤ d)
    {p p₁ : ℝ} (hp1 : 1 < p) (hp_lt_p1 : p < p₁) (hp1_lt2 : p₁ < 2)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    {ψ : SchwartzMap (Space d) ℂ}
    {A_0 C_sph C_int : ℝ} (hA_0 : 0 < A_0) (hC_sph : 0 < C_sph) (hC_int : 0 < C_int)
    (hSph_est : ∀ (h : Space d × ℝ → ℂ), AEStronglyMeasurable h (volume.prod volume) →
      (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧ (∀ z, ‖h z‖ ≤ M) ∧
        (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
      eLpNorm (sphereConvOp (fun x => ψ x) h) (ENNReal.ofReal p₁) volume ≤
        ENNReal.ofReal C_sph *
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, ENNReal.ofReal ‖h (y, r)‖ ^ p₁) ^ (1 / p₁))
    (hinterp : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
      {A B : ℝ}, 0 < A → 0 < B →
      ∀ (𝒜 : (α → ℂ) → (β → ℂ)),
        (∀ f : α → ℂ, Measurable f → Measurable (𝒜 f)) →
        (∀ f₁ f₂ : α → ℂ, Integrable f₁ μ → Integrable f₂ μ →
          ∀ y, ‖𝒜 (fun x => f₁ x + f₂ x) y‖ ≤ ‖𝒜 f₁ y‖ + ‖𝒜 f₂ y‖) →
        (∀ f : α → ℂ, Measurable f → Integrable f μ → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
          (∫⁻ y : β, ENNReal.ofReal ‖𝒜 f y‖ ∂ν) ≤ ENNReal.ofReal A * ∫⁻ x : α, ENNReal.ofReal ‖f x‖ ∂μ) →
        (∀ f : α → ℂ, Measurable f → Integrable f μ → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
          (∫⁻ y : β, ENNReal.ofReal ‖𝒜 f y‖ ^ p₁ ∂ν) ≤
            ENNReal.ofReal (B ^ p₁) * ∫⁻ x : α, ENNReal.ofReal ‖f x‖ ^ p₁ ∂μ) →
        ∀ {F : α → ℂ}, Measurable F → Integrable F μ → (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) →
          eLorentzNorm (𝒜 F) p q ν ≤
            ENNReal.ofReal (C_int * A ^ ((1 / p - 1 / p₁) / (1 - 1 / p₁)) *
              B ^ (1 - (1 / p - 1 / p₁) / (1 - 1 / p₁))) * eLorentzNorm F p q μ)
    {L R₁ R₂ : ℝ} (hL : 1 ≤ L) (hL_R1 : L < R₁) (hR1_R2 : R₁ < R₂)
    (S_W : Finset (Fin d → ℤ)) (b_m : (Fin d → ℤ) → ℝ) (hb_nn : ∀ m, 0 ≤ b_m m)
    (u_m : (Fin d → ℤ) → Space d → ℂ)
    (hu_meas : ∀ m, Measurable (u_m m)) (hu_bdd : ∀ m, ∃ Mu : ℝ, ∀ y, ‖u_m m y‖ ≤ Mu)
    (hu_supp : ∀ m y, y ∉ dyadicCubeL d L m → u_m m y = 0)
    (hu_Lp1 : ∀ m, ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁ ≤ ENNReal.ofReal (L ^ d))
    (hKm_L1 : ∀ m ∈ S_W, ∀ r : ℝ, L ≤ r →
      ∫⁻ x : Space d, ENNReal.ofReal ‖∫ y : Space d,
          (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y‖ ≤
        ENNReal.ofReal (A_0 * L ^ (-sDecay d) * (L ^ d * r ^ (d - 1))))
    (H₀ : ℝ → ℂ) (hH₀_meas : Measurable H₀) (hH₀_bdd : ∃ M_H : ℝ, ∀ r, ‖H₀ r‖ ≤ M_H) :
    let θ : ℝ := (1 / p - 1 / p₁) / (1 - 1 / p₁)
    let ωR : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
    let 𝒜_F₀ : Space d → ℂ := fun x =>
      ∑ m ∈ S_W, ∫ r in Icc R₁ R₂, (H₀ r * (b_m m : ℂ)) *
        ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y
    eLorentzNorm 𝒜_F₀ p q volume ≤
      (ENNReal.ofReal ((C_int * A_0 ^ θ * C_sph ^ (1 - θ)) ^ p * ωR⁻¹ * L ^ (-p * (sDecay d * θ))) *
        (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
        ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p) ^ (1 / p) := by
  intro θ ωR 𝒜_F₀
  have hp : 0 < p := by linarith
  have hp1_pos : 0 < p₁ := by linarith
  have hL_pos : 0 < L := by linarith
  have hR1_pos : 0 < R₁ := lt_trans hL_pos hL_R1
  have hR2_pos : 0 < R₂ := lt_trans hR1_pos hR1_R2
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere univ
  have hω_pos : 0 < ω_sph := sphereMeasure_univ_pos d hd
  have hω_fin : ω_sph < ⊤ := measure_lt_top _ _
  have hωR_pos : 0 < ωR := ENNReal.toReal_pos hω_pos.ne' hω_fin.ne
  let ν_r : Measure ℝ := ((volume : Measure ℝ).restrict (Icc R₁ R₂)).withDensity
    (fun r => ENNReal.ofReal (r ^ (d - 1)))
  haveI : IsFiniteMeasure ν_r := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal (r ^ (d - 1)) ≤
        ENNReal.ofReal (R₂ ^ (d - 1)) * volume (Icc R₁ R₂) := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_trans hR1_pos.le hr.1) hr.2 _)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  let μ_c : Measure (Fin d → ℤ) := ENNReal.ofReal (L ^ d) • (Measure.count.restrict (S_W : Set (Fin d → ℤ)))
  haveI : IsFiniteMeasure μ_c := by
    haveI : IsFiniteMeasure (Measure.count.restrict (S_W : Set (Fin d → ℤ))) := by
      refine ⟨?_⟩; rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.count_apply_finset]
      exact ENNReal.natCast_lt_top _
    refine ⟨?_⟩; rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let μ : Measure ((Fin d → ℤ) × ℝ) := μ_c.prod ν_r
  let K_pos : (Fin d → ℤ) → ℝ → Space d → ℂ := fun m r x =>
    ∫ y : Space d, (((r ^ (d - 1) : ℝ) : ℂ) *
      ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere) * u_m m y
  have hKpos_eq : ∀ m r, 0 < r → ∀ x,
      (∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y) = K_pos m r x := fun m r hr x => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only; rw [sphereMeasure_integral_eq hr]
  have hKpos_meas : ∀ m : Fin d → ℤ,
      Measurable (Function.uncurry fun (x : Space d) (r : ℝ) => K_pos m r x) := by
    intro m
    have hsp_sm : StronglyMeasurable (fun q : (Space d × ℝ) × Space d =>
        ∫ u : Metric.sphere (0 : Space d) 1, ψ (q.1.1 - q.2 - q.1.2 • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere) := by
      have hc1 : Continuous (fun p : ((Space d × ℝ) × Space d) × Metric.sphere (0 : Space d) 1 => p.1.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_fst)
      have hc2 : Continuous (fun p : ((Space d × ℝ) × Space d) × Metric.sphere (0 : Space d) 1 => p.1.2) :=
        continuous_snd.comp continuous_fst
      have hc3 : Continuous (fun p : ((Space d × ℝ) × Space d) × Metric.sphere (0 : Space d) 1 => p.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp continuous_fst)
      have hcont_all : Continuous (fun p : ((Space d × ℝ) × Space d) × Metric.sphere (0 : Space d) 1 =>
          ψ (p.1.1.1 - p.1.2 - p.1.1.2 • (p.2 : Space d))) :=
        ψ.continuous.comp ((hc1.sub hc2).sub (hc3.smul (continuous_subtypeVal.comp continuous_snd)))
      exact hcont_all.stronglyMeasurable.integral_prod_right'
    have hpow_c : Continuous (fun q : (Space d × ℝ) × Space d => ((q.1.2 ^ (d - 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_snd.comp continuous_fst).pow (d - 1))
    have hinner_sm : StronglyMeasurable (fun q : (Space d × ℝ) × Space d =>
        (((q.1.2 ^ (d - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Space d) 1, ψ (q.1.1 - q.2 - q.1.2 • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere) * u_m m q.2) :=
      (hpow_c.stronglyMeasurable.mul hsp_sm).mul ((hu_meas m).comp measurable_snd).stronglyMeasurable
    exact hinner_sm.integral_prod_right'.measurable
  obtain ⟨Mψ, hMψ⟩ := ψ.decay' 0 0
  have hψb : ∀ w : Space d, ‖ψ w‖ ≤ max Mψ 0 := fun w => by
    have h := hMψ w; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
  have hKpos_bdd : ∀ m : Fin d → ℤ, ∃ MK : ℝ, ∀ r ∈ Icc R₁ R₂, ∀ x : Space d, ‖K_pos m r x‖ ≤ MK := by
    intro m
    obtain ⟨Mu, hMu⟩ := hu_bdd m
    refine ⟨R₂ ^ (d - 1) * ωR * max Mψ 0 * (max Mu 0 * L ^ d), fun r hr x => ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hR1_pos hr.1
    have hsp_le : ∀ y : Space d,
        ‖∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere‖ ≤ ωR * max Mψ 0 := fun y => by
      calc ‖∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖
          ≤ ∫ u, ‖ψ (x - y - r • (u : Space d))‖ ∂(volume : Measure (Space d)).toSphere :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _u, max Mψ 0 ∂(volume : Measure (Space d)).toSphere := by
            refine integral_mono ?_ (integrable_const _) fun u => hψb _
            exact (integrable_const (max Mψ 0)).mono'
              (ψ.continuous.comp (continuous_const.sub ((continuous_const_smul r).comp continuous_subtypeVal))).norm.aestronglyMeasurable
              (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hψb _)
        _ = ωR * max Mψ 0 := by rw [integral_const, smul_eq_mul]; rfl
    have hvol_lt : volume (dyadicCubeL d L m) < ⊤ := by rw [volume_dyadicCubeL d hL_pos]; exact ENNReal.ofReal_lt_top
    have hu_int_norm : Integrable (fun y : Space d => ‖u_m m y‖) volume := by
      refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d L m)).mpr
        (integrableOn_const (hs := hvol_lt.ne) (C := max Mu 0))).mono' (hu_meas m).norm.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hy : y ∈ dyadicCubeL d L m
      · rw [Set.indicator_of_mem hy]; exact (hMu y).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hy, hu_supp m y hy, norm_zero]
    have hint_u_le : ∫ y : Space d, ‖u_m m y‖ ≤ max Mu 0 * L ^ d := by
      calc ∫ y : Space d, ‖u_m m y‖
          ≤ ∫ y : Space d, (dyadicCubeL d L m).indicator (fun _ => max Mu 0) y := by
            refine integral_mono hu_int_norm ((integrable_indicator_iff (measurableSet_dyadicCubeL d L m)).mpr
              (integrableOn_const (hs := hvol_lt.ne) (C := max Mu 0))) fun y => ?_
            by_cases hy : y ∈ dyadicCubeL d L m
            · rw [Set.indicator_of_mem hy]; exact (hMu y).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem hy, hu_supp m y hy, norm_zero]
        _ = max Mu 0 * L ^ d := by
            rw [integral_indicator (measurableSet_dyadicCubeL d L m), setIntegral_const, smul_eq_mul,
              Measure.real, volume_dyadicCubeL d hL_pos, ENNReal.toReal_ofReal (pow_nonneg hL_pos.le d), mul_comm]
    have hterm_le : ∀ y : Space d,
        ‖(((r ^ (d - 1) : ℝ) : ℂ) *
          ∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere) * u_m m y‖ ≤
        (R₂ ^ (d - 1) * ωR * max Mψ 0) * ‖u_m m y‖ := fun y => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le _)]
      have h1 : r ^ (d - 1) * ‖∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖ ≤
          R₂ ^ (d - 1) * (ωR * max Mψ 0) :=
        mul_le_mul (pow_le_pow_left₀ hr_pos.le hr.2 _) (hsp_le y) (norm_nonneg _) (pow_nonneg (lt_trans hR1_pos hR1_R2).le _)
      calc r ^ (d - 1) * ‖∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖ * ‖u_m m y‖
          ≤ (R₂ ^ (d - 1) * (ωR * max Mψ 0)) * ‖u_m m y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
    calc ‖K_pos m r x‖
        ≤ ∫ y : Space d, ‖(((r ^ (d - 1) : ℝ) : ℂ) *
            ∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere) * u_m m y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Space d, (R₂ ^ (d - 1) * ωR * max Mψ 0) * ‖u_m m y‖ := by
          refine integral_mono ?_ (hu_int_norm.const_mul _) hterm_le
          have hcont_sp : Continuous (fun y : Space d =>
              ∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere) :=
            continuous_of_dominated (bound := fun _ => max Mψ 0)
              (fun y => (ψ.continuous.comp (continuous_const.sub ((continuous_const_smul r).comp continuous_subtypeVal))).aestronglyMeasurable)
              (fun y => Eventually.of_forall fun u => hψb _)
              (integrable_const _)
              (Eventually.of_forall fun u => ψ.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const))
          exact (hu_int_norm.const_mul _).mono'
            (((continuous_const.mul hcont_sp).stronglyMeasurable.mul (hu_meas m).stronglyMeasurable).norm.aestronglyMeasurable)
            (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm_le y)
      _ = (R₂ ^ (d - 1) * ωR * max Mψ 0) * ∫ y : Space d, ‖u_m m y‖ := integral_const_mul _ _
      _ ≤ (R₂ ^ (d - 1) * ωR * max Mψ 0) * (max Mu 0 * L ^ d) :=
          mul_le_mul_of_nonneg_left hint_u_le (by positivity)
  let 𝒜 : ((Fin d → ℤ) × ℝ → ℂ) → (Space d → ℂ) := fun F x =>
    ∑ m ∈ S_W, ∫ r in Icc R₁ R₂, F (m, r) * K_pos m r x
  have h𝒜_meas : ∀ F : (Fin d → ℤ) × ℝ → ℂ, Measurable F → Measurable (𝒜 F) := fun F hF =>
    Finset.measurable_sum S_W fun m _ =>
      (((hF.comp (measurable_const.prodMk measurable_snd)).mul (hKpos_meas m)).stronglyMeasurable).integral_prod_right'.measurable
  have hF_slice_int : ∀ F : (Fin d → ℤ) × ℝ → ℂ, Integrable F μ → ∀ m ∈ S_W,
      IntegrableOn (fun r : ℝ => F (m, r)) (Icc R₁ R₂) volume := by
    intro F hF m hmS
    have hslice := hF.prod_right_ae
    rw [ae_iff] at hslice
    have hmem : Integrable (fun r : ℝ => F (m, r)) ν_r := by
      by_contra hnot
      have hpos : (0 : ℝ≥0∞) < μ_c {j : Fin d → ℤ | ¬ Integrable (fun r : ℝ => F (j, r)) ν_r} := by
        have h1 : (0 : ℝ≥0∞) < μ_c {m} := by
          simp only [μ_c, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply (measurableSet_singleton m), Set.singleton_inter_of_mem hmS,
            Measure.count_singleton, mul_one]
          exact ENNReal.ofReal_pos.mpr (pow_pos hL_pos d)
        exact lt_of_lt_of_le h1 (measure_mono (Set.singleton_subset_iff.mpr hnot))
      exact hpos.ne' hslice
    have hle_m : ENNReal.ofReal (R₁ ^ (d - 1)) • (volume : Measure ℝ).restrict (Icc R₁ R₂) ≤ ν_r := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, ← setLIntegral_const, Measure.restrict_restrict hs]
      refine lintegral_mono_ae ((ae_restrict_mem (hs.inter measurableSet_Icc)).mono fun r hr => ?_)
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR1_pos.le hr.2.1 (d - 1))
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hR1_pos _)).ne' ENNReal.ofReal_ne_top).mp
      (hmem.mono_measure hle_m)
  have h𝒜_sub : ∀ F₁ F₂ : (Fin d → ℤ) × ℝ → ℂ, Integrable F₁ μ → Integrable F₂ μ →
      ∀ x, ‖𝒜 (fun z => F₁ z + F₂ z) x‖ ≤ ‖𝒜 F₁ x‖ + ‖𝒜 F₂ x‖ := by
    intro F₁ F₂ h1 h2 x
    have heq : 𝒜 (fun z => F₁ z + F₂ z) x = 𝒜 F₁ x + 𝒜 F₂ x := by
      simp only [𝒜, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨MK, hMK⟩ := hKpos_bdd m
      have hK_m_meas : Measurable (fun r : ℝ => K_pos m r x) :=
        (hKpos_meas m).comp (measurable_const.prodMk measurable_id)
      have hint_p : ∀ F, Integrable F μ →
          IntegrableOn (fun r : ℝ => F (m, r) * K_pos m r x) (Icc R₁ R₂) volume := fun F hF => by
        refine ((hF_slice_int F hF m hm).norm.const_mul (max MK 0)).mono'
          ((hF_slice_int F hF m hm).aestronglyMeasurable.mul hK_m_meas.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hMK r hr x).trans (le_max_left _ _)) (norm_nonneg _)
      simp_rw [add_mul]; exact integral_add (hint_p F₁ h1) (hint_p F₂ h2)
    rw [heq]; exact norm_add_le _ _
  -- Helper: evaluate `∫⁻ z, G z ∂μ` as `∑ m ∈ S_W, L^d * ∫⁻ r in Icc R₁ R₂, r^{d-1} * G (m, r)`
  have hμ_eval : ∀ (G : (Fin d → ℤ) × ℝ → ℝ≥0∞), Measurable G →
      ∫⁻ z, G z ∂μ = ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
        ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal (r ^ (d - 1)) * G (m, r) := by
    intro G hG
    rw [show μ = μ_c.prod ν_r from rfl, lintegral_prod _ hG.aemeasurable]
    simp only [μ_c, lintegral_smul_measure, smul_eq_mul]
    have hcount_fin : ∀ (f : (Fin d → ℤ) → ℝ≥0∞),
        ∫⁻ m, f m ∂(Measure.count.restrict (S_W : Set (Fin d → ℤ))) = ∑ m ∈ S_W, f m := fun f => by
      rw [← lintegral_indicator (S_W.countable_toSet.measurableSet), lintegral_count, tsum_eq_sum (s := S_W)]
      · exact Finset.sum_congr rfl fun m hm => Set.indicator_of_mem hm f
      · intro m hm; exact Set.indicator_of_notMem hm f
    rw [hcount_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hw : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (d - 1))
    have hGm : Measurable (fun r : ℝ => G (m, r)) := hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hGm]; rfl
  -- `L¹` bound on `𝒜`
  have h𝒜_1 : ∀ F : (Fin d → ℤ) × ℝ → ℂ, Measurable F → Integrable F μ → (∃ M : ℝ, ∀ z, ‖F z‖ ≤ M) →
      (∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖) ≤
        ENNReal.ofReal (A_0 * L ^ (-sDecay d)) * ∫⁻ z, ENNReal.ofReal ‖F z‖ ∂μ := by
    intro F hF _ _
    have hpt : ∀ x : Space d, ENNReal.ofReal ‖𝒜 F x‖ ≤
        ∑ m ∈ S_W, ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal ‖F (m, r)‖ * ENNReal.ofReal ‖K_pos m r x‖ := fun x => by
      calc ENNReal.ofReal ‖∑ m ∈ S_W, ∫ r in Icc R₁ R₂, F (m, r) * K_pos m r x‖
          ≤ ENNReal.ofReal (∑ m ∈ S_W, ‖∫ r in Icc R₁ R₂, F (m, r) * K_pos m r x‖) :=
            ENNReal.ofReal_le_ofReal (norm_sum_le S_W _)
        _ = ∑ m ∈ S_W, ENNReal.ofReal ‖∫ r in Icc R₁ R₂, F (m, r) * K_pos m r x‖ :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
        _ ≤ ∑ m ∈ S_W, ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal ‖F (m, r)‖ * ENNReal.ofReal ‖K_pos m r x‖ := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun r => ?_)
            rw [eNorm_mul, ← eNorm_norm (F (m, r)), ← eNorm_norm (K_pos m r x),
              Real.eNorm_eq_ofReal (norm_nonneg _), Real.eNorm_eq_ofReal (norm_nonneg _)]
    have hsum_lint : ∀ (s : Finset (Fin d → ℤ)) (G : (Fin d → ℤ) → Space d → ℝ≥0∞),
        (∀ m ∈ s, Measurable (G m)) → ∫⁻ x : Space d, ∑ m ∈ s, G m x = ∑ m ∈ s, ∫⁻ x : Space d, G m x := by
      intro s G hG; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (hG a (Finset.mem_insert_self a s)),
          ih fun m hm => hG m (Finset.mem_insert_of_mem hm)]
    have hm_pair : ∀ m : Fin d → ℤ, Measurable (Function.uncurry fun (x : Space d) (r : ℝ) =>
        ENNReal.ofReal ‖F (m, r)‖ * ENNReal.ofReal ‖K_pos m r x‖) := fun m =>
      (ENNReal.continuous_ofReal.measurable.comp (hF.comp (measurable_const.prodMk measurable_snd)).norm).mul
        (ENNReal.continuous_ofReal.measurable.comp (hKpos_meas m).norm)
    calc ∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖
        ≤ ∫⁻ x : Space d, ∑ m ∈ S_W, ∫⁻ r in Icc R₁ R₂,
            ENNReal.ofReal ‖F (m, r)‖ * ENNReal.ofReal ‖K_pos m r x‖ := lintegral_mono hpt
      _ = ∑ m ∈ S_W, ∫⁻ x : Space d, ∫⁻ r in Icc R₁ R₂,
            ENNReal.ofReal ‖F (m, r)‖ * ENNReal.ofReal ‖K_pos m r x‖ :=
          hsum_lint S_W _ fun m _ => (hm_pair m).lintegral_prod_right'
      _ = ∑ m ∈ S_W, ∫⁻ r in Icc R₁ R₂,
            ENNReal.ofReal ‖F (m, r)‖ * ∫⁻ x : Space d, ENNReal.ofReal ‖K_pos m r x‖ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [lintegral_lintegral_swap (hm_pair m).aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Icc fun r _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∑ m ∈ S_W, ∫⁻ r in Icc R₁ R₂,
            ENNReal.ofReal (A_0 * L ^ (-sDecay d)) *
              (ENNReal.ofReal (L ^ d) * (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (m, r)‖)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
          have hrL : L ≤ r := le_trans hL_R1.le hr.1
          have hr_pos : 0 < r := lt_of_lt_of_le hL_pos hrL
          have hcongr : ∫⁻ x : Space d, ENNReal.ofReal ‖K_pos m r x‖ =
              ∫⁻ x : Space d, ENNReal.ofReal ‖∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y‖ :=
            lintegral_congr fun x => by rw [hKpos_eq m r hr_pos x]
          rw [hcongr]
          calc ENNReal.ofReal ‖F (m, r)‖ * ∫⁻ x : Space d, ENNReal.ofReal ‖∫ y : Space d,
                  (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y‖
              ≤ ENNReal.ofReal ‖F (m, r)‖ * ENNReal.ofReal (A_0 * L ^ (-sDecay d) * (L ^ d * r ^ (d - 1))) :=
                mul_le_mul le_rfl (hKm_L1 m hm r hrL) zero_le zero_le
            _ = ENNReal.ofReal (A_0 * L ^ (-sDecay d)) *
                  (ENNReal.ofReal (L ^ d) * (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (m, r)‖)) := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (pow_nonneg hL_pos.le d)]; ring
      _ = ENNReal.ofReal (A_0 * L ^ (-sDecay d)) * ∫⁻ z, ENNReal.ofReal ‖F z‖ ∂μ := by
          rw [hμ_eval (fun z => ENNReal.ofReal ‖F z‖) (ENNReal.continuous_ofReal.measurable.comp hF.norm), Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- `L^{p₁}` bound on `𝒜` from `hSph_est`
  have h𝒜_p1 : ∀ F : (Fin d → ℤ) × ℝ → ℂ, Measurable F → Integrable F μ → (∃ M : ℝ, ∀ z, ‖F z‖ ≤ M) →
      (∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖ ^ p₁) ≤
        ENNReal.ofReal (C_sph ^ p₁) * ∫⁻ z, ENNReal.ofReal ‖F z‖ ^ p₁ ∂μ := by
    intro F hF _ ⟨MF, hMF⟩
    let h_F : Space d × ℝ → ℂ := fun q =>
      if q.2 ∈ Icc R₁ R₂ then ∑ m ∈ S_W, F (m, q.2) * u_m m q.1 else 0
    have hhF_meas : Measurable h_F :=
      (Finset.measurable_sum S_W fun m _ =>
        (hF.comp (measurable_const.prodMk measurable_snd)).mul ((hu_meas m).comp measurable_fst)).ite
        (MeasurableSet.preimage measurableSet_Icc measurable_snd) measurable_const
    have h𝒜_eq_sph : ∀ x : Space d, 𝒜 F x = sphereConvOp (fun w => ψ w) h_F x := by
      intro x
      unfold sphereConvOp
      have hioi : ∫ r in Ioi (0 : ℝ), ∫ y : Space d,
          (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * h_F (y, r) =
          ∫ r in Icc R₁ R₂, ∫ y : Space d,
            (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * (∑ m ∈ S_W, F (m, r) * u_m m y) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        by_cases hr : r ∈ Icc R₁ R₂
        · have hr0 : r ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hR1_pos hr.1
          rw [Set.indicator_of_mem hr0, Set.indicator_of_mem hr]; simp only [h_F, hr, ite_true]
        · rw [Set.indicator_of_notMem hr]
          by_cases hr0 : r ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0]; simp only [h_F, if_neg hr, mul_zero, integral_zero]
          · rw [Set.indicator_of_notMem hr0]
      rw [hioi]
      have hswap_m : ∀ r ∈ Icc R₁ R₂,
          ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) *
            (∑ m ∈ S_W, F (m, r) * u_m m y) = ∑ m ∈ S_W, F (m, r) * K_pos m r x := by
        intro r hr
        have hr_pos : 0 < r := lt_of_lt_of_le hR1_pos hr.1
        haveI : IsFiniteMeasure (sphereMeasure d r) := isFiniteMeasure_sphereMeasure d r
        have hdist : (fun y : Space d => (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) *
            (∑ m ∈ S_W, F (m, r) * u_m m y)) =
            fun y => ∑ m ∈ S_W, F (m, r) * ((∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y) := by
          ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hdist, integral_finsetSum S_W]
        · refine Finset.sum_congr rfl fun m _ => by rw [integral_const_mul, hKpos_eq m r hr_pos x]
        · intro m _
          obtain ⟨Mu, hMu⟩ := hu_bdd m
          have hvol_lt : volume (dyadicCubeL d L m) < ⊤ := by rw [volume_dyadicCubeL d hL_pos]; exact ENNReal.ofReal_lt_top
          have hsp_cont : Continuous (fun y : Space d => ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) :=
            continuous_of_dominated (bound := fun _ => max Mψ 0)
              (fun y => (ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (fun y => Eventually.of_forall fun z => hψb _)
              (integrable_const _)
              (Eventually.of_forall fun z => ψ.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const))
          have hsp_b : ∀ y : Space d, ‖∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)‖ ≤
              (sphereMeasure d r univ).toReal * max Mψ 0 := fun y => by
            calc ‖∫ z, ψ (x - y - z) ∂(sphereMeasure d r)‖
                ≤ ∫ z, ‖ψ (x - y - z)‖ ∂(sphereMeasure d r) := norm_integral_le_integral_norm _
              _ ≤ ∫ _z, max Mψ 0 ∂(sphereMeasure d r) := by
                  refine integral_mono ?_ (integrable_const _) fun z => hψb _
                  exact (integrable_const (max Mψ 0)).mono'
                    (ψ.continuous.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable
                    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hψb _)
              _ = (sphereMeasure d r univ).toReal * max Mψ 0 := by rw [integral_const, smul_eq_mul]; rfl
          refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d L m)).mpr
            (integrableOn_const (hs := hvol_lt.ne)
              (C := ‖F (m, r)‖ * ((sphereMeasure d r univ).toReal * max Mψ 0 * max Mu 0)))).mono'
            ((hsp_cont.aestronglyMeasurable.mul (hu_meas m).aestronglyMeasurable).const_mul _)
            (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ dyadicCubeL d L m
          · rw [Set.indicator_of_mem hy, norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hsp_b y) ((hMu y).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)) (norm_nonneg _)
          · rw [Set.indicator_of_notMem hy, hu_supp m y hy, mul_zero, mul_zero, norm_zero]
      rw [setIntegral_congr_fun measurableSet_Icc hswap_m, integral_finsetSum S_W]
      intro m _
      obtain ⟨MK, hMK⟩ := hKpos_bdd m
      have hK_m_meas : Measurable (fun r : ℝ => K_pos m r x) :=
        (hKpos_meas m).comp (measurable_const.prodMk measurable_id)
      refine (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (C := max MF 0 * max MK 0)).mono'
        ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hK_m_meas.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
      rw [norm_mul]
      exact mul_le_mul ((hMF (m, r)).trans (le_max_left _ _)) ((hMK r hr x).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    have hhF_supp_bdd : ∃ M_h R₁' R₂' : ℝ, 0 < R₁' ∧ R₁' < R₂' ∧
        (∀ z, ‖h_F z‖ ≤ M_h) ∧ (∀ y r, h_F (y, r) ≠ 0 → ‖y‖ ≤ R₂' ∧ r ∈ Icc R₁' R₂') := by
      let M_u : (Fin d → ℤ) → ℝ := fun m => max (Classical.choose (hu_bdd m)) 0
      refine ⟨∑ m ∈ S_W, max MF 0 * M_u m, R₁,
        max R₂ ((∑ m ∈ S_W, (‖cubeCenterL d L m‖ + Real.sqrt (d : ℝ) * L / 2)) + 1),
        hR1_pos, lt_of_lt_of_le hR1_R2 (le_max_left _ _), ?_, ?_⟩
      · intro ⟨y, r⟩; simp only [h_F]; split_ifs
        · refine (norm_sum_le S_W _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [norm_mul]; dsimp only [M_u]
          exact mul_le_mul ((hMF (m, r)).trans (le_max_left _ _))
            ((Classical.choose_spec (hu_bdd m) y).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
        · rw [norm_zero]; exact Finset.sum_nonneg fun m _ => by
            dsimp only [M_u]; exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
      · intro y r hne
        have hr_mem : r ∈ Icc R₁ R₂ := by by_contra hnot; exact hne (by simp only [h_F, if_neg hnot])
        have hy_mem : ∃ m ∈ S_W, y ∈ dyadicCubeL d L m := by
          by_contra hall; push Not at hall
          apply hne; simp only [h_F, hr_mem, ite_true]
          exact Finset.sum_eq_zero fun m hm => by simp [hu_supp m y (hall m hm)]
        obtain ⟨m, hmS, hym⟩ := hy_mem
        have hny : ‖y‖ ≤ ‖cubeCenterL d L m‖ + Real.sqrt (d : ℝ) * L / 2 := by
          have hdist := dist_cubeCenterL_le d hL_pos m hym
          calc ‖y‖ = ‖(y - cubeCenterL d L m) + cubeCenterL d L m‖ := congrArg norm (by abel)
            _ ≤ ‖y - cubeCenterL d L m‖ + ‖cubeCenterL d L m‖ := norm_add_le _ _
            _ ≤ Real.sqrt (d : ℝ) * L / 2 + ‖cubeCenterL d L m‖ := add_le_add hdist le_rfl
            _ = _ := add_comm _ _
        have hsum_le : ‖cubeCenterL d L m‖ + Real.sqrt (d : ℝ) * L / 2 ≤
            ∑ j ∈ S_W, (‖cubeCenterL d L j‖ + Real.sqrt (d : ℝ) * L / 2) :=
          Finset.single_le_sum (f := fun j => ‖cubeCenterL d L j‖ + Real.sqrt (d : ℝ) * L / 2)
            (fun j _ => by positivity) hmS
        exact ⟨le_trans (by linarith) (le_max_right _ _), hr_mem.1, le_trans hr_mem.2 (le_max_left _ _)⟩
    have hsph := hSph_est h_F hhF_meas.aestronglyMeasurable hhF_supp_bdd
    have heLp_eq : (eLpNorm (sphereConvOp (fun w => ψ w) h_F) (ENNReal.ofReal p₁) volume) ^ p₁ =
        ∫⁻ x : Space d, ENNReal.ofReal ‖𝒜 F x‖ ^ p₁ := by
      have hcongr : sphereConvOp (fun w => ψ w) h_F = 𝒜 F := funext fun x => (h𝒜_eq_sph x).symm
      rw [hcongr, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp1_pos).ne'
        ENNReal.ofReal_ne_top (h𝒜_meas F hF).aestronglyMeasurable, ENNReal.toReal_ofReal hp1_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one]
      refine lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    have hrhs_le : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
          ∫⁻ y : Space d, ENNReal.ofReal ‖h_F (y, r)‖ ^ p₁ ≤
        ∫⁻ z, ENNReal.ofReal ‖F z‖ ^ p₁ ∂μ := by
      have hioi_eq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
            ∫⁻ y : Space d, ENNReal.ofReal ‖h_F (y, r)‖ ^ p₁ =
          ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal (r ^ (d - 1)) *
            ∑ m ∈ S_W, ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁ := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hr : r ∈ Icc R₁ R₂
        · have hr0 : r ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hR1_pos hr.1
          rw [Set.indicator_of_mem hr0, Set.indicator_of_mem hr]; congr 1
          have hpt_y : ∀ y : Space d, ENNReal.ofReal ‖h_F (y, r)‖ ^ p₁ =
              ∑ m ∈ S_W, ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ENNReal.ofReal ‖u_m m y‖ ^ p₁ := fun y => by
            simp only [h_F, hr, ite_true]
            by_cases hym : ∃ m ∈ S_W, y ∈ dyadicCubeL d L m
            · obtain ⟨m, hmS, hy⟩ := hym
              have hsum1 : ∑ j ∈ S_W, F (j, r) * u_m j y = F (m, r) * u_m m y :=
                Finset.sum_eq_single m (fun j _ hjm => by
                  simp [hu_supp j y (Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d hL_pos hjm.symm) hy)])
                  (fun hnot => absurd hmS hnot)
              have hsum2 : ∑ j ∈ S_W, ENNReal.ofReal ‖F (j, r)‖ ^ p₁ * ENNReal.ofReal ‖u_m j y‖ ^ p₁ =
                  ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ENNReal.ofReal ‖u_m m y‖ ^ p₁ :=
                Finset.sum_eq_single m (fun j _ hjm => by
                  simp [hu_supp j y (Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d hL_pos hjm.symm) hy),
                    ENNReal.zero_rpow_of_pos hp1_pos])
                  (fun hnot => absurd hmS hnot)
              rw [hsum1, hsum2, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ hp1_pos.le]
            · push Not at hym
              have h1 : ∑ j ∈ S_W, F (j, r) * u_m j y = 0 := Finset.sum_eq_zero fun j hj => by simp [hu_supp j y (hym j hj)]
              have h2 : ∑ j ∈ S_W, ENNReal.ofReal ‖F (j, r)‖ ^ p₁ * ENNReal.ofReal ‖u_m j y‖ ^ p₁ = 0 :=
                Finset.sum_eq_zero fun j hj => by simp [hu_supp j y (hym j hj), ENNReal.zero_rpow_of_pos hp1_pos]
              rw [h1, h2, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp1_pos]
          simp_rw [hpt_y]
          have hsum_lint : ∀ (s : Finset (Fin d → ℤ)),
              ∫⁻ y : Space d, ∑ m ∈ s, ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ENNReal.ofReal ‖u_m m y‖ ^ p₁ =
              ∑ m ∈ s, ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁ := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              have hma : Measurable (fun y : Space d =>
                  ENNReal.ofReal ‖F (a, r)‖ ^ p₁ * ENNReal.ofReal ‖u_m a y‖ ^ p₁) :=
                measurable_const.mul ((ENNReal.continuous_ofReal.measurable.comp (hu_meas a).norm).pow_const p₁)
              rw [lintegral_add_left hma,
                lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp1_pos.le ENNReal.ofReal_ne_top), ih]
          exact hsum_lint S_W
        · have h0 : ∀ y, h_F (y, r) = 0 := fun y => by simp only [h_F, if_neg hr]
          rw [Set.indicator_of_notMem hr]
          by_cases hr0 : r ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0]; simp [h0, ENNReal.zero_rpow_of_pos hp1_pos]
          · rw [Set.indicator_of_notMem hr0]
      rw [hioi_eq, hμ_eval (fun z => ENNReal.ofReal ‖F z‖ ^ p₁) ((ENNReal.continuous_ofReal.measurable.comp hF.norm).pow_const p₁)]
      calc ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal (r ^ (d - 1)) *
            ∑ m ∈ S_W, ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁
          ≤ ∫⁻ r in Icc R₁ R₂,
              ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (m, r)‖ ^ p₁) := by
            refine lintegral_mono fun r => ?_; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m _ => ?_
            calc ENNReal.ofReal (r ^ (d - 1)) * (ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁)
                ≤ ENNReal.ofReal (r ^ (d - 1)) * (ENNReal.ofReal ‖F (m, r)‖ ^ p₁ * ENNReal.ofReal (L ^ d)) :=
                  mul_le_mul le_rfl (mul_le_mul le_rfl (hu_Lp1 m) zero_le zero_le) zero_le zero_le
              _ = _ := by ring
        _ = ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
              ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (m, r)‖ ^ p₁ := by
            have hsum_lint : ∀ (s : Finset (Fin d → ℤ)),
                ∫⁻ r in Icc R₁ R₂, ∑ m ∈ s, ENNReal.ofReal (L ^ d) * (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (m, r)‖ ^ p₁) =
                ∑ m ∈ s, ENNReal.ofReal (L ^ d) * ∫⁻ r in Icc R₁ R₂, ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (m, r)‖ ^ p₁ := by
              intro s; induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                simp_rw [Finset.sum_insert ha]
                have hma : Measurable (fun r : ℝ => ENNReal.ofReal (L ^ d) *
                    (ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ‖F (a, r)‖ ^ p₁)) :=
                  measurable_const.mul ((ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const (d - 1))).mul
                    ((ENNReal.continuous_ofReal.measurable.comp (hF.comp (measurable_const.prodMk measurable_id)).norm).pow_const p₁))
                rw [lintegral_add_left hma, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih]
            exact hsum_lint S_W
    rw [← heLp_eq]
    calc (eLpNorm (sphereConvOp (fun w => ψ w) h_F) (ENNReal.ofReal p₁) volume) ^ p₁
        ≤ (ENNReal.ofReal C_sph *
            (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, ENNReal.ofReal ‖h_F (y, r)‖ ^ p₁) ^ (1 / p₁)) ^ p₁ :=
          ENNReal.rpow_le_rpow hsph hp1_pos.le
      _ = ENNReal.ofReal (C_sph ^ p₁) *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              ∫⁻ y : Space d, ENNReal.ofReal ‖h_F (y, r)‖ ^ p₁ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hC_sph.le hp1_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal (C_sph ^ p₁) * ∫⁻ z, ENNReal.ofReal ‖F z‖ ^ p₁ ∂μ :=
          mul_le_mul le_rfl hrhs_le zero_le zero_le
  -- Apply `hinterp` to `F₀ (m, r) := if m ∈ S_W then H₀ r * (b_m m : ℂ) else 0`
  obtain ⟨M_H, hM_H⟩ := hH₀_bdd
  have hR2_pos : 0 < R₂ := lt_trans hR1_pos hR1_R2
  let F₀ : (Fin d → ℤ) × ℝ → ℂ := fun z => if z.1 ∈ S_W then H₀ z.2 * (b_m z.1 : ℂ) else 0
  have hF₀_meas : Measurable F₀ :=
    ((hH₀_meas.comp measurable_snd).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_of_countable b_m).comp measurable_fst))).ite
      (MeasurableSet.preimage S_W.countable_toSet.measurableSet measurable_fst) measurable_const
  have hF₀_bdd : ∃ M : ℝ, ∀ z : (Fin d → ℤ) × ℝ, ‖F₀ z‖ ≤ M := by
    refine ⟨max M_H 0 * ∑ m ∈ S_W, b_m m, fun ⟨m, r⟩ => ?_⟩
    simp only [F₀]; split_ifs with hm
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn m)]
      exact mul_le_mul ((hM_H r).trans (le_max_left _ _))
        (Finset.single_le_sum (fun j _ => hb_nn j) hm) (hb_nn m) (le_max_right _ _)
    · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun j _ => hb_nn j)
  have hF₀_int : Integrable F₀ μ := by
    obtain ⟨M, hM⟩ := hF₀_bdd
    exact (integrable_const (max M 0)).mono' hF₀_meas.aestronglyMeasurable
      (Eventually.of_forall fun z => (hM z).trans (le_max_left _ _))
  have h𝒜F₀_eq : 𝒜_F₀ = 𝒜 F₀ := by
    ext x; refine Finset.sum_congr rfl fun m hm => ?_
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    simp only [F₀, hm, ite_true, hKpos_eq m r (lt_of_lt_of_le hR1_pos hr.1) x]
  have hint_N := hinterp (mul_pos hA_0 (Real.rpow_pos_of_pos hL_pos _)) hC_sph
    𝒜 h𝒜_meas h𝒜_sub h𝒜_1 h𝒜_p1 hF₀_meas hF₀_int hF₀_bdd
  -- Bound `(eLorentzNorm F₀ p q μ)^p`
  have hF₀_dist : ∀ t : ℝ, 0 < t →
      μ {z : (Fin d → ℤ) × ℝ | t < ‖F₀ z‖} ≤
        ∑' m : Fin d → ℤ, (if m ∈ S_W then ENNReal.ofReal (L ^ d) • ν_r else 0)
          {r : ℝ | t < ‖H₀ r * (b_m m : ℂ)‖} := by
    intro t _
    have hset : MeasurableSet {z : (Fin d → ℤ) × ℝ | t < ‖F₀ z‖} :=
      measurableSet_lt measurable_const hF₀_meas.norm
    rw [show μ = μ_c.prod ν_r from rfl, Measure.prod_apply hset]
    simp only [μ_c, lintegral_smul_measure, smul_eq_mul]
    have hcount_fin : ∀ (f : (Fin d → ℤ) → ℝ≥0∞),
        ∫⁻ m, f m ∂(Measure.count.restrict (S_W : Set (Fin d → ℤ))) = ∑ m ∈ S_W, f m := fun f => by
      rw [← lintegral_indicator S_W.countable_toSet.measurableSet, lintegral_count, tsum_eq_sum (s := S_W)]
      · exact Finset.sum_congr rfl fun m hm => Set.indicator_of_mem hm f
      · intro m hm; exact Set.indicator_of_notMem hm f
    rw [hcount_fin, Finset.mul_sum]
    have hsum_eq : ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ν_r (Prod.mk m ⁻¹' {z | t < ‖F₀ z‖}) =
        ∑ m ∈ S_W, (if m ∈ S_W then ENNReal.ofReal (L ^ d) • ν_r else 0) {r : ℝ | t < ‖H₀ r * (b_m m : ℂ)‖} := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [hm, ite_true, Measure.smul_apply, smul_eq_mul]
      congr 1; congr 1; ext r; simp [F₀, hm]
    rw [hsum_eq]; exact ENNReal.sum_le_tsum S_W
  have hF₀_lor : (eLorentzNorm F₀ p q μ) ^ p ≤
      ENNReal.ofReal ωR⁻¹ * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
        ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p := by
    have h1 := eLorentzNorm_rpow_le_tsum_of_dist_le hp hq F₀ μ
      (fun m r => H₀ r * (b_m m : ℂ)) (fun m => if m ∈ S_W then ENNReal.ofReal (L ^ d) • ν_r else 0) hF₀_dist
    have htsum_eq : ∑' m : Fin d → ℤ,
        (eLorentzNorm (fun r => H₀ r * (b_m m : ℂ)) p q (if m ∈ S_W then ENNReal.ofReal (L ^ d) • ν_r else 0)) ^ p =
        (eLorentzNorm H₀ p q ν_r) ^ p * ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p := by
      rw [tsum_eq_sum (s := S_W)]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [hm, ite_true]
        have hcm : (fun r : ℝ => H₀ r * (b_m m : ℂ)) = fun r => (b_m m : ℂ) * H₀ r := by ext r; ring
        rw [hcm, eLorentzNorm_const_mul _ _ hp q, eLorentzNorm_smul_measure _ hp q ν_r ENNReal.ofReal_ne_top,
          Complex.norm_real, Real.norm_of_nonneg (hb_nn m),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]; ring
      · intro m hm
        have h0 : eLorentzNorm (fun r => H₀ r * (b_m m : ℂ)) p q (0 : Measure ℝ) = 0 :=
          eLorentzNorm_eq_zero_of_meas_eq_zero (fun _ _ => rfl)
        simp [hm, h0, ENNReal.zero_rpow_of_pos hp]
    have hrad_le : (eLorentzNorm H₀ p q ν_r) ^ p ≤
        ENNReal.ofReal ωR⁻¹ * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p := by
      have hrad := eLorentzNorm_radial_restrict hd hH₀_meas hp q (A := Icc R₁ R₂) measurableSet_Icc
        (fun r hr => lt_of_lt_of_le hR1_pos hr.1)
      have hleH : eLorentzNorm (fun x : Space d => H₀ ‖x‖) p q
          (volume.restrict {x : Space d | ‖x‖ ∈ Icc R₁ R₂}) ≤
          eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume :=
        eLorentzNorm_restrict_le _ p q volume _
      rw [hrad] at hleH
      have hpow := ENNReal.rpow_le_rpow hleH hp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        ENNReal.rpow_one] at hpow
      have hmul := mul_le_mul (le_refl ω_sph⁻¹) hpow zero_le zero_le
      rw [← mul_assoc, ENNReal.inv_mul_cancel hω_pos.ne' hω_fin.ne, one_mul,
        ← ENNReal.ofReal_toReal hω_fin.ne, ← ENNReal.ofReal_inv_of_pos hωR_pos] at hmul
      exact hmul
    calc (eLorentzNorm F₀ p q μ) ^ p
        ≤ (eLorentzNorm H₀ p q ν_r) ^ p * ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p :=
          h1.trans_eq htsum_eq
      _ ≤ ENNReal.ofReal ωR⁻¹ * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
            ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p :=
          mul_le_mul hrad_le le_rfl zero_le zero_le
  have hconst_eq : (C_int * (A_0 * L ^ (-sDecay d)) ^ θ * C_sph ^ (1 - θ)) ^ p * ωR⁻¹ =
      (C_int * A_0 ^ θ * C_sph ^ (1 - θ)) ^ p * ωR⁻¹ * L ^ (-p * (sDecay d * θ)) := by
    rw [Real.mul_rpow hA_0.le (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le,
      show C_int * (A_0 ^ θ * L ^ (-sDecay d * θ)) * C_sph ^ (1 - θ) =
        (C_int * A_0 ^ θ * C_sph ^ (1 - θ)) * L ^ (-sDecay d * θ) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le]
    have hexp : -sDecay d * θ * p = -p * (sDecay d * θ) := by ring
    rw [hexp]; ring
  rw [h𝒜F₀_eq]
  calc eLorentzNorm (𝒜 F₀) p q volume
      ≤ ENNReal.ofReal (C_int * (A_0 * L ^ (-sDecay d)) ^ θ * C_sph ^ (1 - θ)) * eLorentzNorm F₀ p q μ := hint_N
    _ = ((ENNReal.ofReal (C_int * (A_0 * L ^ (-sDecay d)) ^ θ * C_sph ^ (1 - θ)) ^ p) *
          (eLorentzNorm F₀ p q μ) ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal ((C_int * (A_0 * L ^ (-sDecay d)) ^ θ * C_sph ^ (1 - θ)) ^ p) *
          (ENNReal.ofReal ωR⁻¹ * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
            ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p)) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
        exact ENNReal.rpow_le_rpow (mul_le_mul le_rfl hF₀_lor zero_le zero_le) (by positivity)
    _ = (ENNReal.ofReal ((C_int * A_0 ^ θ * C_sph ^ (1 - θ)) ^ p * ωR⁻¹ * L ^ (-p * (sDecay d * θ))) *
          (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
          ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) * ENNReal.ofReal (b_m m) ^ p) ^ (1 / p) := by
        congr 1; rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hconst_eq]

/-- Identification of the truncated 3-fold integral with the finite sum of sphere integrals. -/
private lemma off_cube_trunc_eq_sum
    (d : ℕ) (hd : 3 ≤ d) (ψ : SchwartzMap (Space d) ℂ)
    {L R₁ R₂ : ℝ} (hL_pos : 0 < L) (hR1_pos : 0 < R₁) (hR1_R2 : R₁ < R₂)
    (S_W : Finset (Fin d → ℤ)) (g : Space d → ℂ)
    (b_m : (Fin d → ℤ) → ℝ) (hb_nn : ∀ m, 0 ≤ b_m m)
    (u_m : (Fin d → ℤ) → Space d → ℂ)
    (hu_meas : ∀ m, Measurable (u_m m)) (hu_bdd : ∀ m, ∃ Mu : ℝ, ∀ y, ‖u_m m y‖ ≤ Mu)
    (hu_supp : ∀ m y, y ∉ dyadicCubeL d L m → u_m m y = 0)
    (hg_ae_sum : g =ᵐ[volume] fun y => ∑ m ∈ S_W, ((b_m m : ℂ)) * u_m m y)
    (H₀ : ℝ → ℂ) (hH₀_meas : Measurable H₀) (hH₀_bdd : ∃ M_H : ℝ, ∀ r, ‖H₀ r‖ ≤ M_H) (x : Space d) :
    ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) *
        (if R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂ then H₀ ‖z‖ else 0)) * g y =
      ∑ m ∈ S_W, ∫ r in Icc R₁ R₂, (H₀ r * (b_m m : ℂ)) *
        ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y := by
  obtain ⟨M_H, hM_H⟩ := hH₀_bdd
  have hR2_pos : 0 < R₂ := lt_trans hR1_pos hR1_R2
  obtain ⟨Mψ, hMψ⟩ := ψ.decay' 0 0
  have hψb : ∀ w : Space d, ‖ψ w‖ ≤ max Mψ 0 := fun w => by
    have h := hMψ w; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
  let ωR : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
  have hωR_nn : 0 ≤ ωR := ENNReal.toReal_nonneg
  let H_tr : Space d → ℂ := fun z => if R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂ then H₀ ‖z‖ else 0
  have hinner_z : ∀ y : Space d,
      ∫ z : Space d, ψ (x - y - z) * H_tr z =
        ∫ r in Icc R₁ R₂, H₀ r * ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r) := by
    intro y
    have hψH_int : Integrable (fun z : Space d => ψ (x - y - z) * H_tr z) volume := by
      have hmeas : Measurable (fun z : Space d => ψ (x - y - z) * H_tr z) :=
        (ψ.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          ((hH₀_meas.comp continuous_norm.measurable).ite
            ((measurableSet_le measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)) measurable_const)
      refine (((ψ.integrable (μ := volume)).comp_sub_left (x - y)).norm.const_mul (max M_H 0)).mono'
        hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [H_tr]; split_ifs
      · exact (hM_H ‖z‖).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    rw [integral_space_eq_sphereMeasure hd hψH_int, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Icc R₁ R₂
    · have hr_pos : 0 < r := lt_of_lt_of_le hR1_pos hr.1
      rw [Set.indicator_of_mem hr_pos, Set.indicator_of_mem hr,
        sphereMeasure_integral_eq hr_pos, sphereMeasure_integral_eq hr_pos]
      rw [show H₀ r * ((((r ^ (d - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d)) ∂volume.toSphere)) =
          (((r ^ (d - 1) : ℝ) : ℂ) * (H₀ r *
          ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d)) ∂volume.toSphere)) by ring]
      congr 1; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hnu : ‖r • (u : Space d)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      dsimp only; simp only [H_tr, hnu, hr.1, hr.2, and_self, ite_true, mul_comm]
    · rw [Set.indicator_of_notMem hr]
      by_cases hr_pos : 0 < r
      · rw [Set.indicator_of_mem hr_pos, sphereMeasure_integral_eq hr_pos]
        have h0 : ∀ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d)) * H_tr (r • (u : Space d)) = 0 := by
          intro u
          have hnu : ‖r • (u : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
          have hnot : ¬ (R₁ ≤ ‖r • (u : Space d)‖ ∧ ‖r • (u : Space d)‖ ≤ R₂) := by rwa [hnu]
          simp only [H_tr, if_neg hnot, mul_zero]
        rw [integral_congr_ae (Eventually.of_forall h0), integral_zero, mul_zero]
      · rw [Set.indicator_of_notMem hr_pos]
  have hlhs_rew : ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) * H_tr z) * g y =
      ∫ y : Space d, ∑ m ∈ S_W, (∫ r in Icc R₁ R₂, H₀ r *
        ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * (((b_m m : ℂ)) * u_m m y) := by
    refine integral_congr_ae (hg_ae_sum.mono fun y hy => ?_)
    dsimp only; rw [hinner_z y, hy, Finset.mul_sum]
  rw [hlhs_rew]
  -- Fubini for each `m ∈ S_W`
  have hJ_props : ∀ m ∈ S_W,
      Integrable (fun p : Space d × ℝ =>
        (H₀ p.2 * (((p.2 ^ (d - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - p.1 - p.2 • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere)) * (((b_m m : ℂ)) * u_m m p.1))
        (volume.prod (volume.restrict (Icc R₁ R₂))) := by
    intro m _
    obtain ⟨Mu, hMu⟩ := hu_bdd m
    have hsp_sm : StronglyMeasurable (fun q : Space d × ℝ =>
        ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - q.1 - q.2 • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere) := by
      have hc : Continuous (fun p : (Space d × ℝ) × Metric.sphere (0 : Space d) 1 =>
          ψ (x - p.1.1 - p.1.2 • (p.2 : Space d))) :=
        ψ.continuous.comp ((continuous_const.sub (continuous_fst.comp continuous_fst)).sub
          ((continuous_snd.comp continuous_fst).smul (continuous_subtypeVal.comp continuous_snd)))
      exact hc.stronglyMeasurable.integral_prod_right'
    have hJ_meas : Measurable (fun p : Space d × ℝ =>
        (H₀ p.2 * (((p.2 ^ (d - 1) : ℝ) : ℂ) *
          ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - p.1 - p.2 • (u : Space d))
            ∂(volume : Measure (Space d)).toSphere)) * (((b_m m : ℂ)) * u_m m p.1)) :=
      ((hH₀_meas.comp measurable_snd).mul
        ((Complex.continuous_ofReal.measurable.comp (measurable_snd.pow_const (d - 1))).mul hsp_sm.measurable)).mul
        (measurable_const.mul ((hu_meas m).comp measurable_fst))
    have hvol_m : volume (dyadicCubeL d L m) < ⊤ := by rw [volume_dyadicCubeL d hL_pos]; exact ENNReal.ofReal_lt_top
    have hvol_I : volume (Icc R₁ R₂) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hprod_fin : (volume.prod (volume.restrict (Icc R₁ R₂)))
        ((dyadicCubeL d L m) ×ˢ (Set.univ : Set ℝ)) < ⊤ := by
      rw [Measure.prod_prod, Measure.restrict_apply_univ]; exact ENNReal.mul_lt_top hvol_m hvol_I
    set MJ : ℝ := max M_H 0 * (R₂ ^ (d - 1) * (ωR * max Mψ 0)) * (b_m m * max Mu 0)
    refine ((integrable_indicator_iff ((measurableSet_dyadicCubeL d L m).prod MeasurableSet.univ)).mpr
      (integrableOn_const (hs := hprod_fin.ne) (C := MJ))).mono' hJ_meas.aestronglyMeasurable ?_
    have hae_r : ∀ᵐ p : Space d × ℝ ∂(volume.prod (volume.restrict (Icc R₁ R₂))), p.2 ∈ Icc R₁ R₂ := by
      rw [Measure.ae_prod_iff_ae_ae (MeasurableSet.preimage measurableSet_Icc measurable_snd)]
      exact Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc
    filter_upwards [hae_r] with ⟨y, r⟩ hr
    by_cases hy : y ∈ dyadicCubeL d L m
    · rw [Set.indicator_of_mem (show (y, r) ∈ (dyadicCubeL d L m) ×ˢ (Set.univ : Set ℝ) from ⟨hy, Set.mem_univ r⟩)]
      have hr_pos : 0 < r := lt_of_lt_of_le hR1_pos hr.1
      have hsp_le : ‖∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere‖ ≤ ωR * max Mψ 0 := by
        calc ‖∫ u, ψ (x - y - r • (u : Space d)) ∂(volume : Measure (Space d)).toSphere‖
            ≤ ∫ u, ‖ψ (x - y - r • (u : Space d))‖ ∂(volume : Measure (Space d)).toSphere :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _u, max Mψ 0 ∂(volume : Measure (Space d)).toSphere := by
              refine integral_mono ?_ (integrable_const _) fun u => hψb _
              exact (integrable_const (max Mψ 0)).mono'
                (ψ.continuous.comp (continuous_const.sub ((continuous_const_smul r).comp continuous_subtypeVal))).norm.aestronglyMeasurable
                (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hψb _)
          _ = ωR * max Mψ 0 := by rw [integral_const, smul_eq_mul]; rfl
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le _),
        Real.norm_of_nonneg (hb_nn m)]
      refine mul_le_mul ?_ ?_ (mul_nonneg (hb_nn m) (norm_nonneg _))
        (mul_nonneg (le_max_right _ _) (mul_nonneg (pow_nonneg hR2_pos.le _) (mul_nonneg hωR_nn (le_max_right _ _))))
      · exact mul_le_mul ((hM_H r).trans (le_max_left _ _))
          (mul_le_mul (pow_le_pow_left₀ hr_pos.le hr.2 _) hsp_le (norm_nonneg _) (pow_nonneg hR2_pos.le _))
          (mul_nonneg (pow_nonneg hr_pos.le _) (norm_nonneg _)) (le_max_right _ _)
      · exact mul_le_mul_of_nonneg_left ((hMu y).trans (le_max_left _ _)) (hb_nn m)
    · have hnot : (y, r) ∉ (dyadicCubeL d L m) ×ˢ (Set.univ : Set ℝ) := fun h => hy h.1
      rw [Set.indicator_of_notMem hnot, hu_supp m y hy, mul_zero, mul_zero, norm_zero]
  have hterm_eq : ∀ m ∈ S_W, ∀ y : Space d,
      (∫ r in Icc R₁ R₂, H₀ r * ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * (((b_m m : ℂ)) * u_m m y) =
      ∫ r in Icc R₁ R₂, (H₀ r * (((r ^ (d - 1) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere)) * (((b_m m : ℂ)) * u_m m y) := by
    intro m _ y
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    rw [sphereMeasure_integral_eq (lt_of_lt_of_le hR1_pos hr.1)]
  have hint_y : ∀ m ∈ S_W, Integrable (fun y : Space d =>
      (∫ r in Icc R₁ R₂, H₀ r * ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * (((b_m m : ℂ)) * u_m m y)) volume := by
    intro m hm
    exact (hJ_props m hm).integral_prod_left.congr (Eventually.of_forall fun y => (hterm_eq m hm y).symm)
  rw [integral_finsetSum S_W hint_y]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hswap := MeasureTheory.integral_integral_swap (f := fun y r =>
    (H₀ r * (((r ^ (d - 1) : ℝ) : ℂ) *
      ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d))
        ∂(volume : Measure (Space d)).toSphere)) * (((b_m m : ℂ)) * u_m m y)) (hJ_props m hm)
  have hl : ∫ y : Space d, (∫ r in Icc R₁ R₂, H₀ r * ∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) *
        (((b_m m : ℂ)) * u_m m y) =
      ∫ y : Space d, ∫ r in Icc R₁ R₂, (H₀ r * (((r ^ (d - 1) : ℝ) : ℂ) *
        ∫ u : Metric.sphere (0 : Space d) 1, ψ (x - y - r • (u : Space d))
          ∂(volume : Measure (Space d)).toSphere)) * (((b_m m : ℂ)) * u_m m y) :=
    integral_congr_ae (Eventually.of_forall (hterm_eq m hm))
  rw [hl, hswap]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; rw [sphereMeasure_integral_eq (lt_of_lt_of_le hR1_pos hr.1)]; ring

private lemma lemma_off_cube_decay
    (d : ℕ) (hd : 3 ≤ d)
    (hSph : ContinuousSphProp d)
    (hSig : SigmaExpansionProp d)
    {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC_ψ : 0 < C_ψ)
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1)
    (hvan_k : ∀ k : ℕ, k < d + 2 → iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ (δ_p C_off : ℝ), 0 < δ_p ∧ 0 < C_off ∧
      ∀ (L : ℝ), 1 ≤ L →
      ∀ (S_W : Finset (Fin d → ℤ)) (g : Space d → ℂ),
        Measurable g → (∃ M_g : ℝ, ∀ y, ‖g y‖ ≤ M_g) →
        (∀ y, y ∉ ⋃ m ∈ S_W, dyadicCubeL d L m → g y = 0) →
      ∀ (H₀ : ℝ → ℂ), Measurable H₀ → (∃ M_H : ℝ, ∀ r, ‖H₀ r‖ ≤ M_H) →
        let H : Space d → ℂ := fun z => H₀ ‖z‖
        let H_out : Space d → ℂ := fun z => if L < ‖z‖ then H z else 0
        (eLorentzNorm
          (fun x : Space d => ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) * H_out z) * g y)
          p q volume) ^ p ≤
          ENNReal.ofReal (C_off * L ^ (-p * δ_p)) *
            (eLorentzNorm H p q volume) ^ p *
            ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
              (ENNReal.ofReal (L ^ (-(d : ℝ))) *
                ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ)) ^ (p / 2) := by
  have hp : 0 < p := by linarith
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  set p₁ : ℝ := (p + pCrit d) / 2
  have hp_lt_p1 : p < p₁ := by dsimp only [p₁]; linarith
  have hp1_lt_pc : p₁ < pCrit d := by dsimp only [p₁]; linarith
  have hp1_gt1 : 1 < p₁ := lt_trans hp1 hp_lt_p1
  have hp1_lt2 : p₁ < 2 := lt_trans hp1_lt_pc (pCrit_lt_two hd)
  have hp1_pos : 0 < p₁ := by linarith
  obtain ⟨C_sph, hC_sph, hSph_est⟩ := hSph p₁ hp1_gt1 hp1_lt_pc ψ hvan_k
  obtain ⟨C_int, hC_int, hinterp⟩ := eLorentzNorm_marcinkiewicz_interp (p := p) (u := p₁) hp1 hp_lt_p1 hq
  obtain ⟨C_sr, hC_sr, hmult_sr⟩ := sphereMeasure_fourier_psi_bound d hd hSig hC_ψ hvan hdec
  obtain ⟨A_0, hA_0, hsingle_L1⟩ := off_cube_single_L1_bound d hd hsupp hC_sr hmult_sr
  set θ : ℝ := (1 / p - 1 / p₁) / (1 - 1 / p₁)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hp hp_lt_p1))
    (sub_pos.mpr ((div_lt_one hp1_pos).mpr hp1_gt1))
  set δ_p : ℝ := sDecay d * θ
  set ωR : ℝ := ((volume : Measure (Space d)).toSphere univ).toReal
  have hωR_pos : 0 < ωR := ENNReal.toReal_pos (sphereMeasure_univ_pos d hd).ne' (measure_lt_top _ _).ne
  set C_off : ℝ := (C_int * A_0 ^ θ * C_sph ^ (1 - θ)) ^ p * ωR⁻¹
  refine ⟨δ_p, C_off, mul_pos hs_pos hθ_pos, by positivity, ?_⟩
  intro L hL S_W g hg_meas ⟨M_g, hg_bdd⟩ hg_supp H₀ hH₀_meas ⟨M_H, hH₀_bdd⟩ H H_out
  have hL_pos : 0 < L := by linarith
  let b_m : (Fin d → ℤ) → ℝ := fun m =>
    Real.sqrt (L ^ (-(d : ℝ)) * ∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2)
  have hb_nn : ∀ m, 0 ≤ b_m m := fun _ => Real.sqrt_nonneg _
  have hg_sq_int : ∀ m, IntegrableOn (fun y : Space d => ‖g y‖ ^ 2) (dyadicCubeL d L m) volume := fun m => by
    have hvol_lt : volume (dyadicCubeL d L m) < ⊤ := by rw [volume_dyadicCubeL d hL_pos]; exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (hs := hvol_lt.ne) (C := (max M_g 0) ^ 2)).mono'
      (hg_meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hg_bdd y).trans (le_max_left _ _)) 2
  have hb_lint_eq : ∀ m, ENNReal.ofReal (b_m m) ^ p =
      (ENNReal.ofReal (L ^ (-(d : ℝ))) *
        ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ)) ^ (p / 2) := fun m => by
    have hint_nn : 0 ≤ ∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hsq_eq : ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg_sq_int m) (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun y => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hsq_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le _),
      ENNReal.ofReal_rpow_of_nonneg (hb_nn m) hp.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hL_pos.le _) hint_nn) (by positivity)]
    congr 1; simp only [b_m, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hL_pos.le _) hint_nn)]
    congr 1; ring
  let u_m : (Fin d → ℤ) → Space d → ℂ := fun m y =>
    if b_m m = 0 then 0 else ((b_m m : ℂ)⁻¹) * (dyadicCubeL d L m).indicator g y
  have hu_meas : ∀ m, Measurable (u_m m) := fun m => by
    simp only [u_m]; split_ifs
    · exact measurable_const
    · exact measurable_const.mul (hg_meas.indicator (measurableSet_dyadicCubeL d L m))
  have hu_bdd : ∀ m, ∃ Mu : ℝ, ∀ y, ‖u_m m y‖ ≤ Mu := fun m => by
    simp only [u_m]; split_ifs with h0
    · exact ⟨0, fun _ => by simp⟩
    · refine ⟨(b_m m)⁻¹ * max M_g 0, fun y => ?_⟩
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hb_nn m)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hb_nn m))
      by_cases hy : y ∈ dyadicCubeL d L m
      · rw [Set.indicator_of_mem hy]; exact (hg_bdd y).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have hu_supp : ∀ m y, y ∉ dyadicCubeL d L m → u_m m y = 0 := fun m y hy => by simp [u_m, hy]
  have hu_L2 : ∀ m, ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ (2 : ℝ) ≤ ENNReal.ofReal (L ^ d) := fun m => by
    simp only [u_m]; split_ifs with h0
    · simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    · have hb_pos : 0 < b_m m := lt_of_le_of_ne (hb_nn m) (Ne.symm h0)
      have hpt : ∀ y : Space d, ENNReal.ofReal ‖((b_m m : ℂ)⁻¹) * (dyadicCubeL d L m).indicator g y‖ ^ (2 : ℝ) =
          ENNReal.ofReal ((b_m m) ^ 2)⁻¹ * (dyadicCubeL d L m).indicator (fun z => ENNReal.ofReal ‖g z‖ ^ (2 : ℝ)) y := fun y => by
        by_cases hy : y ∈ dyadicCubeL d L m
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
            ENNReal.ofReal_mul (inv_nonneg.mpr hb_pos.le),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hb_pos.le) (by norm_num),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
        · simp [hy, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (measurableSet_dyadicCubeL d L m)]
      have hsq_eq : ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hg_sq_int m) (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun y => ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hsq_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbm_sq : (b_m m) ^ 2 = L ^ (-(d : ℝ)) * ∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2 :=
        Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hL_pos.le _) (integral_nonneg fun _ => sq_nonneg _))
      have hint_pos : 0 < ∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2 := by
        by_contra hle; push Not at hle
        have h0' : ∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2 = 0 := le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
        exact (sq_pos_of_pos hb_pos).ne' (by rw [hbm_sq, h0', mul_zero])
      rw [hbm_sq, mul_inv, Real.rpow_neg hL_pos.le, Real.rpow_natCast, inv_inv]
      field_simp [hint_pos.ne']; exact le_rfl
  have hu_Lp1 : ∀ m, ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁ ≤ ENNReal.ofReal (L ^ d) := fun m => by
    have h2p1_pos : 0 < 2 - p₁ := sub_pos.mpr hp1_lt2
    have hconj : (2 / p₁).HolderConjugate (2 / (2 - p₁)) := Real.holderConjugate_iff.mpr
      ⟨(one_lt_div hp1_pos).mpr hp1_lt2, by field_simp [hp1_pos.ne', h2p1_pos.ne']; ring⟩
    have hpt : ∀ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁ =
        (ENNReal.ofReal ‖u_m m y‖ ^ p₁) * (dyadicCubeL d L m).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
      by_cases hy : y ∈ dyadicCubeL d L m
      · simp [hy]
      · simp [hu_supp m y hy, ENNReal.zero_rpow_of_pos hp1_pos]
    have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      ((ENNReal.continuous_ofReal.measurable.comp (hu_meas m).norm).pow_const p₁).aemeasurable
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_dyadicCubeL d L m)).aemeasurable
    have h1 : ∫⁻ y : Space d, (ENNReal.ofReal ‖u_m m y‖ ^ p₁) ^ (2 / p₁) =
        ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ (2 : ℝ) :=
      lintegral_congr fun y => by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp1_pos.ne']
    have h2 : ∫⁻ y : Space d, ((dyadicCubeL d L m).indicator (fun _ => (1 : ℝ≥0∞)) y) ^ (2 / (2 - p₁)) =
        ENNReal.ofReal (L ^ d) := by
      have hind : ∀ y : Space d, ((dyadicCubeL d L m).indicator (fun _ => (1 : ℝ≥0∞)) y) ^ (2 / (2 - p₁)) =
          (dyadicCubeL d L m).indicator (fun _ => (1 : ℝ≥0∞)) y := fun y => by
        by_cases hy : y ∈ dyadicCubeL d L m
        · rw [Set.indicator_of_mem hy, ENNReal.one_rpow]
        · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (div_pos (by norm_num) h2p1_pos)]
      simp_rw [hind]; rw [lintegral_indicator (measurableSet_dyadicCubeL d L m), setLIntegral_const, one_mul,
        volume_dyadicCubeL d hL_pos]
    have hlhs : ∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ p₁ =
        ∫⁻ y : Space d, (fun z => ENNReal.ofReal ‖u_m m z‖ ^ p₁) y *
          (dyadicCubeL d L m).indicator (fun _ => (1 : ℝ≥0∞)) y := lintegral_congr hpt
    rw [hlhs]
    refine hho.trans ?_
    change (∫⁻ y : Space d, (ENNReal.ofReal ‖u_m m y‖ ^ p₁) ^ (2 / p₁)) ^ (1 / (2 / p₁)) *
        (∫⁻ y : Space d, ((dyadicCubeL d L m).indicator (fun _ => (1 : ℝ≥0∞)) y) ^ (2 / (2 - p₁))) ^
          (1 / (2 / (2 - p₁))) ≤ ENNReal.ofReal (L ^ d)
    rw [h1, h2]
    have he1 : 0 ≤ 1 / (2 / p₁) := by positivity
    have he2 : 0 ≤ 1 / (2 / (2 - p₁)) := div_nonneg zero_le_one (div_nonneg (by norm_num) h2p1_pos.le)
    calc (∫⁻ y : Space d, ENNReal.ofReal ‖u_m m y‖ ^ (2 : ℝ)) ^ (1 / (2 / p₁)) *
          (ENNReal.ofReal (L ^ d)) ^ (1 / (2 / (2 - p₁)))
        ≤ (ENNReal.ofReal (L ^ d)) ^ (1 / (2 / p₁)) * (ENNReal.ofReal (L ^ d)) ^ (1 / (2 / (2 - p₁))) :=
          mul_le_mul (ENNReal.rpow_le_rpow (hu_L2 m) he1) le_rfl zero_le zero_le
      _ = ENNReal.ofReal (L ^ d) := by
          rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr (pow_pos hL_pos d)).ne' ENNReal.ofReal_ne_top]
          have hexp : 1 / (2 / p₁) + 1 / (2 / (2 - p₁)) = 1 := by field_simp; ring
          rw [hexp, ENNReal.rpow_one]
  have hg_ae_sum : g =ᵐ[volume] fun y => ∑ m ∈ S_W, ((b_m m : ℂ)) * u_m m y := by
    have hzero_m : ∀ m ∈ S_W, b_m m = 0 → ∀ᵐ y ∂volume, y ∈ dyadicCubeL d L m → g y = 0 := by
      intro m _ hb0
      have hint0 : ∫ y in dyadicCubeL d L m, ‖g y‖ ^ 2 = 0 := by
        have h1 : (b_m m) ^ 2 = 0 := by rw [hb0]; ring
        rw [Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hL_pos.le _) (integral_nonneg fun _ => sq_nonneg _))] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Real.rpow_pos_of_pos hL_pos _).ne'
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hg_sq_int m)).mp hint0
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_dyadicCubeL d L m)] at hae0
      filter_upwards [hae0] with y hy hmem
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hy hmem))
    have hall : ∀ᵐ y ∂volume, ∀ m ∈ S_W, b_m m = 0 → y ∈ dyadicCubeL d L m → g y = 0 :=
      (ae_ball_iff S_W.countable_toSet).mpr fun m hm => by
        by_cases hb0 : b_m m = 0
        · exact (hzero_m m hm hb0).mono fun y hy _ => hy
        · exact Eventually.of_forall fun _ h => absurd h hb0
    filter_upwards [hall] with y hy
    by_cases hmem : y ∈ ⋃ m ∈ S_W, dyadicCubeL d L m
    · simp only [Set.mem_iUnion] at hmem; obtain ⟨m, hmS, hym⟩ := hmem
      rw [Finset.sum_eq_single m]
      · simp only [u_m]; split_ifs with hb0
        · rw [mul_zero]; exact hy m hmS hb0 hym
        · rw [Set.indicator_of_mem hym, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb0), one_mul]
      · intro j _ hjm
        simp [hu_supp j y (Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d hL_pos hjm.symm) hym)]
      · intro hnot; exact absurd hmS hnot
    · rw [hg_supp y hmem]; symm; refine Finset.sum_eq_zero fun m hmS => ?_
      simp [hu_supp m y fun hym => hmem (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmS, hym⟩⟩)]
  -- Truncation `N : ℕ`
  let R₁ : ℕ → ℝ := fun N => L + ((N : ℝ) + 1)⁻¹
  let R₂ : ℕ → ℝ := fun N => L + (N : ℝ) + 2
  have hR_pos : ∀ N : ℕ, 0 < R₁ N ∧ L < R₁ N ∧ R₁ N < R₂ N := fun N => by
    have hinv : 0 < ((N : ℝ) + 1)⁻¹ := by positivity
    have hle1 : ((N : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    refine ⟨by dsimp only [R₁]; linarith, by dsimp only [R₁]; linarith, by dsimp only [R₁, R₂]; linarith⟩
  let H_N : ℕ → Space d → ℂ := fun N z => if R₁ N ≤ ‖z‖ ∧ ‖z‖ ≤ R₂ N then H z else 0
  let F_N : ℕ → Space d → ℂ := fun N x => ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) * H_N N z) * g y
  have hFN_bound : ∀ N : ℕ,
      eLorentzNorm (F_N N) p q volume ≤
        (ENNReal.ofReal (C_off * L ^ (-p * δ_p)) * (eLorentzNorm H p q volume) ^ p *
          ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
            (ENNReal.ofReal (L ^ (-(d : ℝ))) *
              ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p) := by
    intro N
    obtain ⟨hR1_pos, hL_R1, hR1_R2⟩ := hR_pos N
    have htr := off_cube_trunc_bound d hd hp1 hp_lt_p1 hp1_lt2 hq hA_0 hC_sph hC_int
      hSph_est (fun {α β} _ _ {μ ν} _ _ {A B} hA hB 𝒜 hm hs h1 hu {F} hF hi hb =>
        hinterp hA hB 𝒜 hm hs h1 hu hF hi hb)
      hL hL_R1 hR1_R2 S_W b_m hb_nn u_m hu_meas hu_bdd hu_supp hu_Lp1
      (fun m _ r hrL => hsingle_L1 L r hL hrL m (u_m m) (hu_meas m) (hu_bdd m) (hu_supp m) (hu_L2 m))
      H₀ hH₀_meas ⟨M_H, hH₀_bdd⟩
    have heq_FN : F_N N = fun x => ∑ m ∈ S_W, ∫ r in Icc (R₁ N) (R₂ N), (H₀ r * (b_m m : ℂ)) *
        ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * u_m m y :=
      funext fun x => off_cube_trunc_eq_sum d hd ψ hL_pos hR1_pos hR1_R2 S_W g b_m hb_nn u_m
        hu_meas hu_bdd hu_supp hg_ae_sum H₀ hH₀_meas ⟨M_H, hH₀_bdd⟩ x
    rw [heq_FN]
    refine htr.trans_eq ?_
    congr 1; simp_rw [← hb_lint_eq]; dsimp only [C_off, δ_p, θ, ωR, H]
  -- Pointwise DCT as `N → ∞` + Fatou
  have hlim : ∀ x : Space d,
      Tendsto (fun N : ℕ => F_N N x) atTop
        (𝓝 (∫ y : Space d, (∫ z : Space d, ψ (x - y - z) * H_out z) * g y)) := by
    intro x
    have hinner_lim : ∀ y : Space d,
        Tendsto (fun N : ℕ => ∫ z : Space d, ψ (x - y - z) * H_N N z) atTop
          (𝓝 (∫ z : Space d, ψ (x - y - z) * H_out z)) := by
      intro y
      refine tendsto_integral_of_dominated_convergence (bound := fun z => ‖ψ (x - y - z)‖ * max M_H 0)
        (fun N => ((ψ.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          ((hH₀_meas.comp continuous_norm.measurable).ite
            ((measurableSet_le measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)) measurable_const)).aestronglyMeasurable)
        (((ψ.integrable (μ := volume)).comp_sub_left (x - y)).norm.mul_const (max M_H 0))
        (fun N => Eventually.of_forall fun z => by
          rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simp only [H_N]; split_ifs
          · exact (hH₀_bdd ‖z‖).trans (le_max_left _ _)
          · rw [norm_zero]; exact le_max_right _ _)
        (Eventually.of_forall fun z => ?_)
      by_cases hz : L < ‖z‖
      · obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((‖z‖ - L)⁻¹)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (‖z‖ - L)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun N hN => ?_⟩)
        have h1 : R₁ N ≤ ‖z‖ := by
          have hlt : (‖z‖ - L)⁻¹ < (N : ℝ) + 1 := by
            have : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
            linarith
          have hinv := (inv_lt_comm₀ (by positivity) (sub_pos.mpr hz)).mpr hlt
          dsimp only [R₁]; linarith
        have h2 : ‖z‖ ≤ R₂ N := by
          have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
          dsimp only [R₂]; linarith
        simp only [H_out, hz, ite_true, H_N, h1, h2, and_self]
      · have hconst : ∀ N : ℕ, ψ (x - y - z) * H_N N z = ψ (x - y - z) * H_out z := fun N => by
          have hnot : ¬ (R₁ N ≤ ‖z‖ ∧ ‖z‖ ≤ R₂ N) := fun h => hz (lt_of_lt_of_le (hR_pos N).2.1 h.1)
          simp [H_N, H_out, hz, hnot]
        simp_rw [hconst]; exact tendsto_const_nhds
    set M_int : ℝ := (∫ w : Space d, ‖ψ w‖) * max M_H 0
    have hU_meas : MeasurableSet (⋃ m ∈ S_W, dyadicCubeL d L m) :=
      MeasurableSet.biUnion S_W.countable_toSet fun m _ => measurableSet_dyadicCubeL d L m
    have hU_fin : volume (⋃ m ∈ S_W, dyadicCubeL d L m) < ⊤ :=
      lt_of_le_of_lt (measure_biUnion_finset_le S_W _)
        (ENNReal.sum_lt_top.mpr fun m _ => by rw [volume_dyadicCubeL d hL_pos]; exact ENNReal.ofReal_lt_top)
    have houter_meas : ∀ N : ℕ, AEStronglyMeasurable (fun y : Space d => (∫ z : Space d, ψ (x - y - z) * H_N N z) * g y) volume := by
      intro N
      have hsm : StronglyMeasurable (fun p : Space d × Space d => ψ (x - p.1 - p.2) * H_N N p.2) :=
        (ψ.continuous.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).stronglyMeasurable.mul
          (((hH₀_meas.comp continuous_norm.measurable).ite
            ((measurableSet_le measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)) measurable_const).comp measurable_snd).stronglyMeasurable
      exact hsm.integral_prod_right'.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence
      (bound := (⋃ m ∈ S_W, dyadicCubeL d L m).indicator (fun _ => M_int * max M_g 0))
      houter_meas
      ((integrable_indicator_iff hU_meas).mpr (integrableOn_const (hs := hU_fin.ne)))
      (fun N => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => (hinner_lim y).mul_const (g y))
    by_cases hy : y ∈ ⋃ m ∈ S_W, dyadicCubeL d L m
    · rw [Set.indicator_of_mem hy, norm_mul]
      refine mul_le_mul ?_ ((hg_bdd y).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      calc ‖∫ z : Space d, ψ (x - y - z) * H_N N z‖
          ≤ ∫ z : Space d, ‖ψ (x - y - z) * H_N N z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : Space d, ‖ψ (x - y - z)‖ * max M_H 0 := by
            have hbound_int : Integrable (fun z : Space d => ‖ψ (x - y - z)‖ * max M_H 0) volume :=
              ((ψ.integrable (μ := volume)).comp_sub_left (x - y)).norm.mul_const _
            refine integral_mono ?_ hbound_int fun z => ?_
            · refine hbound_int.mono' ?_ (Eventually.of_forall fun z => ?_)
              · exact ((ψ.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
                  ((hH₀_meas.comp continuous_norm.measurable).ite
                    ((measurableSet_le measurable_const continuous_norm.measurable).inter
                      (measurableSet_le continuous_norm.measurable measurable_const)) measurable_const)).norm.aestronglyMeasurable
              · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                simp only [H_N]; split_ifs
                · exact (hH₀_bdd ‖z‖).trans (le_max_left _ _)
                · rw [norm_zero]; exact le_max_right _ _
            · rw [norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simp only [H_N]; split_ifs
              · exact (hH₀_bdd ‖z‖).trans (le_max_left _ _)
              · rw [norm_zero]; exact le_max_right _ _
        _ = M_int := by
            rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (μ := volume) (fun w => ‖ψ w‖) (x - y)]
    · rw [Set.indicator_of_notMem hy, hg_supp y hy, mul_zero, norm_zero]
  have hfatou := eLorentzNorm_le_of_tendsto_ae hp q (Eventually.of_forall hlim) hFN_bound
  calc (eLorentzNorm (fun x : Space d => ∫ y : Space d, (∫ z : Space d, ψ (x - y - z) * H_out z) * g y) p q volume) ^ p
      ≤ ((ENNReal.ofReal (C_off * L ^ (-p * δ_p)) * (eLorentzNorm H p q volume) ^ p *
          ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
            (ENNReal.ofReal (L ^ (-(d : ℝ))) *
              ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hfatou hp.le
    _ = ENNReal.ofReal (C_off * L ^ (-p * δ_p)) * (eLorentzNorm H p q volume) ^ p *
          ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
            (ENNReal.ofReal (L ^ (-(d : ℝ))) *
              ∫⁻ y in dyadicCubeL d L m, ENNReal.ofReal ‖g y‖ ^ (2 : ℝ)) ^ (p / 2) := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-! ### Lemma 9.2(b): Calderón–Zygmund Dyadic Cube-Averaged Square Function Bound -/

private lemma fourierTransform_betaCheckDil {d : ℕ} (β : SchwartzMap (Space d) ℂ) (k : ℤ) (ξ : Space d) :
    fourierTransform (psiDil (𝓕⁻ β) k) ξ = β (((2 : ℝ) ^ (-k)) • ξ) := by
  rw [fourierTransform_psiDil (𝓕⁻ β) k ξ, fourierTransform_eq_fourier]
  let g : 𝓢(Space d, ℂ) := 𝓕⁻ β
  have h1 : FourierTransform.fourier (fun x => g x) (((2 : ℝ) ^ (-k)) • ξ) =
      (𝓕 g) (((2 : ℝ) ^ (-k)) • ξ) := (congrFun (SchwartzMap.fourier_coe g) (((2 : ℝ) ^ (-k)) • ξ)).symm
  change FourierTransform.fourier (fun x => g x) (((2 : ℝ) ^ (-k)) • ξ) = _
  rw [h1]
  change (𝓕 (𝓕⁻ β)) (((2 : ℝ) ^ (-k)) • ξ) = _
  rw [FourierInvPair.fourier_fourierInv_eq]

private lemma sqFnK_measurable {d : ℕ} (β : SchwartzMap (Space d) ℂ) (K : ℕ)
    {h : Space d → ℂ} (hh : Measurable h) : Measurable (sqFnK β K h) := by
  unfold sqFnK
  refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ => ?_)
  have hsm_conv : StronglyMeasurable (fun q : Space d × Space d =>
      ∫ y : Space d, psiDil (𝓕⁻ β) k (q.1 + ((2 : ℝ) ^ (-k)) • q.2 - y) * h y) := by
    have hc1 : Continuous (fun p : (Space d × Space d) × Space d => p.1.1 + ((2 : ℝ) ^ (-k)) • p.1.2 - p.2) :=
      ((continuous_fst.comp continuous_fst).add
        (continuous_const_smul _ |>.comp (continuous_snd.comp continuous_fst))).sub continuous_snd
    have hcψ : Continuous (fun p : (Space d × Space d) × Space d =>
        psiDil (𝓕⁻ β) k (p.1.1 + ((2 : ℝ) ^ (-k)) • p.1.2 - p.2)) :=
      continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp hc1))
    exact (hcψ.stronglyMeasurable.mul (hh.comp measurable_snd).stronglyMeasurable).integral_prod_right'
  exact (hsm_conv.norm.pow 2).integral_prod_right'.measurable

private lemma sqFnK_subadditive {d : ℕ} (β : SchwartzMap (Space d) ℂ) (K : ℕ)
    {h₁ h₂ : Space d → ℂ} (hh₁_m : Measurable h₁) (hh₂_m : Measurable h₂)
    (hh₁ : Integrable h₁ volume) (hh₂ : Integrable h₂ volume) (x : Space d) :
    sqFnK β K (fun y => h₁ y + h₂ y) x ≤ sqFnK β K h₁ x + sqFnK β K h₂ x := by
  obtain ⟨Mβ, hMβ⟩ := (𝓕⁻ β).decay' 0 0
  have hβ_bdd : ∀ w : Space d, ‖(𝓕⁻ β) w‖ ≤ max Mβ 0 := fun w => by
    have h := hMβ w; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h.trans (le_max_left _ _)
  let a : ℤ → Space d → ℝ := fun k z => ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h₁ y‖
  let b : ℤ → Space d → ℝ := fun k z => ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h₂ y‖
  have hconv_add : ∀ k : ℤ, ∀ z : Space d,
      ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * (h₁ y + h₂ y)‖ ≤ a k z + b k z := by
    intro k z
    have hint_f : ∀ (h : Space d → ℂ), Integrable h volume →
        Integrable (fun y : Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y) volume := by
      intro h hh
      have hc : Continuous (fun y : Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y)) :=
        continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp (continuous_const.sub continuous_id)))
      refine (hh.norm.const_mul (((2 : ℝ) ^ k) ^ d * max Mβ 0)).mono'
        (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simp only [psiDil, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le d)]
      exact mul_le_mul_of_nonneg_left (hβ_bdd _) (by positivity)
    simp_rw [mul_add]
    rw [integral_add (hint_f h₁ hh₁) (hint_f h₂ hh₂)]
    exact norm_add_le _ _
  -- Integrability of `a k z`, `b k z`, `(a k z)^2`, `(b k z)^2`, `a k z * b k z` on `unitBox d` (bounded on finite-volume box!)
  have hbox_fin : volume (unitBox d) < ⊤ := by rw [volume_unitBox]; exact ENNReal.ofReal_lt_top
  have hbdd_conv : ∀ (h : Space d → ℂ), Measurable h → Integrable h volume → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧
        StronglyMeasurable (fun z : Space d => ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖) ∧
        ∀ z : Space d, ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ≤ C := by
    intro h hhm hh k
    refine ⟨((2 : ℝ) ^ k) ^ d * max Mβ 0 * ∫ y : Space d, ‖h y‖,
      mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _), ?_, fun z => ?_⟩
    · have hc : Continuous (fun p : Space d × Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • p.1 - p.2)) :=
        continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp
          ((continuous_const.add (continuous_const_smul _ |>.comp continuous_fst)).sub continuous_snd)))
      exact (hc.stronglyMeasurable.mul (hhm.comp measurable_snd).stronglyMeasurable).integral_prod_right'.norm
    · refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∀ y : Space d, ‖psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ≤
          (((2 : ℝ) ^ k) ^ d * max Mβ 0) * ‖h y‖ := fun y => by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simp only [psiDil, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le d)]
        exact mul_le_mul_of_nonneg_left (hβ_bdd _) (by positivity)
      have hc : Continuous (fun y : Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y)) :=
        continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp (continuous_const.sub continuous_id)))
      have hint_l : Integrable (fun y : Space d => ‖psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖) volume :=
        (hh.norm.const_mul _).mono' (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable).norm
          (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle y)
      calc ∫ y : Space d, ‖psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖
          ≤ ∫ y : Space d, (((2 : ℝ) ^ k) ^ d * max Mβ 0) * ‖h y‖ := integral_mono hint_l (hh.norm.const_mul _) hle
        _ = _ := integral_const_mul _ _
  let I_K := Finset.Icc (-(K : ℤ)) (K : ℤ)
  set A2 : ℝ := ∑ k ∈ I_K, ∫ z in unitBox d, (a k z) ^ 2
  set B2 : ℝ := ∑ k ∈ I_K, ∫ z in unitBox d, (b k z) ^ 2
  set AB : ℝ := ∑ k ∈ I_K, ∫ z in unitBox d, a k z * b k z
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hAB_cs : AB ^ 2 ≤ A2 * B2 := by
    -- Elementary discriminant argument: `∀ t : ℝ, 0 ≤ t^2 * A2 + 2 * t * AB + B2`!
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A2 + 2 * t * AB + B2 := by
      intro t
      have hterm : ∀ k ∈ I_K,
          0 ≤ t ^ 2 * (∫ z in unitBox d, (a k z) ^ 2) + 2 * t * (∫ z in unitBox d, a k z * b k z) +
            ∫ z in unitBox d, (b k z) ^ 2 := by
        intro k _
        obtain ⟨Ca, hCa, hma, hba⟩ := hbdd_conv h₁ hh₁_m hh₁ k
        obtain ⟨Cb, hCb, hmb, hbb⟩ := hbdd_conv h₂ hh₂_m hh₂ k
        have hint_a2 : IntegrableOn (fun z => (a k z) ^ 2) (unitBox d) volume :=
          (integrableOn_const (hs := hbox_fin.ne) (C := Ca ^ 2)).mono' (hma.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hba z) 2)
        have hint_b2 : IntegrableOn (fun z => (b k z) ^ 2) (unitBox d) volume :=
          (integrableOn_const (hs := hbox_fin.ne) (C := Cb ^ 2)).mono' (hmb.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbb z) 2)
        have hint_ab : IntegrableOn (fun z => a k z * b k z) (unitBox d) volume :=
          (integrableOn_const (hs := hbox_fin.ne) (C := Ca * Cb)).mono' (hma.mul hmb).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact mul_le_mul (hba z) (hbb z) (norm_nonneg _) hCa)
        have h12 : IntegrableOn (fun z => t ^ 2 * (a k z) ^ 2 + 2 * t * (a k z * b k z)) (unitBox d) volume :=
          (hint_a2.const_mul (t ^ 2)).add (hint_ab.const_mul (2 * t))
        have heq_int : ∫ z in unitBox d, (t ^ 2 * (a k z) ^ 2 + 2 * t * (a k z * b k z) + (b k z) ^ 2) =
            t ^ 2 * (∫ z in unitBox d, (a k z) ^ 2) + 2 * t * (∫ z in unitBox d, a k z * b k z) +
              ∫ z in unitBox d, (b k z) ^ 2 := by
          rw [integral_add h12 hint_b2, integral_add (hint_a2.const_mul _) (hint_ab.const_mul _),
            integral_const_mul, integral_const_mul]
        rw [← heq_int]
        refine integral_nonneg fun z => ?_
        have : t ^ 2 * (a k z) ^ 2 + 2 * t * (a k z * b k z) + (b k z) ^ 2 = (t * a k z + b k z) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      have hsum := Finset.sum_nonneg hterm
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      exact hsum
    by_cases hA0 : A2 = 0
    · have hAB0 : AB = 0 := by
        by_contra hne
        have h1 := hquad (- (B2 + 1) / (2 * AB))
        rw [hA0, mul_zero, zero_add] at h1
        have : 2 * (-(B2 + 1) / (2 * AB)) * AB = -(B2 + 1) := by field_simp [hne]
        linarith
      rw [hAB0, hA0]; norm_num
    · have hA_pos : 0 < A2 := lt_of_le_of_ne hA2_nn (Ne.symm hA0)
      have h1 := hquad (-AB / A2)
      have h2 : (-AB / A2) ^ 2 * A2 + 2 * (-AB / A2) * AB + B2 = (A2 * B2 - AB ^ 2) / A2 := by
        field_simp [hA_pos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
  have hAB_le : AB ≤ Real.sqrt A2 * Real.sqrt B2 := by
    have h1 : AB ^ 2 ≤ (Real.sqrt A2 * Real.sqrt B2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA2_nn, Real.sq_sqrt hB2_nn]; exact hAB_cs
    exact le_of_sq_le_sq h1 (by positivity)
  have hsum_le : ∑ k ∈ I_K, ∫ z in unitBox d,
      ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * (h₁ y + h₂ y)‖ ^ 2 ≤
      A2 + 2 * AB + B2 := by
    have hterm : ∀ k ∈ I_K,
        ∫ z in unitBox d, ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * (h₁ y + h₂ y)‖ ^ 2 ≤
          (∫ z in unitBox d, (a k z) ^ 2) + 2 * (∫ z in unitBox d, a k z * b k z) +
          ∫ z in unitBox d, (b k z) ^ 2 := by
      intro k _
      obtain ⟨Ca, hCa, hma, hba⟩ := hbdd_conv h₁ hh₁_m hh₁ k
      obtain ⟨Cb, hCb, hmb, hbb⟩ := hbdd_conv h₂ hh₂_m hh₂ k
      obtain ⟨Cs, _, hms, hbs⟩ := hbdd_conv (fun y => h₁ y + h₂ y) (hh₁_m.add hh₂_m) (hh₁.add hh₂) k
      have hint_s2 : IntegrableOn (fun z => ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * (h₁ y + h₂ y)‖ ^ 2)
          (unitBox d) volume :=
        (integrableOn_const (hs := hbox_fin.ne) (C := Cs ^ 2)).mono' (hms.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbs z) 2)
      have hint_a2 : IntegrableOn (fun z => (a k z) ^ 2) (unitBox d) volume :=
        (integrableOn_const (hs := hbox_fin.ne) (C := Ca ^ 2)).mono' (hma.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hba z) 2)
      have hint_b2 : IntegrableOn (fun z => (b k z) ^ 2) (unitBox d) volume :=
        (integrableOn_const (hs := hbox_fin.ne) (C := Cb ^ 2)).mono' (hmb.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbb z) 2)
      have hint_ab : IntegrableOn (fun z => a k z * b k z) (unitBox d) volume :=
        (integrableOn_const (hs := hbox_fin.ne) (C := Ca * Cb)).mono' (hma.mul hmb).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact mul_le_mul (hba z) (hbb z) (norm_nonneg _) hCa)
      have h12 : IntegrableOn (fun z => (a k z) ^ 2 + 2 * (a k z * b k z)) (unitBox d) volume :=
        hint_a2.add (hint_ab.const_mul 2)
      have heq_rhs : ∫ z in unitBox d, ((a k z) ^ 2 + 2 * (a k z * b k z) + (b k z) ^ 2) =
          (∫ z in unitBox d, (a k z) ^ 2) + 2 * (∫ z in unitBox d, a k z * b k z) +
          ∫ z in unitBox d, (b k z) ^ 2 := by
        rw [integral_add h12 hint_b2, integral_add hint_a2 (hint_ab.const_mul _), integral_const_mul]
      rw [← heq_rhs]
      refine integral_mono hint_s2 (h12.add hint_b2) fun z => ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hconv_add k z) 2
      linarith [show (a k z + b k z) ^ 2 = (a k z) ^ 2 + 2 * (a k z * b k z) + (b k z) ^ 2 by ring]
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  unfold sqFnK
  have hle_sq : A2 + 2 * AB + B2 ≤ (Real.sqrt A2 + Real.sqrt B2) ^ 2 := by
    have : (Real.sqrt A2 + Real.sqrt B2) ^ 2 = A2 + 2 * (Real.sqrt A2 * Real.sqrt B2) + B2 := by
      rw [add_sq, Real.sq_sqrt hA2_nn, Real.sq_sqrt hB2_nn]; ring
    linarith
  calc Real.sqrt (∑ k ∈ I_K, ∫ z in unitBox d,
          ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * (h₁ y + h₂ y)‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt A2 + Real.sqrt B2) ^ 2) := Real.sqrt_le_sqrt (hsum_le.trans hle_sq)
    _ = Real.sqrt A2 + Real.sqrt B2 := Real.sqrt_sq (by positivity)

private lemma sqFnK_strong2 {d : ℕ} (β : SchwartzMap (Space d) ℂ)
    (hβ_supp : tsupport (fun ξ => β ξ) ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}) :
    ∃ B_2 : ℝ, 0 < B_2 ∧
      ∀ (K : ℕ) (h : Space d → ℂ), Measurable h → Integrable h volume → MemLp h 2 volume →
        ∫⁻ x : Space d, ENNReal.ofReal (sqFnK β K h x) ^ (2 : ℝ) ≤
          ENNReal.ofReal (B_2 ^ 2) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ ^ (2 : ℝ) := by
  obtain ⟨B_β, hB_β, hB_ov⟩ := beta_dyadic_overlap_bound β hβ_supp
  set B_2 : ℝ := Real.sqrt ((2 : ℝ) ^ d * B_β)
  refine ⟨B_2, Real.sqrt_pos.mpr (by positivity), fun K h hh_m hh_int hh_l2 => ?_⟩
  let I_K := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsq_pt : ∀ x : Space d, ENNReal.ofReal (sqFnK β K h x) ^ (2 : ℝ) =
      ∑ k ∈ I_K, ∫⁻ z in unitBox d,
        ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ (2 : ℝ) := by
    intro x
    have hnn : 0 ≤ ∑ k ∈ I_K, ∫ z in unitBox d,
        ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sqFnK,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hnn,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨Mβ, hMβ⟩ := (𝓕⁻ β).decay' 0 0
    have hβb : ∀ w : Space d, ‖(𝓕⁻ β) w‖ ≤ max Mβ 0 := fun w => by
      have h0 := hMβ w; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0; exact h0.trans (le_max_left _ _)
    have hbox_fin : volume (unitBox d) < ⊤ := by rw [volume_unitBox]; exact ENNReal.ofReal_lt_top
    have hc : Continuous (fun p : Space d × Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • p.1 - p.2)) :=
      continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp
        ((continuous_const.add (continuous_const_smul _ |>.comp continuous_fst)).sub continuous_snd)))
    have hsm := ((hc.stronglyMeasurable.mul (hh_m.comp measurable_snd).stronglyMeasurable).integral_prod_right' (ν := volume)).norm
    have hC_int : IntegrableOn (fun z : Space d =>
        ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ 2) (unitBox d) volume := by
      refine (integrableOn_const (hs := hbox_fin.ne)
        (C := (((2 : ℝ) ^ k) ^ d * max Mβ 0 * ∫ y : Space d, ‖h y‖) ^ 2)).mono'
        (hsm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans ?_) 2
      have hle : ∀ y : Space d, ‖psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ≤
          (((2 : ℝ) ^ k) ^ d * max Mβ 0) * ‖h y‖ := fun y => by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simp only [psiDil, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le d)]
        exact mul_le_mul_of_nonneg_left (hβb _) (by positivity)
      have hcz : Continuous (fun y : Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y)) :=
        continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp (continuous_const.sub continuous_id)))
      have hint_l : Integrable (fun y : Space d => ‖psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖) volume :=
        (hh_int.norm.const_mul _).mono' (hcz.aestronglyMeasurable.mul hh_int.aestronglyMeasurable).norm
          (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle y)
      exact (integral_mono hint_l (hh_int.norm.const_mul _) hle).trans_eq (integral_const_mul _ _)
    rw [ofReal_integral_eq_lintegral_ofReal hC_int (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun z => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hsq_pt]
  have hsum_lint : ∀ (s : Finset ℤ) (G : ℤ → Space d → ℝ≥0∞), (∀ k ∈ s, Measurable (G k)) →
      ∫⁻ x : Space d, ∑ k ∈ s, G k x = ∑ k ∈ s, ∫⁻ x : Space d, G k x := by
    intro s G hG; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hG a (Finset.mem_insert_self a s)),
        ih fun k hk => hG k (Finset.mem_insert_of_mem hk)]
  have hm_pair : ∀ k : ℤ, Measurable (Function.uncurry fun x z : Space d =>
      ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ (2 : ℝ)) := fun k => by
    have hc1 : Continuous (fun p : (Space d × Space d) × Space d => p.1.1 + ((2 : ℝ) ^ (-k)) • p.1.2 - p.2) :=
      ((continuous_fst.comp continuous_fst).add
        (continuous_const_smul _ |>.comp (continuous_snd.comp continuous_fst))).sub continuous_snd
    have hcψ : Continuous (fun p : (Space d × Space d) × Space d =>
        psiDil (𝓕⁻ β) k (p.1.1 + ((2 : ℝ) ^ (-k)) • p.1.2 - p.2)) :=
      continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp hc1))
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((hcψ.stronglyMeasurable.mul (hh_m.comp measurable_snd).stronglyMeasurable).integral_prod_right'.measurable.norm)).pow_const 2
  rw [hsum_lint I_K (fun k x => ∫⁻ z in unitBox d,
      ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ (2 : ℝ))
    fun k _ => (hm_pair k).lintegral_prod_right']
  have hterm_pl : ∀ k : ℤ,
      ∫⁻ x : Space d, ∫⁻ z in unitBox d,
        ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ (2 : ℝ) =
      ENNReal.ofReal ((2 : ℝ) ^ d) *
        ∫⁻ ξ : Space d, ENNReal.ofReal ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform h ξ‖ ^ (2 : ℝ) := by
    intro k
    rw [lintegral_lintegral_swap (hm_pair k).aemeasurable]
    have hshift : ∀ z : Space d,
        ∫⁻ x : Space d, ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * h y‖ ^ (2 : ℝ) =
        ∫⁻ x : Space d, ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * h y‖ ^ (2 : ℝ) := fun z => by
      exact MeasureTheory.lintegral_add_right_eq_self
        (fun w => ENNReal.ofReal ‖∫ y : Space d, psiDil (𝓕⁻ β) k (w - y) * h y‖ ^ (2 : ℝ))
        (((2 : ℝ) ^ (-k)) • z)
    simp_rw [hshift]
    rw [setLIntegral_const, volume_unitBox, mul_comm]
    congr 1
    have hconv1 := integrable_conv (psiDil_integrable (𝓕⁻ β) k) hh_int
    have hconv2 := memLp_two_conv (psiDil_integrable (𝓕⁻ β) k) hh_int hh_l2
    rw [← plancherel_lintegral_sq hconv1 hconv2]
    refine lintegral_congr fun ξ => ?_
    rw [fourierTransform_conv_eq_mul (psiDil_integrable (𝓕⁻ β) k) hh_int ξ,
      fourierTransform_betaCheckDil β k ξ]
  simp_rw [hterm_pl]
  rw [← Finset.mul_sum]
  have hsum_ξ : ∑ k ∈ I_K, ∫⁻ ξ : Space d, ENNReal.ofReal ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform h ξ‖ ^ (2 : ℝ) =
      ∫⁻ ξ : Space d, ∑ k ∈ I_K, ENNReal.ofReal ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform h ξ‖ ^ (2 : ℝ) := by
    symm
    refine hsum_lint I_K _ fun k _ => ?_
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((β.continuous.comp (continuous_const_smul _)).mul (continuous_fourierTransform hh_int)).norm.measurable).pow_const 2
  rw [hsum_ξ]
  have hpt_ξ : ∀ ξ : Space d,
      ∑ k ∈ I_K, ENNReal.ofReal ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform h ξ‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal B_β * ENNReal.ofReal ‖fourierTransform h ξ‖ ^ (2 : ℝ) := fun ξ => by
    have hpow2 : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r hr => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow hr]
    simp_rw [norm_mul, hpow2 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, hpow2 _ (norm_nonneg _)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hB_ov I_K ξ)) le_rfl zero_le zero_le
  calc ENNReal.ofReal ((2 : ℝ) ^ d) *
        ∫⁻ ξ : Space d, ∑ k ∈ I_K, ENNReal.ofReal ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform h ξ‖ ^ (2 : ℝ)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ d) *
          ∫⁻ ξ : Space d, ENNReal.ofReal B_β * ENNReal.ofReal ‖fourierTransform h ξ‖ ^ (2 : ℝ) :=
        mul_le_mul le_rfl (lintegral_mono hpt_ξ) zero_le zero_le
    _ = ENNReal.ofReal (B_2 ^ 2) * ∫⁻ ξ : Space d, ENNReal.ofReal ‖fourierTransform h ξ‖ ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), Real.sq_sqrt (by positivity)]
    _ = ENNReal.ofReal (B_2 ^ 2) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ ^ (2 : ℝ) := by
        rw [plancherel_lintegral_sq hh_int hh_l2]

private lemma sqFnK_weak1 (d : ℕ) (hd : 3 ≤ d) (β : SchwartzMap (Space d) ℂ)
    (hβ_supp : tsupport (fun ξ => β ξ) ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}) :
    ∃ A_cz : ℝ, 0 < A_cz ∧
      ∀ (K : ℕ) (h : Space d → ℂ), Measurable h → Integrable h volume → ∀ t : ℝ, 0 < t →
        volume {x : Space d | t < sqFnK β K h x} ≤
          ENNReal.ofReal (A_cz / t) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := by
  obtain ⟨B_2, hB_2, hstrong2⟩ := sqFnK_strong2 β hβ_supp
  obtain ⟨C_mvt, hC_mvt, hmvt⟩ := betaCheck_mvt_bound d β
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere univ
  have hω_fin : ω_sph < ⊤ := measure_lt_top _ _
  set ωR : ℝ := ω_sph.toReal
  have hωR_pos : 0 < ωR := ENNReal.toReal_pos (sphereMeasure_univ_pos d hd).ne' hω_fin.ne
  set v1 : ℝ := (volume (Metric.closedBall (0 : Space d) 1)).toReal
  have hv1_nn : 0 ≤ v1 := ENNReal.toReal_nonneg
  have hball_vol : ∀ (c : Space d) (R : ℝ), 0 < R →
      volume (Metric.closedBall c R) = ENNReal.ofReal (R ^ d * v1) := by
    intro c R hR
    have hpre : Metric.closedBall c R = (fun x => R⁻¹ • (x - c)) ⁻¹' Metric.closedBall (0 : Space d) 1 := by
      ext x; simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero, Set.mem_preimage, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact ⟨fun h => (inv_mul_le_one₀ hR).mpr h, fun h => (inv_mul_le_one₀ hR).mp h⟩
    have htrans : (fun x : Space d => R⁻¹ • (x - c)) ⁻¹' Metric.closedBall (0 : Space d) 1 =
        (fun x => x + (-c)) ⁻¹' ((R⁻¹ • ·) ⁻¹' Metric.closedBall (0 : Space d) 1) := by
      ext x; simp [sub_eq_add_neg]
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    rw [hpre, htrans, measure_preimage_add_right volume (-c),
      (volume : Measure (Space d)).addHaar_preimage_smul (inv_ne_zero hR.ne'),
      hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hR d),
      ← ENNReal.ofReal_toReal (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le d)]
  set C_ball : ℝ := (2 * Real.sqrt (d : ℝ)) ^ d * v1
  set C_bad : ℝ := Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * (ωR / (2 * Real.sqrt (d : ℝ)))
  set A_cz : ℝ := 4 * B_2 ^ 2 * (2 : ℝ) ^ d + C_ball + 4 * C_bad + 1
  refine ⟨A_cz, by positivity, fun K h hh_m hh_int t ht => ?_⟩
  classical
  obtain ⟨k₀, isBad, g, b, b_cube, hdecomp, hg_m, hg_int, _, _, ⟨hg_l2, hg_l2_bd⟩,
    hb_m, hb_int, hb_out, hb_nb, hb_mi, hb_zero, hb_l1, hdisj, hb_cases, hvol_sum⟩ :=
    cz_decomposition d (by omega) hh_m hh_int ht
  let Q : ℕ × (Fin d → ℤ) → Set (Space d) := fun idx => dyadicCube d (k₀ + idx.1) idx.2
  let ell : ℕ × (Fin d → ℤ) → ℝ := fun idx => (2 : ℝ) ^ (-(k₀ + (idx.1 : ℤ)))
  let cQ : ℕ × (Fin d → ℤ) → Space d := fun idx => cubeCenterL d (ell idx) idx.2
  let Ωstar : Set (Space d) :=
    ⋃ idx : ℕ × (Fin d → ℤ), if isBad idx then Metric.closedBall (cQ idx) (2 * Real.sqrt (d : ℝ) * ell idx) else ∅
  have hΩ_meas : MeasurableSet Ωstar :=
    MeasurableSet.iUnion fun idx => by split_ifs; exact Metric.isClosed_closedBall.measurableSet; exact MeasurableSet.empty
  -- 1. Volume of `Ωstar`
  have hΩ_vol : volume Ωstar ≤ ENNReal.ofReal (C_ball / t) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := by
    calc volume Ωstar
        ≤ ∑' idx : ℕ × (Fin d → ℤ), volume (if isBad idx then Metric.closedBall (cQ idx) (2 * Real.sqrt (d : ℝ) * ell idx) else ∅) :=
          measure_iUnion_le _
      _ = ENNReal.ofReal C_ball * ∑' idx : ℕ × (Fin d → ℤ), (if isBad idx then volume (Q idx) else 0) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun idx => ?_
          split_ifs
          · have hL : 0 < ell idx := zpow_pos (by norm_num) _
            have hR : 0 < 2 * Real.sqrt (d : ℝ) * ell idx := by
              have : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
              positivity
            rw [hball_vol (cQ idx) _ hR, volume_dyadicCubeL d hL, mul_pow,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [C_ball]; ring
          · simp
      _ ≤ ENNReal.ofReal C_ball * (ENNReal.ofReal t⁻¹ * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖) :=
          mul_le_mul le_rfl hvol_sum zero_le zero_le
      _ = ENNReal.ofReal (C_ball / t) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
  -- 2. Good part via Chebyshev + strong `(2, 2)`
  have hgood_vol : volume {x : Space d | t / 2 < sqFnK β K g x} ≤
      ENNReal.ofReal (4 * B_2 ^ 2 * (2 : ℝ) ^ d / t) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := by
    have hm : MeasurableSet {x : Space d | t / 2 < sqFnK β K g x} :=
      measurableSet_lt measurable_const (sqFnK_measurable β K hg_m)
    have hmk : ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space d | t / 2 < sqFnK β K g x} ≤
        ∫⁻ x : Space d, ENNReal.ofReal (sqFnK β K g x) ^ (2 : ℝ) := by
      calc ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space d | t / 2 < sqFnK β K g x}
          = ∫⁻ _ in {x : Space d | t / 2 < sqFnK β K g x}, ENNReal.ofReal ((t / 2) ^ 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x : Space d | t / 2 < sqFnK β K g x}, ENNReal.ofReal (sqFnK β K g x) ^ (2 : ℝ) := by
            refine lintegral_mono_ae ((ae_restrict_mem hm).mono fun x hx => ?_)
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sqFnK,
              ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (half_pos ht).le hx.le 2)
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have h1 := hmk.trans ((hstrong2 K g hg_m hg_int hg_l2).trans (mul_le_mul le_rfl hg_l2_bd zero_le zero_le))
    have ht2_pos : 0 < (t / 2) ^ 2 := sq_pos_of_pos (half_pos ht)
    have hmul := mul_le_mul (le_refl (ENNReal.ofReal ((t / 2) ^ 2))⁻¹) h1 zero_le zero_le
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht2_pos).ne' ENNReal.ofReal_ne_top, one_mul,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos ht2_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht2_pos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ht2_pos.le) (sq_nonneg _))] at hmul
    refine hmul.trans_eq ?_
    congr 2; field_simp [ht.ne']; ring
  -- 3. Bad part outside `Ωstar`: `∫⁻_{Ωstarᶜ} sqFnK b ≤ 2 * C_bad * ∫⁻ ‖h‖`
  let I_K := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hbad_L1 : ∫⁻ x in Ωstarᶜ, ENNReal.ofReal (sqFnK β K b x) ≤
      ENNReal.ofReal (2 * C_bad) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := by
    -- Pointwise bound for `x ∉ Ωstar`
    have hpt_bad : ∀ x : Space d, x ∉ Ωstar →
        ENNReal.ofReal (sqFnK β K b x) ≤
          ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) *
              ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖
          else 0 := by
      intro x hxΩ
      -- First express `∫ y, K_k(x + 2^{-k} z - y) * b y` as `∑' idx, ∫ y, K_k(...) * b_cube idx y`
      have hconv_b_le : ∀ k : ℤ, ∀ z ∈ unitBox d,
          ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * b y‖ ≤
            (∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
              (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                ∫ y : Space d, ‖b_cube idx y‖
            else 0) := by
        intro k z hz
        have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
        let Φ : Space d → ℂ := fun y => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y)
        obtain ⟨Mβ, hMβ⟩ := (𝓕⁻ β).decay' 0 0
        have hΦ_bdd : ∀ y : Space d, ‖Φ y‖ ≤ ((2 : ℝ) ^ k) ^ d * max Mβ 0 := fun y => by
          simp only [Φ, psiDil, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h2k.le d)]
          have h0 := hMβ (((2 : ℝ) ^ k) • (x + ((2 : ℝ) ^ (-k)) • z - y))
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
          exact mul_le_mul_of_nonneg_left (h0.trans (le_max_left _ _)) (by positivity)
        have hΦ_cont : Continuous Φ :=
          continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp (continuous_const.sub continuous_id)))
        -- Single bad cube MVT bound using `∫ b_cube idx = 0`!
        have hcube_mvt : ∀ idx : ℕ × (Fin d → ℤ), isBad idx →
            ‖∫ y : Space d, Φ y * b_cube idx y‖ ≤
              (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                ∫ y : Space d, ‖b_cube idx y‖ := by
          intro idx hbad
          have hnot_ball : 2 * Real.sqrt (d : ℝ) * ell idx < ‖x - cQ idx‖ := by
            by_contra hle; push Not at hle
            exact hxΩ (Set.mem_iUnion.mpr ⟨idx, by simp only [hbad, ite_true, Metric.mem_closedBall, dist_eq_norm]; exact hle⟩)
          have hsub_zero : ∫ y : Space d, Φ (cQ idx) * b_cube idx y = 0 := by
            rw [integral_const_mul, hb_zero idx, mul_zero]
          have hint_1 : Integrable (fun y : Space d => Φ y * b_cube idx y) volume :=
            ((hb_mi idx).2.norm.const_mul _).mono'
              (hΦ_cont.aestronglyMeasurable.mul (hb_mi idx).1.aestronglyMeasurable)
              (Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_bdd y) (norm_nonneg _))
          have hint_2 : Integrable (fun y : Space d => Φ (cQ idx) * b_cube idx y) volume :=
            (hb_mi idx).2.const_mul _
          have hrew : ∫ y : Space d, Φ y * b_cube idx y = ∫ y : Space d, (Φ y - Φ (cQ idx)) * b_cube idx y := by
            have : (fun y : Space d => (Φ y - Φ (cQ idx)) * b_cube idx y) =
                fun y => Φ y * b_cube idx y - Φ (cQ idx) * b_cube idx y := by ext y; ring
            rw [this, integral_sub hint_1 hint_2, hsub_zero, sub_zero]
          rw [hrew]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hpt_y : ∀ y : Space d, ‖(Φ y - Φ (cQ idx)) * b_cube idx y‖ ≤
              (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                ‖b_cube idx y‖ := fun y => by
            by_cases hy : y ∈ Q idx
            · rw [norm_mul]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hΦ_diff : Φ y - Φ (cQ idx) = ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
                  ((𝓕⁻ β) (((2 : ℝ) ^ k) • (x - y) + z) - (𝓕⁻ β) (((2 : ℝ) ^ k) • (x - cQ idx) + z)) := by
                have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
                  rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
                have h1 : ∀ w : Space d, ((2 : ℝ) ^ k) • (x + ((2 : ℝ) ^ (-k)) • z - w) = ((2 : ℝ) ^ k) • (x - w) + z := fun w => by
                  rw [show x + ((2 : ℝ) ^ (-k)) • z - w = (x - w) + ((2 : ℝ) ^ (-k)) • z by abel,
                    smul_add, smul_smul, hinv, one_smul]
                simp only [Φ, psiDil, h1]; ring
              rw [hΦ_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h2k.le d)]
              have hmvt_y := hmvt k (ell idx) (zpow_pos (by norm_num) _) x y (cQ idx) z
                hnot_ball (dist_cubeCenterL_le d (zpow_pos (by norm_num) _) idx.2 hy) hz
              calc ((2 : ℝ) ^ k) ^ d * ‖(𝓕⁻ β) (((2 : ℝ) ^ k) • (x - y) + z) - (𝓕⁻ β) (((2 : ℝ) ^ k) • (x - cQ idx) + z)‖
                  ≤ ((2 : ℝ) ^ k) ^ d * (C_mvt * ((2 : ℝ) ^ k * ell idx) * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) :=
                    mul_le_mul_of_nonneg_left hmvt_y (by positivity)
                _ = C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ)) := by
                    rw [pow_succ]; ring
            · rw [hb_out idx hbad y hy, mul_zero, norm_zero, mul_zero]
          refine (integral_mono ((hint_1.sub hint_2).congr (Eventually.of_forall fun y => by
              dsimp only [Pi.sub_apply]; ring) |>.norm)
            ((hb_mi idx).2.norm.const_mul _) hpt_y).trans_eq (integral_const_mul _ _)
        -- Sum over `idx` via `ENNReal` / `integral_tsum`
        have hsum_int : Integrable (fun y : Space d => Φ y * b y) volume :=
          (hb_int.norm.const_mul _).mono' (hΦ_cont.aestronglyMeasurable.mul hb_m.aestronglyMeasurable)
            (Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_bdd y) (norm_nonneg _))
        -- Express `∫ y, Φ y * b y` as `∑' idx, ∫ y, Φ y * b_cube idx y` using `BadUnion` decomposition!
        have hpw : Pairwise (fun i j : ℕ × (Fin d → ℤ) =>
            Disjoint (if isBad i then Q i else ∅) (if isBad j then Q j else ∅)) := fun i j hij => by
          dsimp only; split_ifs with hi hj
          · exact hdisj i j hi hj hij
          · exact disjoint_empty _
          · exact empty_disjoint _
          · exact disjoint_empty _
        have hU_eq : ∫ y : Space d, Φ y * b y =
            ∫ y in (⋃ idx, if isBad idx then Q idx else ∅), Φ y * b y := by
          rw [← integral_indicator (MeasurableSet.iUnion fun idx => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty)]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          rcases hb_cases y with ⟨idx, hbad, hyQ, _⟩ | ⟨hnot, hb0⟩
          · have hmem : y ∈ ⋃ j, if isBad j then Q j else ∅ := Set.mem_iUnion.mpr ⟨idx, by simp only [hbad, ite_true]; exact hyQ⟩
            rw [Set.indicator_of_mem hmem]
          · dsimp only; rw [hb0, mul_zero]
            have hnotU : y ∉ ⋃ j, if isBad j then Q j else ∅ := by
              intro hmem; obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hmem
              have hbad : isBad idx := by by_contra hn; simp [hn] at hidx
              exact hnot idx hbad (by simpa [hbad] using hidx)
            rw [Set.indicator_of_notMem hnotU]
        rw [hU_eq, integral_iUnion (fun idx => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty)
          hpw hsum_int.integrableOn]
        have hterm_eq : ∀ idx : ℕ × (Fin d → ℤ),
            ∫ y in (if isBad idx then Q idx else ∅), Φ y * b y = ∫ y : Space d, Φ y * b_cube idx y := by
          intro idx; split_ifs with hbad
          · rw [← integral_indicator (measurableSet_dyadicCubeL d _ _)]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            by_cases hy : y ∈ Q idx
            · rw [Set.indicator_of_mem hy]
              rcases hb_cases y with ⟨j, hjb, hyj, hbj⟩ | ⟨hnot, _⟩
              · have heq_idx : j = idx := by
                  by_contra hne; exact Set.disjoint_left.mp (hdisj j idx hjb hbad hne) hyj hy
                rw [hbj, heq_idx]
              · exact absurd hy (hnot idx hbad)
            · dsimp only; rw [Set.indicator_of_notMem hy, hb_out idx hbad y hy, mul_zero]
          · simp [hb_nb idx hbad]
        simp_rw [hterm_eq]
        -- Bound `‖∑' idx, ∫ y, Φ y * b_cube idx y‖` using `norm_tsum_le_tsum_norm`
        have hsbl : Summable (fun idx : ℕ × (Fin d → ℤ) => ‖∫ y : Space d, Φ y * b_cube idx y‖) := by
          have hdom : ∀ idx : ℕ × (Fin d → ℤ), ‖∫ y : Space d, Φ y * b_cube idx y‖ ≤
              (((2 : ℝ) ^ k) ^ d * max Mβ 0) * ∫ y : Space d, ‖b_cube idx y‖ := fun idx => by
            refine (norm_integral_le_integral_norm _).trans ?_
            have hle : ∀ y : Space d, ‖Φ y * b_cube idx y‖ ≤ (((2 : ℝ) ^ k) ^ d * max Mβ 0) * ‖b_cube idx y‖ := fun y => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_bdd y) (norm_nonneg _)
            have hint1 : Integrable (fun y : Space d => ‖Φ y * b_cube idx y‖) volume :=
              ((hb_mi idx).2.norm.const_mul _).mono' (hΦ_cont.aestronglyMeasurable.mul (hb_mi idx).1.aestronglyMeasurable).norm
                (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle y)
            exact (integral_mono hint1 ((hb_mi idx).2.norm.const_mul _) hle).trans_eq (integral_const_mul _ _)
          have hsbl_b : Summable (fun idx : ℕ × (Fin d → ℤ) => ∫ y : Space d, ‖b_cube idx y‖) := by
            have hle_enn : ∑' idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖) < ⊤ := by
              have h1 : ∀ idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖) ≤
                  2 * ∫⁻ y in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ := fun idx => by
                rw [ofReal_integral_eq_lintegral_ofReal (hb_mi idx).2.norm (Eventually.of_forall fun _ => norm_nonneg _)]
                split_ifs with hbad
                · exact hb_l1 idx hbad
                · simp [hb_nb idx hbad]
              calc ∑' idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖)
                  ≤ ∑' idx, 2 * ∫⁻ y in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ :=
                    ENNReal.tsum_le_tsum h1
                _ = 2 * ∫⁻ y in (⋃ idx, if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ := by
                    rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun idx => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty) hpw]
                _ ≤ 2 * ∫⁻ y : Space d, ENNReal.ofReal ‖h y‖ := mul_le_mul le_rfl (setLIntegral_le_lintegral _ _) zero_le zero_le
                _ < ⊤ := ENNReal.mul_lt_top (by norm_num) (by
                    have heq : ∫⁻ y, ENNReal.ofReal ‖h y‖ = ∫⁻ y, ‖h y‖ₑ :=
                      lintegral_congr fun y => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
                    rw [heq]; exact hh_int.2)
            exact summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (c := (∑' idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖)).toReal) fun s => by
              rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
                ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _,
                ENNReal.ofReal_toReal hle_enn.ne]
              exact ENNReal.sum_le_tsum s
          exact (hsbl_b.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
        have hsbl_rhs : Summable (fun idx : ℕ × (Fin d → ℤ) => if isBad idx then
            (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
              ∫ y : Space d, ‖b_cube idx y‖
          else 0) := by
          -- Dominated by `(C_mvt * (2^k)^d * (2 √d)⁻¹) * ∫ ‖b_cube idx‖`? Actually `2^k * ell idx * (1 + 2^k ‖x - cQ‖)^{-(d+2)} ≤ 1` since `‖x - cQ‖ > 2 √d ell idx`!
          have hdom_r : ∀ idx : ℕ × (Fin d → ℤ),
              (if isBad idx then (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                ∫ y : Space d, ‖b_cube idx y‖ else 0) ≤
              (C_mvt * ((2 : ℝ) ^ k) ^ d) * ∫ y : Space d, ‖b_cube idx y‖ := fun idx => by
            split_ifs with hbad
            · have hnot_ball : 2 * Real.sqrt (d : ℝ) * ell idx < ‖x - cQ idx‖ := by
                by_contra hle; push Not at hle
                exact hxΩ (Set.mem_iUnion.mpr ⟨idx, by simp only [hbad, ite_true, Metric.mem_closedBall, dist_eq_norm]; exact hle⟩)
              have hsq1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
                rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]; norm_num; exact_mod_cast (by omega : 1 ≤ d)
              have hdec_le : (2 : ℝ) ^ k * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ)) ≤ 1 := by
                have hpos : 0 < 1 + (2 : ℝ) ^ k * ‖x - cQ idx‖ := by positivity
                have hle1 : (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ)) ≤ (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg h2k.le (norm_nonneg (x - cQ idx))])
                    (by linarith [Nat.cast_nonneg (α := ℝ) d])
                rw [Real.rpow_neg_one] at hle1
                have h2 : (2 : ℝ) ^ k * ell idx ≤ 1 + (2 : ℝ) ^ k * ‖x - cQ idx‖ := by
                  have : ell idx ≤ ‖x - cQ idx‖ := by nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k₀ + (idx.1 : ℤ)))]
                  nlinarith
                calc (2 : ℝ) ^ k * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))
                    ≤ (2 : ℝ) ^ k * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖)⁻¹ :=
                      mul_le_mul_of_nonneg_left hle1 (by positivity)
                  _ ≤ (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖)⁻¹ :=
                      mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hpos.le)
                  _ = 1 := mul_inv_cancel₀ hpos.ne'
              have hprod : C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ)) ≤
                  C_mvt * ((2 : ℝ) ^ k) ^ d := by
                rw [pow_succ]
                calc C_mvt * (((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ k) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))
                    = (C_mvt * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ k * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) := by ring
                  _ ≤ (C_mvt * ((2 : ℝ) ^ k) ^ d) * 1 := mul_le_mul_of_nonneg_left hdec_le (by positivity)
                  _ = _ := mul_one _
              exact mul_le_mul_of_nonneg_right hprod (integral_nonneg fun _ => norm_nonneg _)
            · exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
          have hsbl_b : Summable (fun idx : ℕ × (Fin d → ℤ) => ∫ y : Space d, ‖b_cube idx y‖) := by
            have hle_enn : ∑' idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖) < ⊤ := by
              have h1 : ∀ idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖) ≤
                  2 * ∫⁻ y in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ := fun idx => by
                rw [ofReal_integral_eq_lintegral_ofReal (hb_mi idx).2.norm (Eventually.of_forall fun _ => norm_nonneg _)]
                split_ifs with hbad
                · exact hb_l1 idx hbad
                · simp [hb_nb idx hbad]
              calc ∑' idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖)
                  ≤ ∑' idx, 2 * ∫⁻ y in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ := ENNReal.tsum_le_tsum h1
                _ = 2 * ∫⁻ y in (⋃ idx, if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ := by
                    rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun idx => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty) hpw]
                _ ≤ 2 * ∫⁻ y : Space d, ENNReal.ofReal ‖h y‖ := mul_le_mul le_rfl (setLIntegral_le_lintegral _ _) zero_le zero_le
                _ < ⊤ := ENNReal.mul_lt_top (by norm_num) (by
                    have heq : ∫⁻ y, ENNReal.ofReal ‖h y‖ = ∫⁻ y, ‖h y‖ₑ :=
                      lintegral_congr fun y => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
                    rw [heq]; exact hh_int.2)
            exact summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (c := (∑' idx, ENNReal.ofReal (∫ y : Space d, ‖b_cube idx y‖)).toReal) fun s => by
              rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
                ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _,
                ENNReal.ofReal_toReal hle_enn.ne]
              exact ENNReal.sum_le_tsum s
          exact (hsbl_b.mul_left _).of_nonneg_of_le (fun idx => by
            split_ifs; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _); exact le_rfl) hdom_r
        refine (norm_tsum_le_tsum_norm hsbl).trans (Summable.tsum_le_tsum (fun idx => ?_) hsbl hsbl_rhs)
        split_ifs with hbad
        · exact hcube_mvt idx hbad
        · simp [hb_nb idx hbad]
      -- Combine over `z ∈ unitBox d` and `k ∈ I_K`, using `√(∑ a_k^2) ≤ ∑ a_k`!
      let w_k : ℤ → ℝ := fun k => ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
        (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
          ∫ y : Space d, ‖b_cube idx y‖ else 0
      have hw_nn : ∀ k, 0 ≤ w_k k := fun k => tsum_nonneg fun idx => by
        split_ifs; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _); exact le_rfl
      have hsq_le_sum : sqFnK β K b x ≤ Real.sqrt ((2 : ℝ) ^ d) * ∑ k ∈ I_K, w_k k := by
        unfold sqFnK
        have hbox_fin : volume (unitBox d) < ⊤ := by rw [volume_unitBox]; exact ENNReal.ofReal_lt_top
        have hterm_k : ∀ k ∈ I_K,
            ∫ z in unitBox d, ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * b y‖ ^ 2 ≤
              (2 : ℝ) ^ d * (w_k k) ^ 2 := by
          intro k _
          have hint_z : IntegrableOn (fun z : Space d =>
              ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * b y‖ ^ 2) (unitBox d) volume := by
            have hc : Continuous (fun p : Space d × Space d => psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • p.1 - p.2)) :=
              continuous_const.mul ((𝓕⁻ β).continuous.comp (continuous_const_smul _ |>.comp
                ((continuous_const.add (continuous_const_smul _ |>.comp continuous_fst)).sub continuous_snd)))
            have hsm := (((hc.stronglyMeasurable.mul (hb_m.comp measurable_snd).stronglyMeasurable).integral_prod_right' (ν := volume)).norm).pow 2
            exact (integrableOn_const (hs := hbox_fin.ne) (C := (w_k k) ^ 2)).mono' hsm.aestronglyMeasurable
              ((ae_restrict_mem (measurableSet_unitBox d)).mono fun z hz => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hconv_b_le k z hz) 2)
          calc ∫ z in unitBox d, ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * b y‖ ^ 2
              ≤ ∫ _z in unitBox d, (w_k k) ^ 2 :=
                integral_mono_ae hint_z (integrableOn_const (hs := hbox_fin.ne))
                  ((ae_restrict_mem (measurableSet_unitBox d)).mono fun z hz =>
                    pow_le_pow_left₀ (norm_nonneg _) (hconv_b_le k z hz) 2)
            _ = (2 : ℝ) ^ d * (w_k k) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, volume_unitBox,
                  ENNReal.toReal_ofReal (by positivity)]
        have hsum_sq : ∑ k ∈ I_K, (w_k k) ^ 2 ≤ (∑ k ∈ I_K, w_k k) ^ 2 := by
          have h1 : ∀ (s : Finset ℤ), (∀ k ∈ s, 0 ≤ w_k k) → ∑ k ∈ s, (w_k k) ^ 2 ≤ (∑ k ∈ s, w_k k) ^ 2 := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro hs
              rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
              have ha0 : 0 ≤ w_k a := hs a (Finset.mem_insert_self a s)
              have hs0 : 0 ≤ ∑ k ∈ s, w_k k := Finset.sum_nonneg fun k hk => hs k (Finset.mem_insert_of_mem hk)
              linarith [ih fun k hk => hs k (Finset.mem_insert_of_mem hk), mul_nonneg ha0 hs0]
          exact h1 I_K fun k _ => hw_nn k
        calc Real.sqrt (∑ k ∈ I_K, ∫ z in unitBox d, ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * b y‖ ^ 2)
            ≤ Real.sqrt (∑ k ∈ I_K, (2 : ℝ) ^ d * (w_k k) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum hterm_k)
          _ = Real.sqrt ((2 : ℝ) ^ d * ∑ k ∈ I_K, (w_k k) ^ 2) := by rw [← Finset.mul_sum]
          _ ≤ Real.sqrt ((2 : ℝ) ^ d * (∑ k ∈ I_K, w_k k) ^ 2) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
          _ = Real.sqrt ((2 : ℝ) ^ d) * ∑ k ∈ I_K, w_k k := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Finset.sum_nonneg fun k _ => hw_nn k)]
      -- Convert to `ENNReal`, swap finite sum over `k ∈ I_K` with `tsum` over `idx`, apply `dyadic_kernel_sum_bound`!
      have htsum_enn : ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * ∑ k ∈ I_K, w_k k) ≤
          ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) *
              ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖
          else 0 := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun k _ => hw_nn k, Finset.mul_sum]
        have hwk_enn : ∀ k ∈ I_K, ENNReal.ofReal (w_k k) ≤
            ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
              ENNReal.ofReal (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖
            else 0 := fun k _ => by
          let f_idx : ℕ × (Fin d → ℤ) → ℝ := fun idx => if isBad idx then
            (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
              ∫ y : Space d, ‖b_cube idx y‖ else 0
          have hf_nn : ∀ idx, 0 ≤ f_idx idx := fun idx => by
            dsimp only [f_idx]; split_ifs
            · have : 0 < ell idx := zpow_pos (by norm_num) _
              exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
            · exact le_rfl
          have h1 : ENNReal.ofReal (∑' idx, f_idx idx) ≤ ∑' idx, ENNReal.ofReal (f_idx idx) := by
            by_cases hsum : Summable f_idx
            · rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hsum]
            · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]; exact zero_le
          refine h1.trans (ENNReal.tsum_le_tsum fun idx => ?_)
          dsimp only [f_idx]; split_ifs
          · have : 0 < ell idx := zpow_pos (by norm_num) _
            rw [ENNReal.ofReal_mul (by positivity),
              ofReal_integral_eq_lintegral_ofReal (hb_mi idx).2.norm (Eventually.of_forall fun _ => norm_nonneg _)]
          · simp
        have htsum_fin : ∀ (s : Finset ℤ) (G : ℤ → ℕ × (Fin d → ℤ) → ℝ≥0∞),
            (∑ k ∈ s, ∑' idx, G k idx) = ∑' idx, ∑ k ∈ s, G k idx := by
          intro s G; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]; rw [ih, ← ENNReal.tsum_add]
        calc ∑ k ∈ I_K, ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d)) * ENNReal.ofReal (w_k k)
            ≤ ∑ k ∈ I_K, ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d)) *
                ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
                  ENNReal.ofReal (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                    ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖ else 0 :=
              Finset.sum_le_sum fun k hk => mul_le_mul le_rfl (hwk_enn k hk) zero_le zero_le
          _ = ∑' idx : ℕ × (Fin d → ℤ), ∑ k ∈ I_K, ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d)) *
                (if isBad idx then
                  ENNReal.ofReal (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) *
                    ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖ else 0) := by
              simp_rw [← ENNReal.tsum_mul_left]
              exact htsum_fin I_K _
          _ ≤ ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
                ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) *
                  ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖ else 0 := by
              refine ENNReal.tsum_le_tsum fun idx => ?_
              split_ifs with hbad
              · have hxc_pos : 0 < ‖x - cQ idx‖ := by
                  have hnot : 2 * Real.sqrt (d : ℝ) * ell idx < ‖x - cQ idx‖ := by
                    by_contra hle; push Not at hle
                    exact hxΩ (Set.mem_iUnion.mpr ⟨idx, by simp only [hbad, ite_true, Metric.mem_closedBall, dist_eq_norm]; exact hle⟩)
                  have : 0 < ell idx := zpow_pos (by norm_num) _
                  have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
                  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) this) (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k₀ + (idx.1 : ℤ))))]
                simp_rw [← mul_assoc]
                rw [← Finset.sum_mul]
                refine mul_le_mul ?_ le_rfl zero_le zero_le
                simp_rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
                rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
                refine ENNReal.ofReal_le_ofReal ?_
                have hdk := dyadic_kernel_sum_bound d I_K hxc_pos
                have hfac : ∑ k ∈ I_K, Real.sqrt ((2 : ℝ) ^ d) *
                    (C_mvt * ((2 : ℝ) ^ k) ^ (d + 1) * ell idx * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))) =
                    (Real.sqrt ((2 : ℝ) ^ d) * C_mvt * ell idx) *
                      ∑ k ∈ I_K, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
                rw [hfac]
                have hnn : 0 ≤ Real.sqrt ((2 : ℝ) ^ d) * C_mvt * ell idx := by
                  have : 0 < ell idx := zpow_pos (by norm_num) _; positivity
                calc (Real.sqrt ((2 : ℝ) ^ d) * C_mvt * ell idx) *
                      ∑ k ∈ I_K, ((2 : ℝ) ^ k) ^ (d + 1) * (1 + (2 : ℝ) ^ k * ‖x - cQ idx‖) ^ (-(d + 2 : ℝ))
                    ≤ (Real.sqrt ((2 : ℝ) ^ d) * C_mvt * ell idx) * (6 * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) :=
                      mul_le_mul_of_nonneg_left hdk hnn
                  _ = _ := by ring
              · simp
      exact (ENNReal.ofReal_le_ofReal hsq_le_sum).trans htsum_enn
    -- Integrate `hpt_bad` over `Ωstarᶜ` and evaluate the polar tail integral!
    have htail_int : ∀ idx : ℕ × (Fin d → ℤ), isBad idx →
        ∫⁻ x in Ωstarᶜ, ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) ≤
          ENNReal.ofReal C_bad := by
      intro idx hbad
      set R_0 : ℝ := 2 * Real.sqrt (d : ℝ) * ell idx
      have hR0_pos : 0 < R_0 := by
        have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
        have : 0 < ell idx := zpow_pos (by norm_num) _
        positivity
      have hsub_compl : Ωstarᶜ ⊆ {x : Space d | R_0 < ‖x - cQ idx‖} := fun x hx => by
        change R_0 < ‖x - cQ idx‖
        by_contra hle; push Not at hle
        exact hx (Set.mem_iUnion.mpr ⟨idx, by simp only [hbad, ite_true, Metric.mem_closedBall, dist_eq_norm]; exact hle⟩)
      have hmeas_out : MeasurableSet {w : Space d | R_0 < ‖w‖} :=
        measurableSet_lt measurable_const continuous_norm.measurable
      have hshift : ∫⁻ x in {x : Space d | R_0 < ‖x - cQ idx‖},
            ENNReal.ofReal (‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) =
          ∫⁻ w in {w : Space d | R_0 < ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-(d + 1 : ℝ))) := by
        have hmeas_s : MeasurableSet {x : Space d | R_0 < ‖x - cQ idx‖} :=
          measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable
        rw [← lintegral_indicator hmeas_s, ← lintegral_indicator hmeas_out]
        exact MeasureTheory.lintegral_sub_right_eq_self
          (fun w => ({u : Space d | R_0 < ‖u‖}).indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-(d + 1 : ℝ)))) w) (cQ idx)
      have hpolar : ∫⁻ w in {w : Space d | R_0 < ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-(d + 1 : ℝ))) =
          ENNReal.ofReal (ωR / R_0) := by
        have hmeas_ind : Measurable (fun w : Space d =>
            ({u : Space d | R_0 < ‖u‖}).indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-(d + 1 : ℝ)))) w) :=
          (ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const _)).indicator hmeas_out
        rw [← lintegral_indicator hmeas_out, polar_lintegral_eq hd hmeas_ind]
        have hrad : ∀ u : Metric.sphere (0 : Space d) 1,
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              ({w : Space d | R_0 < ‖w‖}).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(d + 1 : ℝ)))) (r • (u : Space d)) =
            ENNReal.ofReal R_0⁻¹ := by
          intro u
          have heq_r : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
                ({w : Space d | R_0 < ‖w‖}).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (-(d + 1 : ℝ)))) (r • (u : Space d)) =
              ∫⁻ r in Ioi R_0, ENNReal.ofReal (r ^ (-2 : ℝ)) := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun r => ?_
            by_cases hr : R_0 < r
            · have hr0 : 0 < r := lt_trans hR0_pos hr
              have hnu : ‖r • (u : Space d)‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
              rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), Set.indicator_of_mem (Set.mem_Ioi.mpr hr),
                Set.indicator_of_mem (show r • (u : Space d) ∈ {w | R_0 < ‖w‖} by simp [hnu, hr]),
                hnu, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
              congr 1
              rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr0]
              congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
            · by_cases hr0 : 0 < r
              · have hnu : ‖r • (u : Space d)‖ = r := by
                  rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
                rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), Set.indicator_of_notMem (show r ∉ Ioi R_0 from hr),
                  Set.indicator_of_notMem (show r • (u : Space d) ∉ {w | R_0 < ‖w‖} by simp [hnu, hr]), mul_zero]
              · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr0),
                  Set.indicator_of_notMem (show r ∉ Ioi R_0 from hr)]
          rw [heq_r, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hR0_pos)
            ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => Real.rpow_nonneg (lt_trans hR0_pos hr).le _),
            integral_Ioi_rpow_of_lt (by norm_num) hR0_pos]
          congr 1; rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
        simp_rw [hrad]
        have htoS : (volume : Measure (Space d)).toSphere Set.univ = ENNReal.ofReal ωR :=
          (ENNReal.ofReal_toReal hω_fin.ne).symm
        rw [lintegral_const, htoS,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hR0_pos.le), mul_comm, div_eq_mul_inv]
      calc ∫⁻ x in Ωstarᶜ, ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ)))
          ≤ ∫⁻ x in {x : Space d | R_0 < ‖x - cQ idx‖},
              ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx) *
                ENNReal.ofReal (‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) := by
            refine (lintegral_mono_set hsub_compl).trans_eq (lintegral_congr fun x => ?_)
            exact ENNReal.ofReal_mul (by have : 0 < ell idx := zpow_pos (by norm_num) _; positivity)
        _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx) * ENNReal.ofReal (ωR / R_0) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift, hpolar]
        _ = ENNReal.ofReal C_bad := by
            rw [← ENNReal.ofReal_mul (by have : 0 < ell idx := zpow_pos (by norm_num) _; positivity)]
            congr 1; simp only [C_bad, R_0]
            have hLne : ell idx ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne'
            field_simp [hLne]
    have hpw : Pairwise (fun i j : ℕ × (Fin d → ℤ) =>
        Disjoint (if isBad i then Q i else ∅) (if isBad j then Q j else ∅)) := fun i j hij => by
      dsimp only; split_ifs with hi hj
      · exact hdisj i j hi hj hij
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    calc ∫⁻ x in Ωstarᶜ, ENNReal.ofReal (sqFnK β K b x)
        ≤ ∫⁻ x in Ωstarᶜ, ∑' idx : ℕ × (Fin d → ℤ), if isBad idx then
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) *
              ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖ else 0 :=
          lintegral_mono_ae ((ae_restrict_mem hΩ_meas.compl).mono hpt_bad)
      _ = ∑' idx : ℕ × (Fin d → ℤ), ∫⁻ x in Ωstarᶜ, if isBad idx then
            ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ d) * (6 * C_mvt) * ell idx * ‖x - cQ idx‖ ^ (-(d + 1 : ℝ))) *
              ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖ else 0 := by
          refine lintegral_tsum fun idx => ?_
          split_ifs
          · exact ((ENNReal.continuous_ofReal.measurable.comp
              (measurable_const.mul ((continuous_id.sub continuous_const).norm.measurable.pow_const _))).mul
              measurable_const).aemeasurable
          · exact measurable_const.aemeasurable
      _ ≤ ∑' idx : ℕ × (Fin d → ℤ), ENNReal.ofReal C_bad *
            (2 * ∫⁻ y in (if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖) := by
          refine ENNReal.tsum_le_tsum fun idx => ?_
          split_ifs with hbad
          · have hb_fin : ∫⁻ y : Space d, ENNReal.ofReal ‖b_cube idx y‖ ≠ ⊤ := by
              rw [← ofReal_integral_eq_lintegral_ofReal (hb_mi idx).2.norm (Eventually.of_forall fun _ => norm_nonneg _)]
              exact ENNReal.ofReal_ne_top
            rw [lintegral_mul_const' _ _ hb_fin]
            exact mul_le_mul (htail_int idx hbad) (hb_l1 idx hbad) zero_le zero_le
          · simp
      _ = ENNReal.ofReal (2 * C_bad) * ∫⁻ y in (⋃ idx, if isBad idx then Q idx else ∅), ENNReal.ofReal ‖h y‖ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            lintegral_iUnion (fun idx => by split_ifs; exact measurableSet_dyadicCubeL d _ _; exact MeasurableSet.empty) hpw,
            ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞)]
      _ ≤ ENNReal.ofReal (2 * C_bad) * ∫⁻ y : Space d, ENNReal.ofReal ‖h y‖ :=
          mul_le_mul le_rfl (setLIntegral_le_lintegral _ _) zero_le zero_le
  -- Markov on bad part outside `Ωstar`
  have hbad_vol : volume ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ) ≤
      ENNReal.ofReal (4 * C_bad / t) * ∫⁻ x : Space d, ENNReal.ofReal ‖h x‖ := by
    have hm : MeasurableSet ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ) :=
      (measurableSet_lt measurable_const (sqFnK_measurable β K hb_m)).inter hΩ_meas.compl
    have hmk : ENNReal.ofReal (t / 2) * volume ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ) ≤
        ∫⁻ x in Ωstarᶜ, ENNReal.ofReal (sqFnK β K b x) := by
      calc ENNReal.ofReal (t / 2) * volume ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ)
          = ∫⁻ _ in ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ), ENNReal.ofReal (t / 2) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ), ENNReal.ofReal (sqFnK β K b x) :=
            lintegral_mono_ae ((ae_restrict_mem hm).mono fun x hx => ENNReal.ofReal_le_ofReal hx.1.le)
        _ ≤ ∫⁻ x in Ωstarᶜ, ENNReal.ofReal (sqFnK β K b x) := lintegral_mono_set Set.inter_subset_right
    have h1 := hmk.trans hbad_L1
    have hmul := mul_le_mul (le_refl (ENNReal.ofReal (t / 2))⁻¹) h1 zero_le zero_le
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (half_pos ht)).ne' ENNReal.ofReal_ne_top, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (half_pos ht), ← ENNReal.ofReal_mul (by positivity)] at hmul
    refine hmul.trans_eq ?_; congr 2; field_simp [ht.ne']; ring
  -- Combine good + `Ωstar` + bad!
  have hcov : {x : Space d | t < sqFnK β K h x} ⊆
      {x : Space d | t / 2 < sqFnK β K g x} ∪ Ωstar ∪ ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ) := by
    intro x hx
    by_cases hxΩ : x ∈ Ωstar
    · exact Or.inl (Or.inr hxΩ)
    · by_cases hgx : t / 2 < sqFnK β K g x
      · exact Or.inl (Or.inl hgx)
      · right; refine ⟨?_, hxΩ⟩
        change t / 2 < sqFnK β K b x
        change t < sqFnK β K h x at hx
        have htri : sqFnK β K h x ≤ sqFnK β K g x + sqFnK β K b x := by
          have : h = fun y => g y + b y := funext hdecomp
          rw [this]; exact sqFnK_subadditive β K hg_m hb_m hg_int hb_int x
        linarith
  calc volume {x : Space d | t < sqFnK β K h x}
      ≤ volume ({x : Space d | t / 2 < sqFnK β K g x} ∪ Ωstar ∪ ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ)) :=
        measure_mono hcov
    _ ≤ volume {x : Space d | t / 2 < sqFnK β K g x} + volume Ωstar +
          volume ({x : Space d | t / 2 < sqFnK β K b x} ∩ Ωstarᶜ) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (ENNReal.ofReal (4 * B_2 ^ 2 * (2 : ℝ) ^ d / t) * ∫⁻ x, ENNReal.ofReal ‖h x‖) +
          (ENNReal.ofReal (C_ball / t) * ∫⁻ x, ENNReal.ofReal ‖h x‖) +
          (ENNReal.ofReal (4 * C_bad / t) * ∫⁻ x, ENNReal.ofReal ‖h x‖) :=
        add_le_add (add_le_add hgood_vol hΩ_vol) hbad_vol
    _ ≤ ENNReal.ofReal (A_cz / t) * ∫⁻ x, ENNReal.ofReal ‖h x‖ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_) le_rfl zero_le zero_le
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by dsimp only [A_cz]; linarith) ht.le

/-- **Lemma 9.2(b) (`lem:sq-fn-Rd`(b))**: Dyadic cube-averaged square function `L^p` bound
for `1 < p < 2` and Schwartz `f`. -/
private lemma lemma_dyadic_sqfn
    (d : ℕ) (hd : 3 ≤ d)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (β : SchwartzMap (Space d) ℂ)
    (hβ_supp : tsupport (fun ξ => β ξ) ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}) :
    ∃ C_sq : ℝ, 0 < C_sq ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        let f_k : ℤ → Space d → ℂ := fun k x =>
          invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ) x
        let S_sq : Space d → ℝ≥0∞ := fun x =>
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
            ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)
        ∫⁻ x : Space d, (S_sq x) ^ (p / 2) ≤
          ENNReal.ofReal C_sq * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p := by
  have hp : 0 < p := by linarith
  obtain ⟨B_2, hB_2, hstrong2⟩ := sqFnK_strong2 β hβ_supp
  obtain ⟨A_cz, hA_cz, hweak1⟩ := sqFnK_weak1 d hd β hβ_supp
  set C_sq : ℝ := (2 : ℝ) ^ p * (A_cz * p / (p - 1) + B_2 ^ 2 * p / (2 - p))
  refine ⟨C_sq, by positivity, fun f => ?_⟩
  intro f_k S_sq
  -- Identify `f_k k x = ∫ y, psiDil (𝓕⁻ β) k (x - y) * f y` directly via Fubini!
  have hfk_conv : ∀ (k : ℤ) (x : Space d),
      f_k k x = ∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * f y := by
    intro k x
    have hs : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
    have hβk_int : Integrable (fun ξ : Space d => β (((2 : ℝ) ^ (-k)) • ξ)) volume :=
      (β.integrable (μ := volume)).comp_smul hs.ne'
    have hinv_βk : ∀ w : Space d, invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ)) w =
        psiDil (𝓕⁻ β) k w := fun w => by
      rw [invFourierTransform_comp_smul (fun ξ => β ξ) hs w]
      simp only [psiDil, zpow_neg, inv_inv, invFourierTransform_eq_fourierInv]
      congr 1
      · rw [inv_pow, inv_inv]
      · exact (congrFun (SchwartzMap.fourierInv_coe β) _).symm
    have hprod : Integrable (fun p : Space d × Space d =>
        β (((2 : ℝ) ^ (-k)) • p.2) * ePhase (inner ℝ (x - p.1) p.2) * f p.1) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
          β (((2 : ℝ) ^ (-k)) • p.2) * ePhase (inner ℝ (x - p.1) p.2) * f p.1) (volume.prod volume) :=
        ((β.continuous.comp ((continuous_const_smul _).comp continuous_snd)).aestronglyMeasurable.mul
          (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd)).aestronglyMeasurable).mul
          (f.continuous.comp continuous_fst).aestronglyMeasurable
      refine ((f.integrable (μ := volume)).norm.mul_prod hβk_int.norm).mono' hmeas
        (Eventually.of_forall fun ⟨y, ξ⟩ => by
          dsimp only; rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm])
    symm
    calc ∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * f y
        = ∫ y : Space d, invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ)) (x - y) * f y :=
          integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hinv_βk (x - y)])
      _ = ∫ y : Space d, ∫ ξ : Space d, β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ (x - y) ξ) * f y :=
          integral_congr_ae (Eventually.of_forall fun y => by
            dsimp only; unfold invFourierTransform; rw [← integral_mul_const])
      _ = ∫ ξ : Space d, ∫ y : Space d, β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ (x - y) ξ) * f y :=
          MeasureTheory.integral_integral_swap hprod
      _ = f_k k x := by
          dsimp only [f_k]; unfold invFourierTransform fourierTransform
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only
          have hrew : (fun y : Space d => β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ (x - y) ξ) * f y) =
              fun y => (β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ x ξ)) * (f y * ePhase (-inner ℝ y ξ)) := by
            ext y
            have hph : ePhase (inner ℝ (x - y) ξ) = ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ) := by
              rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
            rw [hph]; ring
          rw [hrew, integral_const_mul]; ring
  -- Pointwise cube-average domination by `unitBox` integral
  have hcube_le_box : ∀ (k : ℤ) (x : Space d),
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
        ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ) ≤
      ∫⁻ z in unitBox d, ENNReal.ofReal ‖f_k k (x + ((2 : ℝ) ^ (-k)) • z)‖ ^ (2 : ℝ) := by
    intro k x
    have hs : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
    have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    let e : Space d ≃ᵐ Space d :=
      ((Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-k)) hs.ne')).trans (Homeomorph.addLeft x)).toMeasurableEquiv
    have hcoe : (e : Space d → Space d) = fun z => x + ((2 : ℝ) ^ (-k)) • z := by
      ext z; simp [e, Units.smul_def]
    have hmap : Measure.map e (volume : Measure (Space d)) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) • volume := by
      have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
      have heq_e : (e : Space d → Space d) = (fun w => x + w) ∘ (fun z => ((2 : ℝ) ^ (-k)) • z) := by
        ext z; simp [hcoe]
      have hm1 : Measurable (fun w : Space d => x + w) := (continuous_const.add continuous_id).measurable
      have hm2 : Measurable (fun z : Space d => ((2 : ℝ) ^ (-k)) • z) := (continuous_const_smul _).measurable
      rw [heq_e, ← Measure.map_map hm1 hm2,
        Measure.map_addHaar_smul (volume : Measure (Space d)) hs.ne', hdim,
        Measure.map_smul, (MeasureTheory.measurePreserving_add_left (volume : Measure (Space d)) x).map_eq]
      · congr 2; rw [zpow_neg, inv_pow, inv_inv, abs_of_pos (pow_pos (zpow_pos (by norm_num) k) d)]
      · exact hm1.aemeasurable
    have hsub : dyadicCube d k (cubeIndex d k x) ⊆ e '' unitBox d := by
      intro y hy
      refine ⟨((2 : ℝ) ^ k) • (y - x), ?_, ?_⟩
      · intro i
        have hxi := mem_dyadicCube_cubeIndex d k x i
        have hyi := hy i
        change -1 ≤ (2 : ℝ) ^ k * (y i - x i) ∧ (2 : ℝ) ^ k * (y i - x i) ≤ 1
        have hdiff1 : -((2 : ℝ) ^ (-k)) ≤ y i - x i := by linarith
        have hdiff2 : y i - x i ≤ (2 : ℝ) ^ (-k) := by linarith
        have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
        constructor
        · have := mul_le_mul_of_nonneg_left hdiff1 h2k.le; rwa [mul_neg, hinv] at this
        · have := mul_le_mul_of_nonneg_left hdiff2 h2k.le; rwa [hinv] at this
      · rw [hcoe]; dsimp only
        rw [smul_smul, show (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 by rw [mul_comm, hinv], one_smul]
        abel
    have hchg := lintegral_map_equiv (fun y => (dyadicCube d k (cubeIndex d k x)).indicator
      (fun y => ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) y) e (μ := volume)
    rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator (measurableSet_dyadicCubeL d _ _)] at hchg
    rw [hchg]
    rw [← lintegral_indicator (measurableSet_unitBox d)]
    refine lintegral_mono fun z => ?_
    rw [hcoe]
    by_cases hz : z ∈ unitBox d
    · rw [Set.indicator_of_mem hz]
      exact Set.indicator_le_self _ _ _
    · by_cases hy : x + ((2 : ℝ) ^ (-k)) • z ∈ dyadicCube d k (cubeIndex d k x)
      · exfalso
        obtain ⟨z', hz', heqz⟩ := hsub hy
        have : z' = z := e.injective (by rw [hcoe]; exact heqz)
        exact hz (this ▸ hz')
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hz]
  -- Finite `K` bound from `marcinkiewicz_weak1_strong2` on `sqFnK β K`
  let S_K : ℕ → Space d → ℝ≥0∞ := fun K x =>
    (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
      ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) ^ (p / 2)
  have hSK_le : ∀ K : ℕ, ∫⁻ x : Space d, S_K K x ≤ ENNReal.ofReal C_sq * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p := by
    intro K
    have hpt_K : ∀ x : Space d, S_K K x ≤ ENNReal.ofReal (sqFnK β K (fun y => f y) x) ^ p := by
      intro x
      have hsum_le : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
            ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ) ≤
          ENNReal.ofReal (sqFnK β K (fun y => f y) x) ^ (2 : ℝ) := by
        have hbox_fin : volume (unitBox d) < ⊤ := by rw [volume_unitBox]; exact ENNReal.ofReal_lt_top
        have hsq_eq : ENNReal.ofReal (sqFnK β K (fun y => f y) x) ^ (2 : ℝ) =
            ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∫⁻ z in unitBox d, ENNReal.ofReal ‖f_k k (x + ((2 : ℝ) ^ (-k)) • z)‖ ^ (2 : ℝ) := by
          have hnn : 0 ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∫ z in unitBox d,
              ‖∫ y : Space d, psiDil (𝓕⁻ β) k (x + ((2 : ℝ) ^ (-k)) • z - y) * f y‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sqFnK,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hnn,
            ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [← hfk_conv k]
          have hfk_cont : Continuous (f_k k) := by
            have heq : f_k k = invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ) := rfl
            refine continuous_invFourierTransform ?_
            have hft_int : Integrable (fourierTransform (fun y => f y)) volume := by
              have h1 : fourierTransform (fun y => f y) = fun ξ => (𝓕 f) ξ := by
                ext ξ; rw [fourierTransform_eq_fourier]; exact (congrFun (SchwartzMap.fourier_coe f) ξ).symm
              rw [h1]; exact (𝓕 f).integrable (μ := volume)
            obtain ⟨M, hM⟩ := β.decay' 0 0
            refine (hft_int.norm.const_mul (max M 0)).mono'
              ((β.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul hft_int.aestronglyMeasurable)
              (Eventually.of_forall fun ξ => ?_)
            rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h0 := hM (((2 : ℝ) ^ (-k)) • ξ)
            simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0; exact h0.trans (le_max_left _ _)
          have hint_box : IntegrableOn (fun z : Space d => ‖f_k k (x + ((2 : ℝ) ^ (-k)) • z)‖ ^ 2) (unitBox d) volume := by
            have hft_int : Integrable (fourierTransform (fun y => f y)) volume := by
              have h1 : fourierTransform (fun y => f y) = fun ξ => (𝓕 f) ξ := by
                ext ξ; rw [fourierTransform_eq_fourier]; exact (congrFun (SchwartzMap.fourier_coe f) ξ).symm
              rw [h1]; exact (𝓕 f).integrable (μ := volume)
            obtain ⟨Mβ, hMβ⟩ := β.decay' 0 0
            set Mfk : ℝ := max Mβ 0 * ∫ ξ : Space d, ‖fourierTransform (fun y => f y) ξ‖
            have hfk_bdd : ∀ w : Space d, ‖f_k k w‖ ≤ Mfk := fun w => by
              refine (norm_integral_le_integral_norm _).trans ?_
              have hle : ∀ ξ : Space d, ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ w ξ)‖ ≤
                  max Mβ 0 * ‖fourierTransform (fun y => f y) ξ‖ := fun ξ => by
                rw [norm_mul, norm_mul, norm_ePhase, mul_one]
                have h0 := hMβ (((2 : ℝ) ^ (-k)) • ξ); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
                exact mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ _)) (norm_nonneg _)
              have hint_l : Integrable (fun ξ : Space d =>
                  ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ w ξ)‖) volume :=
                (hft_int.norm.const_mul (max Mβ 0)).mono'
                  (((β.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul hft_int.aestronglyMeasurable).mul
                    (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable).norm
                  (Eventually.of_forall fun ξ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hle ξ)
              exact (integral_mono hint_l (hft_int.norm.const_mul _) hle).trans_eq (integral_const_mul _ _)
            exact (integrableOn_const (hs := hbox_fin.ne) (C := Mfk ^ 2)).mono'
              ((hfk_cont.comp (continuous_const.add (continuous_const_smul _))).norm.pow 2).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hfk_bdd _) 2)
          rw [ofReal_integral_eq_lintegral_ofReal hint_box (Eventually.of_forall fun _ => sq_nonneg _)]
          refine lintegral_congr fun z => by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [hsq_eq]
        exact Finset.sum_le_sum fun k _ => hcube_le_box k x
      calc S_K K x
          ≤ (ENNReal.ofReal (sqFnK β K (fun y => f y) x) ^ (2 : ℝ)) ^ (p / 2) :=
            ENNReal.rpow_le_rpow hsum_le (by positivity)
        _ = ENNReal.ofReal (sqFnK β K (fun y => f y) x) ^ p := by
            rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
    exact (lintegral_mono hpt_K).trans
      (marcinkiewicz_weak1_strong2 hp1 hp2 hA_cz hB_2 (sqFnK β K)
        (fun _ _ => Real.sqrt_nonneg _) (fun _ hh => sqFnK_measurable β K hh)
        (fun _ _ hm₁ hm₂ h1 h2 x => sqFnK_subadditive β K hm₁ hm₂ h1 h2 x)
        (fun _ hm hi t ht => hweak1 K _ hm hi t ht)
        (fun _ hm hi hl2 => hstrong2 K _ hm hi hl2)
        f.continuous.measurable (f.integrable (μ := volume)))
  -- Pass `K → ∞` via `lintegral_iSup`!
  have hSK_meas : ∀ K : ℕ, Measurable (S_K K) := fun K => by
    refine (Finset.measurable_sum _ fun k _ => ?_).pow_const (p / 2)
    refine measurable_const.mul ?_
    -- `x ↦ ∫⁻ y in dyadicCube d k (cubeIndex d k x), ...` is constant on each cube `dyadicCube d k ν`, hence measurable!
    have hidx_meas : Measurable (cubeIndex d k) := by
      intro s _
      have hpre : cubeIndex d k ⁻¹' s = ⋃ ν ∈ s, dyadicCube d k ν := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion]
        constructor
        · intro hx; exact ⟨cubeIndex d k x, hx, mem_dyadicCube_cubeIndex d k x⟩
        · rintro ⟨ν, hν, hxν⟩
          have heq : cubeIndex d k x = ν := by
            by_contra hne
            exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hne)
              (mem_dyadicCube_cubeIndex d k x) hxν
          rwa [heq]
      rw [hpre]
      exact MeasurableSet.biUnion (Set.to_countable s) fun ν _ => measurableSet_dyadicCubeL d _ _
    exact (measurable_of_countable (fun ν : Fin d → ℤ =>
      ∫⁻ y in dyadicCube d k ν, ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ))).comp hidx_meas
  have hSK_mono : Monotone S_K := fun K₁ K₂ h12 x =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega))) (by positivity)
  have hS_eq_sup : ∀ x : Space d, (S_sq x) ^ (p / 2) = ⨆ K : ℕ, S_K K x := fun x => by
    have htsum_sup : S_sq x = ⨆ K : ℕ, ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ) := by
      dsimp only [S_sq]
      rw [ENNReal.tsum_eq_iSup_sum]
      refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun K =>
        le_iSup (fun s : Finset ℤ => ∑ k ∈ s, ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ))
          (Finset.Icc (-(K : ℤ)) (K : ℤ)))
      set M := s.sup (fun k => k.natAbs)
      have hsub : s ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun k hk => by
        have hle : k.natAbs ≤ M := Finset.le_sup (f := fun j : ℤ => j.natAbs) hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.sum_le_sum_of_subset hsub).trans (le_iSup (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) M)
    rw [htsum_sup]
    refine le_antisymm (ennreal_iSup_rpow_le _ (by positivity))
      (iSup_le fun K => ENNReal.rpow_le_rpow (le_iSup (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) K) (by positivity))
  simp_rw [hS_eq_sup]
  rw [lintegral_iSup hSK_meas hSK_mono]
  exact iSup_le hSK_le

/-! ### Section 9.2 Helpers: Inner Fourier `L^∞` Bound & Inner Dyadic `L^p` Summation -/

/-- Uniform `L^∞` Fourier multiplier bound on `𝓕 ψ * 𝓕(H · 1_{|x| ≤ L})` via `SigmaExpansionProp`
and `weak_radial_pair_bound`. -/
private lemma inner_multiplier_Linf_bound
    (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC_ψ : 0 < C_ψ)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ (H₀ : ℝ → ℂ), Measurable H₀ → (∃ M_H : ℝ, ∀ r, ‖H₀ r‖ ≤ M_H) →
        eLorentzNorm (fun x : Space d => H₀ ‖x‖) p q volume ≤ 1 →
        ∀ (L : ℝ), 0 < L → ∀ (ξ : Space d),
          ‖fourierTransform (fun x => ψ x) ξ *
            fourierTransform (fun z : Space d => if ‖z‖ ≤ L then H₀ ‖z‖ else 0) ξ‖ ≤ C_in := by
  have hp : 0 < p := by linarith
  have hq0 : q ≠ 0 := by intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  have hs_pos : 0 < sDecay d := sDecay_pos hd
  have hdual_lt_s : (d : ℝ) * (1 - 1 / p) < sDecay d := dual_sDecay_gt_dim hd hp1 hpc
  have hdual_pos : 0 < (d : ℝ) * (1 - 1 / p) :=
    mul_pos (by exact_mod_cast (by omega : 0 < d)) (sub_pos.mpr ((div_lt_one hp).mpr hp1))
  obtain ⟨C_pair, hC_pair, hpair⟩ := weak_radial_pair_bound d hd hp1 hpc
  obtain ⟨C_w, hC_w, hweak_le⟩ := eLorentzNorm_weak_le hp hq0
  obtain ⟨b_pos, b_neg, _, _, hsig_eq, hsig_bdd, _⟩ := hSig
  obtain ⟨C_sig0, hC_sig0, hsig0⟩ := hsig_bdd 0
  let ω_sph : ℝ≥0∞ := (volume : Measure (Space d)).toSphere univ
  have hω_fin : ω_sph < ⊤ := measure_lt_top _ _
  set ωR : ℝ := ω_sph.toReal
  have hωR_pos : 0 < ωR := ENNReal.toReal_pos (sphereMeasure_univ_pos d hd).ne' hω_fin.ne
  -- Combined sphere Fourier decay: `‖∫ e(-⟨z, ξ⟩) ∂σ_r‖ ≤ C_s * r^{d-1} * (1 + ‖ξ‖ * r)^{-s}`
  set C_s : ℝ := (2 : ℝ) ^ sDecay d * (ωR + 2 * C_sig0)
  have hC_s_pos : 0 < C_s := by positivity
  have hsig_comb : ∀ (r : ℝ), 0 < r → ∀ (ξ : Space d), ξ ≠ 0 →
      ‖∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ ≤
        C_s * r ^ (d - 1) * (1 + ‖ξ‖ * r) ^ (-sDecay d) := by
    intro r hr ξ hξ
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    by_cases h1 : ‖ξ‖ * r ≤ 1
    · haveI : IsFiniteMeasure (sphereMeasure d r) := isFiniteMeasure_sphereMeasure d r
      have htriv : ‖∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ ≤ ωR * r ^ (d - 1) := by
        calc ‖∫ z, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖
            ≤ ∫ z, ‖ePhase (-inner ℝ z ξ)‖ ∂(sphereMeasure d r) := norm_integral_le_integral_norm _
          _ = ∫ _z, (1 : ℝ) ∂(sphereMeasure d r) := integral_congr_ae (Eventually.of_forall fun z => norm_ePhase _)
          _ = (sphereMeasure d r univ).toReal := by rw [integral_const, smul_eq_mul, mul_one]; rfl
          _ = ωR * r ^ (d - 1) := by
              unfold sphereMeasure
              have hm : Measurable (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d)) :=
                (continuous_const_smul r).measurable.comp continuous_subtypeVal.measurable
              rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ,
                Set.preimage_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm]
      have hpow : (2 : ℝ) ^ (-sDecay d) ≤ (1 + ‖ξ‖ * r) ^ (-sDecay d) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2cancel : (2 : ℝ) ^ sDecay d * (2 : ℝ) ^ (-sDecay d) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      calc ‖∫ z, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖
          ≤ ωR * r ^ (d - 1) := htriv
        _ = (2 : ℝ) ^ sDecay d * ωR * r ^ (d - 1) * (2 : ℝ) ^ (-sDecay d) := by
            calc ωR * r ^ (d - 1) = ((2 : ℝ) ^ sDecay d * (2 : ℝ) ^ (-sDecay d)) * (ωR * r ^ (d - 1)) := by rw [h2cancel, one_mul]
              _ = _ := by ring
        _ ≤ C_s * r ^ (d - 1) * (1 + ‖ξ‖ * r) ^ (-sDecay d) := by
            have hle1 : (2 : ℝ) ^ sDecay d * ωR ≤ C_s := by dsimp only [C_s]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (sDecay d)]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr.le _)) hpow (by positivity) (by positivity)
    · push Not at h1
      have hvr : 0 < r * ‖ξ‖ := mul_pos hr hξpos
      have hbp := (hsig0 (r * ‖ξ‖) hvr).1
      have hbn := (hsig0 (r * ‖ξ‖) hvr).2
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at hbp hbn
      have hst : ‖∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ ≤
          2 * C_sig0 * (r / ‖ξ‖) ^ sDecay d := by
        rw [hsig_eq r hr ξ hξ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hr.le hξpos.le) _)]
        have htri : ‖ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)‖ ≤ 2 * C_sig0 := by
          calc _ ≤ ‖ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖)‖ + ‖ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖)‖ := norm_add_le _ _
            _ = ‖b_pos (r * ‖ξ‖)‖ + ‖b_neg (r * ‖ξ‖)‖ := by simp [norm_ePhase]
            _ ≤ C_sig0 + C_sig0 := add_le_add hbp hbn
            _ = 2 * C_sig0 := by ring
        calc (r / ‖ξ‖) ^ sDecay d * _ ≤ (r / ‖ξ‖) ^ sDecay d * (2 * C_sig0) :=
              mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (div_nonneg hr.le hξpos.le) _)
          _ = _ := mul_comm _ _
      have hr_id : (r / ‖ξ‖) ^ sDecay d = r ^ (d - 1) * (‖ξ‖ * r) ^ (-sDecay d) := by
        rw [Real.div_rpow hr.le hξpos.le, Real.mul_rpow hξpos.le hr.le, Real.rpow_neg hξpos.le,
          Real.rpow_neg hr.le, div_eq_mul_inv]
        have hr_pow : r ^ sDecay d = r ^ (d - 1) * (r ^ sDecay d)⁻¹ := by
          have h2s : sDecay d + sDecay d = ((d - 1 : ℕ) : ℝ) := by
            unfold sDecay; rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
          rw [← Real.rpow_natCast r (d - 1), ← h2s, Real.rpow_add hr,
            mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', mul_one]
        conv_lhs => rw [hr_pow]
        ring
      have hpow_le : (‖ξ‖ * r) ^ (-sDecay d) ≤ (2 : ℝ) ^ sDecay d * (1 + ‖ξ‖ * r) ^ (-sDecay d) := by
        have hcomp : 1 + ‖ξ‖ * r ≤ 2 * (‖ξ‖ * r) := by linarith
        have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖ξ‖ * r) hcomp (by linarith : -sDecay d ≤ 0)
        rw [Real.mul_rpow (by norm_num) (mul_pos hξpos hr).le] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sDecay d))
        have h2c : (2 : ℝ) ^ sDecay d * (2 : ℝ) ^ (-sDecay d) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
        rwa [← mul_assoc, h2c, one_mul] at hmul
      calc ‖∫ z, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖
          ≤ 2 * C_sig0 * (r ^ (d - 1) * (‖ξ‖ * r) ^ (-sDecay d)) := hr_id ▸ hst
        _ ≤ 2 * C_sig0 * (r ^ (d - 1) * ((2 : ℝ) ^ sDecay d * (1 + ‖ξ‖ * r) ^ (-sDecay d))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hr.le _)) (by positivity)
        _ = ((2 : ℝ) ^ sDecay d * (2 * C_sig0)) * r ^ (d - 1) * (1 + ‖ξ‖ * r) ^ (-sDecay d) := by ring
        _ ≤ C_s * r ^ (d - 1) * (1 + ‖ξ‖ * r) ^ (-sDecay d) := by
            have hle1 : (2 : ℝ) ^ sDecay d * (2 * C_sig0) ≤ C_s := by
              dsimp only [C_s]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (sDecay d)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr.le _)) (by positivity)
  set C_in : ℝ := C_ψ * (C_s * ωR⁻¹ * C_pair * C_w)
  refine ⟨C_in, by positivity, fun H₀ hH₀_m ⟨M_H, hM_H⟩ hH_lor L hL ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    have hψ0 : fourierTransform (fun x => ψ x) 0 = 0 := by
      have := hvan 0; simp only [norm_zero, zero_pow (by omega : d + 2 ≠ 0), mul_zero] at this
      exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
    rw [hψ0, zero_mul, norm_zero]; positivity
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let H_s : Space d → ℂ := fun z => if ‖z‖ ≤ L then H₀ ‖z‖ else 0
    have hHs_int : Integrable (fun z : Space d => H_s z * ePhase (-inner ℝ z ξ)) volume := by
      have hball_fin : volume (Metric.closedBall (0 : Space d) L) < ⊤ :=
        (isCompact_closedBall (0 : Space d) L).measure_lt_top
      have hmeas : Measurable (fun z : Space d => H_s z * ePhase (-inner ℝ z ξ)) :=
        ((hH₀_m.comp continuous_norm.measurable).ite (measurableSet_le continuous_norm.measurable measurable_const)
          measurable_const).mul (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).measurable
      refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := hball_fin.ne) (C := max M_H 0))).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_ePhase, mul_one]
      by_cases hz : ‖z‖ ≤ L
      · have hmem : z ∈ Metric.closedBall (0 : Space d) L := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        rw [Set.indicator_of_mem hmem]; simp only [H_s, hz, ite_true]; exact (hM_H ‖z‖).trans (le_max_left _ _)
      · have hnot : z ∉ Metric.closedBall (0 : Space d) L := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        rw [Set.indicator_of_notMem hnot]; simp [H_s, hz]
    -- Bound `ENNReal.ofReal ‖fourierTransform H_s ξ‖` via `integral_space_eq_sphereMeasure` + `weak_radial_pair_bound`!
    have hHs_ft_le : ENNReal.ofReal ‖fourierTransform H_s ξ‖ ≤
        ENNReal.ofReal (C_s * ωR⁻¹ * C_pair * C_w * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) := by
      have hsp_eq : fourierTransform H_s ξ =
          ∫ r in Ioi (0 : ℝ), (if r ≤ L then H₀ r else 0) *
            ∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r) := by
        unfold fourierTransform
        rw [integral_space_eq_sphereMeasure hd hHs_int]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [sphereMeasure_integral_eq hr, sphereMeasure_integral_eq hr]
        rw [show (if r ≤ L then H₀ r else 0) * ((((r ^ (d - 1) : ℝ) : ℂ) *
            ∫ u : Metric.sphere (0 : Space d) 1, ePhase (-inner ℝ (r • (u : Space d)) ξ) ∂volume.toSphere)) =
            (((r ^ (d - 1) : ℝ) : ℂ) * ((if r ≤ L then H₀ r else 0) *
            ∫ u : Metric.sphere (0 : Space d) 1, ePhase (-inner ℝ (r • (u : Space d)) ξ) ∂volume.toSphere)) by ring]
        congr 1; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have hnu : ‖r • (u : Space d)‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr.out.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
        simp only [H_s, hnu]
      have h1 : ENNReal.ofReal ‖∫ r in Ioi (0 : ℝ), (if r ≤ L then H₀ r else 0) *
            ∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ ≤
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (C_s * r ^ (d - 1) * ‖H₀ r‖ * (1 + ‖ξ‖ * r) ^ (-sDecay d)) := by
        rw [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_)
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), norm_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have hHle : ‖if r ≤ L then H₀ r else 0‖ ≤ ‖H₀ r‖ := by split_ifs <;> simp
        calc ‖if r ≤ L then H₀ r else 0‖ * ‖∫ z, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖
            ≤ ‖H₀ r‖ * (C_s * r ^ (d - 1) * (1 + ‖ξ‖ * r) ^ (-sDecay d)) :=
              mul_le_mul hHle (hsig_comb r hr ξ hξ) (norm_nonneg _) (norm_nonneg _)
          _ = _ := by ring
      have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (C_s * r ^ (d - 1) * ‖H₀ r‖ * (1 + ‖ξ‖ * r) ^ (-sDecay d)) =
          ENNReal.ofReal (C_s * ωR⁻¹) *
            ∫⁻ x : Space d, ENNReal.ofReal ‖H₀ ‖x‖‖ * ENNReal.ofReal ((1 + ‖ξ‖ * ‖x‖) ^ (-sDecay d)) := by
        have hm_pol : Measurable (fun x : Space d =>
            ENNReal.ofReal ‖H₀ ‖x‖‖ * ENNReal.ofReal ((1 + ‖ξ‖ * ‖x‖) ^ (-sDecay d))) :=
          (ENNReal.continuous_ofReal.measurable.comp (hH₀_m.comp continuous_norm.measurable).norm).mul
            (ENNReal.continuous_ofReal.measurable.comp
              ((continuous_const.add (continuous_const.mul continuous_norm)).measurable.pow_const (-sDecay d)))
        have hpol := polar_lintegral_eq hd hm_pol
        have hrad_const : ∀ u : Metric.sphere (0 : Space d) 1,
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
              (ENNReal.ofReal ‖H₀ ‖r • (u : Space d)‖‖ * ENNReal.ofReal ((1 + ‖ξ‖ * ‖r • (u : Space d)‖) ^ (-sDecay d))) =
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * ‖H₀ r‖ * (1 + ‖ξ‖ * r) ^ (-sDecay d)) := fun u => by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          have hnu : ‖r • (u : Space d)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr.out.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
          rw [hnu, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hr.out.le _), mul_assoc]
        rw [hpol]
        simp_rw [hrad_const]
        have htoS : (volume : Measure (Space d)).toSphere Set.univ = ENNReal.ofReal ωR :=
          (ENNReal.ofReal_toReal hω_fin.ne).symm
        rw [lintegral_const, htoS]
        have hpull : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (C_s * r ^ (d - 1) * ‖H₀ r‖ * (1 + ‖ξ‖ * r) ^ (-sDecay d)) =
            ENNReal.ofReal C_s * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * ‖H₀ r‖ * (1 + ‖ξ‖ * r) ^ (-sDecay d)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [← ENNReal.ofReal_mul hC_s_pos.le]; congr 1; ring
        rw [hpull, ENNReal.ofReal_mul hC_s_pos.le, mul_assoc (ENNReal.ofReal C_s)]
        congr 1
        rw [mul_comm (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * ‖H₀ r‖ * (1 + ‖ξ‖ * r) ^ (-sDecay d))),
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hωR_pos.le),
          inv_mul_cancel₀ hωR_pos.ne', ENNReal.ofReal_one, one_mul]
      have hweak := (hweak_le (fun x : Space d => H₀ ‖x‖) volume).trans
        (mul_le_mul le_rfl hH_lor zero_le zero_le)
      rw [mul_one] at hweak
      calc ENNReal.ofReal ‖fourierTransform H_s ξ‖
          = ENNReal.ofReal ‖∫ r in Ioi (0 : ℝ), (if r ≤ L then H₀ r else 0) *
              ∫ z : Space d, ePhase (-inner ℝ z ξ) ∂(sphereMeasure d r)‖ := by rw [hsp_eq]
        _ ≤ ENNReal.ofReal (C_s * ωR⁻¹) *
              ∫⁻ x : Space d, ENNReal.ofReal ‖H₀ ‖x‖‖ * ENNReal.ofReal ((1 + ‖ξ‖ * ‖x‖) ^ (-sDecay d)) :=
            h1.trans_eq h2
        _ ≤ ENNReal.ofReal (C_s * ωR⁻¹) *
              (ENNReal.ofReal (C_pair * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) *
                eLorentzNorm (fun x : Space d => H₀ ‖x‖) p ⊤ volume) :=
            mul_le_mul le_rfl (hpair ‖ξ‖ hξpos (fun x => H₀ ‖x‖) (hH₀_m.comp continuous_norm.measurable)) zero_le zero_le
        _ ≤ ENNReal.ofReal (C_s * ωR⁻¹) *
              (ENNReal.ofReal (C_pair * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) * ENNReal.ofReal C_w) :=
            mul_le_mul le_rfl (mul_le_mul le_rfl hweak zero_le zero_le) zero_le zero_le
        _ = ENNReal.ofReal (C_s * ωR⁻¹ * C_pair * C_w * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hHs_real : ‖fourierTransform H_s ξ‖ ≤ C_s * ωR⁻¹ * C_pair * C_w * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hHs_ft_le
    have hψ_dual : ‖fourierTransform (fun x => ψ x) ξ‖ * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p)) ≤ C_ψ := by
      have hdual_lt_d2 : (d : ℝ) * (1 - 1 / p) ≤ ((d + 2 : ℕ) : ℝ) := by
        have : sDecay d ≤ ((d + 2 : ℕ) : ℝ) := by
          unfold sDecay; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
        linarith
      by_cases h1 : ‖ξ‖ ≤ 1
      · have hpow : ‖ξ‖ ^ (d + 2) * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p)) ≤ 1 := by
          rw [← Real.rpow_natCast ‖ξ‖ (d + 2), ← Real.rpow_add hξpos]
          exact Real.rpow_le_one (norm_nonneg ξ) h1 (by linarith)
        calc ‖fourierTransform (fun x => ψ x) ξ‖ * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))
            ≤ (C_ψ * ‖ξ‖ ^ (d + 2)) * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p)) :=
              mul_le_mul_of_nonneg_right (hvan ξ) (Real.rpow_nonneg (norm_nonneg ξ) _)
          _ = C_ψ * (‖ξ‖ ^ (d + 2) * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) := by ring
          _ ≤ C_ψ * 1 := mul_le_mul_of_nonneg_left hpow hC_ψ.le
          _ = C_ψ := mul_one _
      · push Not at h1
        have hdec1 : (1 + ‖ξ‖) ^ (-(d + 2 : ℝ)) ≤ 1 := by
          have := Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + ‖ξ‖)
            (by linarith [Nat.cast_nonneg (α := ℝ) d] : -(d + 2 : ℝ) ≤ 0)
          rwa [Real.one_rpow] at this
        have hpow1 : ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p)) ≤ 1 := by
          have := Real.rpow_le_rpow_of_nonpos zero_lt_one h1.le (by linarith : -(d : ℝ) * (1 - 1 / p) ≤ 0)
          rwa [Real.one_rpow] at this
        calc ‖fourierTransform (fun x => ψ x) ξ‖ * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))
            ≤ (C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) * 1 :=
              mul_le_mul (hdec ξ) hpow1 (Real.rpow_nonneg (norm_nonneg ξ) _) (by positivity)
          _ ≤ (C_ψ * 1) * 1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec1 hC_ψ.le) zero_le_one
          _ = C_ψ := by ring
    rw [norm_mul]
    calc ‖fourierTransform (fun x => ψ x) ξ‖ * ‖fourierTransform H_s ξ‖
        ≤ ‖fourierTransform (fun x => ψ x) ξ‖ * (C_s * ωR⁻¹ * C_pair * C_w * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) :=
          mul_le_mul_of_nonneg_left hHs_real (norm_nonneg _)
      _ = (‖fourierTransform (fun x => ψ x) ξ‖ * ‖ξ‖ ^ (-(d : ℝ) * (1 - 1 / p))) * (C_s * ωR⁻¹ * C_pair * C_w) := by ring
      _ ≤ C_ψ * (C_s * ωR⁻¹ * C_pair * C_w) := mul_le_mul_of_nonneg_right hψ_dual (by positivity)

/-- Strong `L^p` summation over `j ∈ J` for inner pieces `U j` obeying support & `L²` bounds
`|supp U_j| ≤ C_E * vO_j` and `‖U_j‖_{L²}² ≤ C_2 * 2^{2j} * vO_j` (`1 < p < 2`). -/
private lemma inner_sum_Lp_bound
    {d : ℕ} {p C_E C_2 : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hCE : 0 < C_E) (hC2 : 0 < C_2) :
    ∃ C_in : ℝ, 0 < C_in ∧
      ∀ (J : Finset ℤ) (U : ℤ → Space d → ℂ) (E : ℤ → Set (Space d)) (vO : ℤ → ℝ≥0∞),
        (∀ j ∈ J, Measurable (U j)) →
        (∀ j ∈ J, ∀ x, x ∉ E j → U j x = 0) →
        (∀ j ∈ J, volume (E j) ≤ ENNReal.ofReal C_E * vO j) →
        (∀ j ∈ J, ∫⁻ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C_2 * ((2 : ℝ) ^ j) ^ 2) * vO j) →
        ∫⁻ x : Space d, ENNReal.ofReal ‖∑ j ∈ J, U j x‖ ^ p ≤
          ENNReal.ofReal C_in * ∑ j ∈ J, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * vO j := by
  have hp : 0 < p := by linarith
  set ε : ℝ := (2 - p) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have h2εp_pos : 0 < 2 - ε - p := by dsimp only [ε]; linarith
  have hq1 : (2 : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  have hq2 : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  have hq3 : (2 : ℝ) ^ (-(2 - ε - p)) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  set K_ε : ℝ := (1 - (2 : ℝ) ^ (-ε))⁻¹
  have hKε_pos : 0 < K_ε := inv_pos.mpr (sub_pos.mpr hq1)
  set C_in : ℝ := (2 : ℝ) ^ p * (C_E * (1 - (2 : ℝ) ^ (-p))⁻¹ + C_2 * K_ε * (1 - (2 : ℝ) ^ (-(2 - ε - p)))⁻¹)
  have hCin_pos : 0 < C_in := by
    have : 0 < (1 - (2 : ℝ) ^ (-p))⁻¹ := inv_pos.mpr (sub_pos.mpr hq2)
    have : 0 < (1 - (2 : ℝ) ^ (-(2 - ε - p)))⁻¹ := inv_pos.mpr (sub_pos.mpr hq3)
    positivity
  refine ⟨C_in, hCin_pos, fun J U E vO hU_m hU_supp hE_vol hU_L2 => ?_⟩
  let S : Space d → ℂ := fun x => ∑ j ∈ J, U j x
  -- 1. Dyadic layer cake: `∫⁻ ‖S‖^p ≤ 2^p * ∑' n : ℤ, 2^{np} * vol {2^n < ‖S‖}`
  have hdyadic_lc : ∫⁻ x : Space d, ENNReal.ofReal ‖S x‖ ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) *
        ∑' n : ℤ, ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) * volume {x : Space d | (2 : ℝ) ^ n < ‖S x‖} := by
    have hpt : ∀ x : Space d, ENNReal.ofReal ‖S x‖ ^ p ≤
        ∑' n : ℤ, ({y : Space d | (2 : ℝ) ^ n < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n + 1)}).indicator
          (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ p)) x := by
      intro x
      by_cases hx : ‖S x‖ = 0
      · simp [hx, ENNReal.zero_rpow_of_pos hp]
      · have hxpos : 0 < ‖S x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
        set n₀ : ℤ := Int.ceil (Real.log ‖S x‖ / Real.log 2) - 1
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt : (2 : ℝ) ^ n₀ < ‖S x‖ := by
          have h1 : (n₀ : ℝ) < Real.log ‖S x‖ / Real.log 2 := by
            have := Int.ceil_lt_add_one (Real.log ‖S x‖ / Real.log 2)
            simp only [n₀, Int.cast_sub, Int.cast_one]; linarith
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hxpos]
          exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hlog2).mp h1)
        have hle : ‖S x‖ ≤ (2 : ℝ) ^ (n₀ + 1) := by
          have h1 : Real.log ‖S x‖ / Real.log 2 ≤ ((n₀ + 1 : ℤ) : ℝ) := by
            have := Int.le_ceil (Real.log ‖S x‖ / Real.log 2)
            simp only [n₀, sub_add_cancel]; exact this
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hxpos]
          exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ hlog2).mp h1)
        have hmem_n0 : x ∈ {y : Space d | (2 : ℝ) ^ n₀ < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n₀ + 1)} := ⟨hlt, hle⟩
        have hterm : ENNReal.ofReal ‖S x‖ ^ p ≤
            ({y : Space d | (2 : ℝ) ^ n₀ < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n₀ + 1)}).indicator
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n₀ + 1)) ^ p)) x := by
          rw [Set.indicator_of_mem hmem_n0, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hle hp.le)
        exact hterm.trans (ENNReal.le_tsum (f := fun n : ℤ =>
          ({y : Space d | (2 : ℝ) ^ n < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n + 1)}).indicator
            (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ p)) x) n₀)
    have hS_m : Measurable S := Finset.measurable_sum J hU_m
    calc ∫⁻ x : Space d, ENNReal.ofReal ‖S x‖ ^ p
        ≤ ∫⁻ x : Space d, ∑' n : ℤ, ({y : Space d | (2 : ℝ) ^ n < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n + 1)}).indicator
            (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ p)) x := lintegral_mono hpt
      _ = ∑' n : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ p) *
            volume {y : Space d | (2 : ℝ) ^ n < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n + 1)} := by
          rw [lintegral_tsum]
          · refine tsum_congr fun n => ?_
            have hm : MeasurableSet {y : Space d | (2 : ℝ) ^ n < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n + 1)} :=
              (measurableSet_lt measurable_const hS_m.norm).inter (measurableSet_le hS_m.norm measurable_const)
            rw [lintegral_indicator hm, setLIntegral_const]
          · intro n
            have hm : MeasurableSet {y : Space d | (2 : ℝ) ^ n < ‖S y‖ ∧ ‖S y‖ ≤ (2 : ℝ) ^ (n + 1)} :=
              (measurableSet_lt measurable_const hS_m.norm).inter (measurableSet_le hS_m.norm measurable_const)
            exact (measurable_const.indicator hm).aemeasurable
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∑' n : ℤ, ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) * volume {x : Space d | (2 : ℝ) ^ n < ‖S x‖} := by
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun n => ?_
          have h2n : ((2 : ℝ) ^ (n + 1)) ^ p = (2 : ℝ) ^ p * ((2 : ℝ) ^ n) ^ p := by
            rw [zpow_add₀ (by norm_num), zpow_one, mul_comm ((2 : ℝ) ^ n),
              Real.mul_rpow (by norm_num) (zpow_nonneg (by norm_num) n)]
          rw [h2n, ENNReal.ofReal_mul (by positivity), mul_assoc]
          exact mul_le_mul le_rfl (mul_le_mul le_rfl (measure_mono fun y hy => hy.1) zero_le zero_le) zero_le zero_le
  -- 2. Level-set bound for each `n : ℤ`
  have hlevel : ∀ n : ℤ,
      volume {x : Space d | (2 : ℝ) ^ n < ‖S x‖} ≤
        (∑ j ∈ J, if n < j then ENNReal.ofReal C_E * vO j else 0) +
        (∑ j ∈ J, if j ≤ n then ENNReal.ofReal (C_2 * K_ε * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) * vO j else 0) := by
    intro n
    let J_hi := J.filter (fun j => n < j)
    let J_lo := J.filter (fun j => j ≤ n)
    have hcov : {x : Space d | (2 : ℝ) ^ n < ‖S x‖} ⊆
        (⋃ j ∈ J_hi, E j) ∪ {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖} := by
      intro x hx
      by_cases hE : ∃ j ∈ J_hi, x ∈ E j
      · obtain ⟨j, hj, hxj⟩ := hE; exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
      · push Not at hE; right
        have hhi0 : ∑ j ∈ J_hi, U j x = 0 :=
          Finset.sum_eq_zero fun j hj => hU_supp j (Finset.mem_filter.mp hj).1 x (hE j hj)
        have hsplit : S x = (∑ j ∈ J_hi, U j x) + (∑ j ∈ J_lo, U j x) := by
          dsimp only [S, J_hi, J_lo]
          rw [← Finset.sum_filter_add_sum_filter_not J (fun j => n < j)]
          congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl; ext j; simp [not_lt]
        have htri : ‖S x‖ ≤ ∑ j ∈ J_lo, ‖U j x‖ := by
          rw [hsplit, hhi0, zero_add]; exact norm_sum_le J_lo _
        exact lt_of_lt_of_le hx htri
    have hhi_vol : volume (⋃ j ∈ J_hi, E j) ≤ ∑ j ∈ J, if n < j then ENNReal.ofReal C_E * vO j else 0 := by
      calc volume (⋃ j ∈ J_hi, E j) ≤ ∑ j ∈ J_hi, volume (E j) := measure_biUnion_finset_le J_hi E
        _ ≤ ∑ j ∈ J_hi, ENNReal.ofReal C_E * vO j := Finset.sum_le_sum fun j hj => hE_vol j (Finset.mem_filter.mp hj).1
        _ = ∑ j ∈ J, if n < j then ENNReal.ofReal C_E * vO j else 0 := by rw [Finset.sum_filter]
    -- Chebyshev + Cauchy–Schwarz with weight `2^{-ε(n-j)/2}` on `J_lo`
    have hcs_lo : ∀ x : Space d,
        (∑ j ∈ J_lo, ‖U j x‖) ^ 2 ≤ K_ε * ∑ j ∈ J_lo, (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ)) * ‖U j x‖ ^ 2 := by
      intro x
      have hrew : ∑ j ∈ J_lo, ‖U j x‖ =
          ∑ j ∈ J_lo, (2 : ℝ) ^ (-ε * ((n - j : ℤ) : ℝ) / 2) * ((2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ) / 2) * ‖U j x‖) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -ε * ((n - j : ℤ) : ℝ) / 2 + ε * ((n - j : ℤ) : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      have hwt_sum : ∑ j ∈ J_lo, ((2 : ℝ) ^ (-ε * ((n - j : ℤ) : ℝ) / 2)) ^ 2 ≤ K_ε := by
        let img := J_lo.image (fun j => (n - j).toNat)
        set M := img.sup id + 1
        have hsub : img ⊆ Finset.range M := fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
        have hinj : Set.InjOn (fun j : ℤ => (n - j).toNat) (J_lo : Set ℤ) := by
          intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_coe, J_lo, Finset.mem_filter] at hj₁ hj₂
          have h1 : ((n - j₁).toNat : ℤ) = n - j₁ := Int.toNat_of_nonneg (by omega)
          have h2 : ((n - j₂).toNat : ℤ) = n - j₂ := Int.toNat_of_nonneg (by omega)
          dsimp only at heq; omega
        have hterm : ∀ j ∈ J_lo, ((2 : ℝ) ^ (-ε * ((n - j : ℤ) : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ (-ε)) ^ (n - j).toNat := by
          intro j hj
          have hjn : j ≤ n := (Finset.mem_filter.mp hj).2
          have hcast : ((n - j).toNat : ℤ) = n - j := Int.toNat_of_nonneg (by omega)
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) _, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; rw [show (((n - j).toNat : ℕ) : ℝ) = ((n - j : ℤ) : ℝ) by exact_mod_cast hcast]; push_cast; ring
        have hgeom : ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-ε)) ^ m ≤ K_ε := by
          rw [geom_sum_eq hq1.ne]
          have hnn : 0 ≤ ((2 : ℝ) ^ (-ε)) ^ M := by positivity
          have hden : 0 < 1 - (2 : ℝ) ^ (-ε) := sub_pos.mpr hq1
          rw [show (((2 : ℝ) ^ (-ε)) ^ M - 1) / ((2 : ℝ) ^ (-ε) - 1) =
              (1 - ((2 : ℝ) ^ (-ε)) ^ M) / (1 - (2 : ℝ) ^ (-ε)) by rw [← neg_div_neg_eq]; ring_nf]
          exact (div_le_iff₀ hden).mpr (by
            have h1 : K_ε * (1 - (2 : ℝ) ^ (-ε)) = 1 := inv_mul_cancel₀ hden.ne'
            linarith)
        calc ∑ j ∈ J_lo, ((2 : ℝ) ^ (-ε * ((n - j : ℤ) : ℝ) / 2)) ^ 2
            = ∑ j ∈ J_lo, ((2 : ℝ) ^ (-ε)) ^ (n - j).toNat := Finset.sum_congr rfl hterm
          _ = ∑ m ∈ img, ((2 : ℝ) ^ (-ε)) ^ m := (Finset.sum_image fun j₁ hj₁ j₂ hj₂ h => hinj hj₁ hj₂ h).symm
          _ ≤ ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-ε)) ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ K_ε := hgeom
      rw [hrew]
      refine (Finset.sum_mul_sq_le_sq_mul_sq J_lo _ _).trans ?_
      have h2nd : ∑ j ∈ J_lo, ((2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ) / 2) * ‖U j x‖) ^ 2 =
          ∑ j ∈ J_lo, (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ)) * ‖U j x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; push_cast; ring
      rw [h2nd]
      exact mul_le_mul_of_nonneg_right hwt_sum (Finset.sum_nonneg fun _ _ => by positivity)
    have hlo_vol : volume {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖} ≤
        ∑ j ∈ J, if j ≤ n then ENNReal.ofReal (C_2 * K_ε * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) * vO j else 0 := by
      have hm_lo : MeasurableSet {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖} :=
        measurableSet_lt measurable_const (Finset.measurable_sum J_lo fun j hj => (hU_m j (Finset.mem_filter.mp hj).1).norm)
      have hmk : ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2) * volume {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖} ≤
          ∑ j ∈ J_lo, ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) *
            ∫⁻ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) := by
        have hsum_lint : ∀ (s : Finset ℤ), (∀ j ∈ s, Measurable (U j)) →
            ∫⁻ x : Space d, ∑ j ∈ s, ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) * ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) =
            ∑ j ∈ s, ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) * ∫⁻ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs; simp_rw [Finset.sum_insert ha]
            have hma : Measurable (fun x : Space d =>
                ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - a : ℤ) : ℝ))) * ENNReal.ofReal ‖U a x‖ ^ (2 : ℝ)) :=
              measurable_const.mul ((ENNReal.continuous_ofReal.measurable.comp (hs a (Finset.mem_insert_self a s)).norm).pow_const 2)
            rw [lintegral_add_left hma, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ih fun j hj => hs j (Finset.mem_insert_of_mem hj)]
        rw [← hsum_lint J_lo fun j hj => hU_m j (Finset.mem_filter.mp hj).1]
        calc ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2) * volume {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖}
            = ∫⁻ _ in {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖}, ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2) := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in {x : Space d | (2 : ℝ) ^ n < ∑ j ∈ J_lo, ‖U j x‖},
                ENNReal.ofReal ((∑ j ∈ J_lo, ‖U j x‖) ^ 2) :=
              lintegral_mono_ae ((ae_restrict_mem hm_lo).mono fun x hx =>
                ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zpow_pos (by norm_num) n).le hx.le 2))
          _ ≤ ∫⁻ x : Space d, ENNReal.ofReal ((∑ j ∈ J_lo, ‖U j x‖) ^ 2) := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ x : Space d, ∑ j ∈ J_lo, ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) * ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) := by
              refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hcs_lo x)).trans_eq ?_
              rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
      have h2n2_pos : 0 < ((2 : ℝ) ^ n) ^ 2 := sq_pos_of_pos (zpow_pos (by norm_num) n)
      have hmul := mul_le_mul (le_refl (ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2))⁻¹) hmk zero_le zero_le
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2n2_pos).ne' ENNReal.ofReal_ne_top, one_mul,
        Finset.mul_sum, ← ENNReal.ofReal_inv_of_pos h2n2_pos] at hmul
      refine hmul.trans ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
      calc ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2)⁻¹ * (ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) *
              ∫⁻ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ))
          ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2)⁻¹ * (ENNReal.ofReal (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) *
              (ENNReal.ofReal (C_2 * ((2 : ℝ) ^ j) ^ 2) * vO j)) :=
            mul_le_mul le_rfl (mul_le_mul le_rfl (hU_L2 j hjJ) zero_le zero_le) zero_le zero_le
        _ = ENNReal.ofReal (C_2 * K_ε * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) * vO j := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hpow : (((2 : ℝ) ^ n) ^ 2)⁻¹ * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ)) * ((2 : ℝ) ^ j) ^ 2 =
                (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ)) := by
              rw [← Real.rpow_intCast (2 : ℝ) n, ← Real.rpow_intCast (2 : ℝ) j,
                ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
            calc (((2 : ℝ) ^ n) ^ 2)⁻¹ * (K_ε * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ))) * (C_2 * ((2 : ℝ) ^ j) ^ 2)
                = C_2 * K_ε * ((((2 : ℝ) ^ n) ^ 2)⁻¹ * (2 : ℝ) ^ (ε * ((n - j : ℤ) : ℝ)) * ((2 : ℝ) ^ j) ^ 2) := by ring
              _ = _ := by rw [hpow]
    exact ((measure_mono hcov).trans (measure_union_le _ _)).trans (add_le_add hhi_vol hlo_vol)
  -- 3. Sum over `n : ℤ` and swap with `∑ j ∈ J`!
  have hsum_n_lo : ∀ j : ℤ,
      ∑' n : ℤ, (if n < j then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) else 0) ≤
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ j) ^ p) := by
    intro j
    have heq_nat : ∑' n : ℤ, (if n < j then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) else 0) =
        ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (j - (m + 1 : ℕ))) ^ p) := by
      let e : ℕ ≃ ({n : ℤ | n < j} : Set ℤ) :=
        { toFun := fun m => ⟨j - (m + 1 : ℕ), by change j - ((m + 1 : ℕ) : ℤ) < j; omega⟩
          invFun := fun n => (j - n.1 - 1).toNat
          left_inv := fun m => by dsimp only; omega
          right_inv := fun ⟨n, hn⟩ => by
            ext; dsimp only; change n < j at hn
            have := Int.toNat_of_nonneg (by omega : 0 ≤ j - n - 1); omega }
      rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | n < j}) (fun n hn => by
        by_contra hnot; change ¬ (n < j) at hnot; exact hn (by simp [hnot]))]
      rw [← e.tsum_eq]
      refine tsum_congr fun m => by simp [e]
    rw [heq_nat]
    have hterm : ∀ m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (j - (m + 1 : ℕ))) ^ p) ≤
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ (-p)) ^ m) := fun m => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_intCast (2 : ℝ) (j - _), ← Real.rpow_intCast (2 : ℝ) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; nlinarith
    calc ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (j - (m + 1 : ℕ))) ^ p)
        ≤ ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ (-p)) ^ m) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-p)) ^ m) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) :=
          mul_le_mul le_rfl (tsum_ofReal_pow_le_inv (by positivity) hq2) zero_le zero_le
      _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ j) ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hsum_n_hi : ∀ j : ℤ,
      ∑' n : ℤ, (if j ≤ n then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) else 0) ≤
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(2 - ε - p)))⁻¹ * ((2 : ℝ) ^ j) ^ p) := by
    intro j
    have heq_nat : ∑' n : ℤ, (if j ≤ n then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) else 0) =
        ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ (-(2 - ε - p))) ^ m) := by
      let e : ℕ ≃ ({n : ℤ | j ≤ n} : Set ℤ) :=
        { toFun := fun m => ⟨j + m, by change j ≤ j + (m : ℤ); omega⟩
          invFun := fun n => (n.1 - j).toNat
          left_inv := fun m => by dsimp only; omega
          right_inv := fun ⟨n, hn⟩ => by
            ext; dsimp only; change j ≤ n at hn
            have := Int.toNat_of_nonneg (by omega : 0 ≤ n - j); omega }
      rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | j ≤ n}) (fun n hn => by
        by_contra hnot; change ¬ (j ≤ n) at hnot; exact hn (by simp [hnot]))]
      rw [← e.tsum_eq]
      refine tsum_congr fun m => ?_
      simp only [e, Equiv.coe_fn_mk, le_add_iff_nonneg_right, Nat.cast_nonneg, ite_true]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_intCast (2 : ℝ) (j + m), ← Real.rpow_intCast (2 : ℝ) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 - ε - p))) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [heq_nat, ENNReal.tsum_mul_left]
    calc ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(2 - ε - p))) ^ m)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(2 - ε - p)))⁻¹) :=
          mul_le_mul le_rfl (tsum_ofReal_pow_le_inv (by positivity) hq3) zero_le zero_le
      _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(2 - ε - p)))⁻¹ * ((2 : ℝ) ^ j) ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  refine hdyadic_lc.trans ?_
  calc ENNReal.ofReal ((2 : ℝ) ^ p) *
        ∑' n : ℤ, ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) * volume {x : Space d | (2 : ℝ) ^ n < ‖S x‖}
      ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          ((∑' n : ℤ, ∑ j ∈ J, if n < j then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) * (ENNReal.ofReal C_E * vO j) else 0) +
           (∑' n : ℤ, ∑ j ∈ J, if j ≤ n then
              ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) * (ENNReal.ofReal (C_2 * K_ε * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) * vO j) else 0)) := by
        refine mul_le_mul le_rfl ?_ zero_le zero_le
        rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (mul_le_mul le_rfl (hlevel n) zero_le zero_le).trans_eq ?_
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
          ((∑ j ∈ J, (∑' n : ℤ, if n < j then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) else 0) * (ENNReal.ofReal C_E * vO j)) +
           (∑ j ∈ J, (∑' n : ℤ, if j ≤ n then
              ENNReal.ofReal (((2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) else 0) * (ENNReal.ofReal (C_2 * K_ε) * vO j))) := by
        have htsum_fin : ∀ (s : Finset ℤ) (G : ℤ → ℤ → ℝ≥0∞),
            (∑' n : ℤ, ∑ j ∈ s, G j n) = ∑ j ∈ s, ∑' n : ℤ, G j n := by
          intro s G; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]; rw [ENNReal.tsum_add, ih]
        congr 1; congr 1
        · rw [htsum_fin]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun n => by split_ifs <;> simp
        · rw [htsum_fin]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun n => ?_
          split_ifs
          · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            symm
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
          · simp
    _ ≤ ENNReal.ofReal C_in * ∑ j ∈ J, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * vO j := by
        have h1 : ∑ j ∈ J, (∑' n : ℤ, if n < j then ENNReal.ofReal (((2 : ℝ) ^ n) ^ p) else 0) * (ENNReal.ofReal C_E * vO j) ≤
            ENNReal.ofReal (C_E * (1 - (2 : ℝ) ^ (-p))⁻¹) * ∑ j ∈ J, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * vO j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_mul (hsum_n_lo j) le_rfl zero_le zero_le).trans_eq ?_
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        have h2 : ∑ j ∈ J, (∑' n : ℤ, if j ≤ n then
              ENNReal.ofReal (((2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ (-(2 - ε) * ((n - j : ℤ) : ℝ))) else 0) * (ENNReal.ofReal (C_2 * K_ε) * vO j) ≤
            ENNReal.ofReal (C_2 * K_ε * (1 - (2 : ℝ) ^ (-(2 - ε - p)))⁻¹) * ∑ j ∈ J, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * vO j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_mul (hsum_n_hi j) le_rfl zero_le zero_le).trans_eq ?_
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
        refine (mul_le_mul le_rfl (add_le_add h1 h2) zero_le zero_le).trans_eq ?_
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-! ### Section 9.2 Main Assembly: `bound_L1_le_L2` -/

/-- For a radial dyadic piece `part.η ξ * m₀ (2^k ‖ξ‖)`, its inverse Fourier transform `H` is
continuous, bounded, and radial (`H x = H₀ ‖x‖` for a continuous bounded profile `H₀`). -/
private lemma radial_invFT_eq_profile {d : ℕ} (hd : 3 ≤ d)
    (part : RadialDyadicPartition d) (m₀ : ℝ → ℂ)
    (hm₀ : Measurable m₀) (M : ℝ) (hM : ∀ r : ℝ, ‖m₀ r‖ ≤ M) (k : ℤ) :
    let H : Space d → ℂ := invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))
    ∃ (H₀ : ℝ → ℂ), Continuous H₀ ∧ (∃ M_H : ℝ, ∀ r : ℝ, ‖H₀ r‖ ≤ M_H) ∧
      (∀ x : Space d, H x = H₀ ‖x‖) ∧
      Integrable (fun ξ : Space d => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) volume := by
  intro H
  have hη_cpt : HasCompactSupport part.η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2)
      (fun ξ hne => by
        have h := part.supp_annulus (subset_closure hne)
        simpa [Metric.mem_closedBall, dist_zero_right] using h.2.le)
  have hη_int : Integrable part.η volume :=
    (part.smooth.continuous).integrable_of_hasCompactSupport hη_cpt
  have hprod_int : Integrable (fun ξ : Space d => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) volume := by
    refine (hη_int.norm.mul_const (max M 0)).mono'
      (part.smooth.continuous.aestronglyMeasurable.mul
        (hm₀.comp (measurable_const.mul continuous_norm.measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
  have hH_cont : Continuous H := continuous_invFourierTransform hprod_int
  have hH_bdd : ∀ x : Space d, ‖H x‖ ≤ ∫ ξ : Space d, ‖part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)‖ := fun x => by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [norm_mul, norm_ePhase, mul_one]
  let e₀ : Space d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let H₀ : ℝ → ℂ := fun r => H (r • e₀)
  refine ⟨H₀, hH_cont.comp (continuous_id.smul continuous_const),
    ⟨∫ ξ : Space d, ‖part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)‖, fun r => hH_bdd (r • e₀)⟩, ?_, hprod_int⟩
  intro x
  have hnorm_eq : ‖x‖ = ‖‖x‖ • e₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₀_norm, mul_one]
  let U := householderEquiv x (‖x‖ • e₀) hnorm_eq
  have hU_apply : U x = ‖x‖ • e₀ := householderEquiv_apply x (‖x‖ • e₀) hnorm_eq
  have hU_symm : ∀ ξ : Space d, inner ℝ x (U ξ) = inner ℝ (‖x‖ • e₀) ξ := fun ξ => by
    rw [← hU_apply, ← U.inner_map_map x (U ξ), householderEquiv_invol]
  have hU_norm : ∀ ξ : Space d, ‖U ξ‖ = ‖ξ‖ := fun ξ => U.norm_map ξ
  change invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) x =
    invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) (‖x‖ • e₀)
  unfold invFourierTransform
  rw [← integral_comp_householderEquiv x (‖x‖ • e₀) hnorm_eq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [part.radial (U ξ) ξ (hU_norm ξ), hU_norm ξ, hU_symm ξ]

/-- Exact Fourier representation of `psiDil ψ k * (psiDil ψ k * H^{[k]} * g)` for any `g ∈ L¹(ℝ^d)`. -/
private lemma conv_psi_Hk_fourier_eq {d : ℕ}
    (part : RadialDyadicPartition d) (ψ : SchwartzMap (Space d) ℂ)
    (m₀ : ℝ → ℂ) (hm₀ : Measurable m₀) (M : ℝ) (hM : ∀ r : ℝ, ‖m₀ r‖ ≤ M)
    (k : ℤ) {g : Space d → ℂ} (hg_int : Integrable g volume) :
    let H : Space d → ℂ := invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))
    let K_k : Space d → ℂ := fun w =>
      ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * H (((2 : ℝ) ^ k) • z)
    (∀ w : Space d, K_k w = invFourierTransform
      (fun ξ => fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
        part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) w) ∧
    (∀ x : Space d,
      ∫ y : Space d, psiDil ψ k (x - y) * (∫ u : Space d, K_k (y - u) * g u) =
      invFourierTransform
        (fun ξ => (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 *
          part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ * fourierTransform g ξ) x) := by
  intro H K_k
  have hs_pos : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
  have h2k_pos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hinv_2k : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have hη_cpt : HasCompactSupport part.η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2)
      (fun ξ hne => by
        have h := part.supp_annulus (subset_closure hne)
        simpa [Metric.mem_closedBall, dist_zero_right] using h.2.le)
  have hηk_cpt : HasCompactSupport (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) (2 * (2 : ℝ) ^ k)) fun ξ hne => ?_
    have h := part.supp_annulus (subset_closure hne)
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h1 := h.2.le
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le] at h1
    have := mul_le_mul_of_nonneg_left h1 h2k_pos.le
    rw [← mul_assoc, hinv_2k, one_mul] at this; linarith
  have hηk_int : Integrable (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ)) volume :=
    (part.smooth.continuous.comp (continuous_const_smul _)).integrable_of_hasCompactSupport hηk_cpt
  have hMk_int : Integrable (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) volume := by
    refine (hηk_int.norm.mul_const (max M 0)).mono'
      ((part.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul
        (hm₀.comp continuous_norm.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
  -- Step 1: `H^{[k]} z = invFourierTransform (part.η(2^{-k} • ·) * m₀ ‖·‖) z`
  have hHk_eq : ∀ z : Space d,
      ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * H (((2 : ℝ) ^ k) • z) =
      invFourierTransform (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) z := fun z => by
    have h1 := invFourierTransform_comp_smul (fun ξ : Space d => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) hs_pos z
    have hrew : (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ((2 : ℝ) ^ k * ‖((2 : ℝ) ^ (-k)) • ξ‖)) =
        fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ := by
      ext ξ; rw [norm_smul, Real.norm_of_nonneg hs_pos.le, ← mul_assoc, hinv_2k, one_mul]
    rw [hrew] at h1
    have hpow : (((2 : ℝ) ^ (-k)) ^ d)⁻¹ = ((2 : ℝ) ^ k) ^ d := by rw [zpow_neg, inv_pow, inv_inv]
    have hsm : ((2 : ℝ) ^ (-k))⁻¹ = (2 : ℝ) ^ k := by rw [zpow_neg, inv_inv]
    rw [hpow, hsm] at h1
    exact h1.symm
  -- Step 2: `K_k w = invFourierTransform (𝓕 ψ (2^{-k} • ·) * part.η(2^{-k} • ·) * m₀ ‖·‖) w` by Fubini!
  have hKk_eq : ∀ w : Space d, K_k w = invFourierTransform
      (fun ξ => fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
        part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) w := by
    intro w
    have hprod_int : Integrable (fun p : Space d × Space d =>
        psiDil ψ k (w - p.1) * (part.η (((2 : ℝ) ^ (-k)) • p.2) * m₀ ‖p.2‖) * ePhase (inner ℝ p.1 p.2))
        (volume.prod volume) := by
      have hc : Continuous (fun p : Space d × Space d => psiDil ψ k (w - p.1)) :=
        continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp (continuous_const.sub continuous_fst)))
      have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
          psiDil ψ k (w - p.1) * (part.η (((2 : ℝ) ^ (-k)) • p.2) * m₀ ‖p.2‖) * ePhase (inner ℝ p.1 p.2))
          (volume.prod volume) :=
        (hc.aestronglyMeasurable.mul
          (((part.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul
            (hm₀.comp continuous_norm.measurable).aestronglyMeasurable).comp_snd)).mul
          (continuous_ePhase.comp (continuous_fst.inner continuous_snd)).aestronglyMeasurable
      have hdom : Integrable (fun p : Space d × Space d =>
          ‖psiDil ψ k (w - p.1)‖ * ‖part.η (((2 : ℝ) ^ (-k)) • p.2) * m₀ ‖p.2‖‖) (volume.prod volume) :=
        ((psiDil_integrable ψ k).comp_sub_left w).norm.mul_prod hMk_int.norm
      refine hdom.mono' hmeas (Eventually.of_forall fun ⟨z, ξ⟩ => ?_)
      rw [norm_mul, norm_mul, norm_ePhase, mul_one]
    have hrew1 : K_k w = ∫ z : Space d, ∫ ξ : Space d,
        psiDil ψ k (w - z) * (part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * ePhase (inner ℝ z ξ) := by
      dsimp only [K_k]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; rw [mul_assoc, hHk_eq z, invFourierTransform, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; ring)
    rw [hrew1, MeasureTheory.integral_integral_swap hprod_int]
    unfold invFourierTransform
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hinner : ∫ z : Space d,
        psiDil ψ k (w - z) * (part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * ePhase (inner ℝ z ξ) =
        (part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * ePhase (inner ℝ w ξ) *
          ∫ u : Space d, psiDil ψ k u * ePhase (-inner ℝ u ξ) := by
      have hsub : (fun z : Space d =>
          psiDil ψ k (w - z) * (part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * ePhase (inner ℝ z ξ)) =
          fun z => ((part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * ePhase (inner ℝ w ξ)) *
            (psiDil ψ k (w - z) * ePhase (-inner ℝ (w - z) ξ)) := by
        ext z
        have hph : ePhase (inner ℝ z ξ) = ePhase (inner ℝ w ξ) * ePhase (-inner ℝ (w - z) ξ) := by
          rw [← ePhase_add, inner_sub_left]; congr 1; ring
        rw [hph]; ring
      rw [hsub, integral_const_mul]
      congr 1
      exact MeasureTheory.integral_sub_left_eq_self (fun u : Space d => psiDil ψ k u * ePhase (-inner ℝ u ξ)) volume w
    rw [hinner]
    change (part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * ePhase (inner ℝ w ξ) *
        fourierTransform (psiDil ψ k) ξ = _
    rw [fourierTransform_psiDil ψ k ξ]; ring
  -- Helper: general Fubini identity `∫ u, invFourierTransform F (y - u) * h u = invFourierTransform (F * 𝓕 h) y`
  have hconv_invFT : ∀ (F : Space d → ℂ) (h : Space d → ℂ),
      Integrable F volume → Integrable h volume → ∀ y : Space d,
        ∫ u : Space d, invFourierTransform F (y - u) * h u =
        invFourierTransform (fun ξ => F ξ * fourierTransform h ξ) y := by
    intro F h hF hh y
    have hprod : Integrable (fun p : Space d × Space d =>
        F p.2 * ePhase (inner ℝ (y - p.1) p.2) * h p.1) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : Space d × Space d =>
          F p.2 * ePhase (inner ℝ (y - p.1) p.2) * h p.1) (volume.prod volume) :=
        (hF.aestronglyMeasurable.comp_snd.mul
          (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd)).aestronglyMeasurable).mul
          hh.aestronglyMeasurable.comp_fst
      have hdom : Integrable (fun p : Space d × Space d => ‖h p.1‖ * ‖F p.2‖) (volume.prod volume) :=
        hh.norm.mul_prod hF.norm
      refine hdom.mono' hmeas (Eventually.of_forall fun ⟨u, ξ⟩ => ?_)
      rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm]
    have h1 : ∫ u : Space d, invFourierTransform F (y - u) * h u =
        ∫ u : Space d, ∫ ξ : Space d, F ξ * ePhase (inner ℝ (y - u) ξ) * h u := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only; unfold invFourierTransform; rw [← integral_mul_const]
    rw [h1, MeasureTheory.integral_integral_swap hprod]
    unfold invFourierTransform fourierTransform
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hrew : (fun u : Space d => F ξ * ePhase (inner ℝ (y - u) ξ) * h u) =
        fun u => (F ξ * ePhase (inner ℝ y ξ)) * (h u * ePhase (-inner ℝ u ξ)) := by
      ext u
      have hph : ePhase (inner ℝ (y - u) ξ) = ePhase (inner ℝ y ξ) * ePhase (-inner ℝ u ξ) := by
        rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
      rw [hph]; ring
    rw [hrew, integral_const_mul]; ring
  have hF1_int : Integrable (fun ξ : Space d =>
      fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
        part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) volume := by
    have hψ_bdd : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ ∫ x : Space d, ‖ψ x‖ := fun ξ => by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only; rw [norm_mul, norm_ePhase, mul_one]
    refine (hMk_int.norm.const_mul (∫ x : Space d, ‖ψ x‖)).mono'
      (((continuous_fourierTransform (ψ.integrable (μ := volume))).comp (continuous_const_smul _)).aestronglyMeasurable.mul
        ((part.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable) |>.mul
        (hm₀.comp continuous_norm.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right (hψ_bdd _) (norm_nonneg _)
  have hF2_int : Integrable (fun ξ : Space d =>
      (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
        part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) volume := by
    have hg_bdd : ∀ ξ : Space d, ‖fourierTransform g ξ‖ ≤ ∫ u : Space d, ‖g u‖ := fun ξ => by
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun u => ?_))
      dsimp only; rw [norm_mul, norm_ePhase, mul_one]
    refine (hF1_int.norm.mul_const (∫ u : Space d, ‖g u‖)).mono'
      (hF1_int.aestronglyMeasurable.mul (continuous_fourierTransform hg_int).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg_bdd ξ) (norm_nonneg _)
  refine ⟨hKk_eq, fun x => ?_⟩
  have hstep1 : ∀ y : Space d, ∫ u : Space d, K_k (y - u) * g u =
      invFourierTransform (fun ξ =>
        (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
          part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) y := fun y => by
    simp_rw [hKk_eq]
    exact hconv_invFT _ g hF1_int hg_int y
  simp_rw [hstep1]
  have hstep2 : ∫ y : Space d, psiDil ψ k (x - y) * invFourierTransform (fun ξ =>
      (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
        part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) y =
      ∫ y : Space d, invFourierTransform (fun ξ =>
      (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
        part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) (x - y) * psiDil ψ k y := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun u : Space d => psiDil ψ k u * invFourierTransform (fun ξ =>
        (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
          part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) (x - u)) volume x
    have hsub : (fun y : Space d => psiDil ψ k (x - y) * invFourierTransform (fun ξ =>
        (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
          part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) y) =
        fun y => psiDil ψ k (x - y) * invFourierTransform (fun ξ =>
        (fourierTransform (fun x => ψ x) (((2 : ℝ) ^ (-k)) • ξ) *
          part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖) * fourierTransform g ξ) (x - (x - y)) := by
      ext y; rw [sub_sub_cancel]
    rw [hsub, h1]
    refine integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
  rw [hstep2, hconv_invFT _ (psiDil ψ k) hF2_int (psiDil_integrable ψ k) x]
  unfold invFourierTransform
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; rw [fourierTransform_psiDil ψ k ξ]; ring

private lemma integrable_finsetSum_local {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open Classical in
/-- Inner-part Whitney assembly in Section 9.2: bounds the `L^{p, q}` norm of the inner sum `U`
by `C_inner * (∑_{j ∈ J_fin} 2^{jp} |O_j|)^{1/p}`. -/
private lemma finite_cubes_inner_bound
    (d : ℕ) (hd : 3 ≤ d)
    (hSig : SigmaExpansionProp d)
    {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    (part : RadialDyadicPartition d)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC_ψ : 0 < C_ψ)
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ C_inner : ℝ, 0 < C_inner ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        (∀ k : ℤ, eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume ≤ 1) →
      ∀ (I_K : Finset ℤ) (J_fin : Finset ℤ)
        (O : ℤ → Set (Space d)) (𝒲_fin : ℤ → Finset (ℤ × (Fin d → ℤ)))
        (a : ℤ → ℤ → (ℤ × (Fin d → ℤ)) → Space d → ℂ),
        (∀ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, volume (dyadicCube d W.1 W.2) ≤
          ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j)) →
        (∀ j ∈ J_fin, volume (⋃ W ∈ 𝒲_fin j, dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2) ≤
          ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume (O j)) →
        (∀ j ∈ J_fin, ∀ x : Space d,
          ((𝒲_fin j).filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)).card ≤ 3 * 11 ^ d) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, Measurable (a j k W)) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∃ Ma : ℝ, ∀ u, ‖a j k W u‖ ≤ Ma) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∀ u, u ∉ dyadicCube d W.1 W.2 → a j k W u = 0) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ¬ (W.1 ≤ k) → ∀ u, a j k W u = 0) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j,
          ∑ k ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) ≤
            ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2)) →
        let H : ℤ → Space d → ℂ := fun k => invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))
        let K_s : ℤ → ℕ → Space d → ℂ := fun k n w =>
          ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ n then H k (((2 : ℝ) ^ k) • z) else 0)
        eLorentzNorm (fun x : Space d =>
            ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
              ∫ y : Space d, psiDil ψ k (x - y) *
                ∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u) p q volume ≤
          ENNReal.ofReal C_inner *
            (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) := by
  have hp : 0 < p := by linarith
  have hp2 : p < 2 := lt_trans hpc (pCrit_lt_two hd)
  obtain ⟨B_LP, hB_LP, hLP2⟩ := lemma_LP_synthesis_L2 d hC_ψ hvan hdec
  obtain ⟨C_mult, hC_mult, hmult⟩ := inner_multiplier_Linf_bound d hd hSig hp1 hpc hq hC_ψ hvan hdec
  set C_E : ℝ := 2 * (2000 : ℝ) ^ d
  set C_2 : ℝ := (3 * (11 : ℝ) ^ d) * B_LP * C_mult ^ 2 * (16 * (200 : ℝ) ^ d)
  obtain ⟨C_sum, hC_sum, hsum_Lp⟩ := inner_sum_Lp_bound (d := d) hp1 hp2 (C_E := C_E) (C_2 := C_2)
    (by positivity) (by positivity)
  obtain ⟨C_mq, hC_mq, hmq⟩ := eLorentzNorm_mono_q hp (ENNReal.ofReal_pos.mpr hp).ne' hq
  set C_inner : ℝ := C_mq * p ^ (-(1 / p)) * C_sum ^ (1 / p)
  refine ⟨C_inner, by positivity, ?_⟩
  intro m₀ hm₀ ⟨M, hM⟩ hH_norm I_K J_fin O 𝒲_fin a hW_vol hE_vol hW_ov ha_m ha_bdd ha_supp ha_scale ha_L2 H K_s
  -- Helper: properties of `K_s k n`: integrable and `‖𝓕 (K_s k n) ξ‖ ≤ C_mult`
  have hKs_props : ∀ (k : ℤ) (n : ℕ),
      Integrable (K_s k n) volume ∧
      (∀ ξ : Space d, ‖fourierTransform (K_s k n) ξ‖ ≤ C_mult) ∧
      (∀ w : Space d, (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (n - k : ℤ) < ‖w‖ → K_s k n w = 0) := by
    intro k n
    obtain ⟨H₀, hH₀_cont, ⟨M_H, hM_H⟩, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
    have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have h2nk : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
    have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    let H_s : Space d → ℂ := fun z => if ‖z‖ ≤ (2 : ℝ) ^ n then H₀ ‖z‖ else 0
    let H_sk : Space d → ℂ := fun z => ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * H_s (((2 : ℝ) ^ k) • z)
    have hKs_eq : K_s k n = fun w => ∫ z : Space d, psiDil ψ k (w - z) * H_sk z := by
      ext w; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [H, H_sk, H_s]; rw [hH_eq (((2 : ℝ) ^ k) • z)]; ring
    have hHsk_int : Integrable H_sk volume := by
      have hR : 0 < (2 : ℝ) ^ n * (2 : ℝ) ^ (-k) := by positivity
      have hball_fin : volume (Metric.closedBall (0 : Space d) ((2 : ℝ) ^ n * (2 : ℝ) ^ (-k))) < ⊤ :=
        (isCompact_closedBall _ _).measure_lt_top
      have hmeas : Measurable H_sk :=
        measurable_const.mul (((hH₀_cont.comp continuous_norm).measurable.ite
          (measurableSet_le continuous_norm.measurable measurable_const) measurable_const).comp
          (continuous_const_smul _).measurable)
      refine ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (hs := hball_fin.ne) (C := ((2 : ℝ) ^ k) ^ d * max M_H 0))).mono'
        hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      by_cases hz : ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ n
      · have hmem : z ∈ Metric.closedBall (0 : Space d) ((2 : ℝ) ^ n * (2 : ℝ) ^ (-k)) := by
          simp only [Metric.mem_closedBall, dist_zero_right]
          rw [norm_smul, Real.norm_of_nonneg h2k.le] at hz
          have := mul_le_mul_of_nonneg_right hz h2nk.le
          rwa [mul_comm ((2 : ℝ) ^ k) ‖z‖, mul_assoc, hinv, mul_one] at this
        rw [Set.indicator_of_mem hmem]
        simp only [H_sk, H_s, hz, ite_true, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg h2k.le d)]
        exact mul_le_mul_of_nonneg_left ((hM_H _).trans (le_max_left _ _)) (by positivity)
      · have hnot : z ∉ Metric.closedBall (0 : Space d) ((2 : ℝ) ^ n * (2 : ℝ) ^ (-k)) := by
          intro hmem; apply hz
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem
          rw [norm_smul, Real.norm_of_nonneg h2k.le]
          have := mul_le_mul_of_nonneg_left hmem h2k.le
          rwa [← mul_assoc, mul_comm ((2 : ℝ) ^ k) ((2 : ℝ) ^ n), mul_assoc, hinv, mul_one] at this
        rw [Set.indicator_of_notMem hnot]; simp [H_sk, H_s, hz]
    have hKs_int : Integrable (K_s k n) volume := by
      rw [hKs_eq]; exact integrable_conv (psiDil_integrable ψ k) hHsk_int
    have hft_Hsk : ∀ ξ : Space d, fourierTransform H_sk ξ = fourierTransform H_s (((2 : ℝ) ^ (-k)) • ξ) := by
      intro ξ
      unfold fourierTransform
      let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-k)) h2nk.ne')).toMeasurableEquiv
      have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
      have hmap : Measure.map e (volume : Measure (Space d)) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) • volume := by
        have hcoe : (e : Space d → Space d) = fun v => ((2 : ℝ) ^ (-k)) • v := by ext v; simp [e, Units.smul_def]
        rw [hcoe, Measure.map_addHaar_smul volume h2nk.ne', hdim]
        congr 2; rw [zpow_neg, inv_pow, inv_inv, abs_of_pos (pow_pos h2k d)]
      have hchg := MeasureTheory.integral_map e.measurable.aemeasurable
        (f := fun z : Space d => H_s (((2 : ℝ) ^ k) • z) * ePhase (-inner ℝ z ξ))
        (by
          rw [hmap]
          have hm : Measurable (fun z : Space d => H_s (((2 : ℝ) ^ k) • z) * ePhase (-inner ℝ z ξ)) :=
            (((hH₀_cont.comp continuous_norm).measurable.ite
              (measurableSet_le continuous_norm.measurable measurable_const) measurable_const).comp
              (continuous_const_smul _).measurable).mul
              (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).measurable
          exact hm.aestronglyMeasurable)
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg h2k.le d), Complex.real_smul] at hchg
      have hlhs : ∫ z : Space d, H_sk z * ePhase (-inner ℝ z ξ) =
          ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * ∫ z : Space d, H_s (((2 : ℝ) ^ k) • z) * ePhase (-inner ℝ z ξ) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only [H_sk]; ring)
      rw [hlhs, hchg]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hev : e v = ((2 : ℝ) ^ (-k)) • v := by simp [e, Units.smul_def]
      dsimp only; rw [hev, smul_smul, hinv, one_smul, inner_smul_left, inner_smul_right]; simp
    refine ⟨hKs_int, fun ξ => ?_, fun w hw => ?_⟩
    · rw [hKs_eq, fourierTransform_conv_eq_mul (psiDil_integrable ψ k) hHsk_int ξ,
        fourierTransform_psiDil ψ k ξ, hft_Hsk ξ]
      have hH_lor : eLorentzNorm (fun x : Space d => H₀ ‖x‖) p q volume ≤ 1 := by
        have heq : (fun x : Space d => H₀ ‖x‖) = H k := funext fun x => (hH_eq x).symm
        rw [heq]; exact hH_norm k
      exact hmult H₀ hH₀_cont.measurable ⟨M_H, hM_H⟩ hH_lor ((2 : ℝ) ^ n) (by positivity) (((2 : ℝ) ^ (-k)) • ξ)
    · rw [hKs_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ n
      · have hnz : ‖z‖ ≤ (2 : ℝ) ^ (n - k : ℤ) := by
          rw [norm_smul, Real.norm_of_nonneg h2k.le] at hz
          have h1 := mul_le_mul_of_nonneg_right hz h2nk.le
          rw [mul_comm ((2 : ℝ) ^ k) ‖z‖, mul_assoc, hinv, mul_one] at h1
          rwa [show (2 : ℝ) ^ n * (2 : ℝ) ^ (-k) = (2 : ℝ) ^ (n - k : ℤ) by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num), sub_eq_add_neg]] at h1
        have hnwz : (2 : ℝ) ^ (-k) < ‖w - z‖ := by
          have := norm_add_le (w - z) z
          rw [sub_add_cancel] at this; linarith
        have hψ0 : psiDil ψ k (w - z) = 0 := by
          by_contra hne
          have hmem := tsupport_psiDil_subset hsupp k (subset_closure hne)
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
        dsimp only; rw [hψ0, zero_mul]; rfl
      · dsimp only; simp [H_sk, H_s, hz]
  -- Define `U_W j W` and `U j`
  let U_W : ℤ → (ℤ × (Fin d → ℤ)) → Space d → ℂ := fun j W x =>
    ∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) *
      ∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u
  let U : ℤ → Space d → ℂ := fun j x => ∑ W ∈ 𝒲_fin j, U_W j W x
  let E : ℤ → Set (Space d) := fun j => ⋃ W ∈ 𝒲_fin j, dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2
  -- Support of `U_W j W` is inside `dilCubeL d 10 (2^{-W.1}) W.2`!
  have hUW_supp : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ x : Space d,
      x ∉ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 → U_W j W x = 0 := by
    intro j hj W hW x hx
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hWk : W.1 ≤ k
    · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hxy : ‖x - y‖ ≤ (2 : ℝ) ^ (-k)
      · have hinner0 : ∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ dyadicCube d W.1 W.2
          · have hnk_eq : (((k - W.1).toNat : ℤ) - k) = -W.1 := by
              have := Int.toNat_of_nonneg (by omega : 0 ≤ k - W.1); omega
            have h2k_le : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-W.1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have hgt : (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (((k - W.1).toNat : ℤ) - k) < ‖y - u‖ := by
              rw [hnk_eq]
              by_contra hle; push Not at hle
              apply hx; intro i
              have hui := hu i
              change |x i - ((W.2 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W.1)| ≤ (10 / 2) * (2 : ℝ) ^ (-W.1)
              have hxy_i : |x i - y i| ≤ (2 : ℝ) ^ (-k) := (PiLp.norm_apply_le (x - y) i).trans hxy
              have hyu_i : |y i - u i| ≤ (2 : ℝ) ^ (-k) + (2 : ℝ) ^ (-W.1) := (PiLp.norm_apply_le (y - u) i).trans hle
              rw [abs_le] at hxy_i hyu_i ⊢
              constructor <;> linarith
            dsimp only; rw [(hKs_props k (k - W.1).toNat).2.2 (y - u) hgt, zero_mul]; rfl
          · dsimp only; rw [ha_supp j hj W hW k hk u hu, mul_zero]; rfl
        dsimp only; rw [hinner0, mul_zero]; rfl
      · push Not at hxy
        have hψ0 : psiDil ψ k (x - y) = 0 := by
          by_contra hne
          have hmem := tsupport_psiDil_subset hsupp k (subset_closure hne)
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
        dsimp only; rw [hψ0, zero_mul]; rfl
    · have ha0 : ∀ u, a j k W u = 0 := ha_scale j hj W hW k hk hWk
      simp [ha0]
  -- Measurability & `L²` bound of `U_W j W`
  have hUW_props : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j,
      Measurable (U_W j W) ∧
      ∫⁻ x : Space d, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal (B_LP * C_mult ^ 2 * 8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2) := by
    intro j hj W hW
    let G : ℤ → Space d → ℂ := fun k y => ∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u
    have ha_int_l2 : ∀ k ∈ I_K, Integrable (a j k W) volume ∧ MemLp (a j k W) 2 volume := by
      intro k hk
      obtain ⟨Ma, hMa⟩ := ha_bdd j hj W hW k hk
      have hvol_lt : volume (dyadicCube d W.1 W.2) < ⊤ := by
        rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top
      have hint : Integrable (a j k W) volume := by
        refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d _ _)).mpr
          (integrableOn_const (hs := hvol_lt.ne) (C := max Ma 0))).mono' (ha_m j hj W hW k hk).aestronglyMeasurable
          (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ dyadicCube d W.1 W.2
        · rw [Set.indicator_of_mem hu]; exact (hMa u).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hu, ha_supp j hj W hW k hk u hu, norm_zero]
      have hl2 : MemLp (a j k W) 2 volume := by
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) (ha_m j hj W hW k hk).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        have hle : ∫⁻ u : Space d, ‖a j k W u‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((max Ma 0) ^ 2) * volume (dyadicCube d W.1 W.2) := by
          rw [← setLIntegral_const, ← lintegral_indicator (measurableSet_dyadicCubeL d ((2 : ℝ) ^ (-W.1)) W.2)]
          refine lintegral_mono fun u => ?_
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
          change ENNReal.ofReal (‖a j k W u‖ ^ 2) ≤ (dyadicCube d W.1 W.2).indicator (fun _ => ENNReal.ofReal ((max Ma 0) ^ 2)) u
          by_cases hu : u ∈ dyadicCube d W.1 W.2
          · rw [Set.indicator_of_mem hu]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hMa u).trans (le_max_left _ _)) 2)
          · rw [Set.indicator_of_notMem hu, ha_supp j hj W hW k hk u hu, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt)
      exact ⟨hint, hl2⟩
    have hG_int : ∀ k ∈ I_K, Integrable (G k) volume := fun k hk =>
      integrable_conv (hKs_props k (k - W.1).toNat).1 (ha_int_l2 k hk).1
    have hG_l2 : ∀ k ∈ I_K, MemLp (G k) 2 volume := fun k hk =>
      memLp_two_conv (hKs_props k (k - W.1).toNat).1 (ha_int_l2 k hk).1 (ha_int_l2 k hk).2
    have hG_meas : ∀ k ∈ I_K, Measurable (G k) := fun k hk => by
      have hKs_m : Measurable (K_s k (k - W.1).toNat) := by
        obtain ⟨H₀, hH₀_cont, _, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
        have hHsk_m : Measurable (fun z : Space d => ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ (k - W.1).toNat then H k (((2 : ℝ) ^ k) • z) else 0)) := by
          have heq : (fun z : Space d => ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
                (if ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ (k - W.1).toNat then H k (((2 : ℝ) ^ k) • z) else 0)) =
              fun z => ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
                (if ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ (k - W.1).toNat then H₀ ‖((2 : ℝ) ^ k) • z‖ else 0) := by
            ext z; congr 1; split_ifs; exact hH_eq _; rfl
          rw [heq]
          exact measurable_const.mul (((hH₀_cont.comp continuous_norm).measurable.ite
            (measurableSet_le continuous_norm.measurable measurable_const) measurable_const).comp
            (continuous_const_smul _).measurable)
        have hsm : StronglyMeasurable (fun p : Space d × Space d =>
            psiDil ψ k (p.1 - p.2) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
              (if ‖((2 : ℝ) ^ k) • p.2‖ ≤ (2 : ℝ) ^ (k - W.1).toNat then H k (((2 : ℝ) ^ k) • p.2) else 0)) := by
          have hc : Continuous (fun p : Space d × Space d => psiDil ψ k (p.1 - p.2)) :=
            continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp (continuous_fst.sub continuous_snd)))
          have heq : (fun p : Space d × Space d =>
              psiDil ψ k (p.1 - p.2) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
                (if ‖((2 : ℝ) ^ k) • p.2‖ ≤ (2 : ℝ) ^ (k - W.1).toNat then H k (((2 : ℝ) ^ k) • p.2) else 0)) =
              fun p => psiDil ψ k (p.1 - p.2) * (((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
                (if ‖((2 : ℝ) ^ k) • p.2‖ ≤ (2 : ℝ) ^ (k - W.1).toNat then H k (((2 : ℝ) ^ k) • p.2) else 0)) := by
            ext p; ring
          rw [heq]
          exact hc.stronglyMeasurable.mul (hHsk_m.comp measurable_snd).stronglyMeasurable
        exact hsm.integral_prod_right'.measurable
      exact ((hKs_m.comp (measurable_fst.sub measurable_snd)).mul ((ha_m j hj W hW k hk).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
    have hUW_m : Measurable (U_W j W) := Finset.measurable_sum I_K fun k hk => by
      have hc : Continuous (fun p : Space d × Space d => psiDil ψ k (p.1 - p.2)) :=
        continuous_const.mul (ψ.continuous.comp (continuous_const_smul _ |>.comp (continuous_fst.sub continuous_snd)))
      exact (hc.stronglyMeasurable.mul ((hG_meas k hk).comp measurable_snd).stronglyMeasurable).integral_prod_right'.measurable
    have hG_l2_bd : ∀ k ∈ I_K,
        ∫⁻ y : Space d, ENNReal.ofReal ‖G k y‖ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C_mult ^ 2) * ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) := by
      intro k hk
      have hpl := plancherel_finset_conv_L2_le ({()} : Finset Unit)
        (fun _ => K_s k (k - W.1).toNat) (fun _ => a j k W)
        (fun _ _ => (hKs_props k (k - W.1).toNat).1)
        (fun _ _ => (ha_int_l2 k hk).1) (fun _ _ => (ha_int_l2 k hk).2) (sq_nonneg C_mult)
        (fun ξ => by simp only [Finset.sum_singleton]; exact pow_le_pow_left₀ (norm_nonneg _) ((hKs_props k _).2.1 ξ) 2)
      simpa only [Finset.sum_singleton] using hpl
    refine ⟨hUW_m, ?_⟩
    calc ∫⁻ x : Space d, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ)
        ≤ ENNReal.ofReal B_LP * ∑ k ∈ I_K, ∫⁻ y : Space d, ENNReal.ofReal ‖G k y‖ ^ (2 : ℝ) :=
          hLP2 I_K G hG_int hG_l2
      _ ≤ ENNReal.ofReal B_LP * ∑ k ∈ I_K, ENNReal.ofReal (C_mult ^ 2) * ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) :=
          mul_le_mul le_rfl (Finset.sum_le_sum hG_l2_bd) zero_le zero_le
      _ = ENNReal.ofReal (B_LP * C_mult ^ 2) * ∑ k ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul hB_LP.le]
      _ ≤ ENNReal.ofReal (B_LP * C_mult ^ 2) * (ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2)) :=
          mul_le_mul le_rfl (ha_L2 j hj W hW) zero_le zero_le
      _ = ENNReal.ofReal (B_LP * C_mult ^ 2 * 8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  -- Bounded overlap `L²` bound on `U j = ∑ W ∈ 𝒲_fin j, U_W j W`
  have hU_L2 : ∀ j ∈ J_fin,
      ∫⁻ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal (C_2 * ((2 : ℝ) ^ j) ^ 2) * volume (O j) := by
    intro j hj
    have hpt : ∀ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal (3 * (11 : ℝ) ^ d) * ∑ W ∈ 𝒲_fin j, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ) := by
      intro x
      let T := (𝒲_fin j).filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)
      have hU_eq : U j x = ∑ W ∈ T, U_W j W x := by
        dsimp only [U, T]; symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun W hW hnot => ?_
        have hnx : x ∉ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 := fun hx => hnot (Finset.mem_filter.mpr ⟨hW, hx⟩)
        exact hUW_supp j hj W hW x hnx
      have hcs : ‖U j x‖ ^ 2 ≤ (3 * (11 : ℝ) ^ d) * ∑ W ∈ 𝒲_fin j, ‖U_W j W x‖ ^ 2 := by
        have h1 : ‖U j x‖ ≤ ∑ W ∈ T, (1 : ℝ) * ‖U_W j W x‖ := by
          rw [hU_eq]; simp only [one_mul]; exact norm_sum_le T _
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun W => ‖U_W j W x‖))
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
        have hcard : (T.card : ℝ) ≤ 3 * (11 : ℝ) ^ d := by exact_mod_cast hW_ov j hj x
        have hsub : ∑ W ∈ T, ‖U_W j W x‖ ^ 2 ≤ ∑ W ∈ 𝒲_fin j, ‖U_W j W x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        exact h2.trans (mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal hcs).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      congr 1; refine Finset.sum_congr rfl fun W _ => by
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
    have hsum_lint : ∀ (s : Finset (ℤ × (Fin d → ℤ))), (∀ W ∈ s, Measurable (U_W j W)) →
        ∫⁻ x : Space d, ∑ W ∈ s, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ) =
        ∑ W ∈ s, ∫⁻ x : Space d, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs; simp_rw [Finset.sum_insert ha]
        have hma : Measurable (fun x : Space d => ENNReal.ofReal ‖U_W j a x‖ ^ (2 : ℝ)) :=
          (ENNReal.continuous_ofReal.measurable.comp (hs a (Finset.mem_insert_self a s)).norm).pow_const 2
        rw [lintegral_add_left hma, ih fun W hW => hs W (Finset.mem_insert_of_mem hW)]
    calc ∫⁻ x : Space d, ENNReal.ofReal ‖U j x‖ ^ (2 : ℝ)
        ≤ ∫⁻ x : Space d, ENNReal.ofReal (3 * (11 : ℝ) ^ d) * ∑ W ∈ 𝒲_fin j, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (3 * (11 : ℝ) ^ d) * ∑ W ∈ 𝒲_fin j, ∫⁻ x : Space d, ENNReal.ofReal ‖U_W j W x‖ ^ (2 : ℝ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsum_lint (𝒲_fin j) fun W hW => (hUW_props j hj W hW).1]
      _ ≤ ENNReal.ofReal (3 * (11 : ℝ) ^ d) *
            ∑ W ∈ 𝒲_fin j, ENNReal.ofReal (B_LP * C_mult ^ 2 * 8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2) :=
          mul_le_mul le_rfl (Finset.sum_le_sum fun W hW => (hUW_props j hj W hW).2) zero_le zero_le
      _ ≤ ENNReal.ofReal (3 * (11 : ℝ) ^ d) *
            (ENNReal.ofReal (B_LP * C_mult ^ 2 * 8 * ((2 : ℝ) ^ j) ^ 2) *
              (ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul le_rfl (mul_le_mul le_rfl (hW_vol j hj) zero_le zero_le) zero_le zero_le
      _ = ENNReal.ofReal (C_2 * ((2 : ℝ) ^ j) ^ 2) * volume (O j) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; simp only [C_2]; ring
  -- Apply `inner_sum_Lp_bound` + `eLorentzNorm_diag_eq_eLpNorm` + `eLorentzNorm_mono_q`!
  have hU_m : ∀ j ∈ J_fin, Measurable (U j) := fun j hj =>
    Finset.measurable_sum (𝒲_fin j) fun W hW => (hUW_props j hj W hW).1
  have hU_supp : ∀ j ∈ J_fin, ∀ x : Space d, x ∉ E j → U j x = 0 := fun j hj x hx =>
    Finset.sum_eq_zero fun W hW => hUW_supp j hj W hW x fun hmem =>
      hx (Set.mem_iUnion₂.mpr ⟨W, hW, hmem⟩)
  have hLp_bd := hsum_Lp J_fin U E (fun j => volume (O j)) hU_m hU_supp hE_vol hU_L2
  have hS_m : Measurable (fun x : Space d => ∑ j ∈ J_fin, U j x) := Finset.measurable_sum J_fin hU_m
  have heLp_eq : eLpNorm (fun x : Space d => ∑ j ∈ J_fin, U j x) (ENNReal.ofReal p) volume =
      (∫⁻ x : Space d, ENNReal.ofReal ‖∑ j ∈ J_fin, U j x‖ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hS_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    congr 1; refine lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
  calc eLorentzNorm (fun x : Space d => ∑ j ∈ J_fin, U j x) p q volume
      ≤ ENNReal.ofReal C_mq * eLorentzNorm (fun x : Space d => ∑ j ∈ J_fin, U j x) p (ENNReal.ofReal p) volume :=
        hmq _ volume
    _ = ENNReal.ofReal (C_mq * p ^ (-(1 / p))) * eLpNorm (fun x : Space d => ∑ j ∈ J_fin, U j x) (ENNReal.ofReal p) volume := by
        rw [eLorentzNorm_diag_eq_eLpNorm hp hS_m, ← mul_assoc,
          ← ENNReal.ofReal_mul hC_mq.le]
    _ ≤ ENNReal.ofReal (C_mq * p ^ (-(1 / p))) *
          (ENNReal.ofReal C_sum * ∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) := by
        rw [heLp_eq]
        exact mul_le_mul le_rfl (ENNReal.rpow_le_rpow hLp_bd (by positivity)) zero_le zero_le
    _ = ENNReal.ofReal C_inner *
          (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc,
          ENNReal.ofReal_rpow_of_nonneg hC_sum.le (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

open Classical in
/-- Outer-part Whitney assembly in Section 9.2: bounds the `L^{p, q}` norm of the outer sum `V`
by `C_outer * (∑_{j ∈ J_fin} 2^{jp} |O_j|)^{1/p}` via `lemma_off_cube_decay`, `lemma_LP_synthesis`,
and `eLorentzNorm_tsum_geom_le`. -/
private lemma finite_cubes_outer_bound
    (d : ℕ) (hd : 3 ≤ d)
    (hSph : ContinuousSphProp d)
    (hSig : SigmaExpansionProp d)
    {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    (part : RadialDyadicPartition d)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC_ψ : 0 < C_ψ)
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1)
    (hvan_k : ∀ k : ℕ, k < d + 2 → iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ))) :
    ∃ C_outer : ℝ, 0 < C_outer ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        (∀ k : ℤ, eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume ≤ 1) →
      ∀ (I_K : Finset ℤ) (J_fin : Finset ℤ)
        (O : ℤ → Set (Space d)) (𝒲_fin : ℤ → Finset (ℤ × (Fin d → ℤ)))
        (a : ℤ → ℤ → (ℤ × (Fin d → ℤ)) → Space d → ℂ),
        (∀ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, volume (dyadicCube d W.1 W.2) ≤
          ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j)) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, Measurable (a j k W)) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∃ Ma : ℝ, ∀ u, ‖a j k W u‖ ≤ Ma) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∀ u, u ∉ dyadicCube d W.1 W.2 → a j k W u = 0) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ¬ (W.1 ≤ k) → ∀ u, a j k W u = 0) →
        (∀ j₁ ∈ J_fin, ∀ j₂ ∈ J_fin, j₁ ≠ j₂ → ∀ k ∈ I_K, ∀ W, W ∈ 𝒲_fin j₁ → W ∈ 𝒲_fin j₂ →
          ∀ u : Space d, a j₁ k W u = 0 ∨ a j₂ k W u = 0) →
        (∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j,
          ∑ k ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) ≤
            ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2)) →
        let H : ℤ → Space d → ℂ := fun k => invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))
        let K_l : ℤ → ℕ → Space d → ℂ := fun k n w =>
          ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if (2 : ℝ) ^ n < ‖((2 : ℝ) ^ k) • z‖ then H k (((2 : ℝ) ^ k) • z) else 0)
        eLorentzNorm (fun x : Space d =>
            ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
              ∫ y : Space d, psiDil ψ k (x - y) *
                ∫ u : Space d, K_l k (k - W.1).toNat (y - u) * a j k W u) p q volume ≤
          ENNReal.ofReal C_outer *
            (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) := by
  have hp : 0 < p := by linarith
  have hp2 : p < 2 := lt_trans hpc (pCrit_lt_two hd)
  obtain ⟨δ_p, C_off, hδ_pos, hC_off, hoff⟩ :=
    lemma_off_cube_decay d hd hSph hSig hp1 hpc hq hC_ψ hsupp hvan_k hvan hdec
  obtain ⟨C_syn, hC_syn, hsyn⟩ := lemma_LP_synthesis d hp1 hp2 hq hC_ψ hsupp hvan hdec
  set ρ : ℝ := (2 : ℝ) ^ (-δ_p)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  obtain ⟨C_geom, hC_geom, hgeom⟩ := eLorentzNorm_tsum_geom_le (α := Space d) (μ := volume) hp1 hq hρ0 hρ1
  set C_0 : ℝ := (C_syn * C_off * ((8 : ℝ) ^ (p / 2) * (2 * (200 : ℝ) ^ d))) ^ (1 / p)
  set C_outer : ℝ := C_geom * C_0
  refine ⟨C_outer, by positivity, ?_⟩
  intro m₀ hm₀ ⟨M, hM⟩ hH_norm I_K J_fin O 𝒲_fin a hW_vol ha_m ha_bdd ha_supp ha_scale ha_disj ha_L2 H K_l
  -- Helper: `K_l k n` is bounded and measurable, and scales via `z' = 2^k • z`
  have hKl_scale : ∀ (k : ℤ) (n : ℕ) (w : Space d),
      K_l k n w = ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
        ∫ v : Space d, ψ (((2 : ℝ) ^ k) • w - v) * (if (2 : ℝ) ^ n < ‖v‖ then H k v else 0) := by
    intro k n w
    have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    have h2nk : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
    have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-k)) h2nk.ne')).toMeasurableEquiv
    have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
    have hmap : Measure.map e (volume : Measure (Space d)) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) • volume := by
      have hcoe : (e : Space d → Space d) = fun v => ((2 : ℝ) ^ (-k)) • v := by ext v; simp [e, Units.smul_def]
      rw [hcoe, Measure.map_addHaar_smul volume h2nk.ne', hdim]
      congr 2; rw [zpow_neg, inv_pow, inv_inv, abs_of_pos (pow_pos h2k d)]
    obtain ⟨H₀, hH₀_cont, _, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
    have hH_cont : Continuous (H k) := by
      have : H k = fun z => H₀ ‖z‖ := funext hH_eq
      rw [this]; exact hH₀_cont.comp continuous_norm
    let Fz : Space d → ℂ := fun z =>
      ψ (((2 : ℝ) ^ k) • (w - z)) * (if (2 : ℝ) ^ n < ‖((2 : ℝ) ^ k) • z‖ then H k (((2 : ℝ) ^ k) • z) else 0)
    have hFz_m : Measurable Fz :=
      (ψ.continuous.comp ((continuous_const_smul _).comp (continuous_const.sub continuous_id))).measurable.mul
        ((hH_cont.comp (continuous_const_smul _)).measurable.ite
          (measurableSet_lt measurable_const ((continuous_const_smul _).norm.measurable)) measurable_const)
    have hchg := MeasureTheory.integral_map e.measurable.aemeasurable (f := Fz) (by rw [hmap]; exact hFz_m.aestronglyMeasurable)
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg h2k.le d), Complex.real_smul] at hchg
    have hlhs : K_l k n w = ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * (((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * ∫ z : Space d, Fz z) := by
      dsimp only [K_l, Fz, psiDil]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hlhs, hchg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hev : e v = ((2 : ℝ) ^ (-k)) • v := by simp [e, Units.smul_def]
    dsimp only [Fz]
    rw [hev, smul_sub, smul_smul, hinv, one_smul]
  have hKl_bdd_m : ∀ (k : ℤ) (n : ℕ), Measurable (K_l k n) ∧ ∃ MK : ℝ, ∀ w : Space d, ‖K_l k n w‖ ≤ MK := by
    intro k n
    obtain ⟨H₀, hH₀_cont, ⟨M_H, hM_H⟩, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
    have hH_cont : Continuous (H k) := by
      have : H k = fun z => H₀ ‖z‖ := funext hH_eq; rw [this]; exact hH₀_cont.comp continuous_norm
    have hsm : StronglyMeasurable (fun p : Space d × Space d =>
        ψ (((2 : ℝ) ^ k) • p.1 - p.2) * (if (2 : ℝ) ^ n < ‖p.2‖ then H k p.2 else 0)) :=
      (ψ.continuous.comp (((continuous_const_smul _).comp continuous_fst).sub continuous_snd)).stronglyMeasurable.mul
        ((hH_cont.comp continuous_snd).measurable.ite
          (measurableSet_lt measurable_const (continuous_snd.norm.measurable)) measurable_const).stronglyMeasurable
    have hm : Measurable (K_l k n) := by
      have heq : K_l k n = fun w => ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
          ∫ v : Space d, ψ (((2 : ℝ) ^ k) • w - v) * (if (2 : ℝ) ^ n < ‖v‖ then H k v else 0) :=
        funext (hKl_scale k n)
      rw [heq]; exact measurable_const.mul hsm.integral_prod_right'.measurable
    refine ⟨hm, ((2 : ℝ) ^ k) ^ d * ((∫ v : Space d, ‖ψ v‖) * max M_H 0), fun w => ?_⟩
    rw [hKl_scale k n w, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num) k).le d)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
    have hpt : ∀ v : Space d, ‖ψ (((2 : ℝ) ^ k) • w - v) * (if (2 : ℝ) ^ n < ‖v‖ then H k v else 0)‖ ≤
        ‖ψ (((2 : ℝ) ^ k) • w - v)‖ * max M_H 0 := fun v => by
      rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      split_ifs
      · dsimp only [H]; rw [hH_eq v]; exact (hM_H _).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    have hint_l : Integrable (fun v : Space d =>
        ‖ψ (((2 : ℝ) ^ k) • w - v) * (if (2 : ℝ) ^ n < ‖v‖ then H k v else 0)‖) volume :=
      (((ψ.integrable (μ := volume)).comp_sub_left (((2 : ℝ) ^ k) • w)).norm.mul_const _).mono'
        (((ψ.continuous.comp (continuous_const.sub continuous_id)).measurable.mul
          (hH_cont.measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const)).norm.aestronglyMeasurable)
        (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v)
    refine (integral_mono hint_l (((ψ.integrable (μ := volume)).comp_sub_left _).norm.mul_const _) hpt).trans_eq ?_
    rw [integral_mul_const, MeasureTheory.integral_sub_left_eq_self (fun v => ‖ψ v‖) volume _]
  -- Group by scale gap `n = (k - W.1).toNat`
  let allN : Finset ℕ := J_fin.biUnion fun j => (𝒲_fin j).biUnion fun W => I_K.image fun k => (k - W.1).toNat
  set N_max : ℕ := allN.sup id
  let a_out : ℕ → ℤ → Space d → ℂ := fun n k u =>
    ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n), a j k W u
  let G_out : ℕ → ℤ → Space d → ℂ := fun n k y =>
    ∫ u : Space d, K_l k n (y - u) * a_out n k u
  let V : ℕ → Space d → ℂ := fun n x =>
    if n ≤ N_max then ∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) * G_out n k y else 0
  -- Identity: the outer sum equals `∑ n ∈ Finset.range (N_max + 1), V n x`!
  have houter_eq : ∀ x : Space d,
      (∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
        ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k (k - W.1).toNat (y - u) * a j k W u) =
      ∑ n ∈ Finset.range (N_max + 1), V n x := by
    intro x
    have ha_int : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, Integrable (a j k W) volume := by
      intro j hj W hW k hk
      obtain ⟨Ma, hMa⟩ := ha_bdd j hj W hW k hk
      have hvol_lt : volume (dyadicCube d W.1 W.2) < ⊤ := by
        rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top
      refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d _ _)).mpr
        (integrableOn_const (hs := hvol_lt.ne) (C := max Ma 0))).mono' (ha_m j hj W hW k hk).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ dyadicCube d W.1 W.2
      · rw [Set.indicator_of_mem hu]; exact (hMa u).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hu, ha_supp j hj W hW k hk u hu, norm_zero]
    have hKla_int : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∀ n : ℕ, ∀ y : Space d,
        Integrable (fun u : Space d => K_l k n (y - u) * a j k W u) volume := by
      intro j hj W hW k hk n y
      obtain ⟨hm, MK, hMK⟩ := hKl_bdd_m k n
      refine ((ha_int j hj W hW k hk).norm.const_mul (max MK 0)).mono'
        (((hm.comp (measurable_const.sub measurable_id)).mul (ha_m j hj W hW k hk)).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMK _).trans (le_max_left _ _)) (norm_nonneg _)
    have hG_bdd : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∀ n : ℕ,
        Integrable (fun y : Space d => psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u) volume := by
      intro j hj W hW k hk n
      obtain ⟨hm, MK, hMK⟩ := hKl_bdd_m k n
      have hG_m : Measurable (fun y : Space d => ∫ u : Space d, K_l k n (y - u) * a j k W u) :=
        ((hm.comp (measurable_fst.sub measurable_snd)).mul ((ha_m j hj W hW k hk).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
      have hG_b : ∀ y : Space d, ‖∫ u : Space d, K_l k n (y - u) * a j k W u‖ ≤ max MK 0 * ∫ u : Space d, ‖a j k W u‖ := fun y => by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle : ∀ u : Space d, ‖K_l k n (y - u) * a j k W u‖ ≤ max MK 0 * ‖a j k W u‖ := fun u => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMK _).trans (le_max_left _ _)) (norm_nonneg _)
        exact (integral_mono (hKla_int j hj W hW k hk n y).norm ((ha_int j hj W hW k hk).norm.const_mul _) hle).trans_eq
          (integral_const_mul _ _)
      refine (((psiDil_integrable ψ k).comp_sub_left x).norm.mul_const (max MK 0 * ∫ u : Space d, ‖a j k W u‖)).mono'
        (((continuous_const.mul (ψ.continuous.comp ((continuous_const_smul _).comp (continuous_const.sub continuous_id)))).measurable.mul hG_m).aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG_b y) (norm_nonneg _))
    have hV_expand : ∀ n ∈ Finset.range (N_max + 1),
        V n x = ∑ k ∈ I_K, ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n),
          ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u := by
      intro n hn
      have hnle : n ≤ N_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [V, hnle, ite_true]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hinner : ∀ y : Space d, G_out n k y =
          ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n),
            ∫ u : Space d, K_l k n (y - u) * a j k W u := fun y => by
        dsimp only [G_out, a_out]
        have h1 : (fun u : Space d => K_l k n (y - u) * ∑ j ∈ J_fin,
            ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n), a j k W u) =
            fun u => ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n),
              K_l k n (y - u) * a j k W u := by
          ext u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        rw [h1, integral_finsetSum J_fin]
        · refine Finset.sum_congr rfl fun j hj => integral_finsetSum _ fun W hW =>
            hKla_int j hj W (Finset.mem_filter.mp hW).1 k hk n y
        · intro j hj
          exact integrable_finsetSum_local _ fun W hW => hKla_int j hj W (Finset.mem_filter.mp hW).1 k hk n y
      simp_rw [hinner, Finset.mul_sum]
      rw [integral_finsetSum J_fin]
      · refine Finset.sum_congr rfl fun j hj => integral_finsetSum _ fun W hW =>
          hG_bdd j hj W (Finset.mem_filter.mp hW).1 k hk n
      · intro j hj
        exact integrable_finsetSum_local _ fun W hW => hG_bdd j hj W (Finset.mem_filter.mp hW).1 k hk n
    rw [Finset.sum_congr rfl hV_expand]
    -- Swap `∑ n`, `∑ k`, `∑ j`, `∑ W`!
    trans ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
      ∑ n ∈ Finset.range (N_max + 1),
        if W.1 ≤ k ∧ (k - W.1).toNat = n then
          ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
        else 0
    · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun W hW => Finset.sum_congr rfl fun k hk => ?_
      by_cases hWk : W.1 ≤ k
      · have hmem : (k - W.1).toNat ∈ Finset.range (N_max + 1) := by
          refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ?_))
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩⟩
        rw [Finset.sum_eq_single (k - W.1).toNat]
        · simp [hWk]
        · intro n _ hne; simp [hne.symm]
        · intro hnot; exact absurd hmem hnot
      · have ha0 : ∀ u, a j k W u = 0 := ha_scale j hj W hW k hk hWk
        simp [hWk, ha0]
    · symm
      calc ∑ n ∈ Finset.range (N_max + 1), ∑ k ∈ I_K, ∑ j ∈ J_fin,
            ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n),
              ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
          = ∑ n ∈ Finset.range (N_max + 1), ∑ k ∈ I_K, ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
              if W.1 ≤ k ∧ (k - W.1).toNat = n then
                ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
              else 0 := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ k ∈ I_K, ∑ n ∈ Finset.range (N_max + 1), ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
              if W.1 ≤ k ∧ (k - W.1).toNat = n then
                ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
              else 0 := Finset.sum_comm
        _ = ∑ k ∈ I_K, ∑ j ∈ J_fin, ∑ n ∈ Finset.range (N_max + 1), ∑ W ∈ 𝒲_fin j,
              if W.1 ≤ k ∧ (k - W.1).toNat = n then
                ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
              else 0 := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j ∈ J_fin, ∑ k ∈ I_K, ∑ n ∈ Finset.range (N_max + 1), ∑ W ∈ 𝒲_fin j,
              if W.1 ≤ k ∧ (k - W.1).toNat = n then
                ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
              else 0 := Finset.sum_comm
        _ = ∑ j ∈ J_fin, ∑ k ∈ I_K, ∑ W ∈ 𝒲_fin j, ∑ n ∈ Finset.range (N_max + 1),
              if W.1 ≤ k ∧ (k - W.1).toNat = n then
                ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
              else 0 := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K, ∑ n ∈ Finset.range (N_max + 1),
              if W.1 ≤ k ∧ (k - W.1).toNat = n then
                ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k n (y - u) * a j k W u
              else 0 := Finset.sum_congr rfl fun j _ => Finset.sum_comm
  -- Bound `eLorentzNorm (V n) p q volume ≤ ENNReal.ofReal (ρ ^ n) * (ENNReal.ofReal C_0 * (∑ j, 2^{jp} |O j|)^{1/p})`!
  have hVn_bound : ∀ n : ℕ,
      eLorentzNorm (V n) p q volume ≤
        ENNReal.ofReal (ρ ^ n) *
          (ENNReal.ofReal C_0 * (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p)) := by
    intro n
    by_cases hn : n ≤ N_max
    · have hV_eq : V n = fun x => ∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) * G_out n k y := by
        ext x; simp [V, hn]
      rw [hV_eq]
      have hG_m_bdd : ∀ k ∈ I_K, Measurable (G_out n k) ∧ ∃ MG : ℝ, ∀ y : Space d, ‖G_out n k y‖ ≤ MG := by
        intro k hk
        obtain ⟨hKlm, MK, hMK⟩ := hKl_bdd_m k n
        have haout_m : Measurable (a_out n k) :=
          Finset.measurable_sum J_fin fun j hj => Finset.measurable_sum _ fun W hW =>
            ha_m j hj W (Finset.mem_filter.mp hW).1 k hk
        have haout_int : Integrable (a_out n k) volume :=
          integrable_finsetSum_local J_fin fun j hj => integrable_finsetSum_local _ fun W hW => by
            have hW' := (Finset.mem_filter.mp hW).1
            obtain ⟨Ma, hMa⟩ := ha_bdd j hj W hW' k hk
            have hvol_lt : volume (dyadicCube d W.1 W.2) < ⊤ := by
              rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top
            refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d _ _)).mpr
              (integrableOn_const (hs := hvol_lt.ne) (C := max Ma 0))).mono' (ha_m j hj W hW' k hk).aestronglyMeasurable
              (Eventually.of_forall fun u => ?_)
            by_cases hu : u ∈ dyadicCube d W.1 W.2
            · rw [Set.indicator_of_mem hu]; exact (hMa u).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem hu, ha_supp j hj W hW' k hk u hu, norm_zero]
        refine ⟨((hKlm.comp (measurable_fst.sub measurable_snd)).mul (haout_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable,
          max MK 0 * ∫ u : Space d, ‖a_out n k u‖, fun y => ?_⟩
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ u : Space d, ‖K_l k n (y - u) * a_out n k u‖ ≤ max MK 0 * ‖a_out n k u‖ := fun u => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hMK _).trans (le_max_left _ _)) (norm_nonneg _)
        have hint : Integrable (fun u : Space d => ‖K_l k n (y - u) * a_out n k u‖) volume :=
          (haout_int.norm.const_mul _).mono'
            (((hKlm.comp (measurable_const.sub measurable_id)).mul haout_m).norm.aestronglyMeasurable)
            (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
        exact (integral_mono hint (haout_int.norm.const_mul _) hpt).trans_eq (integral_const_mul _ _)
      -- Per-scale bound on `(eLorentzNorm (G_out n k) p q volume) ^ p` via rescaling + `lemma_off_cube_decay`!
      have hGk_bound : ∀ k ∈ I_K,
          (eLorentzNorm (G_out n k) p q volume) ^ p ≤
            ENNReal.ofReal (C_off * ((2 : ℝ) ^ n) ^ (-p * δ_p)) *
              ∑ m ∈ (J_fin.biUnion fun j => ((𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n)).image Prod.snd),
                ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                  ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) *
                    volume (dyadicCube d (k - (n : ℤ)) m) := by
        intro k hk
        have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
        have h2nk : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
        have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
          rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
        let L : ℝ := (2 : ℝ) ^ n
        have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hL_pos : 0 < L := by positivity
        let S_W : Finset (Fin d → ℤ) :=
          J_fin.biUnion fun j => ((𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n)).image Prod.snd
        let g_sc : Space d → ℂ := fun v => a_out n k (((2 : ℝ) ^ (-k)) • v)
        obtain ⟨H₀, hH₀_cont, ⟨M_H, hM_H⟩, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
        let H_out : Space d → ℂ := fun z => if L < ‖z‖ then H₀ ‖z‖ else 0
        let G_sc : Space d → ℂ := fun x => ∫ u : Space d, (∫ z : Space d, ψ (x - u - z) * H_out z) * g_sc u
        -- Rescaling identity `G_out n k y = G_sc (2^k • y)`
        have hG_rescale : G_out n k = fun y => G_sc (((2 : ℝ) ^ k) • y) := by
          ext y
          let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ (-k)) h2nk.ne')).toMeasurableEquiv
          have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
          have hmap : Measure.map e (volume : Measure (Space d)) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) • volume := by
            have hcoe : (e : Space d → Space d) = fun v => ((2 : ℝ) ^ (-k)) • v := by ext v; simp [e, Units.smul_def]
            rw [hcoe, Measure.map_addHaar_smul volume h2nk.ne', hdim]
            congr 2; rw [zpow_neg, inv_pow, inv_inv, abs_of_pos (pow_pos h2k d)]
          have hH_out_eq : ∀ z : Space d, (if (2 : ℝ) ^ n < ‖z‖ then H k z else 0) = H_out z := fun z => by
            dsimp only [H_out, L]; split_ifs; exact hH_eq z; rfl
          let φu : Space d → ℂ := fun u =>
            (∫ v : Space d, ψ (((2 : ℝ) ^ k) • (y - u) - v) * H_out v) * a_out n k u
          have hφu_m : Measurable φu := by
            have hsm : StronglyMeasurable (fun p : Space d × Space d =>
                ψ (((2 : ℝ) ^ k) • (y - p.1) - p.2) * H_out p.2) :=
              (ψ.continuous.comp (((continuous_const_smul _).comp (continuous_const.sub continuous_fst)).sub continuous_snd)).stronglyMeasurable.mul
                ((hH₀_cont.comp continuous_norm).measurable.ite
                  (measurableSet_lt measurable_const continuous_norm.measurable) measurable_const |>.comp measurable_snd).stronglyMeasurable
            have haout_m : Measurable (a_out n k) :=
              Finset.measurable_sum J_fin fun j hj => Finset.measurable_sum _ fun W hW =>
                ha_m j hj W (Finset.mem_filter.mp hW).1 k hk
            exact hsm.integral_prod_right'.measurable.mul haout_m
          have hchg := MeasureTheory.integral_map e.measurable.aemeasurable (f := φu) (by rw [hmap]; exact hφu_m.aestronglyMeasurable)
          rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg h2k.le d), Complex.real_smul] at hchg
          have hlhs : G_out n k y = ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * ∫ u : Space d, φu u := by
            dsimp only [G_out, φu]; rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun u => ?_)
            dsimp only; rw [hKl_scale k n (y - u)]; simp_rw [hH_out_eq]; ring
          rw [hlhs, hchg]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          have hev : e v = ((2 : ℝ) ^ (-k)) • v := by simp [e, Units.smul_def]
          dsimp only [φu, G_sc, g_sc]
          rw [hev, smul_sub, smul_smul, hinv, one_smul]
        -- Check hypotheses of `hoff` on `g_sc`
        have hg_sc_m : Measurable g_sc :=
          (Finset.measurable_sum J_fin fun j hj => Finset.measurable_sum _ fun W hW =>
            ha_m j hj W (Finset.mem_filter.mp hW).1 k hk).comp (continuous_const_smul _).measurable
        have hg_sc_bdd : ∃ Mg : ℝ, ∀ v : Space d, ‖g_sc v‖ ≤ Mg := by
          let M_a : ℤ → (ℤ × (Fin d → ℤ)) → ℝ := fun j W =>
            if h : j ∈ J_fin ∧ W ∈ 𝒲_fin j then max (Classical.choose (ha_bdd j h.1 W h.2 k hk)) 0 else 0
          refine ⟨∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n), M_a j W, fun v => ?_⟩
          refine (norm_sum_le J_fin _).trans (Finset.sum_le_sum fun j hj => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun W hW => ?_)
          have hW' := (Finset.mem_filter.mp hW).1
          simp only [M_a, hj, hW', and_self, dite_true]
          exact (Classical.choose_spec (ha_bdd j hj W hW' k hk) _).trans (le_max_left _ _)
        have hcube_scale : ∀ (m : Fin d → ℤ) (v : Space d),
            ((2 : ℝ) ^ (-k)) • v ∈ dyadicCube d (k - (n : ℤ)) m ↔ v ∈ dyadicCubeL d L m := by
          intro m v
          have hL_eq : L = (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k - (n : ℤ))) := by
            dsimp only [L]; rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
          constructor <;> intro hv i
          · have hvi := hv i
            change (m i : ℝ) * L ≤ v i ∧ v i < ((m i : ℝ) + 1) * L
            have h1 := mul_le_mul_of_nonneg_left hvi.1 h2k.le
            have h2 := mul_lt_mul_of_pos_left hvi.2 h2k
            simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hinv, one_mul] at h1 h2
            rw [hL_eq]; constructor <;> linarith
          · have hvi := hv i
            change (m i : ℝ) * (2 : ℝ) ^ (-(k - (n : ℤ))) ≤ (2 : ℝ) ^ (-k) * v i ∧
              (2 : ℝ) ^ (-k) * v i < ((m i : ℝ) + 1) * (2 : ℝ) ^ (-(k - (n : ℤ)))
            have h1 := mul_le_mul_of_nonneg_left hvi.1 h2nk.le
            have h2 := mul_lt_mul_of_pos_left hvi.2 h2nk
            have hL2 : (2 : ℝ) ^ (-k) * L = (2 : ℝ) ^ (-(k - (n : ℤ))) := by
              rw [hL_eq, ← mul_assoc, show (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 by rw [mul_comm, hinv], one_mul]
            rw [mul_left_comm, hL2] at h1 h2
            exact ⟨h1, h2⟩
        have hg_sc_supp : ∀ v : Space d, v ∉ ⋃ m ∈ S_W, dyadicCubeL d L m → g_sc v = 0 := by
          intro v hv
          refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun W hW => ?_
          have hWf := Finset.mem_filter.mp hW
          have hW1 : W.1 = k - (n : ℤ) := by have := Int.toNat_of_nonneg (by omega : 0 ≤ k - W.1); omega
          refine ha_supp j hj W hWf.1 k hk _ fun hmem => hv ?_
          have hmS : W.2 ∈ S_W := Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨W, hW, rfl⟩⟩
          rw [hW1] at hmem
          exact Set.mem_iUnion₂.mpr ⟨W.2, hmS, (hcube_scale W.2 v).mp hmem⟩
        have hoff_k := hoff L hL1 S_W g_sc hg_sc_m hg_sc_bdd hg_sc_supp H₀ hH₀_cont.measurable ⟨M_H, hM_H⟩
        have hH_lor : eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume ≤ 1 := by
          have : (fun z : Space d => H₀ ‖z‖) = H k := funext fun z => (hH_eq z).symm
          rw [this]; exact hH_norm k
        -- Bound each `m ∈ S_W` term!
        have hm_term : ∀ m ∈ S_W,
            ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
              (ENNReal.ofReal (L ^ d) *
                (ENNReal.ofReal (L ^ (-(d : ℝ))) *
                  ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) ^ (p / 2)) ≤
            ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
              ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) *
                volume (dyadicCube d (k - (n : ℤ)) m) := by
          intro m _
          let W₀ : ℤ × (Fin d → ℤ) := (k - (n : ℤ), m)
          have hvol_eq : ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) * ENNReal.ofReal (L ^ d) = volume (dyadicCube d W₀.1 W₀.2) := by
            rw [← ENNReal.ofReal_mul (by positivity), volume_dyadicCubeL d (zpow_pos (by norm_num) _), ← mul_pow]
            congr 2; dsimp only [W₀, L]
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
          -- Change variables `v = 2^k • u` in `∫⁻ v in dyadicCubeL d L m, ‖g_sc v‖^2`
          have hlint_chg : ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ) =
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
                ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a_out n k u‖ ^ (2 : ℝ) := by
            let e : Space d ≃ᵐ Space d := (Homeomorph.smul (Units.mk0 ((2 : ℝ) ^ k) h2k.ne')).toMeasurableEquiv
            have hcoe : (e : Space d → Space d) = fun u => ((2 : ℝ) ^ k) • u := by ext u; simp [e, Units.smul_def]
            have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
            have hmap : Measure.map e (volume : Measure (Space d)) = ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) • volume := by
              rw [hcoe, Measure.map_addHaar_smul volume h2k.ne', hdim]
              congr 2; rw [zpow_neg, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos h2k d))]
            have h1 := lintegral_map_equiv (fun v => (dyadicCubeL d L m).indicator
              (fun v => ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) v) e (μ := volume)
            rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator (measurableSet_dyadicCubeL d L m)] at h1
            have hrhs_eq : ∫⁻ u : Space d, (dyadicCubeL d L m).indicator (fun v => ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) (e u) =
                ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a_out n k u‖ ^ (2 : ℝ) := by
              rw [← lintegral_indicator (measurableSet_dyadicCubeL d _ _)]
              refine lintegral_congr fun u => ?_
              have heu : e u = ((2 : ℝ) ^ k) • u := by rw [hcoe]
              rw [heu]
              have hmem_iff : ((2 : ℝ) ^ k) • u ∈ dyadicCubeL d L m ↔ u ∈ dyadicCube d W₀.1 W₀.2 := by
                have h := hcube_scale m (((2 : ℝ) ^ k) • u)
                rw [smul_smul, show (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 by rw [mul_comm, hinv], one_smul] at h
                exact h.symm
              by_cases hu : u ∈ dyadicCube d W₀.1 W₀.2
              · rw [Set.indicator_of_mem (hmem_iff.mpr hu), Set.indicator_of_mem hu]
                dsimp only [g_sc]; rw [smul_smul, show (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 by rw [mul_comm, hinv], one_smul]
              · rw [Set.indicator_of_notMem (mt hmem_iff.mp hu), Set.indicator_of_notMem hu]
            rw [hrhs_eq] at h1
            have hmul := congrArg (ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) * ·) h1
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, hinv, one_pow,
              ENNReal.ofReal_one, one_mul] at hmul
            exact hmul
          -- Pointwise on `dyadicCube d W₀.1 W₀.2`, `a_out n k u = ∑ j ∈ J_W₀, a j k W₀ u` with pairwise disjoint supports!
          let J_W₀ := J_fin.filter (fun j => W₀ ∈ 𝒲_fin j)
          have hnorm_split : ∀ u ∈ dyadicCube d W₀.1 W₀.2,
              ENNReal.ofReal ‖a_out n k u‖ ^ (2 : ℝ) = ∑ j ∈ J_W₀, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) := by
            intro u hu
            have ha_eq_W0 : a_out n k u = ∑ j ∈ J_W₀, a j k W₀ u := by
              dsimp only [a_out, J_W₀]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j hj => ?_
              by_cases hW0 : W₀ ∈ 𝒲_fin j
              · rw [if_pos hW0]
                have hW0_f : W₀ ∈ (𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n) := by
                  refine Finset.mem_filter.mpr ⟨hW0, ?_, ?_⟩
                  · dsimp only [W₀]; omega
                  · dsimp only [W₀]; rw [show k - (k - (n : ℤ)) = n by ring, Int.toNat_natCast]
                rw [Finset.sum_eq_single W₀]
                · intro W hW hne
                  have hWf := Finset.mem_filter.mp hW
                  have hW1 : W.1 = W₀.1 := by
                    have := Int.toNat_of_nonneg (by omega : 0 ≤ k - W.1); dsimp only [W₀]; omega
                  have hW2 : W.2 ≠ W₀.2 := fun h => hne (Prod.ext hW1 h)
                  have hnot : u ∉ dyadicCube d W.1 W.2 := by
                    rw [hW1]; exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hW2.symm) hu
                  exact ha_supp j hj W hWf.1 k hk u hnot
                · intro hnot; exact absurd hW0_f hnot
              · rw [if_neg hW0]
                refine Finset.sum_eq_zero fun W hW => ?_
                have hWf := Finset.mem_filter.mp hW
                have hW1 : W.1 = W₀.1 := by
                  have := Int.toNat_of_nonneg (by omega : 0 ≤ k - W.1); dsimp only [W₀]; omega
                have hW2 : W.2 ≠ W₀.2 := fun h => hW0 (by rw [← Prod.ext hW1 h]; exact hWf.1)
                have hnot : u ∉ dyadicCube d W.1 W.2 := by
                  rw [hW1]; exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hW2.symm) hu
                exact ha_supp j hj W hWf.1 k hk u hnot
            rw [ha_eq_W0]
            by_cases hex : ∃ j ∈ J_W₀, a j k W₀ u ≠ 0
            · obtain ⟨j₀, hj₀, hne₀⟩ := hex
              have honly : ∀ j ∈ J_W₀, j ≠ j₀ → a j k W₀ u = 0 := fun j hj hne => by
                have := ha_disj j (Finset.mem_filter.mp hj).1 j₀ (Finset.mem_filter.mp hj₀).1 hne k hk W₀
                  (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj₀).2 u
                exact this.resolve_right hne₀
              rw [Finset.sum_eq_single j₀ (fun j hj hne => honly j hj hne) (fun h => absurd hj₀ h),
                Finset.sum_eq_single j₀ (fun j hj hne => by simp [honly j hj hne, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)])
                  (fun h => absurd hj₀ h)]
            · push Not at hex
              rw [Finset.sum_eq_zero fun j hj => hex j hj, norm_zero, ENNReal.ofReal_zero,
                ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
              symm; exact Finset.sum_eq_zero fun j hj => by
                simp [hex j hj, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsum_int : ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a_out n k u‖ ^ (2 : ℝ) =
              ∑ j ∈ J_W₀, ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) := by
            rw [setLIntegral_congr_fun (measurableSet_dyadicCubeL d _ _) hnorm_split]
            have hfin : ∀ (s : Finset ℤ), (∀ j ∈ s, j ∈ J_fin ∧ W₀ ∈ 𝒲_fin j) →
                ∫⁻ u in dyadicCube d W₀.1 W₀.2, ∑ j ∈ s, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) =
                ∑ j ∈ s, ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) := by
              intro s; induction s using Finset.induction_on with
              | empty => intro _; simp
              | insert a' s ha' ih =>
                intro hs; simp_rw [Finset.sum_insert ha']
                have ha'p := hs a' (Finset.mem_insert_self a' s)
                have hma' : Measurable (fun u : Space d => ENNReal.ofReal ‖a a' k W₀ u‖ ^ (2 : ℝ)) :=
                  (ENNReal.continuous_ofReal.measurable.comp (ha_m a' ha'p.1 W₀ ha'p.2 k hk).norm).pow_const 2
                rw [lintegral_add_left hma', ih fun j hj => hs j (Finset.mem_insert_of_mem hj)]
            exact hfin J_W₀ fun j hj => Finset.mem_filter.mp hj
          have hfac_eq : ENNReal.ofReal (L ^ (-(d : ℝ))) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) =
              (volume (dyadicCube d W₀.1 W₀.2))⁻¹ := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le _), volume_dyadicCubeL d (zpow_pos (by norm_num) _),
              ← ENNReal.ofReal_inv_of_pos (pow_pos (zpow_pos (by norm_num) _) d)]
            congr 1; dsimp only [L, W₀]
            rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_intCast (2 : ℝ) (-(k - (n : ℤ))), ← Real.rpow_natCast _ d,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
          -- Subadditivity `(∑ x_j)^{p/2} ≤ ∑ x_j^{p/2}` since `0 < p/2 ≤ 1`!
          have hfin_rpow : ∀ (s : Finset ℤ) (F : ℤ → ℝ≥0∞),
              (∑ j ∈ s, F j) ^ (p / 2) ≤ ∑ j ∈ s, (F j) ^ (p / 2) := by
            intro s F; induction s using Finset.induction_on with
            | empty => simp [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < p / 2)]
            | insert a' s ha' ih =>
              rw [Finset.sum_insert ha', Finset.sum_insert ha']
              exact (ennreal_add_rpow_le_of_le_one _ _ (by positivity) (by linarith)).trans (add_le_add le_rfl ih)
          rw [← mul_assoc, hvol_eq, hlint_chg, ← mul_assoc, hfac_eq, hsum_int, Finset.mul_sum]
          refine (mul_le_mul le_rfl (hfin_rpow J_W₀ _) zero_le zero_le).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjf := Finset.mem_filter.mp hj
          have ha_le : ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) ≤
              ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W₀.1 W₀.2) := by
            calc ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ)
                ≤ ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
              _ ≤ ∑ k' ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k' W₀ u‖ ^ (2 : ℝ) :=
                  Finset.single_le_sum (f := fun k' => ∫⁻ u : Space d, ENNReal.ofReal ‖a j k' W₀ u‖ ^ (2 : ℝ))
                    (fun _ _ => zero_le) hk
              _ ≤ ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W₀.1 W₀.2) := ha_L2 j hjf.1 W₀ hjf.2
          have hvol_pos : 0 < volume (dyadicCube d W₀.1 W₀.2) := by
            rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_pos.mpr (by positivity)
          have hvol_fin : volume (dyadicCube d W₀.1 W₀.2) ≠ ⊤ := by
            rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_ne_top
          have hdiv_le : (volume (dyadicCube d W₀.1 W₀.2))⁻¹ *
              ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ) ≤
              ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) := by
            calc _ ≤ (volume (dyadicCube d W₀.1 W₀.2))⁻¹ * (ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W₀.1 W₀.2)) :=
                  mul_le_mul le_rfl ha_le zero_le zero_le
              _ = ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) := by
                  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_fin, one_mul]
          calc volume (dyadicCube d W₀.1 W₀.2) *
                ((volume (dyadicCube d W₀.1 W₀.2))⁻¹ *
                  ∫⁻ u in dyadicCube d W₀.1 W₀.2, ENNReal.ofReal ‖a j k W₀ u‖ ^ (2 : ℝ)) ^ (p / 2)
              ≤ volume (dyadicCube d W₀.1 W₀.2) * (ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2)) ^ (p / 2) :=
                mul_le_mul le_rfl (ENNReal.rpow_le_rpow hdiv_le (by positivity)) zero_le zero_le
            _ = ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W₀.1 W₀.2) := by
                rw [mul_comm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  Real.mul_rpow (by norm_num) (sq_nonneg _),
                  show (((2 : ℝ) ^ j) ^ 2) ^ (p / 2) = ((2 : ℝ) ^ j) ^ p by
                    rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_mul (zpow_nonneg (by norm_num) j)]
                    congr 1; push_cast; ring]
        -- Combine rescaling + `hoff_k` + `hm_term`!
        have hcomp := eLorentzNorm_comp_smul G_sc h2k hp q
        rw [hG_rescale, hcomp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2k.le _) hp.le,
          ← Real.rpow_mul h2k.le, show (-(d : ℝ) / p) * p = -(d : ℝ) by field_simp [hp.ne'],
          Real.rpow_neg h2k.le, Real.rpow_natCast, ← inv_pow, ← zpow_neg]
        refine (mul_le_mul le_rfl hoff_k zero_le zero_le).trans ?_
        have hH1 : (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p ≤ 1 := by
          calc _ ≤ (1 : ℝ≥0∞) ^ p := ENNReal.rpow_le_rpow hH_lor hp.le
            _ = 1 := ENNReal.one_rpow p
        calc ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
              (ENNReal.ofReal (C_off * L ^ (-p * δ_p)) * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
                ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
                  (ENNReal.ofReal (L ^ (-(d : ℝ))) * ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) ^ (p / 2))
            ≤ ENNReal.ofReal (C_off * L ^ (-p * δ_p)) *
                ∑ m ∈ S_W, ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
                  (ENNReal.ofReal (L ^ d) *
                    (ENNReal.ofReal (L ^ (-(d : ℝ))) * ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) ^ (p / 2)) := by
              have h1 : ENNReal.ofReal (C_off * L ^ (-p * δ_p)) * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p ≤
                  ENNReal.ofReal (C_off * L ^ (-p * δ_p)) := by
                simpa only [mul_one] using mul_le_mul le_rfl hH1 zero_le zero_le
              calc ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
                      (ENNReal.ofReal (C_off * L ^ (-p * δ_p)) * (eLorentzNorm (fun z : Space d => H₀ ‖z‖) p q volume) ^ p *
                        ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
                          (ENNReal.ofReal (L ^ (-(d : ℝ))) * ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) ^ (p / 2))
                  ≤ ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
                      (ENNReal.ofReal (C_off * L ^ (-p * δ_p)) *
                        ∑ m ∈ S_W, ENNReal.ofReal (L ^ d) *
                          (ENNReal.ofReal (L ^ (-(d : ℝ))) * ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) ^ (p / 2)) :=
                    mul_le_mul le_rfl (mul_le_mul h1 le_rfl zero_le zero_le) zero_le zero_le
                _ = ENNReal.ofReal (C_off * L ^ (-p * δ_p)) *
                      ∑ m ∈ S_W, ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d) *
                        (ENNReal.ofReal (L ^ d) *
                          (ENNReal.ofReal (L ^ (-(d : ℝ))) * ∫⁻ v in dyadicCubeL d L m, ENNReal.ofReal ‖g_sc v‖ ^ (2 : ℝ)) ^ (p / 2)) := by
                    rw [← mul_assoc, mul_comm (ENNReal.ofReal (((2 : ℝ) ^ (-k)) ^ d)), mul_assoc, Finset.mul_sum]
          _ ≤ ENNReal.ofReal (C_off * L ^ (-p * δ_p)) *
                ∑ m ∈ S_W, ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                  ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m) :=
              mul_le_mul le_rfl (Finset.sum_le_sum hm_term) zero_le zero_le
      -- Combine with `lemma_LP_synthesis` and swap `∑_k ∑_m ∑_j` ≤ `∑_j ∑_W`!
      have hsyn_n := hsyn I_K (G_out n) (fun k hk => (hG_m_bdd k hk).1) (fun k hk => (hG_m_bdd k hk).2)
      have htriple : ∑ k ∈ I_K,
            ∑ m ∈ (J_fin.biUnion fun j => ((𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n)).image Prod.snd),
              ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m) ≤
          ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
            ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2) := by
        -- Rewrite LHS by moving `∑ j ∈ J_fin` to the outside!
        have hlhs_j : ∀ k ∈ I_K,
            ∑ m ∈ (J_fin.biUnion fun j => ((𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n)).image Prod.snd),
              ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m) ≤
            ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 = k - (n : ℤ)),
              ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2) := by
          intro k _
          let S_W := J_fin.biUnion fun j => ((𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n)).image Prod.snd
          calc ∑ m ∈ S_W, ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m)
              = ∑ j ∈ J_fin, ∑ m ∈ S_W.filter (fun m => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                  ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m) := by
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
            _ ≤ ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 = k - (n : ℤ)),
                  ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have himg : (S_W.filter (fun m => (k - (n : ℤ), m) ∈ 𝒲_fin j)).image (fun m => (k - (n : ℤ), m)) ⊆
                    (𝒲_fin j).filter (fun W => W.1 = k - (n : ℤ)) := by
                  intro W hW; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hW
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, rfl⟩
                have heq_img : ∑ m ∈ S_W.filter (fun m => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                      ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m) =
                    ∑ W ∈ (S_W.filter (fun m => (k - (n : ℤ), m) ∈ 𝒲_fin j)).image (fun m => (k - (n : ℤ), m)),
                      ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2) :=
                  (Finset.sum_image (f := fun W : ℤ × (Fin d → ℤ) =>
                    ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2))
                    fun m₁ _ m₂ _ h => (Prod.mk.inj h).2).symm
                rw [heq_img]; exact Finset.sum_le_sum_of_subset himg
        calc _ ≤ ∑ k ∈ I_K, ∑ j ∈ J_fin, ∑ W ∈ (𝒲_fin j).filter (fun W => W.1 = k - (n : ℤ)),
                ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2) :=
              Finset.sum_le_sum hlhs_j
          _ = ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
                if W.1 = k - (n : ℤ) then
                  ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2)
                else 0 := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
              simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          _ ≤ ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
                ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2) := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun W _ => ?_
              by_cases hk : W.1 + (n : ℤ) ∈ I_K
              · rw [Finset.sum_eq_single (W.1 + (n : ℤ))]
                · simp
                · intro k _ hne; have : W.1 ≠ k - (n : ℤ) := by omega
                  simp [this]
                · intro hnot; exact absurd hk hnot
              · have h0 : ∀ k ∈ I_K, W.1 ≠ k - (n : ℤ) := fun k hkI heq => hk (by rwa [heq, sub_add_cancel])
                rw [Finset.sum_eq_zero fun k hkI => by simp [h0 k hkI]]; exact zero_le
      have hpow_p : (eLorentzNorm (fun x : Space d => ∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) * G_out n k y) p q volume) ^ p ≤
          ENNReal.ofReal (ρ ^ n) ^ p * (ENNReal.ofReal C_0 ^ p * ∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) := by
        calc (eLorentzNorm _ p q volume) ^ p
            ≤ ENNReal.ofReal C_syn * ∑ k ∈ I_K, (eLorentzNorm (G_out n k) p q volume) ^ p := hsyn_n
          _ ≤ ENNReal.ofReal C_syn *
                (ENNReal.ofReal (C_off * ((2 : ℝ) ^ n) ^ (-p * δ_p)) *
                  ∑ k ∈ I_K, ∑ m ∈ (J_fin.biUnion fun j => ((𝒲_fin j).filter (fun W => W.1 ≤ k ∧ (k - W.1).toNat = n)).image Prod.snd),
                    ∑ j ∈ J_fin.filter (fun j => (k - (n : ℤ), m) ∈ 𝒲_fin j),
                      ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d (k - (n : ℤ)) m)) := by
              refine mul_le_mul le_rfl ?_ zero_le zero_le
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum hGk_bound
          _ ≤ ENNReal.ofReal C_syn *
                (ENNReal.ofReal (C_off * ((2 : ℝ) ^ n) ^ (-p * δ_p)) *
                  ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
                    ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ j) ^ p) * volume (dyadicCube d W.1 W.2)) :=
              mul_le_mul le_rfl (mul_le_mul le_rfl htriple zero_le zero_le) zero_le zero_le
          _ ≤ ENNReal.ofReal C_syn *
                (ENNReal.ofReal (C_off * ((2 : ℝ) ^ n) ^ (-p * δ_p)) *
                  (ENNReal.ofReal ((8 : ℝ) ^ (p / 2) * (2 * (200 : ℝ) ^ d)) *
                    ∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j))) := by
              refine mul_le_mul le_rfl (mul_le_mul le_rfl ?_ zero_le zero_le) zero_le zero_le
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              rw [← Finset.mul_sum]
              refine (mul_le_mul le_rfl (hW_vol j hj) zero_le zero_le).trans_eq ?_
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              symm
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
          _ = ENNReal.ofReal (ρ ^ n) ^ p * (ENNReal.ofReal C_0 ^ p * ∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) := by
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC_syn.le, ← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hρ0.le n) hp.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
              symm
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              have hC0p : C_0 ^ p = C_syn * C_off * ((8 : ℝ) ^ (p / 2) * (2 * (200 : ℝ) ^ d)) := by
                dsimp only [C_0]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
              have hρp : (ρ ^ n) ^ p = ((2 : ℝ) ^ n) ^ (-p * δ_p) := by
                dsimp only [ρ]
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ_p)) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) n,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1; ring
              rw [hC0p, hρp]; ring
      have hinv_p := ENNReal.rpow_le_rpow hpow_p (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hinv_p
      exact hinv_p
    · have hV0 : V n = fun _ => 0 := by ext x; dsimp only [V]; rw [if_neg hn]
      rw [hV0, eLorentzNorm_eq_zero_of_meas_eq_zero (fun t ht => by simp [not_lt.mpr ht.le])]; exact zero_le
  -- Combine over `n : ℕ` via `eLorentzNorm_tsum_geom_le`!
  have hpt_sum : ∀ x : Space d,
      ENNReal.ofReal ‖∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
        ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k (k - W.1).toNat (y - u) * a j k W u‖ ≤
      ∑' n : ℕ, ENNReal.ofReal ‖V n x‖ := by
    intro x; rw [houter_eq x]
    calc ENNReal.ofReal ‖∑ n ∈ Finset.range (N_max + 1), V n x‖
        ≤ ENNReal.ofReal (∑ n ∈ Finset.range (N_max + 1), ‖V n x‖) := ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ n ∈ Finset.range (N_max + 1), ENNReal.ofReal ‖V n x‖ := ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal ‖V n x‖ := ENNReal.sum_le_tsum (Finset.range (N_max + 1))
  calc eLorentzNorm _ p q volume
      ≤ ENNReal.ofReal C_geom * (ENNReal.ofReal C_0 * (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p)) :=
        hgeom V _ _ hpt_sum hVn_bound
    _ = ENNReal.ofReal C_outer * (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_geom.le]

/-- Complete Section 9.2 Whitney bound for finitely many scales `k ∈ [-K, K]` and finitely many
dyadic cubes `𝒬 k` under the normalized hypothesis `∀ k, eLorentzNorm (H k) p q volume ≤ 1`. -/
private lemma finite_cubes_bound
    (d : ℕ) (hd : 3 ≤ d)
    (hSph : ContinuousSphProp d)
    (hSig : SigmaExpansionProp d)
    {p : ℝ} (hp1 : 1 < p) (hpc : p < pCrit d)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p ≤ q)
    (part : RadialDyadicPartition d)
    {ψ : SchwartzMap (Space d) ℂ} {C_ψ : ℝ} (hC_ψ : 0 < C_ψ)
    (hsupp : tsupport (fun x => ψ x) ⊆ Metric.closedBall (0 : Space d) 1)
    (hvan_k : ∀ k : ℕ, k < d + 2 → iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0)
    (hvan : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * ‖ξ‖ ^ (d + 2))
    (hdec : ∀ ξ : Space d, ‖fourierTransform (fun x => ψ x) ξ‖ ≤ C_ψ * (1 + ‖ξ‖) ^ (-(d + 2 : ℝ)))
    (β : SchwartzMap (Space d) ℂ)
    (hβ_supp : tsupport (fun ξ => β ξ) ⊆ {ξ : Space d | (1 / 4 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}) :
    ∃ C_fin : ℝ, 0 < C_fin ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        (∀ k : ℤ, eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume ≤ 1) →
      ∀ (f : SchwartzMap (Space d) ℂ) (K : ℕ) (𝒬 : ℤ → Finset (Fin d → ℤ)),
        let I_K := Finset.Icc (-(K : ℤ)) (K : ℤ)
        let f_k : ℤ → Space d → ℂ := fun k x =>
          invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ) x
        let g_k : ℤ → Space d → ℂ := fun k x => (⋃ ν ∈ 𝒬 k, dyadicCube d k ν).indicator (f_k k) x
        let H : ℤ → Space d → ℂ := fun k => invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))
        let K_k : ℤ → Space d → ℂ := fun k w =>
          ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * H k (((2 : ℝ) ^ k) • z)
        eLorentzNorm (fun x : Space d =>
            ∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_k k (y - u) * g_k k u)
          p q volume ≤
          ENNReal.ofReal C_fin * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
  have hp : 0 < p := by linarith
  have hp2 : p < 2 := lt_trans hpc (pCrit_lt_two hd)
  have hq0 : q ≠ 0 := by intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  obtain ⟨C_sq, hC_sq, hsq⟩ := lemma_dyadic_sqfn d hd hp1 hp2 β hβ_supp
  obtain ⟨C_inner, hC_inner, hinner⟩ := finite_cubes_inner_bound d hd hSig hp1 hpc hq part hC_ψ hsupp hvan hdec
  obtain ⟨C_outer, hC_outer, houter⟩ := finite_cubes_outer_bound d hd hSph hSig hp1 hpc hq part hC_ψ hsupp hvan_k hvan hdec
  obtain ⟨C_add, hC_add, hadd⟩ := eLorentzNorm_add_le hp hq0
  have h2p_lt1 : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (by linarith))
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-p) := sub_pos.mpr h2p_lt1
  set C_O : ℝ := ((1 - (2 : ℝ) ^ (-p))⁻¹ * C_sq) ^ (1 / p)
  set C_fin : ℝ := C_add * (C_inner + C_outer) * C_O
  refine ⟨C_fin, by positivity, ?_⟩
  intro m₀ hm₀ ⟨M, hM⟩ hH_norm f K 𝒬 I_K f_k g_k H K_k
  classical
  -- Step 1: Square function `S_sq` and level sets `O j`
  let S_sq : Space d → ℝ≥0∞ := fun x =>
    ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
      ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)
  have hS_sq_bd : ∫⁻ x : Space d, (S_sq x) ^ (p / 2) ≤
      ENNReal.ofReal C_sq * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p := hsq f
  have hf_Lp_fin : ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p < ⊤ := by
    have hmem : MemLp (fun x => f x) (ENNReal.ofReal p) volume :=
      f.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' volume
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      f.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hmem
    have heq : ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p = ∫⁻ x : Space d, ‖f x‖ₑ ^ p :=
      lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rwa [heq]
  have hS_sq_meas : Measurable S_sq := by
    have hS_eq : S_sq = fun x => ⨆ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ) := by
      ext x; dsimp only [S_sq]; rw [ENNReal.tsum_eq_iSup_sum]
      refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun N =>
        le_iSup (fun s : Finset ℤ => ∑ k ∈ s, ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ))
          (Finset.Icc (-(N : ℤ)) (N : ℤ)))
      set M_s := s.sup (fun k => k.natAbs)
      have hsub : s ⊆ Finset.Icc (-(M_s : ℤ)) (M_s : ℤ) := fun k hk => by
        have hle : k.natAbs ≤ M_s := Finset.le_sup (f := fun j : ℤ => j.natAbs) hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.sum_le_sum_of_subset hsub).trans
        (le_iSup (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) *
          ∫⁻ y in dyadicCube d k (cubeIndex d k x), ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) M_s)
    rw [hS_eq]
    refine Measurable.iSup fun N => Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
    have hidx_m : Measurable (cubeIndex d k) := by
      intro s _
      have hpre : cubeIndex d k ⁻¹' s = ⋃ ν ∈ s, dyadicCube d k ν := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion]
        constructor
        · intro hx; exact ⟨cubeIndex d k x, hx, mem_dyadicCube_cubeIndex d k x⟩
        · rintro ⟨ν, hν, hxν⟩
          have heq : cubeIndex d k x = ν := by
            by_contra hne
            exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hne)
              (mem_dyadicCube_cubeIndex d k x) hxν
          rwa [heq]
      rw [hpre]; exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_dyadicCubeL d _ _
    exact (measurable_of_countable (fun ν : Fin d → ℤ =>
      ∫⁻ y in dyadicCube d k ν, ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ))).comp hidx_m
  let O : ℤ → Set (Space d) := fun j => {x : Space d | ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) < S_sq x}
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j => measurableSet_lt measurable_const hS_sq_meas
  have hO_sum : ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * C_sq) * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p := by
    have hpt : ∀ x : Space d,
        (∑' j : ℤ, (O j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) x) ≤
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * (S_sq x) ^ (p / 2) := by
      intro x
      by_cases htop : S_sq x = ⊤
      · rw [htop, ENNReal.top_rpow_of_pos (by positivity : (0 : ℝ) < p / 2),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr h1m_pos)).ne']
        exact le_top
      · by_cases hzero : S_sq x = 0
        · have h0 : ∀ j : ℤ, (O j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) x = 0 := fun j => by
            rw [Set.indicator_of_notMem]; simp [O, hzero]
          simp_rw [h0]; simp
        · set s : ℝ := (S_sq x).toReal
          have hs_pos : 0 < s := ENNReal.toReal_pos hzero htop
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          set j₀ : ℤ := Int.floor (Real.log s / (2 * Real.log 2))
          have hj₀_le : ((2 : ℝ) ^ j₀) ^ 2 ≤ s := by
            have h1 : (j₀ : ℝ) ≤ Real.log s / (2 * Real.log 2) := Int.floor_le _
            have h2 : (2 : ℝ) * (j₀ : ℝ) * Real.log 2 ≤ Real.log s := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp h1; linarith
            rw [← Real.rpow_intCast (2 : ℝ) j₀, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              ← Real.exp_log hs_pos]
            exact Real.exp_le_exp.mpr (by push_cast; linarith)
          have hnot_gt : ∀ j : ℤ, j₀ < j → x ∉ O j := by
            intro j hj hmem
            change ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) < S_sq x at hmem
            rw [← ENNReal.ofReal_toReal htop] at hmem
            have hlt : ((2 : ℝ) ^ j) ^ 2 < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hmem
            have h1 : Real.log s / (2 * Real.log 2) < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
            have hj1 : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hj
            have h2 : Real.log s < (2 : ℝ) * (j : ℝ) * Real.log 2 := by
              have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp (lt_of_lt_of_le h1 hj1); linarith
            have hge : s ≤ ((2 : ℝ) ^ j) ^ 2 := by
              rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                ← Real.exp_log hs_pos]
              exact Real.exp_le_exp.mpr (by push_cast; linarith)
            linarith
          have hsub_le : ∑' j : ℤ, (O j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) x ≤
              ∑' j : ℤ, if j ≤ j₀ then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0 := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            by_cases hj : j ≤ j₀
            · rw [if_pos hj]; exact Set.indicator_le_self _ _ _
            · rw [if_neg hj, Set.indicator_of_notMem (hnot_gt j (not_le.mp hj))]
          have heq_nat : ∑' j : ℤ, (if j ≤ j₀ then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) =
              ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ j₀) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ (-p)) ^ m) := by
            let e : ℕ ≃ ({j : ℤ | j ≤ j₀} : Set ℤ) :=
              { toFun := fun m => ⟨j₀ - m, by change j₀ - (m : ℤ) ≤ j₀; omega⟩
                invFun := fun j => (j₀ - j.1).toNat
                left_inv := fun m => by dsimp only; omega
                right_inv := fun ⟨j, hj⟩ => by
                  ext; dsimp only; change j ≤ j₀ at hj
                  have := Int.toNat_of_nonneg (by omega : 0 ≤ j₀ - j); omega }
            rw [← tsum_subtype_eq_of_support_subset (s := {j : ℤ | j ≤ j₀}) (fun j hj => by
              by_contra hnot; change ¬ (j ≤ j₀) at hnot; exact hj (by simp [hnot]))]
            rw [← e.tsum_eq]
            refine tsum_congr fun m => ?_
            simp only [e, Equiv.coe_fn_mk, sub_le_self_iff, Nat.cast_nonneg, ite_true]
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← Real.rpow_intCast (2 : ℝ) (j₀ - m), ← Real.rpow_intCast (2 : ℝ) j₀,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          calc ∑' j : ℤ, (O j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) x
              ≤ ENNReal.ofReal (((2 : ℝ) ^ j₀) ^ p) * ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-p)) ^ m) := by
                rw [← ENNReal.tsum_mul_left, ← heq_nat]; exact hsub_le
            _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j₀) ^ p) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) :=
                mul_le_mul le_rfl (tsum_ofReal_pow_le_inv (by positivity) h2p_lt1) zero_le zero_le
            _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * (S_sq x) ^ (p / 2) := by
                rw [mul_comm, ← ENNReal.ofReal_toReal htop, ENNReal.ofReal_rpow_of_nonneg hs_pos.le (by positivity)]
                refine mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal ?_) zero_le zero_le
                have h2p_eq : ((2 : ℝ) ^ j₀) ^ p = (((2 : ℝ) ^ j₀) ^ 2) ^ (p / 2) := by
                  rw [← Real.rpow_natCast ((2 : ℝ) ^ j₀) 2, ← Real.rpow_mul (zpow_nonneg (by norm_num) j₀)]
                  congr 1; push_cast; ring
                rw [h2p_eq]
                exact Real.rpow_le_rpow (sq_nonneg _) hj₀_le (by positivity)
    calc ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)
        = ∑' j : ℤ, ∫⁻ x : Space d, (O j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) x :=
          tsum_congr fun j => by rw [lintegral_indicator (hO_meas j), setLIntegral_const]
      _ = ∫⁻ x : Space d, ∑' j : ℤ, (O j).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) x :=
          (lintegral_tsum fun j => (measurable_const.indicator (hO_meas j)).aemeasurable).symm
      _ ≤ ∫⁻ x : Space d, ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * (S_sq x) ^ (p / 2) := lintegral_mono hpt
      _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * ∫⁻ x : Space d, (S_sq x) ^ (p / 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * (ENNReal.ofReal C_sq * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p) :=
          mul_le_mul le_rfl hS_sq_bd zero_le zero_le
      _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * C_sq) * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1m_pos.le)]
  have hO_fin : ∀ j : ℤ, volume (O j) < ⊤ := by
    intro j
    have hlt : ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j) < ⊤ :=
      lt_of_le_of_lt ((ENNReal.le_tsum (f := fun j' : ℤ => ENNReal.ofReal (((2 : ℝ) ^ j') ^ p) * volume (O j')) j).trans hO_sum)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_Lp_fin)
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  -- Step 2: Continuous & bounded properties of `f_k k`
  have hfk_cont_bdd : ∀ k : ℤ, Continuous (f_k k) ∧ ∃ Mf : ℝ, ∀ x : Space d, ‖f_k k x‖ ≤ Mf := by
    intro k
    have hft_int : Integrable (fourierTransform (fun y => f y)) volume := by
      have heq : fourierTransform (fun y => f y) = fun ξ => (𝓕 f) ξ := by
        ext ξ; rw [fourierTransform_eq_fourier]; exact (congrFun (SchwartzMap.fourier_coe f) ξ).symm
      rw [heq]; exact (𝓕 f).integrable (μ := volume)
    obtain ⟨Mβ, hMβ⟩ := β.decay' 0 0
    have hint : Integrable (fun ξ : Space d => β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ) volume := by
      refine (hft_int.norm.const_mul (max Mβ 0)).mono'
        ((β.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul hft_int.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h0 := hMβ (((2 : ℝ) ^ (-k)) • ξ); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
    refine ⟨continuous_invFourierTransform hint, ∫ ξ : Space d, ‖β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ‖, fun x => ?_⟩
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
    dsimp only; rw [norm_mul, norm_ePhase, mul_one]
  -- Step 3: Assign each active cube `c = (k, ν)` to its unique level `j_of c` and Whitney cube `W_of c`
  let ActiveCubes : Finset (ℤ × (Fin d → ℤ)) :=
    (I_K.biUnion fun k => (𝒬 k).map ⟨fun ν => (k, ν), fun _ _ h => (Prod.mk.inj h).2⟩).filter
      (fun c => 0 < ∫⁻ y in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 y‖ ^ (2 : ℝ))
  have hex_j : ∀ c ∈ ActiveCubes, ∃ j : ℤ,
      volume (dyadicCube d c.1 c.2) < 2 * volume (dyadicCube d c.1 c.2 ∩ O j) ∧
      2 * volume (dyadicCube d c.1 c.2 ∩ O (j + 1)) ≤ volume (dyadicCube d c.1 c.2) := by
    intro c hc
    have hpos_int : 0 < ∫⁻ y in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 y‖ ^ (2 : ℝ) :=
      (Finset.mem_filter.mp hc).2
    let E_c : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ c.1) ^ d) *
      ∫⁻ y in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 y‖ ^ (2 : ℝ)
    have hEc_pos : 0 < E_c := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos_int.ne'
    have hEc_fin : E_c < ⊤ := by
      obtain ⟨_, Mf, hMf⟩ := hfk_cont_bdd c.1
      have hle : ∫⁻ y in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 y‖ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((max Mf 0) ^ 2) * volume (dyadicCube d c.1 c.2) := by
        rw [← setLIntegral_const]
        refine lintegral_mono fun y => ?_
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((hMf y).trans (le_max_left _ _)) 2)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top)))
    have hEc_le_S : ∀ x ∈ dyadicCube d c.1 c.2, E_c ≤ S_sq x := by
      intro x hx
      have hidx : cubeIndex d c.1 x = c.2 := by
        by_contra hne
        exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hne)
          (mem_dyadicCube_cubeIndex d c.1 x) hx
      have hterm := ENNReal.le_tsum (f := fun k' : ℤ => ENNReal.ofReal (((2 : ℝ) ^ k') ^ d) *
        ∫⁻ y in dyadicCube d k' (cubeIndex d k' x), ENNReal.ofReal ‖f_k k' y‖ ^ (2 : ℝ)) c.1
      rwa [hidx] at hterm
    -- Low `j_lo` where `Q c ⊆ O j_lo`
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set j_lo : ℤ := Int.ceil (Real.log E_c.toReal / (2 * Real.log 2)) - 1
    have hj_lo_sub : dyadicCube d c.1 c.2 ⊆ O j_lo := fun x hx => by
      have hEcR : 0 < E_c.toReal := ENNReal.toReal_pos hEc_pos.ne' hEc_fin.ne
      have hlt : ((2 : ℝ) ^ j_lo) ^ 2 < E_c.toReal := by
        have h1 : (j_lo : ℝ) < Real.log E_c.toReal / (2 * Real.log 2) := by
          have := Int.ceil_lt_add_one (Real.log E_c.toReal / (2 * Real.log 2))
          simp only [j_lo, Int.cast_sub, Int.cast_one]; linarith
        have h2 : (2 : ℝ) * (j_lo : ℝ) * Real.log 2 < Real.log E_c.toReal := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp h1; linarith
        rw [← Real.rpow_intCast (2 : ℝ) j_lo, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_log hEcR]
        exact Real.exp_lt_exp.mpr (by push_cast; linarith)
      have hlt_enn : ENNReal.ofReal (((2 : ℝ) ^ j_lo) ^ 2) < E_c := by
        rw [← ENNReal.ofReal_toReal hEc_fin.ne]; exact (ENNReal.ofReal_lt_ofReal_iff hEcR).mpr hlt
      exact lt_of_lt_of_le hlt_enn (hEc_le_S x hx)
    have hvol_pos : 0 < volume (dyadicCube d c.1 c.2) := by
      rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hvol_fin : volume (dyadicCube d c.1 c.2) < ⊤ := by
      rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top
    have hj_lo_dense : volume (dyadicCube d c.1 c.2) < 2 * volume (dyadicCube d c.1 c.2 ∩ O j_lo) := by
      rw [Set.inter_eq_left.mpr hj_lo_sub]
      calc volume (dyadicCube d c.1 c.2) = volume (dyadicCube d c.1 c.2) * 1 := (mul_one _).symm
        _ < volume (dyadicCube d c.1 c.2) * 2 :=
            ENNReal.mul_lt_mul_right hvol_pos.ne' hvol_fin.ne (by norm_num)
        _ = 2 * volume (dyadicCube d c.1 c.2) := mul_comm _ _
    -- High `n : ℕ` where `2 * volume (Q c ∩ O (j_lo + n)) ≤ volume (Q c)`
    have hex_fail : ∃ n : ℕ, 2 * volume (dyadicCube d c.1 c.2 ∩ O (j_lo + n)) ≤ volume (dyadicCube d c.1 c.2) := by
      set M_tot : ℝ≥0∞ := ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * C_sq) * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p
      have hMtot_fin : M_tot < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_Lp_fin
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * M_tot.toReal / ((volume (dyadicCube d c.1 c.2)).toReal * ((2 : ℝ) ^ j_lo) ^ p))
      refine ⟨N, ?_⟩
      have hvol_le : volume (O (j_lo + N)) ≤ (ENNReal.ofReal (((2 : ℝ) ^ (j_lo + N)) ^ p))⁻¹ * M_tot := by
        have h1 := (ENNReal.le_tsum (f := fun j' : ℤ => ENNReal.ofReal (((2 : ℝ) ^ j') ^ p) * volume (O j')) (j_lo + N)).trans hO_sum
        have hmul := mul_le_mul (le_refl (ENNReal.ofReal (((2 : ℝ) ^ (j_lo + N)) ^ p))⁻¹) h1 zero_le zero_le
        rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top, one_mul] at hmul
      calc 2 * volume (dyadicCube d c.1 c.2 ∩ O (j_lo + N))
          ≤ 2 * volume (O (j_lo + N)) := mul_le_mul le_rfl (measure_mono Set.inter_subset_right) zero_le zero_le
        _ ≤ 2 * ((ENNReal.ofReal (((2 : ℝ) ^ (j_lo + N)) ^ p))⁻¹ * M_tot) := mul_le_mul le_rfl hvol_le zero_le zero_le
        _ ≤ volume (dyadicCube d c.1 c.2) := by
            rw [← ENNReal.ofReal_toReal hMtot_fin.ne, ← ENNReal.ofReal_toReal hvol_fin.ne,
              ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
              show (2 : ℝ≥0∞) * ENNReal.ofReal ((((2 : ℝ) ^ (j_lo + (N : ℤ))) ^ p)⁻¹ * M_tot.toReal) =
                ENNReal.ofReal (2 * ((((2 : ℝ) ^ (j_lo + (N : ℤ))) ^ p)⁻¹ * M_tot.toReal)) by
                rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]]
            refine ENNReal.ofReal_le_ofReal ?_
            have hvr_pos : 0 < (volume (dyadicCube d c.1 c.2)).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_fin.ne
            have h2Np : (N : ℝ) ≤ ((2 : ℝ) ^ N) ^ p := by
              have h2N : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := fun m => by
                induction m with
                | zero => norm_num
                | succ k ih => rw [Nat.cast_succ, pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
              have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
              have hle : (2 : ℝ) ^ N ≤ ((2 : ℝ) ^ N) ^ p := by
                conv_lhs => rw [← Real.rpow_one ((2 : ℝ) ^ N)]
                exact Real.rpow_le_rpow_of_exponent_le hge1 hp1.le
              linarith [h2N N]
            have hsplit : ((2 : ℝ) ^ (j_lo + (N : ℤ))) ^ p = ((2 : ℝ) ^ j_lo) ^ p * ((2 : ℝ) ^ N) ^ p := by
              rw [zpow_add₀ (by norm_num), zpow_natCast, Real.mul_rpow (zpow_nonneg (by norm_num) _) (by positivity)]
            rw [hsplit, mul_inv, ← mul_assoc]
            have h1 := (div_lt_iff₀ (mul_pos hvr_pos (by positivity : 0 < ((2 : ℝ) ^ j_lo) ^ p))).mp hN
            have h2 : 2 * M_tot.toReal ≤ ((2 : ℝ) ^ N) ^ p * ((volume (dyadicCube d c.1 c.2)).toReal * ((2 : ℝ) ^ j_lo) ^ p) :=
              le_trans h1.le (mul_le_mul_of_nonneg_right h2Np (by positivity))
            have h3 : (((2 : ℝ) ^ j_lo) ^ p)⁻¹ * (((2 : ℝ) ^ N) ^ p)⁻¹ * (2 * M_tot.toReal) ≤
                (volume (dyadicCube d c.1 c.2)).toReal := by
              have ha : ((2 : ℝ) ^ j_lo) ^ p ≠ 0 := (Real.rpow_pos_of_pos (zpow_pos (by norm_num) j_lo) p).ne'
              have hb : ((2 : ℝ) ^ N) ^ p ≠ 0 := (Real.rpow_pos_of_pos (pow_pos (by norm_num) N) p).ne'
              calc (((2 : ℝ) ^ j_lo) ^ p)⁻¹ * (((2 : ℝ) ^ N) ^ p)⁻¹ * (2 * M_tot.toReal)
                  ≤ (((2 : ℝ) ^ j_lo) ^ p)⁻¹ * (((2 : ℝ) ^ N) ^ p)⁻¹ *
                      (((2 : ℝ) ^ N) ^ p * ((volume (dyadicCube d c.1 c.2)).toReal * ((2 : ℝ) ^ j_lo) ^ p)) :=
                    mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = (volume (dyadicCube d c.1 c.2)).toReal := by field_simp [ha, hb]
            linarith
    set n₀ := Nat.find hex_fail with hn₀_def
    have hn₀_spec := Nat.find_spec hex_fail
    rw [← hn₀_def] at hn₀_spec
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; push Not at h0
      have h0' : n₀ = 0 := Nat.le_zero.mp h0
      rw [h0', Nat.cast_zero, add_zero] at hn₀_spec
      exact not_lt_of_ge hn₀_spec hj_lo_dense
    refine ⟨j_lo + (n₀ - 1 : ℕ), ?_, ?_⟩
    · exact not_le.mp (Nat.find_min hex_fail (Nat.sub_lt hn₀_pos zero_lt_one))
    · rwa [show j_lo + ((n₀ - 1 : ℕ) : ℤ) + 1 = j_lo + (n₀ : ℤ) by omega]
  let j_of : ℤ × (Fin d → ℤ) → ℤ := fun c => if h : c ∈ ActiveCubes then Classical.choose (hex_j c h) else 0
  have hj_of_spec : ∀ c ∈ ActiveCubes,
      volume (dyadicCube d c.1 c.2) < 2 * volume (dyadicCube d c.1 c.2 ∩ O (j_of c)) ∧
      2 * volume (dyadicCube d c.1 c.2 ∩ O (j_of c + 1)) ≤ volume (dyadicCube d c.1 c.2) := fun c hc => by
    simp only [j_of, hc, dite_true]; exact Classical.choose_spec (hex_j c hc)
  -- Whitney decomposition of each `O j`
  have hW_all : ∀ j : ℤ, ∃ (isW : ℤ × (Fin d → ℤ) → Prop) (O_star : Set (Space d)),
      MeasurableSet O_star ∧
      volume O_star ≤ ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j) ∧
      (∀ k : ℤ, ∀ ν : Fin d → ℤ,
        volume (dyadicCube d k ν) < 2 * volume (dyadicCube d k ν ∩ O j) →
        ∃ W : ℤ × (Fin d → ℤ), isW W ∧ W.1 ≤ k ∧ dyadicCube d k ν ⊆ dyadicCube d W.1 W.2) ∧
      (∀ W₁ W₂, isW W₁ → isW W₂ → W₁ ≠ W₂ →
        Disjoint (dyadicCube d W₁.1 W₁.2) (dyadicCube d W₂.1 W₂.2)) ∧
      (∀ W, isW W → dilCubeL d 100 ((2 : ℝ) ^ (-W.1)) W.2 ⊆ O_star) ∧
      (∑' W : ℤ × (Fin d → ℤ), (if isW W then volume (dyadicCube d W.1 W.2) else 0) ≤
        ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j)) ∧
      (volume (⋃ W : ℤ × (Fin d → ℤ), if isW W then dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 else ∅) ≤
        ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume (O j)) ∧
      (∀ (x : Space d) (S : Finset (ℤ × (Fin d → ℤ))), (∀ W ∈ S, isW W) →
        (S.filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)).card ≤ 3 * 11 ^ d) :=
    fun j => whitney_decomposition d (by omega) (hO_fin j)
  let isW : ℤ → ℤ × (Fin d → ℤ) → Prop := fun j => Classical.choose (hW_all j)
  have hisW_props : ∀ j : ℤ,
      (∀ k : ℤ, ∀ ν : Fin d → ℤ,
        volume (dyadicCube d k ν) < 2 * volume (dyadicCube d k ν ∩ O j) →
        ∃ W : ℤ × (Fin d → ℤ), isW j W ∧ W.1 ≤ k ∧ dyadicCube d k ν ⊆ dyadicCube d W.1 W.2) ∧
      (∑' W : ℤ × (Fin d → ℤ), (if isW j W then volume (dyadicCube d W.1 W.2) else 0) ≤
        ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j)) ∧
      (volume (⋃ W : ℤ × (Fin d → ℤ), if isW j W then dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2 else ∅) ≤
        ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume (O j)) ∧
      (∀ (x : Space d) (S : Finset (ℤ × (Fin d → ℤ))), (∀ W ∈ S, isW j W) →
        (S.filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)).card ≤ 3 * 11 ^ d) := fun j => by
    obtain ⟨_, _, _, h3, _, _, h6, h7, h8⟩ := Classical.choose_spec (hW_all j)
    exact ⟨h3, h6, h7, h8⟩
  have hex_W : ∀ c ∈ ActiveCubes, ∃ W : ℤ × (Fin d → ℤ),
      isW (j_of c) W ∧ W.1 ≤ c.1 ∧ dyadicCube d c.1 c.2 ⊆ dyadicCube d W.1 W.2 := fun c hc =>
    (hisW_props (j_of c)).1 c.1 c.2 (hj_of_spec c hc).1
  let W_of : ℤ × (Fin d → ℤ) → ℤ × (Fin d → ℤ) := fun c => if h : c ∈ ActiveCubes then Classical.choose (hex_W c h) else (0, 0)
  have hW_of_spec : ∀ c ∈ ActiveCubes,
      isW (j_of c) (W_of c) ∧ (W_of c).1 ≤ c.1 ∧ dyadicCube d c.1 c.2 ⊆ dyadicCube d (W_of c).1 (W_of c).2 := fun c hc => by
    simp only [W_of, hc, dite_true]; exact Classical.choose_spec (hex_W c hc)
  -- Finite collections `J_fin`, `𝒲_fin j`, and atoms `a j k W`
  let J_fin : Finset ℤ := ActiveCubes.image j_of
  let 𝒲_fin : ℤ → Finset (ℤ × (Fin d → ℤ)) := fun j => (ActiveCubes.filter (fun c => j_of c = j)).image W_of
  have hWfin_isW : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, isW j W := by
    intro j _ W hW
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    have hcf := Finset.mem_filter.mp hc
    rw [← hcf.2]; exact (hW_of_spec c hcf.1).1
  let a : ℤ → ℤ → (ℤ × (Fin d → ℤ)) → Space d → ℂ := fun j k W u =>
    ∑ c ∈ ActiveCubes.filter (fun c => j_of c = j ∧ W_of c = W ∧ c.1 = k),
      (dyadicCube d c.1 c.2).indicator (f_k k) u
  -- Verify eq. (9.5): `∑ k ∈ I_K, ∫⁻ u, ENNReal.ofReal ‖a j k W u‖ ^ 2 ≤ 8 * 2^{2j} * volume W`!
  have ha_L2 : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j,
      ∑ k ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) ≤
        ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2) := by
    intro j _ W _
    let S_W := ActiveCubes.filter (fun c => j_of c = j ∧ W_of c = W)
    have hpt_a : ∀ k ∈ I_K, ∀ u : Space d,
        ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) =
          ∑ c ∈ S_W.filter (fun c => c.1 = k),
            (dyadicCube d c.1 c.2).indicator (fun y => ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) u := by
      intro k _ u
      have hfil : ActiveCubes.filter (fun c => j_of c = j ∧ W_of c = W ∧ c.1 = k) = S_W.filter (fun c => c.1 = k) := by
        ext c; simp only [S_W, Finset.mem_filter]; tauto
      dsimp only [a]; rw [hfil]
      by_cases hex : ∃ c ∈ S_W.filter (fun c => c.1 = k), u ∈ dyadicCube d c.1 c.2
      · obtain ⟨c₀, hc₀, huc₀⟩ := hex
        have hc₀1 : c₀.1 = k := (Finset.mem_filter.mp hc₀).2
        have honly : ∀ c ∈ S_W.filter (fun c => c.1 = k), c ≠ c₀ → u ∉ dyadicCube d c.1 c.2 := fun c hc hne hu => by
          have hc1 : c.1 = k := (Finset.mem_filter.mp hc).2
          have hc2 : c.2 ≠ c₀.2 := fun h2 => hne (Prod.ext (hc1.trans hc₀1.symm) h2)
          rw [hc1] at hu; rw [hc₀1] at huc₀
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hc2) hu huc₀
        rw [Finset.sum_eq_single c₀ (fun c hc hne => Set.indicator_of_notMem (honly c hc hne) _) (fun h => absurd hc₀ h),
          Finset.sum_eq_single c₀ (fun c hc hne => Set.indicator_of_notMem (honly c hc hne) _) (fun h => absurd hc₀ h),
          Set.indicator_of_mem huc₀, Set.indicator_of_mem huc₀]
      · push Not at hex
        rw [Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem (hex c hc) _, norm_zero,
          ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
        symm; exact Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem (hex c hc) _
    have hsum_k : ∑ k ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) =
        ∑ c ∈ S_W, ∫⁻ u in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 u‖ ^ (2 : ℝ) := by
      have hterm : ∀ k ∈ I_K, ∫⁻ u : Space d, ENNReal.ofReal ‖a j k W u‖ ^ (2 : ℝ) =
          ∑ c ∈ S_W.filter (fun c => c.1 = k), ∫⁻ u in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 u‖ ^ (2 : ℝ) := by
        intro k hk
        simp_rw [hpt_a k hk]
        have hfin : ∀ (s : Finset (ℤ × (Fin d → ℤ))), (∀ c ∈ s, c.1 = k) →
            ∫⁻ u : Space d, ∑ c ∈ s, (dyadicCube d c.1 c.2).indicator (fun y => ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) u =
            ∑ c ∈ s, ∫⁻ u in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 u‖ ^ (2 : ℝ) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert c₀ s hc₀ ih =>
            intro hs; simp_rw [Finset.sum_insert hc₀]
            have hm : Measurable (fun u : Space d =>
                (dyadicCube d c₀.1 c₀.2).indicator (fun y => ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ)) u) :=
              ((ENNReal.continuous_ofReal.measurable.comp (hfk_cont_bdd k).1.norm.measurable).pow_const 2).indicator
                (measurableSet_dyadicCubeL d _ _)
            rw [lintegral_add_left hm, lintegral_indicator (measurableSet_dyadicCubeL d _ _),
              hs c₀ (Finset.mem_insert_self c₀ s), ih fun c hc => hs c (Finset.mem_insert_of_mem hc)]
        exact hfin (S_W.filter (fun c => c.1 = k)) fun c hc => (Finset.mem_filter.mp hc).2
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcI : c.1 ∈ I_K := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
        obtain ⟨k', hk', hc'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨ν, _, heq⟩ := Finset.mem_map.mp hc'
        exact (congrArg Prod.fst heq).symm ▸ hk'
      rw [Finset.sum_eq_single c.1 (fun k _ hne => if_neg (Ne.symm hne)) (fun h => absurd hcI h), if_pos rfl]
    rw [hsum_k]
    -- Use `vol (Q c) ≤ 2 * vol (Q c \ O (j + 1))` and `S_sq x ≤ 4 * 2^{2j}` on `W \ O (j + 1)`!
    let E_c : ℤ × (Fin d → ℤ) → ℝ≥0∞ := fun c =>
      ENNReal.ofReal (((2 : ℝ) ^ c.1) ^ d) * ∫⁻ y in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 y‖ ^ (2 : ℝ)
    have hvol_diff : ∀ c ∈ S_W, volume (dyadicCube d c.1 c.2) ≤ 2 * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := by
      intro c hc
      have hcf := Finset.mem_filter.mp hc
      have hle2 := (hj_of_spec c hcf.1).2
      rw [hcf.2.1] at hle2
      have hsplit : volume (dyadicCube d c.1 c.2) =
          volume (dyadicCube d c.1 c.2 ∩ O (j + 1)) + volume (dyadicCube d c.1 c.2 \ O (j + 1)) := by
        have hdj : Disjoint (dyadicCube d c.1 c.2 ∩ O (j + 1)) (dyadicCube d c.1 c.2 \ O (j + 1)) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
        rw [← measure_union hdj ((measurableSet_dyadicCubeL d _ _).diff (hO_meas (j + 1)))]
        congr 1; exact (Set.inter_union_diff _ _).symm
      have h2 := congrArg (2 * ·) hsplit
      rw [mul_add] at h2
      have hfin : volume (dyadicCube d c.1 c.2) ≠ ⊤ := by
        rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_ne_top
      have hfin_int : volume (dyadicCube d c.1 c.2 ∩ O (j + 1)) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hfin.lt_top).ne
      have hadd_le : volume (dyadicCube d c.1 c.2) + volume (dyadicCube d c.1 c.2) ≤
          volume (dyadicCube d c.1 c.2) + 2 * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := by
        calc volume (dyadicCube d c.1 c.2) + volume (dyadicCube d c.1 c.2)
            = 2 * volume (dyadicCube d c.1 c.2) := (two_mul _).symm
          _ = 2 * volume (dyadicCube d c.1 c.2 ∩ O (j + 1)) + 2 * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := h2
          _ ≤ volume (dyadicCube d c.1 c.2) + 2 * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := add_le_add hle2 le_rfl
      exact (ENNReal.add_le_add_iff_left hfin).mp hadd_le
    have hpt_sum_le : ∀ x : Space d, x ∈ dyadicCube d W.1 W.2 \ O (j + 1) →
        ∑ c ∈ S_W, (dyadicCube d c.1 c.2).indicator (fun _ => E_c c) x ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ j) ^ 2) := by
      intro x hx
      have hS_le : S_sq x ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ j) ^ 2) := by
        have hnot : ¬ (ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ 2) < S_sq x) := hx.2
        have hle := not_lt.mp hnot
        refine hle.trans_eq ?_; congr 1
        rw [zpow_add₀ (by norm_num), zpow_one, mul_pow]; ring
      refine le_trans ?_ hS_le
      have hpart : ∑ c ∈ S_W, (dyadicCube d c.1 c.2).indicator (fun _ => E_c c) x =
          ∑ k ∈ I_K, ∑ c ∈ S_W.filter (fun c => c.1 = k), (dyadicCube d c.1 c.2).indicator (fun _ => E_c c) x := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hcI : c.1 ∈ I_K := by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
          obtain ⟨k', hk', hc'⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨ν, _, heq⟩ := Finset.mem_map.mp hc'
          exact (congrArg Prod.fst heq).symm ▸ hk'
        rw [Finset.sum_eq_single c.1 (fun k _ hne => if_neg (Ne.symm hne)) (fun h => absurd hcI h), if_pos rfl]
      rw [hpart]
      refine (Finset.sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum I_K)
      by_cases hex : ∃ c ∈ S_W.filter (fun c => c.1 = k), x ∈ dyadicCube d c.1 c.2
      · obtain ⟨c₀, hc₀, hxc₀⟩ := hex
        have hc₀1 : c₀.1 = k := (Finset.mem_filter.mp hc₀).2
        have hidx : cubeIndex d k x = c₀.2 := by
          by_contra hne
          rw [hc₀1] at hxc₀
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hne)
            (mem_dyadicCube_cubeIndex d k x) hxc₀
        rw [Finset.sum_eq_single c₀]
        · rw [Set.indicator_of_mem hxc₀]; dsimp only [E_c]; rw [hc₀1, hidx]
        · intro c hc hne
          refine Set.indicator_of_notMem (fun hxc => ?_) _
          have hc1 : c.1 = k := (Finset.mem_filter.mp hc).2
          have hc2 : c.2 ≠ c₀.2 := fun h2 => hne (Prod.ext (hc1.trans hc₀1.symm) h2)
          rw [hc1] at hxc; rw [hc₀1] at hxc₀
          exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hc2) hxc hxc₀
        · intro hnot; exact absurd hc₀ hnot
      · push Not at hex
        rw [Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem (hex c hc) _]; exact zero_le
    have hsum_ind : ∫⁻ x in dyadicCube d W.1 W.2 \ O (j + 1),
        ∑ c ∈ S_W, (dyadicCube d c.1 c.2).indicator (fun _ => E_c c) x =
        ∑ c ∈ S_W, E_c c * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := by
      have hfin : ∀ (s : Finset (ℤ × (Fin d → ℤ))), (∀ c ∈ s, dyadicCube d c.1 c.2 ⊆ dyadicCube d W.1 W.2) →
          ∫⁻ x in dyadicCube d W.1 W.2 \ O (j + 1), ∑ c ∈ s, (dyadicCube d c.1 c.2).indicator (fun _ => E_c c) x =
          ∑ c ∈ s, E_c c * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert c₀ s hc₀ ih =>
          intro hs; simp_rw [Finset.sum_insert hc₀]
          have hm : Measurable (fun x : Space d => (dyadicCube d c₀.1 c₀.2).indicator (fun _ => E_c c₀) x) :=
            measurable_const.indicator (measurableSet_dyadicCubeL d _ _)
          rw [lintegral_add_left hm, lintegral_indicator (measurableSet_dyadicCubeL d _ _),
            Measure.restrict_restrict (measurableSet_dyadicCubeL d _ _), setLIntegral_const,
            ih fun c hc => hs c (Finset.mem_insert_of_mem hc)]
          have hsub := hs c₀ (Finset.mem_insert_self c₀ s)
          have hset : dyadicCube d c₀.1 c₀.2 ∩ (dyadicCube d W.1 W.2 \ O (j + 1)) = dyadicCube d c₀.1 c₀.2 \ O (j + 1) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_diff]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsub h.1, h.2⟩⟩
          rw [hset]
      exact hfin S_W fun c hc => by
        have hcf := Finset.mem_filter.mp hc
        have hsub := (hW_of_spec c hcf.1).2.2
        rwa [hcf.2.2] at hsub
    calc ∑ c ∈ S_W, ∫⁻ u in dyadicCube d c.1 c.2, ENNReal.ofReal ‖f_k c.1 u‖ ^ (2 : ℝ)
        = ∑ c ∈ S_W, E_c c * volume (dyadicCube d c.1 c.2) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [E_c]
          rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _), mul_comm (ENNReal.ofReal (((2 : ℝ) ^ c.1) ^ d)),
            mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
            ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_pow, ENNReal.ofReal_one, mul_one]
      _ ≤ ∑ c ∈ S_W, E_c c * (2 * volume (dyadicCube d c.1 c.2 \ O (j + 1))) :=
          Finset.sum_le_sum fun c hc => mul_le_mul le_rfl (hvol_diff c hc) zero_le zero_le
      _ = 2 * ∑ c ∈ S_W, E_c c * volume (dyadicCube d c.1 c.2 \ O (j + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * ∫⁻ x in dyadicCube d W.1 W.2 \ O (j + 1),
            ∑ c ∈ S_W, (dyadicCube d c.1 c.2).indicator (fun _ => E_c c) x := by rw [hsum_ind]
      _ ≤ 2 * ∫⁻ _x in dyadicCube d W.1 W.2 \ O (j + 1), ENNReal.ofReal (4 * ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul le_rfl (lintegral_mono_ae ((ae_restrict_mem ((measurableSet_dyadicCubeL d _ _).diff (hO_meas (j + 1)))).mono hpt_sum_le)) zero_le zero_le
      _ ≤ ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) * volume (dyadicCube d W.1 W.2) := by
          rw [setLIntegral_const, ← mul_assoc,
            show (2 : ℝ≥0∞) * ENNReal.ofReal (4 * ((2 : ℝ) ^ j) ^ 2) = ENNReal.ofReal (8 * ((2 : ℝ) ^ j) ^ 2) by
              rw [show (8 : ℝ) * ((2 : ℝ) ^ j) ^ 2 = 2 * (4 * ((2 : ℝ) ^ j) ^ 2) by ring,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]]
          exact mul_le_mul le_rfl (measure_mono Set.diff_subset) zero_le zero_le
  -- Step 4: Identify `g_k k =ᵐ ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, a j k W` and split `K_k = K_s + K_l`!
  let K_s : ℤ → ℕ → Space d → ℂ := fun k n w =>
    ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
      (if ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ n then H k (((2 : ℝ) ^ k) • z) else 0)
  let K_l : ℤ → ℕ → Space d → ℂ := fun k n w =>
    ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
      (if (2 : ℝ) ^ n < ‖((2 : ℝ) ^ k) • z‖ then H k (((2 : ℝ) ^ k) • z) else 0)
  have hK_split : ∀ (k : ℤ) (n : ℕ) (w : Space d), K_k k w = K_s k n w + K_l k n w := by
    intro k n w
    obtain ⟨H₀, hH₀_cont, ⟨M_H, hM_H⟩, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
    have hH_cont : Continuous (H k) := by
      have : H k = fun z => H₀ ‖z‖ := funext hH_eq; rw [this]; exact hH₀_cont.comp continuous_norm
    have hψH_int : ∀ (P : Space d → Prop) (_ : MeasurableSet {z | P z}),
        Integrable (fun z : Space d => psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
          (if P z then H k (((2 : ℝ) ^ k) • z) else 0)) volume := by
      intro P hP
      refine (((psiDil_integrable ψ k).comp_sub_left w).norm.mul_const (((2 : ℝ) ^ k) ^ d * max M_H 0)).mono'
        ((((continuous_const.mul (ψ.continuous.comp ((continuous_const_smul _).comp (continuous_const.sub continuous_id)))).measurable.mul
          measurable_const).mul ((hH_cont.comp (continuous_const_smul _)).measurable.ite hP measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num) k).le d), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _)
      split_ifs
      · dsimp only [H]; rw [hH_eq _]; exact (hM_H _).trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
    have h1 := hψH_int (fun z => ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ n)
      (measurableSet_le ((continuous_const_smul _).norm.measurable) measurable_const)
    have h2 := hψH_int (fun z => (2 : ℝ) ^ n < ‖((2 : ℝ) ^ k) • z‖)
      (measurableSet_lt measurable_const ((continuous_const_smul _).norm.measurable))
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; by_cases hz : ‖((2 : ℝ) ^ k) • z‖ ≤ (2 : ℝ) ^ n
    · simp [hz, not_lt.mpr hz]
    · simp [hz, not_le.mp hz]
  have hg_ae : ∀ k ∈ I_K, g_k k =ᵐ[volume] fun u => ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, a j k W u := by
    intro k hk
    have hzero_inact : ∀ ν ∈ 𝒬 k, (k, ν) ∉ ActiveCubes → ∀ᵐ u ∂volume, u ∈ dyadicCube d k ν → f_k k u = 0 := by
      intro ν hν hnot
      have h0 : ∫⁻ y in dyadicCube d k ν, ENNReal.ofReal ‖f_k k y‖ ^ (2 : ℝ) = 0 := by
        by_contra hne
        apply hnot; refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_map.mpr ⟨ν, hν, rfl⟩⟩, pos_iff_ne_zero.mpr hne⟩
      have hae0 := (lintegral_eq_zero_iff ((ENNReal.continuous_ofReal.measurable.comp (hfk_cont_bdd k).1.norm.measurable).pow_const 2)).mp h0
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_dyadicCubeL d _ _)] at hae0
      filter_upwards [hae0] with u hu hmem
      have h1 := hu hmem
      simp only [Pi.zero_apply, ENNReal.rpow_eq_zero_iff] at h1
      rcases h1 with ⟨h2, _⟩ | ⟨_, h2⟩
      · exact norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h2) (norm_nonneg _))
      · linarith
    have hall : ∀ᵐ u ∂volume, ∀ ν ∈ 𝒬 k, (k, ν) ∉ ActiveCubes → u ∈ dyadicCube d k ν → f_k k u = 0 :=
      (ae_ball_iff (𝒬 k).countable_toSet).mpr fun ν hν => by
        by_cases ha : (k, ν) ∈ ActiveCubes
        · exact Eventually.of_forall fun _ h => absurd ha h
        · exact (hzero_inact ν hν ha).mono fun u hu _ => hu
    filter_upwards [hall] with u hu
    -- Simplify RHS: `∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, a j k W u = ∑ c ∈ ActiveCubes.filter (·.1 = k), (Q c).indicator (f_k k) u`
    have hrhs : ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, a j k W u =
        ∑ c ∈ ActiveCubes.filter (fun c => c.1 = k), (dyadicCube d c.1 c.2).indicator (f_k k) u := by
      dsimp only [a]
      have hinner_W : ∀ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
            ∑ c ∈ ActiveCubes.filter (fun c => j_of c = j ∧ W_of c = W ∧ c.1 = k),
              (dyadicCube d c.1 c.2).indicator (f_k k) u =
          ∑ c ∈ ActiveCubes.filter (fun c => j_of c = j ∧ c.1 = k),
            (dyadicCube d c.1 c.2).indicator (f_k k) u := fun j _ => by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases hcond : j_of c = j ∧ c.1 = k
        · rw [if_pos hcond]
          have hWmem : W_of c ∈ 𝒲_fin j := Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hcond.1⟩, rfl⟩
          rw [Finset.sum_eq_single (W_of c)]
          · simp [hcond]
          · intro W _ hne; simp [hne.symm]
          · intro hnot; exact absurd hWmem hnot
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun W _ => if_neg fun h => hcond ⟨h.1, h.2.2⟩
      rw [Finset.sum_congr rfl hinner_W]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c hc => ?_
      by_cases hck : c.1 = k
      · rw [if_pos hck]
        have hjmem : j_of c ∈ J_fin := Finset.mem_image.mpr ⟨c, hc, rfl⟩
        rw [Finset.sum_eq_single (j_of c)]
        · simp [hck]
        · intro j _ hne; simp [hne.symm]
        · intro hnot; exact absurd hjmem hnot
      · rw [if_neg hck]; refine Finset.sum_eq_zero fun j _ => if_neg fun h => hck h.2
    rw [hrhs]
    by_cases hmem : u ∈ ⋃ ν ∈ 𝒬 k, dyadicCube d k ν
    · dsimp only [g_k]; rw [Set.indicator_of_mem hmem]
      obtain ⟨ν, hν, huν⟩ := Set.mem_iUnion₂.mp hmem
      by_cases hact : (k, ν) ∈ ActiveCubes
      · symm
        rw [Finset.sum_eq_single (k, ν)]
        · exact Set.indicator_of_mem huν (f_k k)
        · intro c hc hne
          have hck : c.1 = k := (Finset.mem_filter.mp hc).2
          have hc2 : c.2 ≠ ν := fun h2 => hne (Prod.ext hck h2)
          refine Set.indicator_of_notMem ?_ _
          rw [hck]; exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hc2.symm) huν
        · intro hnot
          have hmem_f : (k, ν) ∈ ActiveCubes.filter (fun c => c.1 = k) := Finset.mem_filter.mpr ⟨hact, rfl⟩
          exact absurd hmem_f hnot
      · rw [hu ν hν hact huν]; symm
        refine Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem ?_ _
        have hcf := Finset.mem_filter.mp hc
        have hc2 : c.2 ≠ ν := fun h2 => hact (by have heq : (k, ν) = c := Prod.ext hcf.2.symm h2.symm; exact heq ▸ hcf.1)
        rw [hcf.2]; exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hc2.symm) huν
    · dsimp only [g_k]; rw [Set.indicator_of_notMem hmem]; symm
      refine Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem ?_ _
      intro huc; apply hmem
      have hcf := Finset.mem_filter.mp hc
      have h1 := (Finset.mem_filter.mp hcf.1).1
      obtain ⟨k', _, hc'⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨ν, hν, heq⟩ := Finset.mem_map.mp hc'
      have hk' : k' = k := (congrArg Prod.fst heq).trans hcf.2
      have hν' : ν = c.2 := congrArg Prod.snd heq
      rw [hcf.2] at huc
      exact Set.mem_iUnion₂.mpr ⟨c.2, by rwa [← hν', ← hk'], huc⟩
  -- Step 5: Split the full finite-cube operator into `U_tot + V_tot` and invoke inner + outer bounds!
  let U_tot : Space d → ℂ := fun x =>
    ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
      ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u
  let V_tot : Space d → ℂ := fun x =>
    ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, ∑ k ∈ I_K,
      ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k (k - W.1).toNat (y - u) * a j k W u
  -- Common hypotheses on `a j k W`
  have ha_m : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, Measurable (a j k W) := fun j _ W _ k _ =>
    Finset.measurable_sum _ fun c _ => (hfk_cont_bdd k).1.measurable.indicator (measurableSet_dyadicCubeL d _ _)
  have ha_bdd : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∃ Ma : ℝ, ∀ u, ‖a j k W u‖ ≤ Ma := fun j _ W _ k _ => by
    obtain ⟨_, Mf, hMf⟩ := hfk_cont_bdd k
    refine ⟨(ActiveCubes.card : ℝ) * max Mf 0, fun u => ?_⟩
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ ActiveCubes.filter (fun c => j_of c = j ∧ W_of c = W ∧ c.1 = k), ‖(dyadicCube d c.1 c.2).indicator (f_k k) u‖
        ≤ ∑ _c ∈ ActiveCubes.filter (fun c => j_of c = j ∧ W_of c = W ∧ c.1 = k), max Mf 0 :=
          Finset.sum_le_sum fun c _ => by
            by_cases hu : u ∈ dyadicCube d c.1 c.2
            · rw [Set.indicator_of_mem hu]; exact (hMf u).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem hu, norm_zero]; exact le_max_right _ _
      _ ≤ (ActiveCubes.card : ℝ) * max Mf 0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (le_max_right _ _)
  have ha_supp : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ∀ u, u ∉ dyadicCube d W.1 W.2 → a j k W u = 0 := by
    intro j _ W _ k _ u hu
    refine Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem ?_ _
    have hcf := Finset.mem_filter.mp hc
    have hsub := (hW_of_spec c hcf.1).2.2
    rw [hcf.2.2.1] at hsub
    exact fun huc => hu (hsub huc)
  have ha_scale : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, ¬ (W.1 ≤ k) → ∀ u, a j k W u = 0 := by
    intro j _ W _ k _ hnot u
    refine Finset.sum_eq_zero fun c hc => ?_
    exfalso; apply hnot
    have hcf := Finset.mem_filter.mp hc
    have hle := (hW_of_spec c hcf.1).2.1
    rw [hcf.2.2.1, hcf.2.2.2] at hle; exact hle
  have ha_disj : ∀ j₁ ∈ J_fin, ∀ j₂ ∈ J_fin, j₁ ≠ j₂ → ∀ k ∈ I_K, ∀ W, W ∈ 𝒲_fin j₁ → W ∈ 𝒲_fin j₂ →
      ∀ u : Space d, a j₁ k W u = 0 ∨ a j₂ k W u = 0 := by
    intro j₁ _ j₂ _ hne k _ W _ _ u
    by_cases h1 : a j₁ k W u = 0
    · exact Or.inl h1
    · right
      have hex1 : ∃ c₁ ∈ ActiveCubes.filter (fun c => j_of c = j₁ ∧ W_of c = W ∧ c.1 = k), u ∈ dyadicCube d c₁.1 c₁.2 := by
        by_contra hall; push Not at hall
        exact h1 (Finset.sum_eq_zero fun c hc => Set.indicator_of_notMem (hall c hc) _)
      obtain ⟨c₁, hc₁, huc₁⟩ := hex1
      have hc₁f := Finset.mem_filter.mp hc₁
      refine Finset.sum_eq_zero fun c₂ hc₂ => Set.indicator_of_notMem ?_ _
      intro huc₂
      have hc₂f := Finset.mem_filter.mp hc₂
      have hc_eq : c₁ = c₂ := by
        refine Prod.ext (hc₁f.2.2.2.trans hc₂f.2.2.2.symm) ?_
        by_contra hneq2
        rw [hc₁f.2.2.2] at huc₁; rw [hc₂f.2.2.2] at huc₂
        exact Set.disjoint_left.mp (dyadicCubeL_pairwiseDisjoint d (zpow_pos (by norm_num) _) hneq2) huc₁ huc₂
      exact hne (hc₁f.2.1.symm.trans ((congrArg j_of hc_eq).trans hc₂f.2.1))
  -- Pointwise identity `LHS x = U_tot x + V_tot x`
  have htot_eq : ∀ x : Space d,
      (∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_k k (y - u) * g_k k u) =
      U_tot x + V_tot x := by
    intro x
    have hK_bdd : ∀ (k : ℤ) (n : ℕ), ∃ MK : ℝ,
        (∀ w : Space d, ‖K_k k w‖ ≤ MK) ∧ (∀ w : Space d, ‖K_s k n w‖ ≤ MK) ∧ (∀ w : Space d, ‖K_l k n w‖ ≤ MK) := by
      intro k n
      obtain ⟨H₀, hH₀_cont, ⟨M_H, hM_H⟩, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
      have hH_cont : Continuous (H k) := by
        have : H k = fun z => H₀ ‖z‖ := funext hH_eq; rw [this]; exact hH₀_cont.comp continuous_norm
      have hb : ∀ (P : Space d → Prop) (_ : MeasurableSet {z | P z}) (w : Space d),
          ‖∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if P z then H k (((2 : ℝ) ^ k) • z) else 0)‖ ≤
          ((2 : ℝ) ^ k) ^ d * max M_H 0 * ∫ z : Space d, ‖psiDil ψ k z‖ := by
        intro P hP w
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt : ∀ z : Space d, ‖psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if P z then H k (((2 : ℝ) ^ k) • z) else 0)‖ ≤
            (((2 : ℝ) ^ k) ^ d * max M_H 0) * ‖psiDil ψ k (w - z)‖ := fun z => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (zpow_pos (by norm_num) k).le d)]
          have h1 : ‖if P z then H k (((2 : ℝ) ^ k) • z) else 0‖ ≤ max M_H 0 := by
            split_ifs
            · dsimp only [H]; rw [hH_eq _]; exact (hM_H _).trans (le_max_left _ _)
            · rw [norm_zero]; exact le_max_right _ _
          calc ‖psiDil ψ k (w - z)‖ * ((2 : ℝ) ^ k) ^ d * ‖if P z then H k (((2 : ℝ) ^ k) • z) else 0‖
              ≤ ‖psiDil ψ k (w - z)‖ * ((2 : ℝ) ^ k) ^ d * max M_H 0 :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
        have hint_l : Integrable (fun z : Space d => ‖psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if P z then H k (((2 : ℝ) ^ k) • z) else 0)‖) volume :=
          (((psiDil_integrable ψ k).comp_sub_left w).norm.const_mul _).mono'
            ((((continuous_const.mul (ψ.continuous.comp ((continuous_const_smul _).comp (continuous_const.sub continuous_id)))).measurable.mul
              measurable_const).mul ((hH_cont.comp (continuous_const_smul _)).measurable.ite hP measurable_const)).norm.aestronglyMeasurable)
            (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt z)
        refine (integral_mono hint_l (((psiDil_integrable ψ k).comp_sub_left w).norm.const_mul _) hpt).trans_eq ?_
        rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self (fun z => ‖psiDil ψ k z‖) volume w]
      refine ⟨((2 : ℝ) ^ k) ^ d * max M_H 0 * ∫ z : Space d, ‖psiDil ψ k z‖, ?_, ?_, ?_⟩
      · intro w
        have heq : K_k k w = ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (@ite ℂ True (Classical.propDecidable True) (H k (((2 : ℝ) ^ k) • z)) 0) := by
          dsimp only [K_k]; refine integral_congr_ae (Eventually.of_forall fun z => by simp)
        rw [heq]; exact hb (fun _ => True) MeasurableSet.univ w
      · exact hb _ (measurableSet_le ((continuous_const_smul _).norm.measurable) measurable_const)
      · exact hb _ (measurableSet_lt measurable_const ((continuous_const_smul _).norm.measurable))
    have hK_m : ∀ (k : ℤ) (n : ℕ), Measurable (K_k k) ∧ Measurable (K_s k n) ∧ Measurable (K_l k n) := by
      intro k n
      obtain ⟨H₀, hH₀_cont, _, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
      have hH_cont : Continuous (H k) := by
        have : H k = fun z => H₀ ‖z‖ := funext hH_eq; rw [this]; exact hH₀_cont.comp continuous_norm
      have hm_gen : ∀ (P : Space d → Prop) (_ : MeasurableSet {z | P z}),
          Measurable (fun w : Space d => ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
            (if P z then H k (((2 : ℝ) ^ k) • z) else 0)) := fun P hP => by
        have hc : Continuous (fun p : Space d × Space d => psiDil ψ k (p.1 - p.2)) :=
          continuous_const.mul (ψ.continuous.comp ((continuous_const_smul _).comp (continuous_fst.sub continuous_snd)))
        exact ((hc.stronglyMeasurable.mul stronglyMeasurable_const).mul
          (((hH_cont.comp (continuous_const_smul _)).measurable.ite hP measurable_const).comp measurable_snd).stronglyMeasurable).integral_prod_right'.measurable
      refine ⟨?_, hm_gen _ (measurableSet_le ((continuous_const_smul _).norm.measurable) measurable_const),
        hm_gen _ (measurableSet_lt measurable_const ((continuous_const_smul _).norm.measurable))⟩
      have heq : K_k k = fun w => ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) *
          (@ite ℂ True (Classical.propDecidable True) (H k (((2 : ℝ) ^ k) • z)) 0) := by
        ext w; dsimp only [K_k]; refine integral_congr_ae (Eventually.of_forall fun z => by simp)
      rw [heq]; exact hm_gen (fun _ => True) MeasurableSet.univ
    have ha_int : ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j, ∀ k ∈ I_K, Integrable (a j k W) volume := by
      intro j hj W hW k hk
      obtain ⟨Ma, hMa⟩ := ha_bdd j hj W hW k hk
      have hvol_lt : volume (dyadicCube d W.1 W.2) < ⊤ := by
        rw [volume_dyadicCubeL d (zpow_pos (by norm_num) _)]; exact ENNReal.ofReal_lt_top
      refine ((integrable_indicator_iff (measurableSet_dyadicCubeL d _ _)).mpr
        (integrableOn_const (hs := hvol_lt.ne) (C := max Ma 0))).mono' (ha_m j hj W hW k hk).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ dyadicCube d W.1 W.2
      · rw [Set.indicator_of_mem hu]; exact (hMa u).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hu, ha_supp j hj W hW k hk u hu, norm_zero]
    have hterm_k : ∀ k ∈ I_K,
        ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_k k (y - u) * g_k k u =
        ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
          ((∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u) +
           (∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_l k (k - W.1).toNat (y - u) * a j k W u)) := by
      intro k hk
      have hconv_int : ∀ (Ker : Space d → ℂ) (MK : ℝ), Measurable Ker → (∀ w, ‖Ker w‖ ≤ MK) →
          ∀ j ∈ J_fin, ∀ W ∈ 𝒲_fin j,
            (∀ y : Space d, Integrable (fun u : Space d => Ker (y - u) * a j k W u) volume) ∧
            Integrable (fun y : Space d => psiDil ψ k (x - y) * ∫ u : Space d, Ker (y - u) * a j k W u) volume := by
        intro Ker MK hKm hKb j hj W hW
        have h1 : ∀ y : Space d, Integrable (fun u : Space d => Ker (y - u) * a j k W u) volume := fun y =>
          ((ha_int j hj W hW k hk).norm.const_mul (max MK 0)).mono'
            ((hKm.comp (measurable_const.sub measurable_id)).mul (ha_m j hj W hW k hk)).aestronglyMeasurable
            (Eventually.of_forall fun u => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hKb _).trans (le_max_left _ _)) (norm_nonneg _))
        refine ⟨h1, ?_⟩
        have hGm : Measurable (fun y : Space d => ∫ u : Space d, Ker (y - u) * a j k W u) :=
          ((hKm.comp (measurable_fst.sub measurable_snd)).mul ((ha_m j hj W hW k hk).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
        have hGb : ∀ y : Space d, ‖∫ u : Space d, Ker (y - u) * a j k W u‖ ≤ max MK 0 * ∫ u : Space d, ‖a j k W u‖ := fun y => by
          refine (norm_integral_le_integral_norm _).trans ?_
          exact (integral_mono (h1 y).norm ((ha_int j hj W hW k hk).norm.const_mul _) fun u => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hKb _).trans (le_max_left _ _)) (norm_nonneg _)).trans_eq
            (integral_const_mul _ _)
        exact (((psiDil_integrable ψ k).comp_sub_left x).norm.mul_const (max MK 0 * ∫ u : Space d, ‖a j k W u‖)).mono'
          (((continuous_const.mul (ψ.continuous.comp ((continuous_const_smul _).comp (continuous_const.sub continuous_id)))).measurable.mul hGm).aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGb y) (norm_nonneg _))
      have hinner_y : ∀ y : Space d,
          ∫ u : Space d, K_k k (y - u) * g_k k u =
          ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j,
            ((∫ u : Space d, K_s k (k - W.1).toNat (y - u) * a j k W u) +
             (∫ u : Space d, K_l k (k - W.1).toNat (y - u) * a j k W u)) := fun y => by
        have hcongr : ∫ u : Space d, K_k k (y - u) * g_k k u =
            ∫ u : Space d, ∑ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, K_k k (y - u) * a j k W u := by
          refine integral_congr_ae ((hg_ae k hk).mono fun u hu => ?_)
          dsimp only; rw [hu, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [hcongr, integral_finsetSum J_fin]
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [integral_finsetSum (𝒲_fin j)]
          · refine Finset.sum_congr rfl fun W hW => ?_
            obtain ⟨MK, _, hMks, hMkl⟩ := hK_bdd k (k - W.1).toNat
            have h1 := (hconv_int _ MK (hK_m k _).2.1 hMks j hj W hW).1 y
            have h2 := (hconv_int _ MK (hK_m k _).2.2 hMkl j hj W hW).1 y
            rw [← integral_add h1 h2]
            refine integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [hK_split k (k - W.1).toNat (y - u), add_mul])
          · intro W hW
            obtain ⟨MK, hMkk, _, _⟩ := hK_bdd k 0
            exact (hconv_int _ MK (hK_m k 0).1 hMkk j hj W hW).1 y
        · intro j hj
          exact integrable_finsetSum_local (𝒲_fin j) fun W hW => by
            obtain ⟨MK, hMkk, _, _⟩ := hK_bdd k 0
            exact (hconv_int _ MK (hK_m k 0).1 hMkk j hj W hW).1 y
      simp_rw [hinner_y, Finset.mul_sum, mul_add]
      rw [integral_finsetSum J_fin]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [integral_finsetSum (𝒲_fin j)]
        · refine Finset.sum_congr rfl fun W hW => ?_
          obtain ⟨MK, _, hMks, hMkl⟩ := hK_bdd k (k - W.1).toNat
          exact integral_add (hconv_int _ MK (hK_m k _).2.1 hMks j hj W hW).2
            (hconv_int _ MK (hK_m k _).2.2 hMkl j hj W hW).2
        · intro W hW
          obtain ⟨MK, _, hMks, hMkl⟩ := hK_bdd k (k - W.1).toNat
          exact (hconv_int _ MK (hK_m k _).2.1 hMks j hj W hW).2.add
            (hconv_int _ MK (hK_m k _).2.2 hMkl j hj W hW).2
      · intro j hj
        exact integrable_finsetSum_local (𝒲_fin j) fun W hW => by
          obtain ⟨MK, _, hMks, hMkl⟩ := hK_bdd k (k - W.1).toNat
          exact (hconv_int _ MK (hK_m k _).2.1 hMks j hj W hW).2.add
            (hconv_int _ MK (hK_m k _).2.2 hMkl j hj W hW).2
    rw [Finset.sum_congr rfl hterm_k]
    simp_rw [Finset.sum_add_distrib]
    dsimp only [U_tot, V_tot]
    congr 1 <;> (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm)
  -- Apply `finite_cubes_inner_bound` + `finite_cubes_outer_bound` + `eLorentzNorm_add_le`!
  have hW_vol_fin : ∀ j ∈ J_fin, ∑ W ∈ 𝒲_fin j, volume (dyadicCube d W.1 W.2) ≤
      ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j) := fun j hj => by
    calc ∑ W ∈ 𝒲_fin j, volume (dyadicCube d W.1 W.2)
        = ∑ W ∈ 𝒲_fin j, (if isW j W then volume (dyadicCube d W.1 W.2) else 0) :=
          Finset.sum_congr rfl fun W hW => (if_pos (hWfin_isW j hj W hW)).symm
      _ ≤ ∑' W : ℤ × (Fin d → ℤ), (if isW j W then volume (dyadicCube d W.1 W.2) else 0) := ENNReal.sum_le_tsum _
      _ ≤ ENNReal.ofReal (2 * (200 : ℝ) ^ d) * volume (O j) := (hisW_props j).2.1
  have hE_vol_fin : ∀ j ∈ J_fin, volume (⋃ W ∈ 𝒲_fin j, dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2) ≤
      ENNReal.ofReal (2 * (2000 : ℝ) ^ d) * volume (O j) := fun j hj => by
    refine (measure_mono ?_).trans (hisW_props j).2.2.1
    intro x hx; obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨W, by rw [if_pos (hWfin_isW j hj W hW)]; exact hxW⟩
  have hW_ov_fin : ∀ j ∈ J_fin, ∀ x : Space d,
      ((𝒲_fin j).filter (fun W => x ∈ dilCubeL d 10 ((2 : ℝ) ^ (-W.1)) W.2)).card ≤ 3 * 11 ^ d := fun j hj x =>
    (hisW_props j).2.2.2 x (𝒲_fin j) (hWfin_isW j hj)
  have hin_bd := hinner m₀ hm₀ ⟨M, hM⟩ hH_norm I_K J_fin O 𝒲_fin a hW_vol_fin hE_vol_fin hW_ov_fin
    ha_m ha_bdd ha_supp ha_scale ha_L2
  have hout_bd := houter m₀ hm₀ ⟨M, hM⟩ hH_norm I_K J_fin O 𝒲_fin a hW_vol_fin
    ha_m ha_bdd ha_supp ha_scale ha_disj ha_L2
  have hO_fin_sum : (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) ≤
      ENNReal.ofReal C_O * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
    have heLp : eLpNorm (fun x => f x) (ENNReal.ofReal p) volume =
        (∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
      congr 1; refine lintegral_congr fun x => by rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [heLp]
    calc (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p)
        ≤ (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum J_fin) (by positivity)
      _ ≤ (ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹ * C_sq) * ∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hO_sum (by positivity)
      _ = ENNReal.ofReal C_O * (∫⁻ x : Space d, ENNReal.ofReal ‖f x‖ ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hfun_eq : (fun x : Space d => ∑ k ∈ I_K, ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_k k (y - u) * g_k k u) =
      fun x => U_tot x + V_tot x := funext htot_eq
  rw [hfun_eq]
  calc eLorentzNorm (fun x => U_tot x + V_tot x) p q volume
      ≤ ENNReal.ofReal C_add * (eLorentzNorm U_tot p q volume + eLorentzNorm V_tot p q volume) := hadd U_tot V_tot volume
    _ ≤ ENNReal.ofReal C_add *
          (ENNReal.ofReal C_inner * (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) +
           ENNReal.ofReal C_outer * (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p)) :=
        mul_le_mul le_rfl (add_le_add hin_bd hout_bd) zero_le zero_le
    _ = ENNReal.ofReal (C_add * (C_inner + C_outer)) *
          (∑ j ∈ J_fin, ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) * volume (O j)) ^ (1 / p) := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add hC_inner.le hC_outer.le,
          ← ENNReal.ofReal_mul (zero_lt_one.trans_le hC_add).le]
    _ ≤ ENNReal.ofReal (C_add * (C_inner + C_outer)) * (ENNReal.ofReal C_O * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) :=
        mul_le_mul le_rfl hO_fin_sum zero_le zero_le
    _ = ENNReal.ofReal C_fin * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma bound_L1_le_L2
    (d : ℕ) (hd : 3 ≤ d)
    (hSph : ContinuousSphProp d)
    (hSig : SigmaExpansionProp d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (part : RadialDyadicPartition d)
    (q : ℝ≥0∞) (hq : ENNReal.ofReal p ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        radialMultiplierOpNorm d m₀ p q ≤
          ENNReal.ofReal C *
            ⨆ k : ℤ,
              eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)))
                p q volume := by
  have hp : 0 < p := by linarith
  have hq0 : q ≠ 0 := by intro h0; rw [h0] at hq; exact (ENNReal.ofReal_pos.mpr hp).not_ge hq
  obtain ⟨ψ, C_ψ, hC_ψ, hψ_supp, hψ_van_k, hψ_nv, hψ_van, hψ_dec⟩ := exists_vanishing_bump d hd
  obtain ⟨β, hβ_supp, hβ_id⟩ := exists_companion_beta part ψ hψ_nv
  obtain ⟨C_fin, hC_fin, hfin⟩ :=
    finite_cubes_bound d hd hSph hSig hp1 hpc hq part hC_ψ hψ_supp hψ_van_k hψ_van hψ_dec β hβ_supp
  refine ⟨C_fin, hC_fin, fun m₀ hm₀ ⟨M, hM⟩ => ?_⟩
  set L2 : ℝ≥0∞ := ⨆ k : ℤ, eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume
  -- Helper: pointwise frequency truncation limit `T_K f x → radialMultiplierOp m₀ f x` as `K → ∞`
  have hfreq_lim : ∀ (μ₀ : ℝ → ℂ), Measurable μ₀ → (∃ Mμ : ℝ, ∀ r : ℝ, ‖μ₀ r‖ ≤ Mμ) →
      ∀ (f : SchwartzMap (Space d) ℂ) (x : Space d),
        Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x)
          atTop (𝓝 (radialMultiplierOp μ₀ f x)) := by
    intro μ₀ hμ₀ ⟨Mμ, hMμ⟩ f x
    have hft_int : Integrable (fourierTransform (fun y => f y)) volume := by
      have heq : fourierTransform (fun y => f y) = fun ξ => (𝓕 f) ξ := by
        ext ξ; rw [fourierTransform_eq_fourier]; exact (congrFun (SchwartzMap.fourier_coe f) ξ).symm
      rw [heq]; exact (𝓕 f).integrable (μ := volume)
    have hη_cpt : HasCompactSupport part.η :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) 2)
        (fun ξ hne => by
          have h := part.supp_annulus (subset_closure hne)
          simpa [Metric.mem_closedBall, dist_zero_right] using h.2.le)
    obtain ⟨Mη, hMη⟩ := hη_cpt.exists_bound_of_continuous part.smooth.continuous
    have hη_sum_bdd : ∀ (K : ℕ) (ξ : Space d), ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), part.η (((2 : ℝ) ^ (-k)) • ξ)‖ ≤ 3 * max Mη 0 := by
      intro K ξ
      by_cases hξ : ξ = 0
      · subst hξ
        have h0 : part.η 0 = 0 := by
          by_contra hne; have h := part.supp_annulus (subset_closure hne); simp at h; linarith
        simp [h0, le_max_right]
      · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        set k₀ : ℤ := Int.floor (Real.log ‖ξ‖ / Real.log 2)
        have hsupp_k : ∀ k : ℤ, part.η (((2 : ℝ) ^ (-k)) • ξ) ≠ 0 → k ∈ Finset.Icc (k₀ - 1) (k₀ + 1) := by
          intro k hne
          have hmem := part.supp_annulus (subset_closure hne)
          simp only [Set.mem_ofPred_eq] at hmem
          rw [norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) (-k)).le] at hmem
          have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
            rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
          have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
          have hlo : (2 : ℝ) ^ (k - 1) < ‖ξ‖ := by
            have h1 := mul_lt_mul_of_pos_left hmem.1 h2k
            rw [← mul_assoc, hinv, one_mul] at h1
            rwa [zpow_sub₀ (by norm_num), zpow_one, div_eq_mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          have hhi : ‖ξ‖ < (2 : ℝ) ^ (k + 1) := by
            have h1 := mul_lt_mul_of_pos_left hmem.2 h2k
            rw [← mul_assoc, hinv, one_mul] at h1
            rwa [zpow_add₀ (by norm_num), zpow_one]
          have hlog_lo : ((k - 1 : ℤ) : ℝ) < Real.log ‖ξ‖ / Real.log 2 := by
            rw [lt_div_iff₀ hlog2]
            have := Real.log_lt_log (zpow_pos (by norm_num) _) hlo
            rwa [← Real.rpow_intCast, Real.log_rpow (by norm_num)] at this
          have hlog_hi : Real.log ‖ξ‖ / Real.log 2 < ((k + 1 : ℤ) : ℝ) := by
            rw [div_lt_iff₀ hlog2]
            have := Real.log_lt_log hξpos hhi
            rwa [← Real.rpow_intCast, Real.log_rpow (by norm_num)] at this
          have hf1 : (k₀ : ℝ) ≤ Real.log ‖ξ‖ / Real.log 2 := Int.floor_le _
          have hf2 : Real.log ‖ξ‖ / Real.log 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
          have hz1 : k - 1 < k₀ + 1 := by exact_mod_cast (lt_trans hlog_lo hf2)
          have hz2 : k₀ < k + 1 := by exact_mod_cast (lt_of_le_of_lt hf1 hlog_hi)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        let S := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k => k ∈ Finset.Icc (k₀ - 1) (k₀ + 1))
        have hsum_eq : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), part.η (((2 : ℝ) ^ (-k)) • ξ) =
            ∑ k ∈ S, part.η (((2 : ℝ) ^ (-k)) • ξ) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hk, hsupp_k k hne⟩)
        rw [hsum_eq]
        refine (norm_sum_le S _).trans ?_
        calc ∑ k ∈ S, ‖part.η (((2 : ℝ) ^ (-k)) • ξ)‖
            ≤ ∑ _k ∈ S, max Mη 0 := Finset.sum_le_sum fun k _ => (hMη _).trans (le_max_left _ _)
          _ = (S.card : ℝ) * max Mη 0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * max Mη 0 := by
              refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
              have hcard : S.card ≤ (Finset.Icc (k₀ - 1) (k₀ + 1)).card :=
                Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
              have h3 : (Finset.Icc (k₀ - 1) (k₀ + 1)).card = 3 := by rw [Int.card_Icc]; omega
              exact_mod_cast (h3 ▸ hcard)
    have hK_eq : ∀ K : ℕ,
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x) =
        ∫ ξ : Space d, (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), part.η (((2 : ℝ) ^ (-k)) • ξ)) *
          μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ) := by
      intro K
      have hint_k : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Integrable (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ *
            fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) volume := fun k _ => by
        refine (hft_int.norm.const_mul (max Mη 0 * max Mμ 0)).mono'
          ((((part.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable.mul
            (hμ₀.comp continuous_norm.measurable).aestronglyMeasurable).mul hft_int.aestronglyMeasurable).mul
            (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ((hMη _).trans (le_max_left _ _)) ((hMμ _).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
          (norm_nonneg _)
      unfold invFourierTransform
      rw [← integral_finsetSum _ hint_k]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [hK_eq]
    unfold radialMultiplierOp invFourierTransform
    refine tendsto_integral_of_dominated_convergence
      (bound := fun ξ => (3 * max Mη 0 * max Mμ 0) * ‖fourierTransform (fun y => f y) ξ‖)
      (fun K => (((Finset.measurable_sum _ fun k _ => (part.smooth.continuous.comp (continuous_const_smul _)).measurable).aestronglyMeasurable.mul
        (hμ₀.comp continuous_norm.measurable).aestronglyMeasurable).mul hft_int.aestronglyMeasurable).mul
        (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
      (hft_int.norm.const_mul _)
      (fun K => Eventually.of_forall fun ξ => by
        rw [norm_mul, norm_mul, norm_mul, norm_ePhase, mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hη_sum_bdd K ξ) ((hMμ _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
          (norm_nonneg _)) ?_
    have hne0 : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by
      haveI : Nontrivial (Space d) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h => by
        have := congrArg (fun v : Space d => v ⟨0, by omega⟩) h; simp at this⟩⟩
      rw [ae_iff]; simp only [not_not]; exact measure_singleton 0
    filter_upwards [hne0] with ξ hξ
    have hsum1 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), part.η (((2 : ℝ) ^ (-k)) • ξ)) atTop (𝓝 1) := by
      have hhas := part.partition ξ hξ
      have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      set k₀ : ℤ := Int.floor (Real.log ‖ξ‖ / Real.log 2)
      -- All nonzero terms lie in `Icc (k₀ - 1) (k₀ + 1)`, so for `K ≥ k₀.natAbs + 1`, the partial sum IS `1`!
      have hsupp_sub : Function.support (fun k : ℤ => part.η (((2 : ℝ) ^ (-k)) • ξ)) ⊆
          (Finset.Icc (k₀ - 1) (k₀ + 1) : Set ℤ) := by
        intro k hne
        have hmem := part.supp_annulus (subset_closure hne)
        simp only [Set.mem_ofPred_eq] at hmem
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) (-k)).le] at hmem
        have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
        have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlo : (2 : ℝ) ^ (k - 1) < ‖ξ‖ := by
          have h1 := mul_lt_mul_of_pos_left hmem.1 h2k
          rw [← mul_assoc, hinv, one_mul] at h1
          rwa [zpow_sub₀ (by norm_num), zpow_one, div_eq_mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        have hhi : ‖ξ‖ < (2 : ℝ) ^ (k + 1) := by
          have h1 := mul_lt_mul_of_pos_left hmem.2 h2k
          rw [← mul_assoc, hinv, one_mul] at h1
          rwa [zpow_add₀ (by norm_num), zpow_one]
        have hlog_lo : ((k - 1 : ℤ) : ℝ) < Real.log ‖ξ‖ / Real.log 2 := by
          rw [lt_div_iff₀ hlog2]; have := Real.log_lt_log (zpow_pos (by norm_num) _) hlo
          rwa [← Real.rpow_intCast, Real.log_rpow (by norm_num)] at this
        have hlog_hi : Real.log ‖ξ‖ / Real.log 2 < ((k + 1 : ℤ) : ℝ) := by
          rw [div_lt_iff₀ hlog2]; have := Real.log_lt_log hξpos hhi
          rwa [← Real.rpow_intCast, Real.log_rpow (by norm_num)] at this
        have hf1 : (k₀ : ℝ) ≤ Real.log ‖ξ‖ / Real.log 2 := Int.floor_le _
        have hf2 : Real.log ‖ξ‖ / Real.log 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
        have hz1 : k - 1 < k₀ + 1 := by exact_mod_cast (lt_trans hlog_lo hf2)
        have hz2 : k₀ < k + 1 := by exact_mod_cast (lt_of_le_of_lt hf1 hlog_hi)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hfin_eq : ∑ k ∈ Finset.Icc (k₀ - 1) (k₀ + 1), part.η (((2 : ℝ) ^ (-k)) • ξ) = 1 := by
        rw [← hhas.tsum_eq]
        exact (tsum_eq_sum fun k hk => by by_contra hne; exact hk (Finset.mem_coe.mp (hsupp_sub hne))).symm
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀.natAbs + 1, fun K hK => ?_⟩)
      rw [← hfin_eq]
      have hK1 : -(K : ℤ) ≤ k₀ - 1 := by omega
      have hK2 : k₀ + 1 ≤ (K : ℤ) := by omega
      refine Finset.sum_subset (Finset.Icc_subset_Icc hK1 hK2) fun k _ hnot => ?_
      by_contra hne; exact hnot (Finset.mem_coe.mp (hsupp_sub hne))
    have hmul := ((hsum1.mul_const (μ₀ ‖ξ‖)).mul_const (fourierTransform (fun y => f y) ξ)).mul_const (ePhase (inner ℝ x ξ))
    simpa only [one_mul] using hmul
  -- Helper: spatial truncation removal + frequency truncation removal for normalized `μ₀`!
  have hnorm_bound : ∀ (μ₀ : ℝ → ℂ), Measurable μ₀ → (∃ Mμ : ℝ, ∀ r : ℝ, ‖μ₀ r‖ ≤ Mμ) →
      (∀ k : ℤ, eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * μ₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume ≤ 1) →
      ∀ (f : SchwartzMap (Space d) ℂ),
        eLorentzNorm (radialMultiplierOp μ₀ f) p q volume ≤
          ENNReal.ofReal C_fin * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
    intro μ₀ hμ₀ ⟨Mμ, hMμ⟩ hμ_norm f
    let f_k : ℤ → Space d → ℂ := fun k x =>
      invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ) x
    let H : ℤ → Space d → ℂ := fun k => invFourierTransform (fun ξ => part.η ξ * μ₀ ((2 : ℝ) ^ k * ‖ξ‖))
    let K_k : ℤ → Space d → ℂ := fun k w =>
      ∫ z : Space d, psiDil ψ k (w - z) * ((((2 : ℝ) ^ k) ^ d : ℝ) : ℂ) * H k (((2 : ℝ) ^ k) • z)
    -- `f_k k` is in `L¹(volume)` because `f_k k = psiDil (𝓕⁻ β) k * f`!
    have hfk_int : ∀ k : ℤ, Integrable (f_k k) volume := by
      intro k
      have hs : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
      have hβk_int : Integrable (fun ξ : Space d => β (((2 : ℝ) ^ (-k)) • ξ)) volume :=
        (β.integrable (μ := volume)).comp_smul hs.ne'
      have hinv_βk : ∀ w : Space d, invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ)) w =
          psiDil (𝓕⁻ β) k w := fun w => by
        rw [invFourierTransform_comp_smul (fun ξ => β ξ) hs w]
        simp only [psiDil, invFourierTransform_eq_fourierInv]
        congr 1
        · rw [zpow_neg, inv_pow, inv_inv]
        · rw [zpow_neg, inv_inv]; exact (congrFun (SchwartzMap.fourierInv_coe β) _).symm
      have heq : f_k k = fun x => ∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * f y := by
        ext x
        have hprod : Integrable (fun p : Space d × Space d =>
            β (((2 : ℝ) ^ (-k)) • p.2) * ePhase (inner ℝ (x - p.1) p.2) * f p.1) (volume.prod volume) := by
          refine ((f.integrable (μ := volume)).norm.mul_prod hβk_int.norm).mono'
            (((β.continuous.comp ((continuous_const_smul _).comp continuous_snd)).aestronglyMeasurable.mul
              (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd)).aestronglyMeasurable).mul
              (f.continuous.comp continuous_fst).aestronglyMeasurable)
            (Eventually.of_forall fun ⟨y, ξ⟩ => by dsimp only; rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm])
        symm
        calc ∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * f y
            = ∫ y : Space d, ∫ ξ : Space d, β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ (x - y) ξ) * f y :=
              integral_congr_ae (Eventually.of_forall fun y => by
                dsimp only; rw [← hinv_βk (x - y)]; unfold invFourierTransform; rw [← integral_mul_const])
          _ = ∫ ξ : Space d, ∫ y : Space d, β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ (x - y) ξ) * f y :=
              MeasureTheory.integral_integral_swap hprod
          _ = f_k k x := by
              dsimp only [f_k]; unfold invFourierTransform fourierTransform
              refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
              dsimp only
              have hrew : (fun y : Space d => β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ (x - y) ξ) * f y) =
                  fun y => (β (((2 : ℝ) ^ (-k)) • ξ) * ePhase (inner ℝ x ξ)) * (f y * ePhase (-inner ℝ y ξ)) := by
                ext y; have hph : ePhase (inner ℝ (x - y) ξ) = ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ) := by
                  rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
                rw [hph]; ring
              rw [hrew, integral_const_mul]; ring
      rw [heq]; exact integrable_conv (psiDil_integrable (𝓕⁻ β) k) (f.integrable (μ := volume))
    -- Fourier transform of `f_k k` is `β (2^{-k} • ξ) * 𝓕 f ξ`
    have hfk_ft : ∀ k : ℤ, ∀ ξ : Space d,
        fourierTransform (f_k k) ξ = β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ := by
      intro k ξ
      have hs : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
      have hβk_int : Integrable (fun η : Space d => β (((2 : ℝ) ^ (-k)) • η)) volume :=
        (β.integrable (μ := volume)).comp_smul hs.ne'
      have hinv_βk : ∀ w : Space d, invFourierTransform (fun η => β (((2 : ℝ) ^ (-k)) • η)) w =
          psiDil (𝓕⁻ β) k w := fun w => by
        rw [invFourierTransform_comp_smul (fun η => β η) hs w]
        simp only [psiDil, invFourierTransform_eq_fourierInv]
        congr 1
        · rw [zpow_neg, inv_pow, inv_inv]
        · rw [zpow_neg, inv_inv]; exact (congrFun (SchwartzMap.fourierInv_coe β) _).symm
      have heq : f_k k = fun x => ∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * f y := by
        ext x
        have hprod : Integrable (fun p : Space d × Space d =>
            β (((2 : ℝ) ^ (-k)) • p.2) * ePhase (inner ℝ (x - p.1) p.2) * f p.1) (volume.prod volume) := by
          refine ((f.integrable (μ := volume)).norm.mul_prod hβk_int.norm).mono'
            (((β.continuous.comp ((continuous_const_smul _).comp continuous_snd)).aestronglyMeasurable.mul
              (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd)).aestronglyMeasurable).mul
              (f.continuous.comp continuous_fst).aestronglyMeasurable)
            (Eventually.of_forall fun ⟨y, η⟩ => by dsimp only; rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm])
        symm
        calc ∫ y : Space d, psiDil (𝓕⁻ β) k (x - y) * f y
            = ∫ y : Space d, ∫ η : Space d, β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ (x - y) η) * f y :=
              integral_congr_ae (Eventually.of_forall fun y => by
                dsimp only; rw [← hinv_βk (x - y)]; unfold invFourierTransform; rw [← integral_mul_const])
          _ = ∫ η : Space d, ∫ y : Space d, β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ (x - y) η) * f y :=
              MeasureTheory.integral_integral_swap hprod
          _ = f_k k x := by
              dsimp only [f_k]; unfold invFourierTransform fourierTransform
              refine integral_congr_ae (Eventually.of_forall fun η => ?_)
              dsimp only
              have hrew : (fun y : Space d => β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ (x - y) η) * f y) =
                  fun y => (β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ x η)) * (f y * ePhase (-inner ℝ y η)) := by
                ext y; have hph : ePhase (inner ℝ (x - y) η) = ePhase (inner ℝ x η) * ePhase (-inner ℝ y η) := by
                  rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
                rw [hph]; ring
              rw [hrew, integral_const_mul]; ring
      rw [heq, fourierTransform_conv_eq_mul (psiDil_integrable (𝓕⁻ β) k) (f.integrable (μ := volume)) ξ,
        fourierTransform_betaCheckDil β k ξ]
    -- Fixed `K`: remove spatial box truncation `R → ∞` via pointwise convergence + Fatou!
    have hK_bound : ∀ K : ℕ,
        eLorentzNorm (fun x : Space d => ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x)
          p q volume ≤
        ENNReal.ofReal C_fin * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
      intro K
      let 𝒬_R : ℕ → ℤ → Finset (Fin d → ℤ) := fun R _ =>
        Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)
      let g_kR : ℕ → ℤ → Space d → ℂ := fun R k u =>
        (⋃ ν ∈ 𝒬_R R k, dyadicCube d k ν).indicator (f_k k) u
      let F_R : ℕ → Space d → ℂ := fun R x =>
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_k k (y - u) * g_kR R k u
      have hFR_bd : ∀ R : ℕ, eLorentzNorm (F_R R) p q volume ≤
          ENNReal.ofReal C_fin * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := fun R =>
        hfin μ₀ hμ₀ ⟨Mμ, hMμ⟩ hμ_norm f K (𝒬_R R)
      have hFR_lim : ∀ x : Space d,
          Tendsto (fun R : ℕ => F_R R x) atTop
            (𝓝 (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x)) := by
        intro x
        have htend_sum : ∀ (s : Finset ℤ) (u : ℤ → ℕ → ℂ) (l : ℤ → ℂ),
            (∀ k ∈ s, Tendsto (u k) atTop (𝓝 (l k))) →
            Tendsto (fun R => ∑ k ∈ s, u k R) atTop (𝓝 (∑ k ∈ s, l k)) := by
          intro s u l h; induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
        refine htend_sum _ _ _ fun k _ => ?_
        have hgR_int : ∀ R : ℕ, Integrable (g_kR R k) volume := fun R =>
          (hfk_int k).indicator (MeasurableSet.biUnion (𝒬_R R k).countable_toSet fun _ _ => measurableSet_dyadicCubeL d _ _)
        have hFR_eq : ∀ R : ℕ,
            ∫ y : Space d, psiDil ψ k (x - y) * ∫ u : Space d, K_k k (y - u) * g_kR R k u =
            invFourierTransform (fun ξ => (fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 *
              part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (g_kR R k) ξ) x := fun R =>
          (conv_psi_Hk_fourier_eq part ψ μ₀ hμ₀ Mμ hMμ k (hgR_int R)).2 x
        have hlim_eq : invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x =
            invFourierTransform (fun ξ => (fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 *
              part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (f_k k) ξ) x := by
          unfold invFourierTransform
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [hfk_ft k ξ]
          by_cases hη0 : part.η (((2 : ℝ) ^ (-k)) • ξ) = 0
          · rw [hη0]; simp
          · have h1 := hβ_id (((2 : ℝ) ^ (-k)) • ξ) (subset_closure hη0)
            calc part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)
                = ((fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 * β (((2 : ℝ) ^ (-k)) • ξ)) *
                    (part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) := by
                  rw [h1, one_mul]
              _ = _ := by ring
        simp_rw [hFR_eq]; rw [hlim_eq]
        -- Pointwise convergence of `invFourierTransform` via `‖𝓕(g_kR R k) ξ - 𝓕(f_k k) ξ‖ ≤ ∫ ‖g_kR R k - f_k k‖ → 0`!
        have hL1_lim : Tendsto (fun R : ℕ => ∫ u : Space d, ‖g_kR R k u - f_k k u‖) atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = ∫ _u : Space d, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_integral_of_dominated_convergence (bound := fun u => ‖f_k k u‖)
            (fun R => ((hgR_int R).sub (hfk_int k)).norm.aestronglyMeasurable)
            (hfk_int k).norm
            (fun R => Eventually.of_forall fun u => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              by_cases hu : u ∈ ⋃ ν ∈ 𝒬_R R k, dyadicCube d k ν
              · simp [g_kR, hu]
              · simp [g_kR, hu])
            (Eventually.of_forall fun u => ?_)
          let ν₀ := cubeIndex d k u
          set R₀ : ℕ := Finset.univ.sup fun i : Fin d => (ν₀ i).natAbs
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨R₀, fun R hR => ?_⟩)
          have hmem : u ∈ ⋃ ν ∈ 𝒬_R R k, dyadicCube d k ν := by
            refine Set.mem_iUnion₂.mpr ⟨ν₀, ?_, mem_dyadicCube_cubeIndex d k u⟩
            simp only [𝒬_R, Fintype.mem_piFinset, Finset.mem_Icc]
            intro i
            have hle : (ν₀ i).natAbs ≤ R := le_trans (Finset.le_sup (f := fun j : Fin d => (ν₀ j).natAbs) (Finset.mem_univ i)) hR
            exact ⟨by omega, by omega⟩
          simp [g_kR, hmem]
        have hηk_cpt : HasCompactSupport (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ)) := by
          have hs_pos : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
          have h2k_pos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
          have hinv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (2 * (2 : ℝ) ^ k)) fun ξ hne => ?_
          have h := part.supp_annulus (subset_closure hne)
          simp only [Metric.mem_closedBall, dist_zero_right]
          have h1 := h.2.le; rw [norm_smul, Real.norm_of_nonneg hs_pos.le] at h1
          have := mul_le_mul_of_nonneg_left h1 h2k_pos.le
          rw [← mul_assoc, hinv, one_mul] at this; linarith
        have hMker_int : Integrable (fun ξ : Space d =>
            (fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 *
              part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖) volume := by
          have hηk_int : Integrable (fun ξ : Space d => part.η (((2 : ℝ) ^ (-k)) • ξ)) volume :=
            (part.smooth.continuous.comp (continuous_const_smul _)).integrable_of_hasCompactSupport hηk_cpt
          have hψb : ∀ ξ : Space d, ‖fourierTransform (fun w => ψ w) ξ‖ ≤ ∫ w : Space d, ‖ψ w‖ := fun ξ => by
            refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun w => ?_))
            dsimp only; rw [norm_mul, norm_ePhase, mul_one]
          refine (hηk_int.norm.const_mul (((∫ w : Space d, ‖ψ w‖) ^ 2) * max Mμ 0)).mono'
            (((((continuous_fourierTransform (ψ.integrable (μ := volume))).comp (continuous_const_smul _)).pow 2).aestronglyMeasurable.mul
              (part.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable).mul
              (hμ₀.comp continuous_norm.measurable).aestronglyMeasurable)
            (Eventually.of_forall fun ξ => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 : ‖fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 ≤ (∫ w : Space d, ‖ψ w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hψb (((2 : ℝ) ^ (-k)) • ξ)) 2
          have h2 : ‖μ₀ ‖ξ‖‖ ≤ max Mμ 0 := (hMμ ‖ξ‖).trans (le_max_left Mμ 0)
          have h3 : ‖fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 * ‖μ₀ ‖ξ‖‖ ≤
              (∫ w : Space d, ‖ψ w‖) ^ 2 * max Mμ 0 :=
            mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
          calc ‖fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 * ‖part.η (((2 : ℝ) ^ (-k)) • ξ)‖ * ‖μ₀ ‖ξ‖‖
              = (‖fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)‖ ^ 2 * ‖μ₀ ‖ξ‖‖) * ‖part.η (((2 : ℝ) ^ (-k)) • ξ)‖ := by ring
            _ ≤ ((∫ w : Space d, ‖ψ w‖) ^ 2 * max Mμ 0) * ‖part.η (((2 : ℝ) ^ (-k)) • ξ)‖ :=
                mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        -- Dominated convergence on `invFourierTransform`!
        have hft_bdd : ∀ (R : ℕ) (ξ : Space d), ‖fourierTransform (g_kR R k) ξ‖ ≤ ∫ u : Space d, ‖f_k k u‖ := fun R ξ => by
          refine (norm_integral_le_integral_norm _).trans ?_
          have hpt : ∀ u : Space d, ‖g_kR R k u * ePhase (-inner ℝ u ξ)‖ ≤ ‖f_k k u‖ := fun u => by
            rw [norm_mul, norm_ePhase, mul_one]
            by_cases hu : u ∈ ⋃ ν ∈ 𝒬_R R k, dyadicCube d k ν
            · simp [g_kR, hu]
            · simp [g_kR, hu]
          exact integral_mono ((hgR_int R).norm.congr (Eventually.of_forall fun u => by
            dsimp only; rw [norm_mul, norm_ePhase, mul_one])) (hfk_int k).norm hpt
        unfold invFourierTransform
        refine tendsto_integral_of_dominated_convergence
          (bound := fun ξ => ‖(fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 *
              part.η (((2 : ℝ) ^ (-k)) • ξ) * μ₀ ‖ξ‖‖ * ∫ u : Space d, ‖f_k k u‖)
          (fun R => (hMker_int.aestronglyMeasurable.mul (continuous_fourierTransform (hgR_int R)).aestronglyMeasurable).mul
            (continuous_ePhase.comp (continuous_const.inner continuous_id)).aestronglyMeasurable)
          (hMker_int.norm.mul_const _)
          (fun R => Eventually.of_forall fun ξ => by
            rw [norm_mul, norm_mul, norm_ePhase, mul_one]
            exact mul_le_mul_of_nonneg_left (hft_bdd R ξ) (norm_nonneg _))
          (Eventually.of_forall fun ξ => ?_)
        have hft_lim : Tendsto (fun R : ℕ => fourierTransform (g_kR R k) ξ) atTop (𝓝 (fourierTransform (f_k k) ξ)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_) hL1_lim
          unfold fourierTransform
          have hi1 : Integrable (fun u : Space d => g_kR R k u * ePhase (-inner ℝ u ξ)) volume :=
            (hgR_int R).norm.mono'
              ((hgR_int R).aestronglyMeasurable.mul
                (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable)
              (Eventually.of_forall fun u => by rw [norm_mul, norm_ePhase, mul_one])
          have hi2 : Integrable (fun u : Space d => f_k k u * ePhase (-inner ℝ u ξ)) volume :=
            (hfk_int k).norm.mono'
              ((hfk_int k).aestronglyMeasurable.mul
                (continuous_ePhase.comp (continuous_id.inner continuous_const).neg).aestronglyMeasurable)
              (Eventually.of_forall fun u => by rw [norm_mul, norm_ePhase, mul_one])
          rw [← integral_sub hi1 hi2]
          refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun u => ?_))
          dsimp only; rw [← sub_mul, norm_mul, norm_ePhase, mul_one]
        exact ((tendsto_const_nhds.mul hft_lim).mul_const _)
      exact eLorentzNorm_le_of_tendsto_ae hp q (Eventually.of_forall hFR_lim) hFR_bd
    -- Remove frequency truncation `K → ∞` via `hfreq_lim` + Fatou!
    exact eLorentzNorm_le_of_tendsto_ae hp q (Eventually.of_forall (hfreq_lim μ₀ hμ₀ ⟨Mμ, hMμ⟩ f)) hK_bound
  -- Now handle `L2 = ⊤`, `L2 = 0`, and `0 < L2 < ⊤`!
  by_cases htop : L2 = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_fin).ne']; exact le_top
  · by_cases hzero : L2 = 0
    · -- Every `H k` has `eLorentzNorm (H k) p q = 0`, so `H k = 0` everywhere, hence `radialMultiplierOp m₀ f = 0`!
      rw [hzero, mul_zero]
      unfold radialMultiplierOpNorm
      refine iSup_le fun f => iSup_le fun _ => ?_
      have hT0 : ∀ x : Space d, radialMultiplierOp m₀ f x = 0 := by
        intro x
        have hHk_zero : ∀ k : ℤ, ∀ z : Space d,
            invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z = 0 := by
          intro k
          obtain ⟨C_w, hC_w, hweak⟩ := eLorentzNorm_weak_le hp hq0
          have hlor0 : eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume = 0 :=
            le_antisymm ((le_iSup _ k).trans_eq hzero) zero_le
          have hw0 : eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p ⊤ volume = 0 :=
            le_antisymm ((hweak _ volume).trans (by rw [hlor0, mul_zero])) zero_le
          obtain ⟨H₀, hH₀_cont, _, hH_eq, _⟩ := radial_invFT_eq_profile hd part m₀ hm₀ M hM k
          have hH_cont : Continuous (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) := by
            have : invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) = fun z => H₀ ‖z‖ := funext hH_eq
            rw [this]; exact hH₀_cont.comp continuous_norm
          intro z
          by_contra hne
          have ht : 0 < ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2 :=
            half_pos (norm_pos_iff.mpr hne)
          have hopen : IsOpen {w : Space d | ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2 <
              ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) w‖} :=
            isOpen_lt continuous_const hH_cont.norm
          have hne_set : {w : Space d | ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2 <
              ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) w‖}.Nonempty :=
            ⟨z, half_lt_self (norm_pos_iff.mpr hne)⟩
          have hpos_vol : 0 < volume {w : Space d | ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2 <
              ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) w‖} :=
            hopen.measure_pos volume hne_set
          have hle0 : ENNReal.ofReal (‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2) *
              (volume {w : Space d | ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2 <
                ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) w‖}) ^ (1 / p) ≤ 0 := by
            rw [← hw0]; unfold eLorentzNorm
            rw [if_neg (by push Not; exact ⟨hp, ENNReal.top_ne_zero⟩), if_pos rfl]
            exact le_iSup₂_of_le (‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2)
              (Set.mem_Ioi.mpr ht) le_rfl
          have hpos_prod : 0 < ENNReal.ofReal (‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2) *
              (volume {w : Space d | ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) z‖ / 2 <
                ‖invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) w‖}) ^ (1 / p) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ht).ne' (ENNReal.rpow_pos_of_nonneg hpos_vol (by positivity)).ne'
          exact not_lt_of_ge hle0 hpos_prod
        have hpiece0 : ∀ k : ℤ,
            invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x = 0 := by
          intro k
          let f_k : Space d → ℂ := fun w =>
            invFourierTransform (fun ξ => β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ) w
          have hs : 0 < (2 : ℝ) ^ (-k) := zpow_pos (by norm_num) (-k)
          have hβk_int : Integrable (fun η : Space d => β (((2 : ℝ) ^ (-k)) • η)) volume :=
            (β.integrable (μ := volume)).comp_smul hs.ne'
          have hinv_βk : ∀ w : Space d, invFourierTransform (fun η => β (((2 : ℝ) ^ (-k)) • η)) w =
              psiDil (𝓕⁻ β) k w := fun w => by
            rw [invFourierTransform_comp_smul (fun η => β η) hs w]
            simp only [psiDil, invFourierTransform_eq_fourierInv]
            congr 1
            · rw [zpow_neg, inv_pow, inv_inv]
            · rw [zpow_neg, inv_inv]; exact (congrFun (SchwartzMap.fourierInv_coe β) _).symm
          have hfk_eq : f_k = fun w => ∫ y : Space d, psiDil (𝓕⁻ β) k (w - y) * f y := by
            ext w
            have hprod : Integrable (fun p : Space d × Space d =>
                β (((2 : ℝ) ^ (-k)) • p.2) * ePhase (inner ℝ (w - p.1) p.2) * f p.1) (volume.prod volume) := by
              refine ((f.integrable (μ := volume)).norm.mul_prod hβk_int.norm).mono'
                (((β.continuous.comp ((continuous_const_smul _).comp continuous_snd)).aestronglyMeasurable.mul
                  (continuous_ePhase.comp ((continuous_const.sub continuous_fst).inner continuous_snd)).aestronglyMeasurable).mul
                  (f.continuous.comp continuous_fst).aestronglyMeasurable)
                (Eventually.of_forall fun ⟨y, η⟩ => by dsimp only; rw [norm_mul, norm_mul, norm_ePhase, mul_one, mul_comm])
            symm
            calc ∫ y : Space d, psiDil (𝓕⁻ β) k (w - y) * f y
                = ∫ y : Space d, ∫ η : Space d, β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ (w - y) η) * f y :=
                  integral_congr_ae (Eventually.of_forall fun y => by
                    dsimp only; rw [← hinv_βk (w - y)]; unfold invFourierTransform; rw [← integral_mul_const])
              _ = ∫ η : Space d, ∫ y : Space d, β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ (w - y) η) * f y :=
                  MeasureTheory.integral_integral_swap hprod
              _ = f_k w := by
                  dsimp only [f_k]; unfold invFourierTransform fourierTransform
                  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
                  dsimp only
                  have hrew : (fun y : Space d => β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ (w - y) η) * f y) =
                      fun y => (β (((2 : ℝ) ^ (-k)) • η) * ePhase (inner ℝ w η)) * (f y * ePhase (-inner ℝ y η)) := by
                    ext y; have hph : ePhase (inner ℝ (w - y) η) = ePhase (inner ℝ w η) * ePhase (-inner ℝ y η) := by
                      rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
                    rw [hph]; ring
                  rw [hrew, integral_const_mul]; ring
          have hfk_int : Integrable f_k volume := by
            rw [hfk_eq]; exact integrable_conv (psiDil_integrable (𝓕⁻ β) k) (f.integrable (μ := volume))
          have hfk_ft : ∀ ξ : Space d, fourierTransform f_k ξ = β (((2 : ℝ) ^ (-k)) • ξ) * fourierTransform (fun y => f y) ξ := fun ξ => by
            rw [hfk_eq, fourierTransform_conv_eq_mul (psiDil_integrable (𝓕⁻ β) k) (f.integrable (μ := volume)) ξ,
              fourierTransform_betaCheckDil β k ξ]
          have hconv0 := (conv_psi_Hk_fourier_eq part ψ m₀ hm₀ M hM k hfk_int).2 x
          simp only [hHk_zero k, mul_zero, integral_zero, zero_mul] at hconv0
          rw [show invFourierTransform (fun ξ => part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ) x =
              invFourierTransform (fun ξ => (fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 *
                part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ * fourierTransform f_k ξ) x by
            unfold invFourierTransform
            refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
            dsimp only; rw [hfk_ft ξ]
            by_cases hη0 : part.η (((2 : ℝ) ^ (-k)) • ξ) = 0
            · rw [hη0]; simp
            · have h1 := hβ_id (((2 : ℝ) ^ (-k)) • ξ) (subset_closure hη0)
              calc part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)
                  = ((fourierTransform (fun w => ψ w) (((2 : ℝ) ^ (-k)) • ξ)) ^ 2 * β (((2 : ℝ) ^ (-k)) • ξ)) *
                      (part.η (((2 : ℝ) ^ (-k)) • ξ) * m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) := by
                    rw [h1, one_mul]
                _ = _ := by ring]
          exact hconv0.symm
        have hlim := hfreq_lim m₀ hm₀ ⟨M, hM⟩ f x
        simp only [hpiece0, Finset.sum_const_zero] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      have hlor0 : eLorentzNorm (radialMultiplierOp m₀ f) p q volume = 0 :=
        eLorentzNorm_eq_zero_of_meas_eq_zero fun t ht => by simp [hT0, not_lt.mpr ht.le]
      rw [hlor0, ENNReal.zero_div]
    · -- Main case: `0 < L2 < ⊤`. Rescale `μ₀ r := (s⁻¹ : ℂ) * m₀ r` with `s := L2.toReal > 0`!
      set s : ℝ := L2.toReal
      have hs_pos : 0 < s := ENNReal.toReal_pos hzero htop
      let μ₀ : ℝ → ℂ := fun r => ((s⁻¹ : ℝ) : ℂ) * m₀ r
      have hμ₀_m : Measurable μ₀ := measurable_const.mul hm₀
      have hμ₀_bdd : ∃ Mμ : ℝ, ∀ r : ℝ, ‖μ₀ r‖ ≤ Mμ :=
        ⟨s⁻¹ * max M 0, fun r => by
          simp only [μ₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
          exact mul_le_mul_of_nonneg_left ((hM r).trans (le_max_left _ _)) (inv_nonneg.mpr hs_pos.le)⟩
      have hμ₀_norm : ∀ k : ℤ,
          eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * μ₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume ≤ 1 := by
        intro k
        have heq : invFourierTransform (fun ξ => part.η ξ * μ₀ ((2 : ℝ) ^ k * ‖ξ‖)) =
            fun x => ((s⁻¹ : ℝ) : ℂ) * invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖)) x := by
          ext x; unfold invFourierTransform; rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only [μ₀]; ring)
        rw [heq, eLorentzNorm_const_mul _ _ hp q, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          ENNReal.ofReal_inv_of_pos hs_pos, ENNReal.ofReal_toReal htop]
        calc L2⁻¹ * eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ k * ‖ξ‖))) p q volume
            ≤ L2⁻¹ * L2 := mul_le_mul le_rfl (le_iSup (fun j : ℤ =>
                eLorentzNorm (invFourierTransform (fun ξ => part.η ξ * m₀ ((2 : ℝ) ^ j * ‖ξ‖))) p q volume) k) zero_le zero_le
          _ = 1 := ENNReal.inv_mul_cancel hzero htop
      unfold radialMultiplierOpNorm
      refine iSup_le fun f => iSup_le fun hf_pos => ?_
      have hf_fin : eLpNorm (fun x => f x) (ENNReal.ofReal p) volume ≠ ⊤ :=
        (f.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' volume).eLpNorm_ne_top
      have hTf_eq : radialMultiplierOp m₀ f = fun x => (s : ℂ) * radialMultiplierOp μ₀ f x := by
        ext x; unfold radialMultiplierOp invFourierTransform; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only [μ₀]
        have hsc : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
        calc m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)
            = ((s : ℂ) * ((s⁻¹ : ℝ) : ℂ)) * (m₀ ‖ξ‖ * fourierTransform (fun y => f y) ξ * ePhase (inner ℝ x ξ)) := by
              rw [hsc, one_mul]
          _ = _ := by ring
      have hTf_bd : eLorentzNorm (radialMultiplierOp m₀ f) p q volume ≤
          (ENNReal.ofReal C_fin * L2) * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by
        rw [hTf_eq, eLorentzNorm_const_mul _ _ hp q, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          ENNReal.ofReal_toReal htop]
        calc L2 * eLorentzNorm (radialMultiplierOp μ₀ f) p q volume
            ≤ L2 * (ENNReal.ofReal C_fin * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume) :=
              mul_le_mul le_rfl (hnorm_bound μ₀ hμ₀_m hμ₀_bdd hμ₀_norm f) zero_le zero_le
          _ = (ENNReal.ofReal C_fin * L2) * eLpNorm (fun x => f x) (ENNReal.ofReal p) volume := by ring
      exact ENNReal.div_le_of_le_mul hTf_bd


/-- **Sections 9.1–9.3 (`thm:lorentz`(i) main branch & `thm:seeger` main branch)**:
Given `ContinuousSphProp d` and `SigmaExpansionProp d`, establishes the complete
four-way Lorentz `L^p → L^{p, q}` equivalence (`L1 ≍ L2 ≍ L3 ≍ L4`) for all
`d ≥ 3`, `1 < p < pCrit d`, `p ≤ q ≤ ∞`, and recovers the `L^p` equivalence +
radial-restriction equivalence at `q = p`. -/
theorem thm_1_4_i_main_from_sph
    (d : ℕ) (hd : 3 ≤ d)
    (hSph : ContinuousSphProp d)
    (hSig : SigmaExpansionProp d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    ∀ (q : ℝ≥0∞), ENNReal.ofReal p ≤ q →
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
          L4 ≤ ENNReal.ofReal C * L1 := by
  intro q hq
  obtain ⟨C1, hC1, h1⟩ := bound_L1_le_L2 d hd hSph hSig p hp1 hpc part q hq
  obtain ⟨C2, hC2, h2⟩ := bound_L2_le_L3 d hd p hp1 hpc part g hg_ne q hq
  obtain ⟨C3, hC3, h3⟩ := bound_L3_le_L4 d hd hSig p hp1 hpc part g φ hφ_smooth hφ_cpt hφ_supp
    hφ_ne q hq
  obtain ⟨C4, hC4, h4⟩ := bound_L4_le_L1 d hd hSig p hp1 hpc φ hφ_smooth hφ_cpt hφ_supp
    hφ_ne q hq
  set C := max (max C1 C2) (max C3 C4)
  refine ⟨C, lt_of_lt_of_le hC1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro m₀ hm₀ hM
  have hC1' : ENNReal.ofReal C1 ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC2' : ENNReal.ofReal C2 ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) (le_max_left _ _))
  have hC3' : ENNReal.ofReal C3 ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC4' : ENNReal.ofReal C4 ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (h1 m₀ hm₀ hM).trans (mul_le_mul hC1' le_rfl zero_le zero_le)
  · exact (h2 m₀ hm₀ hM).trans (mul_le_mul hC2' le_rfl zero_le zero_le)
  · exact (h3 m₀ hm₀ hM).trans (mul_le_mul hC3' le_rfl zero_le zero_le)
  · exact (h4 m₀ hm₀ hM).trans (mul_le_mul hC4' le_rfl zero_le zero_le)

end

end ZeroLossLocalSmoothing.Proofs
