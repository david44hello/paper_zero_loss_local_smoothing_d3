-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.LocalSmoothing
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothingKernel
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothing
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Restricted strong estimate for the sequence of dual wave operators

The input pieces have the common majorant `1_E`. Their smoothings are controlled
on each frequency cube by the same maximal function. At each level, the small
Whitney cubes are counted once for a fixed frequency offset.
-/

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

private def waveVolConst (d : ℕ) : ℝ :=
  2 * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * 2 ^ d

private lemma waveVolConst_pos (d : ℕ) : 0 < waveVolConst d := by
  unfold waveVolConst
  have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1)
  positivity

private lemma waveBall_vol (d : ℕ) (hd : 1 ≤ d) (x : Space d × ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume.prod volume) (Metric.ball x r) ≤ ENNReal.ofReal (waveVolConst d * r ^ (d + 1)) := by
  refine (measure_mono ?_).trans (volume_stDist_le d hd x hr)
  intro z hz
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hz
  exact hz.le

/-- Level sets of the uncentered maximal density of `E`, with the normalization
by the radius raised to the space-time dimension. -/
private def waveMaxSet {d : ℕ} (E : Set (Space d × ℝ)) (t : ℝ) : Set (Space d × ℝ) :=
  ⋃ b ∈ {b : (Space d × ℝ) × ℝ | 0 < b.2 ∧
    ENNReal.ofReal (t * b.2 ^ (d + 1)) < (volume.prod volume) (Metric.ball b.1 b.2 ∩ E)},
      Metric.ball b.1 b.2

private lemma waveMaxSet_empty {d : ℕ} (hd : 1 ≤ d) (E : Set (Space d × ℝ)) {t : ℝ}
    (ht : waveVolConst d ≤ t) : waveMaxSet E t = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨b, ⟨hb, h⟩, _⟩ := Set.mem_iUnion₂.mp hz
  exact h.not_ge ((measure_mono Set.inter_subset_left).trans ((waveBall_vol d hd b.1 hb.le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht (by positivity)))))

private lemma waveMaxSet_weak {d : ℕ} (hd : 1 ≤ d) {E : Set (Space d × ℝ)}
    (hE : MeasurableSet E) (hfin : (volume.prod volume) E < ⊤) {t : ℝ} (ht : 0 < t) :
    (volume.prod volume) (waveMaxSet E t) ≤
      ENNReal.ofReal (waveVolConst d * 4 ^ (d + 1) / t) * (volume.prod volume) E := by
  let μ : Measure (Space d × ℝ) := volume.prod volume
  let B := {b : (Space d × ℝ) × ℝ | 0 < b.2 ∧
    ENNReal.ofReal (t * b.2 ^ (d + 1)) < μ (Metric.ball b.1 b.2 ∩ E)}
  have hr : ∀ b ∈ B, b.2 ≤ max 1 ((μ E).toReal / t) := by
    intro b hb
    rcases le_total b.2 1 with h | h
    · exact h.trans (le_max_left _ _)
    refine le_max_of_le_right ((le_div_iff₀ ht).mpr ?_)
    have hpow : b.2 ≤ b.2 ^ (d + 1) :=
      (pow_one b.2).symm.le.trans (pow_le_pow_right₀ h (by omega))
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left hpow ht.le).trans ?_
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin.ne).mp
      (hb.2.trans_le (measure_mono Set.inter_subset_right))).le
  obtain ⟨U, hUB, hdis, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball B Prod.fst Prod.snd _ hr 4 (by norm_num)
  have hc : U.Countable := hdis.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
    (fun b hb => ⟨b.1, Metric.mem_ball_self (hUB hb).1⟩)
  have hsub : waveMaxSet E t ⊆ ⋃ b ∈ U, Metric.ball b.1 (4 * b.2) := by
    intro z hz
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨b, hb, hab⟩ := hcover a ha
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hab hz⟩
  let C := waveVolConst d * 4 ^ (d + 1) / t
  have hV := waveVolConst_pos d
  have hC : 0 < C := by unfold C; positivity
  have hterm : ∀ b : U, μ (Metric.ball b.1.1 (4 * b.1.2)) ≤
      ENNReal.ofReal C * μ (Metric.ball b.1.1 b.1.2 ∩ E) := by
    intro b
    obtain ⟨hrb, hm⟩ := hUB b.property
    refine (waveBall_vol d hd b.1.1 (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul' le_rfl hm.le)
    rw [← ENNReal.ofReal_mul hC.le, mul_pow]
    unfold C
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  have hdisE : U.PairwiseDisjoint fun b => Metric.ball b.1 b.2 ∩ E :=
    fun _ ha _ hb hne => (hdis ha hb hne).mono Set.inter_subset_left Set.inter_subset_left
  refine (measure_mono hsub).trans ((measure_biUnion_le μ hc _).trans ((tsum_le_tsum hterm).trans ?_))
  rw [ENNReal.tsum_mul_left, ← measure_biUnion hc hdisE (fun _ _ => Metric.isOpen_ball.measurableSet.inter hE)]
  exact mul_le_mul' le_rfl (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right))

/-- The common indicator has no maximal levels above a fixed height. Below
that height the weak bound sums geometrically since `p > 1`. -/
private lemma waveMaxSet_lorentz {d : ℕ} (hd : 1 ≤ d) {A p : ℝ} (hA : 0 < A) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Set (Space d × ℝ), MeasurableSet E → (volume.prod volume) E < ⊤ →
      ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ j) *
        ((volume.prod volume) (waveMaxSet E (2 ^ j / A))) ^ (1 / p) ≤
          ENNReal.ofReal C * ((volume.prod volume) E) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hV := waveVolConst_pos d
  have he : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  obtain ⟨J, _, hJ⟩ := exists_mem_Ioc_zpow (mul_pos hV hA) (by norm_num : (1 : ℝ) < 2)
  let r : ℝ := 2 ^ (-(1 - 1 / p))
  have hr : r < 1 := by
    unfold r
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let B := waveVolConst d * 4 ^ (d + 1) * A
  let D := B ^ (1 / p) * ((2 : ℝ) ^ J) ^ (1 - 1 / p)
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / (1 - r), div_pos hD (sub_pos.mpr hr), fun E hE hfin => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume
  let F := fun j : ℤ => ENNReal.ofReal ((2 : ℝ) ^ j) *
    (μ (waveMaxSet E (2 ^ j / A))) ^ (1 / p)
  have hinj : Function.Injective (fun n : ℕ => J - (n : ℤ)) := by
    intro n m h; dsimp at h; omega
  have hs : Function.support F ⊆ Set.range (fun n : ℕ => J - (n : ℤ)) := by
    intro j hj
    by_cases h : j ≤ J
    · exact ⟨(J-j).toNat, by dsimp; omega⟩
    have hempty : waveMaxSet E (2 ^ j / A) = ∅ :=
      waveMaxSet_empty hd E ((le_div_iff₀ hA).mpr
        (hJ.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))
    apply False.elim
    apply hj
    simp only [F, hempty, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), mul_zero]
  have hterm : ∀ n : ℕ, F (J - n) ≤ ENNReal.ofReal (D * r ^ n) * (μ E) ^ (1 / p) := by
    intro n
    let t := (2 : ℝ) ^ (J - (n : ℤ))
    have ht : 0 < t := by unfold t; positivity
    have hw : μ (waveMaxSet E (t / A)) ≤ ENNReal.ofReal (B / t) * μ E := by
      rw [show B / t = waveVolConst d * 4 ^ (d + 1) / (t / A) by unfold B; field_simp]
      exact waveMaxSet_weak hd hE hfin (div_pos ht hA)
    refine (mul_le_mul' (le_refl (ENNReal.ofReal t))
      (ENNReal.rpow_le_rpow hw (one_div_pos.mpr hp0).le)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
      ← ENNReal.ofReal_mul ht.le]
    congr 2
    rw [Real.div_rpow hB.le ht.le]
    have heq : t ^ (1 - 1 / p) = ((2 : ℝ) ^ J) ^ (1 - 1 / p) * r ^ n := by
      unfold t r
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
        Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
        Real.rpow_neg (by norm_num), inv_pow, ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 - 1 / p)), ← Real.rpow_mul (by norm_num),
        mul_comm (n : ℝ)]
    unfold D
    rw [mul_assoc, ← heq, Real.rpow_sub ht, Real.rpow_one]
    ring
  change ∑' j, F j ≤ _
  rw [← hinj.tsum_eq hs]
  refine (tsum_le_tsum hterm).trans (le_of_eq ?_)
  have hr0 : 0 ≤ r := by unfold r; positivity
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one hr0 hr).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr, ← div_eq_mul_inv]

private lemma wavePiece_pt {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    {g : Space d × ℝ → ℂ} (hg_sm : StronglyMeasurable g) :
    let s := (2 : ℝ) ^ (k : ℤ)
    ∀ z : Space d × ℝ, ‖stPiece part k g z‖ₑ ≤
      ∫⁻ q : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1)) *
        ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ *
        ‖g q‖ₑ ∂(volume.prod volume) := by
  let μ : Measure (Space d × ℝ) := volume.prod volume
  intro s z
  unfold stPiece
  calc ‖∫ y : Space d, ∫ r : ℝ, _‖ₑ
      ≤ ∫⁻ y : Space d, ∫⁻ r : ℝ, ‖(((s ^ d : ℝ) : ℂ) * etaTildeKernel part (s • (z.1 - y)) *
          (((s * tempMollifier (s * (z.2 - r)) : ℝ) : ℂ))) * g (y, r)‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => eNorm_integral_le_lintegral_eNorm _)
    _ = ∫⁻ q : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1)) *
          ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ * ‖g q‖ₑ ∂μ := by
        have hm_q : Measurable fun q : Space d × ℝ => ENNReal.ofReal (s ^ (d + 1)) *
            ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ * ‖g q‖ₑ :=
          (measurable_const.mul (((etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp
            (continuous_const.sub continuous_fst))).mul (Complex.continuous_ofReal.comp
            (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_const.sub continuous_snd))))).measurable.eNorm).mul
            hg_sm.measurable.eNorm
        rw [lintegral_prod _ hm_q.aemeasurable]
        refine lintegral_congr fun y => lintegral_congr fun r => ?_
        rw [eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul, ← ofReal_norm ((s ^ d : ℝ) : ℂ),
          ← ofReal_norm ((s * tempMollifier (s * (z.2 - r)) : ℝ) : ℂ),
          ← ofReal_norm ((tempMollifier (s * (z.2 - r)) : ℝ) : ℂ),
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (mul_nonneg (by positivity) (tempMollifier_nonneg _)),
          Real.norm_of_nonneg (tempMollifier_nonneg _), pow_succ, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        ring

private lemma wavePiece_L1 {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    {g : Space d × ℝ → ℂ} {E : Set (Space d × ℝ)}
    (hg_sm : StronglyMeasurable g) (hE_m : MeasurableSet E) (hE_lt : (volume.prod volume) E < ⊤)
    (hg_le1 : ∀ z, ‖g z‖ ≤ 1) (hg_supp : ∀ z, z ∉ E → g z = 0) :
    ∫⁻ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ₑ ∂(volume.prod volume) < ⊤ := by
  let μ : Measure (Space d × ℝ) := volume.prod volume
  have hg_L1 : ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ ≤ μ E := by
    calc ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ = ∫⁻ z in E, ‖g z‖ₑ ∂μ := by
          rw [← lintegral_indicator hE_m]; refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ E
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hg_supp z hz, eNorm_zero]
      _ ≤ ∫⁻ _z in E, (1 : ℝ≥0∞) ∂μ := setLIntegral_mono' hE_m fun z _ => by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hg_le1 z)
      _ = μ E := by rw [setLIntegral_const, one_mul]
  let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
  have hK_lt : ∫⁻ u : Space d, ‖etaTildeKernel part u‖ₑ < ⊤ :=
    lintegral_enorm_schwartz_lt_top (etaTildeKernel part)
  have hphi_lt : ∫⁻ r : ℝ, ENNReal.ofReal (tempMollifier r) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal tempMollifier_integrable (Filter.Eventually.of_forall tempMollifier_nonneg),
      tempMollifier_integral, ENNReal.ofReal_one]
  -- Tonelli separates the integrals of the two kernels and the data.
  have hker_int : ∀ (q : Space d × ℝ),
      ∫⁻ z : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1)) *
        ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ ∂μ =
      ∫⁻ u : Space d, ‖etaTildeKernel part u‖ₑ := by
    intro ⟨y, r⟩
    have hm_all : Measurable fun z : Space d × ℝ =>
        ENNReal.ofReal (s ^ (d + 1)) * ‖etaTildeKernel part (s • (z.1 - y)) * (tempMollifier (s * (z.2 - r)) : ℂ)‖ₑ :=
      measurable_const.mul (((etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp
        (continuous_fst.sub continuous_const))).mul (Complex.continuous_ofReal.comp
        (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_snd.sub continuous_const))))).measurable.eNorm
    rw [lintegral_prod _ hm_all.aemeasurable]
    have hfactor : ∀ x : Space d, ∀ t : ℝ,
        ENNReal.ofReal (s ^ (d + 1)) * ‖etaTildeKernel part (s • (x - y)) * (tempMollifier (s * (t - r)) : ℂ)‖ₑ =
        (ENNReal.ofReal (s ^ d) * ‖etaTildeKernel part (s • (x - y))‖ₑ) *
          (ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * (t - r)))) := by
      intro x t
      rw [eNorm_mul, ← ofReal_norm (tempMollifier (s * (t - r)) : ℂ), Complex.norm_real,
        Real.norm_of_nonneg (tempMollifier_nonneg _), pow_succ, ENNReal.ofReal_mul (by positivity)]
      ring
    simp_rw [hfactor]
    have ht_int : ∫⁻ t : ℝ, ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * (t - r))) = 1 := by
      have hs_pos : 0 < s := by positivity
      have hm1 : Measurable fun u : ℝ => ENNReal.ofReal (tempMollifier (s * u)) :=
        ENNReal.continuous_ofReal.measurable.comp (tempMollifier_smooth.continuous.comp (continuous_const.mul continuous_id)).measurable
      have hm2 : Measurable fun u : ℝ => ENNReal.ofReal (tempMollifier u) :=
        ENNReal.continuous_ofReal.measurable.comp tempMollifier_smooth.continuous.measurable
      rw [lintegral_sub_right_eq_self (fun u => ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * u))) r,
        lintegral_const_mul _ hm1, lintegral_comp_mul_real hs_pos _ hm2,
        ← mul_assoc, ← ENNReal.ofReal_mul hs_pos.le, mul_inv_cancel₀ hs_pos.ne', ENNReal.ofReal_one, one_mul, hphi_lt]
    have hx_eq : ∀ x : Space d,
        ∫⁻ t : ℝ, (ENNReal.ofReal (s ^ d) * ‖etaTildeKernel part (s • (x - y))‖ₑ) *
          (ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * (t - r)))) =
        ENNReal.ofReal (s ^ d) * ‖etaTildeKernel part (s • (x - y))‖ₑ := by
      intro x
      have hm_t : Measurable fun t : ℝ => ENNReal.ofReal s * ENNReal.ofReal (tempMollifier (s * (t - r))) :=
        measurable_const.mul (ENNReal.continuous_ofReal.measurable.comp
          (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).measurable)
      rw [lintegral_const_mul _ hm_t, ht_int, mul_one]
    simp_rw [hx_eq]
    have hs_pos : 0 < s := by positivity
    have hm_u : Measurable fun u : Space d => ‖etaTildeKernel part (s • u)‖ₑ :=
      ((etaTildeKernel part).continuous.comp (continuous_const_smul s)).measurable.eNorm
    rw [lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (s ^ d) * ‖etaTildeKernel part (s • u)‖ₑ) y,
      lintegral_const_mul _ hm_u, lintegral_comp_smul_space d hs_pos _ (etaTildeKernel part).continuous.measurable.eNorm,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow,
      ENNReal.ofReal_one, one_mul]
  have hpt_z := wavePiece_pt part (k + 1) hg_sm
  have hm_zq : Measurable fun p : (Space d × ℝ) × (Space d × ℝ) =>
      ENNReal.ofReal (s ^ (d + 1)) *
        ‖etaTildeKernel part (s • (p.1.1 - p.2.1)) * (tempMollifier (s * (p.1.2 - p.2.2)) : ℂ)‖ₑ * ‖g p.2‖ₑ :=
    (measurable_const.mul (((etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp
      ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))).mul
      (Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp (continuous_const.mul
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))))).measurable.eNorm).mul
      (hg_sm.measurable.eNorm.comp measurable_snd)
  calc ∫⁻ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ₑ ∂μ
      ≤ ∫⁻ z : Space d × ℝ, ∫⁻ q : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1)) *
          ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ * ‖g q‖ₑ ∂μ ∂μ :=
        lintegral_mono hpt_z
    _ = ∫⁻ q : Space d × ℝ, (∫⁻ z : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1)) *
          ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ ∂μ) * ‖g q‖ₑ ∂μ := by
        rw [lintegral_lintegral_swap hm_zq.aemeasurable]
        refine lintegral_congr fun q => lintegral_mul_const _ (measurable_const.mul
          (((etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp
            (continuous_fst.sub continuous_const))).mul (Complex.continuous_ofReal.comp
            (tempMollifier_smooth.continuous.comp (continuous_const.mul (continuous_snd.sub continuous_const))))).measurable.eNorm)
    _ = (∫⁻ u : Space d, ‖etaTildeKernel part u‖ₑ) * ∫⁻ q : Space d × ℝ, ‖g q‖ₑ ∂μ := by
        simp_rw [hker_int]; exact lintegral_const_mul _ hg_sm.measurable.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hK_lt (hg_L1.trans_lt hE_lt)

private lemma waveShell_factor {d n : ℕ} {s D t C : ℝ} (hs : 0 < s) :
    s ^ (d + 1) * (C * ((2 : ℝ) ^ n) ^ (-((d : ℝ) + 2))) *
      (t * (D * 2 ^ n / s) ^ (d + 1)) =
    C * D ^ (d + 1) * t * ((1 : ℝ) / 2) ^ n := by
  have hex : (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) := by push_cast; rfl
  rw [hex, Real.rpow_neg (by positivity), Real.rpow_natCast,
    show d + 2 = (d + 1)+1 from rfl, pow_succ ((2 : ℝ) ^ n) (d + 1),
    div_pow, mul_pow, div_pow, one_pow]
  field_simp

private lemma waveBall_iff {d : ℕ} {q z : Space d × ℝ} {r : ℝ} :
    q ∈ Metric.ball z r ↔ stDist q z < r := by
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq]; rfl

/-- A point outside the common maximal level controls the smoothing at every
point of its frequency cube. This uses only the majorant, so the input can vary
with the frequency. -/
private lemma wavePiece_maximal (d : ℕ) (hd : 1 ≤ d) (part : RadialDyadicPartition d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (g : Space d × ℝ → ℂ) (E : Set (Space d × ℝ)),
      StronglyMeasurable g → MeasurableSet E → (∀ z, ‖g z‖ ≤ 1) → (∀ z, z ∉ E → g z = 0) →
      ∀ (t : ℝ), 0 < t → ∀ (ν : STIdx d) (z w : Space d × ℝ),
        z ∈ stCube d k ν → w ∈ stCube d k ν → w ∉ waveMaxSet E t →
        ‖stPiece part k g z‖ ≤ A * t := by
  obtain ⟨C, _, hC, _, hdec, _, _⟩ := stKernel_bounds d part
  let D := 2 + Real.sqrt d
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C * D ^ (d + 1) * 2, by positivity, ?_⟩
  intro k g E hg hE h1 hsupp t ht ν z w hz hw hlow
  let μ : Measure (Space d × ℝ) := volume.prod volume
  let s := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by unfold s; positivity
  let R : ℕ → ℝ := fun n => D * 2 ^ n / s
  let K := fun q : Space d × ℝ => ENNReal.ofReal (s ^ (d + 1)) *
    ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ * ‖g q‖ₑ
  let S : ℕ → Set (Space d × ℝ) := fun n =>
    {q | (2 : ℝ) ^ n ≤ 1 + s * stDist z q ∧ 1 + s * stDist z q < 2 ^ (n + 1)} ∩ E
  have hcov : E ⊆ ⋃ n, S n := by
    intro q hq
    have h : 1 ≤ 1 + s * stDist z q := le_add_of_nonneg_right (mul_nonneg hs.le (stDist_nonneg _ _))
    obtain ⟨n, hn⟩ := exists_nat_pow_near h (by norm_num : (1 : ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨n, hn, hq⟩
  have hvol : ∀ n, μ (S n) ≤ ENNReal.ofReal (t * (R n) ^ (d + 1)) := by
    intro n
    have hR : 0 < R n := by unfold R; positivity
    have hwB : w ∈ Metric.ball z (R n) := by
      rw [waveBall_iff]
      refine (stDist_le_of_mem_stCube d hd hw hz).trans_lt ?_
      rw [zpow_neg, ← div_eq_mul_inv]
      refine (div_lt_div_iff_of_pos_right hs).mpr ?_
      exact (show Real.sqrt d < D by unfold D; linarith).trans_le
        (le_mul_of_one_le_right hD.le (one_le_pow₀ (by norm_num)))
    have hsub : S n ⊆ Metric.ball z (R n) ∩ E := by
      rintro q ⟨⟨_, hq⟩, hE'⟩
      refine ⟨waveBall_iff.mpr ?_, hE'⟩
      rw [stDist_comm, show R n = D * 2 ^ n / s from rfl, lt_div_iff₀ hs, mul_comm (stDist _ _)]
      rw [pow_succ'] at hq
      exact (show s * stDist z q < 2 * 2 ^ n by linarith).trans_le
        (mul_le_mul_of_nonneg_right (by unfold D; exact le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (by positivity))
    refine (measure_mono hsub).trans (not_lt.mp fun h => hlow ?_)
    exact Set.mem_iUnion₂.mpr ⟨(z, R n), ⟨hR, h⟩, hwB⟩
  have hterm : ∀ n, ∫⁻ q in S n, K q ∂μ ≤
      ENNReal.ofReal (C * D ^ (d + 1) * t * ((1 : ℝ) / 2) ^ n) := by
    intro n
    have hc : Continuous fun q : Space d × ℝ => 1 + s * stDist z q :=
      continuous_const.add (continuous_const.mul (((continuous_const.sub continuous_fst).norm).max
        ((continuous_const.sub continuous_snd).abs)))
    have hm : MeasurableSet (S n) :=
      ((measurableSet_le measurable_const hc.measurable).inter
       (measurableSet_lt hc.measurable measurable_const)).inter hE
    let B := s ^ (d + 1) * (C * ((2 : ℝ) ^ n) ^ (-((d : ℝ) + 2)))
    have hK : ∀ q ∈ S n, K q ≤ ENNReal.ofReal B := by
      intro q hq
      have hsc : stDist (s • (z.1 - q.1), s * (z.2 - q.2)) (0, 0) = s * stDist z q := by
        unfold stDist; simp only [sub_zero, norm_smul, abs_mul, Real.norm_of_nonneg hs.le, abs_of_pos hs]
        exact (mul_max_of_nonneg _ _ hs.le).symm
      have hdec' := hdec (s • (z.1 - q.1)) (s * (z.2 - q.2))
      rw [hsc] at hdec'
      have hgg : ‖g q‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h1 q)
      unfold K B
      refine (mul_le_mul' le_rfl hgg).trans ?_
      rw [mul_one, ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hdec'.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
          hq.1.1 (neg_nonpos.mpr (by positivity))) hC.le)))
    calc ∫⁻ q in S n, K q ∂μ
        ≤ ∫⁻ _q in S n, ENNReal.ofReal B ∂μ := setLIntegral_mono' hm hK
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (t * (R n) ^ (d + 1)) := by
        rw [setLIntegral_const]; exact mul_le_mul' le_rfl (hvol n)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by unfold B; positivity)]
        exact congrArg ENNReal.ofReal (waveShell_factor hs)
  have hrest : ∫⁻ q, K q ∂μ = ∫⁻ q in E, K q ∂μ := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq]; simp only [K, hsupp q hq, eNorm_zero, mul_zero]
  have hpt : ‖stPiece part k g z‖ₑ ≤ ∫⁻ q, K q ∂μ := wavePiece_pt part k hg z
  rw [hrest, ← ofReal_norm] at hpt
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hpt.trans
    ((lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ((tsum_le_tsum hterm).trans ?_))))
  have hsum := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum.mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Choose a height from the supremum of the smoothing on a frequency cube.
The entire cube then lies in the corresponding common maximal level. -/
private lemma waveAssignLevel {d : ℕ} (hd : 1 ≤ d)
    {E Q : Set (Space d × ℝ)} {A : ℝ} (hA : 0 < A) {f : Space d × ℝ → ℂ}
    (hmax : ∀ t : ℝ, 0 < t → ∀ z w, z ∈ Q → w ∈ Q → w ∉ waveMaxSet E t → ‖f z‖ ≤ A * t)
    (hact : ∃ z ∈ Q, f z ≠ 0) :
    ∃ j : ℤ, Q ⊆ waveMaxSet E ((2 : ℝ) ^ j / A) ∧ ∀ z ∈ Q, ‖f z‖ ≤ 2 * 2 ^ j := by
  let S := (fun z => ‖f z‖) '' Q
  have hb : BddAbove S := by
    refine ⟨A * waveVolConst d, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmax _ (waveVolConst_pos d) z z hz hz (by rw [waveMaxSet_empty hd E le_rfl]; simp)
  obtain ⟨x, hx, hne⟩ := hact
  have hxS : ‖f x‖ ∈ S := ⟨x, hx, rfl⟩
  have hpos := (norm_pos_iff.mpr hne).trans_le (le_csSup hb hxS)
  obtain ⟨j, hlo, hhi⟩ := exists_mem_Ioc_zpow hpos (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, ?_, ?_⟩
  · intro w hw
    by_contra h
    obtain ⟨_, ⟨z, hz, rfl⟩, hl⟩ := exists_lt_of_lt_csSup ⟨_, hxS⟩ hlo
    have hle := hmax _ (by positivity) z w hz hw h
    rw [mul_div_cancel₀ _ hA.ne'] at hle
    exact hl.not_ge hle
  · intro z hz
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] at hhi
    exact (le_csSup hb (show ‖f z‖ ∈ S from ⟨z, hz, rfl⟩)).trans hhi

private lemma waveNorm_support {d : ℕ} (p : ℝ≥0∞)
    {S : Set (Space d × ℝ)} (hS : MeasurableSet S) {f : Space d × ℝ → ℂ}
    (hf : StronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z, ‖f z‖ ≤ M) (hs : ∀ z, f z ≠ 0 → z ∈ S) :
    eLpNorm f p (volume.prod volume) ≤
      ENNReal.ofReal M * ((volume.prod volume) S) ^ (1 / p.toReal) := by
  have hpt : ∀ z, ‖f z‖ ≤ S.indicator (fun _ => M) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hbd z
    · rw [Set.indicator_of_notMem hz, not_ne_iff.mp (mt (hs z) hz), norm_zero]
  refine (eLpNorm_mono_real hf.aestronglyMeasurable hpt).trans ?_
  simpa only [← ofReal_norm, Real.norm_of_nonneg hM] using
    (eLpNorm_indicator_const_le (μ := volume.prod volume) M p hS.nullMeasurableSet)

/-- With side `2^(-m)`, use the effective scale `max m 0`. The large-cube
estimate has the same form as the small-cube estimate at effective scale zero. -/
private lemma waveCube_L1 (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (m : ℤ) (ν : STIdx d) (f : Space d × ℝ → ℂ) (M : ℝ),
      1 ≤ k → m ≤ (k : ℤ) → StronglyMeasurable f → 0 ≤ M → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, f z ≠ 0 → z ∈ stCube d m ν ∧ z.2 ∈ Icc (99 / 100 : ℝ) (201 / 100)) →
      eLpNorm (tildeHalfWaveOp part k f) 1 volume ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ (max m 0 : ℤ)) ^ (((d : ℝ) - 1) / 2)) *
          ENNReal.ofReal M * (volume.prod volume) (stCube d m ν) := by
  obtain ⟨Cs, Cl, hCs, hCl, hsmall, hlarge⟩ := tildeHalfWaveOp_L1_single_cube d hd part
  refine ⟨max Cs Cl, by positivity, fun k m ν f M hk hm hf hM hbd hs => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume
  let V := μ (stCube d m ν)
  let c := max Cs Cl * ((2 : ℝ) ^ (max m 0 : ℤ)) ^ (((d : ℝ) - 1) / 2)
  have hL : eLpNorm (tildeHalfWaveOp part k f) 1 volume ≤
      ENNReal.ofReal c * V ^ (1 / 2 : ℝ) * eLpNorm f 2 μ := by
    by_cases hm0 : m ≤ 0
    · refine (hlarge k m ν f hk hm0 hf ⟨M, hbd⟩ hs).trans ?_
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      simp only [c, max_eq_right hm0, zpow_zero, Real.one_rpow, mul_one, le_max_iff, le_refl, or_true]
    · refine (hsmall k m ν f hk (by omega) hm hf ⟨M, hbd⟩ hs).trans ?_
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      unfold c
      rw [max_eq_left (by omega : 0 ≤ m)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 := waveNorm_support 2 (stCube_measurableSet d m ν) hf hM hbd (fun z h => (hs z h).1)
  rw [ENNReal.toReal_ofNat] at h2
  refine hL.trans ((mul_le_mul' le_rfl h2).trans (le_of_eq ?_))
  change ENNReal.ofReal c * V ^ (1 / 2 : ℝ) * (ENNReal.ofReal M * V ^ (1 / 2 : ℝ)) =
    ENNReal.ofReal c * ENNReal.ofReal M * V
  rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]

/-- Interpolating a fixed offset cancels the frequency weight. Only the
geometric factor in the offset remains. -/
private lemma waveOffset_interp {d : ℕ} {p p₁ θ a b c A B M K : ℝ} {V : ℝ≥0∞} (n : ℕ)
    (hp : 1 < p) (hpp : p < p₁) (hA : 0 < A) (hB : 0 < B)
    (hθ : θ = (1 / p - 1 / p₁) / (1 - 1 / p₁))
    (hθ0 : 0 < θ) (hθ1 : 0 < 1 - θ) (hvol : θ + (1 - θ) / p₁ = 1 / p)
    (hexp : θ * (-c + a) + (1 - θ) * (b - c) = 0)
    {F : Space d → ℂ} (hF : StronglyMeasurable F)
    (hL : eLpNorm F 1 volume ≤ ENNReal.ofReal (A * 2 ^ ((K - n) * a)) * ENNReal.ofReal M * V)
    (hH : eLpNorm F (ENNReal.ofReal p₁) volume ≤
      ENNReal.ofReal (B * 2 ^ (K * b)) * (ENNReal.ofReal M * V ^ (1 / p₁))) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(K * c))) * eLpNorm F (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (A ^ θ * B ^ (1 - θ) * ((2 : ℝ) ^ (-(θ * a))) ^ n * M) * V ^ (1 / p) := by
  have hi := eLpNorm_interp_one_p1 hp hpp hF
  change eLpNorm F (ENNReal.ofReal p) volume ≤
    eLpNorm F 1 volume ^ ((1 / p - 1 / p₁) / (1 - 1 / p₁)) *
    eLpNorm F (ENNReal.ofReal p₁) volume ^ (1 - (1 / p - 1 / p₁) / (1 - 1 / p₁)) at hi
  rw [← hθ] at hi
  rw [mul_assoc] at hL
  refine (mul_le_mul' le_rfl (hi.trans (mul_le_mul' (ENNReal.rpow_le_rpow hL hθ0.le)
    (ENNReal.rpow_le_rpow hH hθ1.le)))).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hθ1.le, ENNReal.mul_rpow_of_nonneg _ _ hθ1.le,
    ← ENNReal.rpow_mul]
  have hrearr : ∀ w x y m m' u v : ℝ≥0∞,
      w * ((x * (m * u)) * (y * (m' * v))) = w * x * y * (m * m') * (u * v) := by
    intros; ring
  rw [hrearr, ← ENNReal.rpow_add_of_nonneg _ _ hθ0.le hθ1.le,
    show θ + (1 - θ) = 1 by ring, ENNReal.rpow_one,
    ← ENNReal.rpow_add_of_nonneg _ _ hθ0.le (mul_nonneg (one_div_pos.mpr (by linarith : 0 < p₁)).le hθ1.le),
    show θ + 1 / p₁ * (1 - θ) = 1 / p by rw [mul_comm (1 / p₁), mul_one_div]; exact hvol,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ1.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have he : -(K * c) + ((K - n) * a) * θ + K * b * (1 - θ) = -(θ * a) * n := by
    linear_combination K * hexp
  rw [Real.mul_rpow hA.le (by positivity), Real.mul_rpow hB.le (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(θ * a))), ← Real.rpow_mul (by norm_num)]
  have hpow := congrArg (fun x : ℝ => (2 : ℝ) ^ x) he
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)] at hpow
  rw [← hpow]
  congr 2
  ring

private lemma waveKernel_integrable {d : ℕ} (part : RadialDyadicPartition d)
    (k : ℕ) (x : Space d) {f : Space d × ℝ → ℂ} (hf : Integrable f (volume.prod volume)) :
    Integrable (fun z : Space d × ℝ => tildeWaveKernel part (k + 1) (x - z.1) z.2 * f z)
      (volume.prod volume) := by
  obtain ⟨M_K, _, hMK⟩ := tildeWaveKernel_bounded part (k + 1)
  have hker_sm : StronglyMeasurable fun z : Space d × ℝ => tildeWaveKernel part (k + 1) (x - z.1) z.2 := by
    unfold tildeWaveKernel invFourierTransform
    have hb_c : Continuous (bumpAnnulus part) := by
      unfold bumpAnnulus
      exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
        (part.smooth.continuous.comp (continuous_const_smul _))).add
        (part.smooth.continuous.comp (continuous_const_smul _))
    have hinner : Continuous fun p : (Space d × ℝ) × Space d =>
        (ePhase (-(p.1.2 * ‖p.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • p.2)) *
          ePhase (inner ℝ (x - p.1.1) p.2) :=
      ((continuous_ePhase.comp ((continuous_snd.comp continuous_fst).mul continuous_snd.norm).neg).mul
        (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
        (continuous_ePhase.comp (continuous_inner.comp
          ((continuous_const.sub (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))
    exact hinner.stronglyMeasurable.integral_prod_right'
  exact (hf.norm.const_mul M_K).mono'
    (hker_sm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK _ _) (norm_nonneg _))

set_option maxHeartbeats 800000 in
/-- Restricted strong form of the sequence estimate in the proof of Theorem 1.2(i).
The entry `g k` is paired with the frequency `k + 1`. -/
private lemma waveRestricted (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (part : RadialDyadicPartition d) :
    ∀ p : ℝ, 1 < p → p < pCrit d →
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → Space d × ℝ → ℂ) (E : Set (Space d × ℝ)),
      (∀ k, StronglyMeasurable (g k)) → MeasurableSet E → (volume.prod volume) E < ⊤ →
      (∀ k z, ‖g k z‖ ≤ 1) → (∀ k z, z ∉ E → g k z = 0) →
      (∃ R : ℝ, 0 < R ∧ ∀ k y s, g k (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
      ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
          (fun k => dualWaveOp part (k + 1) (g k)) ≤
        ENNReal.ofReal C * ((volume.prod volume) E) ^ (1 / p) := by
  intro p hp1 hpc
  have hd1 : 1 ≤ d := by omega
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  -- Choose `p₁ = (p + pCrit d) / 2 ∈ (p, pCrit d)` and interpolation parameter `θ ∈ (0, 1)`
  let p₁ : ℝ := (p + pCrit d) / 2
  have hpp1 : p < p₁ := by dsimp only [p₁]; linarith
  have hp1_1 : 1 < p₁ := hp1.trans hpp1
  have hp1_c : p₁ < pCrit d := by dsimp only [p₁]; linarith
  have hp1_0 : 0 < p₁ := by linarith
  let θ : ℝ := (1 / p - 1 / p₁) / (1 - 1 / p₁)
  have hden : 0 < 1 - 1 / p₁ := by
    have : 1 / p₁ < 1 := (div_lt_one hp1_0).mpr hp1_1; linarith
  have hθ_pos : 0 < θ := div_pos (by linarith [one_div_lt_one_div_of_lt hp0 hpp1]) hden
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one hden]
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1; linarith
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  let q : ℝ := Real.conjExponent p
  let q₁ : ℝ := Real.conjExponent p₁
  have hq_inv : 1 / q = 1 - 1 / p := by
    dsimp only [q]; unfold Real.conjExponent
    have hp_sub : p - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp [hp0.ne', hp_sub]
  have hq1_inv : 1 / q₁ = 1 - 1 / p₁ := by
    dsimp only [q₁]; unfold Real.conjExponent
    have hp1_sub : p₁ - 1 ≠ 0 := (sub_pos.mpr hp1_1).ne'
    field_simp [hp1_0.ne', hp1_sub]
  have hθ_id : θ + (1 - θ) / p₁ = 1 / p := by
    dsimp only [θ]
    have hp1_sub : p₁ - 1 ≠ 0 := (sub_pos.mpr hp1_1).ne'
    have hden_eq : 1 - 1 / p₁ = (p₁ - 1) / p₁ := by field_simp [hp1_0.ne']
    rw [hden_eq]; field_simp [hp0.ne', hp1_0.ne', hp1_sub]; ring
  -- The powers of the frequency cancel after interpolation.
  have hexp_sm : θ * (-sPlus d q + ((d : ℝ) - 1) / 2) + (1 - θ) * (sPlus d q₁ - sPlus d q) = 0 := by
    unfold sPlus
    have h1 : (d : ℝ) / q = (d : ℝ) * (1 - 1 / p) := by rw [div_eq_mul_inv, ← one_div, hq_inv]
    have h2 : (d : ℝ) / q₁ = (d : ℝ) * (1 - 1 / p₁) := by rw [div_eq_mul_inv, ← one_div, hq1_inv]
    rw [h1, h2]
    have h4 : (1 - θ) * ((d : ℝ) * (1 - 1 / p₁)) = (d : ℝ) * (1 - θ) - (d : ℝ) * ((1 - θ) / p₁) := by ring
    have h5 : (d : ℝ) * ((1 - θ) / p₁) = (d : ℝ) * (1 / p - θ) := by
      rw [show (1 - θ) / p₁ = 1 / p - θ by linarith]
    linarith [h4, h5]
  obtain ⟨C_sing, hC_sing_pos, hsingle⟩ := lem_ls_single d hd part p₁ hp1_1 hp1_c (hCont p₁ hp1_1 hp1_c)

  obtain ⟨C_cube, hC_cube_pos, hL1_cube⟩ := waveCube_L1 d hd part
  obtain ⟨A, hA, hmax⟩ := wavePiece_maximal d hd1 part
  obtain ⟨C_max, hC_max_pos, hmax_lor⟩ := waveMaxSet_lorentz hd1 hA hp1
  -- Geometric decay in the offset
  let α : ℝ := θ * (((d : ℝ) - 1) / 2)
  have hα_pos : 0 < α := mul_pos hθ_pos (by linarith)
  let r_decay : ℝ := (2 : ℝ) ^ (-α)
  have hr_decay_lt1 : r_decay < 1 := by
    dsimp only [r_decay]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

  set C_base : ℝ := C_cube ^ θ * C_sing ^ (1 - θ) * 2 with hCbase
  set C_level : ℝ := C_base / (1 - r_decay) with hClevel
  set C_tot : ℝ := C_level * C_max with hCtot
  have hCbase_pos : 0 < C_base := by positivity
  have hClevel_pos : 0 < C_level := div_pos hCbase_pos (by linarith)
  refine ⟨C_tot, by positivity, fun g E hg_sm hE_m hE_lt hg_le1 hg_supp ⟨R, hR, hg_Rsupp⟩ => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume

  let O := fun j : ℤ => waveMaxSet E ((2 : ℝ) ^ j / A)
  have hO_lt : ∀ j : ℤ, μ (O j) < ⊤ := fun j =>
    (waveMaxSet_weak hd1 hE_m hE_lt (show 0 < (2 : ℝ) ^ j / A by positivity)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_lt)
  have hgk_int : ∀ k : ℕ, Integrable (stPiece part (k + 1) (g k)) μ := fun k =>
    ⟨(stronglyMeasurable_stPiece part (k + 1) (hg_sm k)).aestronglyMeasurable,
      wavePiece_L1 part k (hg_sm k) hE_m hE_lt (hg_le1 k) (hg_supp k)⟩

  -- Maximal dyadic cubes contained in O j are disjoint, with total volume at most μ (O j).
  classical
  let Pj : ℤ → ℤ → STIdx d → Prop := fun j m ν => stCube d m ν ⊆ O j
  have hm₀_j : ∀ j : ℤ, ∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ → ∀ ν : STIdx d, ¬ Pj j m ν := by
    intro j
    obtain ⟨n0, hn0⟩ := exists_nat_gt (μ (O j)).toReal
    refine ⟨-(n0 : ℤ), fun m hm ν hP => ?_⟩
    have hgt : μ (O j) < μ (stCube d m ν) := by
      rw [show μ (stCube d m ν) = _ from volume_stCube d m ν,
        ← ENNReal.ofReal_toReal (hO_lt j).ne]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      have h1 : (n0 : ℝ) ≤ (2 : ℝ) ^ n0 := by exact_mod_cast (Nat.lt_two_pow_self (n := n0)).le
      have h2 : (2 : ℝ) ^ (n0 : ℤ) ≤ (2 : ℝ) ^ (-m) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_natCast] at h2
      have h3 : (2 : ℝ) ^ (-m) ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-m) := one_le_zpow₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (-m) = ((2 : ℝ) ^ (-m)) ^ 1 := (pow_one _).symm
          _ ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := pow_le_pow_right₀ hge1 (by omega)
      linarith
    exact hgt.not_ge (measure_mono hP)
  let 𝒲 : ℤ → Set (ℤ × STIdx d) := fun j => {W : ℤ × STIdx d | IsMaxCube (Pj j) W.1 W.2}
  have h𝒲_disj : ∀ j : ℤ, Pairwise (fun W₁ W₂ : 𝒲 j =>
      Disjoint (stCube d W₁.1.1 W₁.1.2) (stCube d W₂.1.1 W₂.1.2)) :=
    fun j W₁ W₂ hne => isMaxCube_disjoint W₁.2 W₂.2 (fun h => hne (Subtype.ext h))
  have h𝒲_vol : ∀ j : ℤ, ∑' W : 𝒲 j, μ (stCube d W.1.1 W.1.2) ≤ μ (O j) := by
    intro j
    have : Countable (𝒲 j) := Subtype.countable
    rw [← measure_iUnion (h𝒲_disj j) (fun W => stCube_measurableSet d W.1.1 W.1.2)]
    exact measure_mono (Set.iUnion_subset fun W => W.2.1)
  -- Only finitely many of these cubes can contain a given frequency scale.
  have h𝒲_fin : ∀ (j : ℤ) (k : ℕ), ({W : 𝒲 j | W.1.1 ≤ ((k + 1 : ℕ) : ℤ)} : Set (𝒲 j)).Finite := by
    intro j k
    have hlt_top : ∑' W : 𝒲 j, μ (stCube d W.1.1 W.1.2) < ⊤ :=
      (h𝒲_vol j).trans_lt (hO_lt j)
    have hsbl : Summable (fun W : 𝒲 j => (μ (stCube d W.1.1 W.1.2)).toReal) :=
      ENNReal.summable_toReal hlt_top.ne
    let c : ℝ := ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ (d + 1)
    have hc_pos : 0 < c := by positivity
    have hev : ∀ᶠ W : 𝒲 j in Filter.cofinite, (μ (stCube d W.1.1 W.1.2)).toReal < c :=
      hsbl.tendsto_cofinite_zero.eventually (gt_mem_nhds hc_pos)
    have hsub : {W : 𝒲 j | W.1.1 ≤ ((k + 1 : ℕ) : ℤ)} ⊆
        {W : 𝒲 j | ¬ ((μ (stCube d W.1.1 W.1.2)).toReal < c)} := by
      intro W hW hlt
      have hWle : W.1.1 ≤ ((k + 1 : ℕ) : ℤ) := hW
      have hge : c ≤ (μ (stCube d W.1.1 W.1.2)).toReal := by
        rw [show μ (stCube d W.1.1 W.1.2) = ENNReal.ofReal (((2 : ℝ) ^ (-W.1.1)) ^ (d + 1)) from volume_stCube d _ _,
          ENNReal.toReal_ofReal (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (zpow_le_zpow_right₀ (by norm_num) (by omega)) _
      exact not_lt.mpr hge hlt
    exact (Filter.eventually_cofinite.mp hev).subset hsub

  let active : ℕ → STIdx d → Prop := fun k ν =>
    ∃ z ∈ stCube d ((k + 1 : ℕ) : ℤ) ν, stPiece part (k + 1) (g k) z ≠ 0
  have hassign_ex : ∀ (k : ℕ) (ν : STIdx d), active k ν →
      ∃ j : ℤ, Pj j ((k + 1 : ℕ) : ℤ) ν ∧ ∀ z ∈ stCube d ((k + 1 : ℕ) : ℤ) ν,
        ‖stPiece part (k + 1) (g k) z‖ ≤ 2 * 2 ^ j :=
    fun k ν => waveAssignLevel hd1 hA
      (fun t ht => hmax (k + 1) (g k) E (hg_sm k) hE_m (hg_le1 k) (hg_supp k) t ht ν)
  let assignJ : ℕ → STIdx d → ℤ := fun k ν =>
    if h : active k ν then (hassign_ex k ν h).choose else 0
  have hassignJ_spec : ∀ (k : ℕ) (ν : STIdx d), active k ν →
      Pj (assignJ k ν) ((k + 1 : ℕ) : ℤ) ν ∧ ∀ z ∈ stCube d ((k + 1 : ℕ) : ℤ) ν,
        ‖stPiece part (k + 1) (g k) z‖ ≤ 2 * 2 ^ (assignJ k ν) := by
    intro k ν hpos
    dsimp only [assignJ]; rw [dite_eq_left hpos]; exact (hassign_ex k ν hpos).choose_spec
  have hassignW_ex : ∀ (k : ℕ) (ν : STIdx d), active k ν →
      ∃ W : 𝒲 (assignJ k ν), W.1.1 ≤ ((k + 1 : ℕ) : ℤ) ∧
        stCube d ((k + 1 : ℕ) : ℤ) ν ⊆ stCube d W.1.1 W.1.2 := by
    intro k ν hpos
    obtain ⟨m₀, hm₀⟩ := hm₀_j (assignJ k ν)
    obtain ⟨pW, ⟨hle, hsub, hmax⟩, _⟩ := exists_unique_maxCube_containing hm₀ (hassignJ_spec k ν hpos).1
    exact ⟨⟨pW, hmax⟩, hle, hsub⟩
  let assignW : ∀ (k : ℕ) (ν : STIdx d), active k ν → 𝒲 (assignJ k ν) :=
    fun k ν hpos => (hassignW_ex k ν hpos).choose
  have hassignW_spec : ∀ (k : ℕ) (ν : STIdx d) (hpos : active k ν),
      (assignW k ν hpos).1.1 ≤ ((k + 1 : ℕ) : ℤ) ∧
        stCube d ((k + 1 : ℕ) : ℤ) ν ⊆ stCube d (assignW k ν hpos).1.1 (assignW k ν hpos).1.2 :=
    fun k ν hpos => (hassignW_ex k ν hpos).choose_spec
  -- Define the pieces `pieceW j k W` supported on `S_W j k W ⊆ stCube W`
  let S_W : ∀ (j : ℤ) (k : ℕ), 𝒲 j → Set (Space d × ℝ) := fun j k W =>
    {z : Space d × ℝ | ∃ (hpos : active k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z)),
      ∃ (hj : assignJ k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) = j),
        hj ▸ assignW k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) hpos = W}
  have hSW_m : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j), MeasurableSet (S_W j k W) := by
    intro j k W
    let T : Set (STIdx d) := {ν : STIdx d | ∃ (hpos : active k ν),
      ∃ (hj : assignJ k ν = j), hj ▸ assignW k ν hpos = W}
    have hpre : S_W j k W = stCubeIdx d ((k + 1 : ℕ) : ℤ) ⁻¹' T := rfl
    rw [hpre]
    exact measurable_stCubeIdx d _ (MeasurableSet.of_discrete)
  have hSW_sub : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j), S_W j k W ⊆ stCube d W.1.1 W.1.2 := by
    intro j k W z ⟨hpos, hj, hW⟩
    have h1 := (hassignW_spec k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) hpos).2 (mem_stCube_self d _ z)
    subst hj; subst hW; exact h1
  have hSW_disj_W : ∀ (j : ℤ) (k : ℕ), Pairwise (fun W₁ W₂ : 𝒲 j => Disjoint (S_W j k W₁) (S_W j k W₂)) :=
    fun j k W₁ W₂ hne => (h𝒲_disj j hne).mono (hSW_sub j k W₁) (hSW_sub j k W₂)
  have hSW_disj_j : ∀ (k : ℕ) (j₁ j₂ : ℤ) (W₁ : 𝒲 j₁) (W₂ : 𝒲 j₂), j₁ ≠ j₂ → Disjoint (S_W j₁ k W₁) (S_W j₂ k W₂) := by
    intro k j₁ j₂ W₁ W₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨_, hj₁, _⟩ ⟨_, hj₂, _⟩
    exact hne (hj₁.symm.trans hj₂)
  let pieceW : ∀ (j : ℤ) (k : ℕ), 𝒲 j → Space d × ℝ → ℂ := fun j k W =>
    (S_W j k W).indicator (stPiece part (k + 1) (g k))
  have hpieceW_sm : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j), StronglyMeasurable (pieceW j k W) :=
    fun j k W => (stronglyMeasurable_stPiece part (k + 1) (hg_sm k)).indicator (hSW_m j k W)
  have hpieceW_supp : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j) (z : Space d × ℝ),
      pieceW j k W z ≠ 0 → z ∈ stCube d W.1.1 W.1.2 ∧ z.2 ∈ Icc (99 / 100 : ℝ) (201 / 100) := by
    intro j k W z hne
    have hmem : z ∈ S_W j k W := by
      by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
    have hgk_ne : stPiece part (k + 1) (g k) z ≠ 0 := by
      rwa [show pieceW j k W z = stPiece part (k + 1) (g k) z from Set.indicator_of_mem hmem _] at hne
    refine ⟨hSW_sub j k W hmem, ?_⟩
    by_contra ht
    exact hgk_ne (stPiece_support_time part (by omega) (fun y s h => (hg_Rsupp k y s h).2) ht)

  have hpieceW_bd : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j) (z : Space d × ℝ),
      ‖pieceW j k W z‖ ≤ 2 * 2 ^ j := by
    intro j k W z
    by_cases h : z ∈ S_W j k W
    · rw [show pieceW j k W z = stPiece part (k + 1) (g k) z from Set.indicator_of_mem h _]
      obtain ⟨hpos, hj, _⟩ := h
      rw [← hj]
      exact (hassignJ_spec k _ hpos).2 z (mem_stCube_self d _ z)
    · rw [show pieceW j k W z = 0 from Set.indicator_of_notMem h _, norm_zero]
      positivity
  have hpiece_int : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j), Integrable (pieceW j k W) μ :=
    fun j k W => (hgk_int k).indicator (hSW_m j k W)
  let Wfin : (j : ℤ) → ℕ → Finset (𝒲 j) := fun j k => (h𝒲_fin j k).toFinset
  let a_j : ℤ → ℕ → Space d × ℝ → ℂ := fun j k z => ∑ W ∈ Wfin j k, pieceW j k W z

  -- At a fixed frequency and level at most one piece is nonzero at any point.
  have hfin_bd : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)) (z : Space d × ℝ),
      ‖∑ W ∈ s, pieceW j k W z‖ ≤ 2 * 2 ^ j := by
    intro j k s z
    by_cases hex : ∃ W ∈ s, z ∈ S_W j k W
    · rcases hex with ⟨W₀, hW₀s, hz₀⟩
      have hsum_eq : ∑ W ∈ s, pieceW j k W z = pieceW j k W₀ z := by
        refine Finset.sum_eq_single W₀ (fun W _ hne => ?_) (fun h => absurd hW₀s h)
        have hnot : z ∉ S_W j k W := Set.disjoint_left.mp (hSW_disj_W j k hne.symm) hz₀
        exact Set.indicator_of_notMem hnot _
      rw [hsum_eq]; exact hpieceW_bd j k W₀ z
    · push Not at hex
      have hsum_eq : ∑ W ∈ s, pieceW j k W z = 0 :=
        Finset.sum_eq_zero fun W hWs => Set.indicator_of_notMem (hex W hWs) _
      rw [hsum_eq, norm_zero]; positivity

  have hfin_props : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      StronglyMeasurable (fun z => ∑ W ∈ s, pieceW j k W z) ∧
      (∃ M R_s : ℝ, 0 < R_s ∧ (∀ z, ‖∑ W ∈ s, pieceW j k W z‖ ≤ M) ∧
        (∀ y t, (∑ W ∈ s, pieceW j k W (y, t)) ≠ 0 → ‖y‖ ≤ R_s ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100))) ∧
      (∀ x : Space d, tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z) x =
        ∑ W ∈ s, tildeHalfWaveOp part (k + 1) (pieceW j k W) x) := by
    intro j k s
    have hsm_s : StronglyMeasurable fun z => ∑ W ∈ s, pieceW j k W z :=
      Finset.stronglyMeasurable_fun_sum s fun W _ => hpieceW_sm j k W
    -- Finite union of cubes `W ∈ s` lies in a ball of radius `Rs`
    have hR_ex : ∃ Rs : ℝ, 0 < Rs ∧ ∀ W ∈ s, ∀ z ∈ stCube d W.1.1 W.1.2, ‖z.1‖ ≤ Rs := by
      let rad : 𝒲 j → ℝ := fun W => ‖(stCubeCenter d W.1.1 W.1.2).1‖ + Real.sqrt d * (2 : ℝ) ^ (-W.1.1)
      have hrad0 : ∀ W : 𝒲 j, 0 ≤ rad W := fun W => by dsimp only [rad]; positivity
      refine ⟨(∑ W ∈ s, rad W) + 1, by linarith [Finset.sum_nonneg (s := s) fun W _ => hrad0 W], fun W hWs z hz => ?_⟩
      have hdist : ‖z.1 - (stCubeCenter d W.1.1 W.1.2).1‖ ≤ Real.sqrt d * (2 : ℝ) ^ (-W.1.1) := by
        have hcoord : ∀ i : Fin d, |z.1 i - (stCubeCenter d W.1.1 W.1.2).1 i| ≤ (2 : ℝ) ^ (-W.1.1) := by
          intro i
          have hi := hz.1 i
          have hc : (stCubeCenter d W.1.1 W.1.2).1 i = ((W.1.2.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W.1.1) := by
            simp [stCubeCenter]
          rw [hc, abs_le]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-W.1.1) := by positivity
          have heq1 : ((W.1.2.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-W.1.1) =
              (W.1.2.1 i : ℝ) * (2 : ℝ) ^ (-W.1.1) + (2 : ℝ) ^ (-W.1.1) / 2 := by ring
          have heq2 : ((W.1.2.1 i : ℝ) + 1) * (2 : ℝ) ^ (-W.1.1) =
              (W.1.2.1 i : ℝ) * (2 : ℝ) ^ (-W.1.1) + (2 : ℝ) ^ (-W.1.1) := by ring
          constructor <;> linarith [hi.1, hi.2, heq1, heq2]
        have hsq : ‖z.1 - (stCubeCenter d W.1.1 W.1.2).1‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ) ^ (-W.1.1)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin d, ‖(z.1 - (stCubeCenter d W.1.1 W.1.2).1) i‖ ^ 2
              ≤ ∑ _i : Fin d, ((2 : ℝ) ^ (-W.1.1)) ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [PiLp.sub_apply, Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
            _ = (d : ℝ) * ((2 : ℝ) ^ (-W.1.1)) ^ 2 := by simp
        calc ‖z.1 - (stCubeCenter d W.1.1 W.1.2).1‖
            = Real.sqrt (‖z.1 - (stCubeCenter d W.1.1 W.1.2).1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (-W.1.1)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (d : ℝ) * (2 : ℝ) ^ (-W.1.1) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have htri : ‖z.1‖ ≤ rad W := by
        calc ‖z.1‖ = ‖(z.1 - (stCubeCenter d W.1.1 W.1.2).1) + (stCubeCenter d W.1.1 W.1.2).1‖ := by abel_nf
          _ ≤ ‖z.1 - (stCubeCenter d W.1.1 W.1.2).1‖ + ‖(stCubeCenter d W.1.1 W.1.2).1‖ := norm_add_le _ _
          _ ≤ rad W := by dsimp only [rad]; linarith
      have hsum_le : rad W ≤ ∑ W' ∈ s, rad W' :=
        Finset.single_le_sum (fun W' _ => hrad0 W') hWs
      linarith
    obtain ⟨Rs, hRs_pos, hRs⟩ := hR_ex
    have hsupp_s : ∀ y t, (∑ W ∈ s, pieceW j k W (y, t)) ≠ 0 → ‖y‖ ≤ Rs ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100) := by
      intro y t hne
      obtain ⟨W, hWs, hWne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hmemW, ht⟩ := hpieceW_supp j k W (y, t) hWne
      exact ⟨hRs W hWs (y, t) hmemW, ht⟩
    have hlin : ∀ x : Space d, tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z) x =
        ∑ W ∈ s, tildeHalfWaveOp part (k + 1) (pieceW j k W) x := by
      intro x
      have hs_int : Integrable (fun z => ∑ W ∈ s, pieceW j k W z) μ :=
        integrable_finsetSum s (f := pieceW j k) fun W _ => hpiece_int j k W
      rw [(tildeHalfWaveOp_eq_prod_integral part (k + 1) hs_int (fun y t h => (hsupp_s y t h).2)).1 x]
      have hint_term : ∀ W ∈ s, Integrable (fun z : Space d × ℝ =>
          tildeWaveKernel part (k + 1) (x - z.1) z.2 * pieceW j k W z) μ :=
        fun W _ => waveKernel_integrable part k x (hpiece_int j k W)
      have hmul_sum : (fun z : Space d × ℝ => tildeWaveKernel part (k + 1) (x - z.1) z.2 * ∑ W ∈ s, pieceW j k W z) =
          (fun z => ∑ W ∈ s, tildeWaveKernel part (k + 1) (x - z.1) z.2 * pieceW j k W z) :=
        funext fun z => Finset.mul_sum _ _ _
      rw [hmul_sum, integral_finsetSum s hint_term]
      refine Finset.sum_congr rfl fun W _ => ?_
      exact ((tildeHalfWaveOp_eq_prod_integral part (k + 1) (hpiece_int j k W)
        (fun y t h => (hpieceW_supp j k W (y, t) h).2)).1 x).symm

    exact ⟨hsm_s, ⟨2 * 2 ^ j, Rs, hRs_pos, hfin_bd j k s, hsupp_s⟩, hlin⟩
  have hfin_op_sm : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      StronglyMeasurable (tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z)) := by
    intro j k s
    have hs_int : Integrable (fun z => ∑ W ∈ s, pieceW j k W z) μ :=
      integrable_finsetSum s (f := pieceW j k) fun W _ => hpiece_int j k W
    obtain ⟨_, ⟨_, _, _, _, hsupp_s⟩, _⟩ := hfin_props j k s
    exact (tildeHalfWaveOp_eq_prod_integral part (k + 1) hs_int (fun y t h => (hsupp_s y t h).2)).2

  -- Use the size bound on the union, whose volume is the sum over the disjoint cubes.
  have hfin_Lp1 : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      eLpNorm (fun z => ∑ W ∈ s, pieceW j k W z) (ENNReal.ofReal p₁) μ ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ j) * (∑ W ∈ s, μ (stCube d W.1.1 W.1.2)) ^ (1 / p₁) := by
    intro j k s
    obtain ⟨hsm_s, _, _⟩ := hfin_props j k s
    let S : Set (Space d × ℝ) := ⋃ W ∈ s, stCube d W.1.1 W.1.2
    have hS_m : MeasurableSet S := Finset.measurableSet_biUnion s fun W _ => stCube_measurableSet d W.1.1 W.1.2
    have hS_vol : μ S = ∑ W ∈ s, μ (stCube d W.1.1 W.1.2) :=
      measure_biUnion_finset (fun W₁ _ W₂ _ hne => h𝒲_disj j hne) (fun W _ => stCube_measurableSet d W.1.1 W.1.2)
    have hsupp : ∀ z, z ∉ S → (∑ W ∈ s, pieceW j k W z) = 0 := fun z hz =>
      Finset.sum_eq_zero fun W hWs => Set.indicator_of_notMem
        (fun hmem => hz (Set.mem_biUnion hWs (hSW_sub j k W hmem))) _

    have h1 := waveNorm_support (ENNReal.ofReal p₁) hS_m hsm_s (by positivity) (hfin_bd j k s)
      (fun z h => by by_contra hn; exact h (hsupp z hn))
    rwa [hS_vol, ENNReal.toReal_ofReal hp1_0.le] at h1
  -- Weight function for `ellpLpNorm`
  let w : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q))
  have hw0 : ∀ k, 0 ≤ w k := fun k => by dsimp only [w]; positivity
  -- One offset covers both cube sizes. When m ≤ 0 its value is k + 1.
  have hper_j : ∀ j : ℤ,
      ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_j j k)) ≤
        ENNReal.ofReal (C_level * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
    intro j
    have : Countable (𝒲 j) := Subtype.countable
    let s_offset : ℕ → ℕ → Finset (𝒲 j) := fun n k =>
      (Wfin j k).filter (fun W => max W.1.1 0 = ((k + 1 : ℕ) : ℤ) - (n : ℤ))
    let a_offset : ℕ → ℕ → Space d × ℝ → ℂ := fun n k z => ∑ W ∈ s_offset n k, pieceW j k W z
    have hoffset : ∀ n : ℕ,
        ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_offset n k)) ≤
          ENNReal.ofReal (C_base * r_decay ^ n * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
      intro n
      let μ_offset : ℕ → ℝ≥0∞ := fun k => ∑ W ∈ s_offset n k, μ (stCube d W.1.1 W.1.2)

      have hk_term : ∀ k : ℕ,
          (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_offset n k)) (ENNReal.ofReal p) volume) ^ p ≤
            (ENNReal.ofReal (C_base * r_decay ^ n * (2 : ℝ) ^ j)) ^ p * μ_offset k := by
        intro k
        obtain ⟨hsm_ak, hbd_ak, hlin_ak⟩ := hfin_props j k (s_offset n k)
        let K := ((k + 1 : ℕ) : ℝ)
        let a := ((d : ℝ) - 1) / 2
        let M := 2 * (2 : ℝ) ^ j
        have hL1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_offset n k)) 1 volume ≤
            ENNReal.ofReal (C_cube * 2 ^ ((K - n) * a)) * ENNReal.ofReal M * μ_offset k := by
          have h1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_offset n k)) 1 volume ≤
              ∑ W ∈ s_offset n k, eLpNorm (tildeHalfWaveOp part (k + 1) (pieceW j k W)) 1 volume := by
            have heq : tildeHalfWaveOp part (k + 1) (a_offset n k) =
                ∑ W ∈ s_offset n k, tildeHalfWaveOp part (k + 1) (pieceW j k W) := by
              funext x
              rw [Finset.sum_apply]
              exact hlin_ak x
            rw [heq]
            exact eLpNorm_sum_le (s := s_offset n k)
              (f := fun W => tildeHalfWaveOp part (k + 1) (pieceW j k W)) le_rfl
          refine h1.trans ?_
          unfold μ_offset
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun W hWs => ?_
          have hWmem := Finset.mem_filter.mp hWs
          have hWle : W.1.1 ≤ ((k + 1 : ℕ) : ℤ) := (h𝒲_fin j k).mem_toFinset.mp hWmem.1
          have hWeq : max W.1.1 0 = ((k + 1 : ℕ) : ℤ) - (n : ℤ) := hWmem.2
          have hpow : ((2 : ℝ) ^ (max W.1.1 0 : ℤ)) ^ a = 2 ^ ((K - n) * a) := by
            rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), hWeq]
            unfold K
            push_cast
            rfl
          rw [← hpow]
          exact hL1_cube (k + 1) W.1.1 W.1.2 (pieceW j k W) M (by omega) hWle
            (hpieceW_sm j k W) (by unfold M; positivity) (hpieceW_bd j k W) (hpieceW_supp j k W)
        have hLp1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_offset n k)) (ENNReal.ofReal p₁) volume ≤
            ENNReal.ofReal (C_sing * 2 ^ (K * sPlus d q₁)) *
              (ENNReal.ofReal M * (μ_offset k) ^ (1 / p₁)) :=
          (hsingle (k + 1) (by omega) (a_offset n k) hsm_ak hbd_ak).trans
            (mul_le_mul' le_rfl (hfin_Lp1 j k (s_offset n k)))
        have hbase := waveOffset_interp (K := K) (a := a) (M := M) n hp1 hpp1 hC_cube_pos hC_sing_pos
          rfl hθ_pos h1mθ_pos hθ_id hexp_sm (hfin_op_sm j k (s_offset n k)) hL1 hLp1
        have hcoef : C_cube ^ θ * C_sing ^ (1 - θ) * ((2 : ℝ) ^ (-(θ * a))) ^ n * M =
            C_base * r_decay ^ n * (2 : ℝ) ^ j := by
          rw [hCbase]; dsimp only [M, r_decay, α, a]; ring
        rw [hcoef] at hbase
        refine (ENNReal.rpow_le_rpow hbase hp0.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      -- With n fixed, the effective scale determines k uniquely.
      have hμ_tot : ∑' k : ℕ, μ_offset k ≤ μ (O j) := by
        have hrewrite : ∀ k : ℕ, μ_offset k = ∑' W : 𝒲 j, if W ∈ s_offset n k then μ (stCube d W.1.1 W.1.2) else 0 := by
          intro k; dsimp only [μ_offset]
          rw [tsum_eq_sum (s := s_offset n k) fun W hW => ite_eq_right hW]
          exact Finset.sum_congr rfl fun W hW => (ite_eq_left hW).symm
        simp_rw [hrewrite]; rw [tsum_comm]
        refine (tsum_le_tsum fun W : 𝒲 j => ?_).trans (h𝒲_vol j)
        by_cases hW_ex : ∃ k : ℕ, W ∈ s_offset n k
        · rcases hW_ex with ⟨k₀, hk₀⟩
          have huniq : ∀ k : ℕ, W ∈ s_offset n k → k = k₀ := by
            intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            have h2 := (Finset.mem_filter.mp hk₀).2
            omega
          rw [tsum_eq_single k₀ (fun k hne => ite_eq_right fun hk => hne (huniq k hk)), ite_eq_left hk₀]
        · push Not at hW_ex
          simp [hW_ex]

      unfold ellpLpNorm
      refine (ENNReal.rpow_le_rpow (tsum_le_tsum hk_term) (one_div_pos.mpr hp0).le).trans ?_
      rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hμ_tot (one_div_pos.mpr hp0).le)

    -- Recombine the offsets. The extra endpoint in the range is the large-cube case.
    have hpt : ∀ k x, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ ≤
        ∑' n : ℕ, ‖tildeHalfWaveOp part (k + 1) (a_offset n k) x‖ₑ := by
      intro k x
      have hlin_n : tildeHalfWaveOp part (k + 1) (a_j j k) x =
          ∑ n ∈ Finset.range (k + 2), tildeHalfWaveOp part (k + 1) (a_offset n k) x := by
        rw [(hfin_props j k (Wfin j k)).2.2 x]
        have hlin_each : ∀ n ∈ Finset.range (k + 2),
            tildeHalfWaveOp part (k + 1) (a_offset n k) x =
              ∑ W ∈ s_offset n k, tildeHalfWaveOp part (k + 1) (pieceW j k W) x :=
          fun n _ => (hfin_props j k (s_offset n k)).2.2 x
        rw [Finset.sum_congr rfl hlin_each, ← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext W; simp only [Finset.mem_biUnion, Finset.mem_range, s_offset, Finset.mem_filter]
          constructor
          · intro hWfin
            have hWle : W.1.1 ≤ ((k + 1 : ℕ) : ℤ) := (h𝒲_fin j k).mem_toFinset.mp hWfin
            exact ⟨(((k + 1 : ℕ) : ℤ) - max W.1.1 0).toNat, by omega, hWfin, by omega⟩
          · rintro ⟨n, _, hWfin, _⟩; exact hWfin
        · intro n₁ _ n₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro W h1 h2
          have he1 := (Finset.mem_filter.mp h1).2
          have he2 := (Finset.mem_filter.mp h2).2
          omega
      rw [hlin_n]
      have hfin_tri : ‖∑ n ∈ Finset.range (k + 2), tildeHalfWaveOp part (k + 1) (a_offset n k) x‖ₑ ≤
          ∑ n ∈ Finset.range (k + 2), ‖tildeHalfWaveOp part (k + 1) (a_offset n k) x‖ₑ := by
        induction (Finset.range (k + 2)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact (eNorm_add_le _ _).trans (add_le_add le_rfl ih)
      refine hfin_tri.trans ?_
      rw [tsum_eq_iSup_sum]
      exact le_iSup (fun t : Finset ℕ => ∑ n ∈ t, ‖tildeHalfWaveOp part (k + 1) (a_offset n k) x‖ₑ) (Finset.range (k + 2))
    calc ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_j j k))
        ≤ ∑' n : ℕ, ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_offset n k)) :=
          ellpLpNorm_tsum_nat_le hp1.le hw0 (fun k => hfin_op_sm j k (Wfin j k))
            (fun n k => hfin_op_sm j k (s_offset n k)) hpt
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C_base * r_decay ^ n * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) :=
          tsum_le_tsum hoffset
      _ = (∑' n : ℕ, ENNReal.ofReal (r_decay ^ n)) *
            (ENNReal.ofReal (C_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun n => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ = ENNReal.ofReal (C_level * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
          have hgeom : ∑' n : ℕ, ENNReal.ofReal (r_decay ^ n) = ENNReal.ofReal (1 / (1 - r_decay)) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
              (summable_geometric_of_lt_one (by positivity) hr_decay_lt1),
              tsum_geometric_of_lt_one (by positivity) hr_decay_lt1, one_div]
          rw [hgeom, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hClevel]
          congr 2; ring

  -- The exact smoothing identity holds independently at each frequency.
  have hdual_eq_st : ∀ k : ℕ, dualWaveOp part (k + 1) (g k) = tildeHalfWaveOp part (k + 1) (stPiece part (k + 1) (g k)) :=
    fun k => funext fun x => dualWaveOp_eq_tildeHalfWaveOp_stPiece part (by omega) (hg_sm k) ⟨1, R, hR, hg_le1 k, hg_Rsupp k⟩ x
  have hdual_sm : ∀ k : ℕ, StronglyMeasurable (dualWaveOp part (k + 1) (g k)) := fun k => by
    rw [hdual_eq_st k]
    exact (tildeHalfWaveOp_eq_prod_integral part (k + 1) (hgk_int k)
      (fun y t h => by
        by_contra ht; exact h (stPiece_support_time part (by omega) (fun y' s' h' => (hg_Rsupp k y' s' h').2) ht))).2
  have hpt_dual : ∀ (k : ℕ) (x : Space d),
      ‖dualWaveOp part (k + 1) (g k) x‖ₑ ≤ ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ := by
    intro k x
    rw [hdual_eq_st k]
    let S_j : ℤ → Set (Space d × ℝ) := fun j => ⋃ W ∈ Wfin j k, S_W j k W
    have hSj_m : ∀ j : ℤ, MeasurableSet (S_j j) := fun j =>
      Finset.measurableSet_biUnion (Wfin j k) fun W _ => hSW_m j k W
    have hSj_disj : Pairwise (fun j₁ j₂ : ℤ => Disjoint (S_j j₁) (S_j j₂)) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rcases Set.mem_iUnion₂.mp hz₁ with ⟨W₁, _, h1⟩
      rcases Set.mem_iUnion₂.mp hz₂ with ⟨W₂, _, h2⟩
      exact Set.disjoint_left.mp (hSW_disj_j k j₁ j₂ W₁ W₂ hne) h1 h2
    have haj_eq_ind : ∀ j : ℤ, a_j j k = (S_j j).indicator (stPiece part (k + 1) (g k)) := by
      intro j; funext z
      by_cases hz : z ∈ S_j j
      · rw [Set.indicator_of_mem hz]
        rcases Set.mem_iUnion₂.mp hz with ⟨W₀, hW₀, hz₀⟩
        dsimp only [a_j]
        rw [Finset.sum_eq_single W₀ (fun W _ hne =>
          Set.indicator_of_notMem (Set.disjoint_left.mp (hSW_disj_W j k hne.symm) hz₀) _)
          (fun h => absurd hW₀ h)]
        exact Set.indicator_of_mem hz₀ _
      · rw [Set.indicator_of_notMem hz]
        dsimp only [a_j]
        refine Finset.sum_eq_zero fun W hW => Set.indicator_of_notMem (fun hmem => hz (Set.mem_biUnion hW hmem)) _
    -- `stPiece part (k + 1) (g k)` vanishes a.e. outside `⋃ j : ℤ, S_j j`
    have hae_supp : ∀ᵐ z : Space d × ℝ ∂μ, z ∉ (⋃ j : ℤ, S_j j) → stPiece part (k + 1) (g k) z = 0 := by

      refine Filter.Eventually.of_forall fun z hnot => ?_
      by_contra hne
      let ν := stCubeIdx d ((k + 1 : ℕ) : ℤ) z
      have hpos : active k ν := ⟨z, mem_stCube_self d _ z, hne⟩
      apply hnot
      let j₀ := assignJ k ν
      let W₀ := assignW k ν hpos
      have hW₀_le : W₀.1.1 ≤ ((k + 1 : ℕ) : ℤ) := (hassignW_spec k ν hpos).1
      have hW₀_fin : W₀ ∈ Wfin j₀ k := (Set.Finite.mem_toFinset _).mpr hW₀_le
      exact Set.mem_iUnion.mpr ⟨j₀, Set.mem_biUnion hW₀_fin ⟨hpos, rfl, rfl⟩⟩
    let F : Space d × ℝ → ℂ := fun z => tildeWaveKernel part (k + 1) (x - z.1) z.2 * stPiece part (k + 1) (g k) z
    have hF_int : Integrable F μ := waveKernel_integrable part k x (hgk_int k)
    have hterm_eq : ∀ j : ℤ, ∫ z in S_j j, F z ∂μ = tildeHalfWaveOp part (k + 1) (a_j j k) x := by
      intro j
      rw [← integral_indicator (hSj_m j)]
      have haj_int : Integrable (a_j j k) μ := by rw [haj_eq_ind j]; exact (hgk_int k).indicator (hSj_m j)
      rw [(tildeHalfWaveOp_eq_prod_integral part (k + 1) haj_int
        (fun y t h => by
          rw [haj_eq_ind j] at h
          have hne : stPiece part (k + 1) (g k) (y, t) ≠ 0 := by
            intro h0; exact h (by by_cases hm : (y, t) ∈ S_j j <;> simp [Set.indicator, hm, h0])
          by_contra ht; exact hne (stPiece_support_time part (by omega) (fun y' s' h' => (hg_Rsupp k y' s' h').2) ht))).1 x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [F]; rw [haj_eq_ind j]
      by_cases hm : z ∈ S_j j
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    have hF_eq : tildeHalfWaveOp part (k + 1) (stPiece part (k + 1) (g k)) x =
        ∑' j : ℤ, tildeHalfWaveOp part (k + 1) (a_j j k) x := by
      rw [(tildeHalfWaveOp_eq_prod_integral part (k + 1) (hgk_int k)
        (fun y t h => by
          by_contra ht; exact h (stPiece_support_time part (by omega) (fun y' s' h' => (hg_Rsupp k y' s' h').2) ht))).1 x]
      have hAE : F =ᵐ[μ] (⋃ j : ℤ, S_j j).indicator F := by
        refine hae_supp.mono fun z hz => ?_
        by_cases hmem : z ∈ ⋃ j : ℤ, S_j j
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]; dsimp only [F]; rw [hz hmem, mul_zero]
      rw [integral_congr_ae hAE, integral_indicator (MeasurableSet.iUnion hSj_m),
        integral_iUnion hSj_m hSj_disj hF_int.integrableOn]
      exact tsum_congr hterm_eq
    have hsum_lt : ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ < ⊤ := by
      have hle : ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ ≤ ∫⁻ z : Space d × ℝ, ‖F z‖ₑ ∂μ := by
        calc ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ
            = ∑' j : ℤ, ‖∫ z in S_j j, F z ∂μ‖ₑ := tsum_congr fun j => by rw [hterm_eq j]
          _ ≤ ∑' j : ℤ, ∫⁻ z in S_j j, ‖F z‖ₑ ∂μ := tsum_le_tsum fun j => eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ z in ⋃ j : ℤ, S_j j, ‖F z‖ₑ ∂μ := (lintegral_iUnion hSj_m hSj_disj _).symm
          _ ≤ ∫⁻ z : Space d × ℝ, ‖F z‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      exact hle.trans_lt hF_int.2
    have hsbl : Summable (fun j : ℤ => ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖) := by
      have h1 := ENNReal.summable_toReal hsum_lt.ne
      simpa [ENNReal.toReal_ofReal (norm_nonneg _), ← ofReal_norm] using h1
    rw [hF_eq, ← ofReal_norm]
    calc ENNReal.ofReal ‖∑' j : ℤ, tildeHalfWaveOp part (k + 1) (a_j j k) x‖
        ≤ ENNReal.ofReal (∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖) :=
          ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsbl)
      _ = ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => norm_nonneg _) hsbl]
          exact tsum_congr fun j => ofReal_norm _

  -- Sum the levels with the common maximal estimate.
  calc ellpLpNorm w p (fun k => dualWaveOp part (k + 1) (g k))
      ≤ ∑' j : ℤ, ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_j j k)) :=
        ellpLpNorm_tsum_int_le hp1.le hw0 hdual_sm (fun j k => hfin_op_sm j k (Wfin j k)) hpt_dual
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (C_level * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) :=
        tsum_le_tsum hper_j
    _ = ENNReal.ofReal C_level *
          ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal C_level * (ENNReal.ofReal C_max * (μ E) ^ (1 / p)) :=
        mul_le_mul' le_rfl (hmax_lor E hE_m hE_lt)
    _ = ENNReal.ofReal C_tot * (μ E) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hCtot]

end
end ZeroLossLocalSmoothing.Proofs
