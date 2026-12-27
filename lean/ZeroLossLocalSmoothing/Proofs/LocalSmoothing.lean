-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.LocalSmoothingKernel
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothingKernel
public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff Pointwise

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- **Lemma 8.1 (Weak `(1, 1)`)**: Space-time Calderón--Zygmund weak-type `(1, 1)` bound
for `stSqFn part g` on any `g ∈ L¹(Space d × ℝ)`. -/
private lemma stSqFn_weak_L1 (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ (g : Space d × ℝ → ℂ), StronglyMeasurable g →
      Integrable g (volume.prod volume) →
      ∀ (lam : ℝ), 0 < lam →
        (volume.prod volume) {z : Space d × ℝ | ENNReal.ofReal lam < stSqFn part g z} ≤
          ENNReal.ofReal (B₁ / lam) * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂(volume.prod volume) := by
  obtain ⟨B₂, hB₂_pos, hL2⟩ := stSqFn_L2_bound d part
  obtain ⟨C_bad, hC_bad_pos, hbad_cube⟩ := stPiece_badCube_bound d hd part
  obtain ⟨C₀, _, hC₀_pos, _, hdec, _, _⟩ := stKernel_bounds d part
  set c_vol : ℝ := 2 * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * 2 ^ d with hc_vol
  have hc_vol_pos : 0 < c_vol := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity
  set C_star : ℝ := c_vol * (4 * Real.sqrt d) ^ (d + 1) with hCstar
  have hCstar_pos : 0 < C_star := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d)); positivity
  set B₁ : ℝ := 16 * B₂ * (2 : ℝ) ^ (d + 1) + C_star + 8 * C_bad with hB₁
  refine ⟨B₁, by positivity, fun g hg_sm hg_int lam hlam => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume
  let Ig : ℝ≥0∞ := ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ
  have hIg_lt : Ig < ⊤ := hg_int.2
  -- CZ bad-cube predicate
  let P : ℤ → STIdx d → Prop := fun m ν =>
    ENNReal.ofReal lam * μ (stCube d m ν) < ∫⁻ z in stCube d m ν, ‖g z‖ₑ ∂μ
  -- Choose `m₀ : ℤ` so no cube of scale `m ≤ m₀` satisfies `P`
  have hm₀_ex : ∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ → ∀ ν : STIdx d, ¬ P m ν := by
    let R_val : ℝ := Ig.toReal / lam + 1
    have hR_pos : 0 < R_val := by positivity
    obtain ⟨n0, hn0⟩ := exists_nat_gt R_val
    refine ⟨-(n0 : ℤ), fun m hm ν hP => ?_⟩
    have hvol_ge : ENNReal.ofReal R_val ≤ μ (stCube d m ν) := by
      rw [show μ (stCube d m ν) = ENNReal.ofReal (((2 : ℝ) ^ (-m)) ^ (d + 1)) from volume_stCube d m ν]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge_n0 : (n0 : ℝ) ≤ (2 : ℝ) ^ (-m) := by
        have h1 : (n0 : ℝ) ≤ (2 : ℝ) ^ n0 := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n0)).le
        have h2 : (2 : ℝ) ^ (n0 : ℤ) ≤ (2 : ℝ) ^ (-m) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_natCast] at h2; linarith
      have hpow : (2 : ℝ) ^ (-m) ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-m) := one_le_zpow₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (-m) = ((2 : ℝ) ^ (-m)) ^ 1 := (pow_one _).symm
          _ ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := pow_le_pow_right₀ h1 (by omega)
      linarith
    have hmul_ge : Ig ≤ ENNReal.ofReal lam * μ (stCube d m ν) := by
      calc Ig = ENNReal.ofReal Ig.toReal := (ENNReal.ofReal_toReal hIg_lt.ne).symm
        _ ≤ ENNReal.ofReal (lam * R_val) := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [R_val]; rw [mul_add, mul_div_cancel₀ _ hlam.ne']; linarith
        _ = ENNReal.ofReal lam * ENNReal.ofReal R_val := ENNReal.ofReal_mul hlam.le
        _ ≤ ENNReal.ofReal lam * μ (stCube d m ν) := mul_le_mul' le_rfl hvol_ge
    exact not_lt.mpr ((setLIntegral_le_lintegral _ _).trans hmul_ge) hP
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  let ℬ : Set (ℤ × STIdx d) := {p : ℤ × STIdx d | IsMaxCube P p.1 p.2}
  haveI : Countable ℬ := Subtype.countable
  have hℬ_disj : Pairwise (fun p₁ p₂ : ℬ => Disjoint (stCube d p₁.1.1 p₁.1.2) (stCube d p₂.1.1 p₂.1.2)) :=
    fun p₁ p₂ hne => isMaxCube_disjoint p₁.2 p₂.2 (fun h => hne (Subtype.ext h))
  let Ω : Set (Space d × ℝ) := ⋃ p : ℬ, stCube d p.1.1 p.1.2
  have hΩ_m : MeasurableSet Ω := MeasurableSet.iUnion fun p => stCube_measurableSet d p.1.1 p.1.2
  have hℬ_vol : ∑' p : ℬ, μ (stCube d p.1.1 p.1.2) ≤ ENNReal.ofReal lam⁻¹ * Ig := by
    have hterm : ∀ p : ℬ, μ (stCube d p.1.1 p.1.2) ≤
        ENNReal.ofReal lam⁻¹ * ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := by
      intro p
      have hP : ENNReal.ofReal lam * μ (stCube d p.1.1 p.1.2) ≤
          ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := p.2.1.le
      calc μ (stCube d p.1.1 p.1.2)
          = ENNReal.ofReal lam⁻¹ * (ENNReal.ofReal lam * μ (stCube d p.1.1 p.1.2)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
              inv_mul_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal lam⁻¹ * ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := mul_le_mul' le_rfl hP
    have hlin_Ω : ∫⁻ z in Ω, ‖g z‖ₑ ∂μ = ∑' p : ℬ, ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ :=
      lintegral_iUnion (fun p : ℬ => stCube_measurableSet d p.1.1 p.1.2) hℬ_disj _
    calc ∑' p : ℬ, μ (stCube d p.1.1 p.1.2)
        ≤ ∑' p : ℬ, ENNReal.ofReal lam⁻¹ * ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := tsum_le_tsum hterm
      _ = ENNReal.ofReal lam⁻¹ * ∑' p : ℬ, ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal lam⁻¹ * ∫⁻ z in Ω, ‖g z‖ₑ ∂μ := by rw [hlin_Ω]
      _ ≤ ENNReal.ofReal lam⁻¹ * Ig := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  -- Good function `g_good`, bad pieces `b_p`, and `g_bad = g - g_good`
  classical
  let avgCube : ℬ → ℂ := fun p =>
    (((μ (stCube d p.1.1 p.1.2)).toReal)⁻¹ : ℝ) • ∫ w in stCube d p.1.1 p.1.2, g w ∂μ
  have havg_bd : ∀ p : ℬ, ‖avgCube p‖ ≤ (2 : ℝ) ^ (d + 1) * lam := by
    intro p
    -- Parent cube at scale `p.1.1 - 1` does NOT satisfy `P`
    let z0 := stCubeCenter d p.1.1 p.1.2
    have hz0 : z0 ∈ stCube d p.1.1 p.1.2 := by
      have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-p.1.1) := by positivity
      refine ⟨fun i => ?_, ?_⟩
      · change ((p.1.2.1 i : ℝ) * (2 : ℝ) ^ (-p.1.1) ≤ ((p.1.2.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-p.1.1) ∧
          ((p.1.2.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-p.1.1) < ((p.1.2.1 i : ℝ) + 1) * (2 : ℝ) ^ (-p.1.1))
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [z0, stCubeCenter]; exact ⟨by nlinarith, by nlinarith⟩
    let νpar := stCubeIdx d (p.1.1 - 1) z0
    have hsub : stCube d p.1.1 p.1.2 ⊆ stCube d (p.1.1 - 1) νpar :=
      stCube_subset_of_le_of_inter (by omega) (mem_stCube_self d (p.1.1 - 1) z0) hz0
    have hnotP : ¬ P (p.1.1 - 1) νpar := p.2.2 (p.1.1 - 1) (by omega) νpar hsub
    have hle_par : ∫⁻ w in stCube d p.1.1 p.1.2, ‖g w‖ₑ ∂μ ≤
        ENNReal.ofReal lam * μ (stCube d (p.1.1 - 1) νpar) :=
      (lintegral_mono_set hsub).trans (not_lt.mp hnotP)
    have hvol_p : μ (stCube d p.1.1 p.1.2) = ENNReal.ofReal (((2 : ℝ) ^ (-p.1.1)) ^ (d + 1)) :=
      volume_stCube d p.1.1 p.1.2
    have hvol_par : μ (stCube d (p.1.1 - 1) νpar) =
        ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ (-p.1.1)) ^ (d + 1)) := by
      rw [show μ (stCube d (p.1.1 - 1) νpar) = ENNReal.ofReal (((2 : ℝ) ^ (-(p.1.1 - 1))) ^ (d + 1))
        from volume_stCube d (p.1.1 - 1) νpar]
      congr 1
      have h2eq : (2 : ℝ) ^ (-(p.1.1 - 1)) = 2 * (2 : ℝ) ^ (-p.1.1) := by
        rw [show -(p.1.1 - 1) = (1 : ℤ) + (-p.1.1) by omega, zpow_add₀ (by norm_num), zpow_one]
      rw [h2eq, mul_pow]
    have hvol_toReal : (μ (stCube d p.1.1 p.1.2)).toReal = ((2 : ℝ) ^ (-p.1.1)) ^ (d + 1) := by
      rw [hvol_p, ENNReal.toReal_ofReal (by positivity)]
    have hnorm_e : ‖avgCube p‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) := by
      dsimp only [avgCube]
      rw [Complex.real_smul, eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
      refine (mul_le_mul' le_rfl (eNorm_integral_le_lintegral_eNorm _)).trans ?_
      refine (mul_le_mul' le_rfl hle_par).trans ?_
      rw [hvol_toReal, hvol_par, ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hpos : 0 < ((2 : ℝ) ^ (-p.1.1)) ^ (d + 1) := by positivity
      field_simp [hpos.ne']
    rw [← ofReal_norm] at hnorm_e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm_e
  -- Define `g_good` as `g` outside `Ω` and `avgCube p` on `stCube d p.1.1 p.1.2`
  let g_good : Space d × ℝ → ℂ := fun z =>
    if h : ∃ p : ℬ, z ∈ stCube d p.1.1 p.1.2 then avgCube h.choose else g z
  have hg_good_on : ∀ (p : ℬ) (z : Space d × ℝ), z ∈ stCube d p.1.1 p.1.2 → g_good z = avgCube p := by
    intro p z hz
    have hex : ∃ q : ℬ, z ∈ stCube d q.1.1 q.1.2 := ⟨p, hz⟩
    simp only [g_good, dif_pos hex]
    have heq : hex.choose = p := by
      by_contra hne
      exact Set.disjoint_left.mp (hℬ_disj hne) hex.choose_spec hz
    rw [heq]
  have hg_good_off : ∀ z : Space d × ℝ, z ∉ Ω → g_good z = g z := by
    intro z hz
    have hnot : ¬ ∃ p : ℬ, z ∈ stCube d p.1.1 p.1.2 := by
      rintro ⟨p, hp⟩; exact hz (Set.mem_iUnion.mpr ⟨p, hp⟩)
    simp only [g_good, dif_neg hnot]
  have hg_good_sm : StronglyMeasurable g_good := by
    have h1 : ∀ s : Set ℂ, MeasurableSet s → MeasurableSet (g_good ⁻¹' s) := by
      intro s hs
      have heq : g_good ⁻¹' s = (Ωᶜ ∩ g ⁻¹' s) ∪ ⋃ p : ℬ, (stCube d p.1.1 p.1.2 ∩ {z | avgCube p ∈ s}) := by
        ext z; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_iUnion, Set.mem_setOf_eq]
        by_cases hz : z ∈ Ω
        · rcases Set.mem_iUnion.mp hz with ⟨p, hp⟩
          rw [hg_good_on p z hp]
          constructor
          · intro h; exact Or.inr ⟨p, hp, h⟩
          · rintro (⟨hno, _⟩ | ⟨q, hq, hmem⟩)
            · exact absurd hz hno
            · have heq : q = p := by
                by_contra hne; exact Set.disjoint_left.mp (hℬ_disj hne) hq hp
              rwa [heq] at hmem
        · rw [hg_good_off z hz]
          constructor
          · intro h; exact Or.inl ⟨hz, h⟩
          · rintro (⟨_, h⟩ | ⟨q, hq, _⟩)
            · exact h
            · exact absurd (Set.mem_iUnion.mpr ⟨q, hq⟩) hz
      rw [heq]
      refine (hΩ_m.compl.inter (hg_sm.measurable hs)).union (MeasurableSet.iUnion fun p => ?_)
      by_cases hm : avgCube p ∈ s
      · simp [hm, stCube_measurableSet d p.1.1 p.1.2]
      · simp [hm]
    exact (show Measurable g_good from h1).stronglyMeasurable
  -- Outer-regularity proof that `‖g z‖ ≤ lam` a.e. on `Ωᶜ`!
  have hg_ae_off : ∀ᵐ z ∂μ, z ∈ Ωᶜ → ‖g z‖ ≤ lam := by
    have hzero_eps : ∀ n : ℕ, μ {z ∈ Ωᶜ | ENNReal.ofReal (lam + 1 / ((n : ℝ) + 1)) ≤ ‖g z‖ₑ} = 0 := by
      intro n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      let A : Set (Space d × ℝ) := {z ∈ Ωᶜ | ENNReal.ofReal (lam + ε) ≤ ‖g z‖ₑ}
      have hA_m : MeasurableSet A :=
        hΩ_m.compl.inter (measurableSet_le measurable_const hg_sm.measurable.eNorm)
      have hA_le_Ig : ENNReal.ofReal (lam + ε) * μ A ≤ Ig := by
        calc ENNReal.ofReal (lam + ε) * μ A
            = ∫⁻ _z in A, ENNReal.ofReal (lam + ε) ∂μ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ z in A, ‖g z‖ₑ ∂μ := setLIntegral_mono' hA_m fun z hz => hz.2
          _ ≤ Ig := setLIntegral_le_lintegral _ _
      have hA_lt_top : μ A < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne'] at hA_le_Ig
        exact hIg_lt.not_ge hA_le_Ig
      have hopen_bd : ∀ U : Set (Space d × ℝ), IsOpen U → A ⊆ U → μ U < ⊤ →
          ENNReal.ofReal (lam + ε) * μ A ≤ ENNReal.ofReal lam * μ U := by
        intro U hU hAU hU_lt
        let QU : ℤ → STIdx d → Prop := fun m ν => stCube d m ν ⊆ U ∧ (stCube d m ν ∩ A).Nonempty
        have hm1_ex : ∃ m₁ : ℤ, ∀ m : ℤ, m ≤ m₁ → ∀ ν : STIdx d, ¬ QU m ν := by
          obtain ⟨n1, hn1⟩ := exists_nat_gt ((μ U).toReal + 1)
          refine ⟨-(n1 : ℤ), fun m hm ν hQ => ?_⟩
          have hvol_gt : μ U < μ (stCube d m ν) := by
            rw [show μ (stCube d m ν) = ENNReal.ofReal (((2 : ℝ) ^ (-m)) ^ (d + 1)) from volume_stCube d m ν,
              ← ENNReal.ofReal_toReal hU_lt.ne]
            refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
            have h1 : (n1 : ℝ) ≤ (2 : ℝ) ^ n1 := by exact_mod_cast (Nat.lt_two_pow_self (n := n1)).le
            have h2 : (2 : ℝ) ^ (n1 : ℤ) ≤ (2 : ℝ) ^ (-m) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            rw [zpow_natCast] at h2
            have h3 : (2 : ℝ) ^ (-m) ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := by
              have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-m) := one_le_zpow₀ (by norm_num) (by omega)
              calc (2 : ℝ) ^ (-m) = ((2 : ℝ) ^ (-m)) ^ 1 := (pow_one _).symm
                _ ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := pow_le_pow_right₀ hge1 (by omega)
            linarith
          exact hvol_gt.not_ge (measure_mono hQ.1)
        obtain ⟨m₁, hm₁⟩ := hm1_ex
        let ℳ : Set (ℤ × STIdx d) := {p : ℤ × STIdx d | IsMaxCube QU p.1 p.2}
        haveI : Countable ℳ := Subtype.countable
        have hℳ_disj : Pairwise (fun p₁ p₂ : ℳ => Disjoint (stCube d p₁.1.1 p₁.1.2) (stCube d p₂.1.1 p₂.1.2)) :=
          fun p₁ p₂ hne => isMaxCube_disjoint p₁.2 p₂.2 (fun h => hne (Subtype.ext h))
        have hA_cov : A ⊆ ⋃ p : ℳ, stCube d p.1.1 p.1.2 := by
          intro z hz
          obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU z (hAU hz)
          obtain ⟨k, hk⟩ := exists_nat_gt ((Real.sqrt d + 1) / r)
          have hsub_ball : stCube d (k : ℤ) (stCubeIdx d (k : ℤ) z) ⊆ U := by
            intro w hw
            apply hball
            rw [Metric.mem_ball, Prod.dist_eq]
            have hst := stDist_le_of_mem_stCube d (by omega) hw (mem_stCube_self d (k : ℤ) z)
            have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
            have h2nk : (2 : ℝ) ^ (-(k : ℤ)) ≤ r / (Real.sqrt d + 1) := by
              rw [zpow_neg, zpow_natCast]
              have hdiv : (Real.sqrt d + 1) / r < (2 : ℝ) ^ k := lt_of_lt_of_le hk h2k
              have hpos_sd : 0 < Real.sqrt d + 1 := by positivity
              rw [inv_le_comm₀ (by positivity) (div_pos hr_pos hpos_sd), inv_div]
              exact hdiv.le
            have hsqrt_nn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
            have hmax_lt : stDist w z < r := by
              have h1 : Real.sqrt d * (2 : ℝ) ^ (-(k : ℤ)) ≤ Real.sqrt d * (r / (Real.sqrt d + 1)) :=
                mul_le_mul_of_nonneg_left h2nk hsqrt_nn
              have h2 : Real.sqrt d * (r / (Real.sqrt d + 1)) < r := by
                rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
                nlinarith
              linarith
            unfold stDist at hmax_lt
            exact max_lt (by simpa [dist_eq_norm] using (le_max_left _ _).trans_lt hmax_lt)
              (by simpa [Real.dist_eq] using (le_max_right _ _).trans_lt hmax_lt)
          have hQ : QU (k : ℤ) (stCubeIdx d (k : ℤ) z) := ⟨hsub_ball, ⟨z, mem_stCube_self d _ z, hz⟩⟩
          obtain ⟨p, ⟨_, hsub_p, hmax_p⟩, _⟩ := exists_unique_maxCube_containing hm₁ hQ
          exact Set.mem_iUnion.mpr ⟨⟨p, hmax_p⟩, hsub_p (mem_stCube_self d _ z)⟩
        have hℳ_notP : ∀ p : ℳ, ∫⁻ w in stCube d p.1.1 p.1.2, ‖g w‖ₑ ∂μ ≤
            ENNReal.ofReal lam * μ (stCube d p.1.1 p.1.2) := by
          intro p
          by_contra hgt
          have hP : P p.1.1 p.1.2 := not_le.mp hgt
          obtain ⟨q, ⟨_, hsub_q, hmax_q⟩, _⟩ := exists_unique_maxCube_containing hm₀ hP
          obtain ⟨z, hz_cube, hz_A⟩ := p.2.1.2
          exact hz_A.1 (Set.mem_iUnion.mpr ⟨⟨q, hmax_q⟩, hsub_q hz_cube⟩)
        have hlin_M : ∫⁻ z in ⋃ p : ℳ, stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ =
            ∑' p : ℳ, ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ :=
          lintegral_iUnion (fun p : ℳ => stCube_measurableSet d p.1.1 p.1.2) hℳ_disj _
        have hvol_M : μ (⋃ p : ℳ, stCube d p.1.1 p.1.2) = ∑' p : ℳ, μ (stCube d p.1.1 p.1.2) :=
          measure_iUnion hℳ_disj (fun p : ℳ => stCube_measurableSet d p.1.1 p.1.2)
        calc ENNReal.ofReal (lam + ε) * μ A
            = ∫⁻ _z in A, ENNReal.ofReal (lam + ε) ∂μ := by rw [setLIntegral_const]
          _ ≤ ∫⁻ z in A, ‖g z‖ₑ ∂μ := setLIntegral_mono' hA_m fun z hz => hz.2
          _ ≤ ∫⁻ z in ⋃ p : ℳ, stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := lintegral_mono_set hA_cov
          _ = ∑' p : ℳ, ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ := hlin_M
          _ ≤ ∑' p : ℳ, ENNReal.ofReal lam * μ (stCube d p.1.1 p.1.2) := tsum_le_tsum hℳ_notP
          _ = ENNReal.ofReal lam * ∑' p : ℳ, μ (stCube d p.1.1 p.1.2) := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal lam * μ (⋃ p : ℳ, stCube d p.1.1 p.1.2) := by rw [hvol_M]
          _ ≤ ENNReal.ofReal lam * μ U :=
              mul_le_mul' le_rfl (measure_mono (Set.iUnion_subset fun p => p.2.1.1))
      -- Conclude `μ A = 0` by outer regularity of `μ`
      by_contra hne0
      have hlt_r : μ A < ENNReal.ofReal ((lam + ε) / lam) * μ A := by
        have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal ((lam + ε) / lam) := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by rw [one_lt_div hlam]; linarith)
        rw [mul_comm (ENNReal.ofReal ((lam + ε) / lam))]
        conv_lhs => rw [← mul_one (μ A)]
        exact ENNReal.mul_lt_mul_right hne0 hA_lt_top.ne h1
      obtain ⟨U, hAU, hU_open, hU_lt⟩ := Set.exists_isOpen_lt_of_lt A (ENNReal.ofReal ((lam + ε) / lam) * μ A) hlt_r
      have hU_fin : μ U < ⊤ := hU_lt.trans (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_lt_top)
      have h1 := hopen_bd U hU_open hAU hU_fin
      have h2 : ENNReal.ofReal lam * μ U < ENNReal.ofReal (lam + ε) * μ A := by
        calc ENNReal.ofReal lam * μ U
            < ENNReal.ofReal lam * (ENNReal.ofReal ((lam + ε) / lam) * μ A) :=
              ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hlam).ne' ENNReal.ofReal_ne_top hU_lt
          _ = ENNReal.ofReal (lam + ε) * μ A := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, mul_div_cancel₀ _ hlam.ne']
      exact (h1.trans_lt h2).false
    have hUnion : μ (⋃ n : ℕ, {z ∈ Ωᶜ | ENNReal.ofReal (lam + 1 / ((n : ℝ) + 1)) ≤ ‖g z‖ₑ}) = 0 :=
      measure_iUnion_null hzero_eps
    have hsub : {z : Space d × ℝ | ¬ (z ∈ Ωᶜ → ‖g z‖ ≤ lam)} ⊆
        ⋃ n : ℕ, {z ∈ Ωᶜ | ENNReal.ofReal (lam + 1 / ((n : ℝ) + 1)) ≤ ‖g z‖ₑ} := by
      intro z hz
      simp only [Set.mem_setOf_eq, not_imp, not_le] at hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz.2)
      refine Set.mem_iUnion.mpr ⟨n, hz.1, ?_⟩
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by linarith)
    exact measure_mono_null hsub hUnion
  -- Good function `L¹` and `L²` bounds
  have hg_good_L1 : ∫⁻ z : Space d × ℝ, ‖g_good z‖ₑ ∂μ ≤ Ig := by
    have hsplit : ∫⁻ z : Space d × ℝ, ‖g_good z‖ₑ ∂μ =
        (∫⁻ z in Ωᶜ, ‖g_good z‖ₑ ∂μ) + ∫⁻ z in Ω, ‖g_good z‖ₑ ∂μ := by
      rw [← lintegral_add_compl _ hΩ_m, add_comm]
    rw [hsplit]
    have h1 : ∫⁻ z in Ωᶜ, ‖g_good z‖ₑ ∂μ = ∫⁻ z in Ωᶜ, ‖g z‖ₑ ∂μ :=
      setLIntegral_congr_fun hΩ_m.compl fun z hz => by rw [hg_good_off z hz]
    have h2 : ∫⁻ z in Ω, ‖g_good z‖ₑ ∂μ ≤ ∫⁻ z in Ω, ‖g z‖ₑ ∂μ := by
      have hl1 : ∫⁻ z in Ω, ‖g_good z‖ₑ ∂μ = ∑' p : ℬ, ∫⁻ z in stCube d p.1.1 p.1.2, ‖g_good z‖ₑ ∂μ :=
        lintegral_iUnion (fun p : ℬ => stCube_measurableSet d p.1.1 p.1.2) hℬ_disj _
      have hl2 : ∫⁻ z in Ω, ‖g z‖ₑ ∂μ = ∑' p : ℬ, ∫⁻ z in stCube d p.1.1 p.1.2, ‖g z‖ₑ ∂μ :=
        lintegral_iUnion (fun p : ℬ => stCube_measurableSet d p.1.1 p.1.2) hℬ_disj _
      rw [hl1, hl2]
      refine tsum_le_tsum fun p => ?_
      rw [setLIntegral_congr_fun (stCube_measurableSet d p.1.1 p.1.2) fun z hz => by rw [hg_good_on p z hz],
        setLIntegral_const]
      dsimp only [avgCube]
      rw [Complex.real_smul, eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
      have hvol_ne0 : μ (stCube d p.1.1 p.1.2) ≠ 0 := by
        rw [show μ (stCube d p.1.1 p.1.2) = _ from volume_stCube d p.1.1 p.1.2]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hvol_netop : μ (stCube d p.1.1 p.1.2) ≠ ⊤ := by
        rw [show μ (stCube d p.1.1 p.1.2) = _ from volume_stCube d p.1.1 p.1.2]
        exact ENNReal.ofReal_ne_top
      have hcancel : ENNReal.ofReal (μ (stCube d p.1.1 p.1.2)).toReal⁻¹ * μ (stCube d p.1.1 p.1.2) = 1 := by
        conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hvol_netop]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
          inv_mul_cancel₀ (ENNReal.toReal_pos hvol_ne0 hvol_netop).ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal (μ (stCube d p.1.1 p.1.2)).toReal⁻¹ * ‖∫ w in stCube d p.1.1 p.1.2, g w ∂μ‖ₑ *
              μ (stCube d p.1.1 p.1.2)
          = (ENNReal.ofReal (μ (stCube d p.1.1 p.1.2)).toReal⁻¹ * μ (stCube d p.1.1 p.1.2)) *
              ‖∫ w in stCube d p.1.1 p.1.2, g w ∂μ‖ₑ := by ring
        _ = ‖∫ w in stCube d p.1.1 p.1.2, g w ∂μ‖ₑ := by rw [hcancel, one_mul]
        _ ≤ ∫⁻ w in stCube d p.1.1 p.1.2, ‖g w‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    rw [h1]
    exact (add_le_add le_rfl h2).trans (by rw [add_comm, lintegral_add_compl _ hΩ_m])
  have hg_good_int : Integrable g_good μ :=
    ⟨hg_good_sm.aestronglyMeasurable, hg_good_L1.trans_lt hIg_lt⟩
  have hg_good_ae_bd : ∀ᵐ z ∂μ, ‖g_good z‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) := by
    filter_upwards [hg_ae_off] with z hz
    by_cases hΩz : z ∈ Ω
    · rcases Set.mem_iUnion.mp hΩz with ⟨p, hp⟩
      rw [hg_good_on p z hp, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (havg_bd p)
    · rw [hg_good_off z hΩz, ← ofReal_norm]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
      exact ENNReal.ofReal_le_ofReal ((hz hΩz).trans (by nlinarith))
  have hg_good_L2 : ∫⁻ z : Space d × ℝ, ‖g_good z‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) * Ig := by
    have hpt : ∀ᵐ z ∂μ, ‖g_good z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) * ‖g_good z‖ₑ := by
      filter_upwards [hg_good_ae_bd] with z hz
      conv_lhs => rw [show (2 : ℝ) = 1 + 1 by norm_num,
        ENNReal.rpow_add_of_nonneg _ _ zero_le_one zero_le_one, ENNReal.rpow_one]
      exact mul_le_mul' hz le_rfl
    calc ∫⁻ z : Space d × ℝ, ‖g_good z‖ₑ ^ (2 : ℝ) ∂μ
        ≤ ∫⁻ z : Space d × ℝ, ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) * ‖g_good z‖ₑ ∂μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) * ∫⁻ z : Space d × ℝ, ‖g_good z‖ₑ ∂μ :=
          lintegral_const_mul _ hg_good_sm.measurable.eNorm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d + 1) * lam) * Ig := mul_le_mul' le_rfl hg_good_L1
  have hg_good_mem2 : MemLp g_good 2 μ := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_good_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (hg_good_L2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIg_lt)).ne
  -- Bad function `g_bad = g - g_good` and pieces `b_p`
  let g_bad : Space d × ℝ → ℂ := fun z => g z - g_good z
  have hg_bad_sm : StronglyMeasurable g_bad := hg_sm.sub hg_good_sm
  have hg_bad_int : Integrable g_bad μ := hg_int.sub hg_good_int
  let bp : ℬ → Space d × ℝ → ℂ := fun p => (stCube d p.1.1 p.1.2).indicator g_bad
  have hbp_sm : ∀ p : ℬ, StronglyMeasurable (bp p) :=
    fun p => hg_bad_sm.indicator (stCube_measurableSet d p.1.1 p.1.2)
  have hbp_int : ∀ p : ℬ, Integrable (bp p) μ :=
    fun p => hg_bad_int.indicator (stCube_measurableSet d p.1.1 p.1.2)
  have hbp_supp : ∀ p : ℬ, ∀ w, w ∉ stCube d p.1.1 p.1.2 → bp p w = 0 :=
    fun p w hw => Set.indicator_of_notMem hw _
  have hbp_zero : ∀ p : ℬ, ∫ w : Space d × ℝ, bp p w ∂μ = 0 := by
    intro p
    rw [integral_indicator (stCube_measurableSet d p.1.1 p.1.2)]
    have hcongr : ∫ w in stCube d p.1.1 p.1.2, g_bad w ∂μ =
        ∫ w in stCube d p.1.1 p.1.2, (g w - avgCube p) ∂μ :=
      setIntegral_congr_fun (stCube_measurableSet d p.1.1 p.1.2) fun w hw => by
        dsimp only [g_bad]; rw [hg_good_on p w hw]
    rw [hcongr]
    have hvol_netop : μ (stCube d p.1.1 p.1.2) ≠ ⊤ := by
      rw [show μ (stCube d p.1.1 p.1.2) = _ from volume_stCube d p.1.1 p.1.2]
      exact ENNReal.ofReal_ne_top
    have hvol_ne0 : μ (stCube d p.1.1 p.1.2) ≠ 0 := by
      rw [show μ (stCube d p.1.1 p.1.2) = _ from volume_stCube d p.1.1 p.1.2]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [integral_sub (hg_int.integrableOn) (integrableOn_const (hs := hvol_netop)),
      setIntegral_const]
    dsimp only [avgCube]
    rw [Measure.real_def, smul_smul, mul_inv_cancel₀ (ENNReal.toReal_pos hvol_ne0 hvol_netop).ne',
      one_smul, sub_self]
  have hbp_L1_sum : ∑' p : ℬ, ∫⁻ w : Space d × ℝ, ‖bp p w‖ₑ ∂μ ≤ 2 * Ig := by
    have hsum_eq : ∑' p : ℬ, ∫⁻ w : Space d × ℝ, ‖bp p w‖ₑ ∂μ = ∫⁻ w in Ω, ‖g_bad w‖ₑ ∂μ := by
      have hl : ∫⁻ w in Ω, ‖g_bad w‖ₑ ∂μ = ∑' p : ℬ, ∫⁻ w in stCube d p.1.1 p.1.2, ‖g_bad w‖ₑ ∂μ :=
        lintegral_iUnion (fun p : ℬ => stCube_measurableSet d p.1.1 p.1.2) hℬ_disj _
      rw [hl]
      congr 1; funext p
      rw [← lintegral_indicator (stCube_measurableSet d p.1.1 p.1.2)]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ stCube d p.1.1 p.1.2 <;> simp [bp, hw]
    rw [hsum_eq]
    calc ∫⁻ w in Ω, ‖g_bad w‖ₑ ∂μ ≤ ∫⁻ w : Space d × ℝ, ‖g_bad w‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ w : Space d × ℝ, (‖g w‖ₑ + ‖g_good w‖ₑ) ∂μ :=
          lintegral_mono fun w => eNorm_sub_le
      _ = Ig + ∫⁻ w : Space d × ℝ, ‖g_good w‖ₑ ∂μ := lintegral_add_left hg_sm.measurable.eNorm _
      _ ≤ Ig + Ig := add_le_add le_rfl hg_good_L1
      _ = 2 * Ig := (two_mul Ig).symm
  -- Enlarged bad set `Ω*`
  let Qstar : ℬ → Set (Space d × ℝ) := fun p =>
    {z : Space d × ℝ | stDist z (stCubeCenter d p.1.1 p.1.2) < 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1)}
  let Ωstar : Set (Space d × ℝ) := ⋃ p : ℬ, Qstar p
  have hΩstar_vol : μ Ωstar ≤ ENNReal.ofReal (C_star / lam) * Ig := by
    calc μ Ωstar ≤ ∑' p : ℬ, μ (Qstar p) := measure_iUnion_le _
      _ ≤ ∑' p : ℬ, ENNReal.ofReal C_star * μ (stCube d p.1.1 p.1.2) := by
          refine tsum_le_tsum fun p => ?_
          have hsub_p : Qstar p ⊆ {z : Space d × ℝ | stDist z (stCubeCenter d p.1.1 p.1.2) ≤
              4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1)} := fun z hz =>
            show stDist z (stCubeCenter d p.1.1 p.1.2) ≤ 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) from
              le_of_lt (show stDist z (stCubeCenter d p.1.1 p.1.2) < 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) from hz)
          have h1 := (measure_mono hsub_p).trans
            (volume_stDist_le d (by omega) (stCubeCenter d p.1.1 p.1.2) (by positivity))
          refine h1.trans (le_of_eq ?_)
          rw [show μ (stCube d p.1.1 p.1.2) = _ from volume_stCube d p.1.1 p.1.2,
            ← ENNReal.ofReal_mul hCstar_pos.le, hCstar, mul_pow]
          congr 1; ring
      _ = ENNReal.ofReal C_star * ∑' p : ℬ, μ (stCube d p.1.1 p.1.2) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C_star * (ENNReal.ofReal lam⁻¹ * Ig) := mul_le_mul' le_rfl hℬ_vol
      _ = ENNReal.ofReal (C_star / lam) * Ig := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCstar_pos.le, div_eq_mul_inv]
  -- Pointwise split: `stSqFn part g z ≤ 2 * stSqFn part g_good z + 2 * stSqFn part g_bad z`
  have hstSqFn_split : ∀ z : Space d × ℝ,
      stSqFn part g z ≤ 2 * stSqFn part g_good z + 2 * stSqFn part g_bad z := by
    intro z
    have hpiece_add : ∀ (k : ℕ) (w : Space d × ℝ),
        stPiece part (k + 1) g w = stPiece part (k + 1) g_good w + stPiece part (k + 1) g_bad w := by
      intro k w
      let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
      have hst_p : ∀ (h : Space d × ℝ → ℂ), StronglyMeasurable h → Integrable h μ →
          stPiece part (k + 1) h w =
            ∫ q : Space d × ℝ, (((s ^ (d + 1) : ℝ) : ℂ) *
              (etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ))) * h q ∂μ := by
        intro h hh_sm hh_int
        have hint_q : Integrable (fun q : Space d × ℝ => (((s ^ (d + 1) : ℝ) : ℂ) *
            (etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ))) * h q) μ := by
          refine (hh_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
          · have hc1 : Continuous fun q : Space d × ℝ => etaTildeKernel part (s • (w.1 - q.1)) :=
              (etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
            have hc2 : Continuous fun q : Space d × ℝ => (tempMollifier (s * (w.2 - q.2)) : ℂ) :=
              Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp
                (continuous_const.mul (continuous_const.sub continuous_snd)))
            exact ((stronglyMeasurable_const.mul (hc1.stronglyMeasurable.mul hc2.stronglyMeasurable)).mul hh_sm).aestronglyMeasurable
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have hle1 : (1 + stDist (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos
                (by linarith [stDist_nonneg (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)])
                (neg_nonpos.mpr (by positivity))
            have h1 := (hdec (s • (w.1 - q.1)) (s * (w.2 - q.2))).trans (mul_le_of_le_one_right hC₀_pos.le hle1)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _)
        rw [integral_prod _ hint_q]
        unfold stPiece
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        dsimp only [s]; push_cast; rw [pow_succ]; ring
      rw [hst_p g hg_sm hg_int, hst_p g_good hg_good_sm hg_good_int, hst_p g_bad hg_bad_sm hg_bad_int]
      have hint_h : ∀ (h : Space d × ℝ → ℂ), StronglyMeasurable h → Integrable h μ →
          Integrable (fun q : Space d × ℝ => (((s ^ (d + 1) : ℝ) : ℂ) *
            (etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ))) * h q) μ := by
        intro h hh_sm hh_int
        refine (hh_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
        · have hc1 : Continuous fun q : Space d × ℝ => etaTildeKernel part (s • (w.1 - q.1)) :=
            (etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
          have hc2 : Continuous fun q : Space d × ℝ => (tempMollifier (s * (w.2 - q.2)) : ℂ) :=
            Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp
              (continuous_const.mul (continuous_const.sub continuous_snd)))
          exact ((stronglyMeasurable_const.mul (hc1.stronglyMeasurable.mul hc2.stronglyMeasurable)).mul hh_sm).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hle1 : (1 + stDist (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos
              (by linarith [stDist_nonneg (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)])
              (neg_nonpos.mpr (by positivity))
          have h1 := (hdec (s • (w.1 - q.1)) (s * (w.2 - q.2))).trans (mul_le_of_le_one_right hC₀_pos.le hle1)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _)
      rw [← integral_add (hint_h g_good hg_good_sm hg_good_int) (hint_h g_bad hg_bad_sm hg_bad_int)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [g_bad]; ring
    have hsq_le : stSqFnSq part g z ≤ 2 * stSqFnSq part g_good z + 2 * stSqFnSq part g_bad z := by
      unfold stSqFnSq
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_le_tsum fun k => ?_
      unfold stCubeAvgSq
      rw [mul_left_comm (2 : ℝ≥0∞), mul_left_comm (2 : ℝ≥0∞), ← mul_add]
      refine mul_le_mul' le_rfl ?_
      have hsm1 : StronglyMeasurable (stPiece part (k + 1) g_good) :=
        stronglyMeasurable_stPiece part (k + 1) hg_good_sm
      have hpt2 : ∀ w : Space d × ℝ,
          ‖stPiece part (k + 1) g w‖ₑ ^ (2 : ℝ) ≤
            2 * ‖stPiece part (k + 1) g_good w‖ₑ ^ (2 : ℝ) + 2 * ‖stPiece part (k + 1) g_bad w‖ₑ ^ (2 : ℝ) := by
        intro w; rw [hpiece_add k w]
        have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_two, Real.rpow_two, Real.rpow_two, h2eq,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri := norm_add_le (stPiece part (k + 1) g_good w) (stPiece part (k + 1) g_bad w)
        nlinarith [sq_nonneg (‖stPiece part (k + 1) g_good w‖ - ‖stPiece part (k + 1) g_bad w‖),
          norm_nonneg (stPiece part (k + 1) g_good w + stPiece part (k + 1) g_bad w),
          norm_nonneg (stPiece part (k + 1) g_good w), norm_nonneg (stPiece part (k + 1) g_bad w)]
      refine (lintegral_mono hpt2).trans ?_
      have hm2 : Measurable fun w : Space d × ℝ => 2 * ‖stPiece part (k + 1) g_good w‖ₑ ^ (2 : ℝ) :=
        measurable_const.mul (hsm1.measurable.eNorm.pow_const 2)
      rw [lintegral_add_left hm2, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    unfold stSqFn
    refine (ENNReal.rpow_le_rpow hsq_le (by norm_num)).trans ?_
    refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hsqrt2 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 := by
      have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [this, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h1
    exact add_le_add (mul_le_mul' hsqrt2 le_rfl) (mul_le_mul' hsqrt2 le_rfl)
  -- Bound 1: Good part via `stSqFn_L2_bound` + Markov
  have hgood_meas : μ {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_good z} ≤
      ENNReal.ofReal (16 * B₂ * (2 : ℝ) ^ (d + 1) / lam) * Ig := by
    have hsub : {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_good z} ⊆
        {z : Space d × ℝ | ENNReal.ofReal ((lam / 4) ^ 2) ≤ stSqFnSq part g_good z} := by
      intro z hz
      have h1 : (ENNReal.ofReal (lam / 4)) ^ (2 : ℝ) ≤ (stSqFn part g_good z) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hz.le (by norm_num)
      unfold stSqFn at h1
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at h1
      exact h1
    have hmark := mul_meas_ge_le_lintegral₀ (μ := μ) (measurable_stSqFnSq part g_good).aemeasurable
      (ENNReal.ofReal ((lam / 4) ^ 2))
    have h1 : μ {z : Space d × ℝ | ENNReal.ofReal ((lam / 4) ^ 2) ≤ stSqFnSq part g_good z} ≤
        ENNReal.ofReal (((lam / 4) ^ 2)⁻¹) * ∫⁻ z : Space d × ℝ, stSqFnSq part g_good z ∂μ := by
      calc μ {z | ENNReal.ofReal ((lam / 4) ^ 2) ≤ stSqFnSq part g_good z}
          = ENNReal.ofReal (((lam / 4) ^ 2)⁻¹) *
              (ENNReal.ofReal ((lam / 4) ^ 2) * μ {z | ENNReal.ofReal ((lam / 4) ^ 2) ≤ stSqFnSq part g_good z}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (((lam / 4) ^ 2)⁻¹) * ∫⁻ z : Space d × ℝ, stSqFnSq part g_good z ∂μ :=
            mul_le_mul' le_rfl hmark
    refine (measure_mono hsub).trans (h1.trans ?_)
    refine (mul_le_mul' le_rfl ((hL2 g_good hg_good_sm hg_good_int hg_good_mem2).trans
      (mul_le_mul' le_rfl hg_good_L2))).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp [hlam.ne']; ring
  -- Bound 2: Bad part outside `Ω*` via `stPiece_badCube_bound`!
  -- For each `p : ℬ`, get `Mp p : ℕ → Space d × ℝ → ℝ≥0∞` from `hbad_cube`
  have hMp_all : ∀ p : ℬ, ∃ M : ℕ → Space d × ℝ → ℝ≥0∞,
      (∀ k, Measurable (M k)) ∧
      (∀ (k : ℕ) (z w : Space d × ℝ),
        4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) ≤ stDist z (stCubeCenter d p.1.1 p.1.2) →
        w ∈ stCube d ((k + 1 : ℕ) : ℤ) (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) →
        ‖stPiece part (k + 1) (bp p) w‖ₑ ≤ M k z) ∧
      (∑' k : ℕ, ∫⁻ z in {z : Space d × ℝ | 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) ≤ stDist z (stCubeCenter d p.1.1 p.1.2)},
          M k z ∂μ ≤ ENNReal.ofReal C_bad * ∫⁻ w : Space d × ℝ, ‖bp p w‖ₑ ∂μ) :=
    fun p => hbad_cube p.1.1 p.1.2 (bp p) (hbp_sm p) (hbp_int p) (hbp_supp p) (hbp_zero p)
  choose Mp hMp_meas hMp_pt hMp_int using hMp_all
  -- Show `‖stPiece part (k + 1) g_bad w‖ₑ ≤ ∑' p : ℬ, ‖stPiece part (k + 1) (bp p) w‖ₑ`
  have hst_bad_le_tsum : ∀ (k : ℕ) (w : Space d × ℝ),
      ‖stPiece part (k + 1) g_bad w‖ₑ ≤ ∑' p : ℬ, ‖stPiece part (k + 1) (bp p) w‖ₑ := by
    intro k w
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    let Φ : Space d × ℝ → ℂ := fun q =>
      (((s ^ (d + 1) : ℝ) : ℂ) *
        (etaTildeKernel part (s • (w.1 - q.1)) * (tempMollifier (s * (w.2 - q.2)) : ℂ)))
    have hΦ_bd : ∀ q : Space d × ℝ, ‖Φ q‖ ≤ s ^ (d + 1) * C₀ := by
      intro q; dsimp only [Φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hle1 : (1 + stDist (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [stDist_nonneg (s • (w.1 - q.1), s * (w.2 - q.2)) (0, 0)])
          (neg_nonpos.mpr (by positivity))
      exact mul_le_mul_of_nonneg_left
        ((hdec (s • (w.1 - q.1)) (s * (w.2 - q.2))).trans (mul_le_of_le_one_right hC₀_pos.le hle1))
        (by positivity)
    have hΦ_c : Continuous Φ := by
      have hc1 : Continuous fun q : Space d × ℝ => etaTildeKernel part (s • (w.1 - q.1)) :=
        (etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
      have hc2 : Continuous fun q : Space d × ℝ => (tempMollifier (s * (w.2 - q.2)) : ℂ) :=
        Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp
          (continuous_const.mul (continuous_const.sub continuous_snd)))
      exact continuous_const.mul (hc1.mul hc2)
    have hprod_eq : ∀ (h : Space d × ℝ → ℂ), StronglyMeasurable h → Integrable h μ →
        stPiece part (k + 1) h w = ∫ q : Space d × ℝ, Φ q * h q ∂μ := by
      intro h hh_sm hh_int
      have hint_q : Integrable (fun q : Space d × ℝ => Φ q * h q) μ :=
        (hh_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' (hΦ_c.stronglyMeasurable.mul hh_sm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_bd q) (norm_nonneg _))
      rw [integral_prod _ hint_q]
      unfold stPiece
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      dsimp only [Φ, s]; push_cast; rw [pow_succ]; ring
    rw [hprod_eq g_bad hg_bad_sm hg_bad_int]
    -- Since `g_bad` vanishes outside `Ω = ⋃ p : ℬ, stCube p`, `∫ q, Φ q * g_bad q = ∑' p : ℬ, ∫ q in stCube p, Φ q * g_bad q`!
    have hg_bad_supp : ∀ q, q ∉ Ω → g_bad q = 0 := fun q hq => by
      dsimp only [g_bad]; rw [hg_good_off q hq, sub_self]
    have hΦg_int : Integrable (fun q : Space d × ℝ => Φ q * g_bad q) μ :=
      (hg_bad_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' (hΦ_c.stronglyMeasurable.mul hg_bad_sm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hΦ_bd q) (norm_nonneg _))
    have hrest : ∫ q : Space d × ℝ, Φ q * g_bad q ∂μ = ∫ q in Ω, Φ q * g_bad q ∂μ := by
      rw [← integral_indicator hΩ_m]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ Ω
      · rw [Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq]; dsimp only; rw [hg_bad_supp q hq, mul_zero]
    have hΩ_int : ∫ q in Ω, Φ q * g_bad q ∂μ = ∑' p : ℬ, ∫ q in stCube d p.1.1 p.1.2, Φ q * g_bad q ∂μ :=
      integral_iUnion (fun p : ℬ => stCube_measurableSet d p.1.1 p.1.2) hℬ_disj hΦg_int.integrableOn
    rw [hrest, hΩ_int]
    have hterm_eq : ∀ p : ℬ, (∫ q in stCube d p.1.1 p.1.2, Φ q * g_bad q ∂μ) = stPiece part (k + 1) (bp p) w := by
      intro p
      rw [hprod_eq (bp p) (hbp_sm p) (hbp_int p), ← integral_indicator (stCube_measurableSet d p.1.1 p.1.2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ stCube d p.1.1 p.1.2 <;> simp [bp, hq]
    simp_rw [hterm_eq]
    -- `‖∑' p, a p‖ₑ ≤ ∑' p, ‖a p‖ₑ`
    have hsbl : Summable (fun p : ℬ => ‖stPiece part (k + 1) (bp p) w‖) := by
      have hts_lt : ∑' p : ℬ, ‖stPiece part (k + 1) (bp p) w‖ₑ < ⊤ := by
        have hbd_p : ∀ p : ℬ, ‖stPiece part (k + 1) (bp p) w‖ₑ ≤
            ENNReal.ofReal (s ^ (d + 1) * C₀) * ∫⁻ q : Space d × ℝ, ‖bp p q‖ₑ ∂μ := by
          intro p; rw [hprod_eq (bp p) (hbp_sm p) (hbp_int p)]
          refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
          rw [← lintegral_const_mul _ (hbp_sm p).measurable.eNorm]
          refine lintegral_mono fun q => ?_
          rw [eNorm_mul, ← ofReal_norm]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hΦ_bd q)) le_rfl
        calc ∑' p : ℬ, ‖stPiece part (k + 1) (bp p) w‖ₑ
            ≤ ∑' p : ℬ, ENNReal.ofReal (s ^ (d + 1) * C₀) * ∫⁻ q : Space d × ℝ, ‖bp p q‖ₑ ∂μ := tsum_le_tsum hbd_p
          _ = ENNReal.ofReal (s ^ (d + 1) * C₀) * ∑' p : ℬ, ∫⁻ q : Space d × ℝ, ‖bp p q‖ₑ ∂μ := ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal (s ^ (d + 1) * C₀) * (2 * Ig) := mul_le_mul' le_rfl hbp_L1_sum
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hIg_lt)
      exact ENNReal.summable_toReal hts_lt.ne |>.congr fun p => by simp
    have hnorm_le := norm_tsum_le_tsum_norm hsbl
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm_le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsbl]
    congr 1; funext p; exact ofReal_norm _
  -- Pointwise bound on `stSqFn part g_bad z` for `z ∉ Ω*`:
  have hbad_pt : ∀ z : Space d × ℝ, z ∉ Ωstar →
      stSqFn part g_bad z ≤ ∑' k : ℕ, ∑' p : ℬ, Mp p k z := by
    intro z hz
    have hfar : ∀ p : ℬ, 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) ≤ stDist z (stCubeCenter d p.1.1 p.1.2) := by
      intro p
      exact not_lt.mp fun hlt => hz (Set.mem_iUnion.mpr ⟨p, hlt⟩)
    unfold stSqFn stSqFnSq
    -- Use `(∑' k, a_k)^{1/2} ≤ ∑' k, a_k^{1/2}`
    have hrpow_tsum : ∀ f : ℕ → ℝ≥0∞, (∑' k : ℕ, f k) ^ (1 / 2 : ℝ) ≤ ∑' k : ℕ, (f k) ^ (1 / 2 : ℝ) := by
      intro f
      have hsq : ∑' k : ℕ, f k ≤ (∑' k : ℕ, (f k) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
        have hfin : (∑ k ∈ Finset.range n, f k) ^ (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range n, (f k) ^ (1 / 2 : ℝ) := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans (add_le_add ih le_rfl)
        have hle_tsum : ∑ k ∈ Finset.range n, (f k) ^ (1 / 2 : ℝ) ≤ ∑' k : ℕ, (f k) ^ (1 / 2 : ℝ) := by
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun t : Finset ℕ => ∑ k ∈ t, (f k) ^ (1 / 2 : ℝ)) (Finset.range n)
        have h2 := ENNReal.rpow_le_rpow (hfin.trans hle_tsum) (by norm_num : (0 : ℝ) ≤ 2)
        rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
      have hhalf := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hhalf
    refine (hrpow_tsum _).trans (tsum_le_tsum fun k => ?_)
    -- Bound `(stCubeAvgSq part (k + 1) g_bad ν_z)^{1/2} ≤ ∑' p : ℬ, Mp p k z`
    let νz := stCubeIdx d ((k + 1 : ℕ) : ℤ) z
    let Ck : ℝ≥0∞ := ∑' p : ℬ, Mp p k z
    have hpt_w : ∀ w ∈ stCube d ((k + 1 : ℕ) : ℤ) νz, ‖stPiece part (k + 1) g_bad w‖ₑ ≤ Ck := by
      intro w hw
      exact (hst_bad_le_tsum k w).trans (tsum_le_tsum fun p => hMp_pt p k z w (hfar p) hw)
    have havg_le : stCubeAvgSq part (k + 1) g_bad νz ≤ Ck ^ (2 : ℝ) := by
      unfold stCubeAvgSq
      have hvol_ne0 : μ (stCube d ((k + 1 : ℕ) : ℤ) νz) ≠ 0 := by
        rw [show μ (stCube d ((k + 1 : ℕ) : ℤ) νz) = _ from volume_stCube d _ νz]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hvol_netop : μ (stCube d ((k + 1 : ℕ) : ℤ) νz) ≠ ⊤ := by
        rw [show μ (stCube d ((k + 1 : ℕ) : ℤ) νz) = _ from volume_stCube d _ νz]
        exact ENNReal.ofReal_ne_top
      calc (μ (stCube d ((k + 1 : ℕ) : ℤ) νz))⁻¹ *
              ∫⁻ w in stCube d ((k + 1 : ℕ) : ℤ) νz, ‖stPiece part (k + 1) g_bad w‖ₑ ^ (2 : ℝ) ∂μ
          ≤ (μ (stCube d ((k + 1 : ℕ) : ℤ) νz))⁻¹ *
              ∫⁻ _w in stCube d ((k + 1 : ℕ) : ℤ) νz, Ck ^ (2 : ℝ) ∂μ :=
            mul_le_mul' le_rfl (setLIntegral_mono' (stCube_measurableSet d _ νz) fun w hw =>
              ENNReal.rpow_le_rpow (hpt_w w hw) (by norm_num))
        _ = (μ (stCube d ((k + 1 : ℕ) : ℤ) νz))⁻¹ * (Ck ^ (2 : ℝ) * μ (stCube d ((k + 1 : ℕ) : ℤ) νz)) := by
            rw [setLIntegral_const]
        _ = ((μ (stCube d ((k + 1 : ℕ) : ℤ) νz))⁻¹ * μ (stCube d ((k + 1 : ℕ) : ℤ) νz)) * Ck ^ (2 : ℝ) := by ring
        _ = Ck ^ (2 : ℝ) := by rw [ENNReal.inv_mul_cancel hvol_ne0 hvol_netop, one_mul]
    calc (stCubeAvgSq part (k + 1) g_bad νz) ^ (1 / 2 : ℝ)
        ≤ (Ck ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow havg_le (by norm_num)
      _ = Ck := by rw [← ENNReal.rpow_mul]; norm_num
  -- Integrate `hbad_pt` over `Ωstarᶜ` and apply Markov!
  have hbad_L1 : ∫⁻ z in Ωstarᶜ, stSqFn part g_bad z ∂μ ≤ ENNReal.ofReal (2 * C_bad) * Ig := by
    have hΩstar_m : MeasurableSet Ωstar :=
      MeasurableSet.iUnion fun p => measurableSet_lt
        (((continuous_norm.comp (continuous_fst.sub continuous_const)).max
          ((continuous_snd.sub continuous_const).abs)).measurable) measurable_const
    calc ∫⁻ z in Ωstarᶜ, stSqFn part g_bad z ∂μ
        ≤ ∫⁻ z in Ωstarᶜ, (∑' k : ℕ, ∑' p : ℬ, Mp p k z) ∂μ :=
          setLIntegral_mono' hΩstar_m.compl fun z hz => hbad_pt z hz
      _ = ∑' k : ℕ, ∫⁻ z in Ωstarᶜ, (∑' p : ℬ, Mp p k z) ∂μ := by
          rw [lintegral_tsum]
          intro k
          have hm : Measurable fun z : Space d × ℝ => ∑' p : ℬ, Mp p k z := by
            have heq : (fun z : Space d × ℝ => ∑' p : ℬ, Mp p k z) =
                fun z => ⨆ s : Finset ℬ, ∑ p ∈ s, Mp p k z := by
              funext z; exact ENNReal.tsum_eq_iSup_sum
            rw [heq]
            exact Measurable.iSup fun s => Finset.measurable_sum s fun p _ => hMp_meas p k
          exact hm.aemeasurable
      _ = ∑' k : ℕ, ∑' p : ℬ, ∫⁻ z in Ωstarᶜ, Mp p k z ∂μ := by
          congr 1; funext k
          exact lintegral_tsum fun p => (hMp_meas p k).aemeasurable
      _ = ∑' p : ℬ, ∑' k : ℕ, ∫⁻ z in Ωstarᶜ, Mp p k z ∂μ := ENNReal.tsum_comm
      _ ≤ ∑' p : ℬ, ∑' k : ℕ, ∫⁻ z in {z : Space d × ℝ | 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) ≤
            stDist z (stCubeCenter d p.1.1 p.1.2)}, Mp p k z ∂μ := by
          refine tsum_le_tsum fun p => tsum_le_tsum fun k => ?_
          refine lintegral_mono_set fun z hz => ?_
          show 4 * Real.sqrt d * (2 : ℝ) ^ (-p.1.1) ≤ stDist z (stCubeCenter d p.1.1 p.1.2)
          exact not_lt.mp fun hlt => hz (Set.mem_iUnion.mpr ⟨p, hlt⟩)
      _ ≤ ∑' p : ℬ, ENNReal.ofReal C_bad * ∫⁻ w : Space d × ℝ, ‖bp p w‖ₑ ∂μ := tsum_le_tsum hMp_int
      _ = ENNReal.ofReal C_bad * ∑' p : ℬ, ∫⁻ w : Space d × ℝ, ‖bp p w‖ₑ ∂μ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C_bad * (2 * Ig) := mul_le_mul' le_rfl hbp_L1_sum
      _ = ENNReal.ofReal (2 * C_bad) * Ig := by
          rw [← mul_assoc, show ENNReal.ofReal C_bad * 2 = ENNReal.ofReal (2 * C_bad) by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hC_bad_pos.le, mul_comm]]
  have hbad_meas : μ (Ωstarᶜ ∩ {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z}) ≤
      ENNReal.ofReal (8 * C_bad / lam) * Ig := by
    have hΩstar_m : MeasurableSet Ωstar :=
      MeasurableSet.iUnion fun p => measurableSet_lt
        (((continuous_norm.comp (continuous_fst.sub continuous_const)).max
          ((continuous_snd.sub continuous_const).abs)).measurable) measurable_const
    have h1 : ENNReal.ofReal (lam / 4) *
        μ (Ωstarᶜ ∩ {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z}) ≤
        ∫⁻ z in Ωstarᶜ, stSqFn part g_bad z ∂μ := by
      have hset_m : MeasurableSet (Ωstarᶜ ∩ {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z}) :=
        hΩstar_m.compl.inter (measurableSet_lt measurable_const (measurable_stSqFn part g_bad))
      calc ENNReal.ofReal (lam / 4) *
              μ (Ωstarᶜ ∩ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z})
          = ∫⁻ _z in Ωstarᶜ ∩ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z},
              ENNReal.ofReal (lam / 4) ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Ωstarᶜ ∩ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z},
              stSqFn part g_bad z ∂μ := setLIntegral_mono' hset_m fun z hz => hz.2.le
        _ ≤ ∫⁻ z in Ωstarᶜ, stSqFn part g_bad z ∂μ := lintegral_mono_set Set.inter_subset_left
    calc μ (Ωstarᶜ ∩ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z})
        = ENNReal.ofReal ((lam / 4)⁻¹) * (ENNReal.ofReal (lam / 4) *
            μ (Ωstarᶜ ∩ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z})) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((lam / 4)⁻¹) * (ENNReal.ofReal (2 * C_bad) * Ig) :=
          mul_le_mul' le_rfl (h1.trans hbad_L1)
      _ = ENNReal.ofReal (8 * C_bad / lam) * Ig := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hlam.ne']; ring
  -- Combine all 3 pieces!
  have hcov : {z : Space d × ℝ | ENNReal.ofReal lam < stSqFn part g z} ⊆
      {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_good z} ∪
      (Ωstar ∪ (Ωstarᶜ ∩ {z : Space d × ℝ | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z})) := by
    intro z hz
    by_cases h1 : ENNReal.ofReal (lam / 4) < stSqFn part g_good z
    · exact Or.inl h1
    · right
      by_cases h2 : z ∈ Ωstar
      · exact Or.inl h2
      · right; refine ⟨h2, ?_⟩
        by_contra h3
        have hle1 : stSqFn part g_good z ≤ ENNReal.ofReal (lam / 4) := not_lt.mp h1
        have hle2 : stSqFn part g_bad z ≤ ENNReal.ofReal (lam / 4) := not_lt.mp h3
        have hsum : stSqFn part g z ≤ ENNReal.ofReal lam := by
          calc stSqFn part g z ≤ 2 * stSqFn part g_good z + 2 * stSqFn part g_bad z := hstSqFn_split z
            _ ≤ 2 * ENNReal.ofReal (lam / 4) + 2 * ENNReal.ofReal (lam / 4) :=
                add_le_add (mul_le_mul' le_rfl hle1) (mul_le_mul' le_rfl hle2)
            _ = ENNReal.ofReal lam := by
                rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        exact (not_le.mpr hz) hsum
  calc μ {z : Space d × ℝ | ENNReal.ofReal lam < stSqFn part g z}
      ≤ μ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_good z} +
          (μ Ωstar + μ (Ωstarᶜ ∩ {z | ENNReal.ofReal (lam / 4) < stSqFn part g_bad z})) :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ ENNReal.ofReal (16 * B₂ * (2 : ℝ) ^ (d + 1) / lam) * Ig +
          (ENNReal.ofReal (C_star / lam) * Ig + ENNReal.ofReal (8 * C_bad / lam) * Ig) :=
        add_le_add hgood_meas (add_le_add hΩstar_vol hbad_meas)
    _ = ENNReal.ofReal (B₁ / lam) * Ig := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hB₁]
        congr 2; ring

/-- **Restricted `L^{p, 1}` dyadic level-set bound for `stSqFn`** (direct geometric-series
interpolation between `stSqFn_weak_L1` and `stSqFn_L2_bound` for `‖g‖ ≤ 1_E`). -/
private lemma stSqFn_restricted_lorentz (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Space d × ℝ → ℂ) (E : Set (Space d × ℝ)),
      StronglyMeasurable g → MeasurableSet E → (volume.prod volume) E < ⊤ →
      (∀ z, ‖g z‖ ≤ 1) → (∀ z, z ∉ E → g z = 0) →
      ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ j) *
          ((volume.prod volume) {z : Space d × ℝ | ENNReal.ofReal ((2 : ℝ) ^ j) < stSqFn part g z}) ^ (1 / p) ≤
        ENNReal.ofReal C * ((volume.prod volume) E) ^ (1 / p) := by
  obtain ⟨B₁, hB₁_pos, hW1⟩ := stSqFn_weak_L1 d hd part
  obtain ⟨B₂, hB₂_pos, hL2⟩ := stSqFn_L2_bound d part
  have hp0 : 0 < p := by linarith
  have h1p_pos : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1; linarith
  have h2p_pos : 0 < 2 / p - 1 := by
    have : 1 < 2 / p := (one_lt_div hp0).mpr hp2; linarith
  set r₁ : ℝ := (2 : ℝ) ^ (-(1 - 1 / p)) with hr₁
  set r₂ : ℝ := (2 : ℝ) ^ (-(2 / p - 1)) with hr₂
  have hr₁_lt : r₁ < 1 := by
    rw [hr₁, ← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hr₂_lt : r₂ < 1 := by
    rw [hr₂, ← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  set C : ℝ := B₁ ^ (1 / p) / (1 - r₁) + B₂ ^ (1 / p) / (1 - r₂) with hC
  refine ⟨C, by positivity, fun g E hg_sm hE_m hE_lt hg_le1 hg_supp => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume
  have hL1_le : ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ ≤ μ E := by
    calc ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ
        = ∫⁻ z in E, ‖g z‖ₑ ∂μ := by
          rw [← lintegral_indicator hE_m]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ E
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hg_supp z hz, eNorm_zero]
      _ ≤ ∫⁻ _z in E, (1 : ℝ≥0∞) ∂μ := setLIntegral_mono' hE_m fun z _ => by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hg_le1 z)
      _ = μ E := by rw [setLIntegral_const, one_mul]
  have hL2_le : ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂μ ≤ μ E := by
    calc ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂μ
        = ∫⁻ z in E, ‖g z‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [← lintegral_indicator hE_m]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ E
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hg_supp z hz, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      _ ≤ ∫⁻ _z in E, (1 : ℝ≥0∞) ∂μ := setLIntegral_mono' hE_m fun z _ => by
          have h1 : ‖g z‖ₑ ≤ 1 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hg_le1 z)
          calc ‖g z‖ₑ ^ (2 : ℝ) ≤ (1 : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
            _ = 1 := ENNReal.one_rpow _
      _ = μ E := by rw [setLIntegral_const, one_mul]
  have hg_int : Integrable g μ := ⟨hg_sm.aestronglyMeasurable, hL1_le.trans_lt hE_lt⟩
  have hg_mem2 : MemLp g 2 μ := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hL2_le.trans_lt hE_lt).ne
  -- Split `∑' j : ℤ` into `j ≤ 0` (`j = -n`, `n : ℕ`) and `j > 0` (`j = n + 1`, `n : ℕ`)
  let F : ℤ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal ((2 : ℝ) ^ j) * (μ {z : Space d × ℝ | ENNReal.ofReal ((2 : ℝ) ^ j) < stSqFn part g z}) ^ (1 / p)
  have hZ_split : ∑' j : ℤ, F j ≤ (∑' n : ℕ, F (-(n : ℤ))) + ∑' n : ℕ, F ((n + 1 : ℕ) : ℤ) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hsplit_s : ∑ j ∈ s, F j =
        (∑ j ∈ s.filter (fun j : ℤ => j ≤ 0), F j) +
        (∑ j ∈ s.filter (fun j : ℤ => ¬ j ≤ 0), F j) :=
      (Finset.sum_filter_add_sum_filter_not s (fun j : ℤ => j ≤ 0) F).symm
    rw [hsplit_s]
    refine add_le_add ?_ ?_
    · let f₁ : ℤ → ℕ := fun j => (-j).toNat
      let g₁ : ℕ → ℝ≥0∞ := fun n => F (-(n : ℤ))
      have hinj₁ : ∀ a ∈ s.filter (fun j : ℤ => j ≤ 0), ∀ b ∈ s.filter (fun j : ℤ => j ≤ 0), f₁ a = f₁ b → a = b := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [f₁] at hab; omega
      have hcongr₁ : ∑ j ∈ s.filter (fun j : ℤ => j ≤ 0), F j =
          ∑ j ∈ s.filter (fun j : ℤ => j ≤ 0), g₁ (f₁ j) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          dsimp only [g₁, f₁]; congr 1; omega
      rw [hcongr₁, ← Finset.sum_image (f := g₁) hinj₁, tsum_eq_iSup_sum]
      exact le_iSup (fun t : Finset ℕ => ∑ n ∈ t, g₁ n) _
    · let f₂ : ℤ → ℕ := fun j => (j - 1).toNat
      let g₂ : ℕ → ℝ≥0∞ := fun n => F (((n + 1 : ℕ) : ℤ))
      have hinj₂ : ∀ a ∈ s.filter (fun j : ℤ => ¬ j ≤ 0), ∀ b ∈ s.filter (fun j : ℤ => ¬ j ≤ 0), f₂ a = f₂ b → a = b := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only [f₂] at hab; omega
      have hcongr₂ : ∑ j ∈ s.filter (fun j : ℤ => ¬ j ≤ 0), F j =
          ∑ j ∈ s.filter (fun j : ℤ => ¬ j ≤ 0), g₂ (f₂ j) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          dsimp only [g₂, f₂]; congr 1; omega
      rw [hcongr₂, ← Finset.sum_image (f := g₂) hinj₂, tsum_eq_iSup_sum]
      exact le_iSup (fun t : Finset ℕ => ∑ n ∈ t, g₂ n) _
  refine (le_of_eq (show (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ j) *
      (μ {z : Space d × ℝ | ENNReal.ofReal ((2 : ℝ) ^ j) < stSqFn part g z}) ^ (1 / p)) = ∑' j : ℤ, F j from rfl)).trans
    (hZ_split.trans ?_)
  -- Negative part `j = -n`: weak `(1, 1)`
  have hneg_le : ∑' n : ℕ, F (-(n : ℤ)) ≤ ENNReal.ofReal (B₁ ^ (1 / p) / (1 - r₁)) * (μ E) ^ (1 / p) := by
    have hterm : ∀ n : ℕ, F (-(n : ℤ)) ≤ ENNReal.ofReal (B₁ ^ (1 / p) * r₁ ^ n) * (μ E) ^ (1 / p) := by
      intro n
      dsimp only [F]
      have hlam : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      have hw := (hW1 g hg_sm hg_int ((2 : ℝ) ^ (-(n : ℤ))) hlam).trans (mul_le_mul' le_rfl hL1_le)
      calc ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) *
              (μ {z | ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) < stSqFn part g z}) ^ (1 / p)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) *
              (ENNReal.ofReal (B₁ / (2 : ℝ) ^ (-(n : ℤ))) * μ E) ^ (1 / p) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hw (one_div_pos.mpr hp0).le)
        _ = ENNReal.ofReal (B₁ ^ (1 / p) * r₁ ^ n) * (μ E) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← mul_assoc,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [Real.div_rpow hB₁_pos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_intCast (2 : ℝ) (-(n : ℤ)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast r₁ n, hr₁,
              ← Real.rpow_mul (by norm_num)]
            have h2exp : (2 : ℝ) ^ ((-(n : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-((((-(n : ℤ) : ℤ) : ℝ)) * (1 / p))) =
                (2 : ℝ) ^ (-(1 - 1 / p) * (n : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
            calc (2 : ℝ) ^ ((-(n : ℤ) : ℤ) : ℝ) * (B₁ ^ (1 / p) * (2 : ℝ) ^ (-((((-(n : ℤ) : ℤ) : ℝ)) * (1 / p))))
                = B₁ ^ (1 / p) * ((2 : ℝ) ^ ((-(n : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-((((-(n : ℤ) : ℤ) : ℝ)) * (1 / p)))) := by ring
              _ = B₁ ^ (1 / p) * (2 : ℝ) ^ (-(1 - 1 / p) * (n : ℝ)) := by rw [h2exp]
    calc ∑' n : ℕ, F (-(n : ℤ))
        ≤ ∑' n : ℕ, ENNReal.ofReal (B₁ ^ (1 / p) * r₁ ^ n) * (μ E) ^ (1 / p) := tsum_le_tsum hterm
      _ = (∑' n : ℕ, ENNReal.ofReal (B₁ ^ (1 / p) * r₁ ^ n)) * (μ E) ^ (1 / p) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (B₁ ^ (1 / p) / (1 - r₁)) * (μ E) ^ (1 / p) := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_geometric_of_lt_one (by positivity) hr₁_lt).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr₁_lt, ← div_eq_mul_inv]
  -- Positive part `j = n + 1`: strong `(2, 2)` + Markov
  have hpos_le : ∑' n : ℕ, F ((n + 1 : ℕ) : ℤ) ≤ ENNReal.ofReal (B₂ ^ (1 / p) / (1 - r₂)) * (μ E) ^ (1 / p) := by
    have hterm : ∀ n : ℕ, F ((n + 1 : ℕ) : ℤ) ≤ ENNReal.ofReal (B₂ ^ (1 / p) * r₂ ^ n) * (μ E) ^ (1 / p) := by
      intro n
      dsimp only [F]
      let lam : ℝ := (2 : ℝ) ^ ((n + 1 : ℕ) : ℤ)
      have hlam : 0 < lam := by positivity
      have hsub : {z : Space d × ℝ | ENNReal.ofReal lam < stSqFn part g z} ⊆
          {z : Space d × ℝ | ENNReal.ofReal (lam ^ 2) ≤ stSqFnSq part g z} := by
        intro z hz
        have h1 := ENNReal.rpow_le_rpow hz.le (by norm_num : (0 : ℝ) ≤ 2)
        unfold stSqFn at h1
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hlam.le (by norm_num), Real.rpow_two] at h1
        exact h1
      have hmark : μ {z : Space d × ℝ | ENNReal.ofReal lam < stSqFn part g z} ≤
          ENNReal.ofReal (B₂ / lam ^ 2) * μ E := by
        have hm := mul_meas_ge_le_lintegral₀ (μ := μ) (measurable_stSqFnSq part g).aemeasurable (ENNReal.ofReal (lam ^ 2))
        refine (measure_mono hsub).trans ?_
        calc μ {z | ENNReal.ofReal (lam ^ 2) ≤ stSqFnSq part g z}
            = ENNReal.ofReal ((lam ^ 2)⁻¹) *
                (ENNReal.ofReal (lam ^ 2) * μ {z | ENNReal.ofReal (lam ^ 2) ≤ stSqFnSq part g z}) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
                ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal ((lam ^ 2)⁻¹) * (ENNReal.ofReal B₂ * μ E) :=
              mul_le_mul' le_rfl (hm.trans ((hL2 g hg_sm hg_int hg_mem2).trans (mul_le_mul' le_rfl hL2_le)))
          _ = ENNReal.ofReal (B₂ / lam ^ 2) * μ E := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_comm ((lam ^ 2)⁻¹)]
      calc ENNReal.ofReal lam * (μ {z | ENNReal.ofReal lam < stSqFn part g z}) ^ (1 / p)
          ≤ ENNReal.ofReal lam * (ENNReal.ofReal (B₂ / lam ^ 2) * μ E) ^ (1 / p) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmark (one_div_pos.mpr hp0).le)
        _ ≤ ENNReal.ofReal (B₂ ^ (1 / p) * r₂ ^ n) * (μ E) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← mul_assoc,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le,
              ← ENNReal.ofReal_mul hlam.le]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [Real.div_rpow hB₂_pos.le (by positivity), div_eq_mul_inv,
              ← Real.rpow_two lam, ← Real.rpow_mul hlam.le, ← Real.rpow_neg hlam.le,
              ← Real.rpow_natCast r₂ n, hr₂, ← Real.rpow_mul (by norm_num)]
            have hlam_eq : lam = (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by
              dsimp only [lam]; rw [← Real.rpow_intCast]; simp
            have hpow_le : lam * lam ^ (-(2 * (1 / p))) ≤ (2 : ℝ) ^ (-(2 / p - 1) * (n : ℝ)) := by
              conv_lhs => lhs; rw [← Real.rpow_one lam]
              rw [← Real.rpow_add hlam, hlam_eq, ← Real.rpow_mul (by norm_num)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have h1 : ((n + 1 : ℕ) : ℝ) * (1 + -(2 * (1 / p))) = -(2 / p - 1) * (n : ℝ) - (2 / p - 1) := by
                push_cast; ring
              linarith
            calc lam * (B₂ ^ (1 / p) * lam ^ (-(2 * (1 / p))))
                = B₂ ^ (1 / p) * (lam * lam ^ (-(2 * (1 / p)))) := by ring
              _ ≤ B₂ ^ (1 / p) * (2 : ℝ) ^ (-(2 / p - 1) * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc ∑' n : ℕ, F ((n + 1 : ℕ) : ℤ)
        ≤ ∑' n : ℕ, ENNReal.ofReal (B₂ ^ (1 / p) * r₂ ^ n) * (μ E) ^ (1 / p) := tsum_le_tsum hterm
      _ = (∑' n : ℕ, ENNReal.ofReal (B₂ ^ (1 / p) * r₂ ^ n)) * (μ E) ^ (1 / p) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (B₂ ^ (1 / p) / (1 - r₂)) * (μ E) ^ (1 / p) := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_geometric_of_lt_one (by positivity) hr₂_lt).mul_left _),
            tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr₂_lt, ← div_eq_mul_inv]
  refine (add_le_add hneg_le hpos_le).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), hC]

/-! ### Proposition 8.3 helpers: single-slice `L²` Plancherel, single-cube `L¹` bounds, `L¹`–`L^{p₁}` interpolation -/

/-- `L²` Plancherel bound for a single fixed-time slice of `e^{-it|D|} \widetilde{P}_k^\circ`
on any bounded compactly supported `h : Space d → ℂ`. -/
private lemma eLpNorm_two_tildeWaveSlice_le {d : ℕ} (part : RadialDyadicPartition d)
    (k : ℕ) (t : ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ (∀ (k' : ℕ) (t' : ℝ) (h : Space d → ℂ),
      StronglyMeasurable h →
      (∃ M R : ℝ, 0 < R ∧ (∀ y, ‖h y‖ ≤ M) ∧ (∀ y, h y ≠ 0 → ‖y‖ ≤ R)) →
      eLpNorm (invFourierTransform (fun ξ =>
        ePhase (-(t' * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) *
          fourierTransform h ξ))) 2 volume ≤
        ENNReal.ofReal M₀ * eLpNorm h 2 volume) := by
  let _ := k; let _ := t
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  set M₀ : ℝ := 3 * Mη + 1 with hM₀
  refine ⟨M₀, by positivity, fun k' t' h hh_sm ⟨M, R, hR, hM, hsupp⟩ => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let s : ℝ := (2 : ℝ) ^ (k' : ℤ)
  have hs : 0 < s := by positivity
  -- Build Schwartz symbol `ψ(ξ) = e(-t' ‖ξ‖) * bumpAnnulus(2^{-k'} ξ)` and its inverse Fourier kernel `K`
  have hb_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (bumpAnnulus part) := by
    unfold bumpAnnulus
    exact ((part.smooth.comp (contDiff_const_smul _)).add
      (part.smooth.comp (contDiff_const_smul _))).add
      (part.smooth.comp (contDiff_const_smul _))
  have hb_bd : ∀ ζ : Space d, ‖bumpAnnulus part ζ‖ ≤ 3 * Mη := by
    intro ζ; unfold bumpAnnulus
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith [hMη ((2 : ℝ) ^ (1 : ℤ) • ζ), hMη ((2 : ℝ) ^ (0 : ℤ) • ζ), hMη ((2 : ℝ) ^ (-1 : ℤ) • ζ)]
  have hψ_cpt : HasCompactSupport (fun ξ : Space d =>
      ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (4 * s)) ?_
    intro ξ hξ; rw [mem_closedBall_zero_iff]; by_contra hgt
    refine Function.mem_support.mp hξ ?_
    have h4 : 4 ≤ ‖(2 : ℝ) ^ (-(k' : ℤ)) • ξ‖ := by
      rw [norm_two_zpow_smul]
      have hmul : (2 : ℝ) ^ (-(k' : ℤ)) * s = 1 := by dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp
      nlinarith [not_le.mp hgt, show (0 : ℝ) < (2 : ℝ) ^ (-(k' : ℤ)) by positivity]
    rw [bumpAnnulus_eq_zero_of_le_norm part h4, mul_zero]
  have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (fun ξ : Space d =>
      ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ)) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases h0 : ‖ξ‖ < (1 / 4 : ℝ) * s
    · have hev : (fun y : Space d => ePhase (-(t' * ‖y‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • y))
          =ᶠ[nhds ξ] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h0] with y hy
        have hle : ‖(2 : ℝ) ^ (-(k' : ℤ)) • y‖ ≤ 1 / 4 := by
          rw [norm_two_zpow_smul]
          have hmul : (2 : ℝ) ^ (-(k' : ℤ)) * s = 1 := by dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp
          nlinarith [hy, show (0 : ℝ) < (2 : ℝ) ^ (-(k' : ℤ)) by positivity]
        rw [bumpAnnulus_eq_zero_of_norm_le part hle, mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne0 : ξ ≠ 0 := by
        intro hz; rw [hz, norm_zero] at h0; linarith [not_lt.mp h0]
      have he_sm : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => ePhase (-(t' * ‖y‖))) ξ := by
        have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun y : Space d => -(t' * ‖y‖)) ξ :=
          (contDiffAt_const.mul (contDiffAt_norm_of_ne_zero hne0)).neg
        have he_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ePhase := by
          unfold ePhase
          exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
        exact he_cd.contDiffAt.comp ξ h1
      exact he_sm.mul ((hb_sm.comp (contDiff_const_smul _)).contDiffAt)
  let ψ : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
  let K : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv ψ
  -- Operator `avgOp K 1` equals `invFourierTransform (ψ * ℱ h)` on bounded compactly supported `h`!
  have havg_eq : invFourierTransform (fun ξ =>
      ePhase (-(t' * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) * fourierTransform h ξ)) =
      avgOp (fun u => K u) 1 h := by
    funext x
    have hK_eq : ∀ u : Space d, K u = tildeWaveKernel part k' u t' := by
      intro u
      have h1 := congrFun (SchwartzMap.fourierInv_coe ψ) u
      rw [h1, ← invFourierTransform_eq]; rfl
    have hint_prod : Integrable (fun p : Space d × Space d =>
        (ePhase (-(t' * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • p.1) *
          ePhase (inner ℝ x p.1)) * (h p.2 * ePhase (-inner ℝ p.2 p.1))) (volume.prod volume) := by
      have hdom1 : Integrable (fun ξ : Space d =>
          (Metric.closedBall (0 : Space d) (4 * s)).indicator (fun _ => 3 * Mη) ξ) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (4 * s)).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      have hdom2 : Integrable (fun y : Space d =>
          (Metric.closedBall (0 : Space d) R).indicator (fun _ => M) y) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      refine (hdom1.mul_prod hdom2).mono' ?_ (Filter.Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
      · have hc1 : Continuous fun p : Space d × Space d =>
            ePhase (-(t' * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • p.1) * ePhase (inner ℝ x p.1) :=
          ((continuous_ePhase.comp (continuous_neg.comp (continuous_const.mul (continuous_norm.comp continuous_fst)))).mul
            (hb_sm.continuous.comp ((continuous_const_smul _).comp continuous_fst))).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_fst)))
        have hc2 : Continuous fun p : Space d × Space d => ePhase (-inner ℝ p.2 p.1) :=
          continuous_ePhase.comp (continuous_neg.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))
        exact (hc1.stronglyMeasurable.mul ((hh_sm.comp_measurable measurable_snd).mul hc2.stronglyMeasurable)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, norm_ePhase,
          one_mul, mul_one, mul_one]
        by_cases hξ : ‖ξ‖ ≤ 4 * s
        · by_cases hy : ‖y‖ ≤ R
          · simp only [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ),
              Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
            exact mul_le_mul (hb_bd _) (hM y) (norm_nonneg _) (by positivity)
          · have hy0 : h y = 0 := by by_contra hne; exact hy (hsupp y hne)
            rw [hy0, norm_zero, mul_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
              (Set.indicator_nonneg (fun _ _ => hM0) _)
        · have hξ0 : bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) = 0 := by
            apply bumpAnnulus_eq_zero_of_le_norm part
            rw [norm_two_zpow_smul]
            have hmul : (2 : ℝ) ^ (-(k' : ℤ)) * s = 1 := by dsimp only [s]; rw [← zpow_add₀ (by norm_num)]; simp
            nlinarith [not_le.mp hξ, show (0 : ℝ) < (2 : ℝ) ^ (-(k' : ℤ)) by positivity]
          rw [hξ0, norm_zero, zero_mul]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Set.indicator_nonneg (fun _ _ => hM0) _)
    unfold invFourierTransform fourierTransform avgOp
    calc ∫ ξ : Space d, ePhase (-(t' * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) *
            ∫ y : Space d, h y * ePhase (-inner ℝ y ξ)) * ePhase (inner ℝ x ξ)
        = ∫ ξ : Space d, ∫ y : Space d,
            (ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) *
              ePhase (inner ℝ x ξ)) * (h y * ePhase (-inner ℝ y ξ)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [integral_const_mul]; ring
      _ = ∫ y : Space d, ∫ ξ : Space d,
            (ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) *
              ePhase (inner ℝ x ξ)) * (h y * ePhase (-inner ℝ y ξ)) := integral_integral_swap hint_prod
      _ = ∫ y : Space d, K (x - y) * h y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only; rw [hK_eq (x - y)]; unfold tildeWaveKernel invFourierTransform
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          have he : ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ) = ePhase (inner ℝ (x - y) ξ) := by
            rw [← ePhase_add, inner_sub_left, sub_eq_add_neg]
          calc ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) * ePhase (inner ℝ x ξ) *
                (h y * ePhase (-inner ℝ y ξ))
              = ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) *
                  (ePhase (inner ℝ x ξ) * ePhase (-inner ℝ y ξ)) * h y := by ring
            _ = _ := by rw [he]
      _ = ∫ u : Space d, K u * h (x - (1 : ℝ) • u) := by
          simp_rw [one_smul]
          rw [← integral_sub_left_eq_self (fun u => K u * h (x - u)) volume x]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => by simp)
  rw [havg_eq]
  -- Now bound `eLpNorm (avgOp K 1 h) 2 volume ≤ ENNReal.ofReal M₀ * eLpNorm h 2 volume` by Schwartz density!
  have hh_mem2 : MemLp h 2 volume := by
    have hlin : ∫⁻ y : Space d, ‖h y‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h1 : ∫⁻ y : Space d, ‖h y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (M ^ 2) * volume (Metric.closedBall (0 : Space d) R) := by
        rw [← setLIntegral_const]
        calc ∫⁻ y : Space d, ‖h y‖ₑ ^ (2 : ℝ)
            = ∫⁻ y in Metric.closedBall (0 : Space d) R, ‖h y‖ₑ ^ (2 : ℝ) := by
              rw [← lintegral_indicator measurableSet_closedBall]
              refine lintegral_congr fun y => ?_
              by_cases hy : y ∈ Metric.closedBall (0 : Space d) R
              · rw [Set.indicator_of_mem hy]
              · have hy0 : h y = 0 := by
                  by_contra hne; exact hy (mem_closedBall_zero_iff.mpr (hsupp y hne))
                rw [Set.indicator_of_notMem hy, hy0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
          _ ≤ ∫⁻ _y in Metric.closedBall (0 : Space d) R, ENNReal.ofReal (M ^ 2) :=
              setLIntegral_mono' measurableSet_closedBall fun y _ => by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
                exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM y) 2)
      exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0 : Space d) R).measure_lt_top)
    rw [memLp_iff_eLpNorm_of_pos (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlin.ne
  -- Plancherel on any Schwartz `φ`
  have hsch : ∀ φ : SchwartzMap (Space d) ℂ,
      eLpNorm (avgOp (fun u => K u) 1 (fun y => φ y)) 2 volume ≤
        ENNReal.ofReal M₀ * eLpNorm (fun y => φ y) 2 volume := by
    intro φ
    let Ψ : SchwartzMap (Space d) ℂ :=
      (hψ_cpt.mul_right).toSchwartzMap (hψ_sm.mul ((FourierTransform.fourier φ).smooth ⊤))
    have havg_φ : avgOp (fun u => K u) 1 (fun y => φ y) =
        fun x => (FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x := by
      funext x
      have hG_int : Integrable (fun ξ : Space d => fourierTransform (fun y => φ y) ξ) volume := by
        obtain ⟨g, hg⟩ := exists_schwartz_fourierTransform φ
        exact g.integrable.congr (Filter.Eventually.of_forall fun ξ => (hg ξ).symm)
      have hinv_eq : invFourierTransform (fun ξ : Space d => fourierTransform (fun y => φ y) ξ) =
          fun y => φ y := by
        funext y; rw [invFourierTransform_eq]
        have hfc : (fun ξ => fourierTransform (fun y => φ y) ξ) =
            fun ξ => (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ := by
          funext ξ; rw [fourierTransform_eq]; exact (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
        rw [hfc]
        have h1 := congrFun (SchwartzMap.fourierInv_coe (FourierTransform.fourier φ)) y
        rw [← h1, FourierTransform.fourierInv_fourier_eq]
      rw [← hinv_eq, ← invFourierTransform_mul_eq_avgOp K 1 hG_int x]
      have hsym_eq : (fun ξ : Space d => fourierTransform (fun u => K u) ((1 : ℝ) • ξ) *
          fourierTransform (fun y => φ y) ξ) = fun ξ => Ψ ξ := by
        funext ξ; rw [one_smul]
        have hft : fourierTransform (fun u => K u) ξ = ψ ξ := fourierTransform_fourierInv ψ ξ
        rw [hft, fourierTransform_eq]
        have hfc := congrFun (SchwartzMap.fourier_coe φ) ξ
        rw [← hfc]; rfl
      rw [hsym_eq, invFourierTransform_eq]
      exact (congrFun (SchwartzMap.fourierInv_coe Ψ) x).symm
    rw [havg_φ]
    have hsq_le : ∫⁻ x : Space d, ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (M₀ ^ 2) * ∫⁻ x : Space d, ‖φ x‖ₑ ^ (2 : ℝ) := by
      have hint1 : Integrable (fun x : Space d =>
          ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ ^ 2) volume := by
        have hm := (FourierTransformInv.fourierInv Ψ).memLp (p := 2) (by norm_num) (μ := volume)
        simpa [Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      have hint2 : Integrable (fun x : Space d => ‖φ x‖ ^ 2) volume := by
        have hm := φ.memLp (p := 2) (by norm_num) (μ := volume)
        simpa [Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      have hint3 : Integrable (fun ξ : Space d => ‖(FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2) volume := by
        have hm := (FourierTransform.fourier φ).memLp (p := 2) (by norm_num) (μ := volume)
        simpa [Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      have hintΨ : Integrable (fun ξ : Space d => ‖Ψ ξ‖ ^ 2) volume := by
        have hm := Ψ.memLp (p := 2) (by norm_num) (μ := volume)
        simpa [Real.rpow_two] using hm.integrable_norm_rpow (by norm_num) (by norm_num)
      have hlin1 : ∫⁻ x : Space d, ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x : Space d, ‖(FourierTransformInv.fourierInv Ψ : SchwartzMap (Space d) ℂ) x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      have hlin2 : ∫⁻ x : Space d, ‖φ x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x : Space d, ‖φ x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      rw [hlin1, hlin2, ← ENNReal.ofReal_mul (sq_nonneg M₀), SchwartzMap.integral_norm_sq_fourierInv Ψ,
        ← SchwartzMap.integral_norm_sq_fourier φ, ← integral_const_mul]
      refine ENNReal.ofReal_le_ofReal (integral_mono hintΨ (hint3.const_mul (M₀ ^ 2)) fun ξ => ?_)
      show ‖ePhase (-(t' * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ) *
          (FourierTransform.fourier φ : SchwartzMap (Space d) ℂ) ξ‖ ^ 2 ≤ _
      rw [norm_mul, norm_mul, norm_ePhase, one_mul, mul_pow]
      have hb_le : ‖bumpAnnulus part ((2 : ℝ) ^ (-(k' : ℤ)) • ξ)‖ ≤ M₀ := (hb_bd _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb_le 2) (sq_nonneg _)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (FourierTransformInv.fourierInv Ψ).continuous.stronglyMeasurable.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        φ.continuous.stronglyMeasurable.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine (ENNReal.rpow_le_rpow hsq_le (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg M₀) (by norm_num),
      ← Real.rpow_two M₀, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ M₀)]
    norm_num
  -- Extend from Schwartz `φ` to `h` via `exist_eLpNorm_sub_le` + Young's inequality!
  have hK_lt : ∫⁻ u : Space d, ‖K u‖ₑ < ⊤ := lintegral_enorm_schwartz_lt_top K
  set AK : ℝ := (∫⁻ u : Space d, ‖K u‖ₑ).toReal + 1 with hAK
  have hAK_pos : 0 < AK := by positivity
  have hK_bd : ∫⁻ u : Space d, ‖K u‖ₑ ≤ ENNReal.ofReal AK := by
    rw [← ENNReal.ofReal_toReal hK_lt.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  set δ : ℝ := (ε : ℝ) / (M₀ + AK) with hδ
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  obtain ⟨g0, hg0_cpt, hg0_sm, hg0_approx⟩ :=
    hh_mem2.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hδ_pos
  let φ : SchwartzMap (Space d) ℂ := hg0_cpt.toSchwartzMap hg0_sm
  have hdiff_sm : StronglyMeasurable (h - fun x => φ x) := hh_sm.sub φ.continuous.stronglyMeasurable
  have hdiff_mem : MemLp (h - fun x => φ x) 2 volume := hh_mem2.sub (φ.memLp (p := 2) (by norm_num) (μ := volume))
  have hsplit : avgOp (fun u => K u) 1 h =
      avgOp (fun u => K u) 1 (fun y => φ y) + avgOp (fun u => K u) 1 (h - fun y => φ y) := by
    funext x
    have hint1 : Integrable (fun u : Space d => K u * φ (x - (1 : ℝ) • u)) volume := by
      obtain ⟨Mφ, hMφ⟩ := φ.continuous.bounded_above_of_compact_support hg0_cpt
      exact K.integrable.mul_bdd (c := Mφ) (φ.continuous.comp (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => hMφ _)
    have hint2 : Integrable (fun u : Space d => K u * (h - fun z => φ z) (x - (1 : ℝ) • u)) volume := by
      have hK2 : MemLp (fun u : Space d => K u) 2 volume := K.memLp (p := 2) (by norm_num) (μ := volume)
      have hsh_sm : StronglyMeasurable fun u : Space d => (h - fun z => φ z) (x - (1 : ℝ) • u) :=
        hdiff_sm.comp_measurable (continuous_const.sub (continuous_const_smul 1)).measurable
      have hsh : MemLp (fun u : Space d => (h - fun z => φ z) (x - (1 : ℝ) • u)) 2 volume := by
        rw [memLp_iff_eLpNorm_of_pos (by norm_num),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsh_sm.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div, one_smul]
        rw [lintegral_sub_left_eq_self (fun z : Space d => ‖(h - fun w => φ w) z‖ₑ ^ (2 : ℝ)) x]
        have hlt := hdiff_mem.eLpNorm_lt_top
        rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hdiff_sm.aestronglyMeasurable,
          ENNReal.toReal_ofNat, one_div] at hlt
      exact hK2.integrable_mul hsh
    unfold avgOp
    dsimp only [Pi.add_apply]
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.sub_apply]; ring
  have htri_φ : eLpNorm (fun y => φ y) 2 volume ≤ eLpNorm h 2 volume + ENNReal.ofReal δ := by
    have heq : (fun y => φ y) = h + (-(h - fun y => φ y)) := by
      funext y; change φ y = h y + -(h y - φ y); ring
    rw [heq]
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [eLpNorm_neg]
    exact add_le_add le_rfl hg0_approx
  have hdiff_op : eLpNorm (avgOp (fun u => K u) 1 (h - fun y => φ y)) 2 volume ≤
      ENNReal.ofReal AK * ENNReal.ofReal δ := by
    have hsm_op : StronglyMeasurable (avgOp (fun u => K u) 1 (h - fun y => φ y)) := by
      unfold avgOp
      exact ((K.continuous.stronglyMeasurable.comp_measurable measurable_snd).mul
        (hdiff_sm.comp_measurable (continuous_fst.sub ((continuous_const_smul 1).comp continuous_snd)).measurable)).integral_prod_right'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm_op.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have h1 := lintegral_avgOp_rpow_le K.continuous hdiff_sm 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : ∫⁻ x : Space d, ‖(h - fun y => φ y) x‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal δ) ^ (2 : ℝ) := by
      have h3 : eLpNorm (h - fun y => φ y) 2 volume ^ (2 : ℝ) ≤ (ENNReal.ofReal δ) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hg0_approx (by norm_num : (0 : ℝ) ≤ 2)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hdiff_sm.aestronglyMeasurable,
        ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h3
      exact h3
    refine (ENNReal.rpow_le_rpow (h1.trans (mul_le_mul' (ENNReal.rpow_le_rpow hK_bd (by norm_num)) h2)) (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one, ENNReal.rpow_one]
  rw [hsplit]
  calc eLpNorm (avgOp (fun u => K u) 1 (fun y => φ y) + avgOp (fun u => K u) 1 (h - fun y => φ y)) 2 volume
      ≤ eLpNorm (avgOp (fun u => K u) 1 (fun y => φ y)) 2 volume +
          eLpNorm (avgOp (fun u => K u) 1 (h - fun y => φ y)) 2 volume := eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal M₀ * (eLpNorm h 2 volume + ENNReal.ofReal δ) + ENNReal.ofReal AK * ENNReal.ofReal δ :=
        add_le_add ((hsch φ).trans (mul_le_mul' le_rfl htri_φ)) hdiff_op
    _ = ENNReal.ofReal M₀ * eLpNorm h 2 volume + (ENNReal.ofReal M₀ + ENNReal.ofReal AK) * ENNReal.ofReal δ := by ring
    _ = ENNReal.ofReal M₀ * eLpNorm h 2 volume + (ε : ℝ≥0∞) := by
        congr 1
        rw [← ENNReal.ofReal_add (by positivity) hAK_pos.le, ← ENNReal.ofReal_mul (by positivity),
          hδ, mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_coe_nnreal]

/-- Elementary `L¹`–`L^{p₁}` Hölder interpolation for `1 < p < p₁`. -/
private lemma eLpNorm_interp_one_p1 {d : ℕ} {p p₁ : ℝ} (hp1 : 1 < p) (hpp1 : p < p₁)
    {F : Space d → ℂ} (hF : StronglyMeasurable F) :
    let θ : ℝ := (1 / p - 1 / p₁) / (1 - 1 / p₁)
    eLpNorm F (ENNReal.ofReal p) volume ≤
      (eLpNorm F 1 volume) ^ θ * (eLpNorm F (ENNReal.ofReal p₁) volume) ^ (1 - θ) := by
  intro θ
  have hp0 : 0 < p := by linarith
  have hp₁0 : 0 < p₁ := by linarith
  have hden : 0 < 1 - 1 / p₁ := by
    have : 1 / p₁ < 1 := (div_lt_one hp₁0).mpr (by linarith); linarith
  have hnum : 0 < 1 / p - 1 / p₁ := by
    have : 1 / p₁ < 1 / p := one_div_lt_one_div_of_lt hp0 hpp1; linarith
  have hθ_pos : 0 < θ := div_pos hnum hden
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one hden]
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1; linarith
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hconj : Real.HolderConjugate (1 / (p * θ)) (p₁ / (p * (1 - θ))) := by
    have hr1 : 1 < 1 / (p * θ) := by
      rw [one_lt_div (mul_pos hp0 hθ_pos)]
      dsimp only [θ]; rw [mul_div_assoc', div_lt_iff₀ hden]
      have : p * (1 / p - 1 / p₁) = 1 - p / p₁ := by field_simp [hp0.ne', hp₁0.ne']
      rw [this]
      have : 1 / p₁ < p / p₁ := div_lt_div_of_pos_right hp1 hp₁0
      linarith
    have hinv : (1 / (p * θ))⁻¹ + (p₁ / (p * (1 - θ)))⁻¹ = 1 := by
      rw [one_div, inv_inv, inv_div]
      have hθ_id : p * θ + p * (1 - θ) / p₁ = 1 := by
        dsimp only [θ]
        have hp1sub : p₁ - 1 ≠ 0 := by linarith
        have hden_eq : 1 - 1 / p₁ = (p₁ - 1) / p₁ := by field_simp [hp₁0.ne']
        rw [hden_eq]; field_simp [hp0.ne', hp₁0.ne', hp1sub]; ring
      exact hθ_id
    exact Real.holderConjugate_iff.mpr ⟨hr1, hinv⟩
  have hne_p : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hne_p1 : ENNReal.ofReal p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne_p ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne_p1 ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hp₁0.le]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
  have hsplit : (fun x : Space d => ‖F x‖ₑ ^ p) =
      fun x => (‖F x‖ₑ ^ (p * θ)) * (‖F x‖ₑ ^ (p * (1 - θ))) := by
    funext x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1; ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (hF.measurable.eNorm.pow_const (p * θ)).aemeasurable
    (hF.measurable.eNorm.pow_const (p * (1 - θ))).aemeasurable
  have hr1 : ∀ x : Space d, (‖F x‖ₑ ^ (p * θ)) ^ (1 / (p * θ)) = ‖F x‖ₑ := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (mul_pos hp0 hθ_pos).ne', ENNReal.rpow_one]
  have hr2 : ∀ x : Space d, (‖F x‖ₑ ^ (p * (1 - θ))) ^ (p₁ / (p * (1 - θ))) = ‖F x‖ₑ ^ p₁ := fun x => by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (mul_pos hp0 h1mθ_pos).ne']
  simp_rw [hr1, hr2] at hhold
  rw [hsplit]
  refine (ENNReal.rpow_le_rpow hhold (one_div_pos.mpr hp0).le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 1
  · congr 1; field_simp [hp0.ne']
  · congr 1; field_simp [hp0.ne', hp₁0.ne']

/-- Single-cube `L¹` bound for `tildeHalfWaveOp part k a` on a **small** cube (`1 ≤ m ≤ k`)
and a **large** cube (`m ≤ 0`, `1 ≤ k`). -/
private lemma tildeHalfWaveOp_L1_single_cube (d : ℕ) (hd : 3 ≤ d) (part : RadialDyadicPartition d) :
    ∃ C_sm C_lg : ℝ, 0 < C_sm ∧ 0 < C_lg ∧
      (∀ (k : ℕ) (m : ℤ) (ν : STIdx d) (a : Space d × ℝ → ℂ),
        1 ≤ k → 1 ≤ m → m ≤ (k : ℤ) →
        StronglyMeasurable a →
        (∃ M : ℝ, ∀ z, ‖a z‖ ≤ M) →
        (∀ z, a z ≠ 0 → z ∈ stCube d m ν ∧ z.2 ∈ Icc (99 / 100 : ℝ) (201 / 100)) →
        eLpNorm (tildeHalfWaveOp part k a) 1 volume ≤
          ENNReal.ofReal (C_sm * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) *
            ((volume.prod volume) (stCube d m ν)) ^ (1 / 2 : ℝ) *
            eLpNorm a 2 (volume.prod volume)) ∧
      (∀ (k : ℕ) (m : ℤ) (ν : STIdx d) (a : Space d × ℝ → ℂ),
        1 ≤ k → m ≤ 0 →
        StronglyMeasurable a →
        (∃ M : ℝ, ∀ z, ‖a z‖ ≤ M) →
        (∀ z, a z ≠ 0 → z ∈ stCube d m ν ∧ z.2 ∈ Icc (99 / 100 : ℝ) (201 / 100)) →
        eLpNorm (tildeHalfWaveOp part k a) 1 volume ≤
          ENNReal.ofReal C_lg *
            ((volume.prod volume) (stCube d m ν)) ^ (1 / 2 : ℝ) *
            eLpNorm a 2 (volume.prod volume)) := by
  obtain ⟨M₀, hM₀_pos, hslice_L2⟩ := eLpNorm_two_tildeWaveSlice_le part 1 1
  obtain ⟨C_tail, hC_tail_pos, hker_tail⟩ := lintegral_tildeWaveKernel_tail_le d hd part
  set c_sph : ℝ := 2 * (d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) with hc_sph
  have hc_sph_pos : 0 < c_sph := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity
  set c_ball : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) with hc_ball
  have hc_ball_pos : 0 < c_ball := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + 1); positivity
  set C_sm : ℝ := Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3)) * M₀ + C_tail with hCsm
  set C_lg : ℝ := Real.sqrt (c_ball * (Real.sqrt d + 6) ^ d) * Real.sqrt 2 * M₀ + C_tail with hClg
  refine ⟨C_sm, C_lg, by positivity, by positivity, ?_, ?_⟩
  · -- Part 1: Small cube `1 ≤ m ≤ k`
    intro k m ν a hk hm1 hmk ha_sm ⟨M, hM⟩ ha_supp
    let μ : Measure (Space d × ℝ) := volume.prod volume
    have ha_R : ∃ R : ℝ, 0 < R ∧ ∀ y t, a (y, t) ≠ 0 → ‖y‖ ≤ R ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100) := by
      let cW := stCubeCenter d m ν
      have hcW : cW ∈ stCube d m ν := by
        have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
        refine ⟨fun i => ?_, ?_⟩
        · change ((ν.1 i : ℝ) * (2 : ℝ) ^ (-m) ≤ ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) ∧
            ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) < ((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m))
          exact ⟨by nlinarith, by nlinarith⟩
        · simp only [cW, stCubeCenter]; exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨‖cW.1‖ + Real.sqrt d * (2 : ℝ) ^ (-m) + 1, by positivity, fun y t hne => ?_⟩
      obtain ⟨hW, ht⟩ := ha_supp (y, t) hne
      have hst := stDist_le_of_mem_stCube d (by omega) hW hcW
      have hny : ‖y - cW.1‖ ≤ Real.sqrt d * (2 : ℝ) ^ (-m) := (le_max_left _ _).trans hst
      have htri : ‖y‖ ≤ ‖cW.1‖ + ‖y - cW.1‖ := by
        have := norm_add_le cW.1 (y - cW.1); simpa [add_sub_cancel] using this
      exact ⟨by linarith, ht⟩
    obtain ⟨R, hR, ha_Rsupp⟩ := ha_R
    -- Trivial case: if `a` is identically 0
    by_cases ha_zero : ∀ z, a z = 0
    · have h0 : tildeHalfWaveOp part k a = 0 := by
        funext x; rw [tildeHalfWaveOp_eq_kernel_integral part k a ha_sm ⟨M, R, hR, hM, ha_Rsupp⟩ x]
        simp [ha_zero]
      rw [h0, eLpNorm_zero]; exact bot_le
    push Not at ha_zero
    obtain ⟨z₀, hz₀_ne⟩ := ha_zero
    obtain ⟨hz₀_W, hz₀_t⟩ := ha_supp z₀ hz₀_ne
    let cW := stCubeCenter d m ν
    have hcW : cW ∈ stCube d m ν := by
      have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
      refine ⟨fun i => ?_, ?_⟩
      · change ((ν.1 i : ℝ) * (2 : ℝ) ^ (-m) ≤ ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) ∧
          ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) < ((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m))
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [cW, stCubeCenter]; exact ⟨by nlinarith, by nlinarith⟩
    have h2nm_half : (2 : ℝ) ^ (-m) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-m) ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have h2nm_le : (2 : ℝ) ^ (-m) ≤ 1 := by linarith
    have htW_bd : 0 ≤ cW.2 ∧ cW.2 ≤ 3 := by
      have hdiff : |cW.2 - z₀.2| ≤ (2 : ℝ) ^ (-m) := by
        rw [abs_le]; constructor <;> linarith [hcW.2.1, hcW.2.2, hz₀_W.2.1, hz₀_W.2.2]
      rw [abs_le] at hdiff
      exact ⟨by linarith [hz₀_t.1], by linarith [hz₀_t.2]⟩
    -- Define shell `EW = {x | |‖x - cW.1‖ - cW.2| ≤ (√d + 3) * 2^{-m}}`
    let rW : ℝ := (Real.sqrt d + 3) * (2 : ℝ) ^ (-m)
    have hrW_nn : 0 ≤ rW := mul_nonneg (by linarith [Real.sqrt_nonneg d]) (by positivity)
    let EW : Set (Space d) := {x : Space d | |‖x - cW.1‖ - cW.2| ≤ rW}
    have hEW_m : MeasurableSet EW :=
      measurableSet_le (((continuous_norm.comp (continuous_id.sub continuous_const)).sub continuous_const).abs).measurable
        measurable_const
    have hEW_vol : volume EW ≤ ENNReal.ofReal (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3) * (2 : ℝ) ^ (-m)) := by
      refine (volume_sphericalShell_le d (by omega) cW.1 htW_bd.1 hrW_nn).trans (ENNReal.ofReal_le_ofReal ?_)
      have hrW_le : rW ≤ Real.sqrt d + 3 := by dsimp only [rW]; nlinarith [Real.sqrt_nonneg d]
      have hpow : (cW.2 + rW) ^ (d - 1) ≤ (3 + (Real.sqrt d + 3)) ^ (d - 1) :=
        pow_le_pow_left₀ (add_nonneg htW_bd.1 hrW_nn) (by linarith [htW_bd.2]) (d - 1)
      rw [← hc_sph]
      calc c_sph * (cW.2 + rW) ^ (d - 1) * rW
          ≤ c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * ((Real.sqrt d + 3) * (2 : ℝ) ^ (-m)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc_sph_pos.le) (by positivity)
        _ = _ := by ring
    -- `eLpNorm` 1 = `∫⁻ x in EW + ∫⁻ x in EWᶜ`
    have hsm_op : StronglyMeasurable (tildeHalfWaveOp part k a) := by
      have heq : tildeHalfWaveOp part k a = fun x =>
          ∫ t in Icc (99 / 100 : ℝ) (201 / 100), ∫ y : Space d, tildeWaveKernel part k (x - y) t * a (y, t) :=
        funext fun x => tildeHalfWaveOp_eq_kernel_integral part k a ha_sm ⟨M, R, hR, hM, ha_Rsupp⟩ x
      rw [heq]
      have hker_sm : StronglyMeasurable fun q : (Space d × ℝ) × Space d =>
          tildeWaveKernel part k (q.1.1 - q.2) q.1.2 := by
        unfold tildeWaveKernel invFourierTransform
        have hb_c : Continuous (bumpAnnulus part) := by
          unfold bumpAnnulus
          exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
            (part.smooth.continuous.comp (continuous_const_smul _))).add
            (part.smooth.continuous.comp (continuous_const_smul _))
        have hinner : Continuous fun w : ((Space d × ℝ) × Space d) × Space d =>
            ePhase (-(w.1.1.2 * ‖w.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • w.2) *
              ePhase (inner ℝ (w.1.1.1 - w.1.2) w.2) :=
          ((continuous_ePhase.comp (continuous_neg.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).mul
              (continuous_norm.comp continuous_snd)))).mul
            (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
            (continuous_ePhase.comp (continuous_inner.comp
              (((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub (continuous_snd.comp continuous_fst)).prodMk
                continuous_snd)))
        exact hinner.stronglyMeasurable.integral_prod_right'
      have ha_q : StronglyMeasurable fun q : (Space d × ℝ) × Space d => a (q.2, q.1.2) :=
        ha_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact (hker_sm.mul ha_q).integral_prod_right'.integral_prod_right'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm_op.aestronglyMeasurable]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
    rw [← lintegral_add_compl _ hEW_m]
    -- Part 1a: `∫⁻ x in EW, ‖tildeHalfWaveOp part k a x‖ₑ`
    have hIW_vol : volume (Ico ((ν.2 : ℝ) * (2 : ℝ) ^ (-m)) (((ν.2 : ℝ) + 1) * (2 : ℝ) ^ (-m))) =
        ENNReal.ofReal ((2 : ℝ) ^ (-m)) := by
      rw [Real.volume_Ico]; congr 1; ring
    have hvol_factor : ENNReal.ofReal ((2 : ℝ) ^ (-m)) =
        ENNReal.ofReal (((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) := by
      rw [show μ (stCube d m ν) = ENNReal.ofReal (((2 : ℝ) ^ (-m)) ^ (d + 1)) from volume_stCube d m ν,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-m)) (d + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_intCast (2 : ℝ) (-m),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hEW_int : ∫⁻ x in EW, ‖tildeHalfWaveOp part k a x‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3)) * M₀ *
          ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) *
          eLpNorm a 2 μ := by
      let S : ℝ → Space d → ℂ := fun t =>
        invFourierTransform (fun ξ => ePhase (-(t * ‖ξ‖)) *
          (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * fourierTransform (fun y => a (y, t)) ξ))
      let IW : Set ℝ := Ico ((ν.2 : ℝ) * (2 : ℝ) ^ (-m)) (((ν.2 : ℝ) + 1) * (2 : ℝ) ^ (-m))
      have hS_zero : ∀ t : ℝ, t ∉ IW → ∀ x : Space d, S t x = 0 := by
        intro t ht x; dsimp only [S]
        have ha0 : ∀ y : Space d, a (y, t) = 0 := fun y => by
          by_contra hne; exact ht (ha_supp (y, t) hne).1.2
        unfold fourierTransform invFourierTransform; simp [ha0]
      have hS_sm : StronglyMeasurable fun p : Space d × ℝ => S p.2 p.1 := by
        have hb_c : Continuous (bumpAnnulus part) := by
          unfold bumpAnnulus
          exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
            (part.smooth.continuous.comp (continuous_const_smul _))).add
            (part.smooth.continuous.comp (continuous_const_smul _))
        have hFT_sm : StronglyMeasurable fun q : (Space d × ℝ) × Space d =>
            fourierTransform (fun y => a (y, q.1.2)) q.2 := by
          unfold fourierTransform
          have hph : Continuous fun w : ((Space d × ℝ) × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
            continuous_ePhase.comp (continuous_neg.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
          exact ((ha_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))).mul
            hph.stronglyMeasurable).integral_prod_right'
        have hc1 : Continuous fun q : (Space d × ℝ) × Space d =>
            ePhase (-(q.1.2 * ‖q.2‖)) :=
          continuous_ePhase.comp (continuous_neg.comp ((continuous_snd.comp continuous_fst).mul (continuous_norm.comp continuous_snd)))
        have hc2 : Continuous fun q : (Space d × ℝ) × Space d =>
            bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • q.2) :=
          hb_c.comp ((continuous_const_smul _).comp continuous_snd)
        have hc3 : Continuous fun q : (Space d × ℝ) × Space d => ePhase (inner ℝ q.1.1 q.2) :=
          continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        exact ((hc1.stronglyMeasurable.mul (hc2.stronglyMeasurable.mul hFT_sm)).mul hc3.stronglyMeasurable).integral_prod_right'
      have hS_slice_sm : ∀ t : ℝ, StronglyMeasurable (S t) := fun t =>
        hS_sm.comp_measurable (measurable_id.prodMk measurable_const)
      have hS_L2 : ∀ t : ℝ, (∫⁻ x : Space d, ‖S t x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal M₀ * (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        intro t
        have ha_t_sm : StronglyMeasurable fun y : Space d => a (y, t) :=
          ha_sm.comp_measurable (measurable_id.prodMk measurable_const)
        have h1 := hslice_L2 k t (fun y => a (y, t)) ha_t_sm
          ⟨M, R, hR, fun y => hM (y, t), fun y hne => (ha_Rsupp y t hne).1⟩
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hS_slice_sm t).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha_t_sm.aestronglyMeasurable] at h1
        simpa only [ENNReal.toReal_ofNat] using h1
      have hCS_x : ∀ t : ℝ, ∫⁻ x in EW, ‖S t x‖ₑ ≤ (volume EW) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal M₀ * (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
        intro t
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict EW) Real.HolderConjugate.two_two
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable (hS_slice_sm t).measurable.eNorm.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
        refine hhold.trans (mul_le_mul' le_rfl ?_)
        refine (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)).trans (hS_L2 t)
      have hCS_t : ∫⁻ t in IW, (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          (volume IW) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
        have hm_t : Measurable fun t : ℝ => (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ((ha_sm.measurable.eNorm.pow_const 2).lintegral_prod_left').pow_const _
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict IW) Real.HolderConjugate.two_two
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hm_t.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
        have hr2 : ∀ t : ℝ, ((∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
            ∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ) := fun t => by
          rw [← ENNReal.rpow_mul]; norm_num
        simp_rw [hr2] at hhold
        refine hhold.trans (mul_le_mul' le_rfl ?_)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha_sm.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [lintegral_prod_symm _ (ha_sm.measurable.eNorm.pow_const 2).aemeasurable]
        exact setLIntegral_le_lintegral _ _
      calc ∫⁻ x in EW, ‖tildeHalfWaveOp part k a x‖ₑ
          ≤ ∫⁻ x in EW, ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), ‖S t x‖ₑ :=
            setLIntegral_mono' hEW_m fun x _ => eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x in EW, ∫⁻ t in IW, ‖S t x‖ₑ := by
            refine lintegral_mono fun x => ?_
            calc ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), ‖S t x‖ₑ
                ≤ ∫⁻ t : ℝ, ‖S t x‖ₑ := setLIntegral_le_lintegral _ _
              _ = ∫⁻ t in IW, ‖S t x‖ₑ := by
                  rw [← lintegral_indicator measurableSet_Ico]
                  refine lintegral_congr fun t => ?_
                  by_cases ht : t ∈ IW
                  · rw [Set.indicator_of_mem ht]
                  · rw [Set.indicator_of_notMem ht, hS_zero t ht x, eNorm_zero]
        _ = ∫⁻ t in IW, ∫⁻ x in EW, ‖S t x‖ₑ :=
            lintegral_lintegral_swap hS_sm.measurable.eNorm.aemeasurable
        _ ≤ ∫⁻ t in IW, (volume EW) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal M₀ * (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            lintegral_mono hCS_x
        _ = (volume EW) ^ (1 / 2 : ℝ) * ENNReal.ofReal M₀ *
              ∫⁻ t in IW, (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            have hm_t : Measurable fun t : ℝ => (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ((ha_sm.measurable.eNorm.pow_const 2).lintegral_prod_left').pow_const _
            simp_rw [← mul_assoc]
            exact lintegral_const_mul _ hm_t
        _ ≤ (volume EW) ^ (1 / 2 : ℝ) * ENNReal.ofReal M₀ * ((volume IW) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ) :=
            mul_le_mul' le_rfl hCS_t
        _ ≤ ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3)) * M₀ *
              ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) *
              eLpNorm a 2 μ := by
            have hvol_prod : (volume EW) ^ (1 / 2 : ℝ) * (volume IW) ^ (1 / 2 : ℝ) ≤
                ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3))) *
                  ENNReal.ofReal ((2 : ℝ) ^ (-m)) := by
              refine (mul_le_mul' (ENNReal.rpow_le_rpow hEW_vol (by norm_num))
                (le_of_eq (by rw [hIW_vol]))).trans (le_of_eq ?_)
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.sqrt_eq_rpow (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3)),
                mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-m)),
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
            calc (volume EW) ^ (1 / 2 : ℝ) * ENNReal.ofReal M₀ * ((volume IW) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ)
                = ((volume EW) ^ (1 / 2 : ℝ) * (volume IW) ^ (1 / 2 : ℝ)) * ENNReal.ofReal M₀ * eLpNorm a 2 μ := by ring
              _ ≤ (ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3))) *
                    ENNReal.ofReal ((2 : ℝ) ^ (-m))) * ENNReal.ofReal M₀ * eLpNorm a 2 μ :=
                  mul_le_mul' (mul_le_mul' hvol_prod le_rfl) le_rfl
              _ = ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3)) * M₀ *
                    ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) *
                    eLpNorm a 2 μ := by
                  rw [hvol_factor]
                  have heq_c : ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3))) *
                      ENNReal.ofReal (((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * ENNReal.ofReal M₀ =
                      ENNReal.ofReal (Real.sqrt (c_sph * (3 + (Real.sqrt d + 3)) ^ (d - 1) * (Real.sqrt d + 3)) * M₀ *
                        ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) := by
                    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                    congr 1; ring
                  rw [← heq_c]; ring
    -- Part 1b: `∫⁻ x in EWᶜ, ‖tildeHalfWaveOp part k a x‖ₑ` via `lintegral_tildeWaveKernel_tail_le`
    have hEWc_int : ∫⁻ x in EWᶜ, ‖tildeHalfWaveOp part k a x‖ₑ ≤
        ENNReal.ofReal (C_tail * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) *
          (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
      have hker_m : Measurable fun p : Space d × (Space d × ℝ) =>
          ‖tildeWaveKernel part k (p.1 - p.2.1) p.2.2‖ₑ * ‖a p.2‖ₑ := by
        have hker_sm : StronglyMeasurable fun q : Space d × (Space d × ℝ) =>
            tildeWaveKernel part k (q.1 - q.2.1) q.2.2 := by
          unfold tildeWaveKernel invFourierTransform
          have hb_c : Continuous (bumpAnnulus part) := by
            unfold bumpAnnulus
            exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
              (part.smooth.continuous.comp (continuous_const_smul _))).add
              (part.smooth.continuous.comp (continuous_const_smul _))
          have hinner : Continuous fun w : (Space d × (Space d × ℝ)) × Space d =>
              ePhase (-(w.1.2.2 * ‖w.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • w.2) *
                ePhase (inner ℝ (w.1.1 - w.1.2.1) w.2) :=
            ((continuous_ePhase.comp (continuous_neg.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul
                (continuous_norm.comp continuous_snd)))).mul
              (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
              (continuous_ePhase.comp (continuous_inner.comp
                (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
                  continuous_snd)))
          exact hinner.stronglyMeasurable.integral_prod_right'
        exact hker_sm.measurable.eNorm.mul (ha_sm.measurable.eNorm.comp measurable_snd)
      have hpt_x : ∀ x : Space d,
          ‖tildeHalfWaveOp part k a x‖ₑ ≤
            ∫⁻ p : Space d × ℝ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ * ‖a p‖ₑ ∂μ := by
        intro x
        rw [tildeHalfWaveOp_eq_kernel_integral part k a ha_sm ⟨M, R, hR, hM, ha_Rsupp⟩ x]
        calc ‖∫ t in Icc (99 / 100 : ℝ) (201 / 100), ∫ y : Space d, tildeWaveKernel part k (x - y) t * a (y, t)‖ₑ
            ≤ ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), ∫⁻ y : Space d, ‖tildeWaveKernel part k (x - y) t‖ₑ * ‖a (y, t)‖ₑ :=
              (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t =>
                (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => by rw [eNorm_mul]))
          _ ≤ ∫⁻ t : ℝ, ∫⁻ y : Space d, ‖tildeWaveKernel part k (x - y) t‖ₑ * ‖a (y, t)‖ₑ :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ p : Space d × ℝ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ * ‖a p‖ₑ ∂μ :=
              (lintegral_prod_symm _ (hker_m.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      -- For `p = (y, t) ∈ W` with `t ∈ [99/100, 201/100]` and `x ∈ EWᶜ`, `2 * 2^{-m} ≤ |‖x - y‖ - t|`!
      have hker_int_p : ∀ p : Space d × ℝ, p ∈ stCube d m ν → p.2 ∈ Icc (99 / 100 : ℝ) (201 / 100) →
          ∫⁻ x in EWᶜ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ ≤
            ENNReal.ofReal (C_tail * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) := by
        intro ⟨y, t⟩ hpW ht
        have hst := stDist_le_of_mem_stCube d (by omega) hpW hcW
        have hy_dist : ‖y - cW.1‖ ≤ Real.sqrt d * (2 : ℝ) ^ (-m) := (le_max_left _ _).trans hst
        have ht_dist : |t - cW.2| ≤ (2 : ℝ) ^ (-m) := by
          rw [abs_le]; constructor <;> linarith [hpW.2.1, hpW.2.2, hcW.2.1, hcW.2.2]
        have hsub : (fun x : Space d => x - y) '' EWᶜ ⊆ {z : Space d | 2 * (2 : ℝ) ^ (-m) ≤ |‖z‖ - t|} := by
          rintro z ⟨x, hx, rfl⟩
          have hgt : rW < |‖x - cW.1‖ - cW.2| := not_le.mp hx
          have h1 : |‖x - cW.1‖ - ‖x - y‖| ≤ ‖y - cW.1‖ := by
            have := abs_norm_sub_norm_le (x - cW.1) (x - y)
            have heq : (x - cW.1) - (x - y) = y - cW.1 := by abel
            rwa [heq] at this
          have h2 : |‖x - cW.1‖ - cW.2| ≤ |‖x - y‖ - t| + |‖x - cW.1‖ - ‖x - y‖| + |t - cW.2| := by
            have ha := abs_add_le (‖x - cW.1‖ - ‖x - y‖) (‖x - y‖ - cW.2)
            have hb := abs_add_le (‖x - y‖ - t) (t - cW.2)
            have heq1 : (‖x - cW.1‖ - ‖x - y‖) + (‖x - y‖ - cW.2) = ‖x - cW.1‖ - cW.2 := by ring
            have heq2 : (‖x - y‖ - t) + (t - cW.2) = ‖x - y‖ - cW.2 := by ring
            rw [heq1] at ha; rw [heq2] at hb; linarith
          dsimp only [rW] at hgt
          have hmul_eq : (Real.sqrt d + 3) * (2 : ℝ) ^ (-m) = Real.sqrt d * (2 : ℝ) ^ (-m) + 3 * (2 : ℝ) ^ (-m) := by ring
          rw [hmul_eq] at hgt
          show 2 * (2 : ℝ) ^ (-m) ≤ |‖x - y‖ - t|
          linarith
        have hshift : ∫⁻ x in EWᶜ, ‖tildeWaveKernel part k (x - y) t‖ₑ =
            ∫⁻ z in (fun x : Space d => x - y) '' EWᶜ, ‖tildeWaveKernel part k z t‖ₑ := by
          have himg_eq : (fun x : Space d => x - y) '' EWᶜ = (fun z : Space d => z + y) ⁻¹' EWᶜ := by
            ext z; simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨x, hx, h⟩ => by
                have hx_eq : z + y = x := by rw [← h, sub_add_cancel]
                exact hx_eq.symm ▸ hx,
              fun hz => ⟨z + y, hz, add_sub_cancel_right z y⟩⟩
          have himg_m : MeasurableSet ((fun x : Space d => x - y) '' EWᶜ) := by
            rw [himg_eq]; exact hEW_m.compl.preimage (continuous_id.add continuous_const).measurable
          rw [← lintegral_indicator hEW_m.compl, ← lintegral_indicator himg_m]
          conv_rhs => rw [← lintegral_sub_right_eq_self _ y]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ EWᶜ
          · have hx' : x - y ∈ (fun u : Space d => u - y) '' EWᶜ := ⟨x, hx, rfl⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
          · have hx' : x - y ∉ (fun u : Space d => u - y) '' EWᶜ := by
              rintro ⟨u, hu, heq⟩; exact hx (by have : u = x := sub_left_inj.mp heq; rwa [← this])
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        rw [hshift]
        have h1ge : 1 ≤ (2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m)) := by
          have h2 : (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ ((k : ℤ) - m) := by
            rw [← zpow_add₀ (by norm_num), sub_eq_add_neg]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℤ) - m) := one_le_zpow₀ (by norm_num) (by omega)
          nlinarith
        refine ((lintegral_mono_set hsub).trans (hker_tail k hk t ht (2 * (2 : ℝ) ^ (-m)) h1ge)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC_tail_pos.le
        have hdiff_ge : (2 : ℝ) ^ ((k : ℤ) - m) ≤ (2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m)) := by
          have h2 : (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-m) = (2 : ℝ) ^ ((k : ℤ) - m) := by
            rw [← zpow_add₀ (by norm_num), sub_eq_add_neg]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℤ) - m) := by positivity
          linarith
        have hpow_le : ((2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m))) ^ (-((d : ℝ) + 2)) ≤
            ((2 : ℝ) ^ ((k : ℤ) - m)) ^ (-(((d : ℝ) - 1) / 2)) := by
          calc ((2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m))) ^ (-((d : ℝ) + 2))
              ≤ ((2 : ℝ) ^ ((k : ℤ) - m)) ^ (-((d : ℝ) + 2)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hdiff_ge (neg_nonpos.mpr (by positivity))
            _ ≤ ((2 : ℝ) ^ ((k : ℤ) - m)) ^ (-(((d : ℝ) - 1) / 2)) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_zpow₀ (by norm_num) (by omega)) (by
                  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  linarith)
        calc ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) - 1) / 2) * ((2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m))) ^ (-((d : ℝ) + 2))
            ≤ ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) - 1) / 2) * ((2 : ℝ) ^ ((k : ℤ) - m)) ^ (-(((d : ℝ) - 1) / 2)) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2) := by
              rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_intCast (2 : ℝ) ((k : ℤ) - m),
                ← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; push_cast; ring
      -- Cauchy-Schwarz for `∫⁻ p in W, ‖a p‖ₑ ≤ (μ W)^{1/2} * eLpNorm a 2 μ`
      have ha_L1 : ∫⁻ p : Space d × ℝ, ‖a p‖ₑ ∂μ ≤ (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (stCube d m ν)) Real.HolderConjugate.two_two
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable ha_sm.measurable.eNorm.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
        have hrest : ∫⁻ p : Space d × ℝ, ‖a p‖ₑ ∂μ = ∫⁻ p in stCube d m ν, ‖a p‖ₑ ∂μ := by
          rw [← lintegral_indicator (stCube_measurableSet d m ν)]
          refine lintegral_congr fun p => ?_
          by_cases hp : p ∈ stCube d m ν
          · rw [Set.indicator_of_mem hp]
          · have h0 : a p = 0 := by by_contra hne; exact hp (ha_supp p hne).1
            rw [Set.indicator_of_notMem hp, h0, eNorm_zero]
        rw [hrest]
        refine hhold.trans (mul_le_mul' le_rfl ?_)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha_sm.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
      calc ∫⁻ x in EWᶜ, ‖tildeHalfWaveOp part k a x‖ₑ
          ≤ ∫⁻ x in EWᶜ, ∫⁻ p : Space d × ℝ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ * ‖a p‖ₑ ∂μ :=
            lintegral_mono hpt_x
        _ = ∫⁻ p : Space d × ℝ, (∫⁻ x in EWᶜ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ) * ‖a p‖ₑ ∂μ := by
            rw [lintegral_lintegral_swap hker_m.aemeasurable]
            refine lintegral_congr fun p => ?_
            have hm_x : Measurable fun x : Space d => ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ := by
              unfold tildeWaveKernel invFourierTransform
              have hb_c : Continuous (bumpAnnulus part) := by
                unfold bumpAnnulus
                exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
                  (part.smooth.continuous.comp (continuous_const_smul _))).add
                  (part.smooth.continuous.comp (continuous_const_smul _))
              have hinner : Continuous fun w : Space d × Space d =>
                  ePhase (-(p.2 * ‖w.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • w.2) *
                    ePhase (inner ℝ (w.1 - p.1) w.2) :=
                ((continuous_ePhase.comp (continuous_neg.comp (continuous_const.mul (continuous_norm.comp continuous_snd)))).mul
                  (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
                  (continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))
              exact hinner.stronglyMeasurable.integral_prod_right'.measurable.eNorm
            exact lintegral_mul_const _ hm_x
        _ ≤ ∫⁻ p : Space d × ℝ, ENNReal.ofReal (C_tail * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * ‖a p‖ₑ ∂μ := by
            refine lintegral_mono fun p => ?_
            by_cases hp : a p = 0
            · rw [hp, eNorm_zero, mul_zero, mul_zero]
            · obtain ⟨hpW, hpt⟩ := ha_supp p hp
              exact mul_le_mul' (hker_int_p p hpW hpt) le_rfl
        _ = ENNReal.ofReal (C_tail * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) * ∫⁻ p : Space d × ℝ, ‖a p‖ₑ ∂μ :=
            lintegral_const_mul _ ha_sm.measurable.eNorm
        _ ≤ ENNReal.ofReal (C_tail * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) *
              ((μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ) := mul_le_mul' le_rfl ha_L1
        _ = ENNReal.ofReal (C_tail * ((2 : ℝ) ^ (m : ℤ)) ^ (((d : ℝ) - 1) / 2)) *
              (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by ring
    refine (add_le_add hEW_int hEWc_int).trans (le_of_eq ?_)
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), hCsm]
    congr 3; ring
  · -- Part 2: Large cube `m ≤ 0`, `1 ≤ k`
    intro k m ν a hk hm0 ha_sm ⟨M, hM⟩ ha_supp
    let μ : Measure (Space d × ℝ) := volume.prod volume
    let cW := stCubeCenter d m ν
    have hcW : cW ∈ stCube d m ν := by
      have h2nm : (0 : ℝ) < (2 : ℝ) ^ (-m) := by positivity
      refine ⟨fun i => ?_, ?_⟩
      · change ((ν.1 i : ℝ) * (2 : ℝ) ^ (-m) ≤ ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) ∧
          ((ν.1 i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-m) < ((ν.1 i : ℝ) + 1) * (2 : ℝ) ^ (-m))
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [cW, stCubeCenter]; exact ⟨by nlinarith, by nlinarith⟩
    have ha_R : ∃ R : ℝ, 0 < R ∧ ∀ y t, a (y, t) ≠ 0 → ‖y‖ ≤ R ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100) := by
      refine ⟨‖cW.1‖ + Real.sqrt d * (2 : ℝ) ^ (-m) + 1, by positivity, fun y t hne => ?_⟩
      obtain ⟨hW, ht⟩ := ha_supp (y, t) hne
      have hst := stDist_le_of_mem_stCube d (by omega) hW hcW
      have hny : ‖y - cW.1‖ ≤ Real.sqrt d * (2 : ℝ) ^ (-m) := (le_max_left _ _).trans hst
      have htri : ‖y‖ ≤ ‖cW.1‖ + ‖y - cW.1‖ := by
        have := norm_add_le cW.1 (y - cW.1); simpa [add_sub_cancel] using this
      exact ⟨by linarith, ht⟩
    obtain ⟨R, hR, ha_Rsupp⟩ := ha_R
    have h2nm_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-m) := one_le_zpow₀ (by norm_num) (by omega)
    -- Define ball `EW = Metric.ball cW.1 ((√d + 6) * 2^{-m})`
    let rW : ℝ := (Real.sqrt d + 6) * (2 : ℝ) ^ (-m)
    let EW : Set (Space d) := Metric.ball cW.1 rW
    have hEW_m : MeasurableSet EW := Metric.isOpen_ball.measurableSet
    have hEW_vol : volume EW = ENNReal.ofReal (c_ball * (Real.sqrt d + 6) ^ d * ((2 : ℝ) ^ (-m)) ^ d) := by
      have hshift : volume EW = volume (Metric.ball (0 : Space d) rW) := by
        have heq : EW = (fun x => x + (-cW.1)) ⁻¹' Metric.ball (0 : Space d) rW := by
          ext x; simp [EW, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
        rw [heq, measure_preimage_add_right]
      rw [hshift, volume_ball_space d (by omega) (by positivity), ← hc_ball]
      congr 1; dsimp only [rW]; rw [mul_pow]; ring
    have hsm_op : StronglyMeasurable (tildeHalfWaveOp part k a) := by
      have heq : tildeHalfWaveOp part k a = fun x =>
          ∫ t in Icc (99 / 100 : ℝ) (201 / 100), ∫ y : Space d, tildeWaveKernel part k (x - y) t * a (y, t) :=
        funext fun x => tildeHalfWaveOp_eq_kernel_integral part k a ha_sm ⟨M, R, hR, hM, ha_Rsupp⟩ x
      rw [heq]
      have hker_sm : StronglyMeasurable fun q : (Space d × ℝ) × Space d =>
          tildeWaveKernel part k (q.1.1 - q.2) q.1.2 := by
        unfold tildeWaveKernel invFourierTransform
        have hb_c : Continuous (bumpAnnulus part) := by
          unfold bumpAnnulus
          exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
            (part.smooth.continuous.comp (continuous_const_smul _))).add
            (part.smooth.continuous.comp (continuous_const_smul _))
        have hinner : Continuous fun w : ((Space d × ℝ) × Space d) × Space d =>
            ePhase (-(w.1.1.2 * ‖w.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • w.2) *
              ePhase (inner ℝ (w.1.1.1 - w.1.2) w.2) :=
          ((continuous_ePhase.comp (continuous_neg.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).mul
              (continuous_norm.comp continuous_snd)))).mul
            (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
            (continuous_ePhase.comp (continuous_inner.comp
              (((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub (continuous_snd.comp continuous_fst)).prodMk
                continuous_snd)))
        exact hinner.stronglyMeasurable.integral_prod_right'
      have ha_q : StronglyMeasurable fun q : (Space d × ℝ) × Space d => a (q.2, q.1.2) :=
        ha_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact (hker_sm.mul ha_q).integral_prod_right'.integral_prod_right'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm_op.aestronglyMeasurable]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one]
    rw [← lintegral_add_compl _ hEW_m]
    -- Part 2a: `∫⁻ x in EW`
    have hEW_int : ∫⁻ x in EW, ‖tildeHalfWaveOp part k a x‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (c_ball * (Real.sqrt d + 6) ^ d) * Real.sqrt 2 * M₀) *
          (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
      let S : ℝ → Space d → ℂ := fun t =>
        invFourierTransform (fun ξ => ePhase (-(t * ‖ξ‖)) *
          (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * fourierTransform (fun y => a (y, t)) ξ))
      have hS_sm : StronglyMeasurable fun p : Space d × ℝ => S p.2 p.1 := by
        have hb_c : Continuous (bumpAnnulus part) := by
          unfold bumpAnnulus
          exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
            (part.smooth.continuous.comp (continuous_const_smul _))).add
            (part.smooth.continuous.comp (continuous_const_smul _))
        have hFT_sm : StronglyMeasurable fun q : (Space d × ℝ) × Space d =>
            fourierTransform (fun y => a (y, q.1.2)) q.2 := by
          unfold fourierTransform
          have hph : Continuous fun w : ((Space d × ℝ) × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
            continuous_ePhase.comp (continuous_neg.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
          exact ((ha_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))).mul
            hph.stronglyMeasurable).integral_prod_right'
        have hc1 : Continuous fun q : (Space d × ℝ) × Space d => ePhase (-(q.1.2 * ‖q.2‖)) :=
          continuous_ePhase.comp (continuous_neg.comp ((continuous_snd.comp continuous_fst).mul (continuous_norm.comp continuous_snd)))
        have hc2 : Continuous fun q : (Space d × ℝ) × Space d => bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • q.2) :=
          hb_c.comp ((continuous_const_smul _).comp continuous_snd)
        have hc3 : Continuous fun q : (Space d × ℝ) × Space d => ePhase (inner ℝ q.1.1 q.2) :=
          continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        exact ((hc1.stronglyMeasurable.mul (hc2.stronglyMeasurable.mul hFT_sm)).mul hc3.stronglyMeasurable).integral_prod_right'
      have hS_slice_sm : ∀ t : ℝ, StronglyMeasurable (S t) := fun t =>
        hS_sm.comp_measurable (measurable_id.prodMk measurable_const)
      have hCS_x : ∀ t : ℝ, ∫⁻ x in EW, ‖S t x‖ₑ ≤ (volume EW) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal M₀ * (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
        intro t
        have ha_t_sm : StronglyMeasurable fun y : Space d => a (y, t) :=
          ha_sm.comp_measurable (measurable_id.prodMk measurable_const)
        have h1 := hslice_L2 k t (fun y => a (y, t)) ha_t_sm
          ⟨M, R, hR, fun y => hM (y, t), fun y hne => (ha_Rsupp y t hne).1⟩
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hS_slice_sm t).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha_t_sm.aestronglyMeasurable] at h1
        simp only [ENNReal.toReal_ofNat] at h1
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict EW) Real.HolderConjugate.two_two
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable (hS_slice_sm t).measurable.eNorm.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
        exact hhold.trans (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)).trans h1))
      have hCS_t : ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Real.sqrt 2) * eLpNorm a 2 μ := by
        have hm_t : Measurable fun t : ℝ => (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ((ha_sm.measurable.eNorm.pow_const 2).lintegral_prod_left').pow_const _
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (99 / 100 : ℝ) (201 / 100)))
          Real.HolderConjugate.two_two (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hm_t.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
        have hr2 : ∀ t : ℝ, ((∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
            ∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ) := fun t => by rw [← ENNReal.rpow_mul]; norm_num
        simp_rw [hr2] at hhold
        have hvol_t : (volume (Icc (99 / 100 : ℝ) (201 / 100))) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt 2) := by
          rw [Real.volume_Icc, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
        refine hhold.trans (mul_le_mul' hvol_t ?_)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha_sm.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [lintegral_prod_symm _ (ha_sm.measurable.eNorm.pow_const 2).aemeasurable]
        exact setLIntegral_le_lintegral _ _
      calc ∫⁻ x in EW, ‖tildeHalfWaveOp part k a x‖ₑ
          ≤ ∫⁻ x in EW, ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), ‖S t x‖ₑ :=
            setLIntegral_mono' hEW_m fun x _ => eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), ∫⁻ x in EW, ‖S t x‖ₑ :=
            lintegral_lintegral_swap hS_sm.measurable.eNorm.aemeasurable
        _ ≤ ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), (volume EW) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal M₀ * (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            lintegral_mono hCS_x
        _ = (volume EW) ^ (1 / 2 : ℝ) * ENNReal.ofReal M₀ *
              ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            have hm_t : Measurable fun t : ℝ => (∫⁻ y : Space d, ‖a (y, t)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
              ((ha_sm.measurable.eNorm.pow_const 2).lintegral_prod_left').pow_const _
            simp_rw [← mul_assoc]; exact lintegral_const_mul _ hm_t
        _ ≤ (volume EW) ^ (1 / 2 : ℝ) * ENNReal.ofReal M₀ * (ENNReal.ofReal (Real.sqrt 2) * eLpNorm a 2 μ) :=
            mul_le_mul' le_rfl hCS_t
        _ ≤ ENNReal.ofReal (Real.sqrt (c_ball * (Real.sqrt d + 6) ^ d) * Real.sqrt 2 * M₀) *
              (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
            have hEW_le : (volume EW) ^ (1 / 2 : ℝ) ≤
                ENNReal.ofReal (Real.sqrt (c_ball * (Real.sqrt d + 6) ^ d)) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) := by
              rw [hEW_vol, show μ (stCube d m ν) = ENNReal.ofReal (((2 : ℝ) ^ (-m)) ^ (d + 1)) from volume_stCube d m ν,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.sqrt_eq_rpow (c_ball * (Real.sqrt d + 6) ^ d)]
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (by positivity)
              exact pow_le_pow_right₀ h2nm_ge1 (by omega)
            calc (volume EW) ^ (1 / 2 : ℝ) * ENNReal.ofReal M₀ * (ENNReal.ofReal (Real.sqrt 2) * eLpNorm a 2 μ)
                ≤ (ENNReal.ofReal (Real.sqrt (c_ball * (Real.sqrt d + 6) ^ d)) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ)) *
                    ENNReal.ofReal M₀ * (ENNReal.ofReal (Real.sqrt 2) * eLpNorm a 2 μ) :=
                  mul_le_mul' (mul_le_mul' hEW_le le_rfl) le_rfl
              _ = (ENNReal.ofReal (Real.sqrt (c_ball * (Real.sqrt d + 6) ^ d)) * ENNReal.ofReal (Real.sqrt 2) *
                    ENNReal.ofReal M₀) * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by ring
              _ = _ := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    -- Part 2b: `∫⁻ x in EWᶜ` via `lintegral_tildeWaveKernel_tail_le`
    have hEWc_int : ∫⁻ x in EWᶜ, ‖tildeHalfWaveOp part k a x‖ₑ ≤
        ENNReal.ofReal C_tail * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
      have hker_m : Measurable fun p : Space d × (Space d × ℝ) =>
          ‖tildeWaveKernel part k (p.1 - p.2.1) p.2.2‖ₑ * ‖a p.2‖ₑ := by
        have hker_sm : StronglyMeasurable fun q : Space d × (Space d × ℝ) =>
            tildeWaveKernel part k (q.1 - q.2.1) q.2.2 := by
          unfold tildeWaveKernel invFourierTransform
          have hb_c : Continuous (bumpAnnulus part) := by
            unfold bumpAnnulus
            exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
              (part.smooth.continuous.comp (continuous_const_smul _))).add
              (part.smooth.continuous.comp (continuous_const_smul _))
          have hinner : Continuous fun w : (Space d × (Space d × ℝ)) × Space d =>
              ePhase (-(w.1.2.2 * ‖w.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • w.2) *
                ePhase (inner ℝ (w.1.1 - w.1.2.1) w.2) :=
            ((continuous_ePhase.comp (continuous_neg.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul
                (continuous_norm.comp continuous_snd)))).mul
              (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
              (continuous_ePhase.comp (continuous_inner.comp
                (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
                  continuous_snd)))
          exact hinner.stronglyMeasurable.integral_prod_right'
        exact hker_sm.measurable.eNorm.mul (ha_sm.measurable.eNorm.comp measurable_snd)
      have hpt_x : ∀ x : Space d,
          ‖tildeHalfWaveOp part k a x‖ₑ ≤
            ∫⁻ p : Space d × ℝ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ * ‖a p‖ₑ ∂μ := by
        intro x
        rw [tildeHalfWaveOp_eq_kernel_integral part k a ha_sm ⟨M, R, hR, hM, ha_Rsupp⟩ x]
        calc ‖∫ t in Icc (99 / 100 : ℝ) (201 / 100), ∫ y : Space d, tildeWaveKernel part k (x - y) t * a (y, t)‖ₑ
            ≤ ∫⁻ t in Icc (99 / 100 : ℝ) (201 / 100), ∫⁻ y : Space d, ‖tildeWaveKernel part k (x - y) t‖ₑ * ‖a (y, t)‖ₑ :=
              (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t =>
                (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => by rw [eNorm_mul]))
          _ ≤ ∫⁻ t : ℝ, ∫⁻ y : Space d, ‖tildeWaveKernel part k (x - y) t‖ₑ * ‖a (y, t)‖ₑ :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ p : Space d × ℝ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ * ‖a p‖ₑ ∂μ :=
              (lintegral_prod_symm _ (hker_m.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      have hker_int_p : ∀ p : Space d × ℝ, p ∈ stCube d m ν → p.2 ∈ Icc (99 / 100 : ℝ) (201 / 100) →
          ∫⁻ x in EWᶜ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ ≤ ENNReal.ofReal C_tail := by
        intro ⟨y, t⟩ hpW ht
        have hst := stDist_le_of_mem_stCube d (by omega) hpW hcW
        have hy_dist : ‖y - cW.1‖ ≤ Real.sqrt d * (2 : ℝ) ^ (-m) := (le_max_left _ _).trans hst
        have hsub : (fun x : Space d => x - y) '' EWᶜ ⊆ {z : Space d | 2 * (2 : ℝ) ^ (-m) ≤ |‖z‖ - t|} := by
          rintro z ⟨x, hx, rfl⟩
          have hge : rW ≤ ‖x - cW.1‖ := by
            have := not_lt.mp (show ¬ dist x cW.1 < rW from hx)
            rwa [dist_eq_norm] at this
          have hxy : 6 * (2 : ℝ) ^ (-m) ≤ ‖x - y‖ := by
            have htri : ‖x - cW.1‖ ≤ ‖x - y‖ + ‖y - cW.1‖ := by
              have := norm_add_le (x - y) (y - cW.1); simpa [sub_add_sub_cancel] using this
            dsimp only [rW] at hge
            have hm_eq : (Real.sqrt d + 6) * (2 : ℝ) ^ (-m) = Real.sqrt d * (2 : ℝ) ^ (-m) + 6 * (2 : ℝ) ^ (-m) := by ring
            rw [hm_eq] at hge; linarith
          have hdiff : 2 * (2 : ℝ) ^ (-m) ≤ ‖x - y‖ - t := by linarith [ht.2]
          exact hdiff.trans (le_abs_self _)
        have hshift : ∫⁻ x in EWᶜ, ‖tildeWaveKernel part k (x - y) t‖ₑ =
            ∫⁻ z in (fun x : Space d => x - y) '' EWᶜ, ‖tildeWaveKernel part k z t‖ₑ := by
          have himg_eq : (fun x : Space d => x - y) '' EWᶜ = (fun z : Space d => z + y) ⁻¹' EWᶜ := by
            ext z; simp only [Set.mem_image, Set.mem_preimage]
            exact ⟨fun ⟨x, hx, h⟩ => by
                have hx_eq : z + y = x := by rw [← h, sub_add_cancel]
                exact hx_eq.symm ▸ hx,
              fun hz => ⟨z + y, hz, add_sub_cancel_right z y⟩⟩
          have himg_m : MeasurableSet ((fun x : Space d => x - y) '' EWᶜ) := by
            rw [himg_eq]; exact hEW_m.compl.preimage (continuous_id.add continuous_const).measurable
          rw [← lintegral_indicator hEW_m.compl, ← lintegral_indicator himg_m]
          conv_rhs => rw [← lintegral_sub_right_eq_self _ y]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ EWᶜ
          · have hx' : x - y ∈ (fun u : Space d => u - y) '' EWᶜ := ⟨x, hx, rfl⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
          · have hx' : x - y ∉ (fun u : Space d => u - y) '' EWᶜ := by
              rintro ⟨u, hu, heq⟩; exact hx (by have : u = x := sub_left_inj.mp heq; rwa [← this])
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        rw [hshift]
        have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := one_le_zpow₀ (by norm_num) (by omega)
        have h1ge : 1 ≤ (2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m)) := by nlinarith
        refine ((lintegral_mono_set hsub).trans (hker_tail k hk t ht (2 * (2 : ℝ) ^ (-m)) h1ge)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hmul1 : ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) - 1) / 2) *
            ((2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m))) ^ (-((d : ℝ) + 2)) ≤ 1 := by
          have hge_2k : (2 : ℝ) ^ (k : ℤ) ≤ (2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m)) := by nlinarith
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := by positivity
          calc ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) - 1) / 2) *
                ((2 : ℝ) ^ (k : ℤ) * (2 * (2 : ℝ) ^ (-m))) ^ (-((d : ℝ) + 2))
              ≤ ((2 : ℝ) ^ (k : ℤ)) ^ (((d : ℝ) - 1) / 2) * ((2 : ℝ) ^ (k : ℤ)) ^ (-((d : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2k_pos hge_2k
                  (neg_nonpos.mpr (by positivity))) (by positivity)
            _ = ((2 : ℝ) ^ (k : ℤ)) ^ ((((d : ℝ) - 1) / 2) + -((d : ℝ) + 2)) :=
                (Real.rpow_add h2k_pos _ _).symm
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2k_ge1 (by
                have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                linarith)
        rw [mul_assoc]
        exact mul_le_of_le_one_right hC_tail_pos.le hmul1
      have ha_L1 : ∫⁻ p : Space d × ℝ, ‖a p‖ₑ ∂μ ≤ (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (stCube d m ν)) Real.HolderConjugate.two_two
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable ha_sm.measurable.eNorm.aemeasurable
        simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
        have hrest : ∫⁻ p : Space d × ℝ, ‖a p‖ₑ ∂μ = ∫⁻ p in stCube d m ν, ‖a p‖ₑ ∂μ := by
          rw [← lintegral_indicator (stCube_measurableSet d m ν)]
          refine lintegral_congr fun p => ?_
          by_cases hp : p ∈ stCube d m ν
          · rw [Set.indicator_of_mem hp]
          · have h0 : a p = 0 := by by_contra hne; exact hp (ha_supp p hne).1
            rw [Set.indicator_of_notMem hp, h0, eNorm_zero]
        rw [hrest]
        refine hhold.trans (mul_le_mul' le_rfl ?_)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha_sm.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
      calc ∫⁻ x in EWᶜ, ‖tildeHalfWaveOp part k a x‖ₑ
          ≤ ∫⁻ x in EWᶜ, ∫⁻ p : Space d × ℝ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ * ‖a p‖ₑ ∂μ :=
            lintegral_mono hpt_x
        _ = ∫⁻ p : Space d × ℝ, (∫⁻ x in EWᶜ, ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ) * ‖a p‖ₑ ∂μ := by
            rw [lintegral_lintegral_swap hker_m.aemeasurable]
            refine lintegral_congr fun p => ?_
            have hm_x : Measurable fun x : Space d => ‖tildeWaveKernel part k (x - p.1) p.2‖ₑ := by
              unfold tildeWaveKernel invFourierTransform
              have hb_c : Continuous (bumpAnnulus part) := by
                unfold bumpAnnulus
                exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
                  (part.smooth.continuous.comp (continuous_const_smul _))).add
                  (part.smooth.continuous.comp (continuous_const_smul _))
              have hinner : Continuous fun w : Space d × Space d =>
                  ePhase (-(p.2 * ‖w.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • w.2) *
                    ePhase (inner ℝ (w.1 - p.1) w.2) :=
                ((continuous_ePhase.comp (continuous_neg.comp (continuous_const.mul (continuous_norm.comp continuous_snd)))).mul
                  (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
                  (continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))
              exact hinner.stronglyMeasurable.integral_prod_right'.measurable.eNorm
            exact lintegral_mul_const _ hm_x
        _ ≤ ∫⁻ p : Space d × ℝ, ENNReal.ofReal C_tail * ‖a p‖ₑ ∂μ := by
            refine lintegral_mono fun p => ?_
            by_cases hp : a p = 0
            · rw [hp, eNorm_zero, mul_zero, mul_zero]
            · obtain ⟨hpW, hpt⟩ := ha_supp p hp
              exact mul_le_mul' (hker_int_p p hpW hpt) le_rfl
        _ = ENNReal.ofReal C_tail * ∫⁻ p : Space d × ℝ, ‖a p‖ₑ ∂μ := lintegral_const_mul _ ha_sm.measurable.eNorm
        _ ≤ ENNReal.ofReal C_tail * ((μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ) := mul_le_mul' le_rfl ha_L1
        _ = ENNReal.ofReal C_tail * (μ (stCube d m ν)) ^ (1 / 2 : ℝ) * eLpNorm a 2 μ := by ring
    refine (add_le_add hEW_int hEWc_int).trans (le_of_eq ?_)
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), hClg]

/-! ### `ℓ^p(L^p)` Minkowski helpers, `L^{p₁}`–`L²` Hölder, and Proposition 8.3 (`prop_ls_restricted_strong`) -/

/-- Weighted `ℓ^p_k(L^p_x)` norm `(∑' k, (w k * ‖F k‖_{L^p})^p)^{1/p}`. -/
private def ellpLpNorm {d : ℕ} (w : ℕ → ℝ) (p : ℝ) (F : ℕ → Space d → ℂ) : ℝ≥0∞ :=
  (∑' k : ℕ, (ENNReal.ofReal (w k) * eLpNorm (F k) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p)

private lemma stronglyMeasurable_nat_prod {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℂ} (hf : ∀ n, StronglyMeasurable (f n)) :
    StronglyMeasurable (fun z : ℕ × α => f z.1 z.2) := by
  refine Measurable.stronglyMeasurable ?_
  intro s hs
  have heq : (fun z : ℕ × α => f z.1 z.2) ⁻¹' s = ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ (f n ⁻¹' s) := by
    ext ⟨n, x⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun n => (MeasurableSet.singleton n).prod ((hf n).measurable hs)

private lemma ellpLpNorm_eq_eLpNorm {d : ℕ} {w : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hw : ∀ k, 0 ≤ w k) {F : ℕ → Space d → ℂ} (hF : ∀ k, StronglyMeasurable (F k)) :
    ellpLpNorm w p F =
      eLpNorm (fun z : ℕ × Space d => ((w z.1 : ℝ) : ℂ) * F z.1 z.2)
        (ENNReal.ofReal p) (Measure.count.prod volume) := by
  have hne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hsm_all : StronglyMeasurable fun z : ℕ × Space d => ((w z.1 : ℝ) : ℂ) * F z.1 z.2 :=
    stronglyMeasurable_nat_prod (f := fun k x => ((w k : ℝ) : ℂ) * F k x) fun k =>
      stronglyMeasurable_const.mul (hF k)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hsm_all.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (hsm_all.measurable.eNorm.pow_const p).aemeasurable,
    lintegral_count]
  unfold ellpLpNorm
  congr 1; refine tsum_congr fun k => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top (hF k).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ← lintegral_const_mul _ ((hF k).measurable.eNorm.pow_const p)]
  refine lintegral_congr fun x => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ofReal_norm ((w k : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (hw k)]

private lemma ellpLpNorm_add_le {d : ℕ} {w : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hw : ∀ k, 0 ≤ w k) {F G : ℕ → Space d → ℂ}
    (hF : ∀ k, StronglyMeasurable (F k)) (hG : ∀ k, StronglyMeasurable (G k)) :
    ellpLpNorm w p (fun k x => F k x + G k x) ≤ ellpLpNorm w p F + ellpLpNorm w p G := by
  have hp0 : 0 < p := by linarith
  have hFG : ∀ k, StronglyMeasurable (fun x => F k x + G k x) := fun k => (hF k).add (hG k)
  rw [ellpLpNorm_eq_eLpNorm hp0 hw hFG,
    ellpLpNorm_eq_eLpNorm hp0 hw hF, ellpLpNorm_eq_eLpNorm hp0 hw hG]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [ENNReal.one_le_ofReal]; exact hp
  have heq : (fun z : ℕ × Space d => ((w z.1 : ℝ) : ℂ) * (F z.1 z.2 + G z.1 z.2)) =
      (fun z => ((w z.1 : ℝ) : ℂ) * F z.1 z.2) + (fun z => ((w z.1 : ℝ) : ℂ) * G z.1 z.2) := by
    funext z; simp only [Pi.add_apply]; ring
  rw [heq]
  exact eLpNorm_add_le h1

private lemma ellpLpNorm_tsum_nat_le {d : ℕ} {w : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hw : ∀ k, 0 ≤ w k) {H : ℕ → Space d → ℂ} {F : ℕ → ℕ → Space d → ℂ}
    (hH : ∀ k, StronglyMeasurable (H k)) (hF : ∀ n k, StronglyMeasurable (F n k))
    (hpt : ∀ k x, ‖H k x‖ₑ ≤ ∑' n : ℕ, ‖F n k x‖ₑ) :
    ellpLpNorm w p H ≤ ∑' n : ℕ, ellpLpNorm w p (F n) := by
  have hp0 : 0 < p := by linarith
  have hne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [ENNReal.one_le_ofReal]; exact hp
  let ν : Measure (ℕ × Space d) := Measure.count.prod volume
  let f : ℕ → ℕ × Space d → ℝ≥0∞ := fun n z => ENNReal.ofReal (w z.1) * ‖F n z.1 z.2‖ₑ
  have hf_m : ∀ n, Measurable (f n) := fun n => by
    have hsm : StronglyMeasurable fun z : ℕ × Space d => ((w z.1 : ℝ) : ℂ) * F n z.1 z.2 :=
      stronglyMeasurable_nat_prod (f := fun k x => ((w k : ℝ) : ℂ) * F n k x) fun k =>
        stronglyMeasurable_const.mul (hF n k)
    have heq : f n = fun z => ‖((w z.1 : ℝ) : ℂ) * F n z.1 z.2‖ₑ := by
      funext z; dsimp only [f]
      rw [eNorm_mul, ← ofReal_norm ((w z.1 : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (hw z.1)]
    rw [heq]; exact hsm.measurable.eNorm
  have hnorm_f : ∀ n, (∫⁻ z : ℕ × Space d, (f n z) ^ p ∂ν) ^ (1 / p) = ellpLpNorm w p (F n) := by
    intro n
    rw [ellpLpNorm_eq_eLpNorm hp0 hw (hF n)]
    have hsm : StronglyMeasurable fun z : ℕ × Space d => ((w z.1 : ℝ) : ℂ) * F n z.1 z.2 :=
      stronglyMeasurable_nat_prod (f := fun k x => ((w k : ℝ) : ℂ) * F n k x) fun k =>
        stronglyMeasurable_const.mul (hF n k)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hsm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
    congr 1; refine lintegral_congr fun z => ?_
    dsimp only [f]; rw [eNorm_mul, ← ofReal_norm ((w z.1 : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (hw z.1)]
  -- Finite partial-sum triangle inequality in `L^p(ν)` via `ENNReal.lintegral_Lp_add_le`
  have hfin : ∀ N : ℕ,
      (∫⁻ z : ℕ × Space d, (∑ n ∈ Finset.range N, f n z) ^ p ∂ν) ^ (1 / p) ≤
        ∑ n ∈ Finset.range N, ellpLpNorm w p (F n) := by
    intro N
    induction N with
    | zero => simp [ENNReal.zero_rpow_of_pos hp0, hp0]
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have htri := ENNReal.lintegral_Lp_add_le (μ := ν)
        (Finset.measurable_sum (Finset.range m) fun n _ => hf_m n).aemeasurable (hf_m m).aemeasurable hp
      exact htri.trans (add_le_add ih (le_of_eq (hnorm_f m)))
  have hmono : Monotone (fun N : ℕ => fun z : ℕ × Space d => (∑ n ∈ Finset.range N, f n z) ^ p) :=
    fun a b hab z => ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) hp0.le
  have hsup_eq : ∀ z : ℕ × Space d,
      (∑' n : ℕ, f n z) ^ p = ⨆ N : ℕ, (∑ n ∈ Finset.range N, f n z) ^ p := by
    intro z
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (by
      rw [tsum_eq_iSup_sum]; exact le_iSup (fun t : Finset ℕ => ∑ n ∈ t, f n z) _) hp0.le)
    rw [ENNReal.tsum_eq_iSup_nat]
    have h1 : ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n z ≤
        (⨆ N : ℕ, (∑ n ∈ Finset.range N, f n z) ^ p) ^ (1 / p) := by
      refine iSup_le fun N => ?_
      calc ∑ n ∈ Finset.range N, f n z
          = ((∑ n ∈ Finset.range N, f n z) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ (⨆ M : ℕ, (∑ n ∈ Finset.range M, f n z) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (le_iSup (fun M => (∑ n ∈ Finset.range M, f n z) ^ p) N) (one_div_pos.mpr hp0).le
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h2
  have hsm_H : StronglyMeasurable fun z : ℕ × Space d => ((w z.1 : ℝ) : ℂ) * H z.1 z.2 :=
    stronglyMeasurable_nat_prod (f := fun k x => ((w k : ℝ) : ℂ) * H k x) fun k =>
      stronglyMeasurable_const.mul (hH k)
  rw [ellpLpNorm_eq_eLpNorm hp0 hw hH,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hsm_H.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hpt_z : ∀ z : ℕ × Space d, ‖((w z.1 : ℝ) : ℂ) * H z.1 z.2‖ₑ ^ p ≤ (∑' n : ℕ, f n z) ^ p := by
    intro z
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [eNorm_mul, ← ofReal_norm ((w z.1 : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (hw z.1)]
    exact (mul_le_mul' le_rfl (hpt z.1 z.2)).trans (by rw [← ENNReal.tsum_mul_left])
  have hlint : ∫⁻ z : ℕ × Space d, ‖((w z.1 : ℝ) : ℂ) * H z.1 z.2‖ₑ ^ p ∂ν ≤
      (∑' n : ℕ, ellpLpNorm w p (F n)) ^ p := by
    calc ∫⁻ z : ℕ × Space d, ‖((w z.1 : ℝ) : ℂ) * H z.1 z.2‖ₑ ^ p ∂ν
        ≤ ∫⁻ z : ℕ × Space d, (∑' n : ℕ, f n z) ^ p ∂ν := lintegral_mono hpt_z
      _ = ∫⁻ z : ℕ × Space d, ⨆ N : ℕ, (∑ n ∈ Finset.range N, f n z) ^ p ∂ν :=
          lintegral_congr hsup_eq
      _ = ⨆ N : ℕ, ∫⁻ z : ℕ × Space d, (∑ n ∈ Finset.range N, f n z) ^ p ∂ν :=
          lintegral_iSup (fun N => (Finset.measurable_sum _ fun n _ => hf_m n).pow_const p) hmono
      _ ≤ (∑' n : ℕ, ellpLpNorm w p (F n)) ^ p := by
          refine iSup_le fun N => ?_
          have hsum_le : ∑ n ∈ Finset.range N, ellpLpNorm w p (F n) ≤ ∑' n : ℕ, ellpLpNorm w p (F n) := by
            rw [tsum_eq_iSup_sum]
            exact le_iSup (fun t : Finset ℕ => ∑ n ∈ t, ellpLpNorm w p (F n)) (Finset.range N)
          have hN := ENNReal.rpow_le_rpow ((hfin N).trans hsum_le) hp0.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hN
  refine (ENNReal.rpow_le_rpow hlint (one_div_pos.mpr hp0).le).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private lemma ellpLpNorm_tsum_int_le {d : ℕ} {w : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hw : ∀ k, 0 ≤ w k) {H : ℕ → Space d → ℂ} {F : ℤ → ℕ → Space d → ℂ}
    (hH : ∀ k, StronglyMeasurable (H k)) (hF : ∀ j k, StronglyMeasurable (F j k))
    (hpt : ∀ k x, ‖H k x‖ₑ ≤ ∑' j : ℤ, ‖F j k x‖ₑ) :
    ellpLpNorm w p H ≤ ∑' j : ℤ, ellpLpNorm w p (F j) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hpt_nat : ∀ k x, ‖H k x‖ₑ ≤ ∑' n : ℕ, ‖F (e n) k x‖ₑ := fun k x => by
    rw [Equiv.tsum_eq e (fun j => ‖F j k x‖ₑ)]; exact hpt k x
  have h1 := ellpLpNorm_tsum_nat_le hp hw hH (fun n k => hF (e n) k) hpt_nat
  rwa [Equiv.tsum_eq e (fun j => ellpLpNorm w p (F j))] at h1

/-- Hölder inequality `‖a‖_{L^{p₁}} ≤ μ(S)^{1/p₁ - 1/2} ‖a‖_{L²}` for `0 < p₁ < 2` and `supp a ⊆ S`. -/
private lemma eLpNorm_le_mul_eLpNorm_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p₁ : ℝ} (hp₁0 : 0 < p₁) (hp₁2 : p₁ < 2) {S : Set α} (hS : MeasurableSet S)
    {a : α → ℂ} (ha : StronglyMeasurable a) (hsupp : ∀ z, z ∉ S → a z = 0) :
    eLpNorm a (ENNReal.ofReal p₁) μ ≤ (μ S) ^ (1 / p₁ - 1 / 2) * eLpNorm a 2 μ := by
  have hne : ENNReal.ofReal p₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁0).ne'
  have hconj : Real.HolderConjugate (2 / (2 - p₁)) (2 / p₁) := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [one_lt_div (sub_pos.mpr hp₁2)]; linarith
    · rw [inv_div, inv_div]; field_simp; ring
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) hconj
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable (ha.measurable.eNorm.pow_const p₁).aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ] at hhold
  have hr2 : ∀ z : α, (‖a z‖ₑ ^ p₁) ^ (2 / p₁) = ‖a z‖ₑ ^ (2 : ℝ) := fun z => by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₁0.ne']
  simp_rw [hr2] at hhold
  have hrest : ∫⁻ z : α, ‖a z‖ₑ ^ p₁ ∂μ = ∫⁻ z in S, ‖a z‖ₑ ^ p₁ ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hsupp z hz, eNorm_zero, ENNReal.zero_rpow_of_pos hp₁0]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top ha.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) ha.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp₁0.le, hrest]
  simp only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow hhold (one_div_pos.mpr hp₁0).le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp₁0).le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  refine mul_le_mul' (le_of_eq (congrArg _ ?_)) ?_
  · field_simp [hp₁0.ne']
  · rw [show (1 / (2 / p₁)) * (1 / p₁) = 1 / 2 by field_simp [hp₁0.ne']]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)

/-- Hölder inequality for `tsum` in `ℝ≥0∞`:
`∑' i, (f i) ^ (1 / p) * (g i) ^ (1 / q) ≤ (∑' i, f i) ^ (1 / p) * (∑' i, g i) ^ (1 / q)`. -/
private lemma ennreal_tsum_rpow_mul_le {ι : Type*} [Countable ι] {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (f g : ι → ℝ≥0∞) :
    ∑' i : ι, (f i) ^ (1 / p) * (g i) ^ (1 / q) ≤
      (∑' i : ι, f i) ^ (1 / p) * (∑' i : ι, g i) ^ (1 / q) := by
  let _ : MeasurableSpace ι := ⊤
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count (α := ι)) hpq
    (measurable_of_countable (fun i => (f i) ^ (1 / p))).aemeasurable
    (measurable_of_countable (fun i => (g i) ^ (1 / q))).aemeasurable
  simp only [lintegral_count] at h1
  have hf : ∀ i, ((f i) ^ (1 / p)) ^ p = f i := fun i => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one]
  have hg : ∀ i, ((g i) ^ (1 / q)) ^ q = g i := fun i => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne', ENNReal.rpow_one]
  simp_rw [hf, hg] at h1
  exact h1

/-- Finite-sum Hölder inequality in `ℝ≥0∞`. -/
private lemma ennreal_finset_sum_rpow_mul_le {ι : Type*} [DecidableEq ι] {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (s : Finset ι) (f g : ι → ℝ≥0∞) :
    ∑ i ∈ s, (f i) ^ (1 / p) * (g i) ^ (1 / q) ≤
      (∑ i ∈ s, f i) ^ (1 / p) * (∑ i ∈ s, g i) ^ (1 / q) := by
  have h1 := ennreal_tsum_rpow_mul_le (ι := {i // i ∈ s}) hpq (fun i => f i.1) (fun i => g i.1)
  rw [tsum_fintype, tsum_fintype, tsum_fintype,
    Finset.sum_coe_sort s (fun i => (f i) ^ (1 / p) * (g i) ^ (1 / q)),
    Finset.sum_coe_sort s f, Finset.sum_coe_sort s g] at h1
  exact h1

/-- Uniform `L^∞` bound on `tildeWaveKernel part k` (independent of `z, t`). -/
private lemma tildeWaveKernel_bounded {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ) :
    ∃ M_K : ℝ, 0 ≤ M_K ∧ ∀ (z : Space d) (t : ℝ), ‖tildeWaveKernel part k z t‖ ≤ M_K := by
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  refine ⟨3 * Mη * (volume (Metric.closedBall (0 : Space d) (4 * s))).toReal, by positivity, fun z t => ?_⟩
  unfold tildeWaveKernel invFourierTransform
  have hdom : Integrable (fun ξ : Space d =>
      (Metric.closedBall (0 : Space d) (4 * s)).indicator (fun _ => 3 * Mη) ξ) volume :=
    (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (4 * s)).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hle : ‖∫ ξ : Space d, (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
      ePhase (inner ℝ z ξ)‖ ≤
      ∫ ξ : Space d, (Metric.closedBall (0 : Space d) (4 * s)).indicator (fun _ => 3 * Mη) ξ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom
      (Filter.Eventually.of_forall fun ξ => ?_))
    dsimp only
    rw [norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one]
    by_cases hξ : ‖ξ‖ ≤ 4 * s
    · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
      unfold bumpAnnulus
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith [hMη ((2 : ℝ) ^ (1 : ℤ) • ((2 : ℝ) ^ (-(k : ℤ)) • ξ)),
        hMη ((2 : ℝ) ^ (0 : ℤ) • ((2 : ℝ) ^ (-(k : ℤ)) • ξ)),
        hMη ((2 : ℝ) ^ (-1 : ℤ) • ((2 : ℝ) ^ (-(k : ℤ)) • ξ))]
    · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
      have hgt : 4 ≤ ‖(2 : ℝ) ^ (-(k : ℤ)) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
        have : 4 * s < ‖ξ‖ := not_le.mp hξ
        exact le_of_lt (by rwa [inv_mul_eq_div, lt_div_iff₀ hs])
      rw [bumpAnnulus_eq_zero_of_le_norm part hgt, norm_zero]
  refine hle.trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]

/-- Kernel representation of `tildeHalfWaveOp` for ANY `Integrable` `h` supported in `t ∈ [99/100, 201/100]`,
plus strong measurability as an immediate corollary. -/
private lemma tildeHalfWaveOp_eq_prod_integral {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    {h : Space d × ℝ → ℂ} (hh_int : Integrable h (volume.prod volume))
    (hh_supp_t : ∀ y t, h (y, t) ≠ 0 → t ∈ Icc (99 / 100 : ℝ) (201 / 100)) :
    (∀ x : Space d, tildeHalfWaveOp part k h x =
      ∫ z : Space d × ℝ, tildeWaveKernel part k (x - z.1) z.2 * h z ∂(volume.prod volume)) ∧
    StronglyMeasurable (tildeHalfWaveOp part k h) := by
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨M_K, hMK0, hMK⟩ := tildeWaveKernel_bounded part k
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  have hb_c : Continuous (bumpAnnulus part) := by
    unfold bumpAnnulus
    exact ((part.smooth.continuous.comp (continuous_const_smul _)).add
      (part.smooth.continuous.comp (continuous_const_smul _))).add
      (part.smooth.continuous.comp (continuous_const_smul _))
  have hb_bd : ∀ ζ : Space d, ‖bumpAnnulus part ζ‖ ≤ 3 * Mη := by
    intro ζ; unfold bumpAnnulus
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith [hMη ((2 : ℝ) ^ (1 : ℤ) • ζ), hMη ((2 : ℝ) ^ (0 : ℤ) • ζ), hMη ((2 : ℝ) ^ (-1 : ℤ) • ζ)]
  have hker_sm : StronglyMeasurable fun q : Space d × (Space d × ℝ) => tildeWaveKernel part k (q.1 - q.2.1) q.2.2 := by
    unfold tildeWaveKernel invFourierTransform
    have hinner : Continuous fun p : (Space d × (Space d × ℝ)) × Space d =>
        (ePhase (-(p.1.2.2 * ‖p.2‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.2)) *
          ePhase (inner ℝ (p.1.1 - p.1.2.1) p.2) :=
      ((continuous_ePhase.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul continuous_snd.norm).neg).mul
        (hb_c.comp ((continuous_const_smul _).comp continuous_snd))).mul
        (continuous_ePhase.comp (continuous_inner.comp
          (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)))
    exact hinner.stronglyMeasurable.integral_prod_right'
  have hae_t : ∀ᵐ t : ℝ ∂volume, Integrable (fun y : Space d => h (y, t)) volume :=
    MeasureTheory.Integrable.prod_left_ae (μ := volume) (ν := volume) hh_int
  have heq : ∀ x : Space d, tildeHalfWaveOp part k h x =
      ∫ z : Space d × ℝ, tildeWaveKernel part k (x - z.1) z.2 * h z ∂(volume.prod volume) := by
    intro x
    have hslice : ∀ᵐ t : ℝ ∂volume,
        invFourierTransform (fun ξ => ePhase (-(t * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
          fourierTransform (fun y => h (y, t)) ξ)) x =
        ∫ y : Space d, tildeWaveKernel part k (x - y) t * h (y, t) := by
      filter_upwards [hae_t] with t ht_int
      have hdom1 : Integrable (fun ξ : Space d =>
          (Metric.closedBall (0 : Space d) (4 * s)).indicator (fun _ => 3 * Mη) ξ) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (4 * s)).measure_lt_top.ne)).integrable_indicator
          measurableSet_closedBall
      have hint_prod : Integrable (fun p : Space d × Space d =>
          (ePhase (-(t * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.1) *
            ePhase (inner ℝ x p.1)) * (h (p.2, t) * ePhase (-inner ℝ p.2 p.1))) (volume.prod volume) := by
        have h1 : Continuous fun p : Space d × Space d =>
            ePhase (-(t * ‖p.1‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • p.1) * ePhase (inner ℝ x p.1) :=
          ((continuous_ePhase.comp (continuous_const.mul continuous_fst.norm).neg).mul
            (hb_c.comp ((continuous_const_smul _).comp continuous_fst))).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_fst)))
        have h2 : AEStronglyMeasurable (fun p : Space d × Space d => h (p.2, t)) (volume.prod volume) :=
          ht_int.aestronglyMeasurable.comp_snd
        have h3 : Continuous fun p : Space d × Space d => ePhase (-inner ℝ p.2 p.1) :=
          continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst)).neg
        refine (hdom1.mul_prod ht_int.norm).mono' (h1.aestronglyMeasurable.mul (h2.mul h3.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, norm_ePhase,
          one_mul, mul_one, mul_one]
        by_cases hξ : ‖ξ‖ ≤ 4 * s
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
          exact mul_le_mul_of_nonneg_right (hb_bd _) (norm_nonneg _)
        · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff]), zero_mul]
          have hgt : 4 ≤ ‖(2 : ℝ) ^ (-(k : ℤ)) • ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
            exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp hξ)
          rw [bumpAnnulus_eq_zero_of_le_norm part hgt, norm_zero, zero_mul]
      unfold invFourierTransform fourierTransform tildeWaveKernel
      calc ∫ ξ : Space d, ePhase (-(t * ‖ξ‖)) * (bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) *
              (∫ y : Space d, h (y, t) * ePhase (-inner ℝ y ξ))) * ePhase (inner ℝ x ξ)
          = ∫ ξ : Space d, ∫ y : Space d,
              (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (inner ℝ x ξ)) *
                (h (y, t) * ePhase (-inner ℝ y ξ)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only; ring
        _ = ∫ y : Space d, ∫ ξ : Space d,
              (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ) * ePhase (inner ℝ x ξ)) *
                (h (y, t) * ePhase (-inner ℝ y ξ)) := integral_integral_swap hint_prod
        _ = ∫ y : Space d, (∫ ξ : Space d, (ePhase (-(t * ‖ξ‖)) * bumpAnnulus part ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
              ePhase (inner ℝ (x - y) ξ)) * h (y, t) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [inner_sub_left, sub_eq_add_neg, ePhase_add]; ring
    have hprod_int : Integrable (fun z : Space d × ℝ => tildeWaveKernel part k (x - z.1) z.2 * h z) (volume.prod volume) := by
      have hkm : StronglyMeasurable fun z : Space d × ℝ => tildeWaveKernel part k (x - z.1) z.2 :=
        hker_sm.comp_measurable (measurable_const.prodMk measurable_id)
      refine (hh_int.norm.const_mul M_K).mono' (hkm.aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK _ _) (norm_nonneg _)
    unfold tildeHalfWaveOp
    rw [setIntegral_congr_ae measurableSet_Icc (hslice.mono fun t ht _ => ht),
      ← integral_indicator measurableSet_Icc]
    have hind : ∀ t : ℝ, (Icc (99 / 100 : ℝ) (201 / 100)).indicator
        (fun t => ∫ y : Space d, tildeWaveKernel part k (x - y) t * h (y, t)) t =
        ∫ y : Space d, tildeWaveKernel part k (x - y) t * h (y, t) := by
      intro t
      by_cases ht : t ∈ Icc (99 / 100 : ℝ) (201 / 100)
      · exact Set.indicator_of_mem ht _
      · rw [Set.indicator_of_notMem ht]
        symm; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        have h0 : h (y, t) = 0 := by by_contra hne; exact ht (hh_supp_t y t hne)
        dsimp only; rw [h0, mul_zero]; rfl
    simp_rw [hind]
    exact (integral_prod_symm _ hprod_int).symm
  refine ⟨heq, ?_⟩
  rw [show tildeHalfWaveOp part k h = fun x => ∫ z : Space d × ℝ, tildeWaveKernel part k (x - z.1) z.2 * h z ∂(volume.prod volume)
    from funext heq]
  have hmul_sm : StronglyMeasurable fun q : Space d × (Space d × ℝ) =>
      tildeWaveKernel part k (q.1 - q.2.1) q.2.2 * hh_int.aestronglyMeasurable.mk h q.2 :=
    hker_sm.mul (hh_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
  have hcongr : (fun x : Space d => ∫ z : Space d × ℝ, tildeWaveKernel part k (x - z.1) z.2 * h z ∂(volume.prod volume)) =
      (fun x : Space d => ∫ z : Space d × ℝ, tildeWaveKernel part k (x - z.1) z.2 *
        hh_int.aestronglyMeasurable.mk h z ∂(volume.prod volume)) := by
    funext x
    refine integral_congr_ae (hh_int.aestronglyMeasurable.ae_eq_mk.mono fun z hz => by dsimp only; rw [hz])
  rw [hcongr]
  exact hmul_sm.integral_prod_right'

set_option maxHeartbeats 800000 in
/-- **Proposition 8.3 (`prop:ls-lorentz`, restricted strong version)**:
For `1 < p < pCrit d` and any measurable `g` with `‖g‖ ≤ 1_E` supported on `ℝ^d × [1, 2]` (bounded support),
`(∑_{k ≥ 1} (2^{-k s_+(p')} ‖T_k g‖_{L^p})^p)^{1/p} ≤ C_{p, d} μ(E)^{1/p}`. -/
private lemma prop_ls_restricted_strong (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (part : RadialDyadicPartition d) (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Space d × ℝ → ℂ) (E : Set (Space d × ℝ)),
      StronglyMeasurable g → MeasurableSet E → (volume.prod volume) E < ⊤ →
      (∀ z, ‖g z‖ ≤ 1) → (∀ z, z ∉ E → g z = 0) →
      (∃ R : ℝ, 0 < R ∧ ∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
      ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
          (fun k => dualWaveOp part (k + 1) g) ≤
        ENNReal.ofReal C * ((volume.prod volume) E) ^ (1 / p) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpc_lt2 : pCrit d < 2 := by
    unfold pCrit; rw [div_lt_iff₀ (by linarith)]; linarith
  have hp2 : p < 2 := hpc.trans hpc_lt2
  have hp0 : 0 < p := by linarith
  -- Choose `p₁ = (p + pCrit d) / 2 ∈ (p, pCrit d)` and interpolation parameter `θ ∈ (0, 1)`
  let p₁ : ℝ := (p + pCrit d) / 2
  have hpp1 : p < p₁ := by dsimp only [p₁]; linarith
  have hp1_1 : 1 < p₁ := hp1.trans hpp1
  have hp1_c : p₁ < pCrit d := by dsimp only [p₁]; linarith
  have hp1_2 : p₁ < 2 := hp1_c.trans hpc_lt2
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
  -- Exponent identities:
  -- 1. Small cubes: `θ * (-sPlus d q + (d-1)/2) + (1 - θ) * (sPlus d q₁ - sPlus d q) = 0`
  have hexp_sm : θ * (-sPlus d q + ((d : ℝ) - 1) / 2) + (1 - θ) * (sPlus d q₁ - sPlus d q) = 0 := by
    unfold sPlus
    have h1 : (d : ℝ) / q = (d : ℝ) * (1 - 1 / p) := by rw [div_eq_mul_inv, ← one_div, hq_inv]
    have h2 : (d : ℝ) / q₁ = (d : ℝ) * (1 - 1 / p₁) := by rw [div_eq_mul_inv, ← one_div, hq1_inv]
    rw [h1, h2]
    have h4 : (1 - θ) * ((d : ℝ) * (1 - 1 / p₁)) = (d : ℝ) * (1 - θ) - (d : ℝ) * ((1 - θ) / p₁) := by ring
    have h5 : (d : ℝ) * ((1 - θ) / p₁) = (d : ℝ) * (1 / p - θ) := by
      rw [show (1 - θ) / p₁ = 1 / p - θ by linarith]
    linarith [h4, h5]
  -- 2. Volume exponent: `θ / 2 + (1 - θ) * (1 / p₁ - 1 / 2) = 1 / p - 1 / 2`
  have hexp_vol : θ / 2 + (1 - θ) * (1 / p₁ - 1 / 2) = 1 / p - 1 / 2 := by
    have h1 : (1 - θ) * (1 / p₁) = 1 / p - θ := by
      rw [mul_one_div]; linarith
    linarith
  -- 3. Large cubes: `-sPlus d q + (1 - θ) * sPlus d q₁ = -θ * ((d - 1) / 2)`
  have hexp_lg : -sPlus d q + (1 - θ) * sPlus d q₁ = -θ * (((d : ℝ) - 1) / 2) := by
    unfold sPlus
    have h1 : (d : ℝ) / q = (d : ℝ) * (1 - 1 / p) := by rw [div_eq_mul_inv, ← one_div, hq_inv]
    have h2 : (d : ℝ) / q₁ = (d : ℝ) * (1 - 1 / p₁) := by rw [div_eq_mul_inv, ← one_div, hq1_inv]
    rw [h1, h2]
    have h4 : (1 - θ) * ((d : ℝ) * (1 - 1 / p₁)) = (d : ℝ) * (1 - θ) - (d : ℝ) * ((1 - θ) / p₁) := by ring
    have h5 : (d : ℝ) * ((1 - θ) / p₁) = (d : ℝ) * (1 / p - θ) := by
      rw [show (1 - θ) / p₁ = 1 / p - θ by linarith]
    linarith [h4, h5]
  -- Gather constants from Lemma 8.2, Single-cube L¹, Lemma 8.1
  obtain ⟨C_sing, hC_sing_pos, hsingle⟩ := lem_ls_single d hd part p₁ hp1_1 hp1_c (hCont p₁ hp1_1 hp1_c)
  obtain ⟨C_sm, C_lg, hC_sm_pos, hC_lg_pos, hL1_sm, hL1_lg⟩ := tildeHalfWaveOp_L1_single_cube d hd part
  obtain ⟨C_sq, hC_sq_pos, hsq_lor⟩ := stSqFn_restricted_lorentz d hd part p hp1 hp2
  obtain ⟨B₂, hB₂_pos, hsq_L2⟩ := stSqFn_L2_bound d part
  -- Geometric decay ratios
  let α : ℝ := θ * (((d : ℝ) - 1) / 2)
  have hα_pos : 0 < α := mul_pos hθ_pos (by linarith)
  let r_sm : ℝ := (2 : ℝ) ^ (-α)
  have hr_sm_lt1 : r_sm < 1 := by
    dsimp only [r_sm]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let r_lg : ℝ := (2 : ℝ) ^ (-(p * α))
  have hr_lg_lt1 : r_lg < 1 := by
    dsimp only [r_lg]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  -- Per-`j` constants for Cases 1 and 2
  set C1_base : ℝ := C_sm ^ θ * C_sing ^ (1 - θ) * (2 : ℝ) ^ (1 / p - 1 / 2) * 4 with hC1b
  set C1_tot : ℝ := C1_base / (1 - r_sm) with hC1t
  set C2_base : ℝ := C_lg ^ θ * C_sing ^ (1 - θ) * (2 : ℝ) ^ (1 / p - 1 / 2) * 4 with hC2b
  set C2_tot : ℝ := C2_base * (1 / (1 - r_lg)) ^ (1 / p) with hC2t
  set C_tot : ℝ := (C1_tot + C2_tot) * C_sq with hCtot
  have hC1b_pos : 0 < C1_base := by positivity
  have hC1t_pos : 0 < C1_tot := div_pos hC1b_pos (by linarith)
  have hC2b_pos : 0 < C2_base := by positivity
  have hC2t_pos : 0 < C2_tot := mul_pos hC2b_pos (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _)
  refine ⟨C_tot, by positivity, fun g E hg_sm hE_m hE_lt hg_le1 hg_supp ⟨R, hR, hg_Rsupp⟩ => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume
  -- Basic `L¹` and `L²` integrability of `g`
  have hg_L1 : ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ ≤ μ E := by
    calc ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ∂μ = ∫⁻ z in E, ‖g z‖ₑ ∂μ := by
          rw [← lintegral_indicator hE_m]; refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ E
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hg_supp z hz, eNorm_zero]
      _ ≤ ∫⁻ _z in E, (1 : ℝ≥0∞) ∂μ := setLIntegral_mono' hE_m fun z _ => by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hg_le1 z)
      _ = μ E := by rw [setLIntegral_const, one_mul]
  have hg_L2 : ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂μ ≤ μ E := by
    calc ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ z in E, ‖g z‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [← lintegral_indicator hE_m]; refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ E
          · rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz, hg_supp z hz, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      _ ≤ ∫⁻ _z in E, (1 : ℝ≥0∞) ∂μ := setLIntegral_mono' hE_m fun z _ => by
          have h1 : ‖g z‖ₑ ≤ 1 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hg_le1 z)
          exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq (ENNReal.one_rpow _))
      _ = μ E := by rw [setLIntegral_const, one_mul]
  have hg_int : Integrable g μ := ⟨hg_sm.aestronglyMeasurable, hg_L1.trans_lt hE_lt⟩
  have hg_mem2 : MemLp g 2 μ := by
    rw [memLp_iff_eLpNorm_of_pos (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hg_L2.trans_lt hE_lt).ne
  -- Level sets `O j = {z | 2^j < S(g) z}` have finite measure for every `j : ℤ`
  let O : ℤ → Set (Space d × ℝ) := fun j =>
    {z : Space d × ℝ | ENNReal.ofReal ((2 : ℝ) ^ j) < stSqFn part g z}
  have hO_m : ∀ j : ℤ, MeasurableSet (O j) :=
    fun j => measurableSet_lt measurable_const (measurable_stSqFn part g)
  have hO_bd : ∀ j : ℤ, μ (O j) ≤ ENNReal.ofReal (B₂ / ((2 : ℝ) ^ j) ^ 2) * μ E := by
    intro j
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hsub : O j ⊆ {z : Space d × ℝ | ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) ≤ stSqFnSq part g z} := by
      intro z hz
      have h1 := ENNReal.rpow_le_rpow (le_of_lt hz) (by norm_num : (0 : ℝ) ≤ 2)
      unfold stSqFn at h1
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg h2j.le (by norm_num), Real.rpow_two] at h1
      exact h1
    have hm := mul_meas_ge_le_lintegral₀ (μ := μ) (measurable_stSqFnSq part g).aemeasurable
      (ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2))
    refine (measure_mono hsub).trans ?_
    calc μ {z | ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) ≤ stSqFnSq part g z}
        = ENNReal.ofReal ((((2 : ℝ) ^ j) ^ 2)⁻¹) *
            (ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) * μ {z | ENNReal.ofReal (((2 : ℝ) ^ j) ^ 2) ≤ stSqFnSq part g z}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ j) ^ 2)⁻¹) * (ENNReal.ofReal B₂ * μ E) :=
          mul_le_mul' le_rfl (hm.trans ((hsq_L2 g hg_sm hg_int hg_mem2).trans (mul_le_mul' le_rfl hg_L2)))
      _ = ENNReal.ofReal (B₂ / ((2 : ℝ) ^ j) ^ 2) * μ E := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_comm ((((2 : ℝ) ^ j) ^ 2)⁻¹)]
  have hO_lt : ∀ j : ℤ, μ (O j) < ⊤ := fun j =>
    (hO_bd j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_lt)
  -- Uniform `L^∞` bound on `stPiece part (k + 1) g` (independent of `z`, depending on `k`)
  obtain ⟨C₀, _, hC₀_pos, _, hker_dec, _, _⟩ := stKernel_bounds d part
  have hgk_bd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ ≤ M := by
    intro k
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    refine ⟨s ^ (d + 1) * C₀ * (μ E).toReal, by positivity, fun z => ?_⟩
    have hint_q : Integrable (fun q : Space d × ℝ => (((s ^ (d + 1) : ℝ) : ℂ) *
        (etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ))) * g q) μ := by
      refine (hg_int.norm.const_mul (s ^ (d + 1) * C₀)).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have hc1 : Continuous fun q : Space d × ℝ => etaTildeKernel part (s • (z.1 - q.1)) :=
          (etaTildeKernel part).continuous.comp ((continuous_const_smul s).comp (continuous_const.sub continuous_fst))
        have hc2 : Continuous fun q : Space d × ℝ => (tempMollifier (s * (z.2 - q.2)) : ℂ) :=
          Complex.continuous_ofReal.comp (tempMollifier_smooth.continuous.comp
            (continuous_const.mul (continuous_const.sub continuous_snd)))
        exact ((stronglyMeasurable_const.mul (hc1.stronglyMeasurable.mul hc2.stronglyMeasurable)).mul hg_sm).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle1 : (1 + stDist (s • (z.1 - q.1), s * (z.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [stDist_nonneg (s • (z.1 - q.1), s * (z.2 - q.2)) (0, 0)])
            (neg_nonpos.mpr (by positivity))
        have h1 := (hker_dec (s • (z.1 - q.1)) (s * (z.2 - q.2))).trans (mul_le_of_le_one_right hC₀_pos.le hle1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg _)
    have hprod_eq : stPiece part (k + 1) g z =
        ∫ q : Space d × ℝ, (((s ^ (d + 1) : ℝ) : ℂ) *
          (etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ))) * g q ∂μ := by
      rw [integral_prod _ hint_q]; unfold stPiece
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      dsimp only [s]; push_cast; rw [pow_succ]; ring
    have henorm_le : ‖stPiece part (k + 1) g z‖ₑ ≤ ENNReal.ofReal (s ^ (d + 1) * C₀ * (μ E).toReal) := by
      rw [hprod_eq]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      have hpt : ∀ q : Space d × ℝ,
          ‖(((s ^ (d + 1) : ℝ) : ℂ) *
            (etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ))) * g q‖ₑ ≤
          ENNReal.ofReal (s ^ (d + 1) * C₀) * ‖g q‖ₑ := by
        intro q
        rw [eNorm_mul, ← ofReal_norm]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle1 : (1 + stDist (s • (z.1 - q.1), s * (z.2 - q.2)) (0, 0)) ^ (-((d : ℝ) + 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [stDist_nonneg (s • (z.1 - q.1), s * (z.2 - q.2)) (0, 0)])
            (neg_nonpos.mpr (by positivity))
        exact mul_le_mul_of_nonneg_left
          ((hker_dec _ _).trans (mul_le_of_le_one_right hC₀_pos.le hle1)) (by positivity)
      calc ∫⁻ q : Space d × ℝ, _ ∂μ ≤ ∫⁻ q : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1) * C₀) * ‖g q‖ₑ ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (s ^ (d + 1) * C₀) * ∫⁻ q : Space d × ℝ, ‖g q‖ₑ ∂μ :=
            lintegral_const_mul _ hg_sm.measurable.eNorm
        _ ≤ ENNReal.ofReal (s ^ (d + 1) * C₀) * μ E := mul_le_mul' le_rfl hg_L1
        _ = ENNReal.ofReal (s ^ (d + 1) * C₀ * (μ E).toReal) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hE_lt.ne]
            rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ofReal_norm] at henorm_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henorm_le
  -- `stPiece part (k + 1) g` is in `L¹(μ)` for every `k : ℕ`
  have hgk_L1 : ∀ k : ℕ, ∫⁻ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ₑ ∂μ < ⊤ := by
    intro k
    let s : ℝ := (2 : ℝ) ^ ((k + 1 : ℕ) : ℤ)
    have hK_lt : ∫⁻ u : Space d, ‖etaTildeKernel part u‖ₑ < ⊤ :=
      lintegral_enorm_schwartz_lt_top (etaTildeKernel part)
    have hphi_lt : ∫⁻ r : ℝ, ENNReal.ofReal (tempMollifier r) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal tempMollifier_integrable (Filter.Eventually.of_forall tempMollifier_nonneg),
        tempMollifier_integral, ENNReal.ofReal_one]
    -- Use `stPiece` triangle inequality + Tonelli: `∫⁻ z, ‖stPiece (k+1) g z‖ₑ ≤ (∫⁻ K) * (∫⁻ φ) * ∫⁻ ‖g‖ₑ < ⊤`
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
    have hpt_z : ∀ z : Space d × ℝ, ‖stPiece part (k + 1) g z‖ₑ ≤
        ∫⁻ q : Space d × ℝ, ENNReal.ofReal (s ^ (d + 1)) *
          ‖etaTildeKernel part (s • (z.1 - q.1)) * (tempMollifier (s * (z.2 - q.2)) : ℂ)‖ₑ * ‖g q‖ₑ ∂μ := by
      intro z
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
  -- Maximal cube families `𝒲 j` for each height `j : ℤ`
  classical
  let Pj : ℤ → ℤ → STIdx d → Prop := fun j m ν =>
    μ (stCube d m ν) / 2 < μ (stCube d m ν ∩ O j)
  have hm₀_j : ∀ j : ℤ, ∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ → ∀ ν : STIdx d, ¬ Pj j m ν := by
    intro j
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * (μ (O j)).toReal + 1)
    refine ⟨-(n0 : ℤ), fun m hm ν hP => ?_⟩
    have hgt : μ (O j) < μ (stCube d m ν) / 2 := by
      have hdiv_eq : μ (stCube d m ν) / 2 = ENNReal.ofReal ((((2 : ℝ) ^ (-m)) ^ (d + 1)) / 2) := by
        rw [show μ (stCube d m ν) = ENNReal.ofReal (((2 : ℝ) ^ (-m)) ^ (d + 1)) from volume_stCube d m ν,
          ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      rw [hdiv_eq, ← ENNReal.ofReal_toReal (hO_lt j).ne]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      have h1 : (n0 : ℝ) ≤ (2 : ℝ) ^ n0 := by exact_mod_cast (Nat.lt_two_pow_self (n := n0)).le
      have h2 : (2 : ℝ) ^ (n0 : ℤ) ≤ (2 : ℝ) ^ (-m) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_natCast] at h2
      have h3 : (2 : ℝ) ^ (-m) ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-m) := one_le_zpow₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (-m) = ((2 : ℝ) ^ (-m)) ^ 1 := (pow_one _).symm
          _ ≤ ((2 : ℝ) ^ (-m)) ^ (d + 1) := pow_le_pow_right₀ hge1 (by omega)
      linarith
    exact (hgt.trans hP).not_ge (measure_mono Set.inter_subset_right)
  let 𝒲 : ℤ → Set (ℤ × STIdx d) := fun j => {W : ℤ × STIdx d | IsMaxCube (Pj j) W.1 W.2}
  have h𝒲_disj : ∀ j : ℤ, Pairwise (fun W₁ W₂ : 𝒲 j =>
      Disjoint (stCube d W₁.1.1 W₁.1.2) (stCube d W₂.1.1 W₂.1.2)) :=
    fun j W₁ W₂ hne => isMaxCube_disjoint W₁.2 W₂.2 (fun h => hne (Subtype.ext h))
  have h𝒲_vol : ∀ j : ℤ, ∑' W : 𝒲 j, μ (stCube d W.1.1 W.1.2) ≤ 2 * μ (O j) := by
    intro j
    haveI : Countable (𝒲 j) := Subtype.countable
    have hterm : ∀ W : 𝒲 j, μ (stCube d W.1.1 W.1.2) ≤ 2 * μ (stCube d W.1.1 W.1.2 ∩ O j) := by
      intro W
      have h1 : μ (stCube d W.1.1 W.1.2) / 2 ≤ μ (stCube d W.1.1 W.1.2 ∩ O j) := W.2.1.le
      calc μ (stCube d W.1.1 W.1.2) = 2 * (μ (stCube d W.1.1 W.1.2) / 2) := by
            rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
        _ ≤ 2 * μ (stCube d W.1.1 W.1.2 ∩ O j) := mul_le_mul' le_rfl h1
    have hdisj_inter : Pairwise (fun W₁ W₂ : 𝒲 j =>
        Disjoint (stCube d W₁.1.1 W₁.1.2 ∩ O j) (stCube d W₂.1.1 W₂.1.2 ∩ O j)) :=
      fun W₁ W₂ hne => (h𝒲_disj j hne).mono Set.inter_subset_left Set.inter_subset_left
    calc ∑' W : 𝒲 j, μ (stCube d W.1.1 W.1.2)
        ≤ ∑' W : 𝒲 j, 2 * μ (stCube d W.1.1 W.1.2 ∩ O j) := tsum_le_tsum hterm
      _ = 2 * ∑' W : 𝒲 j, μ (stCube d W.1.1 W.1.2 ∩ O j) := ENNReal.tsum_mul_left
      _ = 2 * μ (⋃ W : 𝒲 j, (stCube d W.1.1 W.1.2 ∩ O j)) := by
          rw [measure_iUnion hdisj_inter (fun W => (stCube_measurableSet d W.1.1 W.1.2).inter (hO_m j))]
      _ ≤ 2 * μ (O j) := mul_le_mul' le_rfl (measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right))
  -- For fixed `k : ℕ` and `j : ℤ`, `{W : 𝒲 j | W.1.1 ≤ (k + 1 : ℤ)}` is FINITE!
  have h𝒲_fin : ∀ (j : ℤ) (k : ℕ), ({W : 𝒲 j | W.1.1 ≤ ((k + 1 : ℕ) : ℤ)} : Set (𝒲 j)).Finite := by
    intro j k
    have hlt_top : ∑' W : 𝒲 j, μ (stCube d W.1.1 W.1.2) < ⊤ :=
      (h𝒲_vol j).trans_lt (ENNReal.mul_lt_top (by norm_num) (hO_lt j))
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
  -- Assign every active scale-`(k+1)` cube `(k, ν)` (where `stCubeAvgSq > 0`) to its unique `(j, W)`!
  have hassign_ex : ∀ (k : ℕ) (ν : STIdx d), 0 < stCubeAvgSq part (k + 1) g ν →
      ∃ j : ℤ, Pj j ((k + 1 : ℕ) : ℤ) ν ∧ ¬ Pj (j + 1) ((k + 1 : ℕ) : ℤ) ν := by
    intro k ν hpos
    -- Lower bound: `stSqFn part g z ≥ (stCubeAvgSq)^{1/2} > 0` on `stCube d (k+1) ν`, so `Pj j` holds for small `j`
    have hsq_pos : 0 < (stCubeAvgSq part (k + 1) g ν) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_pos_of_nonneg hpos (by norm_num)
    obtain ⟨M_k, _, hMk⟩ := hgk_bd k
    have havg_lt : stCubeAvgSq part (k + 1) g ν < ⊤ := by
      unfold stCubeAvgSq
      have hvol_ne0 : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ 0 := by
        rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hvol_netop : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ ⊤ := by
        rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact ENNReal.ofReal_ne_top
      refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hvol_ne0)) ?_
      have hbd : ∫⁻ w in stCube d ((k + 1 : ℕ) : ℤ) ν, ‖stPiece part (k + 1) g w‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal (M_k ^ 2) * μ (stCube d ((k + 1 : ℕ) : ℤ) ν) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (stCube_measurableSet d _ ν) fun w _ => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hMk w) 2)
      exact hbd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_netop.lt_top)
    have hsq_lt : (stCubeAvgSq part (k + 1) g ν) ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) havg_lt.ne
    let val : ℝ := ((stCubeAvgSq part (k + 1) g ν) ^ (1 / 2 : ℝ)).toReal
    have hval_pos : 0 < val := ENNReal.toReal_pos hsq_pos.ne' hsq_lt.ne
    obtain ⟨n_lo, hn_lo⟩ := exists_nat_gt val⁻¹
    have hPj_lo : Pj (-(n_lo : ℤ)) ((k + 1 : ℕ) : ℤ) ν := by
      have h2lt : ENNReal.ofReal ((2 : ℝ) ^ (-(n_lo : ℤ))) < (stCubeAvgSq part (k + 1) g ν) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_toReal hsq_lt.ne]
        refine (ENNReal.ofReal_lt_ofReal_iff hval_pos).mpr ?_
        rw [zpow_neg, zpow_natCast]
        have h1 : (n_lo : ℝ) ≤ (2 : ℝ) ^ n_lo := by exact_mod_cast (Nat.lt_two_pow_self (n := n_lo)).le
        have h2 : val⁻¹ < (2 : ℝ) ^ n_lo := lt_of_lt_of_le hn_lo h1
        exact (inv_lt_comm₀ hval_pos (by positivity)).mp h2
      have hsub : stCube d ((k + 1 : ℕ) : ℤ) ν ⊆ O (-(n_lo : ℤ)) := by
        intro z hz
        have hle : stCubeAvgSq part (k + 1) g ν ≤ stSqFnSq part g z := by
          unfold stSqFnSq
          have heq : stCubeIdx d ((k + 1 : ℕ) : ℤ) z = ν := stCubeIdx_of_mem hz
          rw [← heq]
          exact le_tsum (f := fun i => stCubeAvgSq part (i + 1) g (stCubeIdx d ((i + 1 : ℕ) : ℤ) z)) k
        exact h2lt.trans_le (ENNReal.rpow_le_rpow hle (by norm_num))
      dsimp only [Pj]
      rw [Set.inter_eq_left.mpr hsub]
      have hvol_pos : 0 < μ (stCube d ((k + 1 : ℕ) : ℤ) ν) := by
        rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact ENNReal.ofReal_pos.mpr (by positivity)
      have hvol_lt : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) < ⊤ := by
        rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact ENNReal.ofReal_lt_top
      exact ENNReal.half_lt_self hvol_pos.ne' hvol_lt.ne
    -- Upper bound: for large `j`, `μ (O j) ≤ μ (stCube) / 2`, so `¬ Pj j`
    let vol_half : ℝ := (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ (d + 1)) / 2
    have hvh_pos : 0 < vol_half := by positivity
    obtain ⟨n_hi, hn_hi⟩ := exists_nat_gt (B₂ * (μ E).toReal / vol_half + 1)
    have hnotPj_hi : ¬ Pj (n_hi : ℤ) ((k + 1 : ℕ) : ℤ) ν := by
      intro hP
      have hle : μ (stCube d ((k + 1 : ℕ) : ℤ) ν ∩ O (n_hi : ℤ)) ≤ μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 := by
        refine (measure_mono Set.inter_subset_right).trans ((hO_bd (n_hi : ℤ)).trans ?_)
        have hdiv_eq : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 =
            ENNReal.ofReal ((((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ (d + 1)) / 2) := by
          rw [show μ (stCube d ((k + 1 : ℕ) : ℤ) ν) = ENNReal.ofReal (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ (d + 1))
              from volume_stCube d _ _, ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [hdiv_eq, ← ENNReal.ofReal_toReal hE_lt.ne, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (n_hi : ℝ) ≤ (2 : ℝ) ^ n_hi := by exact_mod_cast (Nat.lt_two_pow_self (n := n_hi)).le
        have h2 : (2 : ℝ) ^ n_hi ≤ ((2 : ℝ) ^ n_hi) ^ 2 := by
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n_hi := one_le_pow₀ (by norm_num)
          nlinarith
        have hsq : B₂ * (μ E).toReal / vol_half ≤ ((2 : ℝ) ^ (n_hi : ℤ)) ^ 2 := by
          rw [zpow_natCast]; linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hvh_pos).mp hsq
        dsimp only [vol_half] at this
        linarith
      exact hP.not_ge hle
    -- Find minimal `r : ℕ` such that `¬ Pj (-(n_lo : ℤ) + (r : ℤ))`
    have hex_r : ∃ r : ℕ, ¬ Pj (-(n_lo : ℤ) + (r : ℤ)) ((k + 1 : ℕ) : ℤ) ν := by
      refine ⟨n_lo + n_hi, ?_⟩
      have heq : -(n_lo : ℤ) + ((n_lo + n_hi : ℕ) : ℤ) = (n_hi : ℤ) := by push_cast; ring
      rw [heq]; exact hnotPj_hi
    let rmin := Nat.find hex_r
    have hrmin_pos : 0 < rmin := by
      by_contra h0
      have hr0 : rmin = 0 := by omega
      have hspec : ¬ Pj (-(n_lo : ℤ) + (rmin : ℤ)) ((k + 1 : ℕ) : ℤ) ν := Nat.find_spec hex_r
      rw [hr0, Nat.cast_zero, add_zero] at hspec
      exact hspec hPj_lo
    refine ⟨-(n_lo : ℤ) + ((rmin - 1 : ℕ) : ℤ), ?_, ?_⟩
    · have hlt : rmin - 1 < rmin := by omega
      exact not_not.mp (Nat.find_min hex_r hlt)
    · have heq : -(n_lo : ℤ) + ((rmin - 1 : ℕ) : ℤ) + 1 = -(n_lo : ℤ) + (rmin : ℤ) := by omega
      rw [heq]; exact Nat.find_spec hex_r
  -- Define `assignJ` and `assignW` cleanly via `Classical.choose`
  let assignJ : ℕ → STIdx d → ℤ := fun k ν =>
    if h : 0 < stCubeAvgSq part (k + 1) g ν then (hassign_ex k ν h).choose else 0
  have hassignJ_spec : ∀ (k : ℕ) (ν : STIdx d), 0 < stCubeAvgSq part (k + 1) g ν →
      Pj (assignJ k ν) ((k + 1 : ℕ) : ℤ) ν ∧ ¬ Pj (assignJ k ν + 1) ((k + 1 : ℕ) : ℤ) ν := by
    intro k ν hpos
    dsimp only [assignJ]; rw [dif_pos hpos]; exact (hassign_ex k ν hpos).choose_spec
  have hassignW_ex : ∀ (k : ℕ) (ν : STIdx d), 0 < stCubeAvgSq part (k + 1) g ν →
      ∃ W : 𝒲 (assignJ k ν), W.1.1 ≤ ((k + 1 : ℕ) : ℤ) ∧
        stCube d ((k + 1 : ℕ) : ℤ) ν ⊆ stCube d W.1.1 W.1.2 := by
    intro k ν hpos
    obtain ⟨m₀, hm₀⟩ := hm₀_j (assignJ k ν)
    obtain ⟨pW, ⟨hle, hsub, hmax⟩, _⟩ := exists_unique_maxCube_containing hm₀ (hassignJ_spec k ν hpos).1
    exact ⟨⟨pW, hmax⟩, hle, hsub⟩
  let assignW : ∀ (k : ℕ) (ν : STIdx d), 0 < stCubeAvgSq part (k + 1) g ν → 𝒲 (assignJ k ν) :=
    fun k ν hpos => (hassignW_ex k ν hpos).choose
  have hassignW_spec : ∀ (k : ℕ) (ν : STIdx d) (hpos : 0 < stCubeAvgSq part (k + 1) g ν),
      (assignW k ν hpos).1.1 ≤ ((k + 1 : ℕ) : ℤ) ∧
        stCube d ((k + 1 : ℕ) : ℤ) ν ⊆ stCube d (assignW k ν hpos).1.1 (assignW k ν hpos).1.2 :=
    fun k ν hpos => (hassignW_ex k ν hpos).choose_spec
  -- Define the pieces `pieceW j k W` supported on `S_W j k W ⊆ stCube W`
  let S_W : ∀ (j : ℤ) (k : ℕ), 𝒲 j → Set (Space d × ℝ) := fun j k W =>
    {z : Space d × ℝ | ∃ (hpos : 0 < stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z)),
      ∃ (hj : assignJ k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) = j),
        hj ▸ assignW k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) hpos = W}
  have hSW_m : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j), MeasurableSet (S_W j k W) := by
    intro j k W
    let T : Set (STIdx d) := {ν : STIdx d | ∃ (hpos : 0 < stCubeAvgSq part (k + 1) g ν),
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
    (S_W j k W).indicator (stPiece part (k + 1) g)
  have hpieceW_sm : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j), StronglyMeasurable (pieceW j k W) :=
    fun j k W => (stronglyMeasurable_stPiece part (k + 1) hg_sm).indicator (hSW_m j k W)
  have hpieceW_supp : ∀ (j : ℤ) (k : ℕ) (W : 𝒲 j) (z : Space d × ℝ),
      pieceW j k W z ≠ 0 → z ∈ stCube d W.1.1 W.1.2 ∧ z.2 ∈ Icc (99 / 100 : ℝ) (201 / 100) := by
    intro j k W z hne
    have hmem : z ∈ S_W j k W := by
      by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
    have hgk_ne : stPiece part (k + 1) g z ≠ 0 := by
      rwa [show pieceW j k W z = stPiece part (k + 1) g z from Set.indicator_of_mem hmem _] at hne
    refine ⟨hSW_sub j k W hmem, ?_⟩
    by_contra ht
    exact hgk_ne (stPiece_support_time part (by omega) (fun y s h => (hg_Rsupp y s h).2) ht)
  -- Energy bound (8.5): `∑' W : 𝒲 j, ∑' k : ℕ, ∫⁻ z, ‖pieceW j k W z‖ₑ ^ 2 ≤ ENNReal.ofReal (16 * (2^j)^2) * μ (O j)`
  have henergy : ∀ j : ℤ,
      ∑' W : 𝒲 j, ∑' k : ℕ, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j) := by
    intro j
    haveI : Countable (𝒲 j) := Subtype.countable
    let Ωj : Set (Space d × ℝ) := ⋃ W : 𝒲 j, stCube d W.1.1 W.1.2
    have hΩj_vol : μ Ωj ≤ 2 * μ (O j) := by
      rw [measure_iUnion (h𝒲_disj j) (fun W => stCube_measurableSet d W.1.1 W.1.2)]
      exact h𝒲_vol j
    -- For each `k : ℕ`, `∑' W : 𝒲 j, ∫⁻ z, ‖pieceW j k W z‖ₑ ^ 2 ≤ 2 * ∫⁻ z in Ωj \ O (j+1), stCubeAvgSq (k+1) (stCubeIdx z)`
    have hstep_k : ∀ k : ℕ,
        ∑' W : 𝒲 j, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ ≤
          2 * ∫⁻ z in Ωj \ O (j + 1),
            stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := by
      intro k
      let Aj : Set (STIdx d) := {ν : STIdx d | 0 < stCubeAvgSq part (k + 1) g ν ∧ assignJ k ν = j}
      have hsumW : ∑' W : 𝒲 j, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ =
          ∑' ν : STIdx d, if ν ∈ Aj then ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν,
            ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂μ else 0 := by
        have hLHS : ∑' W : 𝒲 j, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ =
            ∫⁻ z in ⋃ W : 𝒲 j, S_W j k W, ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [lintegral_iUnion (fun W => hSW_m j k W) (hSW_disj_W j k)]
          congr 1; funext W
          rw [← lintegral_indicator (hSW_m j k W)]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ S_W j k W
          · rw [Set.indicator_of_mem hz]; dsimp only [pieceW]; rw [Set.indicator_of_mem hz]
          · rw [Set.indicator_of_notMem hz]; dsimp only [pieceW]
            rw [Set.indicator_of_notMem hz, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        have hU_eq : (⋃ W : 𝒲 j, S_W j k W) = ⋃ ν : STIdx d, if ν ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν else ∅ := by
          ext z; simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨W, hpos, hj, _⟩
            refine ⟨stCubeIdx d ((k + 1 : ℕ) : ℤ) z, ?_⟩
            have hmem : stCubeIdx d ((k + 1 : ℕ) : ℤ) z ∈ Aj := ⟨hpos, hj⟩
            rw [if_pos hmem]; exact mem_stCube_self d _ z
          · rintro ⟨ν, hz⟩
            by_cases hν : ν ∈ Aj
            · rw [if_pos hν] at hz
              have hidx : stCubeIdx d ((k + 1 : ℕ) : ℤ) z = ν := stCubeIdx_of_mem hz
              have hpos : 0 < stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) := hidx ▸ hν.1
              have hj : assignJ k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) = j := hidx ▸ hν.2
              exact ⟨hj ▸ assignW k (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) hpos, hpos, hj, rfl⟩
            · rw [if_neg hν] at hz; exact absurd hz (Set.notMem_empty z)
        rw [hLHS, hU_eq]
        have hdisj_ν : Pairwise (fun ν₁ ν₂ : STIdx d =>
            Disjoint (if ν₁ ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν₁ else ∅)
              (if ν₂ ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν₂ else ∅)) := by
          intro ν₁ ν₂ hne
          split_ifs
          · exact stCube_disjoint_of_ne hne
          · exact disjoint_empty _
          · exact empty_disjoint _
          · exact disjoint_empty _
        rw [lintegral_iUnion (fun ν => by split_ifs; exact stCube_measurableSet d _ ν; exact MeasurableSet.empty) hdisj_ν]
        congr 1; funext ν; split_ifs <;> simp
      rw [hsumW]
      -- Each `ν ∈ Aj` lies in `Ωj`, and `μ (stCube ν \ O (j+1)) ≥ μ (stCube ν) / 2`!
      have hterm_ν : ∀ ν : STIdx d,
          (if ν ∈ Aj then ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν, ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂μ else 0) ≤
          2 * ∫⁻ z in (if ν ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1) else ∅),
            stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := by
        intro ν
        by_cases hν : ν ∈ Aj
        · rw [if_pos hν, if_pos hν]
          have hnotP : μ (stCube d ((k + 1 : ℕ) : ℤ) ν ∩ O (j + 1)) ≤ μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 := by
            have := (hassignJ_spec k ν hν.1).2; rw [hν.2] at this; exact not_lt.mp this
          have hvol_diff : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≤ 2 * μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) := by
            have hadd := measure_inter_add_sdiff (stCube d ((k + 1 : ℕ) : ℤ) ν) (hO_m (j + 1)) (μ := μ)
            have hvol_netop : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ ⊤ := by
              rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact ENNReal.ofReal_ne_top
            have hhalf_le : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 ≤ μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) := by
              have hne_half : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 ≠ ⊤ :=
                (ENNReal.div_lt_top hvol_netop (by norm_num)).ne
              have hle1 : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 + μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 ≤
                  μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 + μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) := by
                calc μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 + μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2
                    = μ (stCube d ((k + 1 : ℕ) : ℤ) ν) := ENNReal.add_halves _
                  _ = μ (stCube d ((k + 1 : ℕ) : ℤ) ν ∩ O (j + 1)) + μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) := hadd.symm
                  _ ≤ μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2 + μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) :=
                      add_le_add hnotP le_rfl
              exact (ENNReal.add_le_add_iff_left hne_half).mp hle1
            calc μ (stCube d ((k + 1 : ℕ) : ℤ) ν)
                = 2 * (μ (stCube d ((k + 1 : ℕ) : ℤ) ν) / 2) := by
                  rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
              _ ≤ 2 * μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) := mul_le_mul' le_rfl hhalf_le
          have hconst : ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1),
              stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ =
              stCubeAvgSq part (k + 1) g ν * μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1)) := by
            rw [setLIntegral_congr_fun ((stCube_measurableSet d _ ν).diff (hO_m (j + 1)))
              (fun z hz => by rw [stCubeIdx_of_mem hz.1]), setLIntegral_const]
          rw [hconst]
          have hvol_ne0 : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ 0 := by
            rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          have hvol_netop : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ ⊤ := by
            rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact ENNReal.ofReal_ne_top
          calc ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν, ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂μ
              = stCubeAvgSq part (k + 1) g ν * μ (stCube d ((k + 1 : ℕ) : ℤ) ν) := by
                unfold stCubeAvgSq; rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hvol_ne0 hvol_netop, one_mul]
            _ ≤ stCubeAvgSq part (k + 1) g ν * (2 * μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1))) :=
                mul_le_mul' le_rfl hvol_diff
            _ = 2 * (stCubeAvgSq part (k + 1) g ν * μ (stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1))) := by ring
        · rw [if_neg hν, if_neg hν]; simp
      have hdisj_diff : Pairwise (fun ν₁ ν₂ : STIdx d =>
          Disjoint (if ν₁ ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν₁ \ O (j + 1) else ∅)
            (if ν₂ ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν₂ \ O (j + 1) else ∅)) := by
        intro ν₁ ν₂ hne
        split_ifs
        · exact (stCube_disjoint_of_ne hne).mono Set.diff_subset Set.diff_subset
        · exact disjoint_empty _
        · exact empty_disjoint _
        · exact disjoint_empty _
      have hsub_Ωj : (⋃ ν : STIdx d, if ν ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1) else ∅) ⊆
          Ωj \ O (j + 1) := by
        refine Set.iUnion_subset fun ν => ?_
        split_ifs with hν
        · intro z ⟨hz1, hz2⟩
          have hW := hassignW_spec k ν hν.1
          exact ⟨Set.mem_iUnion.mpr ⟨hν.2 ▸ assignW k ν hν.1, by
            have := hW.2 hz1; cases hν.2; exact this⟩, hz2⟩
        · exact Set.empty_subset _
      calc ∑' ν : STIdx d, (if ν ∈ Aj then ∫⁻ z in stCube d ((k + 1 : ℕ) : ℤ) ν,
              ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) ∂μ else 0)
          ≤ ∑' ν : STIdx d, 2 * ∫⁻ z in (if ν ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1) else ∅),
              stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := tsum_le_tsum hterm_ν
        _ = 2 * ∑' ν : STIdx d, ∫⁻ z in (if ν ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1) else ∅),
              stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := ENNReal.tsum_mul_left
        _ = 2 * ∫⁻ z in (⋃ ν : STIdx d, if ν ∈ Aj then stCube d ((k + 1 : ℕ) : ℤ) ν \ O (j + 1) else ∅),
              stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := by
            rw [lintegral_iUnion (fun ν => by split_ifs; exact (stCube_measurableSet d _ ν).diff (hO_m (j + 1)); exact MeasurableSet.empty) hdisj_diff]
        _ ≤ 2 * ∫⁻ z in Ωj \ O (j + 1), stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ :=
            mul_le_mul' le_rfl (lintegral_mono_set hsub_Ωj)
    calc ∑' W : 𝒲 j, ∑' k : ℕ, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ
        = ∑' k : ℕ, ∑' W : 𝒲 j, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ := ENNReal.tsum_comm
      _ ≤ ∑' k : ℕ, 2 * ∫⁻ z in Ωj \ O (j + 1),
            stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := tsum_le_tsum hstep_k
      _ = 2 * ∑' k : ℕ, ∫⁻ z in Ωj \ O (j + 1),
            stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z) ∂μ := ENNReal.tsum_mul_left
      _ = 2 * ∫⁻ z in Ωj \ O (j + 1), stSqFnSq part g z ∂μ := by
          congr 1; unfold stSqFnSq
          exact (lintegral_tsum (f := fun k z => stCubeAvgSq part (k + 1) g (stCubeIdx d ((k + 1 : ℕ) : ℤ) z))
            fun k => ((measurable_of_countable (stCubeAvgSq part (k + 1) g)).comp
              (measurable_stCubeIdx d ((k + 1 : ℕ) : ℤ))).aemeasurable).symm
      _ ≤ 2 * (ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ 2) * μ (Ωj \ O (j + 1))) := by
          have hΩj_m : MeasurableSet Ωj := MeasurableSet.iUnion fun W => stCube_measurableSet d W.1.1 W.1.2
          refine mul_le_mul' le_rfl ?_
          rw [← setLIntegral_const]
          refine setLIntegral_mono' (hΩj_m.diff (hO_m (j + 1))) fun z hz => ?_
          have hle : stSqFn part g z ≤ ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) := not_lt.mp hz.2
          have hsq := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
          unfold stSqFn at hsq
          rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq
      _ ≤ 2 * (ENNReal.ofReal (((2 : ℝ) ^ (j + 1)) ^ 2) * (2 * μ (O j))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl ((measure_mono Set.sdiff_subset).trans hΩj_vol))
      _ = ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j) := by
          have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          have hpow : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 := by
            rw [zpow_add₀ (by norm_num), zpow_one]; ring
          rw [hpow, show 2 * (ENNReal.ofReal (4 * ((2 : ℝ) ^ j) ^ 2) * (2 * μ (O j))) =
              (2 * 2 * ENNReal.ofReal (4 * ((2 : ℝ) ^ j) ^ 2)) * μ (O j) by ring]
          congr 1
          rw [h2eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  -- Define total per-`j` piece `a_j j k` and prove the per-`j` bound:
  -- `ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_j j k)) ≤ (C1_tot + C2_tot) * 2^j * (μ (O j))^{1/p}`
  let Wfin : (j : ℤ) → ℕ → Finset (𝒲 j) := fun j k => (h𝒲_fin j k).toFinset
  let a_j : ℤ → ℕ → Space d × ℝ → ℂ := fun j k z => ∑ W ∈ Wfin j k, pieceW j k W z
  -- Tiny finite-sum integrability / integral / lintegral helpers (name-independent)
  have hfin_int : ∀ {ι : Type} (s : Finset ι) (f : ι → Space d × ℝ → ℂ),
      (∀ i ∈ s, Integrable (f i) μ) → Integrable (fun z => ∑ i ∈ s, f i z) μ := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simp [integrable_zero]
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
  have hfin_integral : ∀ {ι : Type} (s : Finset ι) (f : ι → Space d × ℝ → ℂ),
      (∀ i ∈ s, Integrable (f i) μ) →
      ∫ z : Space d × ℝ, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫ z : Space d × ℝ, f i z ∂μ := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      rw [integral_add (f := f a) (g := fun z => ∑ i ∈ s', f i z)
        (hf a (Finset.mem_cons_self _ _)) (hfin_int s' f fun i hi => hf i (Finset.mem_cons_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]
  have hfin_lintegral : ∀ {ι : Type} (s : Finset ι) (f : ι → Space d × ℝ → ℝ≥0∞),
      (∀ i ∈ s, Measurable (f i)) →
      ∫⁻ z : Space d × ℝ, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫⁻ z : Space d × ℝ, f i z ∂μ := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      rw [lintegral_add_left (hf a (Finset.mem_cons_self _ _)),
        ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]
  -- Helper: strongly measurable + bounded + compactly supported for ANY finite sum of `pieceW j k W` over `s ⊆ Wfin j k`
  have hfin_props : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      StronglyMeasurable (fun z => ∑ W ∈ s, pieceW j k W z) ∧
      (∃ M R_s : ℝ, 0 < R_s ∧ (∀ z, ‖∑ W ∈ s, pieceW j k W z‖ ≤ M) ∧
        (∀ y t, (∑ W ∈ s, pieceW j k W (y, t)) ≠ 0 → ‖y‖ ≤ R_s ∧ t ∈ Icc (99 / 100 : ℝ) (201 / 100))) ∧
      (∀ x : Space d, tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z) x =
        ∑ W ∈ s, tildeHalfWaveOp part (k + 1) (pieceW j k W) x) := by
    intro j k s
    obtain ⟨Mk, hMk0, hMk⟩ := hgk_bd k
    have hsm_s : StronglyMeasurable fun z => ∑ W ∈ s, pieceW j k W z :=
      Finset.stronglyMeasurable_fun_sum s fun W _ => hpieceW_sm j k W
    have hbd_val : ∀ z : Space d × ℝ, ‖∑ W ∈ s, pieceW j k W z‖ ≤ Mk := by
      intro z
      by_cases hex : ∃ W ∈ s, z ∈ S_W j k W
      · rcases hex with ⟨W₀, hW₀s, hz₀⟩
        have hsum_eq : ∑ W ∈ s, pieceW j k W z = pieceW j k W₀ z := by
          refine Finset.sum_eq_single W₀ (fun W _ hne => ?_) (fun h => absurd hW₀s h)
          have hnot : z ∉ S_W j k W := Set.disjoint_left.mp (hSW_disj_W j k hne.symm) hz₀
          exact Set.indicator_of_notMem hnot _
        rw [hsum_eq]; dsimp only [pieceW]; rw [Set.indicator_of_mem hz₀]; exact hMk z
      · push Not at hex
        have hsum_eq : ∑ W ∈ s, pieceW j k W z = 0 :=
          Finset.sum_eq_zero fun W hWs => Set.indicator_of_notMem (hex W hWs) _
        rw [hsum_eq, norm_zero]; exact hMk0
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
    have hpiece_int : ∀ W : 𝒲 j, Integrable (pieceW j k W) μ := fun W => by
      have hgk_int : Integrable (stPiece part (k + 1) g) μ :=
        ⟨(stronglyMeasurable_stPiece part (k + 1) hg_sm).aestronglyMeasurable, hgk_L1 k⟩
      exact hgk_int.indicator (hSW_m j k W)
    have hlin : ∀ x : Space d, tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z) x =
        ∑ W ∈ s, tildeHalfWaveOp part (k + 1) (pieceW j k W) x := by
      intro x
      have hs_int : Integrable (fun z => ∑ W ∈ s, pieceW j k W z) μ :=
        hfin_int s (fun W => pieceW j k W) fun W _ => hpiece_int W
      rw [(tildeHalfWaveOp_eq_prod_integral part (k + 1) hs_int (fun y t h => (hsupp_s y t h).2)).1 x]
      obtain ⟨M_K, _, hMK⟩ := tildeWaveKernel_bounded part (k + 1)
      have hint_term : ∀ W ∈ s, Integrable (fun z : Space d × ℝ =>
          tildeWaveKernel part (k + 1) (x - z.1) z.2 * pieceW j k W z) μ := by
        intro W _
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
        refine ((hpiece_int W).norm.const_mul M_K).mono'
          (hker_sm.aestronglyMeasurable.mul (hpieceW_sm j k W).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK _ _) (norm_nonneg _))
      have hmul_sum : (fun z : Space d × ℝ => tildeWaveKernel part (k + 1) (x - z.1) z.2 * ∑ W ∈ s, pieceW j k W z) =
          (fun z => ∑ W ∈ s, tildeWaveKernel part (k + 1) (x - z.1) z.2 * pieceW j k W z) :=
        funext fun z => Finset.mul_sum _ _ _
      rw [hmul_sum, hfin_integral s (fun W z => tildeWaveKernel part (k + 1) (x - z.1) z.2 * pieceW j k W z) hint_term]
      refine Finset.sum_congr rfl fun W _ => ?_
      exact ((tildeHalfWaveOp_eq_prod_integral part (k + 1) (hpiece_int W)
        (fun y t h => (hpieceW_supp j k W (y, t) h).2)).1 x).symm
    exact ⟨hsm_s, ⟨Mk, Rs, hRs_pos, hbd_val, hsupp_s⟩, hlin⟩
  -- Helper: strong measurability of `tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z)`
  have hfin_op_sm : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      StronglyMeasurable (tildeHalfWaveOp part (k + 1) (fun z => ∑ W ∈ s, pieceW j k W z)) := by
    intro j k s
    have hgk_int : Integrable (stPiece part (k + 1) g) μ :=
      ⟨(stronglyMeasurable_stPiece part (k + 1) hg_sm).aestronglyMeasurable, hgk_L1 k⟩
    have hs_int : Integrable (fun z => ∑ W ∈ s, pieceW j k W z) μ :=
      hfin_int s (fun W => pieceW j k W) fun W _ => hgk_int.indicator (hSW_m j k W)
    obtain ⟨_, ⟨_, _, _, _, hsupp_s⟩, _⟩ := hfin_props j k s
    exact (tildeHalfWaveOp_eq_prod_integral part (k + 1) hs_int (fun y t h => (hsupp_s y t h).2)).2
  -- Helper: `L²` norm and support measure of a finite sum `∑ W ∈ s, pieceW j k W`
  have hfin_L2 : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      eLpNorm (fun z => ∑ W ∈ s, pieceW j k W z) 2 μ =
        (∑ W ∈ s, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    intro j k s
    obtain ⟨hsm_s, _, _⟩ := hfin_props j k s
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hsm_s.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    have hpt : ∀ z : Space d × ℝ, ‖∑ W ∈ s, pieceW j k W z‖ₑ ^ (2 : ℝ) = ∑ W ∈ s, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) := by
      intro z
      by_cases hex : ∃ W ∈ s, z ∈ S_W j k W
      · rcases hex with ⟨W₀, hW₀s, hz₀⟩
        have hL : ∑ W ∈ s, pieceW j k W z = pieceW j k W₀ z := by
          refine Finset.sum_eq_single W₀ (fun W _ hne => ?_) (fun h => absurd hW₀s h)
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (hSW_disj_W j k hne.symm) hz₀) _
        have hR : ∑ W ∈ s, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) = ‖pieceW j k W₀ z‖ₑ ^ (2 : ℝ) := by
          refine Finset.sum_eq_single W₀ (fun W _ hne => ?_) (fun h => absurd hW₀s h)
          have h0 : pieceW j k W z = 0 :=
            Set.indicator_of_notMem (Set.disjoint_left.mp (hSW_disj_W j k hne.symm) hz₀) _
          rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        rw [hL, hR]
      · push Not at hex
        have hL : ∑ W ∈ s, pieceW j k W z = 0 :=
          Finset.sum_eq_zero fun W hWs => Set.indicator_of_notMem (hex W hWs) _
        have hR : ∑ W ∈ s, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) = 0 :=
          Finset.sum_eq_zero fun W hWs => by
            dsimp only [pieceW]
            rw [Set.indicator_of_notMem (hex W hWs), eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        rw [hL, hR, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    simp_rw [hpt]
    exact hfin_lintegral s (fun W z => ‖pieceW j k W z‖ₑ ^ (2 : ℝ))
      fun W _ => (hpieceW_sm j k W).measurable.eNorm.pow_const 2
  have hfin_Lp1 : ∀ (j : ℤ) (k : ℕ) (s : Finset (𝒲 j)),
      eLpNorm (fun z => ∑ W ∈ s, pieceW j k W z) (ENNReal.ofReal p₁) μ ≤
        (∑ W ∈ s, μ (stCube d W.1.1 W.1.2)) ^ (1 / p₁ - 1 / 2) *
          (∑ W ∈ s, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    intro j k s
    obtain ⟨hsm_s, _, _⟩ := hfin_props j k s
    let S : Set (Space d × ℝ) := ⋃ W ∈ s, stCube d W.1.1 W.1.2
    have hS_m : MeasurableSet S := Finset.measurableSet_biUnion s fun W _ => stCube_measurableSet d W.1.1 W.1.2
    have hS_vol : μ S = ∑ W ∈ s, μ (stCube d W.1.1 W.1.2) :=
      measure_biUnion_finset (fun W₁ _ W₂ _ hne => h𝒲_disj j hne) (fun W _ => stCube_measurableSet d W.1.1 W.1.2)
    have hsupp : ∀ z, z ∉ S → (∑ W ∈ s, pieceW j k W z) = 0 := fun z hz =>
      Finset.sum_eq_zero fun W hWs => Set.indicator_of_notMem
        (fun hmem => hz (Set.mem_biUnion hWs (hSW_sub j k W hmem))) _
    have h1 := eLpNorm_le_mul_eLpNorm_two μ hp1_0 hp1_2 hS_m hsm_s hsupp
    rwa [hS_vol, hfin_L2 j k s] at h1
  -- Weight function for `ellpLpNorm`
  let w : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q))
  have hw0 : ∀ k, 0 ≤ w k := fun k => by dsimp only [w]; positivity
  -- Helper: `L¹` triangle inequality for a finite sum `∑ W ∈ s, F W`
  have heLp1_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → Space d → ℂ),
      (∀ i ∈ s, StronglyMeasurable (F i)) →
      eLpNorm (fun x => ∑ i ∈ s, F i x) 1 volume ≤ ∑ i ∈ s, eLpNorm (F i) 1 volume := by
    intro ι s F hF
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      exact (eLpNorm_add_le (p := 1) le_rfl).trans
        (add_le_add le_rfl (ih fun i hi => hF i (Finset.mem_cons_of_mem hi)))
  -- **Per-`j` bound**: split `Wfin j k` into small cubes (`1 ≤ W.1.1`) and large cubes (`W.1.1 ≤ 0`)
  have hper_j : ∀ j : ℤ,
      ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_j j k)) ≤
        ENNReal.ofReal ((C1_tot + C2_tot) * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
    intro j
    haveI : Countable (𝒲 j) := Subtype.countable
    let s_sm_tot : ℕ → Finset (𝒲 j) := fun k => (Wfin j k).filter (fun W => 1 ≤ W.1.1)
    let s_lg : ℕ → Finset (𝒲 j) := fun k => (Wfin j k).filter (fun W => W.1.1 ≤ 0)
    let a_sm_tot : ℕ → Space d × ℝ → ℂ := fun k z => ∑ W ∈ s_sm_tot k, pieceW j k W z
    let a_lg : ℕ → Space d × ℝ → ℂ := fun k z => ∑ W ∈ s_lg k, pieceW j k W z
    -- **Case 1: Small cubes (`1 ≤ W.1.1 ≤ k + 1`)**, grouped by `n = (k + 1) - W.1.1 ≥ 0`
    let s_sm : ℕ → ℕ → Finset (𝒲 j) := fun n k =>
      (Wfin j k).filter (fun W => 1 ≤ W.1.1 ∧ W.1.1 = ((k + 1 : ℕ) : ℤ) - (n : ℤ))
    let a_sm : ℕ → ℕ → Space d × ℝ → ℂ := fun n k z => ∑ W ∈ s_sm n k, pieceW j k W z
    have hcase1_n : ∀ n : ℕ,
        ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_sm n k)) ≤
          ENNReal.ofReal (C1_base * r_sm ^ n * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
      intro n
      let μ_sm : ℕ → ℝ≥0∞ := fun k => ∑ W ∈ s_sm n k, μ (stCube d W.1.1 W.1.2)
      let E_sm : ℕ → ℝ≥0∞ := fun k => ∑ W ∈ s_sm n k, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ
      have hk_term : ∀ k : ℕ,
          (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) (ENNReal.ofReal p) volume) ^ p ≤
            (ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n)) ^ p *
              ((μ_sm k) ^ (1 - p / 2) * (E_sm k) ^ (p / 2)) := by
        intro k
        obtain ⟨hsm_ak, hbd_ak, hlin_ak⟩ := hfin_props j k (s_sm n k)
        -- `L¹` bound via `hL1_sm` + finite Cauchy--Schwarz
        have hL1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) 1 volume ≤
            ENNReal.ofReal (C_sm * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2)) *
              (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2)))) *
              (μ_sm k) ^ (1 / 2 : ℝ) * (E_sm k) ^ (1 / 2 : ℝ) := by
          have h1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) 1 volume ≤
              ∑ W ∈ s_sm n k, eLpNorm (tildeHalfWaveOp part (k + 1) (pieceW j k W)) 1 volume := by
            rw [show tildeHalfWaveOp part (k + 1) (a_sm n k) =
                fun x => ∑ W ∈ s_sm n k, tildeHalfWaveOp part (k + 1) (pieceW j k W) x from funext hlin_ak]
            exact heLp1_sum (s_sm n k) (fun W : 𝒲 j => tildeHalfWaveOp part (k + 1) (pieceW j k W))
              (fun W _ => by
                have hgk_int : Integrable (stPiece part (k + 1) g) μ :=
                  ⟨(stronglyMeasurable_stPiece part (k + 1) hg_sm).aestronglyMeasurable, hgk_L1 k⟩
                exact (tildeHalfWaveOp_eq_prod_integral part (k + 1) (hgk_int.indicator (hSW_m j k W))
                  (fun y t h => (hpieceW_supp j k W (y, t) (by exact h)).2)).2)
          obtain ⟨Mk, _, hMk⟩ := hgk_bd k
          have hterm_W : ∀ W ∈ s_sm n k,
              eLpNorm (tildeHalfWaveOp part (k + 1) (pieceW j k W)) 1 volume ≤
              ENNReal.ofReal (C_sm * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2)) *
                (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2)))) *
                ((μ (stCube d W.1.1 W.1.2)) ^ (1 / 2 : ℝ) *
                  (∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
            intro W hWs
            have hWmem := Finset.mem_filter.mp hWs
            have hWle : W.1.1 ≤ ((k + 1 : ℕ) : ℤ) := (h𝒲_fin j k).mem_toFinset.mp hWmem.1
            have hW1 : 1 ≤ W.1.1 := hWmem.2.1
            have hWeq : W.1.1 = ((k + 1 : ℕ) : ℤ) - (n : ℤ) := hWmem.2.2
            have hbdW : ∃ M : ℝ, ∀ z, ‖pieceW j k W z‖ ≤ M :=
              ⟨Mk, fun z => by
                by_cases hz : z ∈ S_W j k W
                · dsimp only [pieceW]; rw [Set.indicator_of_mem hz]; exact hMk z
                · dsimp only [pieceW]; rw [Set.indicator_of_notMem hz, norm_zero]
                  exact (norm_nonneg _).trans (hMk z)⟩
            have hL1W := hL1_sm (k + 1) W.1.1 W.1.2 (pieceW j k W) (by omega) hW1 hWle
              (hpieceW_sm j k W) hbdW (hpieceW_supp j k W)
            have hL2W : eLpNorm (pieceW j k W) 2 μ =
                (∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hpieceW_sm j k W).aestronglyMeasurable]
              simp only [ENNReal.toReal_ofNat]
            have hpow : ((2 : ℝ) ^ (W.1.1 : ℤ)) ^ (((d : ℝ) - 1) / 2) =
                (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2)) *
                  (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2))) := by
              rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; rw [hWeq]; push_cast; ring
            rw [hL2W, hpow, ← mul_assoc C_sm, mul_assoc] at hL1W
            exact hL1W
          refine h1.trans ((Finset.sum_le_sum hterm_W).trans ?_)
          rw [← Finset.mul_sum, mul_assoc (ENNReal.ofReal _)]
          refine mul_le_mul' le_rfl ?_
          exact ennreal_finset_sum_rpow_mul_le Real.HolderConjugate.two_two (s_sm n k)
            (fun W => μ (stCube d W.1.1 W.1.2))
            (fun W => ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ)
        -- `L^{p₁}` bound via `hsingle` + `hfin_Lp1`
        have hLp1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) (ENNReal.ofReal p₁) volume ≤
            ENNReal.ofReal (C_sing * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁)) *
              ((μ_sm k) ^ (1 / p₁ - 1 / 2) * (E_sm k) ^ (1 / 2 : ℝ)) :=
          (hsingle (k + 1) (by omega) (a_sm n k) hsm_ak hbd_ak).trans
            (mul_le_mul' le_rfl (hfin_Lp1 j k (s_sm n k)))
        -- Interpolate `L^1` and `L^{p₁}` via `eLpNorm_interp_one_p1`
        have hinterp := eLpNorm_interp_one_p1 hp1 hpp1 (hfin_op_sm j k (s_sm n k))
        have hbase : ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n) *
              ((μ_sm k) ^ (1 / p - 1 / 2) * (E_sm k) ^ (1 / 2 : ℝ)) := by
          have h1 : ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (w k) *
                ((ENNReal.ofReal (C_sm * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2)) *
                    (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2)))) *
                  ((μ_sm k) ^ (1 / 2 : ℝ) * (E_sm k) ^ (1 / 2 : ℝ))) ^ θ *
                (ENNReal.ofReal (C_sing * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁)) *
                  ((μ_sm k) ^ (1 / p₁ - 1 / 2) * (E_sm k) ^ (1 / 2 : ℝ))) ^ (1 - θ)) := by
            refine mul_le_mul' le_rfl (hinterp.trans (mul_le_mul' ?_ ?_))
            · exact ENNReal.rpow_le_rpow (by rwa [mul_assoc] at hL1) hθ_pos.le
            · exact ENNReal.rpow_le_rpow hLp1 h1mθ_pos.le
          refine h1.trans (le_of_eq ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ h1mθ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ h1mθ_pos.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          -- Rearrange constants vs `μ_sm k` vs `E_sm k`
          have hrearr : ∀ a b c u1 u2 v1 v2 : ℝ≥0∞,
              a * ((b * (u1 * v1)) * (c * (u2 * v2))) = (a * b * c) * ((u1 * u2) * (v1 * v2)) := by
            intros; ring
          rw [hrearr]
          congr 1
          · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) h1mθ_pos.le,
              ← ENNReal.ofReal_mul (hw0 k), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp only [w, r_sm, α]
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num)]
            have h2pow : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q)) *
                ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) * θ) *
                  (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ))) = 1 := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              have hexp0 : -(((k + 1 : ℕ) : ℝ) * sPlus d q) +
                  (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) * θ +
                    ((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ)) = 0 := by
                have hfac : -(((k + 1 : ℕ) : ℝ) * sPlus d q) +
                    (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) * θ +
                      ((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ)) =
                    ((k + 1 : ℕ) : ℝ) * (θ * (-sPlus d q + ((d : ℝ) - 1) / 2) +
                      (1 - θ) * (sPlus d q₁ - sPlus d q)) := by ring
                rw [hfac, hexp_sm, mul_zero]
              rw [hexp0, Real.rpow_zero]
            have hnpow : (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2)) * θ) =
                (2 : ℝ) ^ (-(θ * (((d : ℝ) - 1) / 2)) * (n : ℝ)) := by congr 1; ring
            calc (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q)) *
                  (C_sm ^ θ * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) * θ) *
                    (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2)) * θ)) *
                  (C_sing ^ (1 - θ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ)))
                = C_sm ^ θ * C_sing ^ (1 - θ) * (2 : ℝ) ^ (-((n : ℝ) * (((d : ℝ) - 1) / 2)) * θ) *
                    ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q)) *
                      ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2) * θ) *
                        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ)))) := by ring
              _ = C_sm ^ θ * C_sing ^ (1 - θ) * (2 : ℝ) ^ (-(θ * (((d : ℝ) - 1) / 2)) * (n : ℝ)) := by
                    rw [h2pow, mul_one, hnpow]
              _ = C_sm ^ θ * C_sing ^ (1 - θ) * ((2 : ℝ) ^ (-(θ * (((d : ℝ) - 1) / 2)))) ^ n := by
                    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
          · congr 1
            · rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by
                have : 0 < 1 / p₁ - 1 / 2 := by
                  have : 1 / 2 < 1 / p₁ := one_div_lt_one_div_of_lt hp1_0 hp1_2; linarith
                positivity)]
              congr 1; linarith [hexp_vol]
            · rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
              congr 1; ring
        refine (ENNReal.rpow_le_rpow hbase hp0.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1; congr 1
        · congr 1; field_simp [hp0.ne']
        · congr 1; ring
      -- Sum `p`-th powers over `k : ℕ`, apply Hölder (`(1 - p/2) + p/2 = 1`)
      have hconj_p : Real.HolderConjugate (2 / (2 - p)) (2 / p) := by
        refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
        · rw [one_lt_div (sub_pos.mpr hp2)]; linarith
        · rw [inv_div, inv_div]; field_simp; ring
      have hμ_tot : ∑' k : ℕ, μ_sm k ≤ 2 * μ (O j) := by
        have hrewrite : ∀ k : ℕ, μ_sm k = ∑' W : 𝒲 j, if W ∈ s_sm n k then μ (stCube d W.1.1 W.1.2) else 0 := by
          intro k; dsimp only [μ_sm]
          rw [tsum_eq_sum (s := s_sm n k) fun W hW => if_neg hW]
          exact Finset.sum_congr rfl fun W hW => (if_pos hW).symm
        simp_rw [hrewrite]; rw [ENNReal.tsum_comm]
        refine (tsum_le_tsum fun W : 𝒲 j => ?_).trans (h𝒲_vol j)
        by_cases hW_ex : ∃ k : ℕ, W ∈ s_sm n k
        · rcases hW_ex with ⟨k₀, hk₀⟩
          have huniq : ∀ k : ℕ, W ∈ s_sm n k → k = k₀ := by
            intro k hk
            have h1 := (Finset.mem_filter.mp hk).2.2
            have h2 := (Finset.mem_filter.mp hk₀).2.2
            omega
          rw [tsum_eq_single k₀ (fun k hne => if_neg fun hk => hne (huniq k hk)), if_pos hk₀]
        · push Not at hW_ex
          simp [hW_ex]
      have hE_tot : ∑' k : ℕ, E_sm k ≤ ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j) := by
        have hstep : ∀ k : ℕ, E_sm k ≤ ∑' W : 𝒲 j, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ := by
          intro k; dsimp only [E_sm]
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun t : Finset (𝒲 j) => ∑ W ∈ t, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) (s_sm n k)
        exact (tsum_le_tsum hstep).trans (by rw [ENNReal.tsum_comm]; exact henergy j)
      have hsum_p : ∑' k : ℕ, (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) (ENNReal.ofReal p) volume) ^ p ≤
          (ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n)) ^ p *
            ((2 * μ (O j)) ^ (1 - p / 2) * (ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j)) ^ (p / 2)) := by
        calc ∑' k : ℕ, (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_sm n k)) (ENNReal.ofReal p) volume) ^ p
            ≤ ∑' k : ℕ, (ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n)) ^ p *
                ((μ_sm k) ^ (1 - p / 2) * (E_sm k) ^ (p / 2)) := tsum_le_tsum hk_term
          _ = (ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n)) ^ p *
                ∑' k : ℕ, (μ_sm k) ^ (1 - p / 2) * (E_sm k) ^ (p / 2) := ENNReal.tsum_mul_left
          _ ≤ (ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n)) ^ p *
                ((∑' k : ℕ, μ_sm k) ^ (1 - p / 2) * (∑' k : ℕ, E_sm k) ^ (p / 2)) := by
              refine mul_le_mul' le_rfl ?_
              have h1 := ennreal_tsum_rpow_mul_le hconj_p μ_sm E_sm
              have he1 : 1 / (2 / (2 - p)) = 1 - p / 2 := by field_simp
              have he2 : 1 / (2 / p) = p / 2 := by field_simp
              rwa [he1, he2] at h1
          _ ≤ (ENNReal.ofReal (C_sm ^ θ * C_sing ^ (1 - θ) * r_sm ^ n)) ^ p *
                ((2 * μ (O j)) ^ (1 - p / 2) * (ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j)) ^ (p / 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hμ_tot (by linarith))
                (ENNReal.rpow_le_rpow hE_tot (by positivity)))
      unfold ellpLpNorm
      refine (ENNReal.rpow_le_rpow hsum_p (one_div_pos.mpr hp0).le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 - p / 2) * (1 / p) = 1 / p - 1 / 2 by field_simp [hp0.ne'],
        show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
        ENNReal.mul_rpow_of_nonneg _ _ (by
          have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2; linarith),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hrearr2 : ∀ a b c u v : ℝ≥0∞, a * ((b * u) * (c * v)) = (a * b * c) * (u * v) := by intros; ring
      rw [hrearr2]
      congr 1
      · have h1p2 : 0 ≤ 1 / p - 1 / 2 := by
          have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2; linarith
        have h2e : (2 : ℝ≥0∞) ^ (1 / p - 1 / 2) = ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1 / 2)) := by
          rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) h1p2]
        rw [h2e, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsqrt16 : (16 * ((2 : ℝ) ^ j) ^ 2) ^ (1 / 2 : ℝ) = 4 * (2 : ℝ) ^ j := by
          rw [show (16 * ((2 : ℝ) ^ j) ^ 2 : ℝ) = (4 * (2 : ℝ) ^ j) ^ 2 by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
            Real.rpow_one]
        rw [hsqrt16, hC1b]; ring
      · rw [← ENNReal.rpow_add_of_nonneg _ _ (by
            have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2; linarith) (by norm_num)]
        congr 1; ring
    -- Combine small cubes over `n : ℕ` via `ellpLpNorm_tsum_nat_le`
    have hcase1 : ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_sm_tot k)) ≤
        ENNReal.ofReal (C1_tot * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
      have hpt : ∀ k x, ‖tildeHalfWaveOp part (k + 1) (a_sm_tot k) x‖ₑ ≤
          ∑' n : ℕ, ‖tildeHalfWaveOp part (k + 1) (a_sm n k) x‖ₑ := by
        intro k x
        have hlin_n : tildeHalfWaveOp part (k + 1) (a_sm_tot k) x =
            ∑ n ∈ Finset.range (k + 1), tildeHalfWaveOp part (k + 1) (a_sm n k) x := by
          rw [(hfin_props j k (s_sm_tot k)).2.2 x]
          have hlin_each : ∀ n ∈ Finset.range (k + 1),
              tildeHalfWaveOp part (k + 1) (a_sm n k) x =
                ∑ W ∈ s_sm n k, tildeHalfWaveOp part (k + 1) (pieceW j k W) x :=
            fun n _ => (hfin_props j k (s_sm n k)).2.2 x
          rw [Finset.sum_congr rfl hlin_each, ← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ fun _ _ => rfl
            ext W; simp only [Finset.mem_biUnion, Finset.mem_range, s_sm_tot, s_sm, Finset.mem_filter]
            constructor
            · rintro ⟨hWfin, hW1⟩
              have hWle : W.1.1 ≤ ((k + 1 : ℕ) : ℤ) := (h𝒲_fin j k).mem_toFinset.mp hWfin
              exact ⟨(((k + 1 : ℕ) : ℤ) - W.1.1).toNat, by omega, hWfin, hW1, by omega⟩
            · rintro ⟨n, _, hWfin, hW1, _⟩; exact ⟨hWfin, hW1⟩
          · intro n₁ _ n₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro W h1 h2
            have he1 := (Finset.mem_filter.mp h1).2.2
            have he2 := (Finset.mem_filter.mp h2).2.2
            omega
        rw [hlin_n]
        have hfin_tri : ‖∑ n ∈ Finset.range (k + 1), tildeHalfWaveOp part (k + 1) (a_sm n k) x‖ₑ ≤
            ∑ n ∈ Finset.range (k + 1), ‖tildeHalfWaveOp part (k + 1) (a_sm n k) x‖ₑ := by
          induction (Finset.range (k + 1)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact (eNorm_add_le _ _).trans (add_le_add le_rfl ih)
        refine hfin_tri.trans ?_
        rw [tsum_eq_iSup_sum]
        exact le_iSup (fun t : Finset ℕ => ∑ n ∈ t, ‖tildeHalfWaveOp part (k + 1) (a_sm n k) x‖ₑ) (Finset.range (k + 1))
      calc ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_sm_tot k))
          ≤ ∑' n : ℕ, ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_sm n k)) :=
            ellpLpNorm_tsum_nat_le hp1.le hw0 (fun k => hfin_op_sm j k (s_sm_tot k))
              (fun n k => hfin_op_sm j k (s_sm n k)) hpt
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (C1_base * r_sm ^ n * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) :=
            tsum_le_tsum hcase1_n
        _ = (∑' n : ℕ, ENNReal.ofReal (r_sm ^ n)) *
              (ENNReal.ofReal (C1_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun n => ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
        _ = ENNReal.ofReal (C1_tot * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
            have hgeom : ∑' n : ℕ, ENNReal.ofReal (r_sm ^ n) = ENNReal.ofReal (1 / (1 - r_sm)) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
                (summable_geometric_of_lt_one (by positivity) hr_sm_lt1),
                tsum_geometric_of_lt_one (by positivity) hr_sm_lt1, one_div]
            rw [hgeom, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hC1t]
            congr 2; ring
    -- **Case 2: Large cubes (`W.1.1 ≤ 0`)**
    have hcase2 : ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_lg k)) ≤
        ENNReal.ofReal (C2_tot * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
      have hk_lg : ∀ k : ℕ,
          (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (r_lg ^ k) * (ENNReal.ofReal (C2_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) ^ p := by
        intro k
        obtain ⟨hsm_ak, hbd_ak, hlin_ak⟩ := hfin_props j k (s_lg k)
        let μ_lg : ℝ≥0∞ := ∑ W ∈ s_lg k, μ (stCube d W.1.1 W.1.2)
        let E_lg : ℝ≥0∞ := ∑ W ∈ s_lg k, ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ
        have hμ_le : μ_lg ≤ 2 * μ (O j) := by
          refine (le_trans ?_ (h𝒲_vol j))
          rw [tsum_eq_iSup_sum]
          exact le_iSup (fun t : Finset (𝒲 j) => ∑ W ∈ t, μ (stCube d W.1.1 W.1.2)) (s_lg k)
        have hE_le : E_lg ≤ ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j) := by
          refine (le_trans ?_ (henergy j))
          calc E_lg ≤ ∑ W ∈ s_lg k, ∑' k' : ℕ, ∫⁻ z : Space d × ℝ, ‖pieceW j k' W z‖ₑ ^ (2 : ℝ) ∂μ :=
                Finset.sum_le_sum fun W _ => ENNReal.le_tsum
                  (f := fun k' => ∫⁻ z : Space d × ℝ, ‖pieceW j k' W z‖ₑ ^ (2 : ℝ) ∂μ) k
            _ ≤ ∑' W : 𝒲 j, ∑' k' : ℕ, ∫⁻ z : Space d × ℝ, ‖pieceW j k' W z‖ₑ ^ (2 : ℝ) ∂μ := by
                rw [tsum_eq_iSup_sum]
                exact le_iSup (fun t : Finset (𝒲 j) =>
                  ∑ W ∈ t, ∑' k' : ℕ, ∫⁻ z : Space d × ℝ, ‖pieceW j k' W z‖ₑ ^ (2 : ℝ) ∂μ) (s_lg k)
        have hL1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) 1 volume ≤
            ENNReal.ofReal C_lg * (μ_lg ^ (1 / 2 : ℝ) * E_lg ^ (1 / 2 : ℝ)) := by
          have h1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) 1 volume ≤
              ∑ W ∈ s_lg k, eLpNorm (tildeHalfWaveOp part (k + 1) (pieceW j k W)) 1 volume := by
            rw [show tildeHalfWaveOp part (k + 1) (a_lg k) =
                fun x => ∑ W ∈ s_lg k, tildeHalfWaveOp part (k + 1) (pieceW j k W) x from funext hlin_ak]
            exact heLp1_sum (s_lg k) (fun W : 𝒲 j => tildeHalfWaveOp part (k + 1) (pieceW j k W))
              (fun W _ => by
                have hgk_int : Integrable (stPiece part (k + 1) g) μ :=
                  ⟨(stronglyMeasurable_stPiece part (k + 1) hg_sm).aestronglyMeasurable, hgk_L1 k⟩
                exact (tildeHalfWaveOp_eq_prod_integral part (k + 1) (hgk_int.indicator (hSW_m j k W))
                  (fun y t h => (hpieceW_supp j k W (y, t) (by exact h)).2)).2)
          obtain ⟨Mk, _, hMk⟩ := hgk_bd k
          have hterm_W : ∀ W ∈ s_lg k,
              eLpNorm (tildeHalfWaveOp part (k + 1) (pieceW j k W)) 1 volume ≤
              ENNReal.ofReal C_lg * ((μ (stCube d W.1.1 W.1.2)) ^ (1 / 2 : ℝ) *
                (∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
            intro W hWs
            have hW0 : W.1.1 ≤ 0 := (Finset.mem_filter.mp hWs).2
            have hbdW : ∃ M : ℝ, ∀ z, ‖pieceW j k W z‖ ≤ M :=
              ⟨Mk, fun z => by
                by_cases hz : z ∈ S_W j k W
                · dsimp only [pieceW]; rw [Set.indicator_of_mem hz]; exact hMk z
                · dsimp only [pieceW]; rw [Set.indicator_of_notMem hz, norm_zero]
                  exact (norm_nonneg _).trans (hMk z)⟩
            have hL1W := hL1_lg (k + 1) W.1.1 W.1.2 (pieceW j k W) (by omega) hW0
              (hpieceW_sm j k W) hbdW (hpieceW_supp j k W)
            have hL2W : eLpNorm (pieceW j k W) 2 μ =
                (∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hpieceW_sm j k W).aestronglyMeasurable]
              simp only [ENNReal.toReal_ofNat]
            rwa [hL2W, mul_assoc] at hL1W
          refine h1.trans ((Finset.sum_le_sum hterm_W).trans ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl (ennreal_finset_sum_rpow_mul_le Real.HolderConjugate.two_two (s_lg k)
            (fun W => μ (stCube d W.1.1 W.1.2))
            (fun W => ∫⁻ z : Space d × ℝ, ‖pieceW j k W z‖ₑ ^ (2 : ℝ) ∂μ))
        have hLp1 : eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p₁) volume ≤
            ENNReal.ofReal (C_sing * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁)) *
              (μ_lg ^ (1 / p₁ - 1 / 2) * E_lg ^ (1 / 2 : ℝ)) :=
          (hsingle (k + 1) (by omega) (a_lg k) hsm_ak hbd_ak).trans
            (mul_le_mul' le_rfl (hfin_Lp1 j k (s_lg k)))
        have hinterp := eLpNorm_interp_one_p1 hp1 hpp1 (hfin_op_sm j k (s_lg k))
        have hbase : ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α))) *
              (ENNReal.ofReal (C2_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) := by
          have h1 : ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C_lg ^ θ * C_sing ^ (1 - θ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α))) *
                (μ_lg ^ (1 / p - 1 / 2) * E_lg ^ (1 / 2 : ℝ)) := by
            have h0 : ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (w k) *
                  ((ENNReal.ofReal C_lg * (μ_lg ^ (1 / 2 : ℝ) * E_lg ^ (1 / 2 : ℝ))) ^ θ *
                  (ENNReal.ofReal (C_sing * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁)) *
                    (μ_lg ^ (1 / p₁ - 1 / 2) * E_lg ^ (1 / 2 : ℝ))) ^ (1 - θ)) :=
              mul_le_mul' le_rfl (hinterp.trans (mul_le_mul'
                (ENNReal.rpow_le_rpow hL1 hθ_pos.le) (ENNReal.rpow_le_rpow hLp1 h1mθ_pos.le)))
            refine h0.trans (le_of_eq ?_)
            rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ h1mθ_pos.le, ENNReal.mul_rpow_of_nonneg _ _ h1mθ_pos.le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            have hrearr : ∀ a b c u1 u2 v1 v2 : ℝ≥0∞,
                a * ((b * (u1 * v1)) * (c * (u2 * v2))) = (a * b * c) * ((u1 * u2) * (v1 * v2)) := by intros; ring
            rw [hrearr]
            congr 1
            · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ_pos.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) h1mθ_pos.le,
                ← ENNReal.ofReal_mul (hw0 k), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp only [w, α]
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
              have h2pow : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q)) *
                  (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ)) =
                  (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (θ * (((d : ℝ) - 1) / 2)))) := by
                rw [← Real.rpow_add (by norm_num)]
                congr 1
                have := congrArg (fun t => ((k + 1 : ℕ) : ℝ) * t) hexp_lg
                linarith
              calc (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q)) * C_lg ^ θ *
                    (C_sing ^ (1 - θ) * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ)))
                  = C_lg ^ θ * C_sing ^ (1 - θ) *
                      ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q)) *
                        (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q₁ * (1 - θ))) := by ring
                _ = C_lg ^ θ * C_sing ^ (1 - θ) *
                      (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (θ * (((d : ℝ) - 1) / 2)))) := by rw [h2pow]
            · congr 1
              · rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by
                  have : 0 < 1 / p₁ - 1 / 2 := by
                    have : 1 / 2 < 1 / p₁ := one_div_lt_one_div_of_lt hp1_0 hp1_2; linarith
                  positivity)]
                congr 1; linarith [hexp_vol]
              · rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
                congr 1; ring
          have h2 : μ_lg ^ (1 / p - 1 / 2) * E_lg ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1 / 2) * (4 * (2 : ℝ) ^ j)) * (μ (O j)) ^ (1 / p) := by
            have h1p2 : 0 ≤ 1 / p - 1 / 2 := by
              have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2; linarith
            calc μ_lg ^ (1 / p - 1 / 2) * E_lg ^ (1 / 2 : ℝ)
                ≤ (2 * μ (O j)) ^ (1 / p - 1 / 2) * (ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2) * μ (O j)) ^ (1 / 2 : ℝ) :=
                  mul_le_mul' (ENNReal.rpow_le_rpow hμ_le h1p2) (ENNReal.rpow_le_rpow hE_le (by norm_num))
              _ = ((2 : ℝ≥0∞) ^ (1 / p - 1 / 2) * (ENNReal.ofReal (16 * ((2 : ℝ) ^ j) ^ 2)) ^ (1 / 2 : ℝ)) *
                    ((μ (O j)) ^ (1 / p - 1 / 2) * (μ (O j)) ^ (1 / 2 : ℝ)) := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ h1p2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring
              _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1 / 2) * (4 * (2 : ℝ) ^ j)) * (μ (O j)) ^ (1 / p) := by
                  congr 1
                  · have h2e : (2 : ℝ≥0∞) ^ (1 / p - 1 / 2) = ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1 / 2)) := by
                      rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) h1p2]
                    rw [h2e, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
                      ← ENNReal.ofReal_mul (by positivity)]
                    congr 2
                    rw [show (16 * ((2 : ℝ) ^ j) ^ 2 : ℝ) = (4 * (2 : ℝ) ^ j) ^ 2 by ring,
                      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
                  · rw [← ENNReal.rpow_add_of_nonneg _ _ h1p2 (by norm_num)]
                    congr 1; ring
          refine h1.trans ((mul_le_mul' le_rfl h2).trans (le_of_eq ?_))
          simp only [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hC2b]; ring
        refine (ENNReal.rpow_le_rpow hbase hp0.le).trans ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [← Real.rpow_mul (by norm_num)]
        have hle_exp : -(((k + 1 : ℕ) : ℝ) * α) * p ≤ (k : ℝ) * (-(p * α)) := by
          push_cast; nlinarith
        calc (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α) * p)
            ≤ (2 : ℝ) ^ ((k : ℝ) * (-(p * α))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
          _ = r_lg ^ k := by
              dsimp only [r_lg]; rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      unfold ellpLpNorm
      have hsum_lg : ∑' k : ℕ, (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p) volume) ^ p ≤
          ENNReal.ofReal (1 / (1 - r_lg)) * (ENNReal.ofReal (C2_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) ^ p := by
        calc ∑' k : ℕ, (ENNReal.ofReal (w k) * eLpNorm (tildeHalfWaveOp part (k + 1) (a_lg k)) (ENNReal.ofReal p) volume) ^ p
            ≤ ∑' k : ℕ, ENNReal.ofReal (r_lg ^ k) * (ENNReal.ofReal (C2_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) ^ p :=
              tsum_le_tsum hk_lg
          _ = (∑' k : ℕ, ENNReal.ofReal (r_lg ^ k)) *
                (ENNReal.ofReal (C2_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) ^ p := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal (1 / (1 - r_lg)) *
                (ENNReal.ofReal (C2_base * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p)) ^ p := by
              congr 1
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
                (summable_geometric_of_lt_one (by positivity) hr_lg_lt1),
                tsum_geometric_of_lt_one (by positivity) hr_lg_lt1, one_div]
      refine (ENNReal.rpow_le_rpow hsum_lg (one_div_pos.mpr hp0).le).trans (le_of_eq ?_)
      have h1rlg : 0 ≤ 1 / (1 - r_lg) := div_nonneg zero_le_one (sub_nonneg.mpr hr_lg_lt1.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg h1rlg (one_div_pos.mpr hp0).le,
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1rlg _), hC2t]
      congr 2; ring
    -- Combine Case 1 and Case 2 via `ellpLpNorm_add_le`
    have hsplit : (fun k => tildeHalfWaveOp part (k + 1) (a_j j k)) =
        (fun k x => tildeHalfWaveOp part (k + 1) (a_sm_tot k) x + tildeHalfWaveOp part (k + 1) (a_lg k) x) := by
      funext k x
      rw [(hfin_props j k (Wfin j k)).2.2 x, (hfin_props j k (s_sm_tot k)).2.2 x,
        (hfin_props j k (s_lg k)).2.2 x, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext W; simp only [Finset.mem_union, s_sm_tot, s_lg, Finset.mem_filter]
        constructor
        · intro hW; by_cases h1 : 1 ≤ W.1.1
          · exact Or.inl ⟨hW, h1⟩
          · exact Or.inr ⟨hW, by omega⟩
        · rintro (⟨hW, _⟩ | ⟨hW, _⟩) <;> exact hW
      · rw [Finset.disjoint_left]
        intro W h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
    rw [hsplit]
    refine (ellpLpNorm_add_le hp1.le hw0 (fun k => hfin_op_sm j k (s_sm_tot k))
      (fun k => hfin_op_sm j k (s_lg k))).trans ?_
    refine (add_le_add hcase1 hcase2).trans (le_of_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  -- Pointwise bound: `‖dualWaveOp part (k + 1) g x‖ₑ ≤ ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ`
  have hgk_int : ∀ k : ℕ, Integrable (stPiece part (k + 1) g) μ := fun k =>
    ⟨(stronglyMeasurable_stPiece part (k + 1) hg_sm).aestronglyMeasurable, hgk_L1 k⟩
  have hdual_eq_st : ∀ k : ℕ, dualWaveOp part (k + 1) g = tildeHalfWaveOp part (k + 1) (stPiece part (k + 1) g) :=
    fun k => funext fun x => dualWaveOp_eq_tildeHalfWaveOp_stPiece part (by omega) hg_sm ⟨1, R, hR, hg_le1, hg_Rsupp⟩ x
  have hdual_sm : ∀ k : ℕ, StronglyMeasurable (dualWaveOp part (k + 1) g) := fun k => by
    rw [hdual_eq_st k]
    exact (tildeHalfWaveOp_eq_prod_integral part (k + 1) (hgk_int k)
      (fun y t h => by
        by_contra ht; exact h (stPiece_support_time part (by omega) (fun y' s' h' => (hg_Rsupp y' s' h').2) ht))).2
  have hpt_dual : ∀ (k : ℕ) (x : Space d),
      ‖dualWaveOp part (k + 1) g x‖ₑ ≤ ∑' j : ℤ, ‖tildeHalfWaveOp part (k + 1) (a_j j k) x‖ₑ := by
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
    have haj_eq_ind : ∀ j : ℤ, a_j j k = (S_j j).indicator (stPiece part (k + 1) g) := by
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
    -- `stPiece part (k + 1) g` vanishes a.e. outside `⋃ j : ℤ, S_j j`
    have hae_supp : ∀ᵐ z : Space d × ℝ ∂μ, z ∉ (⋃ j : ℤ, S_j j) → stPiece part (k + 1) g z = 0 := by
      -- For each `ν` with `stCubeAvgSq = 0`, `stPiece = 0` a.e. on `stCube ν`
      have hzero_cube : ∀ ν : STIdx d, stCubeAvgSq part (k + 1) g ν = 0 →
          ∀ᵐ z : Space d × ℝ ∂μ, z ∈ stCube d ((k + 1 : ℕ) : ℤ) ν → stPiece part (k + 1) g z = 0 := by
        intro ν h0
        unfold stCubeAvgSq at h0
        have hvol_ne0 : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ 0 := by
          rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hvol_netop : μ (stCube d ((k + 1 : ℕ) : ℤ) ν) ≠ ⊤ := by
          rw [show μ (stCube d _ ν) = _ from volume_stCube d _ ν]; exact ENNReal.ofReal_ne_top
        have hinv_ne0 : (μ (stCube d ((k + 1 : ℕ) : ℤ) ν))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvol_netop
        have hint0 : ∫⁻ w in stCube d ((k + 1 : ℕ) : ℤ) ν, ‖stPiece part (k + 1) g w‖ₑ ^ (2 : ℝ) ∂μ = 0 :=
          (mul_eq_zero.mp h0).resolve_left hinv_ne0
        have hae := (lintegral_eq_zero_iff ((stronglyMeasurable_stPiece part (k + 1) hg_sm).measurable.eNorm.pow_const 2)).mp hint0
        change ∀ᵐ z : Space d × ℝ ∂μ.restrict (stCube d ((k + 1 : ℕ) : ℤ) ν), ‖stPiece part (k + 1) g z‖ₑ ^ (2 : ℝ) = 0 at hae
        rw [ae_restrict_iff' (stCube_measurableSet d _ ν)] at hae
        refine hae.mono fun z hz hmem => ?_
        have h2 := hz hmem
        have hnorm0 : ‖stPiece part (k + 1) g z‖ₑ = 0 := by
          by_contra hne
          exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) (by norm_num)).ne' h2
        exact eNorm_eq_zero.mp hnorm0
      have hall : ∀ᵐ z : Space d × ℝ ∂μ, ∀ ν : STIdx d, stCubeAvgSq part (k + 1) g ν = 0 →
          z ∈ stCube d ((k + 1 : ℕ) : ℤ) ν → stPiece part (k + 1) g z = 0 :=
        ae_all_iff.mpr fun ν => by
          by_cases h0 : stCubeAvgSq part (k + 1) g ν = 0
          · exact (hzero_cube ν h0).mono fun z hz _ hmem => hz hmem
          · exact Filter.Eventually.of_forall fun z h' => absurd h' h0
      refine hall.mono fun z hz hnot => ?_
      let ν := stCubeIdx d ((k + 1 : ℕ) : ℤ) z
      by_cases hpos : 0 < stCubeAvgSq part (k + 1) g ν
      · exfalso; apply hnot
        let j₀ := assignJ k ν
        let W₀ := assignW k ν hpos
        have hW₀_le : W₀.1.1 ≤ ((k + 1 : ℕ) : ℤ) := (hassignW_spec k ν hpos).1
        have hW₀_fin : W₀ ∈ Wfin j₀ k := (Set.Finite.mem_toFinset _).mpr hW₀_le
        exact Set.mem_iUnion.mpr ⟨j₀, Set.mem_biUnion hW₀_fin ⟨hpos, rfl, rfl⟩⟩
      · exact hz ν (le_antisymm (not_lt.mp hpos) bot_le) (mem_stCube_self d _ z)
    let F : Space d × ℝ → ℂ := fun z => tildeWaveKernel part (k + 1) (x - z.1) z.2 * stPiece part (k + 1) g z
    obtain ⟨M_K, _, hMK⟩ := tildeWaveKernel_bounded part (k + 1)
    have hF_int : Integrable F μ := by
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
      exact ((hgk_int k).norm.const_mul M_K).mono'
        (hker_sm.aestronglyMeasurable.mul (hgk_int k).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK _ _) (norm_nonneg _))
    have hterm_eq : ∀ j : ℤ, ∫ z in S_j j, F z ∂μ = tildeHalfWaveOp part (k + 1) (a_j j k) x := by
      intro j
      rw [← integral_indicator (hSj_m j)]
      have haj_int : Integrable (a_j j k) μ := by rw [haj_eq_ind j]; exact (hgk_int k).indicator (hSj_m j)
      rw [(tildeHalfWaveOp_eq_prod_integral part (k + 1) haj_int
        (fun y t h => by
          rw [haj_eq_ind j] at h
          have hne : stPiece part (k + 1) g (y, t) ≠ 0 := by
            intro h0; exact h (by by_cases hm : (y, t) ∈ S_j j <;> simp [Set.indicator, hm, h0])
          by_contra ht; exact hne (stPiece_support_time part (by omega) (fun y' s' h' => (hg_Rsupp y' s' h').2) ht))).1 x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only [F]; rw [haj_eq_ind j]
      by_cases hm : z ∈ S_j j
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    have hF_eq : tildeHalfWaveOp part (k + 1) (stPiece part (k + 1) g) x =
        ∑' j : ℤ, tildeHalfWaveOp part (k + 1) (a_j j k) x := by
      rw [(tildeHalfWaveOp_eq_prod_integral part (k + 1) (hgk_int k)
        (fun y t h => by
          by_contra ht; exact h (stPiece_support_time part (by omega) (fun y' s' h' => (hg_Rsupp y' s' h').2) ht))).1 x]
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
  -- Final step: sum over `j : ℤ` and apply `hsq_lor` (`stSqFn_restricted_lorentz`)!
  calc ellpLpNorm w p (fun k => dualWaveOp part (k + 1) g)
      ≤ ∑' j : ℤ, ellpLpNorm w p (fun k => tildeHalfWaveOp part (k + 1) (a_j j k)) :=
        ellpLpNorm_tsum_int_le hp1.le hw0 hdual_sm (fun j k => hfin_op_sm j k (Wfin j k)) hpt_dual
    _ ≤ ∑' j : ℤ, ENNReal.ofReal ((C1_tot + C2_tot) * (2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) :=
        tsum_le_tsum hper_j
    _ = ENNReal.ofReal (C1_tot + C2_tot) *
          ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ j) * (μ (O j)) ^ (1 / p) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (C1_tot + C2_tot) * (ENNReal.ofReal C_sq * (μ E) ^ (1 / p)) :=
        mul_le_mul' le_rfl (hsq_lor g E hg_sm hE_m hE_lt hg_le1 hg_supp)
    _ = ENNReal.ofReal C_tot * (μ E) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hCtot]

/-! ### Milestone 5: Stein--Weiss real interpolation (`dualWaveOp_strong_Lp`) and duality (`high_freq_halfWave_bound`) -/

/-- Linearity & strong measurability of `dualWaveOp` on bounded compactly supported functions on `ℝ^d × [1, 2]`. -/
private lemma dualWaveOp_linear_and_sm {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ) (hk : 1 ≤ k) :
    (∀ (h : Space d × ℝ → ℂ), StronglyMeasurable h →
      (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖h z‖ ≤ M) ∧ (∀ y s, h (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2)) →
      StronglyMeasurable (dualWaveOp part k h)) ∧
    (∀ (h₁ h₂ : Space d × ℝ → ℂ), StronglyMeasurable h₁ → StronglyMeasurable h₂ →
      (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖h₁ z‖ ≤ M) ∧ (∀ y s, h₁ (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2)) →
      (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖h₂ z‖ ≤ M) ∧ (∀ y s, h₂ (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2)) →
      ∀ x : Space d, dualWaveOp part k (fun z => h₁ z + h₂ z) x = dualWaveOp part k h₁ x + dualWaveOp part k h₂ x) ∧
    (∀ (c : ℂ) (h : Space d × ℝ → ℂ) (x : Space d),
      dualWaveOp part k (fun z => c * h z) x = c * dualWaveOp part k h x) := by
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  let s : ℝ := (2 : ℝ) ^ (k : ℤ)
  have hs : 0 < s := by positivity
  -- Helper: integrability of `h(·, t)` and `ξ ↦ ePhase(...) * conj(η(2^{-k} ξ)) * ĥ(ξ, t) * ePhase(x·ξ)`
  have hFT_bd : ∀ (h : Space d × ℝ → ℂ) (M R : ℝ), 0 < R → StronglyMeasurable h →
      (∀ z, ‖h z‖ ≤ M) → (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R ∧ r ∈ Icc (1 : ℝ) 2) →
      ∀ (t : ℝ), Integrable (fun y : Space d => h (y, t)) volume ∧
        ∀ (ξ : Space d), ‖fourierTransform (fun y => h (y, t)) ξ‖ ≤
          max M 0 * (volume (Metric.closedBall (0 : Space d) R)).toReal := by
    intro h M R hR hh_sm hM hsupp t
    have hdom : Integrable (fun y : Space d =>
        (Metric.closedBall (0 : Space d) R).indicator (fun _ => max M 0) y) volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hint : Integrable (fun y : Space d => h (y, t)) volume :=
      hdom.mono' (hh_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          by_cases hy : ‖y‖ ≤ R
          · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]; exact (hM (y, t)).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
            have h0 : h (y, t) = 0 := by by_contra hne; exact hy (hsupp y t hne).1
            rw [h0, norm_zero])
    refine ⟨hint, fun ξ => ?_⟩
    unfold fourierTransform
    have h1 : ‖∫ y : Space d, h (y, t) * ePhase (-inner ℝ y ξ)‖ ≤
        ∫ y : Space d, (Metric.closedBall (0 : Space d) R).indicator (fun _ => max M 0) y := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom (Filter.Eventually.of_forall fun y => ?_))
      dsimp only; rw [norm_mul, norm_ePhase, mul_one]
      by_cases hy : ‖y‖ ≤ R
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]; exact (hM (y, t)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
        have h0 : h (y, t) = 0 := by by_contra hne; exact hy (hsupp y t hne).1
        rw [h0, norm_zero]
    refine h1.trans (le_of_eq ?_)
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  have hslice_int : ∀ (h : Space d × ℝ → ℂ) (M R : ℝ), 0 < R → StronglyMeasurable h →
      (∀ z, ‖h z‖ ≤ M) → (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R ∧ r ∈ Icc (1 : ℝ) 2) →
      ∀ (x : Space d) (t : ℝ),
        Integrable (fun ξ : Space d =>
          (ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
            fourierTransform (fun y => h (y, t)) ξ)) * ePhase (inner ℝ x ξ)) volume ∧
        ‖invFourierTransform (fun ξ : Space d =>
          ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
            fourierTransform (fun y => h (y, t)) ξ)) x‖ ≤
          Mη * (max M 0 * (volume (Metric.closedBall (0 : Space d) R)).toReal) *
            (volume (Metric.closedBall (0 : Space d) (2 * s))).toReal := by
    intro h M R hR hh_sm hM hsupp x t
    set B : ℝ := max M 0 * (volume (Metric.closedBall (0 : Space d) R)).toReal
    have hB0 : 0 ≤ B := by positivity
    have hdom : Integrable (fun ξ : Space d =>
        (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => Mη * B) ξ) volume :=
      (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hFT_sm : StronglyMeasurable fun ξ : Space d => fourierTransform (fun y => h (y, t)) ξ := by
      unfold fourierTransform
      have h1 : StronglyMeasurable fun p : Space d × Space d => h (p.2, t) :=
        hh_sm.comp_measurable (measurable_snd.prodMk measurable_const)
      have h2 : Continuous fun p : Space d × Space d => ePhase (-inner ℝ p.2 p.1) :=
        continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst)).neg
      exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
    have hsm : StronglyMeasurable fun ξ : Space d =>
        (ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
          fourierTransform (fun y => h (y, t)) ξ)) * ePhase (inner ℝ x ξ) :=
      (((continuous_ePhase.comp (continuous_const.mul continuous_norm).neg).stronglyMeasurable.mul
        ((Complex.continuous_conj.comp (part.smooth.continuous.comp (continuous_const_smul _))).stronglyMeasurable.mul
          hFT_sm))).mul (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))).stronglyMeasurable
    have hpt : ∀ ξ : Space d,
        ‖(ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
          fourierTransform (fun y => h (y, t)) ξ)) * ePhase (inner ℝ x ξ)‖ ≤
        (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => Mη * B) ξ := by
      intro ξ
      rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one, Complex.norm_conj]
      by_cases hξ : ‖ξ‖ ≤ 2 * s
      · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
        exact mul_le_mul (hMη _) ((hFT_bd h M R hR hh_sm hM hsupp t).2 ξ) (norm_nonneg _) hMη0
      · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
        have hgt : 2 ≤ ‖(2 : ℝ) ^ (-(k : ℤ)) • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
          exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp hξ)
        rw [eta_eq_zero_of_le_norm part hgt, norm_zero, zero_mul]
    refine ⟨hdom.mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall hpt), ?_⟩
    unfold invFourierTransform
    calc ‖∫ ξ : Space d, _‖
        ≤ ∫ ξ : Space d, (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => Mη * B) ξ :=
          (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom (Filter.Eventually.of_forall hpt))
      _ = Mη * B * (volume (Metric.closedBall (0 : Space d) (2 * s))).toReal := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  refine ⟨?_, ?_, ?_⟩
  · intro h hh_sm ⟨M, R, hR, hM, hsupp⟩
    unfold dualWaveOp invFourierTransform
    have hFT_sm : StronglyMeasurable fun q : (Space d × ℝ) × Space d => fourierTransform (fun y => h (y, q.1.2)) q.2 := by
      unfold fourierTransform
      have h1 : StronglyMeasurable fun w : ((Space d × ℝ) × Space d) × Space d => h (w.2, w.1.1.2) :=
        hh_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
      have h2 : Continuous fun w : ((Space d × ℝ) × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
        continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
      exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
    have hinner : StronglyMeasurable fun q : (Space d × ℝ) × Space d =>
        (ePhase (-(q.1.2 * ‖q.2‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • q.2)) *
          fourierTransform (fun y => h (y, q.1.2)) q.2)) * ePhase (inner ℝ q.1.1 q.2) :=
      (((continuous_ePhase.comp ((continuous_snd.comp continuous_fst).mul continuous_snd.norm).neg).stronglyMeasurable.mul
        ((Complex.continuous_conj.comp (part.smooth.continuous.comp ((continuous_const_smul _).comp continuous_snd))).stronglyMeasurable.mul
          hFT_sm)).mul
        (continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).stronglyMeasurable)
    exact hinner.integral_prod_right'.integral_prod_right'
  · intro h₁ h₂ hh₁ hh₂ ⟨M₁, R₁, hR₁, hM₁, hsupp₁⟩ ⟨M₂, R₂, hR₂, hM₂, hsupp₂⟩ x
    have hsm_t : ∀ (h : Space d × ℝ → ℂ), StronglyMeasurable h →
        StronglyMeasurable fun t : ℝ =>
          invFourierTransform (fun ξ => ePhase (-(t * ‖ξ‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) *
            fourierTransform (fun y => h (y, t)) ξ)) x := by
      intro h hh
      unfold invFourierTransform
      have hFT_sm : StronglyMeasurable fun q : ℝ × Space d => fourierTransform (fun y => h (y, q.1)) q.2 := by
        unfold fourierTransform
        have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => h (w.2, w.1.1) :=
          hh.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
        have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
          continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
        exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
      have hinner : StronglyMeasurable fun q : ℝ × Space d =>
          (ePhase (-(q.1 * ‖q.2‖)) * (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • q.2)) *
            fourierTransform (fun y => h (y, q.1)) q.2)) * ePhase (inner ℝ x q.2) :=
        (((continuous_ePhase.comp (continuous_fst.mul continuous_snd.norm).neg).stronglyMeasurable.mul
          ((Complex.continuous_conj.comp (part.smooth.continuous.comp ((continuous_const_smul _).comp continuous_snd))).stronglyMeasurable.mul
            hFT_sm)).mul
          (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_snd))).stronglyMeasurable)
      exact hinner.integral_prod_right'
    have hint1 : IntegrableOn (fun t : ℝ => invFourierTransform (fun ξ => ePhase (-(t * ‖ξ‖)) *
        (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) * fourierTransform (fun y => h₁ (y, t)) ξ)) x)
        (Icc (1 : ℝ) 2) volume :=
      (integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)).mono' (hsm_t h₁ hh₁).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => (hslice_int h₁ M₁ R₁ hR₁ hh₁ hM₁ hsupp₁ x t).2)
    have hint2 : IntegrableOn (fun t : ℝ => invFourierTransform (fun ξ => ePhase (-(t * ‖ξ‖)) *
        (starRingEnd ℂ (part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) * fourierTransform (fun y => h₂ (y, t)) ξ)) x)
        (Icc (1 : ℝ) 2) volume :=
      (integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)).mono' (hsm_t h₂ hh₂).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => (hslice_int h₂ M₂ R₂ hR₂ hh₂ hM₂ hsupp₂ x t).2)
    unfold dualWaveOp
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    unfold invFourierTransform
    rw [← integral_add (hslice_int h₁ M₁ R₁ hR₁ hh₁ hM₁ hsupp₁ x t).1
      (hslice_int h₂ M₂ R₂ hR₂ hh₂ hM₂ hsupp₂ x t).1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hft_add : fourierTransform (fun y => h₁ (y, t) + h₂ (y, t)) ξ =
        fourierTransform (fun y => h₁ (y, t)) ξ + fourierTransform (fun y => h₂ (y, t)) ξ := by
      unfold fourierTransform
      have hi1 : Integrable (fun y : Space d => h₁ (y, t) * ePhase (-inner ℝ y ξ)) volume :=
        ((hFT_bd h₁ M₁ R₁ hR₁ hh₁ hM₁ hsupp₁ t).1.norm).mono'
          (((hh₁.comp_measurable (measurable_id.prodMk measurable_const)).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).stronglyMeasurable).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by rw [norm_mul, norm_ePhase, mul_one])
      have hi2 : Integrable (fun y : Space d => h₂ (y, t) * ePhase (-inner ℝ y ξ)) volume :=
        ((hFT_bd h₂ M₂ R₂ hR₂ hh₂ hM₂ hsupp₂ t).1.norm).mono'
          (((hh₂.comp_measurable (measurable_id.prodMk measurable_const)).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).stronglyMeasurable).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by rw [norm_mul, norm_ePhase, mul_one])
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only; ring
    rw [hft_add]; ring
  · intro c h x
    unfold dualWaveOp invFourierTransform fourierTransform
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hft_smul : ∫ y : Space d, (c * h (y, t)) * ePhase (-inner ℝ y ξ) =
        c * ∫ y : Space d, h (y, t) * ePhase (-inner ℝ y ξ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only; ring
    rw [hft_smul]; ring

set_option maxHeartbeats 600000 in
/-- **Stein--Weiss + Marcinkiewicz real interpolation (`dualWaveOp_strong_Lp`)**:
For `1 < p < pCrit d` and any bounded compactly supported `g` on `ℝ^d × [1, 2]`,
`(∑_{k ≥ 1} (2^{-k s_+(p')} ‖T_k g‖_{L^p})^p)^{1/p} ≤ C_{p, d} ‖g‖_{L^p(ℝ^d × ℝ)}`. -/
private lemma dualWaveOp_strong_Lp (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (part : RadialDyadicPartition d) (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Space d × ℝ → ℂ),
      StronglyMeasurable g →
      (∃ M R : ℝ, 0 < R ∧ (∀ z, ‖g z‖ ≤ M) ∧
        (∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2)) →
      ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
          (fun k => dualWaveOp part (k + 1) g) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) (volume.prod volume) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  -- Choose endpoints `1 < p_a < p < p_b < pCrit d`
  let p_a : ℝ := (1 + p) / 2
  let p_b : ℝ := (p + pCrit d) / 2
  have hpa1 : 1 < p_a := by dsimp only [p_a]; linarith
  have hpap : p_a < p := by dsimp only [p_a]; linarith
  have hppb : p < p_b := by dsimp only [p_b]; linarith
  have hpbc : p_b < pCrit d := by dsimp only [p_b]; linarith
  have hpa0 : 0 < p_a := by linarith
  have hpb0 : 0 < p_b := by linarith
  have hpb1 : 1 < p_b := hp1.trans hppb
  have hpac : p_a < pCrit d := hpap.trans hpc
  obtain ⟨C_a, hCa_pos, hrest_a⟩ := prop_ls_restricted_strong d hd hCont part p_a hpa1 hpac
  obtain ⟨C_b, hCb_pos, hrest_b⟩ := prop_ls_restricted_strong d hd hCont part p_b hpb1 hpbc
  -- Universal Stein--Weiss measure `νS` and linear operator `TS` independent of `r ∈ {p_a, p, p_b}`!
  let νS : Measure (ℕ × Space d) :=
    (Measure.count.withDensity (fun k : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (d : ℝ)))))).prod volume
  let TS : (Space d × ℝ → ℂ) → ℕ × Space d → ℂ := fun h z =>
    (((2 : ℝ) ^ (((z.1 + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) * dualWaveOp part (z.1 + 1) h z.2
  -- Key identity: for EVERY `r > 1`, `eLpNorm (TS h) (ofReal r) νS = ellpLpNorm (2^{-(k+1) s_+(r')}) r (dualWaveOp h)`!
  have hSW_eq : ∀ (r : ℝ), 1 < r → ∀ (h : Space d × ℝ → ℂ),
      (∀ k : ℕ, StronglyMeasurable (dualWaveOp part (k + 1) h)) →
      eLpNorm (TS h) (ENNReal.ofReal r) νS =
        ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent r)))) r
          (fun k => dualWaveOp part (k + 1) h) := by
    intro r hr1 h hh_sm
    have hr0 : 0 < r := by linarith
    have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
    have hT_sm : StronglyMeasurable (TS h) :=
      stronglyMeasurable_nat_prod (f := fun k x => (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
        dualWaveOp part (k + 1) h x) fun k => stronglyMeasurable_const.mul (hh_sm k)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hT_sm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le, lintegral_prod _ (hT_sm.measurable.eNorm.pow_const r).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
        (measurable_of_countable _),
      lintegral_count]
    unfold ellpLpNorm
    congr 1; refine tsum_congr fun k => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top (hh_sm k).aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    have hinner : ∫⁻ x : Space d, ‖TS h (k, x)‖ₑ ^ r =
        (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)))) ^ r *
          ∫⁻ x : Space d, ‖dualWaveOp part (k + 1) h x‖ₑ ^ r := by
      rw [← lintegral_const_mul _ ((hh_sm k).measurable.eNorm.pow_const r)]
      refine lintegral_congr fun x => ?_
      dsimp only [TS]
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ← ofReal_norm ((((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ)),
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [Pi.mul_apply]
    rw [hinner, ← mul_assoc]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    unfold sPlus Real.conjExponent
    have hr_sub : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hr0.ne', hr_sub]; ring
  -- Helper reindexing lemmas for `ℤ` ↔ `ℕ`
  have hsum_lt : ∀ (ℓ : ℤ) (a : ℤ → ℝ≥0∞),
      (∑' m : ℤ, if m < ℓ then a m else 0) = ∑' n : ℕ, a (ℓ - 1 - (n : ℤ)) := by
    intro ℓ a
    let e : ℕ ≃ {m : ℤ // m < ℓ} :=
      { toFun := fun n => ⟨ℓ - 1 - (n : ℤ), by omega⟩
        invFun := fun m => (ℓ - 1 - m.1).toNat
        left_inv := fun n => by dsimp only; omega
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (by dsimp only; omega) }
    have hsub : (∑' m : ℤ, if m < ℓ then a m else 0) = ∑' m : {m : ℤ // m < ℓ}, a m.1 := by
      rw [show (∑' m : {m : ℤ // m < ℓ}, a m.1) = ∑' m : ↑{m : ℤ | m < ℓ}, a m.1 from rfl,
        tsum_subtype {m : ℤ | m < ℓ} a]
      refine tsum_congr fun m => ?_
      simp [Set.indicator]
    rw [hsub, ← Equiv.tsum_eq e (fun m => a m.1)]; rfl
  have hsum_ge : ∀ (ℓ : ℤ) (a : ℤ → ℝ≥0∞),
      (∑' m : ℤ, if ℓ ≤ m then a m else 0) = ∑' n : ℕ, a (ℓ + (n : ℤ)) := by
    intro ℓ a
    let e : ℕ ≃ {m : ℤ // ℓ ≤ m} :=
      { toFun := fun n => ⟨ℓ + (n : ℤ), by omega⟩
        invFun := fun m => (m.1 - ℓ).toNat
        left_inv := fun n => by dsimp only; omega
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (by dsimp only; omega) }
    have hsub : (∑' m : ℤ, if ℓ ≤ m then a m else 0) = ∑' m : {m : ℤ // ℓ ≤ m}, a m.1 := by
      rw [show (∑' m : {m : ℤ // ℓ ≤ m}, a m.1) = ∑' m : ↑{m : ℤ | ℓ ≤ m}, a m.1 from rfl,
        tsum_subtype {m : ℤ | ℓ ≤ m} a]
      refine tsum_congr fun m => ?_
      simp [Set.indicator]
    rw [hsub, ← Equiv.tsum_eq e (fun m => a m.1)]; rfl
  -- Hölder / geometric series constants for the `g_hi` and `g_lo` branches
  let qa : ℝ := Real.conjExponent p_a
  let qb : ℝ := Real.conjExponent p_b
  have hconj_a : Real.HolderConjugate qa p_a :=
    (Real.holderConjugate_iff.mpr ⟨hpa1, by
      dsimp only [qa]; unfold Real.conjExponent
      have hsub : p_a - 1 ≠ 0 := (sub_pos.mpr hpa1).ne'
      field_simp [hpa0.ne', hsub]; ring⟩).symm
  have hconj_b : Real.HolderConjugate qb p_b :=
    (Real.holderConjugate_iff.mpr ⟨hpb1, by
      dsimp only [qb]; unfold Real.conjExponent
      have hsub : p_b - 1 ≠ 0 := (sub_pos.mpr hpb1).ne'
      field_simp [hpb0.ne', hsub]; ring⟩).symm
  let εa : ℝ := (p - p_a) / (2 * p_a)
  let εb : ℝ := (p_b - p) / (2 * p_b)
  have hεa_pos : 0 < εa := div_pos (by linarith) (by positivity)
  have hεb_pos : 0 < εb := div_pos (by linarith) (by positivity)
  let r_a1 : ℝ := (2 : ℝ) ^ (-(εa * qa))
  let r_a2 : ℝ := (2 : ℝ) ^ (-((p - p_a) / 2))
  let r_b1 : ℝ := (2 : ℝ) ^ (-(εb * qb))
  let r_b2 : ℝ := (2 : ℝ) ^ (-((p_b - p) / 2))
  have hra1_lt1 : r_a1 < 1 := by
    dsimp only [r_a1]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (mul_pos hεa_pos hconj_a.pos))
  have hra2_lt1 : r_a2 < 1 := by
    dsimp only [r_a2]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hrb1_lt1 : r_b1 < 1 := by
    dsimp only [r_b1]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (mul_pos hεb_pos hconj_b.pos))
  have hrb2_lt1 : r_b2 < 1 := by
    dsimp only [r_b2]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  set K_a : ℝ := (2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa) * (1 / (1 - r_a2)) with hKa
  set K_b : ℝ := (2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb) * (1 / (1 - r_b2)) with hKb
  set C_sw : ℝ := ((2 : ℝ) ^ (2 * p) * (K_a + K_b)) ^ (1 / p) with hCsw
  have hKa_pos : 0 < K_a := by
    dsimp only [K_a]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity))
      (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _)) (div_pos one_pos (by linarith))
  have hKb_pos : 0 < K_b := by
    dsimp only [K_b]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity))
      (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _)) (div_pos one_pos (by linarith))
  have hCsw_pos : 0 < C_sw := Real.rpow_pos_of_pos (mul_pos (by positivity) (by linarith)) _
  refine ⟨C_sw, hCsw_pos, fun g hg_sm ⟨M, R, hR, hM, hsupp⟩ => ?_⟩
  let μ : Measure (Space d × ℝ) := volume.prod volume
  let Kset : Set (Space d × ℝ) := Metric.closedBall (0 : Space d) R ×ˢ Icc (1 : ℝ) 2
  have hKset_m : MeasurableSet Kset := measurableSet_closedBall.prod measurableSet_Icc
  have hKset_lt : μ Kset < ⊤ := by
    rw [show μ Kset = volume (Metric.closedBall (0 : Space d) R) * volume (Icc (1 : ℝ) 2)
      from Measure.prod_prod _ _]
    exact ENNReal.mul_lt_top (isCompact_closedBall (0 : Space d) R).measure_lt_top (by rw [Real.volume_Icc]; norm_num)
  have hg_Ksupp : ∀ z, z ∉ Kset → g z = 0 := fun ⟨y, s⟩ hz => by
    by_contra hne; exact hz ⟨mem_closedBall_zero_iff.mpr (hsupp y s hne).1, (hsupp y s hne).2⟩
  -- Dyadic level sets `A ℓ = {2^{ℓ-1} < ‖g z‖ ≤ 2^ℓ}` and pieces `g_ℓ`
  let A : ℤ → Set (Space d × ℝ) := fun ℓ =>
    {z : Space d × ℝ | (2 : ℝ) ^ (ℓ - 1) < ‖g z‖ ∧ ‖g z‖ ≤ (2 : ℝ) ^ ℓ}
  have hA_m : ∀ ℓ : ℤ, MeasurableSet (A ℓ) := fun ℓ =>
    (measurableSet_lt measurable_const hg_sm.norm.measurable).inter
      (measurableSet_le hg_sm.norm.measurable measurable_const)
  have hA_sub : ∀ ℓ : ℤ, A ℓ ⊆ Kset := fun ℓ z hz => by
    by_contra hnot
    have h0 : g z = 0 := hg_Ksupp z hnot
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) := by positivity
    have hlt : (2 : ℝ) ^ (ℓ - 1) < ‖g z‖ := hz.1
    rw [h0, norm_zero] at hlt; linarith
  have hA_lt : ∀ ℓ : ℤ, μ (A ℓ) < ⊤ := fun ℓ => (measure_mono (hA_sub ℓ)).trans_lt hKset_lt
  have hA_disj : Pairwise (fun ℓ₁ ℓ₂ : ℤ => Disjoint (A ℓ₁) (A ℓ₂)) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro z h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ ℓ₁ ≤ (2 : ℝ) ^ (ℓ₂ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [h1.2, h2.1]
    · have hpow : (2 : ℝ) ^ ℓ₂ ≤ (2 : ℝ) ^ (ℓ₁ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [h2.2, h1.1]
  let g_piece : ℤ → Space d × ℝ → ℂ := fun ℓ => (A ℓ).indicator g
  -- Restricted strong bounds on each `g_piece ℓ` at `p_a` and `p_b`
  have hpiece_bd_a : ∀ ℓ : ℤ,
      eLpNorm (TS (g_piece ℓ)) (ENNReal.ofReal p_a) νS ≤
        ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) := by
    intro ℓ
    let hℓ : Space d × ℝ → ℂ := fun z => (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) * g_piece ℓ z
    have hhℓ_sm : StronglyMeasurable hℓ := stronglyMeasurable_const.mul (hg_sm.indicator (hA_m ℓ))
    have hhℓ_le1 : ∀ z, ‖hℓ z‖ ≤ 1 := fun z => by
      dsimp only [hℓ, g_piece]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      by_cases hz : z ∈ A ℓ
      · rw [Set.indicator_of_mem hz, zpow_neg]
        calc ((2 : ℝ) ^ ℓ)⁻¹ * ‖g z‖ ≤ ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ℓ :=
              mul_le_mul_of_nonneg_left hz.2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      · rw [Set.indicator_of_notMem hz, norm_zero, mul_zero]; norm_num
    have hhℓ_supp : ∀ z, z ∉ A ℓ → hℓ z = 0 := fun z hz => by
      dsimp only [hℓ, g_piece]; rw [Set.indicator_of_notMem hz, mul_zero]
    have hhℓ_R : ∃ R' : ℝ, 0 < R' ∧ ∀ y s, hℓ (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2 :=
      ⟨R, hR, fun y s hne => by
        have hmem : (y, s) ∈ A ℓ := by by_contra hnot; exact hne (hhℓ_supp (y, s) hnot)
        exact ⟨mem_closedBall_zero_iff.mp (hA_sub ℓ hmem).1, (hA_sub ℓ hmem).2⟩⟩
    have hT_eq : TS (g_piece ℓ) = fun z => (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * TS hℓ z := by
      funext ⟨k, x⟩; dsimp only [TS, hℓ]
      rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.2 (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) (g_piece ℓ) x]
      have h1 : (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, zpow_neg, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
      calc _ = (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ ℓ : ℝ) : ℂ) * (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) * dualWaveOp part (k + 1) (g_piece ℓ) x) := by
              rw [h1, one_mul]
        _ = _ := by ring
    rw [hT_eq]
    have hsm_hℓ : ∀ k, StronglyMeasurable (dualWaveOp part (k + 1) hℓ) := fun k =>
      (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 hℓ hhℓ_sm
        ⟨1, hhℓ_R.choose, hhℓ_R.choose_spec.1, hhℓ_le1, hhℓ_R.choose_spec.2⟩
    refine (eLpNorm_const_smul_le (c := (((2 : ℝ) ^ ℓ : ℝ) : ℂ))).trans ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hSW_eq p_a hpa1 hℓ hsm_hℓ]
    refine (mul_le_mul' le_rfl (hrest_a hℓ (A ℓ) hhℓ_sm (hA_m ℓ) (hA_lt ℓ) hhℓ_le1 hhℓ_supp hhℓ_R)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hpiece_bd_b : ∀ ℓ : ℤ,
      eLpNorm (TS (g_piece ℓ)) (ENNReal.ofReal p_b) νS ≤
        ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) := by
    intro ℓ
    let hℓ : Space d × ℝ → ℂ := fun z => (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) * g_piece ℓ z
    have hhℓ_sm : StronglyMeasurable hℓ := stronglyMeasurable_const.mul (hg_sm.indicator (hA_m ℓ))
    have hhℓ_le1 : ∀ z, ‖hℓ z‖ ≤ 1 := fun z => by
      dsimp only [hℓ, g_piece]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      by_cases hz : z ∈ A ℓ
      · rw [Set.indicator_of_mem hz, zpow_neg]
        calc ((2 : ℝ) ^ ℓ)⁻¹ * ‖g z‖ ≤ ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ℓ :=
              mul_le_mul_of_nonneg_left hz.2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      · rw [Set.indicator_of_notMem hz, norm_zero, mul_zero]; norm_num
    have hhℓ_supp : ∀ z, z ∉ A ℓ → hℓ z = 0 := fun z hz => by
      dsimp only [hℓ, g_piece]; rw [Set.indicator_of_notMem hz, mul_zero]
    have hhℓ_R : ∃ R' : ℝ, 0 < R' ∧ ∀ y s, hℓ (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2 :=
      ⟨R, hR, fun y s hne => by
        have hmem : (y, s) ∈ A ℓ := by by_contra hnot; exact hne (hhℓ_supp (y, s) hnot)
        exact ⟨mem_closedBall_zero_iff.mp (hA_sub ℓ hmem).1, (hA_sub ℓ hmem).2⟩⟩
    have hT_eq : TS (g_piece ℓ) = fun z => (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * TS hℓ z := by
      funext ⟨k, x⟩; dsimp only [TS, hℓ]
      rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.2 (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) (g_piece ℓ) x]
      have h1 : (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, zpow_neg, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
      calc _ = (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ ℓ : ℝ) : ℂ) * (((2 : ℝ) ^ (-ℓ) : ℝ) : ℂ) * dualWaveOp part (k + 1) (g_piece ℓ) x) := by
              rw [h1, one_mul]
        _ = _ := by ring
    rw [hT_eq]
    have hsm_hℓ : ∀ k, StronglyMeasurable (dualWaveOp part (k + 1) hℓ) := fun k =>
      (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 hℓ hhℓ_sm
        ⟨1, hhℓ_R.choose, hhℓ_R.choose_spec.1, hhℓ_le1, hhℓ_R.choose_spec.2⟩
    refine (eLpNorm_const_smul_le (c := (((2 : ℝ) ^ ℓ : ℝ) : ℂ))).trans ?_
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      hSW_eq p_b hpb1 hℓ hsm_hℓ]
    refine (mul_le_mul' le_rfl (hrest_b hℓ (A ℓ) hhℓ_sm (hA_m ℓ) (hA_lt ℓ) hhℓ_le1 hhℓ_supp hhℓ_R)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  -- Upper cutoff `L_hi : ℤ` so `‖g z‖ ≤ 2^{L_hi}` everywhere
  obtain ⟨N_hi, hN_hi⟩ := exists_nat_gt (max M 0 + 1)
  let L_hi : ℤ := (N_hi : ℤ)
  have hg_le_Lhi : ∀ z : Space d × ℝ, ‖g z‖ ≤ (2 : ℝ) ^ L_hi := fun z => by
    have h1 : (N_hi : ℝ) ≤ (2 : ℝ) ^ N_hi := by exact_mod_cast (Nat.lt_two_pow_self (n := N_hi)).le
    have h2 : (2 : ℝ) ^ L_hi = (2 : ℝ) ^ N_hi := zpow_natCast 2 N_hi
    rw [h2]; linarith [hM z, le_max_left M 0]
  -- Split `g = g_hi m + g_lo m` for each `m : ℤ`
  let g_hi : ℤ → Space d × ℝ → ℂ := fun m => {z : Space d × ℝ | (2 : ℝ) ^ m < ‖g z‖}.indicator g
  let g_lo : ℤ → Space d × ℝ → ℂ := fun m => {z : Space d × ℝ | ‖g z‖ ≤ (2 : ℝ) ^ m}.indicator g
  have hghi_sm : ∀ m, StronglyMeasurable (g_hi m) := fun m =>
    hg_sm.indicator (measurableSet_lt measurable_const hg_sm.norm.measurable)
  have hglo_sm : ∀ m, StronglyMeasurable (g_lo m) := fun m =>
    hg_sm.indicator (measurableSet_le hg_sm.norm.measurable measurable_const)
  have hT_split : ∀ (m : ℤ) (z : ℕ × Space d), TS g z = TS (g_hi m) z + TS (g_lo m) z := by
    intro m ⟨k, x⟩
    have hadd : g = fun w => g_hi m w + g_lo m w := by
      funext w; dsimp only [g_hi, g_lo]
      by_cases h : (2 : ℝ) ^ m < ‖g w‖
      · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (not_le.mpr h), add_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (not_lt.mp h), zero_add]
    have hbd_hi : ∃ M' R' : ℝ, 0 < R' ∧ (∀ w, ‖g_hi m w‖ ≤ M') ∧ (∀ y s, g_hi m (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
      ⟨max M 0, R, hR, fun w => by
          by_cases h : (2 : ℝ) ^ m < ‖g w‖
          · dsimp only [g_hi]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
          · dsimp only [g_hi]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _,
        fun y s hne => hsupp y s (fun h0 => hne (by dsimp only [g_hi]; by_cases h : (2 : ℝ) ^ m < ‖g (y, s)‖ <;> simp [Set.indicator, h, h0]))⟩
    have hbd_lo : ∃ M' R' : ℝ, 0 < R' ∧ (∀ w, ‖g_lo m w‖ ≤ M') ∧ (∀ y s, g_lo m (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
      ⟨max M 0, R, hR, fun w => by
          by_cases h : ‖g w‖ ≤ (2 : ℝ) ^ m
          · dsimp only [g_lo]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
          · dsimp only [g_lo]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _,
        fun y s hne => hsupp y s (fun h0 => hne (by dsimp only [g_lo]; by_cases h : ‖g (y, s)‖ ≤ (2 : ℝ) ^ m <;> simp [Set.indicator, h, h0]))⟩
    dsimp only [TS]
    conv_lhs => rw [hadd]
    rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.1 (g_hi m) (g_lo m) (hghi_sm m) (hglo_sm m) hbd_hi hbd_lo x]
    ring
  -- Helper: finite sum of `g_piece` over any `s : Finset ℤ` obeys `TS` linearity and `eLpNorm` triangle inequality
  have hT_finset_sum : ∀ (s : Finset ℤ) (z : ℕ × Space d),
      TS (fun w => ∑ ℓ ∈ s, g_piece ℓ w) z = ∑ ℓ ∈ s, TS (g_piece ℓ) z := by
    intro s ⟨k, x⟩
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      dsimp only [TS]; unfold dualWaveOp invFourierTransform fourierTransform; simp
    | cons a s' ha ih =>
      simp only [Finset.sum_cons]
      have hsm_a : StronglyMeasurable (g_piece a) := hg_sm.indicator (hA_m a)
      have hsm_s' : StronglyMeasurable fun w => ∑ ℓ ∈ s', g_piece ℓ w :=
        Finset.stronglyMeasurable_fun_sum s' fun ℓ _ => hg_sm.indicator (hA_m ℓ)
      have hbd_a : ∃ M' R' : ℝ, 0 < R' ∧ (∀ w, ‖g_piece a w‖ ≤ M') ∧ (∀ y s, g_piece a (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
        ⟨max M 0, R, hR, fun w => by
            by_cases h : w ∈ A a
            · dsimp only [g_piece]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
            · dsimp only [g_piece]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _,
          fun y s hne => by
            have hmem : (y, s) ∈ A a := by by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
            exact ⟨mem_closedBall_zero_iff.mp (hA_sub a hmem).1, (hA_sub a hmem).2⟩⟩
      have hbd_s' : ∃ M' R' : ℝ, 0 < R' ∧ (∀ w, ‖∑ ℓ ∈ s', g_piece ℓ w‖ ≤ M') ∧
          (∀ y s, (∑ ℓ ∈ s', g_piece ℓ (y, s)) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
        ⟨(s'.card : ℝ) * max M 0, R, hR, fun w => (norm_sum_le _ _).trans (by
            calc ∑ ℓ ∈ s', ‖g_piece ℓ w‖ ≤ ∑ _ℓ ∈ s', max M 0 := Finset.sum_le_sum fun ℓ _ => by
                  by_cases h : w ∈ A ℓ
                  · dsimp only [g_piece]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
                  · dsimp only [g_piece]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _
              _ = (s'.card : ℝ) * max M 0 := by simp),
          fun y s hne => by
            obtain ⟨ℓ, _, hℓne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            have hmem : (y, s) ∈ A ℓ := by by_contra hnot; exact hℓne (Set.indicator_of_notMem hnot _)
            exact ⟨mem_closedBall_zero_iff.mp (hA_sub ℓ hmem).1, (hA_sub ℓ hmem).2⟩⟩
      dsimp only [TS] at ih ⊢
      rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.1 (g_piece a) (fun w => ∑ ℓ ∈ s', g_piece ℓ w)
        hsm_a hsm_s' hbd_a hbd_s' x, mul_add, ih]
  have heLp_finset_sum : ∀ (r : ℝ), 1 ≤ r → ∀ (s : Finset ℤ),
      eLpNorm (fun z => ∑ ℓ ∈ s, TS (g_piece ℓ) z) (ENNReal.ofReal r) νS ≤
        ∑ ℓ ∈ s, eLpNorm (TS (g_piece ℓ)) (ENNReal.ofReal r) νS := by
    intro r hr s
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by rw [ENNReal.one_le_ofReal]; exact hr
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' ha ih =>
      simp_rw [Finset.sum_cons]
      exact (eLpNorm_add_le h1).trans (add_le_add le_rfl ih)
  -- `L^{p_a}` bound on `TS (g_hi m)`: finite sum over `ℓ ∈ Ioc m L_hi`!
  have hghi_bound : ∀ m : ℤ,
      eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS ≤
        ∑' ℓ : ℤ, if m < ℓ then ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) else 0 := by
    intro m
    have hde : g_hi m = fun w => ∑ ℓ ∈ Finset.Ioc m L_hi, g_piece ℓ w := by
      funext w
      by_cases hw : (2 : ℝ) ^ m < ‖g w‖
      · dsimp only [g_hi]; rw [Set.indicator_of_mem hw]
        have hpos : 0 < ‖g w‖ := lt_trans (by positivity) hw
        let ℓ₀ : ℤ := Int.ceil (Real.log ‖g w‖ / Real.log 2)
        have hmem : w ∈ A ℓ₀ := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlt : ((ℓ₀ - 1 : ℤ) : ℝ) < Real.log ‖g w‖ / Real.log 2 := by
            push_cast; linarith [Int.ceil_lt_add_one (Real.log ‖g w‖ / Real.log 2)]
          have hle : Real.log ‖g w‖ / Real.log 2 ≤ (ℓ₀ : ℝ) := Int.le_ceil _
          refine ⟨?_, ?_⟩
          · rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
            exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hlog2).mp hlt)
          · rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
            exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ hlog2).mp hle)
        have hℓ₀_in : ℓ₀ ∈ Finset.Ioc m L_hi := by
          rw [Finset.mem_Ioc]
          have h1 : m < ℓ₀ := by
            by_contra hle; push Not at hle
            have : (2 : ℝ) ^ ℓ₀ ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hle
            linarith [hmem.2]
          have h2 : ℓ₀ ≤ L_hi := by
            by_contra hgt; push Not at hgt
            have : (2 : ℝ) ^ L_hi ≤ (2 : ℝ) ^ (ℓ₀ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith [hmem.1, hg_le_Lhi w]
          exact ⟨h1, h2⟩
        rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne =>
          Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hne.symm) hmem) _)
          (fun h => absurd hℓ₀_in h)]
        exact (Set.indicator_of_mem hmem g).symm
      · dsimp only [g_hi]; rw [Set.indicator_of_notMem hw]; symm
        refine Finset.sum_eq_zero fun ℓ hℓ => Set.indicator_of_notMem (fun hmem => ?_) _
        have hmℓ : m < ℓ := (Finset.mem_Ioc.mp hℓ).1
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (ℓ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        exact hw (lt_of_le_of_lt hpow hmem.1)
    rw [hde, show TS (fun w => ∑ ℓ ∈ Finset.Ioc m L_hi, g_piece ℓ w) = fun z => ∑ ℓ ∈ Finset.Ioc m L_hi, TS (g_piece ℓ) z
      from funext (hT_finset_sum _)]
    refine (heLp_finset_sum p_a hpa1.le _).trans ((Finset.sum_le_sum fun ℓ _ => hpiece_bd_a ℓ).trans ?_)
    have hrew : ∑ ℓ ∈ Finset.Ioc m L_hi, ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) =
        ∑ ℓ ∈ Finset.Ioc m L_hi, if m < ℓ then ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) else 0 :=
      Finset.sum_congr rfl fun ℓ hℓ => (if_pos (Finset.mem_Ioc.mp hℓ).1).symm
    rw [hrew, tsum_eq_iSup_sum]
    exact le_iSup (fun t : Finset ℤ => ∑ ℓ ∈ t, if m < ℓ then ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) else 0) _
  -- `L^{p_b}` bound on `TS (g_lo m)`: truncate at `m - N` and send `N → ∞` via `le_of_forall_pos_le_add`!
  have hglo_bound : ∀ m : ℤ,
      eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS ≤
        ∑' ℓ : ℤ, if ℓ ≤ m then ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) else 0 := by
    intro m
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let B_rem : ℝ := C_b * (2 : ℝ) ^ m * ((μ Kset) ^ (1 / p_b)).toReal + 1
    have hB_pos : 0 < B_rem := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (B_rem / (ε : ℝ))
    let m_lo : ℤ := m - (N : ℤ)
    let rem : Space d × ℝ → ℂ := {z : Space d × ℝ | ‖g z‖ ≤ (2 : ℝ) ^ m_lo}.indicator g
    have hrem_sm : StronglyMeasurable rem := hg_sm.indicator (measurableSet_le hg_sm.norm.measurable measurable_const)
    have hde : g_lo m = fun w => (∑ ℓ ∈ Finset.Ioc m_lo m, g_piece ℓ w) + rem w := by
      funext w
      by_cases h1 : ‖g w‖ ≤ (2 : ℝ) ^ m_lo
      · have h2 : ‖g w‖ ≤ (2 : ℝ) ^ m := h1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
        dsimp only [g_lo, rem]; rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
        have hsum0 : ∑ ℓ ∈ Finset.Ioc m_lo m, g_piece ℓ w = 0 :=
          Finset.sum_eq_zero fun ℓ hℓ => Set.indicator_of_notMem (fun hmem => by
            have hpow : (2 : ℝ) ^ m_lo ≤ (2 : ℝ) ^ (ℓ - 1) := zpow_le_zpow_right₀ (by norm_num) (by
              have := (Finset.mem_Ioc.mp hℓ).1; omega)
            linarith [hmem.1]) _
        rw [hsum0, zero_add]
      · by_cases h2 : ‖g w‖ ≤ (2 : ℝ) ^ m
        · dsimp only [g_lo, rem]; rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, add_zero]
          have hgt : (2 : ℝ) ^ m_lo < ‖g w‖ := not_le.mp h1
          have hpos : 0 < ‖g w‖ := lt_trans (by positivity) hgt
          let ℓ₀ : ℤ := Int.ceil (Real.log ‖g w‖ / Real.log 2)
          have hmem : w ∈ A ℓ₀ := by
            have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hlt : ((ℓ₀ - 1 : ℤ) : ℝ) < Real.log ‖g w‖ / Real.log 2 := by
              push_cast; linarith [Int.ceil_lt_add_one (Real.log ‖g w‖ / Real.log 2)]
            have hle : Real.log ‖g w‖ / Real.log 2 ≤ (ℓ₀ : ℝ) := Int.le_ceil _
            refine ⟨?_, ?_⟩
            · rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
              exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hlog2).mp hlt)
            · rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
              exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ hlog2).mp hle)
          have hℓ₀_in : ℓ₀ ∈ Finset.Ioc m_lo m := by
            rw [Finset.mem_Ioc]
            refine ⟨?_, ?_⟩
            · by_contra hle; push Not at hle
              have : (2 : ℝ) ^ ℓ₀ ≤ (2 : ℝ) ^ m_lo := zpow_le_zpow_right₀ (by norm_num) hle
              linarith [hmem.2]
            · by_contra hgt'; push Not at hgt'
              have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (ℓ₀ - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
              linarith [hmem.1]
          rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hne =>
            Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hne.symm) hmem) _)
            (fun h => absurd hℓ₀_in h)]
          exact (Set.indicator_of_mem hmem g).symm
        · dsimp only [g_lo, rem]; rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h1, add_zero]
          symm; refine Finset.sum_eq_zero fun ℓ hℓ => Set.indicator_of_notMem (fun hmem => by
            have hpow : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) (Finset.mem_Ioc.mp hℓ).2
            exact h2 (hmem.2.trans hpow)) _
    have hrem_bd : eLpNorm (TS rem) (ENNReal.ofReal p_b) νS ≤ (ε : ℝ≥0∞) := by
      let hrem : Space d × ℝ → ℂ := fun z => (((2 : ℝ) ^ (-m_lo) : ℝ) : ℂ) * rem z
      have hhrem_sm : StronglyMeasurable hrem := stronglyMeasurable_const.mul hrem_sm
      have hhrem_le1 : ∀ z, ‖hrem z‖ ≤ 1 := fun z => by
        dsimp only [hrem, rem]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        by_cases hz : ‖g z‖ ≤ (2 : ℝ) ^ m_lo
        · rw [Set.indicator_of_mem hz, zpow_neg]
          calc ((2 : ℝ) ^ m_lo)⁻¹ * ‖g z‖ ≤ ((2 : ℝ) ^ m_lo)⁻¹ * (2 : ℝ) ^ m_lo :=
                mul_le_mul_of_nonneg_left hz (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)
        · rw [Set.indicator_of_notMem hz, norm_zero, mul_zero]; norm_num
      have hhrem_supp : ∀ z, z ∉ Kset → hrem z = 0 := fun z hz => by
        dsimp only [hrem, rem]
        have h0 : g z = 0 := hg_Ksupp z hz
        by_cases h : ‖g z‖ ≤ (2 : ℝ) ^ m_lo <;> simp [Set.indicator, h, h0]
      have hhrem_R : ∃ R' : ℝ, 0 < R' ∧ ∀ y s, hrem (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2 :=
        ⟨R, hR, fun y s hne => by
          have hmem : (y, s) ∈ Kset := by by_contra hnot; exact hne (hhrem_supp (y, s) hnot)
          exact ⟨mem_closedBall_zero_iff.mp hmem.1, hmem.2⟩⟩
      have hT_eq : TS rem = fun z => (((2 : ℝ) ^ m_lo : ℝ) : ℂ) * TS hrem z := by
        funext ⟨k, x⟩; dsimp only [TS, hrem]
        rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.2 (((2 : ℝ) ^ (-m_lo) : ℝ) : ℂ) rem x]
        have h1 : (((2 : ℝ) ^ m_lo : ℝ) : ℂ) * (((2 : ℝ) ^ (-m_lo) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, zpow_neg, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
        calc _ = (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
              ((((2 : ℝ) ^ m_lo : ℝ) : ℂ) * (((2 : ℝ) ^ (-m_lo) : ℝ) : ℂ) * dualWaveOp part (k + 1) rem x) := by
                rw [h1, one_mul]
          _ = _ := by ring
      rw [hT_eq]
      have hsm_hr : ∀ k, StronglyMeasurable (dualWaveOp part (k + 1) hrem) := fun k =>
        (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 hrem hhrem_sm
          ⟨1, hhrem_R.choose, hhrem_R.choose_spec.1, hhrem_le1, hhrem_R.choose_spec.2⟩
      have hK_lt_rpow : (μ Kset) ^ (1 / p_b) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hpb0).le hKset_lt.ne).ne
      refine (eLpNorm_const_smul_le (c := (((2 : ℝ) ^ m_lo : ℝ) : ℂ))).trans ?_
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), hSW_eq p_b hpb1 hrem hsm_hr]
      refine (mul_le_mul' le_rfl (hrest_b hrem Kset hhrem_sm hKset_m hKset_lt hhrem_le1 hhrem_supp hhrem_R)).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hK_lt_rpow,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2mlo : (2 : ℝ) ^ m_lo = (2 : ℝ) ^ m / (2 : ℝ) ^ N := by
        dsimp only [m_lo]; rw [zpow_sub₀ (by norm_num), zpow_natCast]
      rw [h2mlo]
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have hdiv : B_rem / (2 : ℝ) ^ N ≤ (ε : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε_pos).mp hN
        nlinarith
      calc (2 : ℝ) ^ m / (2 : ℝ) ^ N * C_b * ((μ Kset) ^ (1 / p_b)).toReal
          = (C_b * (2 : ℝ) ^ m * ((μ Kset) ^ (1 / p_b)).toReal) / (2 : ℝ) ^ N := by ring
        _ ≤ B_rem / (2 : ℝ) ^ N := div_le_div_of_nonneg_right (by dsimp only [B_rem]; linarith) (by positivity)
        _ ≤ (ε : ℝ) := hdiv
    have hT_de : TS (g_lo m) = (fun z => ∑ ℓ ∈ Finset.Ioc m_lo m, TS (g_piece ℓ) z) + TS rem := by
      funext ⟨k, x⟩
      have hsm_s : StronglyMeasurable fun w => ∑ ℓ ∈ Finset.Ioc m_lo m, g_piece ℓ w :=
        Finset.stronglyMeasurable_fun_sum _ fun ℓ _ => hg_sm.indicator (hA_m ℓ)
      have hbd_s : ∃ M' R' : ℝ, 0 < R' ∧ (∀ w, ‖∑ ℓ ∈ Finset.Ioc m_lo m, g_piece ℓ w‖ ≤ M') ∧
          (∀ y s, (∑ ℓ ∈ Finset.Ioc m_lo m, g_piece ℓ (y, s)) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
        ⟨((Finset.Ioc m_lo m).card : ℝ) * max M 0, R, hR, fun w => (norm_sum_le _ _).trans (by
            calc ∑ ℓ ∈ Finset.Ioc m_lo m, ‖g_piece ℓ w‖ ≤ ∑ _ℓ ∈ Finset.Ioc m_lo m, max M 0 :=
                  Finset.sum_le_sum fun ℓ _ => by
                    by_cases h : w ∈ A ℓ
                    · dsimp only [g_piece]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
                    · dsimp only [g_piece]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _
              _ = _ := by simp),
          fun y s hne => by
            obtain ⟨ℓ, _, hℓne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            have hmem : (y, s) ∈ A ℓ := by by_contra hnot; exact hℓne (Set.indicator_of_notMem hnot _)
            exact ⟨mem_closedBall_zero_iff.mp (hA_sub ℓ hmem).1, (hA_sub ℓ hmem).2⟩⟩
      have hbd_rem : ∃ M' R' : ℝ, 0 < R' ∧ (∀ w, ‖rem w‖ ≤ M') ∧ (∀ y s, rem (y, s) ≠ 0 → ‖y‖ ≤ R' ∧ s ∈ Icc (1 : ℝ) 2) :=
        ⟨max M 0, R, hR, fun w => by
            by_cases h : ‖g w‖ ≤ (2 : ℝ) ^ m_lo
            · dsimp only [rem]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
            · dsimp only [rem]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _,
          fun y s hne => hsupp y s (fun h0 => hne (by dsimp only [rem]; by_cases h : ‖g (y, s)‖ ≤ (2 : ℝ) ^ m_lo <;> simp [Set.indicator, h, h0]))⟩
      dsimp only [Pi.add_apply]
      rw [← hT_finset_sum (Finset.Ioc m_lo m) (k, x)]
      dsimp only [TS]; conv_lhs => rw [hde]
      rw [(dualWaveOp_linear_and_sm part (k + 1) (by omega)).2.1 _ rem hsm_s hrem_sm hbd_s hbd_rem x]; ring
    rw [hT_de]
    have h1b : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p_b := by rw [ENNReal.one_le_ofReal]; exact hpb1.le
    refine (eLpNorm_add_le h1b).trans (add_le_add ?_ hrem_bd)
    refine (heLp_finset_sum p_b hpb1.le _).trans ((Finset.sum_le_sum fun ℓ _ => hpiece_bd_b ℓ).trans ?_)
    have hrew : ∑ ℓ ∈ Finset.Ioc m_lo m, ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) =
        ∑ ℓ ∈ Finset.Ioc m_lo m, if ℓ ≤ m then ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) else 0 :=
      Finset.sum_congr rfl fun ℓ hℓ => (if_pos (Finset.mem_Ioc.mp hℓ).2).symm
    rw [hrew, tsum_eq_iSup_sum]
    exact le_iSup (fun t : Finset ℤ => ∑ ℓ ∈ t, if ℓ ≤ m then ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) else 0) _
  -- Layer-cake + Markov + Hölder + Tonelli on `νS`!
  have hT_sm_g : StronglyMeasurable (TS g) :=
    stronglyMeasurable_nat_prod (f := fun k x => (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      dualWaveOp part (k + 1) g x) fun k => stronglyMeasurable_const.mul
        ((dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 g hg_sm ⟨M, R, hR, hM, hsupp⟩)
  have hT_sm_hi : ∀ m, StronglyMeasurable (TS (g_hi m)) := fun m =>
    stronglyMeasurable_nat_prod (f := fun k x => (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      dualWaveOp part (k + 1) (g_hi m) x) fun k => stronglyMeasurable_const.mul
        ((dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 (g_hi m) (hghi_sm m)
          ⟨max M 0, R, hR, fun w => by
              by_cases h : (2 : ℝ) ^ m < ‖g w‖
              · dsimp only [g_hi]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
              · dsimp only [g_hi]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _,
            fun y s hne => hsupp y s (fun h0 => hne (by dsimp only [g_hi]; by_cases h : (2 : ℝ) ^ m < ‖g (y, s)‖ <;> simp [Set.indicator, h, h0]))⟩)
  have hT_sm_lo : ∀ m, StronglyMeasurable (TS (g_lo m)) := fun m =>
    stronglyMeasurable_nat_prod (f := fun k x => (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2)) : ℝ) : ℂ) *
      dualWaveOp part (k + 1) (g_lo m) x) fun k => stronglyMeasurable_const.mul
        ((dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 (g_lo m) (hglo_sm m)
          ⟨max M 0, R, hR, fun w => by
              by_cases h : ‖g w‖ ≤ (2 : ℝ) ^ m
              · dsimp only [g_lo]; rw [Set.indicator_of_mem h]; exact (hM w).trans (le_max_left _ _)
              · dsimp only [g_lo]; rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _,
            fun y s hne => hsupp y s (fun h0 => hne (by dsimp only [g_lo]; by_cases h : ‖g (y, s)‖ ≤ (2 : ℝ) ^ m <;> simp [Set.indicator, h, h0]))⟩)
  -- Step 1: Layer cake for `∫⁻ z, ‖TS g z‖ₑ ^ p ∂νS`
  let D : ℤ → Set (ℕ × Space d) := fun m => {z | ENNReal.ofReal ((2 : ℝ) ^ m) < ‖TS g z‖ₑ}
  have hlayer : ∫⁻ z : ℕ × Space d, ‖TS g z‖ₑ ^ p ∂νS ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) * νS (D m) := by
    let B : ℤ → Set (ℕ × Space d) := fun m =>
      {z | ENNReal.ofReal ((2 : ℝ) ^ m) < ‖TS g z‖ₑ ∧ ‖TS g z‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1))}
    have hB_m : ∀ m, MeasurableSet (B m) := fun m =>
      (measurableSet_lt measurable_const hT_sm_g.measurable.eNorm).inter
        (measurableSet_le hT_sm_g.measurable.eNorm measurable_const)
    have hB_disj : Pairwise (fun m₁ m₂ : ℤ => Disjoint (B m₁) (B m₂)) := by
      intro m₁ m₂ hne; rw [Set.disjoint_left]; intro z h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ENNReal.ofReal ((2 : ℝ) ^ (m₁ + 1)) ≤ ENNReal.ofReal ((2 : ℝ) ^ m₂) :=
          ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))
        exact (h1.2.trans hle).not_gt h2.1
      · have hle : ENNReal.ofReal ((2 : ℝ) ^ (m₂ + 1)) ≤ ENNReal.ofReal ((2 : ℝ) ^ m₁) :=
          ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega))
        exact (h2.2.trans hle).not_gt h1.1
    have hcov : ∫⁻ z : ℕ × Space d, ‖TS g z‖ₑ ^ p ∂νS = ∫⁻ z in ⋃ m : ℤ, B m, ‖TS g z‖ₑ ^ p ∂νS := by
      rw [← lintegral_indicator (MeasurableSet.iUnion hB_m)]
      refine lintegral_congr fun z => ?_
      by_cases h0 : TS g z = 0
      · by_cases hm : z ∈ ⋃ m : ℤ, B m
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
      · have hpos : 0 < ‖TS g z‖ := norm_pos_iff.mpr h0
        let m₀ : ℤ := Int.ceil (Real.log ‖TS g z‖ / Real.log 2) - 1
        have hmem : z ∈ B m₀ := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlt : (m₀ : ℝ) < Real.log ‖TS g z‖ / Real.log 2 := by
            dsimp only [m₀]; push_cast; linarith [Int.ceil_lt_add_one (Real.log ‖TS g z‖ / Real.log 2)]
          have hle : Real.log ‖TS g z‖ / Real.log 2 ≤ ((m₀ + 1 : ℤ) : ℝ) := by
            dsimp only [m₀]; push_cast; linarith [Int.le_ceil (Real.log ‖TS g z‖ / Real.log 2)]
          refine ⟨?_, ?_⟩
          · rw [← ofReal_norm]; refine (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ?_
            rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
            exact Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hlog2).mp hlt)
          · rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
            rw [← Real.exp_log hpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
            exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (div_le_iff₀ hlog2).mp hle)
        rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨m₀, hmem⟩)]
    rw [hcov, lintegral_iUnion hB_m hB_disj, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m => ?_
    calc ∫⁻ z in B m, ‖TS g z‖ₑ ^ p ∂νS
        ≤ ∫⁻ _z in B m, ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ p) ∂νS :=
          setLIntegral_mono' (hB_m m) fun z hz => by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
            exact ENNReal.rpow_le_rpow hz.2 hp0.le
      _ = ENNReal.ofReal (((2 : ℝ) ^ (m + 1)) ^ p) * νS (B m) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) * νS (D m)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' (le_of_eq (congrArg ENNReal.ofReal ?_)) (measure_mono fun z hz => hz.1)
          rw [zpow_add₀ (by norm_num), zpow_one, Real.mul_rpow (by positivity) (by positivity), mul_comm]
  -- Step 2: Split `νS (D m)` via Markov on `TS (g_hi m)` (`L^{p_a}`) and `TS (g_lo m)` (`L^{p_b}`)
  have hDm_le : ∀ m : ℤ,
      νS (D m) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS) ^ p_a +
        ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS) ^ p_b := by
    intro m
    let E1 : Set (ℕ × Space d) := {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖TS (g_hi m) z‖ₑ}
    let E2 : Set (ℕ × Space d) := {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖TS (g_lo m) z‖ₑ}
    have hsub : D m ⊆ E1 ∪ E2 := by
      intro z hz
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      have h1 : ‖TS (g_hi m) z‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) := not_le.mp hnot.1
      have h2 : ‖TS (g_lo m) z‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) := not_le.mp hnot.2
      have htri : ‖TS g z‖ₑ ≤ ‖TS (g_hi m) z‖ₑ + ‖TS (g_lo m) z‖ₑ := by rw [hT_split m z]; exact eNorm_add_le _ _
      have hadd : ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) + ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) =
          ENNReal.ofReal ((2 : ℝ) ^ m) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      exact hz.not_ge (htri.trans ((add_le_add h1.le h2.le).trans (le_of_eq hadd)))
    have hmarkov : ∀ (r : ℝ), 0 < r → ∀ (F : ℕ × Space d → ℂ), StronglyMeasurable F →
        νS {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖F z‖ₑ} ≤
          ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-r)) * (eLpNorm F (ENNReal.ofReal r) νS) ^ r := by
      intro r hr0 F hF
      have hsub_r : {z | ENNReal.ofReal ((2 : ℝ) ^ (m - 1)) ≤ ‖F z‖ₑ} ⊆
          {z | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) ≤ ‖F z‖ₑ ^ r} := fun z hz => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le]
        exact ENNReal.rpow_le_rpow hz hr0.le
      have hm := mul_meas_ge_le_lintegral₀ (μ := νS) (hF.measurable.eNorm.pow_const r).aemeasurable
        (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r))
      have hLp : ∫⁻ z : ℕ × Space d, ‖F z‖ₑ ^ r ∂νS = (eLpNorm F (ENNReal.ofReal r) νS) ^ r := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
          ENNReal.toReal_ofReal hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      refine (measure_mono hsub_r).trans ?_
      calc νS {z | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) ≤ ‖F z‖ₑ ^ r}
          = ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-r)) *
              (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) * νS {z | ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ r) ≤ ‖F z‖ₑ ^ r}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity),
              neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-r)) * (eLpNorm F (ENNReal.ofReal r) νS) ^ r := by
            rw [← hLp]; exact mul_le_mul' le_rfl hm
    exact (measure_mono hsub).trans ((measure_union_le E1 E2).trans
      (add_le_add (hmarkov p_a hpa0 _ (hT_sm_hi m)) (hmarkov p_b hpb0 _ (hT_sm_lo m))))
  -- Step 3: Bound the `g_hi` sum via Hölder + Tonelli
  have hsum_hi :
      ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
          (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS) ^ p_a) ≤
        ENNReal.ofReal K_a * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
    have hterm_m : ∀ m : ℤ,
        (eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS) ^ p_a ≤
          ENNReal.ofReal (C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' ℓ : ℤ, if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) * μ (A ℓ) else 0 := by
      intro m
      let f_a : ℤ → ℝ≥0∞ := fun ℓ => if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((ℓ - m : ℤ) : ℝ))) else 0
      let h_a : ℤ → ℝ≥0∞ := fun ℓ => if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) * μ (A ℓ) else 0
      have hfactor : ∀ ℓ : ℤ,
          (if m < ℓ then ENNReal.ofReal (C_a * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_a) else 0) =
          ENNReal.ofReal C_a * ((f_a ℓ) ^ (1 / qa) * (h_a ℓ) ^ (1 / p_a)) := by
        intro ℓ; by_cases hlt : m < ℓ
        · rw [if_pos hlt]; dsimp only [f_a, h_a]; rw [if_pos hlt, if_pos hlt]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpa0).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hconj_a.pos).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hpa0).le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hpa0.ne', Real.rpow_one,
            show -εa * qa * ((ℓ - m : ℤ) : ℝ) * (1 / qa) = -(εa * ((ℓ - m : ℤ) : ℝ)) by field_simp [hconj_a.pos.ne'],
            show εa * p_a * ((ℓ - m : ℤ) : ℝ) * (1 / p_a) = εa * ((ℓ - m : ℤ) : ℝ) by field_simp [hpa0.ne'],
            mul_assoc C_a, ← mul_assoc ((2 : ℝ) ^ _), ← Real.rpow_add (by norm_num),
            neg_add_cancel, Real.rpow_zero, one_mul]
        · rw [if_neg hlt]; dsimp only [f_a, h_a]; rw [if_neg hlt, if_neg hlt,
            ENNReal.zero_rpow_of_pos (one_div_pos.mpr hconj_a.pos), zero_mul, mul_zero]
      have hfa_sum : ∑' ℓ : ℤ, f_a ℓ ≤ ENNReal.ofReal (1 / (1 - r_a1)) := by
        have h1 : ∑' ℓ : ℤ, f_a ℓ = ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((n + 1 : ℕ) : ℝ))) := by
          dsimp only [f_a]
          have hrew : ∀ ℓ : ℤ, (if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((ℓ - m : ℤ) : ℝ))) else 0) =
              if m + 1 ≤ ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((ℓ - m : ℤ) : ℝ))) else 0 := fun ℓ => by
            by_cases h : m < ℓ
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
          simp_rw [hrew, hsum_ge (m + 1)]
          refine tsum_congr fun n => ?_; congr 3; push_cast; ring
        rw [h1]
        have hle_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-εa * qa * ((n + 1 : ℕ) : ℝ))) ≤ ENNReal.ofReal (r_a1 ^ n) := by
          intro n; refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [r_a1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hpos : 0 < εa * qa := mul_pos hεa_pos hconj_a.pos
          push_cast; nlinarith
        refine (tsum_le_tsum hle_n).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one (by positivity) hra1_lt1),
          tsum_geometric_of_lt_one (by positivity) hra1_lt1, one_div]
      have hbase : eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS ≤
          ENNReal.ofReal C_a * ((ENNReal.ofReal (1 / (1 - r_a1))) ^ (1 / qa) * (∑' ℓ : ℤ, h_a ℓ) ^ (1 / p_a)) := by
        refine (hghi_bound m).trans ?_
        simp_rw [hfactor]; rw [ENNReal.tsum_mul_left]
        refine mul_le_mul' le_rfl ((ennreal_tsum_rpow_mul_le hconj_a f_a h_a).trans
          (mul_le_mul' (ENNReal.rpow_le_rpow hfa_sum (one_div_pos.mpr hconj_a.pos).le) le_rfl))
      refine (ENNReal.rpow_le_rpow hbase hpa0.le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpa0.le, ENNReal.mul_rpow_of_nonneg _ _ hpa0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hpa0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hCa_pos.le hpa0.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hra1_lt1.le))
          (mul_nonneg (one_div_nonneg.mpr hconj_a.pos.le) hpa0.le),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 3; ring
    calc ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS) ^ p_a)
        ≤ ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) *
              (ENNReal.ofReal (C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
                ∑' ℓ : ℤ, if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) * μ (A ℓ) else 0)) :=
          tsum_le_tsum fun m => mul_le_mul' le_rfl (mul_le_mul' le_rfl (hterm_m m))
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' m : ℤ, ∑' ℓ : ℤ,
              if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - m : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) else 0 := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ℓ => ?_
          by_cases hlt : m < ℓ
          · rw [if_pos hlt, if_pos hlt]
            simp only [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow_m : ((2 : ℝ) ^ m) ^ p * ((2 : ℝ) ^ (m - 1)) ^ (-p_a) *
                ((2 : ℝ) ^ (εa * p_a * ((ℓ - m : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_a) =
                (2 : ℝ) ^ p_a * ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - m : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) := by
              rw [← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_intCast (2 : ℝ) (m - 1), ← Real.rpow_intCast (2 : ℝ) ℓ,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; dsimp only [εa]; push_cast
              have hcancel : (p - p_a) / (2 * p_a) * p_a = (p - p_a) / 2 := by field_simp [hpa0.ne']
              rw [hcancel]; ring
            linear_combination (C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) * hpow_m
          · rw [if_neg hlt, if_neg hlt]; simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' ℓ : ℤ, (∑' m : ℤ, if m < ℓ then ENNReal.ofReal ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - m : ℤ) : ℝ)))) else 0) *
              (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          rw [ENNReal.tsum_comm]
          congr 1; refine tsum_congr fun ℓ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun m => ?_
          by_cases hlt : m < ℓ
          · rw [if_pos hlt, if_pos hlt, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          · rw [if_neg hlt, if_neg hlt, zero_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p_a * C_a ^ p_a * (1 / (1 - r_a1)) ^ (p_a / qa)) *
            ∑' ℓ : ℤ, ENNReal.ofReal (1 / (1 - r_a2)) * (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          refine mul_le_mul' le_rfl (tsum_le_tsum fun ℓ => mul_le_mul' ?_ le_rfl)
          rw [hsum_lt ℓ]
          have hle_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((p - p_a) / 2 * ((ℓ - (ℓ - 1 - (n : ℤ)) : ℤ) : ℝ)))) ≤
              ENNReal.ofReal (r_a2 ^ n) := by
            intro n; refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [r_a2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; nlinarith
          refine (tsum_le_tsum hle_n).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_of_lt_one (by positivity) hra2_lt1),
            tsum_geometric_of_lt_one (by positivity) hra2_lt1, one_div]
      _ = ENNReal.ofReal K_a * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hKa]
  -- Step 4: Bound the `g_lo` sum via Hölder + Tonelli
  have hsum_lo :
      ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
          (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS) ^ p_b) ≤
        ENNReal.ofReal K_b * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
    have hterm_m : ∀ m : ℤ,
        (eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS) ^ p_b ≤
          ENNReal.ofReal (C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' ℓ : ℤ, if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) * μ (A ℓ) else 0 := by
      intro m
      let f_b : ℤ → ℝ≥0∞ := fun ℓ => if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-εb * qb * ((m - ℓ : ℤ) : ℝ))) else 0
      let h_b : ℤ → ℝ≥0∞ := fun ℓ => if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) * μ (A ℓ) else 0
      have hfactor : ∀ ℓ : ℤ,
          (if ℓ ≤ m then ENNReal.ofReal (C_b * (2 : ℝ) ^ ℓ) * (μ (A ℓ)) ^ (1 / p_b) else 0) =
          ENNReal.ofReal C_b * ((f_b ℓ) ^ (1 / qb) * (h_b ℓ) ^ (1 / p_b)) := by
        intro ℓ; by_cases hle : ℓ ≤ m
        · rw [if_pos hle]; dsimp only [f_b, h_b]; rw [if_pos hle, if_pos hle]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpb0).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hconj_b.pos).le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hpb0).le,
            ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hpb0.ne', Real.rpow_one,
            show -εb * qb * ((m - ℓ : ℤ) : ℝ) * (1 / qb) = -(εb * ((m - ℓ : ℤ) : ℝ)) by field_simp [hconj_b.pos.ne'],
            show εb * p_b * ((m - ℓ : ℤ) : ℝ) * (1 / p_b) = εb * ((m - ℓ : ℤ) : ℝ) by field_simp [hpb0.ne'],
            mul_assoc C_b, ← mul_assoc ((2 : ℝ) ^ _), ← Real.rpow_add (by norm_num),
            neg_add_cancel, Real.rpow_zero, one_mul]
        · rw [if_neg hle]; dsimp only [f_b, h_b]; rw [if_neg hle, if_neg hle,
            ENNReal.zero_rpow_of_pos (one_div_pos.mpr hconj_b.pos), zero_mul, mul_zero]
      have hfb_sum : ∑' ℓ : ℤ, f_b ℓ = ENNReal.ofReal (1 / (1 - r_b1)) := by
        have h1 : ∑' ℓ : ℤ, f_b ℓ = ∑' n : ℕ, ENNReal.ofReal (r_b1 ^ n) := by
          dsimp only [f_b]
          have hrew : ∀ ℓ : ℤ, (if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-εb * qb * ((m - ℓ : ℤ) : ℝ))) else 0) =
              if ℓ < m + 1 then ENNReal.ofReal ((2 : ℝ) ^ (-εb * qb * ((m - ℓ : ℤ) : ℝ))) else 0 := fun ℓ => by
            by_cases h : ℓ ≤ m
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
          simp_rw [hrew, hsum_lt (m + 1)]
          refine tsum_congr fun n => ?_; congr 1
          dsimp only [r_b1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one (by positivity) hrb1_lt1),
          tsum_geometric_of_lt_one (by positivity) hrb1_lt1, one_div]
      have hbase : eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS ≤
          ENNReal.ofReal C_b * ((ENNReal.ofReal (1 / (1 - r_b1))) ^ (1 / qb) * (∑' ℓ : ℤ, h_b ℓ) ^ (1 / p_b)) := by
        refine (hglo_bound m).trans ?_
        simp_rw [hfactor]; rw [ENNReal.tsum_mul_left, ← hfb_sum]
        exact mul_le_mul' le_rfl (ennreal_tsum_rpow_mul_le hconj_b f_b h_b)
      refine (ENNReal.rpow_le_rpow hbase hpb0.le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpb0.le, ENNReal.mul_rpow_of_nonneg _ _ hpb0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hpb0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hCb_pos.le hpb0.le,
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hrb1_lt1.le))
          (mul_nonneg (one_div_nonneg.mpr hconj_b.pos.le) hpb0.le),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 3; ring
    calc ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS) ^ p_b)
        ≤ ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
            (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) *
              (ENNReal.ofReal (C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
                ∑' ℓ : ℤ, if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) * μ (A ℓ) else 0)) :=
          tsum_le_tsum fun m => mul_le_mul' le_rfl (mul_le_mul' le_rfl (hterm_m m))
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' m : ℤ, ∑' ℓ : ℤ,
              if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-((p_b - p) / 2 * ((m - ℓ : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) else 0 := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun ℓ => ?_
          by_cases hle : ℓ ≤ m
          · rw [if_pos hle, if_pos hle]
            simp only [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow_m : ((2 : ℝ) ^ m) ^ p * ((2 : ℝ) ^ (m - 1)) ^ (-p_b) *
                ((2 : ℝ) ^ (εb * p_b * ((m - ℓ : ℤ) : ℝ)) * ((2 : ℝ) ^ ℓ) ^ p_b) =
                (2 : ℝ) ^ p_b * ((2 : ℝ) ^ (-((p_b - p) / 2 * ((m - ℓ : ℤ) : ℝ))) * ((2 : ℝ) ^ ℓ) ^ p) := by
              rw [← Real.rpow_intCast (2 : ℝ) m, ← Real.rpow_intCast (2 : ℝ) (m - 1), ← Real.rpow_intCast (2 : ℝ) ℓ,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; dsimp only [εb]; push_cast
              have hcancel : (p_b - p) / (2 * p_b) * p_b = (p_b - p) / 2 := by field_simp [hpb0.ne']
              rw [hcancel]; ring
            linear_combination (C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) * hpow_m
          · rw [if_neg hle, if_neg hle]; simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' ℓ : ℤ, (∑' m : ℤ, if ℓ ≤ m then ENNReal.ofReal ((2 : ℝ) ^ (-((p_b - p) / 2 * ((m - ℓ : ℤ) : ℝ)))) else 0) *
              (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          rw [ENNReal.tsum_comm]
          congr 1; refine tsum_congr fun ℓ => ?_
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun m => ?_
          by_cases hle : ℓ ≤ m
          · rw [if_pos hle, if_pos hle, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          · rw [if_neg hle, if_neg hle, zero_mul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ p_b * C_b ^ p_b * (1 / (1 - r_b1)) ^ (p_b / qb)) *
            ∑' ℓ : ℤ, ENNReal.ofReal (1 / (1 - r_b2)) * (ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          congr 1; refine tsum_congr fun ℓ => ?_; congr 1
          rw [hsum_ge ℓ]
          have heq_n : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((p_b - p) / 2 * ((ℓ + (n : ℤ) - ℓ : ℤ) : ℝ)))) =
              ENNReal.ofReal (r_b2 ^ n) := fun n => by
            congr 1; dsimp only [r_b2]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          simp_rw [heq_n]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
            (summable_geometric_of_lt_one (by positivity) hrb2_lt1),
            tsum_geometric_of_lt_one (by positivity) hrb2_lt1, one_div]
      _ = ENNReal.ofReal K_b * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hKb]
  -- Step 5: Bound `∑' ℓ, 2^{ℓ p} μ (A ℓ) ≤ 2^p * ∫⁻ z, ‖g z‖ₑ ^ p ∂μ` and conclude!
  have hA_sum : ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ := by
    have hterm_ℓ : ∀ ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z in A ℓ, ‖g z‖ₑ ^ p ∂μ := by
      intro ℓ
      rw [← lintegral_const_mul _ (hg_sm.measurable.eNorm.pow_const p), ← setLIntegral_const]
      refine setLIntegral_mono' (hA_m ℓ) fun z hz => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
      have h1 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
      linarith [hz.1]
    calc ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)
        ≤ ∑' ℓ : ℤ, ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z in A ℓ, ‖g z‖ₑ ^ p ∂μ := tsum_le_tsum hterm_ℓ
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * ∑' ℓ : ℤ, ∫⁻ z in A ℓ, ‖g z‖ₑ ^ p ∂μ := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z in ⋃ ℓ : ℤ, A ℓ, ‖g z‖ₑ ^ p ∂μ := by
          rw [lintegral_iUnion hA_m hA_disj]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  have hmain_p : ∫⁻ z : ℕ × Space d, ‖TS g z‖ₑ ^ p ∂νS ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * p) * (K_a + K_b)) * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ := by
    calc ∫⁻ z : ℕ × Space d, ‖TS g z‖ₑ ^ p ∂νS
        ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * ∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) * νS (D m) := hlayer
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            ∑' m : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS) ^ p_a) +
              ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS) ^ p_b)) := by
          refine mul_le_mul' le_rfl (tsum_le_tsum fun m => ?_)
          rw [← mul_add]; exact mul_le_mul' le_rfl (hDm_le m)
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) *
            ((∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_a)) * (eLpNorm (TS (g_hi m)) (ENNReal.ofReal p_a) νS) ^ p_a)) +
              (∑' m : ℤ, ENNReal.ofReal (((2 : ℝ) ^ m) ^ p) *
                (ENNReal.ofReal (((2 : ℝ) ^ (m - 1)) ^ (-p_b)) * (eLpNorm (TS (g_lo m)) (ENNReal.ofReal p_b) νS) ^ p_b))) := by
          rw [ENNReal.tsum_add]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (K_a + K_b) * ∑' ℓ : ℤ, ENNReal.ofReal (((2 : ℝ) ^ ℓ) ^ p) * μ (A ℓ)) := by
          refine mul_le_mul' le_rfl ((add_le_add hsum_hi hsum_lo).trans (le_of_eq ?_))
          rw [← add_mul, ← ENNReal.ofReal_add hKa_pos.le hKb_pos.le]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
            (ENNReal.ofReal (K_a + K_b) * (ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hA_sum)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * p) * (K_a + K_b)) * ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ := by
          have hre : ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (K_a + K_b) * (ENNReal.ofReal ((2 : ℝ) ^ p) *
              ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ)) =
              (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (K_a + K_b)) *
                ∫⁻ z : Space d × ℝ, ‖g z‖ₑ ^ p ∂μ := by ring
          rw [hre]; congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add (by norm_num), show p + p = 2 * p by ring]
  have hsm_g : ∀ k, StronglyMeasurable (dualWaveOp part (k + 1) g) := fun k =>
    (dualWaveOp_linear_and_sm part (k + 1) (by omega)).1 g hg_sm ⟨M, R, hR, hM, hsupp⟩
  rw [← hSW_eq p hp1 g hsm_g,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hT_sm_g.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hg_sm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hmain_p (one_div_pos.mpr hp0).le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le, hCsw]

set_option maxHeartbeats 600000 in
/-- **Duality step (`highWaveGe2_bound`)**: deduce the `L^q(ℝ^d × [1, 2])` bound for `highWaveGe2`
from `dualWaveOp_strong_Lp` via Hermitian duality and monotone convergence on `closedBall 0 R × [1, 2]`. -/
private lemma highWaveGe2_bound (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (q : ℝ) (hqc : qCrit d < q) (part : RadialDyadicPartition d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Space d × ℝ => highWaveGe2 part f z.2 z.1)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq2 : 2 < q := by
    have h : 2 < qCrit d := by unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
    exact h.trans hqc
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  let p : ℝ := Real.conjExponent q
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨hq1, by
      dsimp only [p]; unfold Real.conjExponent
      have hsub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      field_simp [hq0.ne', hsub]; ring⟩
  have hp1 : 1 < p := hconj.symm.lt
  have hp0 : 0 < p := by linarith
  have hpc : p < pCrit d := by
    have hpc0 : 0 < pCrit d := by unfold pCrit; exact div_pos (by linarith) (by linarith)
    have hqc0 : 0 < qCrit d := by unfold qCrit; exact div_pos (by linarith) (by linarith)
    have hcrit_inv : 1 / pCrit d + 1 / qCrit d = 1 := by
      unfold pCrit qCrit; field_simp; ring
    have hinv_lt : 1 / pCrit d < 1 / p := by
      have h1 : 1 / q < 1 / qCrit d := one_div_lt_one_div_of_lt hqc0 hqc
      have h2 : 1 / q + 1 / p = 1 := by rw [one_div, one_div]; exact hconj.inv_add_inv_eq_one
      linarith
    exact (one_div_lt_one_div hpc0 hp0).mp hinv_lt
  have hqp_eq : Real.conjExponent p = q := by
    dsimp only [p]; unfold Real.conjExponent
    have hq_sub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
    have hp_sub : q / (q - 1) - 1 ≠ 0 := by
      rw [div_sub_one hq_sub]; exact div_ne_zero (by linarith) hq_sub
    field_simp [hq_sub, hp_sub]; ring
  obtain ⟨C_d, hCd_pos, hdual_Lp⟩ := dualWaveOp_strong_Lp d hd hCont part p hp1 hpc
  obtain ⟨Mη, hMη⟩ := eta_bounded part
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨M0, hM0⟩ := lowSymbol_bounded part
  have hM0_0 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  set C_bes : ℝ := (2 : ℝ) ^ (sPlus d q) + 1 + (2 : ℝ) ^ (-sPlus d q) with hCbes
  have hCbes_pos : 0 < C_bes := by positivity
  set C_ge2 : ℝ := C_bes * C_d with hCge2
  refine ⟨C_ge2, mul_pos hCbes_pos hCd_pos, fun f => ?_⟩
  obtain ⟨gf, hgf⟩ := exists_schwartz_fourierTransform f
  let F : Space d × ℝ → ℂ := fun z => highWaveGe2 part f z.2 z.1
  let waveK : ℕ → Space d × ℝ → ℂ := fun j z =>
    invFourierTransform (fun ξ => ePhase (z.2 * ‖ξ‖) *
      (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ)) z.1
  -- Uniform bound on `∑' j, ‖part.η (2^{-(j+2)} • ξ)‖ ≤ 3 * Mη` (at most 2 terms are nonzero!)
  have heta_sum_le : ∀ ξ : Space d, ∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ ≤ 2 * Mη := by
    intro ξ
    by_cases hex : ∃ j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) ≠ 0
    · classical
      let j₀ := Nat.find hex
      have hj₀ := Nat.find_spec hex
      have hs0 : (1 / 2 : ℝ) < ‖(2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) • ξ‖ ∧ ‖(2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) • ξ‖ < 2 :=
        part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hj₀))
      rw [norm_two_zpow_smul] at hs0
      have hzero : ∀ j : ℕ, j ∉ ({j₀, j₀ + 1} : Finset ℕ) →
          ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        by_cases hlt : j < j₀
        · have h0 : part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) = 0 := not_not.mp (Nat.find_min hex hlt)
          rw [h0, norm_zero]
        · have hge : j₀ + 2 ≤ j := by omega
          have hnorm_le : ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ ≤ 1 / 2 := by
            rw [norm_two_zpow_smul]
            have hpow : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) / 4 := by
              have h1 : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((j₀ + 4 : ℕ) : ℤ)) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              have h2 : (2 : ℝ) ^ (-((j₀ + 4 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) / 4 := by
                rw [show -((j₀ + 4 : ℕ) : ℤ) = -((j₀ + 2 : ℕ) : ℤ) - 2 by omega, zpow_sub₀ (by norm_num)]
                norm_num
              linarith
            nlinarith [norm_nonneg ξ, hs0.2]
          rw [eta_eq_zero_of_norm_le part hnorm_le, norm_zero]
      rw [tsum_eq_sum hzero, Finset.sum_pair (by omega)]
      linarith [hMη ((2 : ℝ) ^ (-((j₀ + 2 : ℕ) : ℤ)) • ξ), hMη ((2 : ℝ) ^ (-((j₀ + 1 + 2 : ℕ) : ℤ)) • ξ)]
    · push Not at hex
      simp only [hex, norm_zero, tsum_zero]; positivity
  have hwaveK_bd : ∀ (j : ℕ) (z : Space d × ℝ),
      ‖waveK j z‖ ≤ ∫ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖ := by
    intro j z
    unfold waveK invFourierTransform
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((gf.integrable.norm.const_mul Mη).mono'
        (((part.smooth.continuous.comp (continuous_const_smul _)).norm.mul gf.continuous.norm).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _)))
      (Filter.Eventually.of_forall fun ξ => by
        dsimp only; rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one, hgf ξ]))
  let M_j : ℕ → ℝ := fun j => ∫ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖
  have hMj_sbl : Summable M_j := by
    have hle : ∑' j : ℕ, ENNReal.ofReal (M_j j) < ⊤ := by
      have heq : ∀ j : ℕ, ENNReal.ofReal (M_j j) =
          ∫⁻ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ := by
        intro j; dsimp only [M_j]
        have hint_Mj : Integrable (fun ξ : Space d => ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖) volume :=
          (gf.integrable.norm.const_mul Mη).mono'
            ((Continuous.mul ((part.smooth.continuous.comp (continuous_const_smul _)).norm) gf.continuous.norm).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ξ => by
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _))
        rw [ofReal_integral_eq_lintegral_ofReal hint_Mj
          (Filter.Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine lintegral_congr fun ξ => ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      simp_rw [heq]
      have hts_swap : (∑' j : ℕ, ∫⁻ ξ : Space d, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ) =
          ∫⁻ ξ : Space d, ∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ :=
        (lintegral_tsum (f := fun j ξ => ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ)
          fun j => (((part.smooth.continuous.comp (continuous_const_smul _)).measurable.eNorm).mul
            gf.continuous.measurable.eNorm).aemeasurable).symm
      rw [hts_swap]
      have hpt : ∀ ξ : Space d,
          (∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ * ‖gf ξ‖ₑ) ≤
          ENNReal.ofReal (2 * Mη) * ‖gf ξ‖ₑ := by
        intro ξ; rw [ENNReal.tsum_mul_right]
        refine mul_le_mul' ?_ le_rfl
        have hsbl_ξ : Summable fun j : ℕ => ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ := by
          classical
          refine summable_of_ne_finset_zero (s := if h : ∃ j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) ≠ 0
            then {Nat.find h, Nat.find h + 1} else ∅) fun j hj => ?_
          split_ifs at hj with hex
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            by_cases hlt : j < Nat.find hex
            · rw [not_not.mp (Nat.find_min hex hlt), norm_zero]
            · have hs0 : (1 / 2 : ℝ) < ‖(2 : ℝ) ^ (-((Nat.find hex + 2 : ℕ) : ℤ)) • ξ‖ ∧
                  ‖(2 : ℝ) ^ (-((Nat.find hex + 2 : ℕ) : ℤ)) • ξ‖ < 2 :=
                part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr (Nat.find_spec hex)))
              rw [norm_two_zpow_smul] at hs0
              have hge : Nat.find hex + 2 ≤ j := by omega
              have hnorm_le : ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ ≤ 1 / 2 := by
                rw [norm_two_zpow_smul]
                have h1 : (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((Nat.find hex + 4 : ℕ) : ℤ)) :=
                  zpow_le_zpow_right₀ (by norm_num) (by omega)
                have h2 : (2 : ℝ) ^ (-((Nat.find hex + 4 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((Nat.find hex + 2 : ℕ) : ℤ)) / 4 := by
                  rw [show -((Nat.find hex + 4 : ℕ) : ℤ) = -((Nat.find hex + 2 : ℕ) : ℤ) - 2 by omega, zpow_sub₀ (by norm_num)]
                  norm_num
                nlinarith [norm_nonneg ξ, hs0.2]
              rw [eta_eq_zero_of_norm_le part hnorm_le, norm_zero]
          · push Not at hex; rw [hex j, norm_zero]
        rw [show (∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ₑ) =
            ENNReal.ofReal (∑' j : ℕ, ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖) by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsbl_ξ]
          exact tsum_congr fun _ => (ofReal_norm _).symm]
        exact ENNReal.ofReal_le_ofReal (heta_sum_le ξ)
      exact (lintegral_mono hpt).trans_lt (by
        rw [lintegral_const_mul _ gf.continuous.measurable.eNorm]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_enorm_schwartz_lt_top gf))
    have h1 := ENNReal.summable_toReal hle.ne
    refine h1.congr fun j => ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- `F z = ∑' j, waveK j z` everywhere, and `F` is strongly measurable and uniformly bounded!
  have hF_eq_tsum : ∀ z : Space d × ℝ, F z = ∑' j : ℕ, waveK j z := by
    intro ⟨x, t⟩
    dsimp only [F, highWaveGe2, waveK, invFourierTransform]
    have hhas : ∀ ξ : Space d, HasSum (fun j : ℕ =>
        (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ)) *
          ePhase (inner ℝ x ξ))
        ((ePhase (t * ‖ξ‖) * ((∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) * fourierTransform (fun y => f y) ξ)) *
          ePhase (inner ℝ x ξ)) := by
      intro ξ
      have hsbl : Summable fun j : ℕ => part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) :=
        (summable_eta_nat part ξ).comp_injective (show Function.Injective (fun j : ℕ => j + 1) from fun a b h => by dsimp only at h; omega)
      exact ((hsbl.hasSum.mul_right (fourierTransform (fun y => f y) ξ)).mul_left (ePhase (t * ‖ξ‖))).mul_right
        (ePhase (inner ℝ x ξ))
    have hint_j : ∀ j : ℕ, Integrable (fun ξ : Space d =>
        (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ)) *
          ePhase (inner ℝ x ξ)) volume := fun j =>
      integrable_symbol_mul f (part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable
        (B := Mη) (fun ξ => hMη _) t x
    have htsum_eq := integral_tsum_of_summable_integral_norm hint_j (by
      refine hMj_sbl.congr fun j => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, mul_one, hgf ξ])
    rw [show (∫ ξ : Space d, (ePhase (t * ‖ξ‖) * ((∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) *
        fourierTransform (fun y => f y) ξ)) * ePhase (inner ℝ x ξ)) =
        ∫ ξ : Space d, ∑' j : ℕ, (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) *
          fourierTransform (fun y => f y) ξ)) * ePhase (inner ℝ x ξ) from
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => (hhas ξ).tsum_eq.symm)]
    exact htsum_eq.symm
  have hF_bd : ∀ z : Space d × ℝ, ‖F z‖ ≤ ∑' j : ℕ, M_j j := fun z => by
    rw [hF_eq_tsum z]
    have hsbl_z : Summable fun j : ℕ => ‖waveK j z‖ :=
      hMj_sbl.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hwaveK_bd j z)
    exact (norm_tsum_le_tsum_norm hsbl_z).trans (hsbl_z.tsum_le_tsum (fun j => hwaveK_bd j z) hMj_sbl)
  have hF_sm : StronglyMeasurable F := by
    have hsm_k : ∀ j : ℕ, StronglyMeasurable (waveK j) := fun j => by
      unfold waveK invFourierTransform
      have h1 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (w.1.2 * ‖w.2‖) :=
        continuous_ePhase.comp ((continuous_snd.comp continuous_fst).mul continuous_snd.norm)
      have h2 : Continuous fun w : (Space d × ℝ) × Space d => ePhase (inner ℝ w.1.1 w.2) :=
        continuous_ePhase.comp (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      have h3 : StronglyMeasurable fun w : (Space d × ℝ) × Space d =>
          part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • w.2) * fourierTransform (fun x => f x) w.2 :=
        ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
          (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
      exact ((h1.stronglyMeasurable.mul h3).mul h2.stronglyMeasurable).integral_prod_right'
    rw [show F = fun z => ∑' j : ℕ, waveK j z from funext hF_eq_tsum]
    exact StronglyMeasurable.tsum hsm_k
  -- Construct Schwartz reproducing pieces `Q_j f = P_{j+1} f + P_{j+2} f + P_{j+3} f`
  have hψ_ex : ∀ j : ℕ, ∃ Qj : SchwartzMap (Space d) ℂ,
      (∀ ξ : Space d, fourierTransform (fun x => Qj x) ξ =
        bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun x => f x) ξ) ∧
      (∀ x : Space d, Qj x =
        inhomLPPiece part (j + 1) f x + inhomLPPiece part (j + 2) f x + inhomLPPiece part (j + 3) f x) := by
    intro j
    let s : ℝ := (2 : ℝ) ^ ((j + 2 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    let ψfn : Space d → ℂ := fun ξ =>
      bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ
    have hψ_cpt : HasCompactSupport ψfn := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) (4 * s)) fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff]; by_contra h
      refine Function.mem_support.mp hξ ?_
      have h4 : 4 ≤ ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
        exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp h)
      dsimp only [ψfn]; rw [bumpAnnulus_eq_zero_of_le_norm part h4, zero_mul]
    have hψ_sm : ContDiff ℝ (∞ : WithTop ℕ∞) ψfn := by
      have hb_sm : ContDiff ℝ (∞ : WithTop ℕ∞) (bumpAnnulus part) := by
        unfold bumpAnnulus
        exact ((part.smooth.comp (contDiff_const_smul _)).add
          (part.smooth.comp (contDiff_const_smul _))).add
          (part.smooth.comp (contDiff_const_smul _))
      exact (hb_sm.comp (contDiff_const_smul _)).mul (FourierTransform.fourier f : SchwartzMap (Space d) ℂ).smooth'
    let ψj : SchwartzMap (Space d) ℂ := hψ_cpt.toSchwartzMap hψ_sm
    let Qj : SchwartzMap (Space d) ℂ := FourierTransformInv.fourierInv ψj
    refine ⟨Qj, fun ξ => ?_, fun x => ?_⟩
    · rw [fourierTransform_fourierInv ψj ξ]
      change bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) *
        (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ = _
      rw [SchwartzMap.fourier_coe, ← fourierTransform_eq]
    · have hinv : Qj x = invFourierTransform (fun ξ => ψj ξ) x := by
        rw [invFourierTransform_eq]
        exact congrFun (SchwartzMap.fourierInv_coe ψj) x
      rw [hinv]
      have h1 : (fun ξ => ψj ξ) = fun ξ =>
          part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
          part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
          part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ := by
        funext ξ
        change bumpAnnulus part ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) *
          (FourierTransform.fourier f : SchwartzMap (Space d) ℂ) ξ = _
        rw [SchwartzMap.fourier_coe, ← fourierTransform_eq]; unfold bumpAnnulus
        rw [smul_smul, smul_smul, smul_smul, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
          ← zpow_add₀ (by norm_num)]
        have ha : (1 : ℤ) + -((j + 2 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
        have hb : (0 : ℤ) + -((j + 2 : ℕ) : ℤ) = -((j + 2 : ℕ) : ℤ) := by omega
        have hc : (-1 : ℤ) + -((j + 2 : ℕ) : ℤ) = -((j + 3 : ℕ) : ℤ) := by omega
        rw [ha, hb, hc]; ring
      rw [h1]
      unfold inhomLPPiece; simp only [Nat.succ_ne_zero, ↓reduceIte]
      unfold freqProj invFourierTransform
      have hi : ∀ m : ℕ, Integrable (fun ξ : Space d =>
          (part.η ((2 : ℝ) ^ (-(m : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)) volume := fun m => by
        have h0 := integrable_symbol_mul f (part.smooth.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-(m : ℤ))))).stronglyMeasurable
          (B := Mη) (fun ξ => hMη _) 0 x
        have he0 : ePhase 0 = 1 := by unfold ePhase; simp
        simpa [zero_mul, he0, one_mul] using h0
      have hadd_eq : (fun ξ : Space d =>
          (part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
           part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ +
           part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)) =
          fun ξ =>
            ((part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) +
             (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ)) +
             (part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) := by
        funext ξ; ring
      rw [hadd_eq, integral_add (f := fun ξ =>
          (part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ) +
          (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ))
        (g := fun ξ => (part.η ((2 : ℝ) ^ (-((j + 3 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) * ePhase (inner ℝ x ξ))
        ((hi (j + 1)).add (hi (j + 2))) (hi (j + 3)),
        integral_add (hi (j + 1)) (hi (j + 2))]
  choose Qj hQj_ft hQj_eq using hψ_ex
  -- Exact Hermitian pairing identity for each `j : ℕ` and bounded compactly supported `g` on `ℝ^d × [1, 2]`
  have hpair_j : ∀ (j : ℕ) (g : Space d × ℝ → ℂ) (M R : ℝ), 0 < R → StronglyMeasurable g →
      (∀ z, ‖g z‖ ≤ M) → (∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
      ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, waveK j (x, t) * starRingEnd ℂ (g (x, t)) =
        ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) := by
    intro j g M R hR hg_sm hM hsupp
    let s : ℝ := (2 : ℝ) ^ ((j + 2 : ℕ) : ℤ)
    have hs : 0 < s := by positivity
    -- Both sides equal `∫ t in Icc 1 2, ∫ ξ, ePhase (t * ‖ξ‖) * part.η (2^{-(j+2)} • ξ) * f̂ ξ * conj(ĝ (ξ, t))`!
    have hconj_ePhase : ∀ r : ℝ, starRingEnd ℂ (ePhase r) = ePhase (-r) := fun r => by
      rw [ePhase_eq, ePhase_eq, ← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hdom_g : ∀ t : ℝ, Integrable (fun x : Space d =>
        (Metric.closedBall (0 : Space d) R).indicator (fun _ => max M 0) x) volume := fun _ =>
      (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) R).measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    have hLHS : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, waveK j (x, t) * starRingEnd ℂ (g (x, t)) =
        ∫ t in Icc (1 : ℝ) 2, ∫ ξ : Space d,
          ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
            starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      have hint_prod : Integrable (fun p : Space d × Space d =>
          (ePhase (t * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
            ePhase (inner ℝ p.1 p.2)) * starRingEnd ℂ (g (p.1, t))) (volume.prod volume) := by
        have hdom2 : Integrable (fun ξ : Space d => Mη * ‖gf ξ‖) volume := gf.integrable.norm.const_mul Mη
        have h1 : Continuous fun p : Space d × Space d => ePhase (t * ‖p.2‖) * ePhase (inner ℝ p.1 p.2) :=
          (continuous_ePhase.comp (continuous_const.mul continuous_snd.norm)).mul
            (continuous_ePhase.comp (continuous_inner.comp (continuous_fst.prodMk continuous_snd)))
        have h2 : StronglyMeasurable fun p : Space d × Space d =>
            part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2 :=
          ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
            (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
        have h3 : StronglyMeasurable fun p : Space d × Space d => starRingEnd ℂ (g (p.1, t)) :=
          Complex.continuous_conj.comp_stronglyMeasurable (hg_sm.comp_measurable (measurable_fst.prodMk measurable_const))
        have hsm_prod : StronglyMeasurable fun p : Space d × Space d =>
            (ePhase (t * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
              ePhase (inner ℝ p.1 p.2)) * starRingEnd ℂ (g (p.1, t)) := by
          have heq : (fun p : Space d × Space d =>
              (ePhase (t * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
                ePhase (inner ℝ p.1 p.2)) * starRingEnd ℂ (g (p.1, t))) = fun p =>
              ((ePhase (t * ‖p.2‖) * ePhase (inner ℝ p.1 p.2)) *
                (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2)) *
                starRingEnd ℂ (g (p.1, t)) := by funext p; ring
          rw [heq]; exact (h1.stronglyMeasurable.mul h2).mul h3
        refine ((hdom_g t).mul_prod hdom2).mono' hsm_prod.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ⟨x, ξ⟩ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, Complex.norm_conj,
          one_mul, mul_one, hgf ξ]
        by_cases hx : ‖x‖ ≤ R
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
          have h1' : ‖part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)‖ * ‖gf ξ‖ ≤ Mη * ‖gf ξ‖ :=
            mul_le_mul_of_nonneg_right (hMη _) (norm_nonneg _)
          have h2' : ‖g (x, t)‖ ≤ max M 0 := (hM (x, t)).trans (le_max_left _ _)
          have h3' := mul_le_mul h2' h1' (by positivity) (le_max_right M 0)
          linarith
        · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff]), zero_mul]
          have h0 : g (x, t) = 0 := by by_contra hne; exact hx (hsupp x t hne).1
          rw [h0, norm_zero, mul_zero]
      calc ∫ x : Space d, waveK j (x, t) * starRingEnd ℂ (g (x, t))
          = ∫ x : Space d, ∫ ξ : Space d,
              (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
                ePhase (inner ℝ x ξ)) * starRingEnd ℂ (g (x, t)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only [waveK]; unfold invFourierTransform; dsimp only; rw [← integral_mul_const]
        _ = ∫ ξ : Space d, ∫ x : Space d,
              (ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
                ePhase (inner ℝ x ξ)) * starRingEnd ℂ (g (x, t)) := integral_integral_swap hint_prod
        _ = ∫ ξ : Space d,
              ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
                starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [show fourierTransform (fun x => g (x, t)) ξ = ∫ x : Space d, g (x, t) * ePhase (-inner ℝ x ξ) from rfl,
              ← integral_conj, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only; rw [map_mul, hconj_ePhase, neg_neg]; ring
    have hRHS : ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) =
        ∫ t in Icc (1 : ℝ) 2, ∫ ξ : Space d,
          ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
            starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := by
      set B_g : ℝ := max M 0 * (volume (Metric.closedBall (0 : Space d) R)).toReal
      have hBg0 : 0 ≤ B_g := by positivity
      have hFT_le : ∀ (t : ℝ) (ξ : Space d), ‖fourierTransform (fun y => g (y, t)) ξ‖ ≤ B_g := by
        intro t ξ; unfold fourierTransform
        refine ((norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hdom_g t) (Filter.Eventually.of_forall fun y => by
            dsimp only; rw [norm_mul, norm_ePhase, mul_one]
            by_cases hy : ‖y‖ ≤ R
            · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]; exact (hM (y, t)).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
              have h0 : g (y, t) = 0 := by by_contra hne; exact hy (hsupp y t hne).1
              rw [h0, norm_zero]))).trans (le_of_eq ?_)
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      let μt : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
      let G : Space d → ℝ × Space d → ℂ := fun x p =>
        ((Qj j) x * ePhase (-inner ℝ x p.2)) *
          (ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) *
            starRingEnd ℂ (fourierTransform (fun y => g (y, p.1)) p.2)))
      have hG_int : Integrable (fun w : Space d × (ℝ × Space d) => G w.1 w.2) (volume.prod (μt.prod volume)) := by
        have hFT_sm : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
          unfold fourierTransform
          have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => g (w.2, w.1.1) :=
            hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
          have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
            continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
          exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
        have hG_sm : StronglyMeasurable fun w : Space d × (ℝ × Space d) => G w.1 w.2 := by
          have hc1 : Continuous fun w : Space d × (ℝ × Space d) => (Qj j) w.1 * ePhase (-inner ℝ w.1 w.2.2) :=
            ((Qj j).continuous.comp continuous_fst).mul
              (continuous_ePhase.comp (continuous_inner.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).neg)
          have hc2 : Continuous fun w : Space d × (ℝ × Space d) =>
              ePhase (w.2.1 * ‖w.2.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • w.2.2) :=
            (continuous_ePhase.comp ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd).norm)).mul
              (part.smooth.continuous.comp ((continuous_const_smul _).comp (continuous_snd.comp continuous_snd)))
          have h3 : StronglyMeasurable fun w : Space d × (ℝ × Space d) =>
              starRingEnd ℂ (fourierTransform (fun y => g (y, w.2.1)) w.2.2) :=
            (Complex.continuous_conj.comp_stronglyMeasurable hFT_sm).comp_measurable measurable_snd
          have heq : (fun w : Space d × (ℝ × Space d) => G w.1 w.2) = fun w =>
              ((Qj j) w.1 * ePhase (-inner ℝ w.1 w.2.2)) *
                ((ePhase (w.2.1 * ‖w.2.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • w.2.2)) *
                  starRingEnd ℂ (fourierTransform (fun y => g (y, w.2.1)) w.2.2)) := by
            funext w; dsimp only [G]; ring
          rw [heq]; exact hc1.stronglyMeasurable.mul (hc2.stronglyMeasurable.mul h3)
        have hdom_ξ : Integrable (fun ξ : Space d =>
            (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => Mη * B_g) ξ) volume :=
          (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
            measurableSet_closedBall
        have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) μt :=
          integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)
        refine ((Qj j).integrable.norm.mul_prod (hdom_t.mul_prod hdom_ξ)).mono' hG_sm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ⟨x, t, ξ⟩ => ?_)
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, Complex.norm_conj,
          mul_one, one_mul, one_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases hξ : ‖ξ‖ ≤ 2 * s
        · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
          exact mul_le_mul (hMη _) (hFT_le t ξ) (norm_nonneg _) hMη0
        · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
          have h2 : 2 ≤ ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
            exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp hξ)
          rw [eta_eq_zero_of_le_norm part h2, norm_zero, zero_mul]
      have hG_slice : ∀ x : Space d,
          (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) = ∫ p : ℝ × Space d, G x p ∂(μt.prod volume) := by
        intro x
        have hGx_int : Integrable (fun p : ℝ × Space d => G x p) (μt.prod volume) := by
          have hdom_ξ : Integrable (fun ξ : Space d =>
              (Metric.closedBall (0 : Space d) (2 * s)).indicator (fun _ => ‖(Qj j) x‖ * (Mη * B_g)) ξ) volume :=
            (integrableOn_const (hs := (isCompact_closedBall (0 : Space d) (2 * s)).measure_lt_top.ne)).integrable_indicator
              measurableSet_closedBall
          have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) μt :=
            integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)
          have hFT_sm : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
            unfold fourierTransform
            have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => g (w.2, w.1.1) :=
              hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
            have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
              continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
            exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
          have hsm : StronglyMeasurable fun p : ℝ × Space d => G x p := by
            have hc1 : Continuous fun p : ℝ × Space d => ((Qj j) x * ePhase (-inner ℝ x p.2)) *
                (ePhase (p.1 * ‖p.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2)) :=
              (continuous_const.mul (continuous_ePhase.comp (continuous_inner.comp (continuous_const.prodMk continuous_snd)).neg)).mul
                ((continuous_ePhase.comp (continuous_fst.mul continuous_snd.norm)).mul
                  (part.smooth.continuous.comp ((continuous_const_smul _).comp continuous_snd)))
            have heq : (fun p : ℝ × Space d => G x p) = fun p =>
                (((Qj j) x * ePhase (-inner ℝ x p.2)) *
                  (ePhase (p.1 * ‖p.2‖) * part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2))) *
                  starRingEnd ℂ (fourierTransform (fun y => g (y, p.1)) p.2) := by
              funext p; dsimp only [G]; ring
            rw [heq]; exact hc1.stronglyMeasurable.mul (Complex.continuous_conj.comp_stronglyMeasurable hFT_sm)
          refine (hdom_t.mul_prod hdom_ξ).mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
          dsimp only [G]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ePhase, norm_ePhase, Complex.norm_conj,
            mul_one, one_mul, one_mul]
          by_cases hξ : ‖ξ‖ ≤ 2 * s
          · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hξ)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hMη _) (hFT_le t ξ) (norm_nonneg _) hMη0) (norm_nonneg _)
          · rw [Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
            have h2 : 2 ≤ ‖(2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), zpow_neg]
              exact le_of_lt (by rw [inv_mul_eq_div, lt_div_iff₀ hs]; exact not_le.mp hξ)
            rw [eta_eq_zero_of_le_norm part h2, norm_zero, zero_mul, mul_zero]
        rw [integral_prod _ hGx_int]
        unfold dualWaveOp invFourierTransform
        rw [← integral_conj, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        rw [← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [G]; rw [map_mul, map_mul, map_mul, hconj_ePhase, hconj_ePhase, neg_neg, RingHomCompTriple.comp_apply,
          RingHom.id_apply]; ring
      have hG_swap := integral_integral_swap (f := G) hG_int
      have hfinal_int : Integrable (fun p : ℝ × Space d =>
          ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
            starRingEnd ℂ (fourierTransform (fun x => g (x, p.1)) p.2)) (μt.prod volume) := by
        have hdom_ξ : Integrable (fun ξ : Space d => Mη * B_g * ‖gf ξ‖) volume := gf.integrable.norm.const_mul (Mη * B_g)
        have hdom_t : Integrable (fun _ : ℝ => (1 : ℝ)) μt :=
          integrableOn_const (hs := by rw [Real.volume_Icc]; norm_num)
        have hFT_sm : StronglyMeasurable fun p : ℝ × Space d => fourierTransform (fun y => g (y, p.1)) p.2 := by
          unfold fourierTransform
          have h1 : StronglyMeasurable fun w : (ℝ × Space d) × Space d => g (w.2, w.1.1) :=
            hg_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
          have h2 : Continuous fun w : (ℝ × Space d) × Space d => ePhase (-inner ℝ w.2 w.1.2) :=
            continuous_ePhase.comp (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
          exact (h1.mul h2.stronglyMeasurable).integral_prod_right'
        have hsm : StronglyMeasurable fun p : ℝ × Space d =>
            ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
              starRingEnd ℂ (fourierTransform (fun x => g (x, p.1)) p.2) :=
          ((continuous_ePhase.comp (continuous_fst.mul continuous_snd.norm)).stronglyMeasurable.mul
            ((part.smooth.continuous.comp ((continuous_const_smul _).comp continuous_snd)).stronglyMeasurable.mul
              ((stronglyMeasurable_fourierTransform_schwartz f).comp_measurable measurable_snd))).mul
            (Complex.continuous_conj.comp_stronglyMeasurable hFT_sm)
        refine (hdom_t.mul_prod hdom_ξ).mono' hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
        dsimp only; rw [norm_mul, norm_mul, norm_mul, norm_ePhase, Complex.norm_conj, one_mul, one_mul, hgf ξ]
        have h1 := mul_le_mul (hMη ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ)) (hFT_le t ξ) (norm_nonneg _) hMη0
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (gf ξ))
        linarith
      calc ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x)
          = ∫ x : Space d, ∫ p : ℝ × Space d, G x p ∂(μt.prod volume) :=
            integral_congr_ae (Filter.Eventually.of_forall hG_slice)
        _ = ∫ p : ℝ × Space d, (∫ x : Space d, G x p) ∂(μt.prod volume) := hG_swap
        _ = ∫ p : ℝ × Space d,
              ePhase (p.1 * ‖p.2‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun y => f y) p.2) *
                starRingEnd ℂ (fourierTransform (fun x => g (x, p.1)) p.2) ∂(μt.prod volume) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨t, ξ⟩ => ?_)
            dsimp only [G]; rw [integral_mul_const]
            change fourierTransform (fun x => (Qj j) x) ξ * _ = _
            rw [hQj_ft j ξ]
            by_cases hη : part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) = 0
            · rw [hη]; simp
            · have hs0 := part.supp_annulus (subset_tsupport _ (Function.mem_support.mpr hη))
              rw [bumpAnnulus_eq_one part hs0.1 hs0.2, one_mul]; ring
        _ = ∫ t in Icc (1 : ℝ) 2, ∫ ξ : Space d,
              ePhase (t * ‖ξ‖) * (part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • ξ) * fourierTransform (fun y => f y) ξ) *
                starRingEnd ℂ (fourierTransform (fun x => g (x, t)) ξ) := integral_prod _ hfinal_int
    exact hLHS.trans hRHS.symm
  -- Besov RHS shorthand
  let BesovRHS : ℝ≥0∞ :=
    (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
      eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q)
  -- Bound the `Q_j` Besov sum by `C_bes * BesovRHS`
  have hQ_besov :
      (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
        eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal C_bes * BesovRHS := by
    let wQ : ℕ → ℝ := fun j => (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)
    have hwQ0 : ∀ j, 0 ≤ wQ j := fun j => by dsimp only [wQ]; positivity
    have hsplit : (fun j x => (Qj j) x) =
        (fun j x => (inhomLPPiece part (j + 1) f x + inhomLPPiece part (j + 2) f x) + inhomLPPiece part (j + 3) f x) := by
      funext j x; exact hQj_eq j x
    change ellpLpNorm wQ q (fun j x => (Qj j) x) ≤ _
    rw [hsplit]
    have htri1 := ellpLpNorm_add_le hq1.le hwQ0
      (fun j => (stronglyMeasurable_inhomLPPiece part (j + 1) f).add (stronglyMeasurable_inhomLPPiece part (j + 2) f))
      (fun j => stronglyMeasurable_inhomLPPiece part (j + 3) f)
    have htri2 := ellpLpNorm_add_le hq1.le hwQ0
      (fun j => stronglyMeasurable_inhomLPPiece part (j + 1) f)
      (fun j => stronglyMeasurable_inhomLPPiece part (j + 2) f)
    have hshift_le : ∀ (m : ℕ) (c : ℝ), 0 < c →
        (∀ j : ℕ, wQ j = c * (2 : ℝ) ^ (((j + m + 1 : ℕ) : ℝ) * sPlus d q)) →
        ellpLpNorm wQ q (fun j => inhomLPPiece part (j + m + 1) f) ≤ ENNReal.ofReal c * BesovRHS := by
      intro m c hc hcw
      unfold ellpLpNorm
      have hinj : Function.Injective (fun j : ℕ => j + m) := fun a b h => by dsimp only at h; omega
      have h1 : ∑' j : ℕ, (ENNReal.ofReal (wQ j) * eLpNorm (inhomLPPiece part (j + m + 1) f) (ENNReal.ofReal q) volume) ^ q ≤
          (ENNReal.ofReal c) ^ q * ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
            eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q := by
        have hrew : ∀ j : ℕ, (ENNReal.ofReal (wQ j) * eLpNorm (inhomLPPiece part (j + m + 1) f) (ENNReal.ofReal q) volume) ^ q =
            (ENNReal.ofReal c) ^ q * (ENNReal.ofReal ((2 : ℝ) ^ ((((j + m) + 1 : ℕ) : ℝ) * sPlus d q)) *
              eLpNorm (inhomLPPiece part ((j + m) + 1) f) (ENNReal.ofReal q) volume) ^ q := by
          intro j
          rw [hcw j, ENNReal.ofReal_mul hc.le, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        simp_rw [hrew]; rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tsum_comp_le_tsum_of_injective hinj
          (fun k => (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
            eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q))
      refine (ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
        ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    have h1 := hshift_le 0 ((2 : ℝ) ^ sPlus d q) (by positivity) fun j => by
      dsimp only [wQ]; rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have h2 := hshift_le 1 1 one_pos fun j => by
      dsimp only [wQ]; rw [one_mul]
    have h3 := hshift_le 2 ((2 : ℝ) ^ (-sPlus d q)) (by positivity) fun j => by
      dsimp only [wQ]; rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    refine htri1.trans ((add_le_add (htri2.trans (add_le_add h1 h2)) h3).trans (le_of_eq ?_))
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hCbes]
  -- Pairing bound for ANY bounded compactly supported `g` on `ℝ^d × [1, 2]`
  have hpair_bd : ∀ (g : Space d × ℝ → ℂ) (M R : ℝ), 0 < R → StronglyMeasurable g →
      (∀ z, ‖g z‖ ≤ M) → (∀ y s, g (y, s) ≠ 0 → ‖y‖ ≤ R ∧ s ∈ Icc (1 : ℝ) 2) →
      ‖∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g (x, t))‖ₑ ≤
        ENNReal.ofReal C_ge2 * BesovRHS * eLpNorm g (ENNReal.ofReal p) (volume.prod volume) := by
    intro g M R hR hg_sm hM hsupp
    let μt : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
    have hK_lt : (μt.prod volume) (Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : Space d) R) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by dsimp only [μt]; rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; norm_num)
        (isCompact_closedBall (0 : Space d) R).measure_lt_top
    have hint_g : Integrable (fun w : ℝ × Space d => ‖g (w.2, w.1)‖) (μt.prod volume) := by
      have hdom : Integrable (fun w : ℝ × Space d =>
          (Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : Space d) R).indicator (fun _ => max M 0) w) (μt.prod volume) :=
        (integrableOn_const (hs := hK_lt.ne)).integrable_indicator (measurableSet_Icc.prod measurableSet_closedBall)
      exact hdom.mono' (hg_sm.norm.comp_measurable (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨t, x⟩ => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          by_cases hmem : t ∈ Icc (1 : ℝ) 2 ∧ ‖x‖ ≤ R
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hmem.1 (mem_closedBall_zero_iff.mpr hmem.2))]; exact (hM _).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem (by intro h; exact hmem ⟨(Set.mem_prod.mp h).1, mem_closedBall_zero_iff.mp (Set.mem_prod.mp h).2⟩)]
            have h0 : g (x, t) = 0 := by by_contra hne; exact hmem ⟨(hsupp x t hne).2, (hsupp x t hne).1⟩
            rw [h0, norm_zero])
    have hint_j : ∀ j : ℕ, Integrable (fun w : ℝ × Space d => waveK j (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1))) (μt.prod volume) := by
      intro j
      have hsm_j : StronglyMeasurable fun w : ℝ × Space d => waveK j (w.2, w.1) := by
        unfold waveK invFourierTransform
        have h1 : Continuous fun p : (ℝ × Space d) × Space d => ePhase (p.1.1 * ‖p.2‖) :=
          continuous_ePhase.comp ((continuous_fst.comp continuous_fst).mul continuous_snd.norm)
        have h2 : Continuous fun p : (ℝ × Space d) × Space d => ePhase (inner ℝ p.1.2 p.2) :=
          continuous_ePhase.comp (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        have h3 : StronglyMeasurable fun p : (ℝ × Space d) × Space d =>
            part.η ((2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) • p.2) * fourierTransform (fun x => f x) p.2 :=
          ((part.smooth.continuous.comp (continuous_const_smul _)).stronglyMeasurable.mul
            (stronglyMeasurable_fourierTransform_schwartz f)).comp_measurable measurable_snd
        exact ((h1.stronglyMeasurable.mul h3).mul h2.stronglyMeasurable).integral_prod_right'
      refine (hint_g.const_mul (M_j j)).mono'
        (hsm_j.mul (Complex.continuous_conj.comp_stronglyMeasurable
          (hg_sm.comp_measurable (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨t, x⟩ => by
          rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hwaveK_bd j (x, t)) (norm_nonneg _))
    have hF_int : Integrable (fun w : ℝ × Space d => F (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1))) (μt.prod volume) :=
      (hint_g.const_mul (∑' j : ℕ, M_j j)).mono'
        ((hF_sm.comp_measurable (measurable_snd.prodMk measurable_fst)).mul
          (Complex.continuous_conj.comp_stronglyMeasurable
            (hg_sm.comp_measurable (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨t, x⟩ => by
          rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hF_bd (x, t)) (norm_nonneg _))
    have hsbl_int : Summable fun j : ℕ => ∫ w : ℝ × Space d, ‖waveK j (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1))‖ ∂(μt.prod volume) := by
      refine (hMj_sbl.mul_right (∫ w : ℝ × Space d, ‖g (w.2, w.1)‖ ∂(μt.prod volume))).of_nonneg_of_le
        (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
      rw [← integral_const_mul]
      exact integral_mono (hint_j j).norm (hint_g.const_mul (M_j j)) fun ⟨t, x⟩ => by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hwaveK_bd j (x, t)) (norm_nonneg _)
    have hsum_eq : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g (x, t)) =
        ∑' j : ℕ, ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x) := by
      rw [← integral_prod _ hF_int]
      have hpt_tsum : (fun w : ℝ × Space d => F (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1))) =
          fun w => ∑' j : ℕ, waveK j (w.2, w.1) * starRingEnd ℂ (g (w.2, w.1)) := by
        funext ⟨t, x⟩; rw [hF_eq_tsum (x, t), tsum_mul_right]
      rw [hpt_tsum, ← integral_tsum_of_summable_integral_norm hint_j hsbl_int]
      refine tsum_congr fun j => ?_
      rw [integral_prod _ (hint_j j)]
      exact hpair_j j g M R hR hg_sm hM hsupp
    have hsbl_pair : Summable fun j : ℕ => ‖∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x)‖ := by
      refine hsbl_int.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      rw [← hpair_j j g M R hR hg_sm hM hsupp, ← integral_prod _ (hint_j j)]
      exact norm_integral_le_integral_norm _
    rw [hsum_eq, ← ofReal_norm]
    have h1 : ENNReal.ofReal ‖∑' j : ℕ, ∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x)‖ ≤
        ∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
            eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
            eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) := by
      refine (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hsbl_pair)).trans ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsbl_pair]
      refine tsum_le_tsum fun j => ?_
      rw [ofReal_norm]
      have hsm_d : StronglyMeasurable (dualWaveOp part (j + 2) g) :=
        (dualWaveOp_linear_and_sm part (j + 2) (by omega)).1 g hg_sm ⟨M, R, hR, hM, hsupp⟩
      have hhold_x := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Space d)) hconj
        ((Qj j).continuous.measurable.eNorm).aemeasurable hsm_d.measurable.eNorm.aemeasurable
      have hLq : (∫⁻ x : Space d, ‖(Qj j) x‖ₑ ^ q) ^ (1 / q) = eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
          (Qj j).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
      have hLp : (∫⁻ x : Space d, ‖dualWaveOp part (j + 2) g x‖ₑ ^ p) ^ (1 / p) =
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          hsm_d.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
      rw [hLq, hLp] at hhold_x
      have hw_cancel : ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), add_neg_cancel,
          Real.rpow_zero, ENNReal.ofReal_one]
      calc ‖∫ x : Space d, (Qj j) x * starRingEnd ℂ (dualWaveOp part (j + 2) g x)‖ₑ
          ≤ ∫⁻ x : Space d, ‖(Qj j) x‖ₑ * ‖dualWaveOp part (j + 2) g x‖ₑ :=
            (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => by
              rw [eNorm_mul, ← ofReal_norm (starRingEnd ℂ _), Complex.norm_conj, ofReal_norm])
        _ ≤ eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume *
              eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume := hhold_x
        _ = (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
              eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
              eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) := by
            calc _ = 1 * (eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume *
                  eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) := (one_mul _).symm
              _ = _ := by rw [← hw_cancel]; ring
    -- Apply Hölder over `j : ℕ` (`ennreal_tsum_rpow_mul_le`)
    have h2 : ∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) ≤
        (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) *
        (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) := by
      have hh := ennreal_tsum_rpow_mul_le hconj
        (fun j => (ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) ^ q)
        (fun j => (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) ^ p)
      have ha : ∀ j : ℕ, ((ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) =
          ENNReal.ofReal ((2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (fun x => (Qj j) x) (ENNReal.ofReal q) volume := fun j => by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      have hb : ∀ j : ℕ, ((ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume := fun j => by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      simpa only [ha, hb] using hh
    have hdual_shift :
        (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C_d * eLpNorm g (ENNReal.ofReal p) (volume.prod volume) := by
      have hinj : Function.Injective (fun j : ℕ => j + 1) := fun a b h => by dsimp only at h; omega
      have hle : (∑' j : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(((j + 2 : ℕ) : ℝ) * sPlus d q))) *
          eLpNorm (dualWaveOp part (j + 2) g) (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) ≤
          ellpLpNorm (fun k => (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d (Real.conjExponent p)))) p
            (fun k => dualWaveOp part (k + 1) g) := by
        unfold ellpLpNorm; rw [hqp_eq]
        exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective hinj
          (fun k => (ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * sPlus d q))) *
            eLpNorm (dualWaveOp part (k + 1) g) (ENNReal.ofReal p) volume) ^ p)) (one_div_pos.mpr hp0).le
      exact hle.trans (hdual_Lp g hg_sm ⟨M, R, hR, hM, hsupp⟩)
    refine h1.trans (h2.trans ((mul_le_mul' hQ_besov hdual_shift).trans (le_of_eq ?_)))
    rw [hCge2, ENNReal.ofReal_mul hCbes_pos.le]; ring
  -- Test against `g_R` on `closedBall 0 (R + 1) × [1, 2]` and take `R → ∞`!
  set M_F : ℝ := ∑' j : ℕ, M_j j with hMF
  have hMF0 : 0 ≤ M_F := tsum_nonneg fun j => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let K_R : ℕ → Set (Space d × ℝ) := fun R => Metric.closedBall (0 : Space d) ((R : ℝ) + 1) ×ˢ Icc (1 : ℝ) 2
  have hKR_bd : ∀ R : ℕ,
      ∫⁻ z in K_R R, ‖F z‖ₑ ^ q ∂(volume.prod volume) ≤ (ENNReal.ofReal C_ge2 * BesovRHS) ^ q := by
    intro R
    let g_R : Space d × ℝ → ℂ := (K_R R).indicator (fun z => (((‖F z‖ ^ (q - 2) : ℝ) : ℂ) * F z))
    have hKR_m : MeasurableSet (K_R R) := measurableSet_closedBall.prod measurableSet_Icc
    have hgR_sm : StronglyMeasurable g_R :=
      ((Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ => Or.inr (by linarith))).comp_stronglyMeasurable
        hF_sm.norm |>.mul hF_sm).indicator hKR_m
    have hgR_bd : ∀ z, ‖g_R z‖ ≤ M_F ^ (q - 1) := by
      intro z; dsimp only [g_R]
      by_cases hz : z ∈ K_R R
      · rw [Set.indicator_of_mem hz, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        have hq1_eq : ‖F z‖ ^ (q - 2) * ‖F z‖ = ‖F z‖ ^ (q - 1) := by
          by_cases h0 : ‖F z‖ = 0
          · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
          · calc ‖F z‖ ^ (q - 2) * ‖F z‖ = ‖F z‖ ^ (q - 2) * ‖F z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = ‖F z‖ ^ ((q - 2) + 1) := (Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _ _).symm
              _ = ‖F z‖ ^ (q - 1) := by congr 1; ring
        rw [hq1_eq]
        exact Real.rpow_le_rpow (norm_nonneg _) (hF_bd z) (by linarith)
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact Real.rpow_nonneg hMF0 _
    have hgR_supp : ∀ y s, g_R (y, s) ≠ 0 → ‖y‖ ≤ (R : ℝ) + 1 ∧ s ∈ Icc (1 : ℝ) 2 := by
      intro y s hne
      have hmem : (y, s) ∈ K_R R := by by_contra hnot; exact hne (Set.indicator_of_notMem hnot _)
      exact ⟨mem_closedBall_zero_iff.mp hmem.1, hmem.2⟩
    let I_R : ℝ≥0∞ := ∫⁻ z in K_R R, ‖F z‖ₑ ^ q ∂(volume.prod volume)
    have hIR_lt : I_R < ⊤ := by
      have hvol : (volume.prod volume) (K_R R) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (isCompact_closedBall (0 : Space d) ((R : ℝ) + 1)).measure_lt_top
          (by rw [Real.volume_Icc]; norm_num)
      have hle : I_R ≤ ENNReal.ofReal (M_F ^ q) * (volume.prod volume) (K_R R) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hKR_m fun z _ => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hF_bd z) hq0.le)
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)
    -- `‖∫ t in Icc 1 2, ∫ x, F (x, t) * conj (g_R (x, t))‖ₑ = I_R`
    have hpair_val : ‖∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g_R (x, t))‖ₑ = I_R := by
      have hpt : ∀ z : Space d × ℝ, F z * starRingEnd ℂ (g_R z) =
          (((K_R R).indicator (fun w => ‖F w‖ ^ q) z : ℝ) : ℂ) := by
        intro z; dsimp only [g_R]
        by_cases hz : z ∈ K_R R
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal]
          have hsq : F z * starRingEnd ℂ (F z) = ((‖F z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          calc F z * (((‖F z‖ ^ (q - 2) : ℝ) : ℂ) * starRingEnd ℂ (F z))
              = ((‖F z‖ ^ (q - 2) : ℝ) : ℂ) * (F z * starRingEnd ℂ (F z)) := by ring
            _ = (((‖F z‖ ^ (q - 2) * ‖F z‖ ^ 2 : ℝ) : ℂ)) := by rw [hsq, Complex.ofReal_mul]
            _ = (((‖F z‖ ^ q : ℝ) : ℂ)) := by
                congr 1
                by_cases h0 : ‖F z‖ = 0
                · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow hq0.ne']
                · rw [← Real.rpow_natCast ‖F z‖ 2, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
                  congr 1; norm_num
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, map_zero, mul_zero, Complex.ofReal_zero]
      have hint_real : Integrable (fun z : Space d × ℝ => (K_R R).indicator (fun w => ‖F w‖ ^ q) z) (volume.prod volume) := by
        have hvol : (volume.prod volume) (K_R R) < ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top (isCompact_closedBall (0 : Space d) ((R : ℝ) + 1)).measure_lt_top
            (by rw [Real.volume_Icc]; norm_num)
        exact ((integrableOn_const (C := M_F ^ q) (hs := hvol.ne)).integrable_indicator hKR_m).mono'
          ((hF_sm.norm.measurable.pow_const q).stronglyMeasurable.indicator hKR_m).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            by_cases hz : z ∈ K_R R
            · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hF_bd z) hq0.le
            · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero])
      have hreal_int : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g_R (x, t)) =
          ((∫ z : Space d × ℝ, (K_R R).indicator (fun w => ‖F w‖ ^ q) z ∂(volume.prod volume) : ℝ) : ℂ) := by
        have hstep : ∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, F (x, t) * starRingEnd ℂ (g_R (x, t)) =
            ((∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, (K_R R).indicator (fun w => ‖F w‖ ^ q) (x, t) : ℝ) : ℂ) := by
          simp_rw [hpt]
          rw [show (∫ t in Icc (1 : ℝ) 2, ∫ x : Space d, (((K_R R).indicator (fun w => ‖F w‖ ^ q) (x, t) : ℝ) : ℂ)) =
              ∫ t in Icc (1 : ℝ) 2, ((∫ x : Space d, (K_R R).indicator (fun w => ‖F w‖ ^ q) (x, t) : ℝ) : ℂ) by
            refine setIntegral_congr_fun measurableSet_Icc fun t _ => integral_ofReal]
          exact integral_ofReal
        rw [hstep]
        congr 1
        rw [integral_prod_symm _ hint_real, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Icc (1 : ℝ) 2
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]; symm
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [Set.indicator_of_notMem (fun (h : (x, t) ∈ K_R R) => ht h.2)]; rfl
      have hnonneg_ind : ∀ z : Space d × ℝ, 0 ≤ (K_R R).indicator (fun w => ‖F w‖ ^ q) z := fun z => by
        by_cases hz : z ∈ K_R R
        · rw [Set.indicator_of_mem hz]; exact Real.rpow_nonneg (norm_nonneg _) _
        · rw [Set.indicator_of_notMem hz]
      rw [hreal_int, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg hnonneg_ind),
        ofReal_integral_eq_lintegral_ofReal hint_real (Filter.Eventually.of_forall hnonneg_ind)]
      dsimp only [I_R]
      rw [← lintegral_indicator hKR_m]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ K_R R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
    -- `eLpNorm g_R (ofReal p) (volume.prod volume) = I_R ^ (1 / p)`
    have hgR_Lp : eLpNorm g_R (ENNReal.ofReal p) (volume.prod volume) = I_R ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hgR_sm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      congr 1; dsimp only [I_R]
      rw [← lintegral_indicator hKR_m]
      refine lintegral_congr fun z => ?_
      dsimp only [g_R]
      by_cases hz : z ∈ K_R R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ofReal_norm, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
        congr 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases h0 : ‖F z‖ = 0
        · rw [h0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
        · have hpos : 0 < ‖F z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          calc (‖F z‖ ^ (q - 2) * ‖F z‖) ^ p = (‖F z‖ ^ (q - 2) * ‖F z‖ ^ (1 : ℝ)) ^ p := by rw [Real.rpow_one]
            _ = (‖F z‖ ^ ((q - 2) + 1)) ^ p := by rw [← Real.rpow_add hpos]
            _ = ‖F z‖ ^ (((q - 2) + 1) * p) := (Real.rpow_mul hpos.le _ _).symm
            _ = ‖F z‖ ^ q := by
                congr 1; dsimp only [p]; unfold Real.conjExponent
                have hq_sub : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
                field_simp [hq_sub]; ring
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
    have hkey := hpair_bd g_R (M_F ^ (q - 1)) ((R : ℝ) + 1) (by positivity) hgR_sm hgR_bd hgR_supp
    rw [hpair_val, hgR_Lp] at hkey
    change I_R ≤ (ENNReal.ofReal C_ge2 * BesovRHS) ^ q
    by_cases hI0 : I_R = 0
    · rw [hI0]; exact bot_le
    · have hIp_ne0 : I_R ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hI0) (one_div_pos.mpr hp0).le).ne'
      have hIp_netop : I_R ^ (1 / p) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hIR_lt.ne).ne
      have hsplit_I : I_R = I_R ^ (1 / q) * I_R ^ (1 / p) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.mpr hq0).le (one_div_pos.mpr hp0).le,
          show 1 / q + 1 / p = 1 by rw [one_div, one_div]; exact hconj.inv_add_inv_eq_one,
          ENNReal.rpow_one]
      conv_lhs at hkey => rw [hsplit_I]
      have hIq : I_R ^ (1 / q) ≤ ENNReal.ofReal C_ge2 * BesovRHS := by
        calc I_R ^ (1 / q) = I_R ^ (1 / q) * I_R ^ (1 / p) * (I_R ^ (1 / p))⁻¹ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hIp_ne0 hIp_netop, mul_one]
          _ ≤ (ENNReal.ofReal C_ge2 * BesovRHS) * I_R ^ (1 / p) * (I_R ^ (1 / p))⁻¹ :=
              mul_le_mul' hkey le_rfl
          _ = ENNReal.ofReal C_ge2 * BesovRHS := by
              rw [mul_assoc, ENNReal.mul_inv_cancel hIp_ne0 hIp_netop, mul_one]
      have hq_pow := ENNReal.rpow_le_rpow hIq hq0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hq_pow
  -- Monotone convergence as `R → ∞`!
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hF_sm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  have hfull : ∫⁻ z : Space d × ℝ, ‖F z‖ₑ ^ q ∂(volume.prod (volume.restrict (Icc 1 2))) ≤
      (ENNReal.ofReal C_ge2 * BesovRHS) ^ q := by
    have hprod_eq : ∫⁻ z : Space d × ℝ, ‖F z‖ₑ ^ q ∂(volume.prod (volume.restrict (Icc 1 2))) =
        ∫⁻ z : Space d × ℝ, ⨆ R : ℕ, (K_R R).indicator (fun w => ‖F w‖ₑ ^ q) z ∂(volume.prod volume) := by
      have hsup_eq : ∀ z : Space d × ℝ,
          (⨆ R : ℕ, (K_R R).indicator (fun w => ‖F w‖ₑ ^ q) z) =
            (Set.univ ×ˢ Icc (1 : ℝ) 2).indicator (fun w => ‖F w‖ₑ ^ q) z := by
        intro ⟨x, t⟩
        by_cases ht : t ∈ Icc (1 : ℝ) 2
        · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ x) ht)]
          refine le_antisymm (iSup_le fun R => Set.indicator_le_self _ _ _) ?_
          obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
          have hmem : (x, t) ∈ K_R R := ⟨mem_closedBall_zero_iff.mpr (by linarith), ht⟩
          exact (le_of_eq (Set.indicator_of_mem hmem (fun w => ‖F w‖ₑ ^ q)).symm).trans
            (le_iSup (fun R' => (K_R R').indicator (fun w => ‖F w‖ₑ ^ q) (x, t)) R)
        · rw [Set.indicator_of_notMem (fun h => ht (Set.mem_prod.mp h).2)]
          exact le_antisymm (iSup_le fun R => by rw [Set.indicator_of_notMem (fun h => ht (Set.mem_prod.mp h).2)]) bot_le
      simp_rw [hsup_eq]
      rw [lintegral_prod _ (hF_sm.measurable.eNorm.pow_const q).aemeasurable,
        lintegral_prod _ ((hF_sm.measurable.eNorm.pow_const q).indicator (MeasurableSet.univ.prod measurableSet_Icc)).aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Icc (1 : ℝ) 2
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ x) ht)]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (Set.mem_prod.mp h).2)]
    rw [hprod_eq, lintegral_iSup
      (fun R => (hF_sm.measurable.eNorm.pow_const q).indicator (measurableSet_closedBall.prod measurableSet_Icc))
      (fun R₁ R₂ hle z => by
        by_cases h1 : z ∈ K_R R₁
        · have h2 : z ∈ K_R R₂ := ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp h1.1).trans
            (by exact_mod_cast Nat.add_le_add_right hle 1)), h1.2⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · rw [Set.indicator_of_notMem h1]; exact bot_le)]
    refine iSup_le fun R => ?_
    rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_Icc)]
    exact hKR_bd R
  refine (ENNReal.rpow_le_rpow hfull (one_div_pos.mpr hq0).le).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- **Open leaf 2** (high frequencies, the core of Section 8): the only place where
`ContAnnularProp` enters. -/
private lemma high_freq_halfWave_bound (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (q : ℝ) (hqc : qCrit d < q) (part : RadialDyadicPartition d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Space d × ℝ => highWave part f z.2 z.1)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq2 : 2 < q := by
    have h : 2 < qCrit d := by unfold qCrit; rw [lt_div_iff₀ (by linarith)]; linarith
    exact h.trans hqc
  have hq0 : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by rw [ENNReal.one_le_ofReal]; linarith
  obtain ⟨C₁, hC₁, hw1⟩ := wave1_bound d part q hq2
  obtain ⟨C₂, hC₂, hw2⟩ := highWaveGe2_bound d hd hCont q hqc part
  refine ⟨C₁ * (2 : ℝ) ^ (-sPlus d q) + C₂, by positivity, fun f => ?_⟩
  have hsplit : (fun z : Space d × ℝ => highWave part f z.2 z.1) =
      (fun z : Space d × ℝ => wave1 part f z.2 z.1) +
        (fun z : Space d × ℝ => highWaveGe2 part f z.2 z.1) := by
    funext z; exact highWave_eq_wave1_add_ge2 part f z.2 z.1
  have hk0 : eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-sPlus d q)) *
        (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
          eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) := by
    have h0 := le_tsum (f := fun k : ℕ => (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * sPlus d q)) *
      eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) 0
    have h0' := ENNReal.rpow_le_rpow h0 (one_div_pos.mpr hq0).le
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h0'
    simp only [Nat.zero_add, Nat.cast_one, one_mul] at h0'
    calc eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume
        = ENNReal.ofReal ((2 : ℝ) ^ (-sPlus d q)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (sPlus d q)) * eLpNorm (inhomLPPiece part 1 f) (ENNReal.ofReal q) volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
            neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h0'
  rw [hsplit, ENNReal.ofReal_add (by positivity) hC₂.le, add_mul]
  refine (eLpNorm_add_le hq1).trans (add_le_add ?_ (hw2 f))
  refine (hw1 f).trans ((mul_le_mul' le_rfl hk0).trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]

/-- The low-frequency term is one term of the Besov norm. -/
private lemma eLpNorm_piece_zero_le_besovNorm {d : ℕ} (part : RadialDyadicPartition d)
    (s q : ℝ) (hq : 0 < q) (f : SchwartzMap (Space d) ℂ) :
    eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume ≤ besovNorm part s q q f := by
  have hq1 : (0 : ℝ) ≤ 1 / q := (one_div_pos.mpr hq).le
  have h0 : (ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) * s)) *
      eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume) ^ q ≤
      ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) *
        eLpNorm (inhomLPPiece part k f) (ENNReal.ofReal q) volume) ^ q :=
    ENNReal.le_tsum (f := fun k : ℕ => (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) *
      eLpNorm (inhomLPPiece part k f) (ENNReal.ofReal q) volume) ^ q) 0
  have hw : ENNReal.ofReal ((2 : ℝ) ^ (((0 : ℕ) : ℝ) * s)) = 1 := by
    rw [Nat.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one]
  rw [hw, one_mul] at h0
  have h2 : ((eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) =
      eLpNorm (inhomLPPiece part 0 f) (ENNReal.ofReal q) volume := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  unfold besovNorm
  exact (le_of_eq h2.symm).trans (ENNReal.rpow_le_rpow h0 hq1)

/-- The sum over `k ≥ 1` is a part of the Besov norm. -/
private lemma high_sum_le_besovNorm {d : ℕ} (part : RadialDyadicPartition d)
    (s q : ℝ) (hq : 0 < q) (f : SchwartzMap (Space d) ℂ) :
    (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s)) *
      eLpNorm (inhomLPPiece part (k + 1) f) (ENNReal.ofReal q) volume) ^ q) ^ (1 / q) ≤
    besovNorm part s q q f := by
  have hq1 : (0 : ℝ) ≤ 1 / q := (one_div_pos.mpr hq).le
  have hinj : Function.Injective (fun k : ℕ => k + 1) := by
    intro a b h
    have h' : a + 1 = b + 1 := h
    omega
  unfold besovNorm
  refine ENNReal.rpow_le_rpow ?_ hq1
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun k : ℕ => (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) *
      eLpNorm (inhomLPPiece part k f) (ENNReal.ofReal q) volume) ^ q)

private lemma two_lt_of_qCrit_lt {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hqc : qCrit d < q) : 2 < q := by
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h : 2 < qCrit d := by
    unfold qCrit
    rw [lt_div_iff₀ (by linarith)]
    linarith
  exact h.trans hqc

/-- Part 1 of Theorem 1.2(i), from the low and high frequency bounds. -/
private lemma halfWave_le_besovNorm (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (q : ℝ) (hqc : qCrit d < q) (part : RadialDyadicPartition d) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space d) ℂ,
      eLpNorm (fun z : Space d × ℝ => halfWave z.2 (fun x => f x) z.1)
        (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
      ENNReal.ofReal C * besovNorm part (sPlus d q) q q f := by
  have hq2 := two_lt_of_qCrit_lt hd hqc
  have hq0 : 0 < q := by linarith
  obtain ⟨A, hA, hlow⟩ := low_freq_halfWave_bound d hd part q hq2
  obtain ⟨B, hB, hhigh⟩ := high_freq_halfWave_bound d hd hCont q hqc part
  refine ⟨A + B, by linarith, fun f => ?_⟩
  have hsplit : (fun z : Space d × ℝ => halfWave z.2 (fun x => f x) z.1) =
      (fun z : Space d × ℝ => lowWave part f z.2 z.1) +
        (fun z : Space d × ℝ => highWave part f z.2 z.1) := by
    funext z
    exact halfWave_eq_low_add_high part f z.2 z.1
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [ENNReal.one_le_ofReal]
    linarith
  rw [hsplit, ENNReal.ofReal_add hA.le hB.le, add_mul]
  refine (eLpNorm_add_le h1).trans (add_le_add ?_ ?_)
  · exact (hlow f).trans
      (mul_le_mul' le_rfl (eLpNorm_piece_zero_le_besovNorm part (sPlus d q) q hq0 f))
  · exact (hhigh f).trans
      (mul_le_mul' le_rfl (high_sum_le_besovNorm part (sPlus d q) q hq0 f))

/-- **Section 8 (Theorem 1.2(i))**: Sharp inhomogeneous Besov and Sobolev local smoothing
with zero `ε`-derivative loss for all `d ≥ 3` and `q > qCrit d`, deduced from
`ContAnnularProp d p` across `1 < p < pCrit d`. -/
theorem thm_1_2_i_from_cont_annular
    (d : ℕ) (hd : 3 ≤ d)
    (hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p)
    (q : ℝ) (hqc : qCrit d < q)
    (part : RadialDyadicPartition d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        eLpNorm (fun z : Space d × ℝ => halfWave z.2 (fun x => f x) z.1)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        besovNorm part (sPlus d q) q q f ≤
          ENNReal.ofReal C₂ * sobolevNorm (sPlus d q) q f := by
  have hq2 := two_lt_of_qCrit_lt hd hqc
  obtain ⟨C₁, hC₁, h1⟩ := halfWave_le_besovNorm d hd hCont q hqc part
  obtain ⟨C₂, hC₂, h2⟩ := besov_le_sobolev d hd part (sPlus d q) q hq2
  exact ⟨C₁, C₂, hC₁, hC₂, fun f =>
    ⟨h1 f, h2 f⟩⟩

end

end ZeroLossLocalSmoothing.Proofs
