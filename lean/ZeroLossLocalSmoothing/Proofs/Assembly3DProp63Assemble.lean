-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.Wave2Interfaces
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63L1
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63IP
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Op
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Main
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Step
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63AssembleA
public import ZeroLossLocalSmoothing.Proofs.Assembly3DProp63AssembleC

@[expose] public section

open Finset MeasureTheory Set Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble

noncomputable section

open Assembly3DProp63L1 Assembly3DProp63IP Assembly3DProp63Op Assembly3DProp63Main Assembly3DProp63Step

/-! ### Section D: Step 4a — Within-Group `L^2` Orthogonality Across Top `T`-Cubes -/

set_option maxHeartbeats 1200000 in
/-- **Step 4a (Within-Group `L²` Orthogonality)**:
Combines all active top `T`-cubes inside one radius group `P_grp` using `l2_sq_sum_near_far_le`,
`nonstat_ip_bound_D_large 16 (c₀/2) (2*C₀)`, and `step4_within_group_far_sum_le`. -/
lemma prop_6_3_step4_within_group
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀) (C_unif : ℝ) (hCunif : 0 ≤ C_unif) :
    ∃ C_w1 C_w2 : ℝ, 0 < C_w1 ∧ 0 < C_w2 ∧
      ∀ (T : ℝ) (v : Param 3) (P_grp : Finset (Param 3)) (h_fin : Param 3 → ℝ → Space 3 → ℂ),
        100 ≤ T →
        (∀ P ∈ P_grp, T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ P.2 ∧ P.2 < T) →
        (∀ idx : (Fin 3 → ℤ) × ℤ,
          ((P_grp.filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤ T ^ (1 + (1 : ℝ) / 100000)) →
        (∀ P ∈ P_grp, ∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h_fin P ρ u = 0) →
        (∀ P ∈ P_grp, Assembly3DProp63L1.HasAmpBoundJ 82 (T ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)) C_unif (h_fin P)) →
        (eLpNorm (fun p => ∑ P ∈ P_grp, Assembly3DProp63L1.polarDensity P (h_fin P) p)
          2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
        ENNReal.ofReal (C_w1 * ∑ P ∈ P_grp, P.2 ^ 2) +
        ENNReal.ofReal C_w2 *
          ∑ idx ∈ activeIdxA T v P_grp,
            (eLpNorm (fun p => ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v idx),
              Assembly3DProp63L1.polarDensity P (h_fin P) p)
              2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) := by
  obtain ⟨C_ip, hCip_pos, hD_ip⟩ :=
    nonstat_ip_bound_D_large 16 (c₀ / 2) (2 * C₀) (by linarith) (by linarith)
  let C_w1 : ℝ := 1000 * C_ip * C_unif ^ 2 + 1
  let C_w2 : ℝ := ((51 ^ 3 * 3 : ℕ) : ℝ)
  refine ⟨C_w1, C_w2, by dsimp [C_w1]; positivity, by dsimp [C_w2]; positivity, ?_⟩
  intro T v P_grp h_fin hT hPrad hPcube hh_supp hh_amp
  have hT_pos : 0 < T := by linarith
  have hT_ge2 : 2 ≤ T := by linarith
  let μ_pol : Measure (Metric.sphere (0 : Space 3) 1 × ℝ) := (volume : Measure (Space 3)).toSphere.prod volume
  let F_cube : ((Fin 3 → ℤ) × ℤ) → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun idx p =>
    ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v idx), Assembly3DProp63L1.polarDensity P (h_fin P) p
  -- Partition `P_grp` across `activeIdxA T v P_grp`
  have hpart : P_grp = (activeIdxA T v P_grp).biUnion (fun idx => P_grp.filter (fun P => P ∈ paramCube T v idx)) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter, activeIdxA, Finset.mem_image]
    constructor
    · intro hP; exact ⟨cubeIdxA T v P, ⟨P, hP, rfl⟩, hP, (mem_paramCube_iff_cubeIdxA hT_pos v P _).2 rfl⟩
    · rintro ⟨_, _, hP, _⟩; exact hP
  have hdisj : Set.PairwiseDisjoint (↑(activeIdxA T v P_grp))
      (fun idx => P_grp.filter (fun P => P ∈ paramCube T v idx)) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.2 fun P h1 h2 => hne ?_
    have e1 := (mem_paramCube_iff_cubeIdxA hT_pos v P i₁).1 (Finset.mem_filter.1 h1).2
    have e2 := (mem_paramCube_iff_cubeIdxA hT_pos v P i₂).1 (Finset.mem_filter.1 h2).2
    rw [← e1, e2]
  have hsum_fn : (fun p => ∑ P ∈ P_grp, Assembly3DProp63L1.polarDensity P (h_fin P) p) =
      fun p => ∑ idx ∈ activeIdxA T v P_grp, F_cube idx p := by
    ext p; conv_lhs => rw [hpart]
    exact Finset.sum_biUnion hdisj
  rw [hsum_fn]
  have hF_mem : ∀ idx ∈ activeIdxA T v P_grp, MemLp (F_cube idx) 2 μ_pol := fun idx _ =>
    memLp_two_finset_sum _ _ fun P hP =>
      (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_fin P) (hh_amp P (Finset.mem_filter.1 hP).1).2
        (hh_supp P (Finset.mem_filter.1 hP).1)).2.2.2.2
  let near : ((Fin 3 → ℤ) × ℤ) → ((Fin 3 → ℤ) × ℤ) → Prop := fun i₁ i₂ =>
    ∀ c : Fin 3, |i₁.1 c - i₂.1 c| ≤ 25
  have hnear_symm : ∀ i₁ ∈ activeIdxA T v P_grp, ∀ i₂ ∈ activeIdxA T v P_grp, near i₁ i₂ → near i₂ i₁ :=
    fun _ _ _ _ h c => by rw [abs_sub_comm]; exact h c
  -- Every `i₁ ∈ activeIdxA T v P_grp` has at most `51^3 * 3` near neighbors (since radial index spans `≤ 3` ints)
  let z₀ : ℤ := Int.floor ((-v.2) / T)
  have hrad_z : ∀ idx ∈ activeIdxA T v P_grp, idx.2 ∈ Finset.Icc z₀ (z₀ + 2) := by
    intro idx hidx
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hidx
    have hP_pos : 0 ≤ P.2 := le_trans (Real.rpow_nonneg hT_pos.le _) (hPrad P hP).1
    have hP_lt : P.2 < T := (hPrad P hP).2
    have h1 : (-v.2) / T ≤ (P.2 - v.2) / T := div_le_div_of_nonneg_right (by linarith) hT_pos.le
    have h2 : (P.2 - v.2) / T < (-v.2) / T + 1 := by
      rw [div_lt_iff₀ hT_pos]
      have : ((-v.2) / T + 1) * T = -v.2 + T := by field_simp [hT_pos.ne']
      linarith
    have hfl1 : z₀ ≤ (cubeIdxA T v P).2 := Int.floor_mono h1
    have hfl2 : (cubeIdxA T v P).2 ≤ z₀ + 2 := by
      have hlt_r : ((cubeIdxA T v P).2 : ℝ) < (z₀ : ℝ) + 2 := by
        have := Int.floor_le ((P.2 - v.2) / T); have := Int.lt_floor_add_one ((-v.2) / T)
        dsimp [cubeIdxA, z₀]; linarith
      have hlt_z : (cubeIdxA T v P).2 < z₀ + 2 := by exact_mod_cast hlt_r
      omega
    exact Finset.mem_Icc.2 ⟨hfl1, hfl2⟩
  have hK_near : ∀ i₁ ∈ activeIdxA T v P_grp,
      ((activeIdxA T v P_grp).filter (fun i₂ => near i₁ i₂)).card ≤ 51 ^ 3 * 3 := by
    intro i₁ _
    let box : Finset ((Fin 3 → ℤ) × ℤ) :=
      (Fintype.piFinset fun c : Fin 3 => Finset.Icc (i₁.1 c - 25) (i₁.1 c + 25)) ×ˢ Finset.Icc z₀ (z₀ + 2)
    have hsub : (activeIdxA T v P_grp).filter (fun i₂ => near i₁ i₂) ⊆ box := by
      intro i₂ hi₂
      obtain ⟨hi₂_act, hnr⟩ := Finset.mem_filter.1 hi₂
      refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun c => Finset.mem_Icc.2 ?_, hrad_z i₂ hi₂_act⟩
      have := abs_le.1 (hnr c); omega
    calc ((activeIdxA T v P_grp).filter (fun i₂ => near i₁ i₂)).card ≤ box.card := Finset.card_le_card hsub
      _ = (∏ c : Fin 3, (Finset.Icc (i₁.1 c - 25) (i₁.1 c + 25)).card) * (Finset.Icc z₀ (z₀ + 2)).card := by
          dsimp [box]; rw [Finset.card_product, Fintype.card_piFinset]
      _ = 51 ^ 3 * 3 := by
          have h51 : ∀ c : Fin 3, (Finset.Icc (i₁.1 c - 25) (i₁.1 c + 25)).card = 51 := fun c => by rw [Int.card_Icc]; omega
          have h3 : (Finset.Icc z₀ (z₀ + 2)).card = 3 := by rw [Int.card_Icc]; omega
          simp_rw [h51, h3]; simp
  have hnf := l2_sq_sum_near_far_le μ_pol (activeIdxA T v P_grp) F_cube hF_mem near hnear_symm (51 ^ 3 * 3) hK_near
  rw [add_comm] at hnf
  refine hnf.trans (add_le_add ?_ (le_of_eq (by congr 1; dsimp [C_w2]; norm_num)))
  -- Bound the far cross-cube inner-product sum!
  refine ENNReal.ofReal_le_ofReal ?_
  have hA_le_sqT : T ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpair_ip : ∀ i₁ ∈ activeIdxA T v P_grp, ∀ i₂ ∈ (activeIdxA T v P_grp).filter (fun j => ¬ near i₁ j),
      ‖∫ p, F_cube i₁ p * starRingEnd ℂ (F_cube i₂ p) ∂μ_pol‖ ≤
        ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
          ∑ P' ∈ P_grp.filter (fun P' => P' ∈ paramCube T v i₂),
            C_ip * C_unif ^ 2 * (P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16) := by
    intro i₁ _ i₂ hi₂
    have hnot : ¬ near i₁ i₂ := (Finset.mem_filter.1 hi₂).2
    -- Expand bilinearity of `∫ F_cube i₁ * conj (F_cube i₂)`
    have hint_PP' : ∀ P ∈ P_grp, ∀ P' ∈ P_grp,
        Integrable (fun p => Assembly3DProp63L1.polarDensity P (h_fin P) p *
          starRingEnd ℂ (Assembly3DProp63L1.polarDensity P' (h_fin P') p)) μ_pol := fun P hP P' hP' =>
      ((polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_fin P) (hh_amp P hP).2 (hh_supp P hP)).2.2.2.2).integrable_mul
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
          (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P' (h_fin P') (hh_amp P' hP').2 (hh_supp P' hP')).2.2.2.2)
    have hexp : ∫ p, F_cube i₁ p * starRingEnd ℂ (F_cube i₂ p) ∂μ_pol =
        ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
          ∑ P' ∈ P_grp.filter (fun P' => P' ∈ paramCube T v i₂),
            ipPolar (Assembly3DProp63L1.polarDensity P (h_fin P)) (Assembly3DProp63L1.polarDensity P' (h_fin P')) := by
      dsimp [F_cube]
      have hfn : (fun p => (∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
            Assembly3DProp63L1.polarDensity P (h_fin P) p) *
          starRingEnd ℂ (∑ P' ∈ P_grp.filter (fun P' => P' ∈ paramCube T v i₂),
            Assembly3DProp63L1.polarDensity P' (h_fin P') p)) =
          fun p => ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
            ∑ P' ∈ P_grp.filter (fun P' => P' ∈ paramCube T v i₂),
              Assembly3DProp63L1.polarDensity P (h_fin P) p *
                starRingEnd ℂ (Assembly3DProp63L1.polarDensity P' (h_fin P') p) := by
        ext p; rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun P _ => Finset.mul_sum _ _ _
      rw [hfn, integral_finset_sum _ fun P hP => integrable_finset_sum _ fun P' hP' =>
        hint_PP' P (Finset.mem_filter.1 hP).1 P' (Finset.mem_filter.1 hP').1]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [integral_finset_sum _ fun P' hP' => hint_PP' P (Finset.mem_filter.1 hP).1 P' (Finset.mem_filter.1 hP').1]
      rfl
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P hP => (norm_sum_le _ _).trans (Finset.sum_le_sum fun P' hP' => ?_))
    have hP_grp := (Finset.mem_filter.1 hP).1
    have hP'_grp := (Finset.mem_filter.1 hP').1
    have hP_c := (Finset.mem_filter.1 hP).2
    have hP'_c := (Finset.mem_filter.1 hP').2
    -- Since `¬ near i₁ i₂`, `∃ c, 25 < |i₁.1 c - i₂.1 c|`, so `24 * T ≤ ‖P'.1 - P.1‖`!
    have hD_ge : 24 * T ≤ ‖P'.1 - P.1‖ := by
      dsimp [near] at hnot; push Not at hnot
      obtain ⟨c, hc⟩ := hnot
      have hcoord : |P'.1 c - P.1 c| ≤ ‖P'.1 - P.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P'.1 - P.1) c
      have h1 := hP_c.1 c
      have h2 := hP'_c.1 c
      have habs : (26 : ℝ) ≤ |(i₁.1 c : ℝ) - (i₂.1 c : ℝ)| := by
        have hz : (26 : ℤ) ≤ |i₁.1 c - i₂.1 c| := by omega
        exact_mod_cast hz
      rcases le_or_gt (i₁.1 c) (i₂.1 c) with hle | hgt
      · have hcast : (i₂.1 c : ℝ) - (i₁.1 c : ℝ) ≥ 26 := by
          have : (i₁.1 c : ℝ) ≤ (i₂.1 c : ℝ) := by exact_mod_cast hle
          rw [abs_of_nonpos (by linarith)] at habs; linarith
        have hdiff : 24 * T ≤ P'.1 c - P.1 c := by nlinarith
        exact hdiff.trans ((le_abs_self _).trans hcoord)
      · have hcast : (i₁.1 c : ℝ) - (i₂.1 c : ℝ) ≥ 26 := by
          have : (i₂.1 c : ℝ) < (i₁.1 c : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)] at habs; linarith
        have hdiff : 24 * T ≤ -(P'.1 c - P.1 c) := by nlinarith
        exact hdiff.trans ((neg_le_abs _).trans hcoord)
    have hP_pos : 0 < P.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) (hPrad P hP_grp).1
    have hP'_pos : 0 < P'.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT_pos _) (hPrad P' hP'_grp).1
    have h2diff : 2 * |P'.2 - P.2| ≤ ‖P'.1 - P.1‖ := by
      have habs : |P'.2 - P.2| ≤ T := by rw [abs_le]; constructor <;> linarith [(hPrad P hP_grp).2, (hPrad P' hP'_grp).2]
      linarith
    have h16 := hD_ip P P' (Real.sqrt T) C_unif C_unif (h_fin P) (h_fin P') hP_pos hP'_pos
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)) hCunif hCunif
      (by linarith) h2diff (hh_supp P hP_grp) (hh_supp P' hP'_grp)
      (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) hA_le_sqT hCunif le_rfl (hh_amp P hP_grp))
      (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) hA_le_sqT hCunif le_rfl (hh_amp P' hP'_grp))
    refine h16.trans (le_of_eq (by ring))
  -- Sum `hpair_ip` over all `i₁, i₂` and apply `step4_within_group_far_sum_le` for each `P ∈ P_grp`!
  calc ∑ i₁ ∈ activeIdxA T v P_grp, ∑ i₂ ∈ (activeIdxA T v P_grp).filter (fun j => ¬ near i₁ j),
          ‖∫ p, F_cube i₁ p * starRingEnd ℂ (F_cube i₂ p) ∂μ_pol‖
      ≤ ∑ i₁ ∈ activeIdxA T v P_grp, ∑ i₂ ∈ (activeIdxA T v P_grp).filter (fun j => ¬ near i₁ j),
          ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
            ∑ P' ∈ P_grp.filter (fun P' => P' ∈ paramCube T v i₂),
              C_ip * C_unif ^ 2 * (P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16) :=
        Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun i₂ hi₂ => hpair_ip i₁ hi₁ i₂ hi₂
    _ = ∑ i₁ ∈ activeIdxA T v P_grp, ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
          C_ip * C_unif ^ 2 * ∑ i₂ ∈ (activeIdxA T v P_grp).filter (fun j => ¬ near i₁ j),
            ∑ P' ∈ P_grp.filter (fun P' => P' ∈ paramCube T v i₂),
              P.2 * P'.2 * (Real.sqrt T / ‖P'.1 - P.1‖) ^ 16 := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i₂ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i₁ ∈ activeIdxA T v P_grp, ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁),
          C_ip * C_unif ^ 2 * (1000 * P.2 ^ 2) := by
        refine Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hP_grp := (Finset.mem_filter.1 hP).1
        have hP_c := (Finset.mem_filter.1 hP).2
        have hfar_eq : ((activeIdxA T v P_grp).filter (fun j => ¬ near i₁ j)).biUnion
            (fun i₂ => P_grp.filter (fun P' => P' ∈ paramCube T v i₂)) =
            P_grp.filter (fun P' => ∃ c : Fin 3, 25 < |(cubeIdxA T v P').1 c - i₁.1 c|) := by
          ext P'
          simp only [Finset.mem_biUnion, Finset.mem_filter, activeIdxA, Finset.mem_image,
            mem_paramCube_iff_cubeIdxA hT_pos, near]
          constructor
          · rintro ⟨i₂, ⟨_, hnot⟩, hP', rfl⟩
            push Not at hnot
            obtain ⟨c, hc⟩ := hnot
            exact ⟨hP', c, by rw [abs_sub_comm]; exact hc⟩
          · rintro ⟨hP', c, hc⟩
            refine ⟨cubeIdxA T v P', ⟨⟨P', hP', rfl⟩, ?_⟩, hP', rfl⟩
            intro hall; have := hall c; rw [abs_sub_comm] at this; omega
        rw [← Finset.sum_biUnion (hdisj.subset (Finset.filter_subset _ _)), hfar_eq]
        exact step4_within_group_far_sum_le T hT_ge2 v P_grp hPrad hPcube i₁ P hP_grp hP_c
    _ = (1000 * C_ip * C_unif ^ 2) * ∑ P ∈ P_grp, P.2 ^ 2 := by
        have hsum_P : ∑ i₁ ∈ activeIdxA T v P_grp, ∑ P ∈ P_grp.filter (fun P => P ∈ paramCube T v i₁), P.2 ^ 2 =
            ∑ P ∈ P_grp, P.2 ^ 2 := by
          rw [← Finset.sum_biUnion hdisj, ← hpart]
        rw [← hsum_P, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ C_w1 * ∑ P ∈ P_grp, P.2 ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [C_w1]; linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Section E: Step 4b — Cross-Group `L^2` Orthogonality Across Radius Groups -/

set_option maxHeartbeats 1200000 in
/-- **Step 4b (Cross-Group `L²` Orthogonality)**:
Combines all active radius groups `l ∈ groups` (splitting into `bColorA` congruence classes)
using `eLpNorm_two_sq_finset_sum_le`, `l2_sq_sum_near_far_le`, `step4_cross_group_sum_le`,
`cross_group_ip_bound_shell_killed`, `cross_group_ip_bound_shell_delta`,
`nonstat_ip_bound_rho_large 16`, and `nonstat_ip_bound_D_large 16`. -/
lemma prop_6_3_step4_cross_group
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (hSphCount : ∀ (v_sp : Space 3) (T : ℝ) (Y : Space 3) (R : ℝ) (I : Finset (Fin 3 → ℤ)),
      0 < T → 22 * T ≤ R →
      (∀ idx ∈ I,
        let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (fun i => v_sp i + ((idx i : ℝ) + 1 / 2) * T)
        |‖x₀ - Y‖ - R| ≤ 20 * T) →
      (I.card : ℝ) ≤ 1600 * (R / T) ^ 2)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hc₀C₀ : c₀ < C₀)
    (C_unif C_kill_tot : ℝ) (hCunif : 1 ≤ C_unif) (hCkill : 0 < C_kill_tot) :
    ∃ C_cr1 C_cr2 : ℝ, 0 < C_cr1 ∧ 0 < C_cr2 ∧
      ∀ (e0 : ℕ) (groups : Finset ℕ) (v : Param 3)
        (P_grp : ℕ → Finset (Param 3)) (h_fin : ℕ → Param 3 → ℝ → Space 3 → ℂ),
        2 * 10 ^ 16 ≤ e0 →
        (∀ l ∈ groups,
          let T := (2 : ℝ) ^ (grpExpA e0 (l + 1))
          (∀ P ∈ P_grp l, (2 : ℝ) ^ (grpExpA e0 l) ≤ P.2 ∧ P.2 < T) ∧
          (∀ idx : (Fin 3 → ℤ) × ℤ,
            ((P_grp l |>.filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤ T ^ (1 + (1 : ℝ) / 100000)) ∧
          (∀ P ∈ P_grp l, ∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h_fin l P ρ u = 0) ∧
          (∀ P ∈ P_grp l, Assembly3DProp63L1.HasAmpBoundJ 82 (T ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)) C_unif (h_fin l P))) →
        (∀ l₁ ∈ groups, ∀ l₂ ∈ groups, l₁ < l₂ → l₁ % bColorA = l₂ % bColorA →
          let T₁ := (2 : ℝ) ^ (grpExpA e0 (l₁ + 1))
          ∀ P ∈ P_grp l₁, ∀ P' ∈ P_grp l₂,
            |‖P.1 - P'.1‖ - P'.2| ≤ 4 * T₁ →
            |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ T₁ ^ ((1 : ℝ) / 19) →
            ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
              ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * T₁ / Real.sqrt ‖P'.1 - P.1‖ →
              ‖h_fin l₁ P ρ w‖ ≤ C_kill_tot * T₁ ^ (-(40 : ℤ))) →
        (eLpNorm (fun p => ∑ l ∈ groups, ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p)
          2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
        ENNReal.ofReal (C_cr1 * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2) +
        ENNReal.ofReal C_cr2 *
          ∑ l ∈ groups,
            (eLpNorm (fun p => ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p)
              2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) := by
  obtain ⟨C_rho, hCrho, hRho⟩ := nonstat_ip_bound_rho_large 16 (c₀ / 2) (2 * C₀) (by linarith) (by linarith)
  obtain ⟨C_D, hCD, hD_ip⟩ := nonstat_ip_bound_D_large 16 (c₀ / 2) (2 * C₀) (by linarith) (by linarith)
  obtain ⟨C_mid, hCmid, hMid⟩ := cross_group_ip_bound_shell_delta hArch (c₀ / 2) (2 * C₀) (by linarith) (by linarith)
  obtain ⟨C_near, hCnear, hNear⟩ := cross_group_ip_bound_shell_killed hArch (c₀ / 2) (2 * C₀) (by linarith) (by linarith)
  let C_ip : ℝ := (C_rho + C_D + C_mid + C_near) * (C_unif ^ 2 + C_kill_tot * C_unif) + 1
  have hCip_pos : 0 < C_ip := by dsimp [C_ip]; positivity
  let C_cr1 : ℝ := (bColorA : ℝ) * (2 * 10 ^ 9 * C_ip) + 1
  let C_cr2 : ℝ := (bColorA : ℝ)
  have hbColor_pos : 0 < bColorA := by unfold bColorA; positivity
  refine ⟨C_cr1, C_cr2, by dsimp [C_cr1]; positivity, by dsimp [C_cr2]; exact_mod_cast hbColor_pos, ?_⟩
  intro e0 groups v P_grp h_fin he0 hGrp hKill
  let μ_pol : Measure (Metric.sphere (0 : Space 3) 1 × ℝ) := (volume : Measure (Space 3)).toSphere.prod volume
  let F_grp : ℕ → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun l p =>
    ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p
  have hF_mem : ∀ l ∈ groups, MemLp (F_grp l) 2 μ_pol := fun l hl =>
    memLp_two_finset_sum _ _ fun P hP =>
      (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_fin l P) ((hGrp l hl).2.2.2 P hP).2
        ((hGrp l hl).2.2.1 P hP)).2.2.2.2
  -- Split `groups` into the `bColorA` color classes `G_col c = groups.filter (· % bColorA = c)`
  let G_col : Fin bColorA → Finset ℕ := fun c => groups.filter (fun l => l % bColorA = c.1)
  have hcol_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin bColorA))) G_col := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.2 fun l h1 h2 => hne (Fin.ext ?_)
    rw [← (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
  have hcol_union : (Finset.univ : Finset (Fin bColorA)).biUnion G_col = groups := by
    ext l; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, G_col, Finset.mem_filter]
    constructor
    · rintro ⟨_, hl, _⟩; exact hl
    · intro hl; exact ⟨⟨l % bColorA, Nat.mod_lt l hbColor_pos⟩, hl, rfl⟩
  have hsum_col : (fun p => ∑ l ∈ groups, F_grp l p) = fun p => ∑ c : Fin bColorA, ∑ l ∈ G_col c, F_grp l p := by
    ext p; conv_lhs => rw [← hcol_union]
    exact Finset.sum_biUnion hcol_disj
  rw [hsum_col]
  have hCS := eLpNorm_two_sq_finset_sum_le μ_pol (Finset.univ : Finset (Fin bColorA))
    (fun c p => ∑ l ∈ G_col c, F_grp l p) fun c _ =>
      (memLp_two_finset_sum (G_col c) F_grp fun l hl => hF_mem l (Finset.mem_filter.1 hl).1).aestronglyMeasurable
  rw [Finset.card_univ, Fintype.card_fin] at hCS
  -- Bound each single color class `G_col c` using `l2_sq_sum_near_far_le` with `near l₁ l₂ ↔ l₁ = l₂`!
  have hcol_bd : ∀ c : Fin bColorA,
      (eLpNorm (fun p => ∑ l ∈ G_col c, F_grp l p) 2 μ_pol) ^ (2 : ℕ) ≤
        ENNReal.ofReal (2 * 10 ^ 9 * C_ip * ∑ l ∈ G_col c, ∑ P ∈ P_grp l, P.2 ^ 2) +
        ∑ l ∈ G_col c, (eLpNorm (F_grp l) 2 μ_pol) ^ (2 : ℕ) := by
    intro c
    have hnf := l2_sq_sum_near_far_le μ_pol (G_col c) F_grp
      (fun l hl => hF_mem l (Finset.mem_filter.1 hl).1) (fun l₁ l₂ => l₁ = l₂)
      (fun _ _ _ _ h => h.symm) 1 (fun l hl => by
        have : (G_col c).filter (fun l' => l = l') = {l} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hl, h.symm⟩⟩
        rw [this, Finset.card_singleton])
    simp only [Nat.cast_one, one_mul] at hnf
    rw [add_comm] at hnf
    refine hnf.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    -- Pair bound for `l₁ < l₂` in `G_col c`
    have hlt_pair : ∀ l₁ ∈ G_col c, ∀ l₂ ∈ G_col c, l₁ < l₂ →
        ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ ≤
          10 ^ 9 * C_ip * ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ)) * ∑ P' ∈ P_grp l₂, P'.2 ^ 2 := by
      intro l₁ hl₁ l₂ hl₂ h12
      have hl₁_g : l₁ ∈ groups := (Finset.mem_filter.1 hl₁).1
      have hl₂_g : l₂ ∈ groups := (Finset.mem_filter.1 hl₂).1
      have hmod_eq : l₁ % bColorA = l₂ % bColorA := ((Finset.mem_filter.1 hl₁).2).trans ((Finset.mem_filter.1 hl₂).2).symm
      set T₁ : ℝ := (2 : ℝ) ^ (grpExpA e0 (l₁ + 1))
      set T₂ : ℝ := (2 : ℝ) ^ (grpExpA e0 (l₂ + 1))
      have hT₁_ge100 : 100 ≤ T₁ := by
        have he1 : 10 ≤ grpExpA e0 (l₁ + 1) := le_trans (by norm_num) (le_trans he0 (grpExpA_ge_self e0 _))
        have h1 : (100 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        exact h1.trans (pow_le_pow_right₀ (by norm_num) he1)
      have hT₁_pos : 0 < T₁ := by linarith
      have hT₁_ge1 : 1 ≤ T₁ := by linarith
      have hsep_exp : 8 * grpExpA e0 (l₁ + 1) ≤ grpExpA e0 l₂ := by
        have hdiff_ge : l₁ + bColorA ≤ l₂ := by dsimp [bColorA] at hmod_eq ⊢; omega
        exact (grpExpA_color_sep e0 l₁).trans ((grpExpA_strictMono e0).monotone hdiff_ge)
      have hrad_tau : ∀ l ∈ groups, ∀ P ∈ P_grp l,
          ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ P.2 ∧ P.2 < (2 : ℝ) ^ (grpExpA e0 (l + 1)) := by
        intro l hl P hP
        refine ⟨?_, ((hGrp l hl).1 P hP).2⟩
        have hstep_t := grpExpA_step_tau he0 l
        have hle_2 : ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ (grpExpA e0 l) := by
          rw [← Real.rpow_natCast 2 (grpExpA e0 (l + 1)), ← Real.rpow_natCast 2 (grpExpA e0 l),
            ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hcast : ((grpExpA e0 (l + 1) * (10 ^ 16 - 1) : ℕ) : ℝ) ≤ ((grpExpA e0 l * 10 ^ 16 : ℕ) : ℝ) := by
            exact_mod_cast hstep_t
          push_cast at hcast; norm_num at hcast
          linarith
        exact hle_2.trans ((hGrp l hl).1 P hP).1
      have hT1_8_R' : ∀ P' ∈ P_grp l₂, T₁ ^ 8 ≤ P'.2 := by
        intro P' hP'
        have h1 : T₁ ^ 8 ≤ (2 : ℝ) ^ (grpExpA e0 l₂) := by
          dsimp [T₁]; rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ (by norm_num) hsep_exp
        exact h1.trans ((hGrp l₂ hl₂_g).1 P' hP').1
      -- Expand `∫ F_grp l₁ * conj (F_grp l₂)` and apply `step4_cross_group_sum_le` for each `P' ∈ P_grp l₂`!
      have hint_PP' : ∀ P ∈ P_grp l₁, ∀ P' ∈ P_grp l₂,
          Integrable (fun p => Assembly3DProp63L1.polarDensity P (h_fin l₁ P) p *
            starRingEnd ℂ (Assembly3DProp63L1.polarDensity P' (h_fin l₂ P') p)) μ_pol := fun P hP P' hP' =>
        ((polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_fin l₁ P) ((hGrp l₁ hl₁_g).2.2.2 P hP).2
          ((hGrp l₁ hl₁_g).2.2.1 P hP)).2.2.2.2).integrable_mul
          (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
            (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P' (h_fin l₂ P') ((hGrp l₂ hl₂_g).2.2.2 P' hP').2
              ((hGrp l₂ hl₂_g).2.2.1 P' hP')).2.2.2.2)
      have hexp : ∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol =
          ∑ P' ∈ P_grp l₂, ∑ P ∈ P_grp l₁,
            ipPolar (Assembly3DProp63L1.polarDensity P (h_fin l₁ P)) (Assembly3DProp63L1.polarDensity P' (h_fin l₂ P')) := by
        dsimp [F_grp]
        have hfn : (fun p => (∑ P ∈ P_grp l₁, Assembly3DProp63L1.polarDensity P (h_fin l₁ P) p) *
            starRingEnd ℂ (∑ P' ∈ P_grp l₂, Assembly3DProp63L1.polarDensity P' (h_fin l₂ P') p)) =
            fun p => ∑ P' ∈ P_grp l₂, ∑ P ∈ P_grp l₁,
              Assembly3DProp63L1.polarDensity P (h_fin l₁ P) p *
                starRingEnd ℂ (Assembly3DProp63L1.polarDensity P' (h_fin l₂ P') p) := by
          ext p; rw [map_sum, Finset.sum_mul]
          rw [Finset.sum_congr rfl fun P _ => Finset.mul_sum _ _ _]
          exact Finset.sum_comm
        rw [hfn, integral_finset_sum _ fun P' hP' => integrable_finset_sum _ fun P hP => hint_PP' P hP P' hP']
        refine Finset.sum_congr rfl fun P' hP' => ?_
        rw [integral_finset_sum _ fun P hP => hint_PP' P hP P' hP']
        rfl
      rw [hexp]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P' hP' => (norm_sum_le _ _).trans ?_
      have hR' : T₁ ^ 8 ≤ P'.2 := hT1_8_R' P' hP'
      have hP'_pos : 0 < P'.2 := lt_of_lt_of_le (pow_pos hT₁_pos 8) hR'
      have hT1_le_T2 : T₁ ≤ T₂ := pow_le_pow_right₀ (by norm_num) ((grpExpA_strictMono e0).monotone (by omega))
      set A₂ : ℝ := T₂ ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)
      have hA1_le_A2 : T₁ ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2) ≤ A₂ :=
        Real.rpow_le_rpow hT₁_pos.le hT1_le_T2 (by norm_num)
      have hA2_ge1 : 1 ≤ A₂ := Real.one_le_rpow (le_trans hT₁_ge1 hT1_le_T2) (by norm_num)
      have hA2_le_sqR' : A₂ ≤ Real.sqrt P'.2 := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg P'.2)
        rw [Real.sq_sqrt hP'_pos.le]
        dsimp [A₂]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_trans hT₁_pos.le hT1_le_T2),
          show (1 - (1 : ℝ) / 10 ^ 16) / 2 * (2 : ℕ) = 1 - (1 : ℝ) / 10 ^ 16 by ring]
        exact (hrad_tau l₂ hl₂_g P' hP').1
      have hamp_P : ∀ P ∈ P_grp l₁, Assembly3DProp63L1.HasAmpBoundJ 82 A₂ C_unif (h_fin l₁ P) := fun P hP =>
        hasAmpBoundJ_mono le_rfl (by positivity) hA1_le_A2 (by linarith) le_rfl ((hGrp l₁ hl₁_g).2.2.2 P hP)
      have hamp_P' : Assembly3DProp63L1.HasAmpBoundJ 82 A₂ C_unif (h_fin l₂ P') := (hGrp l₂ hl₂_g).2.2.2 P' hP'
      -- Apply `step4_cross_group_sum_le`!
      refine (step4_cross_group_sum_le hSphCount T₁ hT₁_ge100 v (P_grp l₁)
        (hrad_tau l₁ hl₁_g) (hGrp l₁ hl₁_g).2.1 P'.1 P'.2 C_ip hR' hCip_pos.le
        (fun P => ‖ipPolar (Assembly3DProp63L1.polarDensity P (h_fin l₁ P)) (Assembly3DProp63L1.polarDensity P' (h_fin l₂ P'))‖)
        (fun _ _ => norm_nonneg _) ?_ ?_ ?_ ?_).trans (le_of_eq (by ring))
      · -- Region 1: Near shell `|‖P.1 - P'.1‖ - P'.2| ≤ 4 * T₁`
        intro P hP hnear_sh
        have hP_pos : 0 < P.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT₁_pos _) (hrad_tau l₁ hl₁_g P hP).1
        have hP_lt : P.2 < T₁ := (hrad_tau l₁ hl₁_g P hP).2
        have h100T : 100 * T₁ ≤ P'.2 := by
          have h1 : (100 : ℝ) ≤ T₁ ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ T₁) 7)
          nlinarith [show T₁ * T₁ ^ 7 = T₁ ^ 8 by ring]
        have hD_lo : P'.2 / 2 ≤ ‖P'.1 - P.1‖ := by rw [norm_sub_rev]; linarith [(abs_le.1 hnear_sh).1]
        have hD_hi : ‖P'.1 - P.1‖ ≤ 2 * P'.2 := by rw [norm_sub_rev]; linarith [(abs_le.1 hnear_sh).2]
        have hA2_sq2D : A₂ ≤ Real.sqrt (2 * ‖P'.1 - P.1‖) :=
          hA2_le_sqR'.trans (Real.sqrt_le_sqrt (by linarith))
        by_cases hΔ : |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ T₁ ^ ((1 : ℝ) / 19)
        · -- Killed cap (`cross_group_ip_bound_shell_killed`)!
          have h1 := hNear T₁ P P' A₂ C_unif C_unif (C_kill_tot * T₁ ^ (-(40 : ℤ))) (h_fin l₁ P) (h_fin l₂ P')
            hT₁_ge100 hR' hP_pos hP_lt hD_lo hD_hi hA2_ge1 hA2_sq2D (by linarith) (by linarith) (by positivity)
            ((hGrp l₁ hl₁_g).2.2.1 P hP) ((hGrp l₂ hl₂_g).2.2.1 P' hP')
            (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) le_rfl (by linarith) le_rfl (hamp_P P hP))
            (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) le_rfl (by linarith) le_rfl hamp_P')
            (hKill l₁ hl₁_g l₂ hl₂_g h12 hmod_eq P hP P' hP' hnear_sh hΔ)
          refine h1.trans ?_
          have hT38 : T₁ ^ (-(40 : ℤ)) * T₁ ^ 2 ≤ T₁ ^ (-2 - (1 : ℝ) / 100) := by
            rw [← Real.rpow_intCast T₁ (-40),
              show T₁ ^ 2 = T₁ ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
              ← Real.rpow_add hT₁_pos]
            exact Real.rpow_le_rpow_of_exponent_le hT₁_ge1 (by norm_num)
          have hT14 : T₁ ^ (-(14 : ℤ)) ≤ T₁ ^ (-2 - (1 : ℝ) / 100) := by
            rw [← Real.rpow_intCast T₁ (-14)]
            exact Real.rpow_le_rpow_of_exponent_le hT₁_ge1 (by norm_num)
          have hC_le : C_near * (C_kill_tot * C_unif + C_unif ^ 2) ≤ C_ip := by
            dsimp [C_ip]; nlinarith [hCrho, hCD, hCmid, hCnear, hCkill, hCunif, sq_nonneg C_unif, mul_nonneg hCkill.le (by linarith : 0 ≤ C_unif)]
          calc C_near * P.2 * (C_kill_tot * T₁ ^ (-(40 : ℤ)) * C_unif * T₁ ^ 2 + C_unif * C_unif * T₁ ^ (-(14 : ℤ)))
              = C_near * P.2 * (C_kill_tot * C_unif * (T₁ ^ (-(40 : ℤ)) * T₁ ^ 2) + C_unif ^ 2 * T₁ ^ (-(14 : ℤ))) := by ring
            _ ≤ C_near * P.2 * (C_kill_tot * C_unif * T₁ ^ (-2 - (1 : ℝ) / 100) + C_unif ^ 2 * T₁ ^ (-2 - (1 : ℝ) / 100)) :=
                mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_left hT38 (by positivity))
                  (mul_le_mul_of_nonneg_left hT14 (sq_nonneg _))) (by positivity)
            _ = (C_near * (C_kill_tot * C_unif + C_unif ^ 2)) * (P.2 * T₁ ^ (-2 - (1 : ℝ) / 100)) := by ring
            _ ≤ C_ip * (P.2 * T₁ ^ (-2 - (1 : ℝ) / 100)) := mul_le_mul_of_nonneg_right hC_le (by positivity)
            _ = C_ip * P.2 * T₁ ^ (-2 - (1 : ℝ) / 100) := by ring
        · -- Non-killed near shell `Δ > T₁^(1/19)` (`cross_group_ip_bound_shell_delta`)!
          push Not at hΔ
          have h1 := hMid P P' A₂ C_unif C_unif (h_fin l₁ P) (h_fin l₂ P') hP_pos hP'_pos (by linarith)
            hD_lo hD_hi (by linarith) hA2_ge1 hA2_sq2D (by linarith) (by linarith)
            ((hGrp l₁ hl₁_g).2.2.1 P hP) ((hGrp l₂ hl₂_g).2.2.1 P' hP') (hamp_P P hP) hamp_P'
          refine h1.trans ?_
          have hpow40 : (1 + |P'.2 - P.2 - ‖P'.1 - P.1‖|) ^ (-(40 : ℤ)) ≤ T₁ ^ (-2 - (1 : ℝ) / 100) := by
            have hge : T₁ ^ ((1 : ℝ) / 19) ≤ 1 + |P'.2 - P.2 - ‖P'.1 - P.1‖| := by linarith
            rw [← Real.rpow_intCast _ (-40)]
            calc (1 + |P'.2 - P.2 - ‖P'.1 - P.1‖|) ^ ((-40 : ℤ) : ℝ)
                ≤ (T₁ ^ ((1 : ℝ) / 19)) ^ ((-40 : ℤ) : ℝ) :=
                  Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT₁_pos _) hge (by norm_num)
              _ = T₁ ^ (((1 : ℝ) / 19) * ((-40 : ℤ) : ℝ)) := (Real.rpow_mul hT₁_pos.le _ _).symm
              _ ≤ T₁ ^ (-2 - (1 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hT₁_ge1 (by norm_num)
          have hC_le : C_mid * C_unif ^ 2 ≤ C_ip := by
            dsimp [C_ip]; nlinarith [hCrho, hCD, hCmid, hCnear, hCkill, hCunif, sq_nonneg C_unif, mul_nonneg hCkill.le (by linarith : 0 ≤ C_unif)]
          calc C_mid * P.2 * C_unif * C_unif * (1 + |P'.2 - P.2 - ‖P'.1 - P.1‖|) ^ (-(40 : ℤ))
              = (C_mid * C_unif ^ 2) * P.2 * (1 + |P'.2 - P.2 - ‖P'.1 - P.1‖|) ^ (-(40 : ℤ)) := by ring
            _ ≤ C_ip * P.2 * T₁ ^ (-2 - (1 : ℝ) / 100) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC_le hP_pos.le) hpow40 (by positivity) (by positivity)
      · -- Region 2: Mid shell `R'/2 ≤ D ≤ 2 R' ∧ 4 T₁ < |D - R'|` (`cross_group_ip_bound_shell_delta`)
        intro P hP hD_lo hD_hi _
        have hP_pos : 0 < P.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT₁_pos _) (hrad_tau l₁ hl₁_g P hP).1
        have hP_lt : P.2 < T₁ := (hrad_tau l₁ hl₁_g P hP).2
        have h100T : 100 * T₁ ≤ P'.2 := by
          have h1 : (100 : ℝ) ≤ T₁ ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ T₁) 7)
          nlinarith [show T₁ * T₁ ^ 7 = T₁ ^ 8 by ring]
        rw [norm_sub_rev P.1 P'.1] at hD_lo hD_hi
        have h1 := hMid P P' A₂ C_unif C_unif (h_fin l₁ P) (h_fin l₂ P') hP_pos hP'_pos (by linarith)
          hD_lo hD_hi (by linarith) hA2_ge1 (hA2_le_sqR'.trans (Real.sqrt_le_sqrt (by linarith)))
          (by linarith) (by linarith)
          ((hGrp l₁ hl₁_g).2.2.1 P hP) ((hGrp l₂ hl₂_g).2.2.1 P' hP') (hamp_P P hP) hamp_P'
        rw [norm_sub_rev P'.1 P.1] at h1
        have hC_le : C_mid * C_unif ^ 2 ≤ C_ip := by
          dsimp [C_ip]; nlinarith [hCrho, hCD, hCmid, hCnear, hCkill, hCunif, sq_nonneg C_unif, mul_nonneg hCkill.le (by linarith : 0 ≤ C_unif)]
        calc _ ≤ (C_mid * C_unif ^ 2) * (P.2 * (1 + |P'.2 - P.2 - ‖P.1 - P'.1‖|) ^ (-(40 : ℤ))) :=
              h1.trans (le_of_eq (by ring))
          _ ≤ C_ip * (P.2 * (1 + |P'.2 - P.2 - ‖P.1 - P'.1‖|) ^ (-(40 : ℤ))) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = C_ip * P.2 * (1 + |P'.2 - P.2 - ‖P.1 - P'.1‖|) ^ (-(40 : ℤ)) := by ring
      · -- Region 3: Interior `‖P.1 - P'.1‖ < R'/2` (`nonstat_ip_bound_rho_large 16`)
        intro P hP hD_lt
        have hP_pos : 0 < P.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT₁_pos _) (hrad_tau l₁ hl₁_g P hP).1
        have hP_lt : P.2 < T₁ := (hrad_tau l₁ hl₁_g P hP).2
        have h100T : 100 * T₁ ≤ P'.2 := by
          have h1 : (100 : ℝ) ≤ T₁ ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ T₁) 7)
          nlinarith [show T₁ * T₁ ^ 7 = T₁ ^ 8 by ring]
        rw [norm_sub_rev P.1 P'.1] at hD_lt
        have h1 := hRho P P' A₂ C_unif C_unif (h_fin l₁ P) (h_fin l₂ P') hP_pos hP'_pos hA2_ge1
          (by linarith) (by linarith) (by linarith) (by linarith)
          ((hGrp l₁ hl₁_g).2.2.1 P hP) ((hGrp l₂ hl₂_g).2.2.1 P' hP')
          (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) le_rfl (by linarith) le_rfl (hamp_P P hP))
          (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) le_rfl (by linarith) le_rfl hamp_P')
        have hC_le : C_rho * C_unif ^ 2 ≤ C_ip := by
          dsimp [C_ip]; nlinarith [hCrho, hCD, hCmid, hCnear, hCkill, hCunif, sq_nonneg C_unif, mul_nonneg hCkill.le (by linarith : 0 ≤ C_unif)]
        calc _ ≤ (C_rho * C_unif ^ 2) * (P.2 * P'.2 * (P'.2 - P.2) ^ (-(16 : ℤ))) :=
              h1.trans (le_of_eq (by ring))
          _ ≤ C_ip * (P.2 * P'.2 * (P'.2 - P.2) ^ (-(16 : ℤ))) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = C_ip * P.2 * P'.2 * (P'.2 - P.2) ^ (-(16 : ℤ)) := by ring
      · -- Region 4: Exterior `2 R' < ‖P.1 - P'.1‖` (`nonstat_ip_bound_D_large 16`)
        intro P hP hD_gt
        have hP_pos : 0 < P.2 := lt_of_lt_of_le (Real.rpow_pos_of_pos hT₁_pos _) (hrad_tau l₁ hl₁_g P hP).1
        have hP_lt : P.2 < T₁ := (hrad_tau l₁ hl₁_g P hP).2
        have h100T : 100 * T₁ ≤ P'.2 := by
          have h1 : (100 : ℝ) ≤ T₁ ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ T₁) 7)
          nlinarith [show T₁ * T₁ ^ 7 = T₁ ^ 8 by ring]
        rw [norm_sub_rev P.1 P'.1] at hD_gt
        have h2diff : 2 * |P'.2 - P.2| ≤ ‖P'.1 - P.1‖ := by
          rw [abs_of_pos (by linarith)]; linarith
        have h1 := hD_ip P P' (Real.sqrt P'.2) C_unif C_unif (h_fin l₁ P) (h_fin l₂ P') hP_pos hP'_pos
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)) (by linarith) (by linarith)
          (by linarith) h2diff ((hGrp l₁ hl₁_g).2.2.1 P hP) ((hGrp l₂ hl₂_g).2.2.1 P' hP')
          (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) hA2_le_sqR' (by linarith) le_rfl (hamp_P P hP))
          (hasAmpBoundJ_mono (by norm_num : 16 ≤ 82) (by positivity) hA2_le_sqR' (by linarith) le_rfl hamp_P')
        rw [norm_sub_rev P'.1 P.1] at h1
        have hC_le : C_D * C_unif ^ 2 ≤ C_ip := by
          dsimp [C_ip]; nlinarith [hCrho, hCD, hCmid, hCnear, hCkill, hCunif, sq_nonneg C_unif, mul_nonneg hCkill.le (by linarith : 0 ≤ C_unif)]
        calc _ ≤ (C_D * C_unif ^ 2) * (P.2 * P'.2 * (Real.sqrt P'.2 / ‖P.1 - P'.1‖) ^ 16) :=
              h1.trans (le_of_eq (by ring))
          _ ≤ C_ip * (P.2 * P'.2 * (Real.sqrt P'.2 / ‖P.1 - P'.1‖) ^ 16) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = C_ip * P.2 * P'.2 * (Real.sqrt P'.2 / ‖P.1 - P'.1‖) ^ 16 := by ring
    -- Split `l₁ ≠ l₂` into `l₁ < l₂` and `l₂ < l₁` (by conjugate symmetry of inner product!)
    have hsym_ip : ∀ l₁ l₂, ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ =
        ‖∫ p, F_grp l₂ p * starRingEnd ℂ (F_grp l₁ p) ∂μ_pol‖ := by
      intro l₁ l₂
      have hconj : (∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol) =
          starRingEnd ℂ (∫ p, F_grp l₂ p * starRingEnd ℂ (F_grp l₁ p) ∂μ_pol) := by
        rw [← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp [mul_comm]
      rw [hconj, Complex.norm_conj]
    have hsplit_off : ∑ l₁ ∈ G_col c, ∑ l₂ ∈ (G_col c).filter (fun l₂ => ¬ l₁ = l₂),
        ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ =
        2 * ∑ l₁ ∈ G_col c, ∑ l₂ ∈ (G_col c).filter (fun l₂ => l₁ < l₂),
          ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ := by
      have h1 : ∀ l₁ ∈ G_col c,
          ∑ l₂ ∈ (G_col c).filter (fun l₂ => ¬ l₁ = l₂), ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ =
          (∑ l₂ ∈ (G_col c).filter (fun l₂ => l₁ < l₂), ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖) +
          ∑ l₂ ∈ (G_col c).filter (fun l₂ => l₂ < l₁), ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ := by
        intro l₁ _
        have hun : (G_col c).filter (fun l₂ => ¬ l₁ = l₂) =
            (G_col c).filter (fun l₂ => l₁ < l₂) ∪ (G_col c).filter (fun l₂ => l₂ < l₁) := by
          ext l₂; simp only [Finset.mem_filter, Finset.mem_union]; constructor
          · rintro ⟨h, hne⟩; rcases lt_or_gt_of_ne hne with hlt | hgt; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, hgt⟩
          · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
        have hdj : Disjoint ((G_col c).filter (fun l₂ => l₁ < l₂)) ((G_col c).filter (fun l₂ => l₂ < l₁)) :=
          Finset.disjoint_left.2 fun _ h1 h2 => by have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        rw [hun, Finset.sum_union hdj]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have hswap : ∑ l₁ ∈ G_col c, ∑ l₂ ∈ (G_col c).filter (fun l₂ => l₂ < l₁),
            ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ =
          ∑ l₁ ∈ G_col c, ∑ l₂ ∈ (G_col c).filter (fun l₂ => l₁ < l₂),
            ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖ := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by split_ifs <;> simp [hsym_ip]
      rw [hswap]; ring
    rw [hsplit_off]
    -- Geometric series `∑ l₁ ∈ G_col c, ((2 : ℝ) ^ grpExpA e0 (l₁ + 1))^(-2) ≤ 1`!
    have hgeom_T : ∑ l₁ ∈ G_col c, ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ)) ≤ 1 := by
      let L_max : ℕ := (G_col c).sup id
      have hsub : G_col c ⊆ Finset.range (L_max + 1) := fun l hl =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))
      have hterm : ∀ l : ℕ, ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(2 : ℤ)) ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l := by
        intro l
        have hge : 1 + l ≤ grpExpA e0 (l + 1) := by have := grpExpA_ge_add e0 (l + 1); omega
        rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, mul_comm (grpExpA e0 (l + 1)) 2]
        have h1 : ((2 : ℝ) ^ (2 * (1 + l)))⁻¹ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l := by
          rw [mul_add, pow_add, mul_inv, show (2 : ℝ) ^ (2 * 1) = 4 by norm_num,
            show (2 : ℝ) ^ (2 * l) = (4 : ℝ) ^ l by rw [pow_mul]; norm_num, ← inv_pow, one_div]
        refine le_trans ?_ h1
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hsum_r : ∀ n : ℕ, ∑ l ∈ Finset.range n, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l ≤ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ']
          simp only [pow_zero, mul_one]
          have hfac : ∑ i ∈ Finset.range k, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (i + 1) =
              (1 / 4 : ℝ) * ∑ i ∈ Finset.range k, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
          rw [hfac]; linarith
      calc ∑ l₁ ∈ G_col c, ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ))
          ≤ ∑ l₁ ∈ Finset.range (L_max + 1), ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ l₁ ∈ Finset.range (L_max + 1), (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ l₁ := Finset.sum_le_sum fun l _ => hterm l
        _ ≤ 1 := hsum_r (L_max + 1)
    calc 2 * ∑ l₁ ∈ G_col c, ∑ l₂ ∈ (G_col c).filter (fun l₂ => l₁ < l₂),
            ‖∫ p, F_grp l₁ p * starRingEnd ℂ (F_grp l₂ p) ∂μ_pol‖
        ≤ 2 * ∑ l₁ ∈ G_col c, ∑ l₂ ∈ (G_col c).filter (fun l₂ => l₁ < l₂),
            10 ^ 9 * C_ip * ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ)) * ∑ P' ∈ P_grp l₂, P'.2 ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun l₂ hl₂ =>
            hlt_pair l₁ hl₁ l₂ (Finset.mem_filter.1 hl₂).1 (Finset.mem_filter.1 hl₂).2) zero_le_two
      _ ≤ 2 * ∑ l₁ ∈ G_col c, ∑ l₂ ∈ G_col c,
            10 ^ 9 * C_ip * ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ)) * ∑ P' ∈ P_grp l₂, P'.2 ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l₁ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) zero_le_two
      _ = 2 * 10 ^ 9 * C_ip * (∑ l₁ ∈ G_col c, ((2 : ℝ) ^ (grpExpA e0 (l₁ + 1))) ^ (-(2 : ℤ))) *
            ∑ l₂ ∈ G_col c, ∑ P' ∈ P_grp l₂, P'.2 ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 2 * 10 ^ 9 * C_ip * 1 * ∑ l₂ ∈ G_col c, ∑ P' ∈ P_grp l₂, P'.2 ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_T (by positivity))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = 2 * 10 ^ 9 * C_ip * ∑ l ∈ G_col c, ∑ P ∈ P_grp l, P.2 ^ 2 := by ring
  -- Sum `hcol_bd` over all `c : Fin bColorA`!
  refine hCS.trans ?_
  calc (bColorA : ℝ≥0∞) * ∑ c : Fin bColorA, (eLpNorm (fun p => ∑ l ∈ G_col c, F_grp l p) 2 μ_pol) ^ (2 : ℕ)
      ≤ (bColorA : ℝ≥0∞) * ∑ c : Fin bColorA,
          (ENNReal.ofReal (2 * 10 ^ 9 * C_ip * ∑ l ∈ G_col c, ∑ P ∈ P_grp l, P.2 ^ 2) +
           ∑ l ∈ G_col c, (eLpNorm (F_grp l) 2 μ_pol) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcol_bd c) zero_le
    _ = (bColorA : ℝ≥0∞) * (∑ c : Fin bColorA, ENNReal.ofReal (2 * 10 ^ 9 * C_ip * ∑ l ∈ G_col c, ∑ P ∈ P_grp l, P.2 ^ 2)) +
        (bColorA : ℝ≥0∞) * ∑ c : Fin bColorA, ∑ l ∈ G_col c, (eLpNorm (F_grp l) 2 μ_pol) ^ (2 : ℕ) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ ENNReal.ofReal (C_cr1 * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2) +
        ENNReal.ofReal C_cr2 * ∑ l ∈ groups, (eLpNorm (F_grp l) 2 μ_pol) ^ (2 : ℕ) := by
        have hsum_L2 : ∑ c : Fin bColorA, ∑ l ∈ G_col c, (eLpNorm (F_grp l) 2 μ_pol) ^ (2 : ℕ) =
            ∑ l ∈ groups, (eLpNorm (F_grp l) 2 μ_pol) ^ (2 : ℕ) := by
          rw [← Finset.sum_biUnion hcol_disj, hcol_union]
        have hsum_M : ∑ c : Fin bColorA, ∑ l ∈ G_col c, ∑ P ∈ P_grp l, P.2 ^ 2 =
            ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2 := by
          rw [← Finset.sum_biUnion hcol_disj, hcol_union]
        rw [hsum_L2]
        refine add_le_add ?_ (le_of_eq (by dsimp [C_cr2]; rw [ENNReal.ofReal_natCast]))
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          ← Finset.mul_sum, hsum_M, ← ENNReal.ofReal_natCast bColorA,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : (bColorA : ℝ) * (2 * 10 ^ 9 * C_ip) ≤ C_cr1 := by dsimp [C_cr1]; linarith
        calc (bColorA : ℝ) * (2 * 10 ^ 9 * C_ip * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2)
            = ((bColorA : ℝ) * (2 * 10 ^ 9 * C_ip)) * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2 := by ring
          _ ≤ C_cr1 * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2 :=
              mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Section F: Master Assembly Theorem (`prop_6_3_global_L2_assembly_core`) -/

/-- Covering a single shifted `H`-cube by `2^4 = 16` half-cubes (each contained in a ball of
radius `H`) gives `S_par.card ≤ 16 * K * H` from `FrostmanBallBound K H S_par`. -/
private lemma paramCube_card_le_of_frostman {K H : ℝ} {v : Param 3} {idx : (Fin 3 → ℤ) × ℤ}
    {S_par : Finset (Param 3)} (hK : 0 ≤ K) (hH1 : 1 ≤ H)
    (hS_cube : ∀ P ∈ S_par, P ∈ paramCube H v idx)
    (hFrost : FrostmanBallBound K H S_par) :
    (S_par.card : ℝ) ≤ 16 * K * H := by
  have hH_pos : 0 < H := by linarith
  let corners : Finset ((Fin 3 → Fin 2) × Fin 2) := Finset.univ
  let subCen : ((Fin 3 → Fin 2) × Fin 2) → Param 3 := fun b =>
    ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun i => v.1 i + ((idx.1 i : ℝ) + ((b.1 i : ℕ) : ℝ) / 2 + 1 / 4) * H),
      v.2 + ((idx.2 : ℝ) + ((b.2 : ℕ) : ℝ) / 2 + 1 / 4) * H)
  have hcover : S_par ⊆ corners.biUnion fun b => S_par.filter (fun P => euclidParamNorm (P - subCen b) < H) := by
    intro P hP
    have hPc := hS_cube P hP
    let b : (Fin 3 → Fin 2) × Fin 2 :=
      (fun i => if P.1 i < v.1 i + ((idx.1 i : ℝ) + 1 / 2) * H then 0 else 1,
       if P.2 < v.2 + ((idx.2 : ℝ) + 1 / 2) * H then 0 else 1)
    refine Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_filter.2 ⟨hP, ?_⟩⟩
    have hsp : ∀ i : Fin 3, |P.1 i - (subCen b).1 i| ≤ H / 4 := fun i => by
      have hi := hPc.1 i
      have hci : (subCen b).1 i = v.1 i + ((idx.1 i : ℝ) + ((b.1 i : ℕ) : ℝ) / 2 + 1 / 4) * H := rfl
      rw [hci]; dsimp [b]; split_ifs with hlt <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
    have hrad : |P.2 - (subCen b).2| ≤ H / 4 := by
      have hr := hPc.2
      have hcr : (subCen b).2 = v.2 + ((idx.2 : ℝ) + ((b.2 : ℕ) : ℝ) / 2 + 1 / 4) * H := rfl
      rw [hcr]; dsimp [b]; split_ifs with hlt <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith
    unfold euclidParamNorm
    have hsp_sq : ‖P.1 - (subCen b).1‖ ^ 2 ≤ 3 * (H / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      have h0 : (P.1 0 - (subCen b).1 0) ^ 2 ≤ (H / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsp 0) 2
      have h1 : (P.1 1 - (subCen b).1 1) ^ 2 ≤ (H / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsp 1) 2
      have h2 : (P.1 2 - (subCen b).1 2) ^ 2 ≤ (H / 4) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsp 2) 2
      linarith
    have hrad_sq : (P.2 - (subCen b).2) ^ 2 ≤ (H / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrad 2
    have hsum : ‖P.1 - (subCen b).1‖ ^ 2 + (P.2 - (subCen b).2) ^ 2 < H ^ 2 := by nlinarith [sq_pos_of_pos hH_pos]
    have hsq := Real.sqrt_lt_sqrt (by positivity) hsum
    rwa [Real.sqrt_sq hH_pos.le] at hsq
  have hnat : S_par.card ≤ ∑ b ∈ corners, (S_par.filter (fun P => euclidParamNorm (P - subCen b) < H)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hreal : (S_par.card : ℝ) ≤ ∑ b ∈ corners, ((S_par.filter (fun P => euclidParamNorm (P - subCen b) < H)).card : ℝ) := by
    exact_mod_cast hnat
  calc (S_par.card : ℝ)
      ≤ ∑ _b ∈ corners, (K * H) := hreal.trans (Finset.sum_le_sum fun b _ => hFrost (subCen b) H hH1 le_rfl)
    _ = (corners.card : ℝ) * (K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 16 * K * H := by
        dsimp [corners]; rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        norm_num; ring

set_option maxHeartbeats 2400000 in
/-- **Master Theorem (`prop_6_3_global_L2_assembly_core`)**:
Full Proposition 6.3 (`prop:d3-assembly`) in `d = 3`, combining Step 1 (radius groups, dyadic
chains, random grid shift), Steps 2 & 3 (chain phase-space deletion + top-scale wide contact),
and Step 4 (within-group and cross-group `L²` orthogonality). -/
theorem prop_6_3_global_L2_assembly_core
    (hArch : ∀ (e₁ e₂ ν : Space 3),
      ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖ν‖ = 1 →
      inner ℝ e₁ e₂ = 0 → inner ℝ e₁ ν = 0 → inner ℝ e₂ ν = 0 →
      ∀ (f : Space 3 → ℂ), Continuous f →
        (∫ ω_sph : Metric.sphere (0 : Space 3) 1, f (ω_sph : Space 3) ∂(volume : Measure (Space 3)).toSphere) =
        ∫ u in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          f (u • ν + Real.sqrt (1 - u ^ 2) • (Real.cos φ • e₁ + Real.sin φ • e₂)))
    (hChildDel : ∃ C_del : ℝ, 0 < C_del ∧
      ∀ {ι : Type} [DecidableEq ι]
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
            C_del * N * H ^ ((9 : ℝ) / 10))
    (hSphCount : ∀ (v_sp : Space 3) (T : ℝ) (Y : Space 3) (R : ℝ) (I : Finset (Fin 3 → ℤ)),
      0 < T → 22 * T ≤ R →
      (∀ idx ∈ I,
        let x₀ : Space 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (fun i => v_sp i + ((idx i : ℝ) + 1 / 2) * T)
        |‖x₀ - Y‖ - R| ≤ 20 * T) →
      (I.card : ℝ) ≤ 1600 * (R / T) ^ 2)
    (hWideDel : ∃ C_wide : ℝ, 0 < C_wide ∧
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
          C_wide * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)))
    (hMaxSep : ∀ (A : ℝ), 2 ≤ A → ∃ Θ : Finset (Space 3), IsMaximalSeparated (1 / A) Θ)
    (hShift : ∀ (P_all : Finset (Param 3)) (T_max : ℕ), 0 < T_max →
      ∀ (γ B_prob : ℝ), 0 < γ → γ < 1 → 0 ≤ B_prob →
      ∀ (scalesFor : Param 3 → Finset ℕ),
        (∀ P ∈ P_all, ∀ a ∈ scalesFor P, 2 ^ a ∣ T_max) →
        (∀ P ∈ P_all, ∀ a ∈ scalesFor P, 4 ≤ ((2 : ℝ) ^ a) ^ (1 - γ)) →
        (∀ P ∈ P_all, ∑ a ∈ scalesFor P, ((2 : ℝ) ^ a) ^ (-γ) ≤ B_prob) →
        ∃ (v : Param 3) (P_ret : Finset (Param 3)),
          P_ret ⊆ P_all ∧
          (∑ P ∈ P_all \ P_ret, P.2 ^ 2) ≤ 16 * B_prob * ∑ P ∈ P_all, P.2 ^ 2 ∧
          ∀ P ∈ P_ret, ∀ a ∈ scalesFor P, ∀ (Q : Param 3) (idx : (Fin 3 → ℤ) × ℤ),
            P ∈ paramCube ((2 : ℝ) ^ a) v idx → Q ∉ paramCube ((2 : ℝ) ^ a) v idx →
            ((2 : ℝ) ^ a) ^ (1 - γ) ≤ euclidParamNorm (P - Q))
    (hParFrost : ∀ (U H : ℝ) (n_lo : ℕ) (scales_g : Finset ℕ) (S : ℕ → Finset (Param 3))
      (v : Param 3) (idx : (Fin 3 → ℤ) × ℤ),
      0 ≤ U → 0 < H → H < (2 : ℝ) ^ n_lo →
      (∀ m ∈ scales_g, n_lo ≤ m) →
      (∀ m ∈ scales_g,
        (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
        FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) →
      FrostmanBallBound (4 * U) H ((scales_g.biUnion S).filter (fun P => P ∈ paramCube H v idx)))
    (hSliceBall : ∀ (U : ℝ) (m : ℕ) (S_m : Finset (Param 3)),
      0 ≤ U →
      (∀ P ∈ S_m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) →
      FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) S_m →
      ∀ (x : Param 3) (h : ℝ), 1 ≤ h →
        ((S_m.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
          3000 * U * (max 1 (h / (2 : ℝ) ^ m)) ^ 2 * h)
    (hPolarL2 : ∀ (g : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ),
      (∀ ω_sph ρ, ρ ≤ 0 → g (ω_sph, ρ) = 0) →
      Measurable g →
      Integrable (Assembly3DProp63L1.polarToFreq g) volume →
      MemLp (Assembly3DProp63L1.polarToFreq g) 2 volume →
      eLpNorm (Assembly3DProp63L1.polarInvFourier g) 2 volume =
        eLpNorm g 2 ((volume : Measure (Space 3)).toSphere.prod volume))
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
            (∀ P ∈ P_ret, Assembly3DProp63L1.HasAmpBoundJ 101000000000 (((2 : ℝ) ^ (X_exp i)) ^ ((1 : ℝ) / 2)) 1 (h_amp P)) →
            ∃ (g_tilde : Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ),
              (∀ P ∈ P_ret, ∀ ω_sph ρ, ρ ≤ 0 → g_tilde P (ω_sph, ρ) = 0) ∧
              (∀ P ∈ P_ret, Measurable (g_tilde P)) ∧
              (∀ P ∈ P_ret, Integrable (Assembly3DProp63L1.polarToFreq (g_tilde P)) volume ∧
                MemLp (Assembly3DProp63L1.polarToFreq (g_tilde P)) 2 volume) ∧
              (∑ P ∈ P_ret,
                eLpNorm (fun x =>
                  Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
                  Assembly3DProp63L1.polarInvFourier (g_tilde P) x)
                  1 volume ≤
                ENNReal.ofReal (C_L1 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀)) ∧
              ((eLpNorm (fun x => ∑ P ∈ P_ret, Assembly3DProp63L1.polarInvFourier (g_tilde P) x) 2 volume) ^ (2 : ℕ) ≤
                ENNReal.ofReal (C_L2 * M₀) +
                ENNReal.ofReal C_L2 *
                  ∑ m ∈ scales_p, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                    (eLpNorm (fun p =>
                      ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                        Assembly3DProp63L1.polarDensity P (h_amp P) p)
                      2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
  obtain ⟨N_min, C_unif, C_kill_tot, C_L1_grp, C_L1_wide, C_L2_err,
    hNmin, hCunif, hCkill, hCL1g, hCL1w, hCL2e, hStep23⟩ :=
    prop_6_3_step2_3_single_group hArch hChildDel ⟨1600, by norm_num, hSphCount⟩ hWideDel hMaxSep c₀ C₀ hc₀ hc₀C₀
  obtain ⟨C_w1, C_w2, hCw1, hCw2, hStep4w⟩ :=
    prop_6_3_step4_within_group c₀ C₀ hc₀ hc₀C₀ C_unif (by linarith)
  obtain ⟨C_cr1, C_cr2, hCcr1, hCcr2, hStep4c⟩ :=
    prop_6_3_step4_cross_group hArch hSphCount c₀ C₀ hc₀ hc₀C₀ C_unif C_kill_tot hCunif hCkill
  let N_top : ℕ := max N_min 200000000000000000000
  let X_min : ℝ := (2 : ℝ) ^ N_top
  let C_disc : ℝ := 32 * (k : ℝ)
  let C_L1 : ℝ := C_L1_grp + 100 * C_L1_wide
  let C_L2 : ℝ := max (C_cr1 + C_cr2 * (C_w1 + C_w2 * C_L2_err)) (C_cr2 * C_w2 * 8) + 1
  have hXmin_ge2 : 2 ≤ X_min := by
    have h1 : 1 ≤ N_top := le_trans (by norm_num) (le_max_right N_min _)
    simpa [X_min] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
  refine ⟨X_min, C_disc, C_L1, C_L2, hXmin_ge2, by positivity, by positivity, by dsimp [C_L2]; positivity, ?_⟩
  intro X_exp U scales_p S hXmono hX0_ge hU2 hU_hi hm_ge hsep_m hS P_all M₀
  haveI : NeZero k := ⟨by omega⟩
  -- Deduce `N_top ≤ X_exp ⟨0, hk⟩` from `2 ^ N_top ≤ 2 ^ (X_exp ⟨0, hk⟩)`
  have hX0_nat : N_top ≤ X_exp ⟨0, hk⟩ := by
    by_contra hlt; push Not at hlt
    have h1 : (2 : ℝ) ^ (X_exp ⟨0, hk⟩) < (2 : ℝ) ^ N_top :=
      pow_lt_pow_right₀ (by norm_num) hlt
    linarith
  have hXi_ge_Nmin : ∀ i : Fin k, N_min ≤ X_exp i := fun i =>
    le_trans (le_max_left _ _) (le_trans hX0_nat (hXmono ⟨0, hk⟩ i (Fin.zero_le i)))
  have hXi_ge_Ntop : ∀ i : Fin k, N_top ≤ X_exp i := fun i =>
    le_trans hX0_nat (hXmono ⟨0, hk⟩ i (Fin.zero_le i))
  -- Step 1: Partition `scales_p` into radius groups `grpExpA e0 l`!
  let i_last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  let e0 : ℕ := 20 * X_exp i_last
  have he0_ge : 2 * 10 ^ 16 ≤ e0 := by
    have h1 : 200000000000000000000 ≤ X_exp i_last := le_trans (le_max_right _ _) (hXi_ge_Ntop i_last)
    dsimp [e0]; omega
  -- Disjointness of `S m` across distinct `m ∈ scales_p`
  have hS_disj : Set.PairwiseDisjoint (↑scales_p) S := by
    intro m₁ hm₁ m₂ hm₂ hne
    refine Finset.disjoint_left.2 fun P h1 h2 => ?_
    have hr1 := (hS m₁ hm₁).2.1 P h1
    have hr2 := (hS m₂ hm₂).2.1 P h2
    rcases hsep_m m₁ hm₁ m₂ hm₂ hne with h12 | h21
    · have hpow : 2 * (2 : ℝ) ^ m₁ ≤ (2 : ℝ) ^ m₂ := by
        have h : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ'] at h; exact h
      linarith
    · have hpow : 2 * (2 : ℝ) ^ m₂ ≤ (2 : ℝ) ^ m₁ := by
        have h : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ'] at h; exact h
      linarith
  let groups : Finset ℕ := scales_p.image (grpIdxOf e0)
  let scalesG : ℕ → Finset ℕ := fun l => scales_p.filter (fun m => grpIdxOf e0 m = l)
  let P_all_g : ℕ → Finset (Param 3) := fun l => (scalesG l).biUnion S
  have hgrp_disj : Set.PairwiseDisjoint (↑groups) P_all_g := by
    intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.2 fun P h1 h2 => ?_
    obtain ⟨m₁, hm₁, hP₁⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨m₂, hm₂, hP₂⟩ := Finset.mem_biUnion.1 h2
    have hne_m : m₁ ≠ m₂ := fun heq => hne (by
      rw [← (Finset.mem_filter.1 hm₁).2, ← (Finset.mem_filter.1 hm₂).2, heq])
    exact Finset.disjoint_left.1 (hS_disj (Finset.mem_filter.1 hm₁).1 (Finset.mem_filter.1 hm₂).1 hne_m) hP₁ hP₂
  have hgrp_union : groups.biUnion P_all_g = P_all := by
    ext P; simp only [Finset.mem_biUnion, P_all_g, scalesG, groups, Finset.mem_image, Finset.mem_filter, P_all]
    constructor
    · rintro ⟨_, _, m, ⟨hm, _⟩, hP⟩; exact ⟨m, hm, hP⟩
    · rintro ⟨m, hm, hP⟩; exact ⟨grpIdxOf e0 m, ⟨m, hm, rfl⟩, m, ⟨hm, rfl⟩, hP⟩
  have hPall_g_rad : ∀ l ∈ groups, ∀ P ∈ P_all_g l,
      (2 : ℝ) ^ (grpExpA e0 l) ≤ P.2 ∧ P.2 < (2 : ℝ) ^ (grpExpA e0 (l + 1)) := by
    intro l _ P hP
    obtain ⟨m, hm, hPS⟩ := Finset.mem_biUnion.1 hP
    have hm_sc := (Finset.mem_filter.1 hm).1
    have hl_eq := (Finset.mem_filter.1 hm).2
    have hsp := grpIdxOf_spec (hm_ge m hm_sc)
    rw [hl_eq] at hsp
    have hr := (hS m hm_sc).2.1 P hPS
    refine ⟨le_trans (pow_le_pow_right₀ (by norm_num) hsp.1) hr.1, lt_of_lt_of_le hr.2 ?_⟩
    have h1 : 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
    rw [h1]; exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hsp.2)
  -- Build valid chains `ch i l` for all `i : Fin k` and `l ∈ groups`
  let ch : Fin k → ℕ → List ℕ := fun i l => buildChainA (grpExpA e0 (l + 1)) (grpExpA e0 (l + 1)) (X_exp i)
  have hch_valid : ∀ i : Fin k, ∀ l : ℕ, IsValidChainM (grpExpA e0 (l + 1)) (ch i l) := by
    intro i l
    refine buildChainA_valid (grpExpA e0 (l + 1)) (grpExpA e0 (l + 1)) (X_exp i) ?_ ?_ (Nat.sub_le _ _)
    · exact le_trans (by norm_num) (le_trans (le_max_right _ _) (hXi_ge_Ntop i))
    · have h1 : 20 * X_exp i ≤ e0 := Nat.mul_le_mul_left 20 (hXmono i i_last (show i.1 ≤ i_last.1 by dsimp [i_last]; omega))
      have h2 : e0 < grpExpA e0 (l + 1) := lt_of_le_of_lt (grpExpA_ge_self e0 l) (grpExpA_lt_succ e0 l)
      omega
  -- Per-point group index `lOf P` and `scalesFor P`
  let lOf : Param 3 → ℕ := fun P =>
    if h : ∃ l ∈ groups, P ∈ P_all_g l then Classical.choose h else 0
  have hlOf_spec : ∀ P ∈ P_all, lOf P ∈ groups ∧ P ∈ P_all_g (lOf P) := by
    intro P hP
    have hex : ∃ l ∈ groups, P ∈ P_all_g l := by rw [← hgrp_union] at hP; exact Finset.mem_biUnion.1 hP
    simp only [lOf, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hlOf_eq : ∀ l ∈ groups, ∀ P ∈ P_all_g l, lOf P = l := by
    intro l hl P hP
    have hP_all : P ∈ P_all := by rw [← hgrp_union]; exact Finset.mem_biUnion.2 ⟨l, hl, hP⟩
    have hsp := hlOf_spec P hP_all
    by_contra hne
    exact Finset.disjoint_left.1 (hgrp_disj hsp.1 hl hne) hsp.2 hP
  let scalesFor : Param 3 → Finset ℕ := fun P =>
    (Finset.univ : Finset (Fin k)).biUnion fun i => (ch i (lOf P)).toFinset
  let e_max : ℕ := groups.sup (fun l => grpExpA e0 (l + 1)) + 1
  let T_max : ℕ := 2 ^ e_max
  have hTmax_pos : 0 < T_max := pow_pos (by norm_num) e_max
  have hdvd : ∀ P ∈ P_all, ∀ a ∈ scalesFor P, 2 ^ a ∣ T_max := by
    intro P hP a ha
    obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.1 ha
    rw [List.mem_toFinset] at hai
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hai
    have hle_top := (validChain_exp_growth _ (ch i (lOf P)) (hch_valid i (lOf P)) (buildChainA_ne_nil _ _ _) j hj).2.2
    have hle_max : grpExpA e0 (lOf P + 1) ≤ e_max :=
      le_trans (Finset.le_sup (f := fun l => grpExpA e0 (l + 1)) (hlOf_spec P hP).1) (Nat.le_succ _)
    exact Nat.pow_dvd_pow 2 (hle_top.trans hle_max)
  have hge4 : ∀ P ∈ P_all, ∀ a ∈ scalesFor P, 4 ≤ ((2 : ℝ) ^ a) ^ (1 - (1 : ℝ) / 1000000000) := by
    intro P _ a ha
    obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.1 ha
    rw [List.mem_toFinset] at hai
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hai
    have hge_head := (validChain_exp_growth _ (ch i (lOf P)) (hch_valid i (lOf P)) (buildChainA_ne_nil _ _ _) j hj).2.1
    rw [buildChainA_head] at hge_head
    have ha_ge : 10 ≤ (ch i (lOf P))[j] :=
      le_trans (by norm_num) (le_trans (le_max_right _ _) (le_trans (hXi_ge_Ntop i) (by omega)))
    have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (10 * (1 - (1 : ℝ) / 1000000000)) := by
      have : (2 : ℝ) ≤ 10 * (1 - (1 : ℝ) / 1000000000) := by norm_num
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (10 * (1 - (1 : ℝ) / 1000000000)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
    refine h4_le.trans ?_
    rw [← Real.rpow_natCast 2 _, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hcast : (10 : ℝ) ≤ ((ch i (lOf P))[j] : ℝ) := by exact_mod_cast ha_ge
    nlinarith
  let B_prob : ℝ := 2 * (k : ℝ) * ((2 : ℝ) ^ (X_exp ⟨0, hk⟩)) ^ (-(1 : ℝ) / 1000000000)
  have hsum_prob : ∀ P ∈ P_all, ∑ a ∈ scalesFor P, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) ≤ B_prob := by
    intro P _
    have hbi : ∑ a ∈ scalesFor P, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) ≤
        ∑ i : Fin k, ∑ a ∈ (ch i (lOf P)).toFinset, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) := by
      have hrec : ∀ (s : Finset (Fin k)),
          ∑ a ∈ s.biUnion (fun i => (ch i (lOf P)).toFinset), ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) ≤
            ∑ i ∈ s, ∑ a ∈ (ch i (lOf P)).toFinset, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert x t hxt ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hxt]
          have hu := Finset.sum_union_inter (s₁ := (ch x (lOf P)).toFinset)
            (s₂ := t.biUnion fun i => (ch i (lOf P)).toFinset)
            (f := fun a => ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)))
          have hi_nn : 0 ≤ ∑ a ∈ (ch x (lOf P)).toFinset ∩ t.biUnion (fun i => (ch i (lOf P)).toFinset),
              ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) :=
            Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
          linarith
      exact hrec Finset.univ
    refine hbi.trans ?_
    have hterm : ∀ i : Fin k, ∑ a ∈ (ch i (lOf P)).toFinset, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000)) ≤
        2 * ((2 : ℝ) ^ (X_exp ⟨0, hk⟩)) ^ (-(1 : ℝ) / 1000000000) := by
      intro i
      have h1 := validChainM_toFinset_sum_le (grpExpA e0 (lOf P + 1)) (ch i (lOf P))
        (hch_valid i (lOf P)) (buildChainA_ne_nil _ _ _)
      rw [buildChainA_head] at h1
      have hneg : -((1 : ℝ) / 1000000000) = -(1 : ℝ) / 1000000000 := by ring
      rw [hneg]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (pow_le_pow_right₀ (by norm_num) (hXmono ⟨0, hk⟩ i (Fin.zero_le i))) (by norm_num)
    calc ∑ i : Fin k, ∑ a ∈ (ch i (lOf P)).toFinset, ((2 : ℝ) ^ a) ^ (-((1 : ℝ) / 1000000000))
        ≤ ∑ _i : Fin k, (2 * ((2 : ℝ) ^ (X_exp ⟨0, hk⟩)) ^ (-(1 : ℝ) / 1000000000)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = B_prob := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [B_prob]; ring
  obtain ⟨v, P_ret, hPret_sub, hdisc_bd, hsep_grid⟩ :=
    hShift P_all T_max hTmax_pos ((1 : ℝ) / 1000000000) B_prob (by norm_num) (by norm_num) (by dsimp [B_prob]; positivity)
      scalesFor hdvd hge4 hsum_prob
  refine ⟨v, P_ret, hPret_sub, ?_, ?_⟩
  · refine hdisc_bd.trans (le_of_eq ?_)
    dsimp [C_disc, B_prob, M₀]; ring
  · -- Given `i : Fin k` and `h_amp`, run Steps 2, 3, and 4!
    intro i h_amp hh_supp hh_amp
    let P_grp : ℕ → Finset (Param 3) := fun l => P_all_g l ∩ P_ret
    let P_later : ℕ → Finset (Param 3) := fun l =>
      (groups.filter (fun l' => l < l' ∧ l' % bColorA = l % bColorA)).biUnion P_grp
    have hPgrp_disj : Set.PairwiseDisjoint (↑groups) P_grp := fun l₁ hl₁ l₂ hl₂ hne =>
      (hgrp_disj hl₁ hl₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hPgrp_union : groups.biUnion P_grp = P_ret := by
      ext P; simp only [Finset.mem_biUnion, P_grp, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, hPr⟩; exact hPr
      · intro hPr
        have hPa := hPret_sub hPr
        rw [← hgrp_union] at hPa
        obtain ⟨l, hl, hPl⟩ := Finset.mem_biUnion.1 hPa
        exact ⟨l, hl, hPl, hPr⟩
    have hM_ret_le : ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2 ≤ M₀ := by
      rw [← Finset.sum_biUnion hPgrp_disj, hPgrp_union]
      exact Finset.sum_le_sum_of_subset_of_nonneg hPret_sub fun _ _ _ => sq_nonneg _
    -- Verify Frostman & cardinality bounds for every group `l ∈ groups` and apply `hStep23`!
    have hex_grp : ∀ l ∈ groups,
        ∃ h_fin : Param 3 → ℝ → Space 3 → ℂ,
          (∀ P ∈ P_grp l, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_fin P p.1 p.2) ∧
            (∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h_fin P ρ u = 0)) ∧
          (∀ P ∈ P_grp l, Assembly3DProp63L1.HasAmpBoundJ 82
            (((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)) C_unif (h_fin P)) ∧
          (∀ P ∈ P_grp l, ∀ P' ∈ P_later l,
            |‖P.1 - P'.1‖ - P'.2| ≤ 4 * (2 : ℝ) ^ (grpExpA e0 (l + 1)) →
            |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ ((1 : ℝ) / 19) →
            ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
              ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * (2 : ℝ) ^ (grpExpA e0 (l + 1)) / Real.sqrt ‖P'.1 - P.1‖ →
              ‖h_fin P ρ w‖ ≤ C_kill_tot * ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(40 : ℤ))) ∧
          (∑ P ∈ P_grp l,
              eLpNorm (fun x =>
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
                Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_fin P)) x) 1 volume ≤
            ENNReal.ofReal (C_L1_grp * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp l, P.2 ^ 2) +
              C_L1_wide * ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later l, P'.2 ^ 2))) ∧
          (∑ idx ∈ activeIdxA ((2 : ℝ) ^ (grpExpA e0 (l + 1))) v (P_grp l),
              (eLpNorm (fun p =>
                ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (grpExpA e0 (l + 1))) v idx),
                  Assembly3DProp63L1.polarDensity P (h_fin P) p)
                2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
            ENNReal.ofReal (C_L2_err * ∑ P ∈ P_grp l, P.2 ^ 2) +
            ENNReal.ofReal 4 *
              ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (P_grp l),
                (eLpNorm (fun p =>
                  ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                    Assembly3DProp63L1.polarDensity P (h_amp P) p)
                  2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
      intro l hl
      set e_lo := grpExpA e0 l
      set e_top := grpExpA e0 (l + 1)
      set T : ℝ := (2 : ℝ) ^ e_top
      have hT_pos : 0 < T := by positivity
      have hT_ge1 : 1 ≤ T := one_le_pow₀ (by norm_num)
      have hX0_le_T : (2 : ℝ) ^ (X_exp ⟨0, hk⟩) ≤ T := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h1 : X_exp ⟨0, hk⟩ ≤ X_exp i_last := hXmono ⟨0, hk⟩ i_last (Fin.zero_le _)
        have h2 : e0 ≤ e_top := grpExpA_ge_self e0 (l + 1)
        dsimp [e0] at h2; omega
      have hU_le_T : 2 * U ≤ T ^ ((1 : ℝ) / 10000000) :=
        hU_hi.trans (Real.rpow_le_rpow (by positivity) hX0_le_T (by norm_num))
      -- Top-scale ball density bound for `P_grp l` at ANY `h ∈ [1, 20 * T]`!
      have htop_ball : ∀ (x : Param 3) (h : ℝ), 1 ≤ h → h ≤ 20 * T →
          (((P_grp l).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
            (1 / 2 : ℝ) * T ^ ((1 : ℝ) / 100000) * h := by
        intro x h hh1 hh20
        have hsub : (P_grp l).filter (fun P => euclidParamNorm (P - x) < h) ⊆
            (scalesG l).biUnion fun m => (S m).filter (fun P => euclidParamNorm (P - x) < h) := by
          intro P hP
          obtain ⟨hPg, hd⟩ := Finset.mem_filter.1 hP
          obtain ⟨m, hm, hPS⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hPg).1
          exact Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_filter.2 ⟨hPS, hd⟩⟩
        have hnat : ((P_grp l).filter (fun P => euclidParamNorm (P - x) < h)).card ≤
            ∑ m ∈ scalesG l, ((S m).filter (fun P => euclidParamNorm (P - x) < h)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hreal : (((P_grp l).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
            ∑ m ∈ scalesG l, (((S m).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) := by
          exact_mod_cast hnat
        have hsc_card : ((scalesG l).card : ℝ) ≤ (e_top : ℝ) := by
          have hsub_r : scalesG l ⊆ Finset.range e_top := fun m hm => by
            have hm_sc := (Finset.mem_filter.1 hm).1
            have hsp := grpIdxOf_spec (hm_ge m hm_sc)
            rw [(Finset.mem_filter.1 hm).2] at hsp
            exact Finset.mem_range.2 hsp.2
          have hnat_c := (Finset.card_le_card hsub_r).trans (by rw [Finset.card_range])
          exact_mod_cast hnat_c
        have hT_tau_elo : T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ e_lo := by
          dsimp [T]; rw [← Real.rpow_natCast 2 e_top, ← Real.rpow_natCast 2 e_lo, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hcast : ((e_top * (10 ^ 16 - 1) : ℕ) : ℝ) ≤ ((e_lo * 10 ^ 16 : ℕ) : ℝ) := by
            exact_mod_cast grpExpA_step_tau he0_ge l
          push_cast at hcast; norm_num at hcast
          linarith
        have hterm_m : ∀ m ∈ scalesG l,
            (((S m).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
              3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * h := by
          intro m hm
          have hm_sc := (Finset.mem_filter.1 hm).1
          have hsp := grpIdxOf_spec (hm_ge m hm_sc)
          rw [(Finset.mem_filter.1 hm).2] at hsp
          have h1 := hSliceBall U m (S m) (by linarith) (hS m hm_sc).2.1 (hS m hm_sc).2.2 x h hh1
          refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by linarith))
          have hmax_le : max 1 (h / (2 : ℝ) ^ m) ≤ 20 * T ^ ((1 : ℝ) / 10 ^ 16) := by
            refine max_le (by nlinarith [Real.one_le_rpow hT_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 16)]) ?_
            have h2m_ge : T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ m :=
              hT_tau_elo.trans (pow_le_pow_right₀ (by norm_num) hsp.1)
            calc h / (2 : ℝ) ^ m ≤ (20 * T) / T ^ (1 - (1 : ℝ) / 10 ^ 16) :=
                  div_le_div₀ (by linarith) hh20 (Real.rpow_pos_of_pos hT_pos _) h2m_ge
              _ = 20 * T ^ ((1 : ℝ) / 10 ^ 16) := by
                  rw [mul_div_assoc, show T / T ^ (1 - (1 : ℝ) / 10 ^ 16) = T ^ ((1 : ℝ) / 10 ^ 16) by
                    rw [div_eq_iff (Real.rpow_pos_of_pos hT_pos _).ne', ← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]]
          exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_le 2
        have hsum_m : (((P_grp l).filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤
            (e_top : ℝ) * (600000 * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16)) * h := by
          calc _ ≤ ∑ _m ∈ scalesG l, (3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * h) :=
                hreal.trans (Finset.sum_le_sum hterm_m)
            _ = ((scalesG l).card : ℝ) * (3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * h) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (e_top : ℝ) * (3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * h) :=
                mul_le_mul_of_nonneg_right hsc_card (by positivity)
            _ = (e_top : ℝ) * (600000 * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16)) * h := by
                rw [mul_pow, ← Real.rpow_natCast (T ^ ((1 : ℝ) / 10 ^ 16)) 2, ← Real.rpow_mul hT_pos.le,
                  show (1 : ℝ) / 10 ^ 16 * (2 : ℕ) = 2 / 10 ^ 16 by ring]
                ring
        -- Absorb `e_top * 600000 * (2 * U) * T^(2/10^16) ≤ (1/2) * T^(1/100000)`!
        have het_big : 200000000000000000000 ≤ e_top := by
          have h1 : 200000000000000000000 ≤ X_exp i_last := le_trans (le_max_right _ _) (hXi_ge_Ntop i_last)
          have h2 : e0 ≤ e_top := grpExpA_ge_self e0 (l + 1)
          dsimp [e0] at h2; omega
        have het_rpow : (e_top : ℝ) ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
          have hx_pos : (0 : ℝ) < (e_top : ℝ) := by exact_mod_cast (by omega : 0 < e_top)
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
          have h1 : (e_top : ℝ) ≤ Real.exp ((e_top : ℝ) / (2 * 10 ^ 6)) := by
            set z : ℝ := (e_top : ℝ) / (2 * 10 ^ 6)
            have hz_ge : (10 ^ 14 : ℝ) ≤ z := by
              have hcast : (200000000000000000000 : ℝ) ≤ (e_top : ℝ) := by exact_mod_cast het_big
              dsimp [z]; linarith
            have hexp_sq : z ^ 2 / 2 ≤ Real.exp z := sq_div_two_le_exp (by linarith)
            have hle_z2 : (e_top : ℝ) ≤ z ^ 2 / 2 := by
              calc (e_top : ℝ) = (2 * 10 ^ 6) * z := by dsimp [z]; ring
                _ ≤ (z / 2) * z := mul_le_mul_of_nonneg_right (by linarith [hz_ge]) (by linarith [hz_ge])
                _ = z ^ 2 / 2 := by ring
            exact hle_z2.trans hexp_sq
          have h2 : Real.exp ((e_top : ℝ) / (2 * 10 ^ 6)) ≤ (2 : ℝ) ^ ((e_top : ℝ) / 10 ^ 6) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine Real.exp_le_exp.2 ?_
            calc (e_top : ℝ) / (2 * 10 ^ 6) = (1 / 2) * ((e_top : ℝ) / 10 ^ 6) := by ring
              _ ≤ Real.log 2 * ((e_top : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_right hlog2 (by positivity)
          refine h1.trans (h2.trans (le_of_eq ?_))
          dsimp [T]; rw [← Real.rpow_natCast 2 e_top, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        have h12e5 : (1200000 : ℝ) ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
          have h1 : (1200000 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
          have h2 : (2 : ℝ) ^ (21 : ℕ) ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
            dsimp [T]; rw [← Real.rpow_natCast 2 21, ← Real.rpow_natCast 2 e_top, ← Real.rpow_mul (by norm_num)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hcast : (200000000000000000000 : ℝ) ≤ (e_top : ℝ) := by exact_mod_cast het_big
            linarith
          exact h1.trans h2
        refine hsum_m.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        calc (e_top : ℝ) * (600000 * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16))
            = (1 / 2 : ℝ) * (1200000 * (e_top : ℝ) * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16)) := by ring
          _ ≤ (1 / 2 : ℝ) * (T ^ ((1 : ℝ) / 10 ^ 6) * T ^ ((1 : ℝ) / 10 ^ 6) * T ^ ((1 : ℝ) / 10000000) * T ^ ((2 : ℝ) / 10 ^ 16)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul h12e5 het_rpow (Nat.cast_nonneg _) (by positivity)) hU_le_T (by linarith) (by positivity))
                (by positivity)
          _ = (1 / 2 : ℝ) * T ^ ((1 : ℝ) / 10 ^ 6 + (1 : ℝ) / 10 ^ 6 + (1 : ℝ) / 10000000 + (2 : ℝ) / 10 ^ 16) := by
              rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
          _ ≤ (1 / 2 : ℝ) * T ^ ((1 : ℝ) / 100000) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)) (by norm_num)
      -- Now apply `hStep23` to group `l`!
      refine hStep23 (X_exp i) e_lo e_top (ch i l) (buildChainA_ne_nil _ _ _) v (P_grp l) (P_later l) h_amp
        (hXi_ge_Nmin i)
        (le_trans (Nat.mul_le_mul_left 20 (hXmono i i_last (show i.1 ≤ i_last.1 by dsimp [i_last]; omega))) (grpExpA_ge_self e0 l))
        (grpExpA_lt_succ e0 l)
        (grpExpA_step_tau he0_ge l)
        (hch_valid i l)
        (buildChainA_head _ _ _)
        (buildChainA_getLast _ _ _)
        (buildChainA_length_ge_two _ _ _)
        (fun P hP => hPall_g_rad l hl P (Finset.mem_inter.1 hP).1)
        (fun P' hP' => by
          obtain ⟨l', hl', hP'l'⟩ := Finset.mem_biUnion.1 hP'
          obtain ⟨hl'_g, hlt', hmod'⟩ := Finset.mem_filter.1 hl'
          have hsep_e : 8 * e_top ≤ grpExpA e0 l' := by
            have hdiff : l + bColorA ≤ l' := by dsimp [bColorA] at hmod' ⊢; omega
            exact (grpExpA_color_sep e0 l).trans ((grpExpA_strictMono e0).monotone hdiff)
          have h1 : T ^ 8 ≤ (2 : ℝ) ^ (grpExpA e0 l') := by
            dsimp [T]; rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ (by norm_num) hsep_e
          exact h1.trans (hPall_g_rad l' hl'_g P' (Finset.mem_inter.1 hP'l').1).1)
        ?_ ?_ ?_
        (fun P hP => hh_supp P (Finset.mem_inter.1 hP).2)
        (fun P hP => hasAmpBoundJ_mono (by unfold J_step; norm_num : 2 * J_step ≤ 101000000000)
          (by positivity) le_rfl zero_le_one le_rfl (hh_amp P (Finset.mem_inter.1 hP).2))
      · -- Cube cardinality + Frostman at every chain step `s + 1 < (ch i l).length`!
        intro s hs idx H
        have hH_pos : 0 < H := by dsimp [H]; positivity
        have hH_ge1 : 1 ≤ H := one_le_pow₀ (by norm_num)
        by_cases hlast_s : s + 1 = (ch i l).length - 1
        · -- Top step `H = T`: use `htop_ball`!
          have hHT : H = T := by
            dsimp [H, T]; congr 1
            have hgl := List.getLast_eq_getElem (buildChainA_ne_nil (grpExpA e0 (l + 1)) (grpExpA e0 (l + 1)) (X_exp i))
            have hidx : (ch i l)[s + 1] = (ch i l)[(ch i l).length - 1]'(by omega) := by congr 1
            rw [hidx, ← hgl, buildChainA_getLast]
          rw [hHT]
          refine ⟨?_, fun x r hr1 hrT => ?_⟩
          · have hsub : (P_grp l).filter (fun P => P ∈ paramCube T v idx) ⊆
                (P_grp l).filter (fun P => euclidParamNorm (P - cubeCenterA T v idx) < 2 * T) := fun P hP =>
              Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hP).1,
                (mem_paramCube_dist_center_lt hT_pos v idx P (Finset.mem_filter.1 hP).2).1⟩
            have h1 : (((P_grp l).filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤
                (((P_grp l).filter (fun P => euclidParamNorm (P - cubeCenterA T v idx) < 2 * T)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            refine h1.trans ((htop_ball (cubeCenterA T v idx) (2 * T) (by linarith) (by linarith)).trans (le_of_eq ?_))
            rw [show T ^ (1 + (1 : ℝ) / 100000) = T * T ^ ((1 : ℝ) / 100000) by
              rw [Real.rpow_add hT_pos, Real.rpow_one]]
            ring
          · have hsub : ((P_grp l).filter (fun P => P ∈ paramCube T v idx)).filter (fun P => euclidParamNorm (P - x) < r) ⊆
                (P_grp l).filter (fun P => euclidParamNorm (P - x) < r) := fun P hP =>
              Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hP).1).1, (Finset.mem_filter.1 hP).2⟩
            have h1 : ((((P_grp l).filter (fun P => P ∈ paramCube T v idx)).filter (fun P => euclidParamNorm (P - x) < r)).card : ℝ) ≤
                (((P_grp l).filter (fun P => euclidParamNorm (P - x) < r)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            refine h1.trans ((htop_ball x r hr1 (by linarith)).trans ?_)
            nlinarith [Real.rpow_nonneg hT_pos.le ((1 : ℝ) / 100000)]
        · -- Intermediate step `s + 1 < m`: `H < 2^{e_lo}`, so `hParFrost` applies!
          have hs2 : s + 2 < (ch i l).length := by omega
          have hst2 := validChainM_step (ch i l) (hch_valid i l) (s + 1) hs2
          have hlt_elo : (ch i l)[s + 1] < e_lo := by
            have htau := grpExpA_step_tau he0_ge l
            have hdiv : 2000000000 * ((ch i l)[s + 1] / 2000000000) ≤ (ch i l)[s + 1] := Nat.mul_div_le _ _
            have hdiv2 : (ch i l)[s + 1] < 2000000000 * ((ch i l)[s + 1] / 2000000000 + 1) :=
              Nat.lt_mul_div_succ _ (by norm_num)
            have hle_et : (ch i l)[s + 1] + (ch i l)[s + 1] / 2000000000 ≤ e_top := le_trans hst2.2.2.1 hst2.2.2.2.2
            have hge_big : 2000000000000000000 ≤ (ch i l)[s + 1] := hst2.1
            omega
          have hH_lt_elo : H < (2 : ℝ) ^ e_lo := pow_lt_pow_right₀ (by norm_num) hlt_elo
          have hFr_all := hParFrost U H e_lo (scalesG l) S v idx (by linarith) hH_pos hH_lt_elo
            (fun m hm => by
              have hsp := grpIdxOf_spec (hm_ge m (Finset.mem_filter.1 hm).1)
              rw [(Finset.mem_filter.1 hm).2] at hsp; exact hsp.1)
            (fun m hm => ⟨(hS m (Finset.mem_filter.1 hm).1).2.1, (hS m (Finset.mem_filter.1 hm).1).2.2⟩)
          have hFr_ret : FrostmanBallBound (4 * U) H ((P_grp l).filter (fun P => P ∈ paramCube H v idx)) := by
            intro x r hr1 hrH
            have hsub : ((P_grp l).filter (fun P => P ∈ paramCube H v idx)).filter (fun P => euclidParamNorm (P - x) < r) ⊆
                (((scalesG l).biUnion S).filter (fun P => P ∈ paramCube H v idx)).filter (fun P => euclidParamNorm (P - x) < r) :=
              fun P hP => Finset.mem_filter.2 ⟨Finset.mem_filter.2
                ⟨(Finset.mem_inter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hP).1).1).1,
                 (Finset.mem_filter.1 (Finset.mem_filter.1 hP).1).2⟩, (Finset.mem_filter.1 hP).2⟩
            exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hFr_all x r hr1 hrH)
          have hH_ge_X0 : (2 : ℝ) ^ (X_exp ⟨0, hk⟩) ≤ H := by
            dsimp [H]; refine pow_le_pow_right₀ (by norm_num) ?_
            have hgr := (validChain_exp_growth _ (ch i l) (hch_valid i l) (buildChainA_ne_nil _ _ _) (s + 1) hs).2.1
            rw [buildChainA_head] at hgr
            exact le_trans (hXmono ⟨0, hk⟩ i (show (0 : ℕ) ≤ i.1 from Nat.zero_le _)) (le_trans (Nat.le_add_right _ _) hgr)
          have h64U : 64 * U ≤ H ^ ((1 : ℝ) / 100000) := by
            have h32 : (32 : ℝ) ≤ H ^ ((1 : ℝ) / 100000 - (1 : ℝ) / 10000000) := by
              have h1 : (32 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
              have h2 : (2 : ℝ) ^ (5 : ℕ) ≤ H ^ ((1 : ℝ) / 100000 - (1 : ℝ) / 10000000) := by
                dsimp [H]; rw [← Real.rpow_natCast 2 5, ← Real.rpow_natCast 2 _, ← Real.rpow_mul (by norm_num)]
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hcast : (2000000000000000000 : ℝ) ≤ ((ch i l)[s + 1] : ℝ) := by exact_mod_cast hst2.1
                linarith
              exact h1.trans h2
            calc 64 * U = 32 * (2 * U) := by ring
              _ ≤ H ^ ((1 : ℝ) / 100000 - (1 : ℝ) / 10000000) * H ^ ((1 : ℝ) / 10000000) :=
                  mul_le_mul h32 (hU_hi.trans (Real.rpow_le_rpow (by positivity) hH_ge_X0 (by norm_num)))
                    (by linarith) (by positivity)
              _ = H ^ ((1 : ℝ) / 100000) := by rw [← Real.rpow_add hH_pos, sub_add_cancel]
          refine ⟨?_, fun x r hr1 hrH => (hFr_ret x r hr1 hrH).trans
            (mul_le_mul_of_nonneg_right (by linarith : 4 * U ≤ H ^ ((1 : ℝ) / 100000)) (by linarith))⟩
          have hcard := paramCube_card_le_of_frostman (by linarith) hH_ge1 (fun P hP => (Finset.mem_filter.1 hP).2) hFr_ret
          calc (((P_grp l).filter (fun P => P ∈ paramCube H v idx)).card : ℝ)
              ≤ 16 * (4 * U) * H := hcard
            _ = (64 * U) * H := by ring
            _ ≤ H ^ ((1 : ℝ) / 100000) * H := mul_le_mul_of_nonneg_right h64U hH_pos.le
            _ = H ^ (1 + (1 : ℝ) / 100000) := by rw [Real.rpow_add hH_pos, Real.rpow_one, mul_comm]
      · -- Child boundary separation from `hsep_grid`!
        intro s hs P hP Q hQ hne_c
        have hP_ret : P ∈ P_ret := (Finset.mem_inter.1 hP).2
        have hP_l : lOf P = l := hlOf_eq l hl P (Finset.mem_inter.1 hP).1
        have ha_mem : (ch i l)[s] ∈ scalesFor P := by
          refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
          rw [hP_l, List.mem_toFinset]
          exact List.getElem_mem (by omega)
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ch i l)[s] := by positivity
        have hPin : P ∈ paramCube ((2 : ℝ) ^ (ch i l)[s]) v (cubeIdxA ((2 : ℝ) ^ (ch i l)[s]) v P) :=
          (mem_paramCube_iff_cubeIdxA h2pos v P _).2 rfl
        have hQout : Q ∉ paramCube ((2 : ℝ) ^ (ch i l)[s]) v (cubeIdxA ((2 : ℝ) ^ (ch i l)[s]) v P) := fun hin =>
          hne_c ((mem_paramCube_iff_cubeIdxA h2pos v Q _).1 hin).symm
        simpa [show (10 : ℝ) ^ 9 = 1000000000 by norm_num] using
          hsep_grid P hP_ret (ch i l)[s] ha_mem Q _ hPin hQout
      · -- Top-scale `20 * T` Frostman bound from `htop_ball`!
        intro idx x r hr1 hr20
        have hsub : ((P_grp l).filter (fun P => P ∈ paramCube T v idx)).filter (fun P => euclidParamNorm (P - x) < r) ⊆
            (P_grp l).filter (fun P => euclidParamNorm (P - x) < r) := fun P hP =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hP).1).1, (Finset.mem_filter.1 hP).2⟩
        have h1 : ((((P_grp l).filter (fun P => P ∈ paramCube T v idx)).filter (fun P => euclidParamNorm (P - x) < r)).card : ℝ) ≤
            (((P_grp l).filter (fun P => euclidParamNorm (P - x) < r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        refine h1.trans ((htop_ball x r hr1 hr20).trans ?_)
        have hexp : T ^ ((1 : ℝ) / 100000) ≤ T ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
        nlinarith [Real.rpow_nonneg hT_pos.le ((1 : ℝ) / 100)]
    -- Choose `h_fin l` for each `l ∈ groups` and define `g_tilde P := polarDensity P (h_fin (lOf P) P)`!
    let h_fin : ℕ → Param 3 → ℝ → Space 3 → ℂ := fun l =>
      if hl : l ∈ groups then Classical.choose (hex_grp l hl) else fun _ _ _ => 0
    have hhfin_spec : ∀ l (hl : l ∈ groups),
        (∀ P ∈ P_grp l, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × Space 3 => h_fin l P p.1 p.2) ∧
          (∀ ρ ∉ Icc (c₀ / 2) (2 * C₀), ∀ u, h_fin l P ρ u = 0)) ∧
        (∀ P ∈ P_grp l, Assembly3DProp63L1.HasAmpBoundJ 82
          (((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ ((1 - (1 : ℝ) / 10 ^ 16) / 2)) C_unif (h_fin l P)) ∧
        (∀ P ∈ P_grp l, ∀ P' ∈ P_later l,
          |‖P.1 - P'.1‖ - P'.2| ≤ 4 * (2 : ℝ) ^ (grpExpA e0 (l + 1)) →
          |P'.2 - P.2 - ‖P'.1 - P.1‖| ≤ ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ ((1 : ℝ) / 19) →
          ∀ ρ : ℝ, ∀ w ∈ unitSphere 3,
            ‖w - ‖P'.1 - P.1‖⁻¹ • (P.1 - P'.1)‖ ≤ 2 * (2 : ℝ) ^ (grpExpA e0 (l + 1)) / Real.sqrt ‖P'.1 - P.1‖ →
            ‖h_fin l P ρ w‖ ≤ C_kill_tot * ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(40 : ℤ))) ∧
        (∑ P ∈ P_grp l,
            eLpNorm (fun x =>
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
              Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_fin l P)) x) 1 volume ≤
          ENNReal.ofReal (C_L1_grp * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 10 ^ 9) * (∑ P ∈ P_grp l, P.2 ^ 2) +
            C_L1_wide * ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) * (∑ P' ∈ P_later l, P'.2 ^ 2))) ∧
        (∑ idx ∈ activeIdxA ((2 : ℝ) ^ (grpExpA e0 (l + 1))) v (P_grp l),
            (eLpNorm (fun p =>
              ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (grpExpA e0 (l + 1))) v idx),
                Assembly3DProp63L1.polarDensity P (h_fin l P) p)
              2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ) ≤
          ENNReal.ofReal (C_L2_err * ∑ P ∈ P_grp l, P.2 ^ 2) +
          ENNReal.ofReal 4 *
            ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (P_grp l),
              (eLpNorm (fun p =>
                ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p)
                2 ((volume : Measure (Space 3)).toSphere.prod volume)) ^ (2 : ℕ)) := by
      intro l hl; simp only [h_fin, hl, ↓reduceDIte]; exact Classical.choose_spec (hex_grp l hl)
    let g_tilde : Param 3 → Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun P =>
      Assembly3DProp63L1.polarDensity P (h_fin (lOf P) P)
    have hg_reg : ∀ P ∈ P_ret,
        (∀ ω_sph ρ, ρ ≤ 0 → g_tilde P (ω_sph, ρ) = 0) ∧
        Measurable (g_tilde P) ∧
        Integrable (Assembly3DProp63L1.polarToFreq (g_tilde P)) volume ∧
        MemLp (Assembly3DProp63L1.polarToFreq (g_tilde P)) 2 volume ∧
        MemLp (g_tilde P) 2 ((volume : Measure (Space 3)).toSphere.prod volume) := by
      intro P hP
      have hsp := hlOf_spec P (hPret_sub hP)
      have hP_g : P ∈ P_grp (lOf P) := Finset.mem_inter.2 ⟨hsp.2, hP⟩
      have h1 := (hhfin_spec (lOf P) hsp.1).1 P hP_g
      exact polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_fin (lOf P) P) h1.1 h1.2
    refine ⟨g_tilde, fun P hP => (hg_reg P hP).1, fun P hP => (hg_reg P hP).2.1,
      fun P hP => ⟨(hg_reg P hP).2.2.1, (hg_reg P hP).2.2.2.1⟩, ?_, ?_⟩
    · -- Total `L¹` cost summed over `l ∈ groups`!
      have hsum_L1 : ∑ P ∈ P_ret, eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
            Assembly3DProp63L1.polarInvFourier (g_tilde P) x) 1 volume =
          ∑ l ∈ groups, ∑ P ∈ P_grp l, eLpNorm (fun x =>
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_amp P)) x -
            Assembly3DProp63L1.polarInvFourier (Assembly3DProp63L1.polarDensity P (h_fin l P)) x) 1 volume := by
        conv_lhs => rw [← hPgrp_union]
        rw [Finset.sum_biUnion hPgrp_disj]
        refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun P hP => ?_
        dsimp [g_tilde]; rw [hlOf_eq l hl P (Finset.mem_inter.1 hP).1]
      rw [hsum_L1]
      refine (Finset.sum_le_sum fun l hl => (hhfin_spec l hl).2.2.2.1).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => add_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hPlater_M : ∀ l ∈ groups, ∑ P' ∈ P_later l, P'.2 ^ 2 ≤ M₀ := fun l _ => by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
        intro P' hP'
        obtain ⟨l', _, hP'l'⟩ := Finset.mem_biUnion.1 hP'
        exact hPret_sub (Finset.mem_inter.1 hP'l').2
      have hgeom_l : ∑ l ∈ groups, ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) ≤
          100 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) := by
        let L_max : ℕ := groups.sup id
        have hsub : groups ⊆ Finset.range (L_max + 1) := fun l hl =>
          Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hl))
        have hr_lt1 : ((2 : ℝ) ^ (-(1 : ℝ) / 30)) < 1 := by
          have : (2 : ℝ) ^ (-(1 : ℝ) / 30) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
          simpa using this
        have h1mr : (1 / 100 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(1 : ℝ) / 30) := by
          -- `(99 / 100)^30 > 1/2`, so `2^(-1/30) ≤ 99/100`!
          have hpow : (2 : ℝ) ^ (-(1 : ℝ) / 30) ≤ 99 / 100 := by
            rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) ≤ 99 / 100)
              (by norm_num : (0 : ℝ) < 30), ← Real.rpow_mul (by norm_num),
              show -(1 : ℝ) / 30 * 30 = -1 by ring, Real.rpow_neg_one,
              show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
          linarith
        have hterm : ∀ l : ℕ, ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) ≤
            ((2 : ℝ) ^ e0) ^ (-(1 : ℝ) / 30) * ((2 : ℝ) ^ (-(1 : ℝ) / 30)) ^ l := by
          intro l
          have hge : e0 + l ≤ grpExpA e0 (l + 1) := by have := grpExpA_ge_add e0 (l + 1); omega
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ (by norm_num) hge) (by norm_num)).trans ?_
          rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast 2 l, ← Real.rpow_mul (by norm_num), mul_comm (l : ℝ),
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        have hsum_r : ∀ n : ℕ, ∑ l ∈ Finset.range n, ((2 : ℝ) ^ (-(1 : ℝ) / 30)) ^ l ≤ 100 := by
          intro n
          set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 30)
          have hr_nn : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
          have hr_le : r ≤ 99 / 100 := by linarith
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ']
            simp only [pow_zero]
            have hfac : ∑ l ∈ Finset.range m, r ^ (l + 1) = r * ∑ l ∈ Finset.range m, r ^ l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [pow_succ']
            rw [hfac]
            have h1 : r * ∑ l ∈ Finset.range m, r ^ l ≤ (99 / 100) * 100 :=
              mul_le_mul hr_le ihm (Finset.sum_nonneg fun _ _ => pow_nonneg hr_nn _) (by norm_num)
            linarith
        have he0_le : ((2 : ℝ) ^ e0) ^ (-(1 : ℝ) / 30) ≤ ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) := by
          rw [← Real.rpow_natCast 2 e0, ← Real.rpow_natCast 2 (X_exp i),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h1 : 20 * X_exp i ≤ e0 := Nat.mul_le_mul_left 20 (hXmono i i_last (show i.1 ≤ i_last.1 by dsimp [i_last]; omega))
          have hcast : (20 : ℝ) * (X_exp i : ℝ) ≤ (e0 : ℝ) := by exact_mod_cast h1
          linarith
        calc ∑ l ∈ groups, ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30)
            ≤ ∑ l ∈ Finset.range (L_max + 1), ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (by positivity) _
          _ ≤ ∑ l ∈ Finset.range (L_max + 1), ((2 : ℝ) ^ e0) ^ (-(1 : ℝ) / 30) * ((2 : ℝ) ^ (-(1 : ℝ) / 30)) ^ l :=
              Finset.sum_le_sum fun l _ => hterm l
          _ = ((2 : ℝ) ^ e0) ^ (-(1 : ℝ) / 30) * ∑ l ∈ Finset.range (L_max + 1), ((2 : ℝ) ^ (-(1 : ℝ) / 30)) ^ l := by
              rw [← Finset.mul_sum]
          _ ≤ ((2 : ℝ) ^ e0) ^ (-(1 : ℝ) / 30) * 100 :=
              mul_le_mul_of_nonneg_left (hsum_r (L_max + 1)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * 100 :=
              mul_le_mul_of_nonneg_right he0_le (by norm_num)
          _ = 100 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) := by ring
      have hM0_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ht1 : C_L1_grp * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 10 ^ 9) * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2 ≤
          C_L1_grp * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀ := by
        simpa [show (10 : ℝ) ^ 9 = 1000000000 by norm_num] using
          mul_le_mul_of_nonneg_left hM_ret_le (by positivity : 0 ≤ C_L1_grp * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 10 ^ 9))
      have ht2 : ∑ l ∈ groups, C_L1_wide * ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) * ∑ P' ∈ P_later l, P'.2 ^ 2 ≤
          100 * C_L1_wide * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀ := by
        calc _ ≤ ∑ l ∈ groups, C_L1_wide * ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30) * M₀ :=
              Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hPlater_M l hl) (by positivity)
          _ = C_L1_wide * (∑ l ∈ groups, ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (-(1 : ℝ) / 30)) * M₀ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ C_L1_wide * (100 * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000)) * M₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom_l hCL1w.le) hM0_nn
          _ = 100 * C_L1_wide * ((2 : ℝ) ^ (X_exp i)) ^ (-(1 : ℝ) / 1000000000) * M₀ := by ring
      dsimp [C_L1]; linarith
    · -- Total `L²` bound via `hPolarL2`, `hStep4c`, `hStep4w`, `hhfin_spec`, and bottom-cube slice split!
      let μ_pol : Measure (Metric.sphere (0 : Space 3) 1 × ℝ) := (volume : Measure (Space 3)).toSphere.prod volume
      let g_sum : Metric.sphere (0 : Space 3) 1 × ℝ → ℂ := fun p => ∑ P ∈ P_ret, g_tilde P p
      -- Linearity: `∑ P ∈ P_ret, polarInvFourier (g_tilde P) x = polarInvFourier g_sum x`
      have hpol_lin : (fun x : Space 3 => ∑ P ∈ P_ret, Assembly3DProp63L1.polarInvFourier (g_tilde P) x) =
          Assembly3DProp63L1.polarInvFourier g_sum := by
        ext x
        unfold Assembly3DProp63L1.polarInvFourier invFourierTransform
        have hmul_int : ∀ P ∈ P_ret, Integrable (fun ξ : Space 3 =>
            Assembly3DProp63L1.polarToFreq (g_tilde P) ξ * ePhase (inner ℝ x ξ)) volume := fun P hP =>
          (hg_reg P hP).2.2.1.norm.mono'
            (((hg_reg P hP).2.2.1.aestronglyMeasurable).mul
              (continuous_ePhaseA.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ξ => by
              rw [norm_mul, show ‖ePhase (inner ℝ x ξ)‖ = 1 by
                unfold ePhase
                rw [show 2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ) = ((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _, mul_one])
        rw [← integral_finset_sum _ hmul_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        unfold Assembly3DProp63L1.polarToFreq
        by_cases hξ0 : ‖ξ‖ = 0
        · simp [hξ0]
        · simp only [hξ0, ↓reduceDIte, g_sum, Finset.mul_sum]
      have hptf_sum : Assembly3DProp63L1.polarToFreq g_sum =
          fun ξ => ∑ P ∈ P_ret, Assembly3DProp63L1.polarToFreq (g_tilde P) ξ := by
        ext ξ; unfold Assembly3DProp63L1.polarToFreq
        by_cases hξ0 : ‖ξ‖ = 0
        · simp [hξ0]
        · simp only [hξ0, ↓reduceDIte, g_sum, Finset.mul_sum]
      have hgsum_int : Integrable (Assembly3DProp63L1.polarToFreq g_sum) volume := by
        rw [hptf_sum]; exact integrable_finset_sum _ fun P hP => (hg_reg P hP).2.2.1
      have hgsum_L2 : MemLp (Assembly3DProp63L1.polarToFreq g_sum) 2 volume := by
        rw [hptf_sum]; exact memLp_two_finset_sum _ _ fun P hP => (hg_reg P hP).2.2.2.1
      have hgsum_meas : Measurable g_sum := Finset.measurable_sum P_ret fun P hP => (hg_reg P hP).2.1
      have hgsum_pos : ∀ ω_sph ρ, ρ ≤ 0 → g_sum (ω_sph, ρ) = 0 := fun ω_sph ρ hρ =>
        Finset.sum_eq_zero fun P hP => (hg_reg P hP).1 ω_sph ρ hρ
      rw [hpol_lin, hPolarL2 g_sum hgsum_pos hgsum_meas hgsum_int hgsum_L2]
      -- Rewrite `g_sum` as `∑ l ∈ groups, ∑ P ∈ P_grp l, polarDensity P (h_fin l P)`
      have hgsum_grp : g_sum = fun p => ∑ l ∈ groups, ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p := by
        ext p; dsimp [g_sum]
        conv_lhs => rw [← hPgrp_union]
        rw [Finset.sum_biUnion hPgrp_disj]
        refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun P hP => ?_
        dsimp [g_tilde]; rw [hlOf_eq l hl P (Finset.mem_inter.1 hP).1]
      rw [hgsum_grp]
      -- Verify cube-cardinality bound at top scale `T` for each `l ∈ groups` (for `hStep4c` and `hStep4w`)
      have htop_card : ∀ l ∈ groups, ∀ idx : (Fin 3 → ℤ) × ℤ,
          (((P_grp l).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (grpExpA e0 (l + 1))) v idx)).card : ℝ) ≤
            ((2 : ℝ) ^ (grpExpA e0 (l + 1))) ^ (1 + (1 : ℝ) / 100000) := by
        intro l hl idx
        set e_lo := grpExpA e0 l
        set e_top := grpExpA e0 (l + 1)
        set T : ℝ := (2 : ℝ) ^ e_top
        have hT_pos : 0 < T := by positivity
        have hT_ge1 : 1 ≤ T := one_le_pow₀ (by norm_num)
        have hX0_le_T : (2 : ℝ) ^ (X_exp ⟨0, hk⟩) ≤ T := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have h1 := hXmono ⟨0, hk⟩ i_last (show (0 : ℕ) ≤ i_last.1 from Nat.zero_le _)
          have h2 : 20 * X_exp i_last ≤ grpExpA e0 (l + 1) := grpExpA_ge_self e0 (l + 1)
          exact le_trans h1 (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) h2)
        have hsub : (P_grp l).filter (fun P => P ∈ paramCube T v idx) ⊆
            (scalesG l).biUnion fun m => (S m).filter (fun P => euclidParamNorm (P - cubeCenterA T v idx) < 2 * T) := by
          intro P hP
          obtain ⟨hPg, hPc⟩ := Finset.mem_filter.1 hP
          obtain ⟨m, hm, hPS⟩ := Finset.mem_biUnion.1 (Finset.mem_inter.1 hPg).1
          exact Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_filter.2 ⟨hPS, (mem_paramCube_dist_center_lt hT_pos v idx P hPc).1⟩⟩
        have hreal : (((P_grp l).filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤
            ∑ m ∈ scalesG l, (((S m).filter (fun P => euclidParamNorm (P - cubeCenterA T v idx) < 2 * T)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hT_tau_elo : T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ e_lo := by
          dsimp [T]; rw [← Real.rpow_natCast 2 e_top, ← Real.rpow_natCast 2 e_lo, ← Real.rpow_mul (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hcast : ((e_top * (10 ^ 16 - 1) : ℕ) : ℝ) ≤ ((e_lo * 10 ^ 16 : ℕ) : ℝ) := by
            exact_mod_cast grpExpA_step_tau he0_ge l
          push_cast at hcast; norm_num at hcast
          linarith
        have hsc_card : ((scalesG l).card : ℝ) ≤ (e_top : ℝ) := by
          have hsub_r : scalesG l ⊆ Finset.range e_top := fun m hm => by
            have hsp := grpIdxOf_spec (hm_ge m (Finset.mem_filter.1 hm).1)
            rw [(Finset.mem_filter.1 hm).2] at hsp; exact Finset.mem_range.2 hsp.2
          exact_mod_cast (Finset.card_le_card hsub_r).trans (by rw [Finset.card_range])
        have hsum_m : (((P_grp l).filter (fun P => P ∈ paramCube T v idx)).card : ℝ) ≤
            (e_top : ℝ) * (1200000 * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16)) * T := by
          have hterm : ∀ m ∈ scalesG l,
              (((S m).filter (fun P => euclidParamNorm (P - cubeCenterA T v idx) < 2 * T)).card : ℝ) ≤
                3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * (2 * T) := by
            intro m hm
            have hm_sc := (Finset.mem_filter.1 hm).1
            have hsp := grpIdxOf_spec (hm_ge m hm_sc); rw [(Finset.mem_filter.1 hm).2] at hsp
            have h1 := hSliceBall U m (S m) (by linarith) (hS m hm_sc).2.1 (hS m hm_sc).2.2 (cubeCenterA T v idx) (2 * T) (by linarith)
            refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by linarith))
            have hmax_le : max 1 (2 * T / (2 : ℝ) ^ m) ≤ 20 * T ^ ((1 : ℝ) / 10 ^ 16) := by
              refine max_le (by nlinarith [Real.one_le_rpow hT_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 16)]) ?_
              have h2m_ge : T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ m := hT_tau_elo.trans (pow_le_pow_right₀ (by norm_num) hsp.1)
              calc 2 * T / (2 : ℝ) ^ m ≤ (20 * T) / T ^ (1 - (1 : ℝ) / 10 ^ 16) :=
                    div_le_div₀ (by linarith) (by linarith) (Real.rpow_pos_of_pos hT_pos _) h2m_ge
                _ = 20 * T ^ ((1 : ℝ) / 10 ^ 16) := by
                    rw [mul_div_assoc, show T / T ^ (1 - (1 : ℝ) / 10 ^ 16) = T ^ ((1 : ℝ) / 10 ^ 16) by
                      rw [div_eq_iff (Real.rpow_pos_of_pos hT_pos _).ne', ← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]]
            exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_le 2
          calc _ ≤ ((scalesG l).card : ℝ) * (3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * (2 * T)) := by
                simpa [Finset.sum_const, nsmul_eq_mul] using hreal.trans (Finset.sum_le_sum hterm)
            _ ≤ (e_top : ℝ) * (3000 * U * (20 * T ^ ((1 : ℝ) / 10 ^ 16)) ^ 2 * (2 * T)) :=
                mul_le_mul_of_nonneg_right hsc_card (by positivity)
            _ = (e_top : ℝ) * (1200000 * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16)) * T := by
                rw [mul_pow, ← Real.rpow_natCast (T ^ ((1 : ℝ) / 10 ^ 16)) 2, ← Real.rpow_mul hT_pos.le,
                  show (1 : ℝ) / 10 ^ 16 * (2 : ℕ) = 2 / 10 ^ 16 by ring]; ring
        have het_big : 200000000000000000000 ≤ e_top := by
          have h1 : 200000000000000000000 ≤ X_exp i_last := le_trans (le_max_right _ _) (hXi_ge_Ntop i_last)
          have h2 : e0 ≤ e_top := grpExpA_ge_self e0 (l + 1); dsimp [e0] at h2; omega
        have het_rpow : (e_top : ℝ) ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
          set z : ℝ := (e_top : ℝ) / (2 * 10 ^ 6)
          have hz_ge : (10 ^ 14 : ℝ) ≤ z := by
            have hcast : (200000000000000000000 : ℝ) ≤ (e_top : ℝ) := by exact_mod_cast het_big
            dsimp [z]; linarith
          have h1 : (e_top : ℝ) ≤ Real.exp z := by
            have h2 : z ^ 2 / 2 ≤ Real.exp z := sq_div_two_le_exp (by linarith)
            have hle : (e_top : ℝ) ≤ z ^ 2 / 2 := by
              calc (e_top : ℝ) = (2 * 10 ^ 6) * z := by dsimp [z]; ring
                _ ≤ (z / 2) * z := mul_le_mul_of_nonneg_right (by linarith [hz_ge]) (by linarith [hz_ge])
                _ = z ^ 2 / 2 := by ring
            exact hle.trans h2
          have h2 : Real.exp z ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
            dsimp [T]; rw [← Real.rpow_natCast 2 e_top, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
            refine Real.exp_le_exp.2 ?_
            calc z = (1 / 2) * ((e_top : ℝ) * (1 / 10 ^ 6)) := by dsimp [z]; ring
              _ ≤ Real.log 2 * ((e_top : ℝ) * (1 / 10 ^ 6)) := mul_le_mul_of_nonneg_right hlog2 (by positivity)
          exact h1.trans h2
        have h12e5 : (1200000 : ℝ) ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
          have h1 : (1200000 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
          have h2 : (2 : ℝ) ^ (21 : ℕ) ≤ T ^ ((1 : ℝ) / 10 ^ 6) := by
            dsimp [T]; rw [← Real.rpow_natCast 2 21, ← Real.rpow_natCast 2 e_top, ← Real.rpow_mul (by norm_num)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hcast : (200000000000000000000 : ℝ) ≤ (e_top : ℝ) := by exact_mod_cast het_big
            linarith
          exact h1.trans h2
        refine hsum_m.trans ?_
        rw [show T ^ (1 + (1 : ℝ) / 100000) = T ^ ((1 : ℝ) / 100000) * T by rw [Real.rpow_add hT_pos, Real.rpow_one, mul_comm]]
        refine mul_le_mul_of_nonneg_right ?_ hT_pos.le
        calc (e_top : ℝ) * (1200000 * (2 * U) * T ^ ((2 : ℝ) / 10 ^ 16))
            ≤ T ^ ((1 : ℝ) / 10 ^ 6) * (T ^ ((1 : ℝ) / 10 ^ 6) * T ^ ((1 : ℝ) / 10000000) * T ^ ((2 : ℝ) / 10 ^ 16)) :=
              mul_le_mul het_rpow (mul_le_mul_of_nonneg_right
                (mul_le_mul h12e5 (hU_hi.trans (Real.rpow_le_rpow (by positivity) hX0_le_T (by norm_num)))
                  (by linarith) (by positivity)) (by positivity)) (by positivity) (by positivity)
          _ = T ^ ((1 : ℝ) / 10 ^ 6 + (1 : ℝ) / 10 ^ 6 + (1 : ℝ) / 10000000 + (2 : ℝ) / 10 ^ 16) := by
              rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
          _ ≤ T ^ ((1 : ℝ) / 100000) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      -- Step 4b: Cross-group orthogonality
      have h4c := hStep4c e0 groups v P_grp h_fin he0_ge
        (fun l hl => ⟨fun P hP => hPall_g_rad l hl P (Finset.mem_inter.1 hP).1,
          htop_card l hl, fun P hP => ((hhfin_spec l hl).1 P hP).2, (hhfin_spec l hl).2.1⟩)
        (fun l₁ hl₁ l₂ hl₂ h12 hmod P hP P' hP' =>
          (hhfin_spec l₁ hl₁).2.2.1 P hP P'
            (Finset.mem_biUnion.2 ⟨l₂, Finset.mem_filter.2 ⟨hl₂, h12, hmod.symm⟩, hP'⟩))
      -- Step 4a + Steps 2&3 + bottom-cube slice split for each `l ∈ groups`!
      have hgrp_L2 : ∀ l ∈ groups,
          (eLpNorm (fun p => ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p) 2 μ_pol) ^ (2 : ℕ) ≤
            ENNReal.ofReal ((C_w1 + C_w2 * C_L2_err) * ∑ P ∈ P_grp l, P.2 ^ 2) +
            ENNReal.ofReal (C_w2 * 8) *
              ∑ m ∈ scalesG l, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                (eLpNorm (fun p =>
                  ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                    Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
        intro l hl
        set T := (2 : ℝ) ^ (grpExpA e0 (l + 1))
        have hT100 : 100 ≤ T := by
          have he1 : 10 ≤ grpExpA e0 (l + 1) := le_trans (by norm_num) (le_trans he0_ge (grpExpA_ge_self e0 _))
          exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) he1)
        have hrad_tau_l : ∀ P ∈ P_grp l, T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ P.2 ∧ P.2 < T := fun P hP => by
          refine ⟨?_, (hPall_g_rad l hl P (Finset.mem_inter.1 hP).1).2⟩
          have h1 : T ^ (1 - (1 : ℝ) / 10 ^ 16) ≤ (2 : ℝ) ^ (grpExpA e0 l) := by
            dsimp [T]; rw [← Real.rpow_natCast 2 _, ← Real.rpow_natCast 2 _, ← Real.rpow_mul (by norm_num)]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hcast : ((grpExpA e0 (l + 1) * (10 ^ 16 - 1) : ℕ) : ℝ) ≤ ((grpExpA e0 l * 10 ^ 16 : ℕ) : ℝ) := by
              exact_mod_cast grpExpA_step_tau he0_ge l
            push_cast at hcast; norm_num at hcast
            linarith
          exact h1.trans (hPall_g_rad l hl P (Finset.mem_inter.1 hP).1).1
        have h4w := hStep4w T v (P_grp l) (h_fin l) hT100 hrad_tau_l (htop_card l hl)
          (fun P hP => ((hhfin_spec l hl).1 P hP).2) (hhfin_spec l hl).2.1
        have h23 := (hhfin_spec l hl).2.2.2.2
        -- Split each bottom `X_i`-cube of `P_grp l` across `≤ 2` active dyadic slices `m ∈ scalesG l`!
        set Xi : ℝ := (2 : ℝ) ^ (X_exp i)
        have hXi_pos : 0 < Xi := by positivity
        have hbot_split :
            ∑ idx ∈ activeIdxA Xi v (P_grp l),
              (eLpNorm (fun p =>
                ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube Xi v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) ≤
            ENNReal.ofReal 2 *
              ∑ m ∈ scalesG l, ∑ idx ∈ activeIdxA Xi v (S m ∩ P_ret),
                (eLpNorm (fun p =>
                  ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                    Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
          have hcube_2 : ∀ idx ∈ activeIdxA Xi v (P_grp l),
              let act := (scalesG l).filter (fun m => ((S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx)).Nonempty)
              (eLpNorm (fun p =>
                ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube Xi v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) ≤
              ENNReal.ofReal 2 * ∑ m ∈ act,
                (eLpNorm (fun p =>
                  ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                    Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
            intro idx _ act
            have hact_le2 : act.card ≤ 2 := by
              by_cases hemp : act = ∅
              · simp [hemp]
              · have hne : act.Nonempty := Finset.ne_empty_iff_nonempty.1 hemp
                let m0 := act.min' hne
                have hm0_mem := Finset.min'_mem act hne
                obtain ⟨P0, hP0⟩ := (Finset.mem_filter.1 hm0_mem).2
                have hP0_hi : P0.2 < 2 * (2 : ℝ) ^ m0 :=
                  (hS m0 (Finset.mem_filter.1 (Finset.mem_filter.1 hm0_mem).1).1).2.1 P0
                    (Finset.mem_inter.1 (Finset.mem_filter.1 hP0).1).1 |>.2
                have hsub2 : act ⊆ {m0, m0 + 1} := by
                  intro m hm
                  have hm_ge0 : m0 ≤ m := Finset.min'_le act m hm
                  obtain ⟨P1, hP1⟩ := (Finset.mem_filter.1 hm).2
                  have hP1_lo : (2 : ℝ) ^ m ≤ P1.2 :=
                    (hS m (Finset.mem_filter.1 (Finset.mem_filter.1 hm).1).1).2.1 P1
                      (Finset.mem_inter.1 (Finset.mem_filter.1 hP1).1).1 |>.1
                  have hdiff : P1.2 - P0.2 < Xi := by
                    linarith [(Finset.mem_filter.1 hP0).2.2.1, (Finset.mem_filter.1 hP1).2.2.2]
                  have hXi_lt : Xi < (2 : ℝ) ^ m0 := by
                    dsimp [Xi]; refine pow_lt_pow_right₀ (by norm_num) ?_
                    have h1 : 20 * X_exp i_last ≤ m0 := hm_ge m0 (Finset.mem_filter.1 (Finset.mem_filter.1 hm0_mem).1).1
                    have h2 := hXmono i i_last (show i.1 ≤ i_last.1 by dsimp [i_last]; omega); have h3 := hXi_ge_Ntop i; have h4 : 1 ≤ N_top := le_trans (by norm_num) (le_max_right N_min _); omega
                  have hlt_exp : m < m0 + 2 := by
                    by_contra hge; push Not at hge
                    have h4 : 4 * (2 : ℝ) ^ m0 ≤ (2 : ℝ) ^ m := by
                      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
                      rw [pow_add] at this; norm_num at this; linarith
                    linarith
                  have hcases : m = m0 ∨ m = m0 + 1 := by omega
                  rcases hcases with rfl | rfl <;> simp
                exact (Finset.card_le_card hsub2).trans Finset.card_le_two
            have hpart_idx : (P_grp l).filter (fun P => P ∈ paramCube Xi v idx) =
                act.biUnion fun m => (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx) := by
              ext P; simp only [Finset.mem_filter, Finset.mem_biUnion, act, P_grp, P_all_g, Finset.mem_inter]
              constructor
              · rintro ⟨⟨⟨m, hm, hPS⟩, hPr⟩, hPc⟩
                exact ⟨m, ⟨hm, ⟨P, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hPS, hPr⟩, hPc⟩⟩⟩, ⟨hPS, hPr⟩, hPc⟩
              · rintro ⟨m, ⟨hm, _⟩, ⟨hPS, hPr⟩, hPc⟩
                exact ⟨⟨⟨m, hm, hPS⟩, hPr⟩, hPc⟩
            have hdisj_idx : Set.PairwiseDisjoint (↑act) fun m => (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx) :=
              fun m₁ hm₁ m₂ hm₂ hne =>
                (hS_disj (Finset.mem_filter.1 (Finset.mem_filter.1 hm₁).1).1
                  (Finset.mem_filter.1 (Finset.mem_filter.1 hm₂).1).1 hne).mono
                  (fun _ h => (Finset.mem_inter.1 (Finset.mem_filter.1 h).1).1)
                  (fun _ h => (Finset.mem_inter.1 (Finset.mem_filter.1 h).1).1)
            have hfn_eq : (fun p => ∑ P ∈ (P_grp l).filter (fun P => P ∈ paramCube Xi v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) =
                fun p => ∑ m ∈ act, ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p := by
              ext p; rw [hpart_idx]; exact Finset.sum_biUnion hdisj_idx
            rw [hfn_eq]
            have hcs := eLpNorm_two_sq_finset_sum_le μ_pol act (fun m p =>
              ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                Assembly3DProp63L1.polarDensity P (h_amp P) p) fun m _ =>
              (memLp_two_finset_sum _ _ fun P hP =>
                (polarDensity_regularity c₀ C₀ hc₀ hc₀C₀ P (h_amp P)
                  (hh_amp P (Finset.mem_inter.1 (Finset.mem_filter.1 hP).1).2).2
                  (fun ρ hρ u => hh_supp P (Finset.mem_inter.1 (Finset.mem_filter.1 hP).1).2 ρ
                    (fun h1 => hρ ⟨by linarith [h1.1], by linarith [h1.2]⟩) u)).2.2.2.2).aestronglyMeasurable
            refine hcs.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
            rw [show ENNReal.ofReal 2 = (2 : ℕ) by norm_num]
            exact_mod_cast hact_le2
          refine (Finset.sum_le_sum hcube_2).trans ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          -- Extend inner sum from `act(idx)` to `scalesG l`, swap sums, and restrict to `activeIdxA Xi v (S m ∩ P_ret)`!
          have hext : ∀ idx ∈ activeIdxA Xi v (P_grp l),
              ∑ m ∈ (scalesG l).filter (fun m => ((S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx)).Nonempty),
                (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) ≤
              ∑ m ∈ scalesG l,
                (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := fun _ _ =>
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          refine (Finset.sum_le_sum hext).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun m hm => ?_
          have hsub_act : activeIdxA Xi v (S m ∩ P_ret) ⊆ activeIdxA Xi v (P_grp l) :=
            Finset.image_subset_image fun P hP =>
              Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨m, hm, (Finset.mem_inter.1 hP).1⟩, (Finset.mem_inter.1 hP).2⟩
          refine (Finset.sum_subset hsub_act fun idx _ hnot => ?_).symm.le
          have hemp : (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro P hP; obtain ⟨hPm, hPc⟩ := Finset.mem_filter.1 hP
            have heq := (mem_paramCube_iff_cubeIdxA hXi_pos v P idx).1 hPc
            exact hnot (heq ▸ Finset.mem_image_of_mem _ hPm)
          simp [hemp]
        calc (eLpNorm (fun p => ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p) 2 μ_pol) ^ (2 : ℕ)
            ≤ ENNReal.ofReal (C_w1 * ∑ P ∈ P_grp l, P.2 ^ 2) +
              ENNReal.ofReal C_w2 * (ENNReal.ofReal (C_L2_err * ∑ P ∈ P_grp l, P.2 ^ 2) +
                ENNReal.ofReal 4 * (ENNReal.ofReal 2 *
                  ∑ m ∈ scalesG l, ∑ idx ∈ activeIdxA Xi v (S m ∩ P_ret),
                    (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                      Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ))) :=
              h4w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (h23.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbot_split zero_le))) zero_le))
          _ = ENNReal.ofReal ((C_w1 + C_w2 * C_L2_err) * ∑ P ∈ P_grp l, P.2 ^ 2) +
              ENNReal.ofReal (C_w2 * 8) *
                ∑ m ∈ scalesG l, ∑ idx ∈ activeIdxA Xi v (S m ∩ P_ret),
                  (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube Xi v idx),
                    Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
              rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul hCw2.le, ← ENNReal.ofReal_mul hCw2.le, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (mul_nonneg hCw1.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  (mul_nonneg hCw2.le (mul_nonneg hCL2e.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))]
              congr 1 <;> congr 1 <;> ring
      -- Combine `h4c` with `hgrp_L2` summed over `l ∈ groups`!
      have hscales_disj : Set.PairwiseDisjoint (↑groups) scalesG := fun l₁ _ l₂ _ hne =>
        Finset.disjoint_left.2 fun m h1 h2 => hne (by rw [← (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2])
      have hscales_union : groups.biUnion scalesG = scales_p := by
        ext m; simp only [Finset.mem_biUnion, scalesG, groups, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hm, _⟩; exact hm
        · intro hm; exact ⟨grpIdxOf e0 m, ⟨m, hm, rfl⟩, hm, rfl⟩
      have hsum_sc : ∑ l ∈ groups, ∑ m ∈ scalesG l, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
            (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
              Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) =
          ∑ m ∈ scales_p, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
            (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
              Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
        rw [← Finset.sum_biUnion hscales_disj, hscales_union]
      refine h4c.trans ?_
      calc ENNReal.ofReal (C_cr1 * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2) +
            ENNReal.ofReal C_cr2 * ∑ l ∈ groups,
              (eLpNorm (fun p => ∑ P ∈ P_grp l, Assembly3DProp63L1.polarDensity P (h_fin l P) p) 2 μ_pol) ^ (2 : ℕ)
          ≤ ENNReal.ofReal (C_cr1 * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2) +
            ENNReal.ofReal C_cr2 * ∑ l ∈ groups,
              (ENNReal.ofReal ((C_w1 + C_w2 * C_L2_err) * ∑ P ∈ P_grp l, P.2 ^ 2) +
               ENNReal.ofReal (C_w2 * 8) *
                 ∑ m ∈ scalesG l, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                   (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                     Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgrp_L2) zero_le)
        _ = ENNReal.ofReal ((C_cr1 + C_cr2 * (C_w1 + C_w2 * C_L2_err)) * ∑ l ∈ groups, ∑ P ∈ P_grp l, P.2 ^ 2) +
            ENNReal.ofReal (C_cr2 * C_w2 * 8) *
              ∑ m ∈ scales_p, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sc, mul_add, ← add_assoc, ← mul_assoc,
              ← ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              ← Finset.mul_sum, ← ENNReal.ofReal_mul hCcr2.le, ← ENNReal.ofReal_mul hCcr2.le,
              ← ENNReal.ofReal_add (mul_nonneg hCcr1.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (mul_nonneg hCcr2.le (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)))]
            congr 1 <;> congr 1 <;> ring
        _ ≤ ENNReal.ofReal (C_L2 * M₀) +
            ENNReal.ofReal C_L2 *
              ∑ m ∈ scales_p, ∑ idx ∈ activeIdxA ((2 : ℝ) ^ (X_exp i)) v (S m ∩ P_ret),
                (eLpNorm (fun p => ∑ P ∈ (S m ∩ P_ret).filter (fun P => P ∈ paramCube ((2 : ℝ) ^ (X_exp i)) v idx),
                  Assembly3DProp63L1.polarDensity P (h_amp P) p) 2 μ_pol) ^ (2 : ℕ) := by
            refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
            · have h1 : C_cr1 + C_cr2 * (C_w1 + C_w2 * C_L2_err) ≤ C_L2 := by
                dsimp [C_L2]; linarith [le_max_left (C_cr1 + C_cr2 * (C_w1 + C_w2 * C_L2_err)) (C_cr2 * C_w2 * 8)]
              exact mul_le_mul h1 hM_ret_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (by dsimp [C_L2]; positivity)
            · dsimp [C_L2]; linarith [le_max_right (C_cr1 + C_cr2 * (C_w1 + C_w2 * C_L2_err)) (C_cr2 * C_w2 * 8)]

end

end ZeroLossLocalSmoothing.Proofs.Assembly3DProp63Assemble
