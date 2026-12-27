-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Proofs.ContinuousAndWeighted
import all ZeroLossLocalSmoothing.Proofs.ContinuousAnnular
import all ZeroLossLocalSmoothing.Proofs.ContinuousAndWeighted

/-!
# Absolute convergence in Proposition E.1 (version 2)

Use the reproducing kernel to obtain an integrable representative against the
variation measure, then transfer back to the given kernel almost everywhere.
The public signatures retain LS, RS and radiality to match the two estimates.
Only the exponent range, Lp hypotheses and Fourier support enter the
absolute convergence argument for a measure with finite unit-cell norm.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- Cell masses of a pushforward, for both the identity and a graph parametrization.
The preimage of each cube has volume at most one. -/
private lemma cell_masses_lp {m d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {Φ : Space m → Space d} (hΦ : Measurable Φ)
    (hvol : ∀ ν, volume (Φ ⁻¹' unitCube d ν) ≤ 1)
    {g : Space m → ℂ} (hg : AEStronglyMeasurable g volume) :
    (∑' ν : Fin d → ℤ, (∫⁻ u in Φ ⁻¹' unitCube d ν, ‖g u‖ₑ) ^ p) ^ (1 / p) ≤
      eLpNorm g (ENNReal.ofReal p) volume := by
  have hp : 0 < p := by linarith
  have hsum : ∑' ν : Fin d → ℤ, (∫⁻ u in Φ ⁻¹' unitCube d ν, ‖g u‖ₑ) ^ p ≤
      ∫⁻ u, ‖g u‖ₑ ^ p := by
    have hdj : Pairwise (fun i j => Disjoint (Φ ⁻¹' unitCube d i) (Φ ⁻¹' unitCube d j)) :=
      fun _ _ h => (unitCube_pairwiseDisjoint d h).preimage Φ
    calc
      _ ≤ ∑' ν : Fin d → ℤ, ∫⁻ u in Φ ⁻¹' unitCube d ν, ‖g u‖ₑ ^ p := by
        refine tsum_le_tsum fun ν => lintegral_rpow_le_of_measure_le_one ?_ hp1
          hg.aemeasurable.eNorm.restrict
        rw [Measure.restrict_apply_univ]
        exact hvol ν
      _ = ∫⁻ u in ⋃ ν, Φ ⁻¹' unitCube d ν, ‖g u‖ₑ ^ p :=
        (lintegral_iUnion (fun ν => hΦ (measurableSet_unitCube d ν)) hdj _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hg, ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_le_rpow hsum (by positivity)

/-- The decay estimate for the reproducing kernel gives absolute convergence at
every center after smoothing. The same majorant controls the full kernel and both radial pieces. -/
private lemma smoothed_integrable_variation {d : ℕ} {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {H K : Space d → ℂ} (hH : Continuous H) {C : ℝ} (hC : 0 < C)
    (hdecay : ∀ w, ‖H w‖ ≤ C * (1 + ‖w‖) ^ (-(2 * (d : ℝ))))
    (hK : StronglyMeasurable K) (hKp : eLpNorm K (ENNReal.ofReal p) volume < ⊤)
    (μ : LocallyFiniteComplexMeasure d) (hμ : unitCellNorm p μ < ⊤) (x : Space d) :
    Integrable (fun y => ∫ z, H (x - y - z) * K z) μ.variation := by
  have hp0 : 0 < p := by linarith
  let q := p / (p - 1)
  have hp_le_q : p ≤ q := by
    dsimp only [q]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hsm : StronglyMeasurable (fun v : Space d × Space d => H (x - v.1 - v.2) * K v.2) :=
    (hH.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).stronglyMeasurable.mul
      (hK.comp_measurable measurable_snd)
  refine ⟨hsm.integral_prod_right'.aestronglyMeasurable, ?_⟩
  show ∫⁻ y, ‖∫ z, H (x - y - z) * K z‖ₑ ∂μ.variation < ⊤
  obtain ⟨S, _, hS_le⟩ := tsum_intVec_decay_le d
  let a : (Fin d → ℤ) → ℝ≥0∞ := fun l => ENNReal.ofReal ((1 + ‖intVec d l‖) ^ (-(2 * (d : ℝ))))
  let b : (Fin d → ℤ) → ℝ≥0∞ := fun k => ∫⁻ z in unitCube d k, ‖K z‖ₑ
  have hb_lp : (∑' k : Fin d → ℤ, b k ^ p) ^ (1 / p) ≤ eLpNorm K (ENNReal.ofReal p) volume :=
    cell_masses_lp hp1 (Φ := id) measurable_id (fun k => (volume_unitCube k).le) hK.aestronglyMeasurable
  let m_x : Fin d → ℤ := fun i => ⌊x i⌋
  have hx_mem : x ∈ unitCube d m_x := fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
  let K_3 : ℝ := (1 + 3 * Real.sqrt d) ^ (2 * (d : ℝ))
  have hK3_pos : 0 < K_3 := Real.rpow_pos_of_pos (by positivity) _
  let c : (Fin d → ℤ) → ℝ≥0∞ := fun ν => μ.variation (unitCube d ν)
  -- Decompose both variables into cells. The three cube errors enter K_3.
  have hfin_outer :
      ∫⁻ y : Space d, (∫⁻ z : Space d, ‖H (x - y - z)‖ₑ * ‖K z‖ₑ) ∂μ.variation < ⊤ := by
    have hstep1 :
        ∫⁻ y : Space d, (∫⁻ z : Space d, ‖H (x - y - z)‖ₑ * ‖K z‖ₑ) ∂μ.variation ≤
          ENNReal.ofReal (C * K_3) *
            ∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) * c ν := by
      rw [lintegral_eq_tsum_unitCube _ μ.variation, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ν => ?_
      have hinner_y : ∀ y ∈ unitCube d ν,
          ∫⁻ z : Space d, ‖H (x - y - z)‖ₑ * ‖K z‖ₑ ≤
            ENNReal.ofReal (C * K_3) * ∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k := by
        intro y hy
        rw [lintegral_eq_tsum_unitCube _ volume, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k => ?_
        calc ∫⁻ z in unitCube d k, ‖H (x - y - z)‖ₑ * ‖K z‖ₑ
            ≤ ∫⁻ z in unitCube d k, ENNReal.ofReal (C * K_3) * a ((m_x - ν) - k) * ‖K z‖ₑ := by
              refine setLIntegral_mono_ae' (measurableSet_unitCube d k) ?_
              filter_upwards with z hz
              refine mul_le_mul' ?_ le_rfl
              rw [← ofReal_norm_eq_enorm']
              have htri : intVec d ((m_x - ν) - k) =
                  (intVec d m_x - x) + (x - y - z) + (y - intVec d ν) + (z - intVec d k) := by
                have h1 : intVec d ((m_x - ν) - k) = intVec d m_x - intVec d ν - intVec d k := by
                  ext i; simp [intVec_apply]
                rw [h1]; abel
              have hdist : 1 + ‖intVec d ((m_x - ν) - k)‖ ≤
                  (1 + 3 * Real.sqrt d) * (1 + ‖x - y - z‖) := by
                have hn1 : ‖intVec d m_x - x‖ ≤ Real.sqrt d := by
                  rw [norm_sub_rev]; exact norm_sub_intVec_le_of_unitCube hx_mem
                have hn2 : ‖y - intVec d ν‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hy
                have hn3 : ‖z - intVec d k‖ ≤ Real.sqrt d := norm_sub_intVec_le_of_unitCube hz
                have hnorm : ‖intVec d ((m_x - ν) - k)‖ ≤ 3 * Real.sqrt d + ‖x - y - z‖ := by
                  calc ‖intVec d ((m_x - ν) - k)‖
                      = ‖(intVec d m_x - x) + (x - y - z) + (y - intVec d ν) + (z - intVec d k)‖ := by
                        rw [htri]
                    _ ≤ ‖(intVec d m_x - x) + (x - y - z) + (y - intVec d ν)‖ + ‖z - intVec d k‖ :=
                        norm_add_le _ _
                    _ ≤ (‖(intVec d m_x - x) + (x - y - z)‖ + ‖y - intVec d ν‖) + ‖z - intVec d k‖ :=
                        add_le_add (norm_add_le _ _) le_rfl
                    _ ≤ ((‖intVec d m_x - x‖ + ‖x - y - z‖) + ‖y - intVec d ν‖) + ‖z - intVec d k‖ :=
                        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
                    _ ≤ 3 * Real.sqrt d + ‖x - y - z‖ := by linarith
                nlinarith [Real.sqrt_nonneg d, norm_nonneg (x - y - z)]
              have hdec := rpow_neg_two_d_le_of_le_mul (d := d)
                (by positivity) (by positivity) (by positivity) hdist
              rw [← ENNReal.ofReal_mul (mul_nonneg hC.le hK3_pos.le)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc ‖H (x - y - z)‖
                  ≤ C * (1 + ‖x - y - z‖) ^ (-(2 * (d : ℝ))) := hdecay (x - y - z)
                _ ≤ C * (K_3 * (1 + ‖intVec d ((m_x - ν) - k)‖) ^ (-(2 * (d : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hdec hC.le
                _ = (C * K_3) * (1 + ‖intVec d ((m_x - ν) - k)‖) ^ (-(2 * (d : ℝ))) := by ring
          _ = ENNReal.ofReal (C * K_3) * (a ((m_x - ν) - k) * b k) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
                  mul_assoc]
      calc ∫⁻ y in unitCube d ν, (∫⁻ z : Space d, ‖H (x - y - z)‖ₑ * ‖K z‖ₑ) ∂μ.variation
          ≤ ∫⁻ _ in unitCube d ν,
              ENNReal.ofReal (C * K_3) * ∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k ∂μ.variation := by
            refine setLIntegral_mono_ae' (measurableSet_unitCube d ν) ?_
            filter_upwards with y hy
            exact hinner_y y hy
        _ = ENNReal.ofReal (C * K_3) * ((∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) * c ν) := by
            rw [lintegral_const, Measure.restrict_apply_univ, mul_assoc]
    -- Apply Hölder to the cell masses and discrete Young to the smoothed kernel.
    have hhold : ∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) * c ν ≤
        (∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) ^ p) ^ (1 / p) *
          (∑' ν : Fin d → ℤ, c ν ^ q) ^ (1 / q) :=
      tsum_holder_le hp1 (fun ν => ∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) c
    have hshift_ab :
        (∑' ν : Fin d → ℤ, (∑' k : Fin d → ℤ, a ((m_x - ν) - k) * b k) ^ p) ^ (1 / p) =
          (∑' ν' : Fin d → ℤ, (∑' k : Fin d → ℤ, a (ν' - k) * b k) ^ p) ^ (1 / p) := by
      congr 1
      exact (Equiv.subLeft m_x).tsum_eq (fun ν' => (∑' k : Fin d → ℤ, a (ν' - k) * b k) ^ p)
    rw [hshift_ab] at hhold
    have hfirst_lt : (∑' ν' : Fin d → ℤ, (∑' k : Fin d → ℤ, a (ν' - k) * b k) ^ p) ^ (1 / p) < ⊤ :=
      lt_of_le_of_lt
        (le_trans (discrete_young_tsum_le hp1 a b) (mul_le_mul' hS_le hb_lp))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKp)
    have hsecond_lt : (∑' ν : Fin d → ℤ, c ν ^ q) ^ (1 / q) < ⊤ :=
      lt_of_le_of_lt (unitCellNorm_le_of_le hp0 hp_le_q μ) hμ
    exact lt_of_le_of_lt hstep1
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt hhold (ENNReal.mul_lt_top hfirst_lt hsecond_lt)))

  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hfin_outer
  refine le_trans (enorm_integral_le_lintegral_enorm' _) (lintegral_mono fun z => ?_)
  exact (eNorm_mul _ _).le

/-- For the given representative of a band-limited kernel, the only exceptional
centers arise when passing from the reproducing formula to a translated slice. -/
private lemma ae_integrable_variation {d : ℕ} {p a b : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (ha : 0 < a) (hab : a < b)
    {K : Space d → ℂ} (hK : AEStronglyMeasurable K volume)
    (hKp : eLpNorm K (ENNReal.ofReal p) volume < ⊤)
    (hsupp : DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b})
    (μ : LocallyFiniteComplexMeasure d) (hμ : unitCellNorm p μ < ⊤) :
    ∀ᵐ x ∂volume, Integrable (fun y => K (x - y)) μ.variation := by
  have : IsFiniteMeasureOnCompacts μ.variation := μ.isFiniteOnCompacts
  obtain ⟨χ, hs, hc, ht, hone⟩ := exists_radial_cutoff_nhds ha hab
  let H : Space d → ℂ := invFourierTransform (fun ξ : Space d => χ ‖ξ‖)
  have hH : Continuous H := (invFourierTransform_radial_continuous_and_bound hs hc ht).1
  obtain ⟨C, hC, hdec⟩ := invFourierTransform_radial_decay (d := d) hs hc ht (2 * d)
  have hdecay : ∀ w, ‖H w‖ ≤ C * (1 + ‖w‖) ^ (-(2 * (d : ℝ))) :=
    fun w => by simpa [H] using hdec w
  let K₀ := hK.mk K
  have hK₀p : eLpNorm K₀ (ENNReal.ofReal p) volume < ⊤ :=
    (eLpNorm_congr_ae hK.ae_eq_mk).symm.trans_lt hKp
  let F : Space d → ℂ := fun t => ∫ z, H (t - z) * K₀ z
  have heq : K =ᵐ[volume] F := by
    refine (radial_reproducing_conv hp1 hp2 ha hab hs hc ht hone hK hKp hsupp).trans ?_
    filter_upwards with t
    refine integral_congr_ae ?_
    filter_upwards [hK.ae_eq_mk] with z hz
    exact congrArg (H (t - z) * ·) hz
  -- The shear (x, y) ↦ (x - y, y) preserves volume × variation.
  have hprod : ∀ᵐ v ∂(volume.prod μ.variation), K (v.1 - v.2) = F (v.1 - v.2) :=
    (measurePreserving_sub_prod volume μ.variation).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae heq)
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
  exact (smoothed_integrable_variation hp1 hp2 hH hC hdecay hK.stronglyMeasurable_mk
    hK₀p μ hμ x).congr (Filter.EventuallyEq.symm hx)

/-- **Proposition E.1 (version 2), measure part.** The integral defining
`convWithMeasure K μ` converges absolutely for almost every center. -/
theorem thm_1_1_iii_unit_cell_ae_integrable
    (d : ℕ) (hd : 3 ≤ d)
    (p a b : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) (ha : 0 < a) (hab : a < b)
    (K : Space d → ℂ) (hK : AEStronglyMeasurable K volume)
    (hKp : eLpNorm K (ENNReal.ofReal p) volume < ⊤)
    (hsupp : DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b})
    (μ : LocallyFiniteComplexMeasure d) (hμ : unitCellNorm p μ < ⊤) :
    ∀ᵐ x ∂volume, Integrable (fun y => K (x - y) * μ.density y) μ.variation := by
  filter_upwards [ae_integrable_variation hp1 (hpc.trans (pCrit_lt_two hd)) ha hab
    hK hKp hsupp μ hμ] with x hx
  exact hx.mul_bdd (c := 1) μ.measurable_density.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (μ.norm_density y).le)

/-- The variation obtained by pushing forward ‖g‖ du is locally finite, even for
a merely measurable graph. Compact sets project to compact sets in the base. -/
private lemma graph_variation_bound {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    (Γ : Space (d - 1) → ℝ) (hΓ : Measurable Γ)
    (g : Space (d - 1) → ℂ) (hg : AEStronglyMeasurable g volume)
    (hgp : eLpNorm g (ENNReal.ofReal p) volume < ⊤) :
    ∃ μ : LocallyFiniteComplexMeasure d,
      μ.variation = Measure.map (embedGraph d Γ) (volume.withDensity fun u => ‖g u‖ₑ) ∧
      unitCellNorm p μ < ⊤ := by
  let Φ := embedGraph d Γ
  have hΦ : Measurable Φ := measurable_embedGraph d Γ hΓ
  let ν := Measure.map Φ (volume.withDensity fun u => ‖g u‖ₑ)
  have hmap : ∀ s, MeasurableSet s → ν s = ∫⁻ u in Φ ⁻¹' s, ‖g u‖ₑ := by
    intro s hs
    rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs)]
  have hfin : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro s hs
    rw [hmap s hs.measurableSet]
    have hsub : Φ ⁻¹' s ⊆ projFirst d '' s :=
      fun u hu => ⟨Φ u, hu, projFirst_embedGraph d Γ u⟩
    have hmem : MemLp g (ENNReal.ofReal p) volume :=
      (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp1))).mpr hgp
    have hp : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp1.le
    exact (((hmem.locallyIntegrable hp).integrableOn_isCompact
      (hs.image (continuous_projFirst d))).mono_set hsub).hasFiniteIntegral
  have hvol : ∀ ν, volume (Φ ⁻¹' unitCube d ν) ≤ 1 := by
    intro ν
    let ν' : Fin (d - 1) → ℤ := fun j => ν ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩
    have hsub : Φ ⁻¹' unitCube d ν ⊆ unitCube (d - 1) ν' := by
      intro u hu
      rw [← projFirst_embedGraph d Γ u]
      exact fun j => hu ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le d 1)⟩
    exact (measure_mono hsub).trans (volume_unitCube ν').le
  refine ⟨⟨ν, hfin, fun _ => 1, measurable_const, fun _ => norm_one⟩, rfl, ?_⟩
  change (∑' k, (ν (unitCube d k)) ^ p) ^ (1 / p) < ⊤
  simp_rw [fun k => hmap _ (measurableSet_unitCube d k)]
  exact (cell_masses_lp hp1 hΦ hvol hg).trans_lt hgp

/-- **Proposition E.1 (version 2), graph part.** The integral over a measurable
graph with Lp density converges absolutely for almost every center. -/
theorem thm_1_1_iii_graph_ae_integrable
    (d : ℕ) (hd : 3 ≤ d)
    (p a b : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) (ha : 0 < a) (hab : a < b)
    (K : Space d → ℂ) (hK : AEStronglyMeasurable K volume)
    (hKp : eLpNorm K (ENNReal.ofReal p) volume < ⊤)
    (hsupp : DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b})
    (Γ : Space (d - 1) → ℝ) (hΓ : Measurable Γ)
    (g : Space (d - 1) → ℂ) (hg : AEStronglyMeasurable g volume)
    (hgp : eLpNorm g (ENNReal.ofReal p) volume < ⊤) :
    ∀ᵐ x ∂volume, Integrable (fun u => K (x - embedGraph d Γ u) * g u) volume := by
  obtain ⟨μ, hmap, hμ⟩ := graph_variation_bound hp1 Γ hΓ g hg hgp
  filter_upwards [ae_integrable_variation hp1 (hpc.trans (pCrit_lt_two hd)) ha hab
    hK hKp hsupp μ hμ] with x hx
  rw [hmap] at hx
  have hw : AEMeasurable (fun u => ‖g u‖₊) volume :=
    continuous_nnNorm.measurable.comp_aemeasurable hg.aemeasurable
  have hwK := (integrable_withDensity_iff_integrable_smul₀ hw).mp
    (hx.comp_measurable (measurable_embedGraph d Γ hΓ))
  -- Restore the phase only after pulling integrability back to the base.
  let phase := fun u => g u / (‖g u‖ : ℂ)
  have hphase : AEStronglyMeasurable phase volume :=
    (hg.aemeasurable.div (Complex.continuous_ofReal.measurable.comp_aemeasurable
      hg.norm.aemeasurable)).aestronglyMeasurable
  have hle : ∀ u, ‖phase u‖ ≤ 1 := by
    intro u
    by_cases hu : g u = 0
    · simp [phase, hu]
    · simp [phase, div_self (norm_ne_zero_iff.mpr hu)]
  refine (hwK.mul_bdd hphase (Filter.Eventually.of_forall hle)).congr ?_
  filter_upwards with u
  change (‖g u‖₊ • K (x - embedGraph d Γ u)) * phase u = _
  rw [NNReal.smul_def, coe_nnNorm, Complex.real_smul, mul_comm _ (K _), mul_assoc]
  by_cases hu : g u = 0
  · simp [phase, hu]
  · dsimp only [phase]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))]

end
end ZeroLossLocalSmoothing.Proofs
