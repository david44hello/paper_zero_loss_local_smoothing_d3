-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Inputs
public import ZeroLossLocalSmoothing.Proofs.AnnularScaling
public import ZeroLossLocalSmoothing.Proofs.AbsoluteConvolution
public import ZeroLossLocalSmoothing.Proofs.NullLineObstruction
public import ZeroLossLocalSmoothing.Proofs.Matching3D
public import ZeroLossLocalSmoothing.Proofs.WideContact3D
public import ZeroLossLocalSmoothing.Proofs.Mult3D
public import ZeroLossLocalSmoothing.Proofs.LocalEphi
public import ZeroLossLocalSmoothing.Proofs.StationaryPhase
public import ZeroLossLocalSmoothing.Proofs.ExtensionsAndPolish

public import ZeroLossLocalSmoothing.Proofs.SobolevExtension
public import ZeroLossLocalSmoothing.Proofs.WaveBounds
public import ZeroLossLocalSmoothing.Proofs.SphereExtension
public import ZeroLossLocalSmoothing.Proofs.Assembly3D
public import ZeroLossLocalSmoothing.Proofs.AverageProjection
import all ZeroLossLocalSmoothing.Proofs.Assembly3DLatitude
public import ZeroLossLocalSmoothing.Proofs.HighDimSph
public import ZeroLossLocalSmoothing.Paper.StatementsWire

/-!
# Spherical measures, local smoothing and radial multipliers

Names and internal cross-references retain the numbering of version 1 (Zenodo 25643897).
In version 2 (Zenodo 25662883), the spherical estimates are Theorem 1.3 and Proposition
E.1, the multiplier tests are Theorems 1.4 and 1.5, and the geometric estimates occur
in Remark 3.1 and Propositions 3.4 and 3.5. Theorem 1.2(i) includes both the version 1 half-wave estimate and the version 2
sum of absolute values on Schwartz data.

LS denotes `UnitTimeAnnular` and RS denotes `ConeReverseSquareFunction`. The continuous
spherical inequality includes a bounded extension from dense data.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff

namespace ZeroLossLocalSmoothing.Paper

noncomputable section

/-- The level-set estimate in all dimensions. The geometric proof is specific to
dimension three. In higher dimensions the summation uses the additional decay. -/
private lemma masterDistEst_all (d : ℕ) (hd : 3 ≤ d)
    (hunit : UnitTimeAnnular d) (hRS : ConeReverseSquareFunction d) :
    Proofs.MasterDistEst d := by
  have hLS := criticalAnnularLocalSmoothing_of_unitTimeAnnular hd hunit
  have hSig := Proofs.lem_2_1_sigma_expansion d hd
  have hEphi := Proofs.lem_3_1_local_Ephi d hd hLS hSig
  have hSS := Proofs.lem_2_3_single_scale d hd hLS
  by_cases h3 : d = 3
  · subst d
    exact Proofs.prop_2_4_master_dist_est_3d hSS
      (Proofs.prop_3_3_local_iter_regime_I hEphi hRS)
      (Proofs.lem_5_4_avg_proj_mult_3d (Proofs.lem_3_2_iterated_RS_j0 3 hd hEphi))
  · exact Proofs.prop_2_4_master_dist_est_high_dim d (by omega) hLS hRS hEphi hSS hSig
      (Proofs.lem_2_2_FP_asymp d hd hSig)

/-! ### Theorem 1.3 and Proposition E.1 of version 2 -/

/-- **Theorem 1.3(i) (version 2).**
For d ≥ 3 and 1 < p < 2d/(d+1), assume LS and RS. Fix a smooth cutoff with compact support in
(0,∞). For finite sets of center-radius pairs 1-separated in Euclidean (d+1)-space, each
radius at least one, both the smoothed sphere and half-wave bounds hold for arbitrary complex
coefficients. The constant is independent of the set, radii and coefficients. -/
theorem thm_1_1_i_discrete_spherical_measures
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : UnitTimeAnnular d)
    (hRS : ConeReverseSquareFunction d)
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
  exact PaperWire.thm_1_1_i_wire d hd (masterDistEst_all d hd hLS hRS)
    p hp1 hpc χ hχ_smooth hχ_cpt hχ_supp

/-- **Theorem 1.3(ii) (version 2).**
For d ≥ 3 and 1 < p < 2d/(d+1), assume LS and RS. Take a Schwartz kernel whose Fourier
transform and derivatives of orders below d+2 vanish at zero. For some C > 0 exactly one
continuous linear operator of norm at most C from Lp with measure r^(d−1) dy dr on positive
radii to spatial Lp agrees almost everywhere with convolution by the kernel and unnormalized
spherical surface measure on bounded measurable data of compact support away from radius
zero. -/
theorem thm_1_1_ii_continuous_sph
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : UnitTimeAnnular d)
    (hRS : ConeReverseSquareFunction d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (ψ : SchwartzMap (Space d) ℂ)
    (hψ_vanish : ∀ k : ℕ, k < d + 2 →
      iteratedFDeriv ℝ k (fourierTransform (fun x => ψ x)) 0 = 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (h : Space d × ℝ → ℂ),
        AEStronglyMeasurable h (volume.prod volume) →
        (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
          (∀ z, ‖h z‖ ≤ M) ∧
          (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
        eLpNorm (sphereConvOp (fun x => ψ x) h) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (d - 1)) *
                ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)) ∧
      (let _ : Fact (1 ≤ ENNReal.ofReal p) :=
         ⟨ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal hp1.le)⟩
       let ν := (volume : Measure (Space d)).prod
         (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
           (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1))))
       ∃! T : Lp ℂ (ENNReal.ofReal p) ν →L[ℂ]
           Lp ℂ (ENNReal.ofReal p) (volume : Measure (Space d)),
         ‖T‖ ≤ C ∧
         ∀ (h : Space d × ℝ → ℂ),
           AEStronglyMeasurable h (volume.prod volume) →
           (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
             (∀ z, ‖h z‖ ≤ M) ∧
             (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
           ∃ hm : MemLp h (ENNReal.ofReal p) ν,
             ⇑(T (hm.toLp h)) =ᵐ[volume] sphereConvOp (fun x => ψ x) h) := by
  exact thm_1_1_ii_continuous_sph_of_dense d p hp1 ψ
    (PaperWire.thm_1_1_ii_wire d hd (masterDistEst_all d hd hLS hRS)
      p hp1 hpc ψ hψ_vanish)

/-- **Proposition E.1 and graph estimate (version 2).**
For d ≥ 3 and 1 < p < 2d/(d+1), assume LS and RS. Let K be a radial Lp kernel with
distributional Fourier support in a ≤ ‖ξ‖ ≤ b, where 0 < a < b. For a locally finite complex
measure μ in polar form with finite unit-cell norm (ℓp of variation masses on unit lattice
cubes), the Lp norm of its convolution with K is bounded by a constant depending on d,p,a,b
times the Lp norm of K times the unit-cell norm of μ. The graph bound holds for measurable
graphs over (d−1)-space with Lp density. The two integrals converge absolutely almost
everywhere. -/
theorem thm_1_1_iii_unit_cell_and_graphs
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : UnitTimeAnnular d)
    (hRS : ConeReverseSquareFunction d)
    (p a b : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (K : Space d → ℂ),
        AEStronglyMeasurable K volume →
        (∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → K x₁ = K x₂) →
        eLpNorm K (ENNReal.ofReal p) volume < ⊤ →
        DistFourierSuppIn K {ξ : Space d | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} →
        ∀ (μ : LocallyFiniteComplexMeasure d),
          unitCellNorm p μ < ⊤ →
          (∀ᵐ x ∂volume, Integrable (fun y => K (x - y) * μ.density y) μ.variation) ∧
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
          (∀ᵐ x ∂volume, Integrable (fun u => K (x - embedGraph d Γ u) * g u) volume) ∧
          eLpNorm (fun x : Space d =>
              ∫ u : Space (d - 1), K (x - embedGraph d Γ u) * g u)
            (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm K (ENNReal.ofReal p) volume *
              eLpNorm g (ENNReal.ofReal p) volume) := by
  obtain ⟨C, hC, hcell, hgraph⟩ := PaperWire.thm_1_1_iii_wire d hd
    (masterDistEst_all d hd hLS hRS) p a b hp1 hpc ha hab
  refine ⟨C, hC, ?_, ?_⟩
  · intro K hK hr hKp hs μ hμ
    exact ⟨Proofs.thm_1_1_iii_unit_cell_ae_integrable d hd p a b hp1 hpc ha hab
      K hK hKp hs μ hμ, hcell K hK hr hKp hs μ hμ⟩
  · intro K hK hr hKp hs Γ hΓ g hg hgp
    exact ⟨Proofs.thm_1_1_iii_graph_ae_integrable d hd p a b hp1 hpc ha hab
      K hK hKp hs Γ hΓ g hg hgp, hgraph K hK hr hKp hs Γ hΓ g hg hgp⟩

/-! ### Theorem 1.2: Zero-`ε`-Loss Sogge Local Smoothing and Global Weighted Wave Estimate -/

/-- **Theorem 1.2(i) (version 2).**
For d ≥ 3 and finite q > 2d/(d−1), assume LS and RS and fix a smooth radial dyadic partition.
On Schwartz data the dyadic half-waves are absolutely summable at each point. On [1,2] their
absolute sum and the half-wave satisfy the inhomogeneous Besov (q,q) bound including
frequency block zero at order (d−1)/2 − d/q, with the inhomogeneous Sobolev bound of the same
order. In Bessel coordinates exactly one continuous linear map of norm at most the product of
the two bounds extends the half-wave to the full Sobolev space. -/
theorem thm_1_2_i_zero_loss_local_smoothing
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : UnitTimeAnnular d)
    (hRS : ConeReverseSquareFunction d)
    (q : ℝ) (hqc : qCrit d < q)
    (part : RadialDyadicPartition d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (f : SchwartzMap (Space d) ℂ),
        (∀ z, Summable (fun k => ‖Proofs.dyadicWavePiece part k f z‖)) ∧
        eLpNorm (fun z => ∑' k, ‖Proofs.dyadicWavePiece part k f z‖)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        eLpNorm (fun z : Space d × ℝ => halfWave z.2 (fun x => f x) z.1)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        besovNorm part (sPlus d q) q q f ≤
          ENNReal.ofReal C₂ * sobolevNorm (sPlus d q) q f) ∧
      (∃ hq : 1 ≤ ENNReal.ofReal q,
        let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq⟩
        ∃! T : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d)) →L[ℂ]
            Lp ℂ (ENNReal.ofReal q) ((volume : Measure (Space d)).prod (volume.restrict (Icc 1 2 : Set ℝ))),
          ‖T‖ ≤ C₁ * C₂ ∧ ∀ (f : SchwartzMap (Space d) ℂ)
            (v : Lp ℂ (ENNReal.ofReal q) (volume : Measure (Space d))),
            ⇑v =ᵐ[volume] invFourierTransform (fun ξ =>
              (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (sPlus d q / 2) : ℝ) : ℂ) * fourierTransform f ξ) →
            ⇑(T v) =ᵐ[volume.prod (volume.restrict (Icc 1 2))] (fun z => halfWave z.2 f z.1)) := by
  obtain ⟨A, B, hA, hB, h⟩ :=
    Proofs.dyadic_wave_bounds d hd (masterDistEst_all d hd hLS hRS) q hqc part
  have hq : 1 ≤ ENNReal.ofReal q := by
    apply ENNReal.one_le_ofReal.mpr
    have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    refine le_trans ?_ hqc.le
    rw [qCrit, le_div_iff₀ (by linarith)]
    linarith
  refine ⟨A, B, hA, hB, h, hq, ?_⟩
  exact Proofs.thm_1_2_i_sobolev_extension hd hqc part hA hB fun f => (h f).2.2

/-- **Theorem 1.2(ii) (version 2).**
For d ≥ 3 and finite q > 2d/(d−1), assume LS and RS. For Schwartz data and any smooth
compactly supported frequency cutoff away from zero, the q-th power of the spatial Lq norm of
the wave is integrable from time 1 to infinity with weight r^((d−1)(1−q/2)), with the stated
bound by the input Lq norm to power q. -/
theorem thm_1_2_ii_global_weighted_ls
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : UnitTimeAnnular d)
    (hRS : ConeReverseSquareFunction d)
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
  exact PaperWire.thm_1_2_ii_wire d hd (masterDistEst_all d hd hLS hRS)
    q hqc χ hχ_smooth hχ_cpt hχ_zero

/-! ### Theorem 1.4 of version 2 -/

/-- **Theorem 1.4 (version 2).**
For d ≥ 3, fix a smooth radial dyadic partition, a nonzero Schwartz function and a nonzero
smooth cutoff compactly supported in (0,∞). For 1 < p < 2d/(d+1), LS and RS imply
comparability of the operator norm of every bounded measurable radial symbol with three
tests. In this same range and under the same hypotheses the norm on radial Schwartz functions
also controls the full norm. The norms use Schwartz data. At p = 2d/(d+1) uniform comparison
fails without needing LS or RS. -/
theorem thm_1_3_seeger_conjecture_iv
    (d : ℕ) (hd : 3 ≤ d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    (UnitTimeAnnular d → ConeReverseSquareFunction d →
      ∀ (p : ℝ), 1 < p → p < pCrit d →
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
          Q1 ≤ ENNReal.ofReal C * radialMultiplierLpOpNormRadial d m₀ p) ∧
    -- Endpoint failure at p = p_c = 2d / (d + 1):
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
  refine ⟨?_, Proofs.thm_1_3_endpoint_failure d hd (Proofs.lem_2_1_sigma_expansion d hd)
    part g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne⟩
  intro hLS hRS
  have hDist := masterDistEst_all d hd hLS hRS
  have htest := PaperWire.thm_1_3_wire d hd hDist part g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne
  -- The partition function itself supplies a radial test independent of the given g.
  have hc : HasCompactSupport part.η := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) 2) fun ξ hξ => ?_
    rw [mem_closedBall_zero_iff]
    exact (part.supp_annulus (subset_tsupport _ hξ)).2.le
  let g₀ := hc.toSchwartzMap part.smooth
  have hn : ∃ x : Space d, g₀ x ≠ 0 := by
    let ξ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hξ : ξ ≠ 0 := by
      intro h
      have h0 := congr_arg (fun v : Space d => v ⟨0, by omega⟩) h
      simp [ξ] at h0
    by_contra! hz
    have hzero : ∀ x, part.η x = 0 := hz
    have hsum := part.partition ξ hξ
    simp only [hzero] at hsum
    exact one_ne_zero (hsum.unique (hasSum_zero (α := ℂ)))
  have hrad := PaperWire.thm_1_3_wire d hd hDist part g₀ hn φ hφ_smooth hφ_cpt hφ_supp hφ_ne
  intro p hp hpc
  obtain ⟨A, hA, ha⟩ := htest.1 p hp hpc
  obtain ⟨B, _, hb⟩ := hrad.1 p hp hpc
  refine ⟨max A B, lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  intro m hm hM
  obtain ⟨h12, h23, h34, h41, _⟩ := ha m hm hM
  have hr := (hb m hm hM).2.2.2.2 part.radial
  have hle := ENNReal.ofReal_le_ofReal (le_max_left A B)
  exact ⟨h12.trans (mul_le_mul' hle le_rfl), h23.trans (mul_le_mul' hle le_rfl),
    h34.trans (mul_le_mul' hle le_rfl), h41.trans (mul_le_mul' hle le_rfl),
    hr.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right A B)) le_rfl)⟩

/-! ### Theorem 1.5 of version 2 -/

/-- **Theorem 1.5(i) (version 2).**
For d ≥ 3 and 1 < p < 2d/(d+1), fix a smooth radial dyadic partition, a nonzero Schwartz
function and a nonzero smooth cutoff compactly supported in (0,∞). For p ≤ q ≤ ∞, LS and RS
give the three tests for the Lp to Lorentz (p,q) operator norm on Schwartz data for bounded
measurable radial symbols. For 0 < q < p, boundedness forces the symbol to vanish almost
everywhere without LS or RS. -/
theorem thm_1_4_i_lorentz_characterization
    (d : ℕ) (hd : 3 ≤ d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (part : RadialDyadicPartition d)
    (g : SchwartzMap (Space d) ℂ) (hg_ne : ∃ x : Space d, g x ≠ 0)
    (φ : ℝ → ℂ) (hφ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ioi (0 : ℝ))
    (hφ_ne : ∃ ρ : ℝ, φ ρ ≠ 0) :
    (UnitTimeAnnular d → ConeReverseSquareFunction d →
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
          L4 ≤ ENNReal.ofReal C * L1) ∧
    (∀ (q : ℝ≥0∞), 0 < q → q < ENNReal.ofReal p →
      ∀ (m₀ : ℝ → ℂ), Measurable m₀ → (∃ M : ℝ, ∀ r : ℝ, ‖m₀ r‖ ≤ M) →
        radialMultiplierOpNorm d m₀ p q < ⊤ →
        (fun ξ : Space d => m₀ ‖ξ‖) =ᵐ[volume] 0) := by
  refine ⟨?_, Proofs.thm_1_4_i_trivial_part d hd p hp1 hpc⟩
  intro hLS hRS
  exact (PaperWire.thm_1_4_i_wire d hd (masterDistEst_all d hd hLS hRS)
    p hp1 hpc part g hg_ne φ hφ_smooth hφ_cpt hφ_supp hφ_ne).1

/-- **Theorem 1.5(ii) (version 2).**
For d ≥ 3 and 1 < p < 2d/(d+1), assume LS and RS. For the critical Bochner–Riesz multiplier
of index d/p − (d+1)/2 with factor (log(e/(1−‖ξ‖²)))^(−b) on the open unit ball for real b,
the Lp to Lorentz (p,q) norm on Schwartz data is finite exactly when b > 1/q for p ≤ q < ∞,
or b ≥ 0 for q = ∞. -/
theorem thm_1_4_ii_log_bochner_riesz
    (d : ℕ) (hd : 3 ≤ d)
    (hLS : UnitTimeAnnular d)
    (hRS : ConeReverseSquareFunction d)
    (p : ℝ) (hp1 : 1 < p) (hpc : p < pCrit d)
    (b : ℝ) (q : ℝ≥0∞) (hpq : ENNReal.ofReal p ≤ q) :
    (q < ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p q < ⊤ ↔ 1 / q.toReal < b)) ∧
    (q = ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p ⊤ < ⊤ ↔ 0 ≤ b)) := by
  exact PaperWire.thm_1_4_ii_wire d hd (masterDistEst_all d hd hLS hRS)
    p hp1 hpc b q hpq

/-! ### Propositions 3.4 and 3.5 and Remark 3.1 of version 2 -/

/-- **Proposition 3.4 (version 2).**
Fix C₀,C₁ ≥ 1 and c > 0. Let H ≥ 2, η₀,γ,κ in (0,10⁻⁵], 0 ≤ τ ≤ η₀ and H^((1−τ)/2) ≤ A ≤
H^(1/2). Write P = (y,r) in ℝ³ × ℝ and πθ(P) = r + ⟨y,θ⟩ for θ on the unit two-sphere. Finite
X,Y in the open ball of radius C₀H in four-space each have size at most N ≤ H^(1+η₀). Every
open ball of radius 1 ≤ r ≤ H contains at most r H^η₀ points of Y. The unit directions are
c/A-separated. A matching at common directions with distance at least H^(1−4γ), projection at
most C₁H^(2κ) in absolute value and transverse norm at most C₁H^(1/2+2κ) has size at most a
constant times N H^(9/10). -/
theorem thm_1_7_i_four_light_cone_matching
    (C₀ C₁ c_sep : ℝ) (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hcsep : 0 < c_sep) :
    ∃ C_match : ℝ, 0 < C_match ∧
      ∀ (H N A η₀ γ κ τ : ℝ),
        2 ≤ H →
        0 < η₀ → η₀ ≤ 1 / 100000 →
        0 < γ → γ ≤ 1 / 100000 →
        0 < κ → κ ≤ 1 / 100000 →
        0 ≤ τ → τ ≤ η₀ →
        H ^ ((1 - τ) / 2) ≤ A → A ≤ H ^ ((1 : ℝ) / 2) →
        0 ≤ N → N ≤ H ^ (1 + η₀) →
        ∀ (X Y : Finset (Param 3)) (Θ : Finset (Space 3))
          (M : Finset ((Param 3 × Space 3) × (Param 3 × Space 3))),
          (∀ P ∈ X, P ∈ paramBall 0 (C₀ * H)) →
          (∀ Q ∈ Y, Q ∈ paramBall 0 (C₀ * H)) →
          (X.card : ℝ) ≤ N →
          (Y.card : ℝ) ≤ N →
          FrostmanBallBound (H ^ η₀) H Y →
          (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
          IsSeparated (c_sep / A) Θ →
          IsDirectionMatching X Y Θ M →
          (∀ e ∈ M,
            H ^ (1 - 4 * γ) ≤ euclidParamNorm (e.1.1 - e.2.1) ∧
            |piProj e.1.2 (e.1.1 - e.2.1)| ≤ C₁ * H ^ (2 * κ) ∧
            ‖orthProj e.1.2 (e.1.1.1 - e.2.1.1)‖ ≤ C₁ * H ^ ((1 : ℝ) / 2 + 2 * κ)) →
          (M.card : ℝ) ≤ C_match * N * H ^ ((9 : ℝ) / 10) := by
  obtain ⟨C_match, hCm, h⟩ :=
    Proofs.thm_1_7_i_four_light_cone_matching_proved C₀ C₁ c_sep hC₀ hC₁ hcsep
  exact ⟨C_match, hCm, fun H N A η₀ γ κ τ hH hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 hτη =>
    h H N A η₀ γ κ τ hH hη0 hη1 hγ0 hγ1 hκ0 hκ1 hτ0 (le_trans hτη hη1)⟩

/-- **Proposition 3.5 (version 2).**
Fix C′ ≥ C ≥ 1, C₀ ≥ 1 and c > 0. Take T ≥ 2 and T^(49/100) ≤ A ≤ T^(1/2). Write Q = (y,r) in
ℝ³ × ℝ and πω(Q) = r + ⟨y,ω⟩ for ω on the unit two-sphere. Finite X lies in the open ball of
radius CT in four-space. Open balls of radius 1 ≤ r ≤ C′T contain at most C T^(1/100) r
points of X. Counted unit directions are c/A-separated. The B witnesses have unit directions
and real offsets and may repeat. At most a constant times A² T^(−1/25) (#X + B) pairs (Q,θ)
in X × Θ have a witness within direction and projection tolerances C₀/A and T^(1/16). Each
pair counts once. -/
theorem thm_1_7_ii_three_point_cap_incidence
    (C C' C₀ c_sep : ℝ) (hC : 1 ≤ C) (hC' : C ≤ C') (hC₀ : 1 ≤ C₀) (hcsep : 0 < c_sep) :
    ∃ C_star : ℝ, 0 < C_star ∧
      ∀ (T A : ℝ) (X : Finset (Param 3)) (Θ : Finset (Space 3))
        (B : ℕ) (dirs : Fin B → Space 3) (s : Fin B → ℝ),
        2 ≤ T →
        T ^ ((49 : ℝ) / 100) ≤ A → A ≤ T ^ ((1 : ℝ) / 2) →
        (∀ Q ∈ X, Q ∈ paramBall 0 (C * T)) →
        FrostmanBallBound (C * T ^ ((1 : ℝ) / 100)) (C' * T) X →
        (∀ θ ∈ Θ, θ ∈ unitSphere 3) →
        IsSeparated (c_sep / A) Θ →
        (∀ j : Fin B, dirs j ∈ unitSphere 3) →
        (((X ×ˢ Θ).filter (fun p =>
          ∃ j : Fin B, ‖dirs j - p.2‖ ≤ C₀ / A ∧ |piProj (dirs j) p.1 - s j| ≤ T ^ ((1 : ℝ) / 16))).card : ℝ)
          ≤ C_star * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) :=
  Proofs.thm_1_7_ii_from_mult
    (Proofs.avgProjMult3D_of_archimedes Proofs.archimedes_sphere_integral)
    C C' C₀ c_sep hC hC' hC₀ hcsep

/-- **Remark 3.1 (version 2).**
In dimension three, for real L, N > 0 and integer 4 ≤ D ≤ L/2, the D internally tangent
spheres with centers m e₁ and radii L+m are separated in parameter space and obey a bound of
U₀ r points in each open ball of radius 1 ≤ r ≤ L for an absolute U₀. For center distance s
the kernel is r₁r₂/(1+s) times the sum of (1+abs(r₁ ± r₂ ± s))^(−N) over both signs
independently. Its sum over the Euclidean parameter-distance shell from D/4 to D is bounded
below by a constant times L²D. The scalar-product formula and the subsequent cancellation
discussion are outside this statement. -/
theorem rem_1_6_null_line_obstruction :
    ∃ U₀ c_lb : ℝ, 0 < U₀ ∧ 0 < c_lb ∧
      (∀ (L N : ℝ) (D : ℕ),
        4 ≤ D →
        (D : ℝ) ≤ L / 2 →
        0 < N →
        let S : Finset (Param 3) := (Finset.Icc 1 D).image (nullLinePoint L)
        let Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
          (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
          euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
        S.card = D ∧
        (∀ P ∈ S, L ≤ P.2 ∧ P.2 < 2 * L) ∧
        IsParamSeparated 1 S ∧
        FrostmanBallBound U₀ L S ∧
        (∀ m₁ ∈ Finset.Icc 1 D, ∀ m₂ ∈ Finset.Icc 1 D,
          euclidParamNorm (nullLinePoint L m₁ - nullLinePoint L m₂) =
            Real.sqrt 2 * |(m₁ : ℝ) - (m₂ : ℝ)| ∧
          ‖(nullLinePoint L m₁).1 - (nullLinePoint L m₂).1‖ = |(m₁ : ℝ) - (m₂ : ℝ)| ∧
          |(nullLinePoint L m₁).2 - (nullLinePoint L m₂).2| = |(m₁ : ℝ) - (m₂ : ℝ)| ∧
          (nullLinePoint L m₁).2 * (nullLinePoint L m₂).2 / (1 + |(m₁ : ℝ) - (m₂ : ℝ)|) ≤
            positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂) ∧
          L ^ 2 / (2 * (D : ℝ)) ≤
            positiveTangencyKernel N (nullLinePoint L m₁) (nullLinePoint L m₂)) ∧
        (D : ℝ) ^ 2 / 256 ≤ (Pairs.card : ℝ) ∧
        (L ^ 2 * (D : ℝ) ≤ ∑ P ∈ S, P.2 ^ 2 ∧
          ∑ P ∈ S, P.2 ^ 2 ≤ (9 / 4 : ℝ) * L ^ 2 * (D : ℝ)) ∧
        c_lb * L ^ 2 * (D : ℝ) ≤
          ∑ p ∈ Pairs,
            positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2)) ∧
      (∀ (N c C : ℝ), 0 < N → 0 < c → 0 < C →
        ∃ (D : ℕ) (L : ℝ), 4 ≤ D ∧ (D : ℝ) ≤ L / 2 ∧
          let S : Finset (Param 3) := (Finset.Icc 1 D).image (nullLinePoint L)
          let Pairs := ((Finset.Icc 1 D) ×ˢ (Finset.Icc 1 D)).filter (fun p =>
            (D : ℝ) / 4 ≤ euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ∧
            euclidParamNorm (nullLinePoint L p.1 - nullLinePoint L p.2) ≤ (D : ℝ))
          C * (D : ℝ) ^ (-c) * (∑ P ∈ S, P.2 ^ 2) <
            ∑ p ∈ Pairs,
              positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2)) :=
  Proofs.rem_1_6_null_line_obstruction_proved

end

end ZeroLossLocalSmoothing.Paper
