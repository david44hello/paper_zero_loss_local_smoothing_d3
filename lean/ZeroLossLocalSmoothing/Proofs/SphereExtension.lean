-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Proofs.ExtensionsAndPolish

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace ZeroLossLocalSmoothing.Paper

noncomputable section

/-- Every bounded datum in the dense class defines a weighted `Lp` element.
This lets us state agreement without asking for a separate membership hypothesis. -/
private theorem dense_sph_memLp {d : ℕ} {h : Space d × ℝ → ℂ}
    (hh : Proofs.IsDenseSphData h) (q : ℝ≥0∞) :
    MemLp h q (Proofs.sphInputMeasure d) := by
  obtain ⟨hmeas, M, R₁, R₂, _, _, hM, hsupp⟩ := hh
  let ρ := ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).withDensity
    (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)))
  have : IsLocallyFiniteMeasure ρ :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (continuous_pow _)
  have hρ : ρ ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hc : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space d) R₂).prod (isCompact_Icc (a := R₁) (b := R₂)))
    rintro ⟨y, r⟩ hy
    obtain ⟨hy', hr⟩ := hsupp y r hy
    exact ⟨by simpa [Metric.mem_closedBall] using hy', hr⟩
  change MemLp h q ((volume : Measure (Space d)).prod ρ)
  exact hc.memLp_of_bound
    (hmeas.mono_ac (Measure.AbsolutelyContinuous.rfl.prod hρ)) M (ae_of_all _ hM)

/-- The dense estimate and the unique bounded extension hold with one constant.
The right conjunct includes weighted `Lp` membership for each dense datum and
agreement almost everywhere with the spherical convolution on that datum. -/
theorem thm_1_1_ii_continuous_sph_of_dense
    (d : ℕ) (p : ℝ) (hp1 : 1 < p) (ψ : SchwartzMap (Space d) ℂ)
    (hDenseEstimate :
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
                  ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)) :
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
  obtain ⟨C, hC, hDense⟩ := hDenseEstimate
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal hp1.le)⟩
  refine ⟨C, hC, hDense, ?_⟩
  obtain ⟨T, ⟨hT, hEq⟩, hUnique⟩ :=
    Proofs.exists_unique_bounded_extension_sphereConvOp d p hp1 ψ C hC
      (fun h hh => hDense h hh.1 hh.2)
  refine ⟨T, ⟨hT, ?_⟩, ?_⟩
  · intro h hmeas hsupp
    have hh : Proofs.IsDenseSphData h := ⟨hmeas, hsupp⟩
    have hm := dense_sph_memLp hh (ENNReal.ofReal p)
    exact ⟨hm, hEq h hh hm⟩
  · rintro S ⟨hS, hSEq⟩
    apply hUnique
    refine ⟨hS, ?_⟩
    intro h hh hm
    exact (hSEq h hh.1 hh.2).choose_spec

end

end ZeroLossLocalSmoothing.Paper
