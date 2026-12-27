-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ZeroLossLocalSmoothing.Paper.StatementsWire
public import ZeroLossLocalSmoothing.Proofs.WaveRestricted
import all ZeroLossLocalSmoothing.Proofs.WaveRestricted
public import ZeroLossLocalSmoothing.Proofs.WaveDuality
public import ZeroLossLocalSmoothing.Proofs.WaveInterpolation
import all ZeroLossLocalSmoothing.Proofs.WaveDuality
import all ZeroLossLocalSmoothing.Proofs.WaveInterpolation
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothing
import all ZeroLossLocalSmoothing.Proofs.LocalSmoothingKernel

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff
namespace ZeroLossLocalSmoothing.Proofs

/-- Both the scalar estimate and the stronger estimate for the sum of absolute values.
The convergence clause holds at every space-time point. -/
theorem dyadic_wave_bounds (d : ℕ) (hd : 3 ≤ d) (hDist : MasterDistEst d)
    (q : ℝ) (hqc : qCrit d < q) (part : RadialDyadicPartition d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (f : SchwartzMap (Space d) ℂ),
        (∀ z, Summable (fun k => ‖dyadicWavePiece part k f z‖)) ∧
        eLpNorm (fun z => ∑' k, ‖dyadicWavePiece part k f z‖)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        eLpNorm (fun z : Space d × ℝ => halfWave z.2 (fun x => f x) z.1)
          (ENNReal.ofReal q) (volume.prod (volume.restrict (Icc 1 2))) ≤
          ENNReal.ofReal C₁ * besovNorm part (sPlus d q) q q f ∧
        besovNorm part (sPlus d q) q q f ≤
          ENNReal.ofReal C₂ * sobolevNorm (sPlus d q) q f := by
  have hSig := lem_2_1_sigma_expansion d hd
  have hFP := lem_2_2_FP_asymp d hd hSig
  have hCont : ∀ p : ℝ, 1 < p → p < pCrit d → ContAnnularProp d p := fun p hp1 hpc =>
    let hHW := prop_2_5_reduction_to_dist d hd hDist hFP p hp1 hpc
    let hSph := thm_1_1_i_spheres_from_halfwave d hd p hp1 hpc hSig hHW
    cor_7_1_cont_annular d hd p hp1 hpc hHW hSph
  have hstrong := dualWaveOp_sequence_strong_Lp d hd hCont part (waveRestricted d hd hCont part)
  obtain ⟨A, B, hA, hB, hsum⟩ := thm_1_2_i_wave_duality d hd hCont part hstrong q hqc
  obtain ⟨A', _, _, _, hscalar⟩ := PaperWire.thm_1_2_i_wire d hd hDist q hqc part
  exact ⟨max A A', B, lt_of_lt_of_le hA (le_max_left _ _), hB, fun f =>
    ⟨summable_norm_dyadicWavePiece part f,
      (hsum f).1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl),
      (hscalar f).1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl),
      (hsum f).2⟩⟩

end ZeroLossLocalSmoothing.Proofs
