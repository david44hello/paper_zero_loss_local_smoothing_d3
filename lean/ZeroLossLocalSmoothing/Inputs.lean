-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs

/-!
# Annular and cone estimates

The paper uses the rescaled annular estimate (LS) and the reverse square
function estimate (RS). The comparison assumes the positive unit-time
estimate at frequency R and (RS). The proof of (LS) for both signs is
in `AnnularScaling`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace ZeroLossLocalSmoothing

noncomputable section

/-- **Rescaled estimate `(LS)`**: Critical annular local smoothing estimate at `q_c = 2d/(d-1)`
with logarithmic loss (*Local smoothing for the Euclidean wave equation*, 2026, Theorem 1.2; Wang 2026, `arXiv:2611.30274`, Theorem 1.2),
in its rescaled form on `ℝ^d × [R, 2R]` for `d ≥ 2` and `R ≥ 2` (eq. `(LS)` in Section 2.1). -/
def CriticalAnnularLocalSmoothing (d : ℕ) : Prop :=
  2 ≤ d →
  ∀ (χ₀ : Space d → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ₀ →
    HasCompactSupport χ₀ →
    (0 : Space d) ∉ tsupport χ₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ), 2 ≤ R →
        ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) →
          ∀ (g : SchwartzMap (Space d) ℂ),
            eLpNorm
              (fun z : Space d × ℝ => halfWave ((σ : ℝ) * z.2) (freqProj χ₀ (fun x => g x)) z.1)
              (ENNReal.ofReal (qCrit d))
              (volume.prod (volume.restrict (Icc R (2 * R)))) ≤
            ENNReal.ofReal (C * R ^ (1 / qCrit d) * lLog R ^ (2 / qCrit d)) *
              eLpNorm (fun x => g x) (ENNReal.ofReal (qCrit d)) volume

end

end ZeroLossLocalSmoothing
