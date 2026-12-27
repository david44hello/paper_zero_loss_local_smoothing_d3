-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ZeroLossLocalSmoothing.Defs
public import ZeroLossLocalSmoothing.Inputs

/-!
# Shared Intermediate Interfaces for the Wave-2 Analytic Chain (§§2–9)

Defines the exact mathematical `Prop` interfaces connecting the independent Wave-2 proof
modules so they can be developed, verified, and built in parallel with zero circular
dependencies and zero `axiom` declarations:

- `SigmaExpansionProp d` — Lemma 2.1 (`lem:sigma-expansion`)
- `FPAsympProp d` — Lemma 2.2 (`lem:FP-asymp`)
- `SingleScaleProp d` — Lemma 2.3 (`lem:single-scale`)
- `MasterDistEst d` — Proposition 2.4 (`prop:dist-est`)
- `DiscreteHalfWaveBound d p` — First half of Theorem 1.1(i) (`eq:discrete-sph`)
- `DiscreteSphereBound d p` — Second half of Theorem 1.1(i) (`K_P^χ`)
- `LocalEphiProp d` — Lemma 3.1 (`lem:local-Ephi`)
- `IteratedRSj0Prop d` — Lemma 3.2 (`lem:iterated-RS`, `j = 0` case, uses `(LS)` only)
- `ContAnnularProp d p` — Corollary 7.1 (`cor:cont-annular`, both `K_P^χ` and `F_P^χ`)
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace ZeroLossLocalSmoothing.Proofs

noncomputable section

/-- **Lemma 2.1 (`lem:sigma-expansion`)**: Stationary-phase expansion of `widehat(σ_r)(ξ)`
for `d ≥ 3`, with explicit nonzero leading constants `b_{±,0} = e(∓(d-1)/8)` and full
derivative bounds on `(0, ∞)` and `[1, ∞)`. -/
def SigmaExpansionProp (d : ℕ) : Prop :=
  ∃ b_pos b_neg : ℝ → ℂ,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) b_pos (Ioi (0 : ℝ)) ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞) b_neg (Ioi (0 : ℝ)) ∧
    (∀ (r : ℝ), 0 < r → ∀ (ξ : Space d), ξ ≠ 0 →
      (∫ x : Space d, ePhase (-(inner ℝ x ξ)) ∂(sphereMeasure d r)) =
        (((r / ‖ξ‖) ^ sDecay d : ℝ) : ℂ) *
          (ePhase (r * ‖ξ‖) * b_pos (r * ‖ξ‖) + ePhase (-(r * ‖ξ‖)) * b_neg (r * ‖ξ‖))) ∧
    (∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v →
      ‖iteratedDeriv j b_pos v‖ ≤ C * v ^ (-(j : ℝ)) ∧
      ‖iteratedDeriv j b_neg v‖ ≤ C * v ^ (-(j : ℝ))) ∧
    (∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      ‖iteratedDeriv j (fun t => b_pos t - ePhase (-((d : ℝ) - 1) / 8)) v‖ ≤
        C * v ^ (-1 - (j : ℝ)) ∧
      ‖iteratedDeriv j (fun t => b_neg t - ePhase (((d : ℝ) - 1) / 8)) v‖ ≤
        C * v ^ (-1 - (j : ℝ)))

/-- **Lemma 2.2 (`lem:FP-asymp`)**: Pointwise rapid shell decay, `L^1` spherical-profile
approximation, and `L^1` norm bound for `halfWaveAtom χ P`. -/
def FPAsympProp (d : ℕ) : Prop :=
  ∀ (χ : ℝ → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ →
    HasCompactSupport χ →
    tsupport χ ⊆ Ioi (0 : ℝ) →
    let φ : ℝ → ℂ := fun t =>
      ePhase (-((d : ℝ) - 1) / 8) * ∫ ρ in Ioi (0 : ℝ), χ ρ * ePhase (ρ * t)
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (P : Param d), 1 ≤ P.2 → ∀ x : Space d,
        ‖halfWaveAtom χ P x‖ ≤ C * (1 + |‖x - P.1‖ - P.2|) ^ (-(N : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (P : Param d), 1 ≤ P.2 →
        ∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ P x - φ (‖x - P.1‖ - P.2)‖ ≤
          ENNReal.ofReal (C * P.2 ^ ((d : ℝ) - 2))) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (P : Param d), 1 ≤ P.2 →
        ∫⁻ x : Space d, ENNReal.ofReal ‖halfWaveAtom χ P x‖ ≤
          ENNReal.ofReal (C * P.2 ^ ((d : ℝ) - 1)))

/-- **Lemma 2.3 (`lem:single-scale`)**: Single-scale `ℓ^{p_c} → L^{p_c}` estimate for
`halfWaveAtom χ P` on a `1`-separated set at dyadic radius `L ≥ 1`. -/
def SingleScaleProp (d : ℕ) : Prop :=
  ∀ (χ : ℝ → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ →
    HasCompactSupport χ →
    tsupport χ ⊆ Ioi (0 : ℝ) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℝ) (Pset : Finset (Param d)) (a : Param d → ℂ),
        1 ≤ L →
        IsParamSeparated 1 Pset →
        (∀ P ∈ Pset, L ≤ P.2 ∧ P.2 < 2 * L) →
        eLpNorm (fun x => ∑ P ∈ Pset, a P * halfWaveAtom χ P x)
            (ENNReal.ofReal (pCrit d)) volume ≤
          ENNReal.ofReal (C * lLog L ^ (2 / qCrit d) * L ^ (((d : ℝ) - 1) / pCrit d) *
            (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d))

/-- **Proposition 2.4 (`prop:dist-est`)**: Master distribution estimate across finitely many
dyadic radius scales `L = 2^m` (`m ∈ scales`) obeying the 1D Frostman ball bound with
constant `2 * U`. -/
def MasterDistEst (d : ℕ) : Prop :=
  ∀ (χ : ℝ → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ →
    HasCompactSupport χ →
    tsupport χ ⊆ Ioi (0 : ℝ) →
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (U : ℝ) (scales : Finset ℕ) (S : ℕ → Finset (Param d)) (a : Param d → ℂ) (lam : ℝ),
          2 ≤ U →
          (∀ m ∈ scales,
            IsParamSeparated 1 (S m) ∧
            (∀ P ∈ S m, (2 : ℝ) ^ m ≤ P.2 ∧ P.2 < 2 * (2 : ℝ) ^ m) ∧
            FrostmanBallBound (2 * U) ((2 : ℝ) ^ m) (S m)) →
          (∀ m ∈ scales, ∀ P ∈ S m, ‖a P‖ ≤ 1) →
          (2 * U) ^ (1 / pCrit d) ≤ lam →
          volume {x : Space d | lam ≤ ‖∑ m ∈ scales, ∑ P ∈ S m, a P * halfWaveAtom χ P x‖} ≤
            ENNReal.ofReal (C * lam ^ (-pCrit d * (1 - δ)) *
              ∑ m ∈ scales, ((2 : ℝ) ^ m) ^ (d - 1) * ((S m).card : ℝ))

/-- Discrete arbitrary-coefficient half-wave estimate (first half of Theorem 1.1(i)). -/
def DiscreteHalfWaveBound (d : ℕ) (p : ℝ) : Prop :=
  ∀ (χ : ℝ → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ →
    HasCompactSupport χ →
    tsupport χ ⊆ Ioi (0 : ℝ) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Pset : Finset (Param d)),
        IsParamSeparated 1 Pset →
        (∀ P ∈ Pset, 1 ≤ P.2) →
        ∀ (c : Param d → ℂ),
          (eLpNorm (fun x => ∑ P ∈ Pset, c P * halfWaveAtom χ P x)
              (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (C * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p)

/-- Discrete arbitrary-coefficient smoothed-sphere estimate (second half of Theorem 1.1(i)). -/
def DiscreteSphereBound (d : ℕ) (p : ℝ) : Prop :=
  ∀ (χ : ℝ → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ →
    HasCompactSupport χ →
    tsupport χ ⊆ Ioi (0 : ℝ) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Pset : Finset (Param d)),
        IsParamSeparated 1 Pset →
        (∀ P ∈ Pset, 1 ≤ P.2) →
        ∀ (c : Param d → ℂ),
          (eLpNorm (fun x => ∑ P ∈ Pset, c P * smoothedSphereMeasure χ P x)
              (ENNReal.ofReal p) volume) ^ p ≤
            ENNReal.ofReal (C * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p)

/-- Dual spherical extension operator `E_φ g (P) = ∫_{𝕊^{d-1}} (φ *_t g)(ω, π_ω P) dσ(ω)`
(Section 3.1). -/
def dualExtOp {d : ℕ} (φ : ℝ → ℂ) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ)
    (P : Param d) : ℂ :=
  ∫ u, (∫ s : ℝ, φ (piProj (u : Space d) P - s) * g (u, s))
    ∂(volume : Measure (Space d)).toSphere

/-- **Lemma 3.1 (`lem:local-Ephi`)**: Local `L^{q_c}` estimate for `E_φ g` on any parameter
ball `B(P₀, Z)` (`Z ≥ 2`) in `ℝ^{d+1}`. -/
def LocalEphiProp (d : ℕ) : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ),
    HasCompactSupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) →
    (0 : ℝ) ∉ tsupport (fun ρ : ℝ => ∫ t : ℝ, φ t * ePhase (-(t * ρ))) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (P₀ : Param d) (g : Metric.sphere (0 : Space d) 1 × ℝ → ℂ),
        2 ≤ Z →
        AEStronglyMeasurable g ((volume : Measure (Space d)).toSphere.prod volume) →
        eLpNorm (dualExtOp (fun t => φ t) g) (ENNReal.ofReal (qCrit d))
            ((volume.prod volume).restrict (paramBall P₀ Z)) ≤
          ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d)) *
            eLpNorm g (ENNReal.ofReal (qCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume)

/-- **Lemma 3.2 (`lem:iterated-RS`, `j = 0` case)**: Discrete `ℓ^{p_c} → L^{p_c}(𝕊^{d-1} × ℝ)`
estimate for `∑_{P ∈ P₀} a_P φ(t - π_ω P)` on a `1`-separated set inside a ball of radius
`Z ≥ 2`, with constant uniform over profiles `φ` whose Fourier transform lies in `[c, C_b]`
(or `[-C_b, -c] ∪ [c, C_b]`) with fixed `C^M` bounds (needed for Lemma 5.4's family `φ_l`). -/
def IteratedRSj0Prop (d : ℕ) : Prop :=
  ∀ (c C_b B_sch : ℝ), 0 < c → c < C_b → 0 < B_sch →
    ∃ (M : ℕ) (C : ℝ), 0 < C ∧
      ∀ (φ : SchwartzMap ℝ ℂ),
        (∀ ρ : ℝ, (∫ t : ℝ, φ t * ePhase (-(t * ρ))) ≠ 0 → c ≤ |ρ| ∧ |ρ| ≤ C_b) →
        (∀ k ≤ M, ∀ ρ : ℝ, ‖iteratedDeriv k (fun r => ∫ t : ℝ, φ t * ePhase (-(t * r))) ρ‖ ≤ B_sch) →
        ∀ (Z : ℝ) (P₀ : Param d) (Pset : Finset (Param d)) (a : Param d → ℂ),
          2 ≤ Z →
          IsParamSeparated 1 Pset →
          (∀ P ∈ Pset, P ∈ paramBall P₀ Z) →
          eLpNorm
              (fun z : Metric.sphere (0 : Space d) 1 × ℝ =>
                ∑ P ∈ Pset, a P * φ (z.2 - piProj (z.1 : Space d) P))
              (ENNReal.ofReal (pCrit d))
              ((volume : Measure (Space d)).toSphere.prod volume) ≤
            ENNReal.ofReal (C * lLog Z ^ (2 / qCrit d) *
              (∑ P ∈ Pset, ‖a P‖ ^ pCrit d) ^ (1 / pCrit d))

/-- **Corollary 7.1 (`cor:cont-annular`)**: Continuous annular estimates for both
`smoothedSphereMeasure` (on `r > 0`) and `halfWaveAtom` (on `r ≥ 1`). -/
def ContAnnularProp (d : ℕ) (p : ℝ) : Prop :=
  ∀ (χ : ℝ → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ →
    HasCompactSupport χ →
    tsupport χ ⊆ Ioi (0 : ℝ) →
    ∃ C : ℝ, 0 < C ∧
      (∀ (h : Space d × ℝ → ℂ),
        AEStronglyMeasurable h (volume.prod volume) →
        (∃ M R₁ R₂ : ℝ, 0 < R₁ ∧ R₁ < R₂ ∧
          (∀ z, ‖h z‖ ≤ M) ∧
          (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
        eLpNorm (fun x : Space d =>
            ∫ r in Ioi (0 : ℝ), ∫ y : Space d, h (y, r) * smoothedSphereMeasure χ (y, r) x)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (d - 1)) *
                ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p)) ∧
      (∀ (h : Space d × ℝ → ℂ),
        AEStronglyMeasurable h (volume.prod volume) →
        (∃ M R₁ R₂ : ℝ, 1 ≤ R₁ ∧ R₁ < R₂ ∧
          (∀ z, ‖h z‖ ≤ M) ∧
          (∀ y r, h (y, r) ≠ 0 → ‖y‖ ≤ R₂ ∧ r ∈ Icc R₁ R₂)) →
        eLpNorm (fun x : Space d =>
            ∫ r in Ici (1 : ℝ), ∫ y : Space d, h (y, r) * halfWaveAtom χ (y, r) x)
            (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (∫⁻ r in Ici (1 : ℝ),
              ENNReal.ofReal (r ^ (d - 1)) *
                ∫⁻ y : Space d, (ENNReal.ofReal ‖h (y, r)‖) ^ p) ^ (1 / p))

end

end ZeroLossLocalSmoothing.Proofs
