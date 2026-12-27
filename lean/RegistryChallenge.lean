-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Shared Definitions for Zero-Loss Local Smoothing and Spherical Measures in `d ≥ 3`

All mathematical objects used in the main theorem statements of the paper live in this
single module, built directly on Mathlib's Euclidean spaces, Borel/Lebesgue measures,
spherical surface measure (`Measure.toSphere`), Schwartz spaces, and Bochner integrals.

Notes on analytic domains:
- Locally finite complex Borel measures on `ℝ^d` (which may have infinite total variation,
  as required by Theorem 1.1(iii)) are represented via polar decomposition
  `LocallyFiniteComplexMeasure d`: a locally finite positive Borel measure `variation`
  (`IsFiniteMeasureOnCompacts`) together with a measurable unimodular density `density`.
- `fourierTransform`, `invFourierTransform`, `halfWave`, `freqProj`, `besovNorm`,
  `sobolevNorm`, and `radialMultiplierOp` are evaluated on Schwartz functions
  `SchwartzMap (Space d) ℂ` (or compactly supported/integrable symbols) so Bochner
  integrals never degenerate; distributional Fourier support for general `L^p` kernels
  is encoded via `DistFourierSuppIn`.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal ContDiff

namespace ZeroLossLocalSmoothing

noncomputable section

/-! ### 1. Euclidean Space, Parameters, and Critical Exponents -/

/-- `d`-dimensional Euclidean space `ℝ^d` with the standard `ℓ²` norm. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Space-radius parameter `P = (y, r) ∈ ℝ^d × ℝ`. -/
abbrev Param (d : ℕ) := Space d × ℝ

/-- Standard Euclidean `ℓ²` norm on `ℝ^d × ℝ ≅ ℝ^{d+1}`. -/
def euclidParamNorm {d : ℕ} (P : Param d) : ℝ :=
  Real.sqrt (‖P.1‖ ^ 2 + P.2 ^ 2)

/-- Open Euclidean ball `B(x, h) ⊂ ℝ^{d+1}`. -/
def paramBall {d : ℕ} (x : Param d) (h : ℝ) : Set (Param d) :=
  {P : Param d | euclidParamNorm (P - x) < h}

/-- Unit sphere `𝕊^{d-1} ⊂ ℝ^d`. -/
def unitSphere (d : ℕ) : Set (Space d) :=
  Metric.sphere (0 : Space d) 1

/-- Linear support functional `π_u P = r + ⟨y, u⟩` for `P = (y, r)` and `u ∈ ℝ^d`. -/
def piProj {d : ℕ} (u : Space d) (P : Param d) : ℝ :=
  P.2 + inner ℝ P.1 u

/-- Orthogonal projection `P_{θ^⊥} v = v - ⟨v, θ⟩ θ` onto `θ^⊥ ⊂ ℝ^d` (for `‖θ‖ = 1`). -/
def orthProj {d : ℕ} (θ v : Space d) : Space d :=
  v - (inner ℝ v θ) • θ

/-- Stationary-phase decay exponent `s = (d - 1) / 2` (for `d ≥ 3`). -/
def sDecay (d : ℕ) : ℝ := ((d : ℝ) - 1) / 2

/-- Critical radial-multiplier / spherical-measure exponent `p_c = 2d / (d + 1)` (for `d ≥ 2`). -/
def pCrit (d : ℕ) : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 1)

/-- Dual critical local smoothing exponent `q_c = 2d / (d - 1)` (for `d ≥ 2`). -/
def qCrit (d : ℕ) : ℝ := 2 * (d : ℝ) / ((d : ℝ) - 1)

/-- Affine critical local smoothing Sobolev regularity `s_+(q) = (d - 1) / 2 - d / q`. -/
def sPlus (d : ℕ) (q : ℝ) : ℝ := ((d : ℝ) - 1) / 2 - (d : ℝ) / q

/-- Critical Bochner--Riesz index `α(p) = d / p - (d + 1) / 2`. -/
def alphaBR (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) / p - ((d : ℝ) + 1) / 2

/-- Logarithmic weight `l(v) = 1 + log(2 + v)` (for `v ≥ 0`). -/
def lLog (v : ℝ) : ℝ := 1 + Real.log (2 + v)

/-! ### 2. Separation, Frostman Density, Matchings, and Null-Line Kernel (`d = 3` Geometric Core) -/

/-- A finite set `S ⊂ ℝ^d` is `δ`-separated if distinct points have distance `≥ δ`. -/
def IsSeparated {d : ℕ} (δ : ℝ) (S : Finset (Space d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖

/-- A finite subset `S ⊂ 𝕊^{d-1}` is a maximal `δ`-separated net on `𝕊^{d-1}` if it is
`δ`-separated and every point of `𝕊^{d-1}` lies within distance `< δ` of some point of `S`. -/
def IsMaximalSeparated {d : ℕ} (δ : ℝ) (S : Finset (Space d)) : Prop :=
  (∀ θ ∈ S, θ ∈ unitSphere d) ∧
  IsSeparated δ S ∧
  (∀ u ∈ unitSphere d, ∃ θ ∈ S, ‖u - θ‖ < δ)

/-- A finite parameter set `S ⊂ ℝ^d × ℝ` is `δ`-separated in the Euclidean `ℝ^{d+1}` metric. -/
def IsParamSeparated {d : ℕ} (δ : ℝ) (S : Finset (Param d)) : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → δ ≤ euclidParamNorm (P - Q)

/-- One-dimensional Frostman ball bound `#(Y ∩ B(x, h)) ≤ U * h` for all `x ∈ ℝ^{d+1}`
and all `1 ≤ h ≤ H`. -/
def FrostmanBallBound {d : ℕ} (U H : ℝ) (Y : Finset (Param d)) : Prop :=
  ∀ x : Param d, ∀ h : ℝ, 1 ≤ h → h ≤ H →
    ((Y.filter (fun P => euclidParamNorm (P - x) < h)).card : ℝ) ≤ U * h

/-- A matching `M ⊂ (X × Θ) × (Y × Θ)` of pairs `((P, θ), (Q, θ))` where each `(P, θ)`
and each `(Q, θ)` appears in at most one pair. -/
def IsDirectionMatching
    (X Y : Finset (Param 3)) (Θ : Finset (Space 3))
    (M : Finset ((Param 3 × Space 3) × (Param 3 × Space 3))) : Prop :=
  (∀ e ∈ M, e.1.1 ∈ X ∧ e.2.1 ∈ Y ∧ e.1.2 ∈ Θ ∧ e.1.2 = e.2.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Null-line point `P_m = (m e_1, L + m) ∈ ℝ^3 × ℝ` from Remark 1.6. -/
def nullLinePoint (L : ℝ) (m : ℕ) : Param 3 :=
  (EuclideanSpace.single (0 : Fin 3) (m : ℝ), L + (m : ℝ))

/-- Positive symmetric tangency kernel `K_1(P, Q)` from Remark 1.6 for decay order `N > 0`. -/
def positiveTangencyKernel (N : ℝ) (P Q : Param 3) : ℝ :=
  let distY := ‖P.1 - Q.1‖
  (P.2 * Q.2 / (1 + distY)) *
    ((1 + |P.2 + Q.2 + distY|) ^ (-N) +
     (1 + |P.2 + Q.2 - distY|) ^ (-N) +
     (1 + |P.2 - Q.2 + distY|) ^ (-N) +
     (1 + |P.2 - Q.2 - distY|) ^ (-N))

/-! ### 3. Fourier Transform, Half-Wave Propagator, Spherical & Locally Finite Measures -/

/-- Unitary phase `e(t) = exp(2π i t)`. -/
def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Fourier transform `f̂(ξ) = ∫_{ℝ^d} f(x) e(-⟨x, ξ⟩) dx` (used on `L¹` / Schwartz data). -/
def fourierTransform {d : ℕ} (f : Space d → ℂ) (ξ : Space d) : ℂ :=
  ∫ x : Space d, f x * ePhase (-inner ℝ x ξ)

/-- Inverse Fourier transform `ℱ⁻¹[g](x) = ∫_{ℝ^d} g(ξ) e(⟨x, ξ⟩) dξ` (used on `L¹` / Schwartz data). -/
def invFourierTransform {d : ℕ} (g : Space d → ℂ) (x : Space d) : ℂ :=
  ∫ ξ : Space d, g ξ * ePhase (inner ℝ x ξ)

/-- Distributional Fourier support `supp K̂ ⊆ S` for any tempered/locally-integrable
(in particular `L^p`) function `K : ℝ^d → ℂ`: `∫ K(x) φ̂(x) dx = 0` for every Schwartz
function `φ` whose topological support is disjoint from `S`. -/
def DistFourierSuppIn {d : ℕ} (K : Space d → ℂ) (S : Set (Space d)) : Prop :=
  ∀ φ : SchwartzMap (Space d) ℂ, Disjoint (tsupport (fun ξ => φ ξ)) S →
    ∫ x : Space d, K x * fourierTransform (fun ξ => φ ξ) x = 0

/-- Half-wave propagator `e^{i t |D|} f = ℱ⁻¹[e(t |ξ|) f̂(ξ)]` on Schwartz data. -/
def halfWave {d : ℕ} (t : ℝ) (f : Space d → ℂ) : Space d → ℂ :=
  invFourierTransform (fun ξ => ePhase (t * ‖ξ‖) * fourierTransform f ξ)

/-- Fourier frequency projection `P_χ f = ℱ⁻¹[χ f̂]` on Schwartz data. -/
def freqProj {d : ℕ} (χ : Space d → ℂ) (f : Space d → ℂ) : Space d → ℂ :=
  invFourierTransform (fun ξ => χ ξ * fourierTransform f ξ)

/-- Unnormalized `(d - 1)`-dimensional surface measure `σ_r` on the sphere
`{x ∈ ℝ^d : ‖x‖ = r}` for `r > 0` (`d ≥ 2`), with total mass `ω_{d-1} r^{d-1}`. -/
def sphereMeasure (d : ℕ) (r : ℝ) : Measure (Space d) :=
  ENNReal.ofReal (r ^ (d - 1)) •
    Measure.map (fun u : Metric.sphere (0 : Space d) 1 => r • (u : Space d))
      (volume : Measure (Space d)).toSphere

/-- Fourier-localized half-wave atom `F_P^χ` with
`ℱ[F_P^χ](ρ ω) = (r / ρ)^{(d-1)/2} χ(ρ) e(-ρ π_ω P)` (eq. (1.1)). -/
def halfWaveAtom {d : ℕ} (χ : ℝ → ℂ) (P : Param d) : Space d → ℂ :=
  invFourierTransform (fun ξ =>
    if ‖ξ‖ = 0 then 0
    else ((P.2 / ‖ξ‖) ^ sDecay d : ℝ) •
      (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))))

/-- Smoothed spherical measure `K_P^χ(x) = (χ̌ * σ_r)(x - y)` (eq. (1.1)). -/
def smoothedSphereMeasure {d : ℕ} (χ : ℝ → ℂ) (P : Param d) (x : Space d) : ℂ :=
  ∫ z : Space d, invFourierTransform (fun ξ => χ ‖ξ‖) (x - P.1 - z) ∂(sphereMeasure d P.2)

/-- Continuous spherical-measure convolution operator
`(T_ψ h)(x) = ∫_0^∞ (ψ * σ_r * h(·, r))(x) dr` from Theorem 1.1(ii) (Problem 10 / `Sph(p,d)`). -/
def sphereConvOp {d : ℕ} (ψ : Space d → ℂ) (h : Space d × ℝ → ℂ) (x : Space d) : ℂ :=
  ∫ r in Ioi (0 : ℝ),
    ∫ y : Space d,
      (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * h (y, r)

/-- Graph embedding `u ↦ (u, Γ(u)) ∈ ℝ^d` of a measurable hypersurface `Γ : ℝ^{d-1} → ℝ`
(Theorem 1.1(iii)). -/
def embedGraph (d : ℕ) (Γ : Space (d - 1) → ℝ) (u : Space (d - 1)) : Space d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i : Fin d =>
    if h : i.val < d - 1 then u ⟨i.val, h⟩ else Γ u

/-- Half-open unit lattice cube `ν + [0, 1)^d ⊂ ℝ^d` for `ν ∈ ℤ^d`. -/
def unitCube (d : ℕ) (ν : Fin d → ℤ) : Set (Space d) :=
  {x : Space d | ∀ i : Fin d, (ν i : ℝ) ≤ x i ∧ x i < (ν i : ℝ) + 1}

/-- A locally finite complex Borel measure `μ = density · d|μ|` on `ℝ^d` represented by
its polar decomposition: a locally finite positive Borel measure `variation` (which may
have infinite total mass, e.g. `∑ n⁻¹ δ_{n e₁} ∈ ℳ_p` for `p > 1`) and a measurable
unimodular phase `density`. -/
structure LocallyFiniteComplexMeasure (d : ℕ) where
  variation : Measure (Space d)
  isFiniteOnCompacts : IsFiniteMeasureOnCompacts variation
  density : Space d → ℂ
  measurable_density : Measurable density
  norm_density : ∀ x : Space d, ‖density x‖ = 1

/-- Convolution `(K * μ)(x) = ∫_{ℝ^d} K(x - y) dμ(y)` of a kernel `K` with a locally finite
complex Borel measure `μ`. -/
def convWithMeasure {d : ℕ} (K : Space d → ℂ) (μ : LocallyFiniteComplexMeasure d)
    (x : Space d) : ℂ :=
  ∫ y : Space d, K (x - y) * μ.density y ∂μ.variation

/-- Unit-cell norm `‖μ‖_{ℳ_p} = (∑_{ν ∈ ℤ^d} |μ|(ν + [0, 1)^d)^p)^{1/p}` for a
locally finite complex Borel measure `μ` on `ℝ^d` (`1 < p < ∞`). -/
def unitCellNorm {d : ℕ} (p : ℝ) (μ : LocallyFiniteComplexMeasure d) : ℝ≥0∞ :=
  (∑' ν : Fin d → ℤ, (μ.variation (unitCube d ν)) ^ p) ^ (1 / p)

/-! ### 4. Lorentz Quasi-Norms, Besov/Sobolev Norms, and Radial Multipliers -/

/-- Distribution-function Lorentz quasi-norm `‖F‖_{L^{p,q}(μ)}` (Section 9.1):
- for `0 < q < ∞`: `(∫_0^∞ (t μ({|F| > t})^{1/p})^q dt / t)^{1/q}`;
- for `q = ∞`: `sup_{t > 0} t μ({|F| > t})^{1/p}`.
Matches Section 9.1's `‖F‖_{L^{p,q}}^p = ‖t^p μ({|F| > t})‖_{L^{q/p}(dt/t)}`. -/
def eLorentzNorm {α : Type*} [MeasurableSpace α]
    (F : α → ℂ) (p : ℝ) (q : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p ≤ 0 ∨ q = 0 then 0
  else if q = (⊤ : ℝ≥0∞) then
    ⨆ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)
  else
    (∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal t * (μ {x : α | t < ‖F x‖}) ^ (1 / p)) ^ q.toReal *
        (ENNReal.ofReal t)⁻¹) ^ (1 / q.toReal)

/-- Smooth radial dyadic partition of unity `η ∈ C_c^∞({1/2 < |ξ| < 2})` with
`∑_{k ∈ ℤ} η(2^{-k} ξ) = 1` for all `ξ ≠ 0`. -/
structure RadialDyadicPartition (d : ℕ) where
  η : Space d → ℂ
  smooth : ContDiff ℝ (∞ : WithTop ℕ∞) η
  radial : ∀ ξ₁ ξ₂ : Space d, ‖ξ₁‖ = ‖ξ₂‖ → η ξ₁ = η ξ₂
  supp_annulus : tsupport η ⊆ {ξ : Space d | (1 / 2 : ℝ) < ‖ξ‖ ∧ ‖ξ‖ < 2}
  partition : ∀ ξ : Space d, ξ ≠ 0 →
    HasSum (fun k : ℤ => η ((2 : ℝ) ^ (-k) • ξ)) 1

/-- Inhomogeneous Littlewood--Paley pieces `P_0 f` (low frequency) and `P_k f` (`k ≥ 1`)
associated with a radial dyadic partition `part`, applied to Schwartz data `f`. -/
def inhomLPPiece {d : ℕ} (part : RadialDyadicPartition d) (k : ℕ)
    (f : SchwartzMap (Space d) ℂ) : Space d → ℂ :=
  if k = 0 then
    invFourierTransform (fun ξ =>
      (1 - ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)) *
        fourierTransform (fun x => f x) ξ)
  else
    freqProj (fun ξ => part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) (fun x => f x)

/-- Inhomogeneous Besov norm `‖f‖_{B^s_{q,r}(ℝ^d)} = (∑_{k ≥ 0} (2^{ks} ‖P_k f‖_{L^q})^r)^{1/r}`
for Schwartz data `f` (`q, r > 0`). -/
def besovNorm {d : ℕ} (part : RadialDyadicPartition d) (s q r : ℝ)
    (f : SchwartzMap (Space d) ℂ) : ℝ≥0∞ :=
  (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) *
    eLpNorm (inhomLPPiece part k f) (ENNReal.ofReal q) volume) ^ r) ^ (1 / r)

/-- Bessel-potential Sobolev norm `‖f‖_{L^q_s(ℝ^d)} = ‖ℱ⁻¹[(1 + 4π²|ξ|²)^{s/2} f̂]‖_{L^q}`
for Schwartz data `f` (`q > 0`), matching `|D|` of symbol `2π|ξ|`. -/
def sobolevNorm {d : ℕ} (s q : ℝ) (f : SchwartzMap (Space d) ℂ) : ℝ≥0∞ :=
  eLpNorm
    (invFourierTransform (fun ξ =>
      (((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        fourierTransform (fun x => f x) ξ))
    (ENNReal.ofReal q) volume

/-- Radial Fourier multiplier operator `T_m f = ℱ⁻¹[m f̂]` for bounded measurable radial
`m(ξ) = m_0(|ξ|)` on Schwartz data `f` (operator norms on `L^p` are defined by density
of Schwartz functions in `L^p(ℝ^d)` for `1 < p < ∞`). -/
def radialMultiplierOp {d : ℕ} (m₀ : ℝ → ℂ) (f : SchwartzMap (Space d) ℂ) : Space d → ℂ :=
  invFourierTransform (fun ξ => m₀ ‖ξ‖ * fourierTransform (fun x => f x) ξ)

/-- Operator norm `‖T_m‖_{L^p → L^{p,q}}` of a bounded measurable radial multiplier `m₀`
defined on the dense subspace `𝒮(ℝ^d) ⊂ L^p(ℝ^d)` (`1 < p < ∞`, `0 < q ≤ ∞`). -/
def radialMultiplierOpNorm (d : ℕ) (m₀ : ℝ → ℂ) (p : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (f : SchwartzMap (Space d) ℂ)
    (_ : 0 < eLpNorm (fun x => f x) (ENNReal.ofReal p) volume),
    eLorentzNorm (radialMultiplierOp m₀ f) p q volume /
      eLpNorm (fun x => f x) (ENNReal.ofReal p) volume

/-- Strong `L^p → L^p` operator norm `‖T_m‖_{L^p → L^p}` on the dense subspace `𝒮(ℝ^d)`. -/
def radialMultiplierLpOpNorm (d : ℕ) (m₀ : ℝ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (f : SchwartzMap (Space d) ℂ)
    (_ : 0 < eLpNorm (fun x => f x) (ENNReal.ofReal p) volume),
    eLpNorm (radialMultiplierOp m₀ f) (ENNReal.ofReal p) volume /
      eLpNorm (fun x => f x) (ENNReal.ofReal p) volume

/-- Radial-restriction `L^p → L^p` operator norm of `T_m` on radial Schwartz functions `𝒮_rad(ℝ^d)`. -/
def radialMultiplierLpOpNormRadial (d : ℕ) (m₀ : ℝ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (f : SchwartzMap (Space d) ℂ)
    (_ : ∀ x₁ x₂ : Space d, ‖x₁‖ = ‖x₂‖ → f x₁ = f x₂)
    (_ : 0 < eLpNorm (fun x => f x) (ENNReal.ofReal p) volume),
    eLpNorm (radialMultiplierOp m₀ f) (ENNReal.ofReal p) volume /
      eLpNorm (fun x => f x) (ENNReal.ofReal p) volume

/-- Radial multiplier applied to a dilated Schwartz test function `g(t ·)` (`t > 0`). -/
def radialMultiplierDilatedOp {d : ℕ} (m₀ : ℝ → ℂ) (t : ℝ)
    (g : SchwartzMap (Space d) ℂ) : Space d → ℂ :=
  invFourierTransform (fun ξ => m₀ ‖ξ‖ * fourierTransform (fun x => g (t • x)) ξ)

/-- One-dimensional localized kernel `κ_t(u) = ∫_0^∞ φ(ρ) m_0(t ρ) e(u ρ) dρ`. -/
def kappa1D (φ m₀ : ℝ → ℂ) (t u : ℝ) : ℂ :=
  ∫ ρ in Ioi (0 : ℝ), φ ρ * m₀ (t * ρ) * ePhase (u * ρ)

/-- Logarithmically damped critical Bochner--Riesz radial multiplier `m_b` (Theorem 1.4(ii)),
guarded on `0 ≤ r < 1`. -/
def dampedBochnerRiesz (d : ℕ) (p b : ℝ) (r : ℝ) : ℂ :=
  if 0 ≤ r ∧ r < 1 then
    (((1 - r ^ 2) ^ alphaBR d p *
      (Real.log (Real.exp 1 / (1 - r ^ 2))) ^ (-b) : ℝ) : ℂ)
  else 0

end

end ZeroLossLocalSmoothing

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

/-- Positive half-wave estimate at frequency R on the unit time interval [1, 2].
This is the source form used in Section 2.1 (*Local smoothing for the Euclidean wave equation*, 2026, Theorem 1.2, and
Wang 2026, Theorem 1.2). The constant may depend on the fixed smooth annular
cutoff, but is uniform in R and g. -/
def UnitTimeAnnular (d : ℕ) : Prop :=
  2 ≤ d →
  ∀ (χ₀ : Space d → ℂ),
    ContDiff ℝ (∞ : WithTop ℕ∞) χ₀ →
    HasCompactSupport χ₀ →
    (0 : Space d) ∉ tsupport χ₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ), 2 ≤ R →
        ∀ (g : SchwartzMap (Space d) ℂ),
          eLpNorm
            (fun z : Space d × ℝ =>
              halfWave z.2 (freqProj (fun ξ => χ₀ (R⁻¹ • ξ)) (fun x => g x)) z.1)
            (ENNReal.ofReal (qCrit d))
            (volume.prod (volume.restrict (Icc (1 : ℝ) 2))) ≤
          ENNReal.ofReal (C * lLog R ^ (2 / qCrit d)) *
            eLpNorm (fun x => g x) (ENNReal.ofReal (qCrit d)) volume

/-- **External Input `(RS)`**: Critical reverse square function estimate for the cone at
`q_c = 2d/(d-1)` (Temur 2026, `arXiv:2611.07085`, Theorem 1, eq. (1.2), at `R = D²`,
Section 2.1) for `d ≥ 2` and a maximal `D⁻¹`-separated direction net `Θ ⊂ 𝕊^{d-1}`. -/
def ConeReverseSquareFunction (d : ℕ) : Prop :=
  2 ≤ d →
  ∀ (c C_rad : ℝ), 0 < c → c < C_rad →
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : ℝ), 2 ≤ D →
        ∀ (Θ : Finset (Space d)),
          IsMaximalSeparated (1 / D) Θ →
          ∀ (f : Space d → SchwartzMap (Space d × ℝ) ℂ),
            (∀ θ ∈ Θ, ∀ ξ : Space d, ∀ τ : ℝ,
              (∫ z : Space d × ℝ, f θ z * ePhase (-(inner ℝ z.1 ξ + z.2 * τ))) ≠ 0 →
                c ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_rad ∧
                ‖(‖ξ‖⁻¹ • ξ) - θ‖ ≤ C_rad / D ∧
                |τ - ‖ξ‖| ≤ C_rad / D ^ 2) →
            eLpNorm (fun z : Space d × ℝ => ∑ θ ∈ Θ, f θ z)
              (ENNReal.ofReal (qCrit d)) volume ≤
            ENNReal.ofReal (C * lLog D ^ (5 / qCrit d)) *
              eLpNorm
                (fun z : Space d × ℝ => Real.sqrt (∑ θ ∈ Θ, ‖f θ z‖ ^ 2))
                (ENNReal.ofReal (qCrit d)) volume

end

end ZeroLossLocalSmoothing

namespace ZeroLossLocalSmoothing.Proofs
noncomputable section

/-- The inhomogeneous piece of the half-wave, with the same cutoff as `inhomLPPiece`. -/
@[expose] public def dyadicWavePiece {d : ℕ} (part : RadialDyadicPartition d)
    (k : ℕ) (f : SchwartzMap (Space d) ℂ) (z : Space d × ℝ) : ℂ :=
  invFourierTransform (fun ξ =>
    ePhase (z.2 * ‖ξ‖) *
      ((if k = 0 then 1 - ∑' j : ℕ, part.η ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) • ξ)
        else part.η ((2 : ℝ) ^ (-(k : ℤ)) • ξ)) * fourierTransform (fun x => f x) ξ)) z.1

end
end ZeroLossLocalSmoothing.Proofs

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
            ENNReal.ofReal (C * ∑ P ∈ Pset, P.2 ^ (d - 1) * ‖c P‖ ^ p) := by sorry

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
             ⇑(T (hm.toLp h)) =ᵐ[volume] sphereConvOp (fun x => ψ x) h) := by sorry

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
              eLpNorm g (ENNReal.ofReal p) volume) := by sorry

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
            ⇑(T v) =ᵐ[volume.prod (volume.restrict (Icc 1 2))] (fun z => halfWave z.2 f z.1)) := by sorry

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
          ENNReal.ofReal C * (eLpNorm (fun x => f x) (ENNReal.ofReal q) volume) ^ q := by sorry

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
        ENNReal.ofReal C * Q4 < Q1) := by sorry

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
        (fun ξ : Space d => m₀ ‖ξ‖) =ᵐ[volume] 0) := by sorry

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
    (q = ⊤ → (radialMultiplierOpNorm d (dampedBochnerRiesz d p b) p ⊤ < ⊤ ↔ 0 ≤ b)) := by sorry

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
          (M.card : ℝ) ≤ C_match * N * H ^ ((9 : ℝ) / 10) := by sorry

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
          ≤ C_star * A ^ 2 * T ^ (-(1 : ℝ) / 25) * ((X.card : ℝ) + (B : ℝ)) := by sorry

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
              positiveTangencyKernel N (nullLinePoint L p.1) (nullLinePoint L p.2)) := by sorry

end

end ZeroLossLocalSmoothing.Paper
