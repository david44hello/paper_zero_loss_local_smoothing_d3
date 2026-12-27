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
- The locally finite complex Borel measures in Proposition E.1 of version 2
  may have infinite total variation. We represent them by polar decomposition
  `LocallyFiniteComplexMeasure d`: a locally finite positive Borel measure `variation`
  (`IsFiniteMeasureOnCompacts`) together with a measurable unimodular density `density`.
- The applications specify the function classes for the Fourier integrals.
  In particular, the multiplier tests use Schwartz data. Proposition E.1
  uses `DistFourierSuppIn` with an `L^p` kernel and a closed annulus.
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

/-- Null-line point `P_m = (m e_1, L + m) ∈ ℝ^3 × ℝ` from Remark 3.1 of version 2. -/
def nullLinePoint (L : ℝ) (m : ℕ) : Param 3 :=
  (EuclideanSpace.single (0 : Fin 3) (m : ℝ), L + (m : ℝ))

/-- Symmetric tangency kernel `K_1(P, Q)` of Remark 3.1 of version 2, with decay order
`N > 0`. It is positive when both radii `P.2` and `Q.2` are positive. -/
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

/-- The Schwartz test condition `∫ K(x) φ̂(x) dx = 0` whenever the topological support
of `φ` is disjoint from `S`. For closed `S` and `K ∈ L^p` with `1 ≤ p ≤ ∞`, the
pairings are integrable and this expresses distributional Fourier support in `S`. -/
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

/-- Half-wave atom `F_P^χ` defined by an inverse Fourier integral. For the smooth
cutoff compactly supported in `(0,∞)` and `P = (y,r)` with `r ≥ 1` in Theorem 1.3(i)
of version 2, Fourier inversion gives, for `ρ > 0` and unit `ω`,
`ℱ[F_P^χ](ρ ω) = (r / ρ)^{(d-1)/2} χ(ρ) e(-ρ π_ω P)`. -/
def halfWaveAtom {d : ℕ} (χ : ℝ → ℂ) (P : Param d) : Space d → ℂ :=
  invFourierTransform (fun ξ =>
    if ‖ξ‖ = 0 then 0
    else ((P.2 / ‖ξ‖) ^ sDecay d : ℝ) •
      (χ ‖ξ‖ * ePhase (-(‖ξ‖ * P.2 + inner ℝ P.1 ξ))))

/-- Smoothed spherical measure `K_P^χ(x) = (χ̌ * σ_r)(x - y)` in Theorem 1.3(i) of version 2. -/
def smoothedSphereMeasure {d : ℕ} (χ : ℝ → ℂ) (P : Param d) (x : Space d) : ℂ :=
  ∫ z : Space d, invFourierTransform (fun ξ => χ ‖ξ‖) (x - P.1 - z) ∂(sphereMeasure d P.2)

/-- Continuous spherical-measure convolution operator
`(T_ψ h)(x) = ∫_0^∞ (ψ * σ_r * h(·, r))(x) dr` from Theorem 1.3(ii) of version 2. -/
def sphereConvOp {d : ℕ} (ψ : Space d → ℂ) (h : Space d × ℝ → ℂ) (x : Space d) : ℂ :=
  ∫ r in Ioi (0 : ℝ),
    ∫ y : Space d,
      (∫ z : Space d, ψ (x - y - z) ∂(sphereMeasure d r)) * h (y, r)

/-- Graph embedding `u ↦ (u, Γ(u)) ∈ ℝ^d` of a measurable hypersurface `Γ : ℝ^{d-1} → ℝ`
(Proposition E.1 of version 2). -/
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

/-- Distribution-function Lorentz quasi-norm `‖F‖_{L^{p,q}(μ)}` for `p > 0` (Appendix F of version 2).
- for `0 < q < ∞`: `(∫_0^∞ (t μ({|F| > t})^{1/p})^q dt / t)^{1/q}`;
- for `q = ∞`: `sup_{t > 0} t μ({|F| > t})^{1/p}`.
The normalization is `‖F‖_{L^{p,q}}^p = ‖t^p μ({|F| > t})‖_{L^{q/p}(dt/t)}`. -/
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

/-- Logarithmically damped critical Bochner--Riesz radial multiplier `m_b` (Theorem 1.5(ii) of version 2),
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
