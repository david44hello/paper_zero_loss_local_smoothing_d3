# Guide to the proof

These are Lean proofs of the main theorems of [version 2](https://doi.org/10.5281/zenodo.25662883). The comparison names preserve [version 1](https://doi.org/10.5281/zenodo.25643897) numbering. The [claim map](CLAIM_MAP.tsv) gives both references.

## Start with the four main results

The key estimate controls a sum of waves with arbitrary coefficients. The centers and radii are allowed to vary independently. No product representation of the coefficients is required. For dimension d at least three the spherical estimates use 1 < p < 2d/(d+1). The wave estimates use the dual range q > 2d/(d−1), with q finite.

* **Theorem 1.2.** Part (i) bounds the half-wave of Schwartz data on the time interval [1,2] by the Besov norm at order (d−1)/2 − d/q, and the latter by the Sobolev norm of the same order. The partition is fixed before the constants are chosen. The same bound holds for the sum of the absolute values of the dyadic pieces. `WaveRestricted` controls the sequence of dual test functions by a common majorant. `WaveInterpolation` interpolates the restricted bounds. `WaveDuality` pairs each piece with its own phase. `WaveBounds` combines both estimates and includes pointwise absolute convergence. Part (ii) gives the weighted estimate from time 1 to infinity with a smooth compact frequency cutoff away from zero.
* **Theorem 1.3.** Part (i) handles both the spherical and the half-wave sums. Part (ii) proves the bound on bounded compact data away from radius zero and constructs the extension to the full weighted Lp space, unique among continuous linear maps with the stated norm bound. See `SphereExtension` and `ExtensionsAndPolish`. The unit-cell estimate for singular measures and its graph application are in Appendix E. Both convolutions are absolutely convergent almost everywhere. The proof uses this interpretation directly, without comparing it to a separate extension from compactly supported measures. `AbsoluteConvolution` proves this using a smooth representative of the kernel and then transfers the assertion back to the given representative.
* **Theorem 1.4.** The operator norm and three tests are linked by a cycle of inequalities. For the radial comparison, the dyadic partition function itself provides a nonzero radial Schwartz test. The original single-function test can therefore be any nonzero Schwartz function. Lean states the direction that bounds the full norm by a multiple of the radial norm. The opposite inequality follows by taking a supremum over a subset of the tests. The endpoint statement produces a multiplier violating any proposed uniform constant for all three tests.
* **Theorem 1.5.** The second Lorentz index may be infinite. For a bounded measurable radial symbol and 0 < q < p, finiteness of the Lp to Lorentz (p,q) norm forces the symbol to vanish almost everywhere. The zero operator gives the immediate converse, which is outside the comparison. For logarithmic damping the threshold is strict at finite q and includes zero at infinity.

Operator norms are suprema over nonzero Schwartz tests. The multiplier statements use those suprema directly. `SobolevExtension` identifies the completed domain of Theorem 1.2(i) with Lq in Bessel coordinates. Multiplying the Fourier transform by (1 + 4π²‖ξ‖²)^(s/2) maps Schwartz functions onto Schwartz functions. The norm bound extends the half-wave from this dense image, and agreement on it determines the extension uniquely. The null-line example treats the positive kernel, without the subsequent discussion of cancellation in Remark 3.1.

## Normalizations

The sphere carries ordinary surface measure. For radius r we push the unit sphere measure forward by dilation and multiply it by r^(d−1). Mathlib's `Measure.toSphere_apply_univ` gives unit-sphere mass d times the volume of the unit ball. The unit-cell norm is the ℓp norm of the variation masses of the half-open unit lattice cubes.

The Besov norm is inhomogeneous, with both indices equal to q. Its q-th power sums the q-th powers of the weighted Lq norms of the frequency pieces, including the low-frequency term at k = 0. The logarithmic damping factor in Theorem 1.5(ii) is (log(e/(1−‖ξ‖²)))^(−b) on the open unit ball.

## Inputs and proof route

[Definitions](ZeroLossLocalSmoothing/Defs.lean) gives the Fourier convention, the sphere measures, distributional support, polar representation of complex measures, dyadic partition and norms. The same file defines both cited hypotheses, `UnitTimeAnnular` and `ConeReverseSquareFunction`. [Inputs](ZeroLossLocalSmoothing/Inputs.lean) states the rescaled estimate derived from the first.

1. **LS** denotes the positive-sign estimate on [1,2] at frequency R ≥ 2, from *Local smoothing for the Euclidean wave equation*, Theorem 1.2. See also Xiangyu Wang, [Theorem 1.2](https://arxiv.org/abs/2611.30274). The fixed smooth cutoff has compact support away from zero and may be nonradial. [AnnularScaling](ZeroLossLocalSmoothing/Proofs/AnnularScaling.lean) proves the change of scale to [R,2R] and treats the negative sign by conjugation.
2. **RS** denotes the estimate in Faruk Temur, [Theorem 1, equation (1.2)](https://arxiv.org/abs/2611.07085), at scale D squared. The formulation uses a maximal separated direction net and the cap and cone support conditions in (RS).

Lean does not prove the two cited estimates from their original sources. Neither appears as an added axiom. Eight statements use the two estimates. The endpoint failure in Theorem 1.4 and the triviality clause in Theorem 1.5(i) use neither. The three geometric results are independent of these estimates. `AverageProjection` obtains the incidence input by integrating spherical zones and summing over dyadic distances.

From [the proof statements](ZeroLossLocalSmoothing/Paper/Statements.lean), follow `masterDistEst_all` to `Assembly3D` for dimension three and `HighDimSph` for higher dimensions. In three dimensions, `Assembly3DProp63AssembleC` joins the estimates on each parent cube along the dyadic chain. It records the amplitude recurrence, sums the deletion costs, and controls the squared norm and the contribution of later spheres. `StatementsWire` then applies the distribution estimate to spherical measures, local smoothing and the radial multiplier tests. The mathematical library uses Mathlib's Fourier analysis, integration, real powers and finite sums.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Reproduction

Use the pinned Lean and Mathlib versions. From this directory run `bash scripts/check.sh`. It builds the library, prints the axioms of each target, and compares the solution to an independently imported list of statements. Comparator checks statement equality and the permitted axioms. Lean's default kernel and the bundled nanoda kernel check the solution export. `RegistryChallenge.lean` contains the definitions followed by the eleven targets with open proof bodies. `RegistrySolution.lean` imports the proofs. The solution has no dependency on the challenge.

Copyright (C) Dave Goel 2026–now. All rights reserved.
