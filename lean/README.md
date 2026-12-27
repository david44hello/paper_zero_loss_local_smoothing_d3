<!-- LIVE-LINKS-START -->
**Checked by Lean 4 and nanoda. Statements compared with Comparator.**

**Scope.** Eleven statements cover the main estimates and three geometric results. Three are unconditional and eight are conditional. For Remark 3.1, only the positive-kernel obstruction is compared. The two external estimates are passed as theorem inputs. Lean does not prove the positive unit-time annular estimate of the preprint *Local smoothing for the Euclidean wave equation* (LS) or Temur's cone reverse square function estimate (RS). The failure of the multiplier tests in Theorem 1.4 at p = 2d/(d+1) and the triviality clause of Theorem 1.5(i) for 0 < q < p require neither estimate.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof terms satisfy Lean's kernel rules | passed |
| nanoda | A separate implementation checks the proof terms | passed |
| Comparator | The 11 compared theorems match the Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_zero_loss_local_smoothing_d3/
<!-- LIVE-LINKS-END -->

# The Endpoint Local Smoothing Conjecture Holds in Three and Higher Dimensions

Dave Goel

Theorem numbers as in version 2 of the paper.

Lean 4 source: https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/tree/main/lean

Theorem 1.2(i) includes the absolute sum of dyadic waves on Schwartz data and the extension of the half-wave to the full Sobolev domain in Bessel coordinates, unique within the stated norm bound. Lean derives the rescaling to [R,2R] and both signs from the positive unit-time estimate.

The two wave estimates are explicit inputs. Lean does not prove the cited estimates. Multiplier norms are suprema over nonzero Schwartz tests. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3). Numbers here refer to version 2. The [claim map](CLAIM_MAP.tsv) connects them to the declaration names, which retain version 1 numbering.

Here d ≥ 3. The wave estimates require 2d/(d−1) < q < ∞. The spherical and multiplier bounds use 1 < p < 2d/(d+1), with failure of the multiplier tests at p = 2d/(d+1). The unit-cell bound uses the same open p range. The geometric results concern dimension three.

| Paper result | Lean statement | External estimates |
| --- | --- | --- |
| 1.2(i) | Inhomogeneous Besov (q,q) and Sobolev bounds of order (d−1)/2 − d/q for the absolute sum and the half-wave on [1,2] | LS, RS |
| 1.2(ii) | Global weighted estimate for annular data | LS, RS |
| 1.3(i) | Separated spherical measures and half-waves with arbitrary coefficients | LS, RS |
| 1.3(ii) | Continuous estimate and extension to weighted Lp | LS, RS |
| 1.4 | The operator norm, three tests, radial testing and endpoint failure | LS, RS for the tests and radial testing. None for endpoint failure. |
| 1.5(i) | Lorentz tests and triviality for 0 < q < p | LS, RS for the tests only |
| 1.5(ii) | Logarithmic Bochner–Riesz thresholds, including weak type | LS, RS |
| Remark 3.1 | Positive-kernel obstruction for tangent spheres | None |
| 3.4 | Matched caps | None |
| 3.5 | Three-point cap incidence | None |
| E.1 and its application | Unit-cell measures and measurable graphs | LS, RS |

See the [reading guide](WHAT_TO_READ.md) for the precise scope, conventions and sources. Read the [statements with proofs](ZeroLossLocalSmoothing/Paper/Statements.lean) and the [definitions of both hypotheses](ZeroLossLocalSmoothing/Defs.lean). The [scaling proof](ZeroLossLocalSmoothing/Proofs/AnnularScaling.lean) derives the two-sign form of (LS).

## How to verify

Install Lean with elan. Run the following from this directory, with network access for the pinned dependencies.

```sh
bash scripts/check.sh
```

The expected final line is `All eleven statements checked.` The open proof bodies in `RegistryChallenge.lean` specify the comparison targets. The solution imports the proved library independently.

Copyright (C) Dave Goel 2026–now. All rights reserved.
