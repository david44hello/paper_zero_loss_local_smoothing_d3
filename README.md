# Sogge's Local Smoothing Conjecture for Waves Proven with Zero Loss Above the Critical Exponent in 3D and Higher

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/VNTSF.DSBSG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25643897  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25643896

## Abstract

We resolve three classical conjectures in Euclidean harmonic analysis across all dimensions d ≥ 3 throughout the optimal exponent range 1 < p < 2d/(d+1) (and dual range 2d/(d−1) < q < ∞): (1) Sogge's local smoothing conjecture for the wave equation with zero ε-loss at the exact critical Sobolev regularity s_+(q) = (d−1)/2 − d/q — and in fact from the sharp inhomogeneous Besov space B^{s_+(q)}_{q,q}(ℝ^d) to L^q(ℝ^d × [1,2]) — upgrading the recent s_+(q)+ε resolution across the full range 2d/(d−1) < q < ∞ (zero-loss estimates were previously known only for q > 2(d−1)/(d−3) in d ≥ 4), together with the global-in-time weighted wave estimate ∫₁^∞ ∫_{ℝ^d} |e^{ir|D|} P_χ f(y)|^q dy r^{(d−1)(1−q/2)} dr ≲ ‖f‖_q^q; (2) Problem 10 of Grafakos, Oliveira e Silva, Pramanik, Seeger, and Stovall and Hypothesis Sph(p,d) of Heo, Nazarov, and Seeger on the sharp L^p inequality for arbitrary linear combinations of translates of smoothed spherical measures on ℝ^d (providing in particular a direct derivation of the unit-cell singular center measure bound of Lai and its measurable hypersurface-graph corollary, following Lai's cell-sampling and graph-pushforward arguments); and (3) Seeger's Conjecture IV, giving the complete characterization of all L^p → L^p and Lorentz L^p → L^{p,q} (p ≤ q ≤ ∞) bounded radial Fourier multipliers on ℝ^d by uniform dyadically localized kernel norms, together with the sharp logarithmic damping threshold b > 1/q for p ≤ q < ∞ (and b ≥ 0 when q = ∞) for critical Bochner–Riesz multipliers in L^{p,q}. The principal new geometric obstruction occurs in dimension d = 3, where the stationary-phase decay order s = (d−1)/2 = 1 fails to sum distant pairs without Cladek's product structure (we show in Remark 1.6 that the positive distant-pair majorant with pure ball density and actual mass fails along null lines in ℝ^{3+1}). We overcome this obstruction in d = 3 via an elementary four-light-cone intersection theorem in ℝ^{3+1} (using Cramer's rule, unconditional quadratic two-ball localization, and Archimedes' spherical-zone bound) that yields the matching bound directly without cone decoupling or restricted projections, combined with three-point barycentric interpolation on spherical caps for widely separated radii, critical annular local smoothing, and the reverse square function estimate for the cone. For completeness, we include a concise treatment of the d ≥ 4 branch (where distant pairs in d ≥ 4 sum without product structure) and deduce zero-loss local smoothing uniformly in all d ≥ 3 via a compactly supported temporal mollifier, a space-time Whitney decomposition, and Stein–Weiss weighted real interpolation.

## Contents

- `paper/zero_loss_local_smoothing_d3_v1.pdf`: the paper (v1, 52 pages).
- `paper/zero_loss_local_smoothing_d3_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
