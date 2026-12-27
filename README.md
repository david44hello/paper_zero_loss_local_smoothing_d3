# The Endpoint Local Smoothing Conjecture Holds in Three and Higher Dimensions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/VNTSF.DSBSG  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25695791  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25643896

## Abstract

Sogge's local smoothing conjecture, recently proved by OpenAI, bounds a solution of the wave equation on R^d over a finite time interval by its initial data, with an arbitrarily small loss of derivatives. Heo, Nazarov and Seeger conjectured that in L^q no loss is needed for 2d/(d-1) < q < ∞, and proved this for d ≥ 4 and q > 2(d-1)/(d-3). We prove their conjecture for every d ≥ 3: in this range the half-wave propagator maps the Sobolev space L^q_s(R^d) of the sharp order s = (d-1)/2 - d/q to L^q(R^d × [1,2]). The proof rests on a sharp L^p inequality, 1 < p < 2d/(d+1), for sums of frequency-localized spheres with separated parameters and arbitrary coefficients. It also gives a characterization of the radial Fourier multipliers of L^p(R^d) in this range, as Seeger conjectured. In three dimensions the new ingredient is an elementary count of spheres that nearly touch in many different directions.

## Contents

- `paper/zero_loss_local_smoothing_d3_v3.pdf`: the paper (v3, 57 pages).
- `paper/zero_loss_local_smoothing_d3_v3.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the main theorems of version 2 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## Lean 4 Verification

**Lean 4 source:** https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/tree/main/lean

The [`lean/`](lean/README.md) folder contains a Lean 4 formalization of eleven statements from version 2 (three unconditional geometric results and eight main estimates conditional on two cited wave estimates, the positive unit-time annular estimate (LS) and Temur's cone reverse square function estimate (RS); see [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)). The local estimate includes the absolute sum of dyadic waves on Schwartz data, the half-wave extends to the full Sobolev space in Bessel coordinates, and multiplier norms are defined by testing on nonzero Schwartz functions. Checked with Lean 4, `nanoda`, and `lake comparator` (`bash scripts/check.sh` inside `lean/`).

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (70 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 19:04:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981880** (`2026-12-27 19:25:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 17:25:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981712** (`2026-12-26 17:54:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_zero_loss_local_smoothing_d3/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 19:30:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981882** (`2026-12-27 19:51:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
