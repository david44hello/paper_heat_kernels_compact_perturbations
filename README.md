# The Fraas–Krejčiřík–Pinchover (2010) Heat Kernel Equivalence Conjecture Is False, Even for Equal Spectra

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TPFLC.KSDZL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770132  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770131

## Abstract

Fraas, Krejčiřík and Pinchover (2010) conjectured that two subcritical operators that agree outside a compact set have equivalent heat kernels, which means that the quotient of the two kernels stays between two positive constants. We show that this is false for Schrödinger operators on ℝ^d, for every d ≥ 1, even if both operators have the spectrum [0, ∞). We construct one smooth radial potential V with 0 ≤ V ≤ 1 and V(x) → 0 as |x| → ∞ such that adding any nonzero compactly supported continuous potential W of one sign changes the heat kernel of −Δ + V by an unbounded factor along a sequence of times t_n → ∞. For every W ≥ 0, and for small multiples of every W ≤ 0, the operators −Δ + V and −Δ + V + W are both subcritical with spectrum [0, ∞). So the later forms of the conjecture by Pinchover and by Ganguly and Pinchover, where the generalized principal eigenvalues are equal and the principal parts coincide, are false as well, and the doubling condition in the positive result of Ganguly and Pinchover cannot be removed. The factor can be larger than any subexponential function of time that is prescribed before V is chosen. This is optimal if both spectra start at the same point. A variant of the construction gives smooth potentials with values in [0, 1] for which the ratio of the heat kernel at two diagonal points does not converge as t → ∞.

## Contents

- `paper/heat_kernels_compact_perturbations_v1.pdf`: the paper (v1, 7 pages).
- `paper/heat_kernels_compact_perturbations_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:15:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
