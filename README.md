# The Fraas–Krejčiřík–Pinchover (2010) Heat Kernel Equivalence Conjecture Is False, Even for Equal Spectra

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TPFLC.KSDZL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770132  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770131

## Abstract

Fraas, Krejčiřík and Pinchover (2010) conjectured that two subcritical operators that agree outside a compact set have equivalent heat kernels, which means that the quotient of the two kernels stays between two positive constants. We show that this is false for Schrödinger operators on ℝ^d, for every d ≥ 1, even if both operators have the spectrum [0, ∞). We construct one smooth radial potential V with 0 ≤ V ≤ 1 and V(x) → 0 as |x| → ∞ such that adding any nonzero compactly supported continuous potential W of one sign changes the heat kernel of −Δ + V by an unbounded factor along a sequence of times t_n → ∞. For every W ≥ 0, and for small multiples of every W ≤ 0, the operators −Δ + V and −Δ + V + W are both subcritical with spectrum [0, ∞). So the later forms of the conjecture by Pinchover and by Ganguly and Pinchover, where the generalized principal eigenvalues are equal and the principal parts coincide, are false as well, and the doubling condition in the positive result of Ganguly and Pinchover cannot be removed. The factor can be larger than any subexponential function of time that is prescribed before V is chosen. This is optimal if both spectra start at the same point. A variant of the construction gives smooth potentials with values in [0, 1] for which the ratio of the heat kernel at two diagonal points does not converge as t → ∞.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_heat_kernels_compact_perturbations/tree/main/lean
- **Scope (full conditional formalization of version 1):** All five numbered results of version 1 of the paper (Theorem 1.1, Corollary 1.2—compared in its existence form, with the implication for any qualifying witness also proved in `lean/Heat/Corollary.lean`—Theorem 1.3, Lemma 2.1, and Lemma 2.2; 5 compared declarations in total: 0 unconditional and 5 conditional) are proved in Lean 4 (`v4.37.1`) with no custom axioms and no steps of this paper's own proofs assumed. The five conditional proofs assume cited external analytic inputs from the literature as explicit typed hypotheses (`AnalysisFacts`, `GreenFacts`, `LineRegularity`, `TensorLaw`, `OrderLaws`, `GaussianFacts`, and `Duhamel`); construction of the Euclidean Schrödinger semigroups and verification of those external analytic inputs are outside this formalization.
- **Independent verification:** Checked by Lean 4, `nanoda`, and `lake comparator` against the standalone specification in `lean/RegistryChallenge.lean`.
- **Guide and claim map:** See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_kernels_compact_perturbations/) for proof news.

## Contents

- `paper/heat_kernels_compact_perturbations_v1.pdf`: the paper (v1, 7 pages).
- `paper/heat_kernels_compact_perturbations_v1.tex`: its LaTeX source.
- `lean/`: full conditional Lean 4 formalization of version 1 (5 compared declarations: 0 unconditional and 5 conditional on explicit external analytic hypotheses).
- `LICENSE`: terms for the Lean 4 formalization and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 formalization (`lean/`) and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies (Lean 4 and Mathlib) retain their own terms.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heat_kernels_compact_perturbations/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_heat_kernels_compact_perturbations/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:15:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_heat_kernels_compact_perturbations/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_heat_kernels_compact_perturbations/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (57 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:54:35 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
