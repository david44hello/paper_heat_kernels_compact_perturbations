<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All three principal results of the paper are proved, given cited external results from the literature (listed below; zero custom Lean axioms); the comparison uses the existence form of Corollary 1.2 (the implication for any qualifying witness is proved in `Heat/Corollary.lean`), and Lemmas 2.1 and 2.2 are also proved in the library. Across the five results, the assumed external analytic inputs are given as explicit typed hypotheses (`AnalysisFacts`, `GreenFacts`, `LineRegularity`, `TensorLaw`, `OrderLaws`, `GaussianFacts`, and `Duhamel`, differing by result as listed below); construction of the Euclidean Schrödinger semigroups and verification of these general analytic inputs are outside this formalization.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | All five conditional proofs check using Lean's three standard axioms and the stated analytic hypotheses | Passed |
| nanoda | An independent proof checker re-checked the exported proofs | Passed |
| Comparator | The three compared theorems match their stated Lean declarations | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_heat_kernels_compact_perturbations/
<!-- LIVE-LINKS-END -->

# The Fraas–Krejčiřík–Pinchover (2010) Heat Kernel Equivalence Conjecture Is False, Even for Equal Spectra

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_heat_kernels_compact_perturbations).

Theorem numbers as in version 1 of the paper.

This comparison covers Theorem 1.1, the existence form of Corollary 1.2 (the general witness implication is proved separately in `Heat/Corollary.lean`) and Theorem 1.3. Lemmas 2.1 and 2.2 remain proved in the library and included in the axiom audit.

## What the proofs establish

| Result | Lean theorem | Conclusion and inputs |
| --- | --- | --- |
| Theorem 1.1 | `Heat.simultaneous_separation` | For each positive rate tending to zero, a single smooth radial potential (values in [0, 1], all derivatives decaying at infinity, V ≠ 0) and one sequence of positive times tending to infinity work for every nonzero continuous compactly supported W with W ≥ 0 or W ≤ 0. The separation bound holds on each ball norm(x), norm(y) ≤ R with R > 0 for all sufficiently large n, with a threshold depending on W and R. Assumes `AnalysisFacts` in positive dimension. |
| Corollary 1.2 | `Heat.equal_spectra` | With the paper's rate (1 + t)^(-1/2), establishes existence of a witness (V, t) such that the spectra are the nonnegative half-line and the operators are subcritical for small multipliers. Every nonzero multiplier breaks equivalence for every smooth nonzero compactly supported perturbation of one sign. The larger-to-smaller ratio diverges along the fixed sequence for each pair of points. Doubling fails at every point, and there exists a smooth nonnegative nonzero compactly supported W such that V and V+W are both subcritical with equal spectra and their heat kernels are not equivalent. Assumes `AnalysisFacts` and `GreenFacts`. |
| Theorem 1.3 | `Heat.diagonal_oscillation` | In dimension n+1, a smooth potential between zero and one gives diagonal ratios at opposite first unit vectors with upper limit at least exp(2) and lower limit at most exp(−2). The potential decays in dimension one. Uses `AnalysisFacts` and `LineRegularity` on the line, `TensorLaw` (including for n = 0), and `GreenFacts` on the line and product. |
| Lemma 2.1 | `Heat.local_comparison` | For bounded continuous nonnegative potentials differing everywhere by at most 1 and agreeing on the open ball of radius ρ, with norm(x), norm(y) ≤ R < ρ and t > 0, the quantitative locality bound follows from `OrderLaws`, `GaussianFacts` and `Duhamel`. |
| Lemma 2.2 | `Heat.ground_and_gap` | For bounded continuous U ≤ V with U ≠ V, equal to the same constant c outside compact sets, and with the spectral bottom of U below c, U has a simple normalized positive ground state and globally uniform scaled heat kernel convergence. The strict spectral separation gives an exponential comparison on each fixed ball for all sufficiently large times, with a threshold depending on the ball. Assumes `AnalysisFacts`. |

## Assumptions and scope

[The definitions](Heat/Defs.lean) specify the inputs and conclusions. `AnalysisFacts` includes kernel order, symmetry, the semigroup and perturbation formulas, Gaussian bounds and moments, the Rayleigh principle, a scaled Dirichlet trial, the bound-state theorem below the essential spectrum and norm bounds from functional calculus. `GreenFacts` specifies positive continuous solutions of the inhomogeneous equation, a supersolution criterion and spectral facts at infinity for a parameter relation intended as −Δu = g. The [reading guide](WHAT_TO_READ.md) lists the sources and explains what is derived from each input.

The formalization works with real L² vectors and their representative functions. It proves the analytic deductions given the stated operator data. The argument for failure of doubling follows the idea of Section 3; the observation times are chosen to satisfy both the separation estimates and an additional diagonal decay condition. The supplementary rate estimates are in [Rates](Heat/Rates.lean) and [Factors](Heat/Factors.lean). For two operators with spectral bottom zero, `optimal_order` proves optimality of the separation order assuming `OrderLaws` and the logarithmic heat kernel asymptotic. The comparison with earlier examples, including [Li's construction](https://arxiv.org/abs/2611.39394), is historical background.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Python 3 and Bash. The toolchain file selects Lean 4.37.1. From this directory run

```bash
./scripts/check.sh
```

The script builds the library and solution, checks the axiom lists for the five theorems and compares the solution with the three selected statements. A successful run ends with `ALL CHECKS PASSED`.

[RegistryChallenge.lean](RegistryChallenge.lean) is a standalone copy of the definitions and statements. Each comparison target in that file has a deliberate `sorry` placeholder. The solution does not import it. The actual proofs are in [Heat](Heat/) and end in [Results.lean](Heat/Results.lean).

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See [LICENSE](../LICENSE).
