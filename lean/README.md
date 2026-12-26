<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda independently checked the proofs. Comparator checked Theorems 1.1 and 4.1 against their Lean statements.**

All main theorems of the paper are proved given the cited inputs below, with no custom Lean axioms. The matrix element in Theorem 1.1(i) is proved for every Hilbert realization with a unit vacuum, orthogonal energy–momentum projections annihilating the vacuum away from the origin, and the stated joint law of the centered field. Identifying the physical field as such a realization is outside the formalization.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent proof checker accepted the same proofs. | Passed |
| Comparator | The proofs of Theorems 1.1 and 4.1 match the declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-ising-ordered-weak-field-particles/
<!-- LIVE-LINKS-END -->

# Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles).

Fix an interval (a,b) with 8 ≤ a < b ≤ 16. Under the cited hypotheses there are positive constants c, c′ and u₀, all of which may depend on the interval. For every magnetic field 0 < u ≤ u₀, at least c log(1/u) distinct masses in (a,b) couple to the field. The interval also contains at least c′/u particles counted with multiplicity, including any that do not couple to the field. For each fixed n ≥ 1 and ε > 0, the nth smallest particle mass, counted with multiplicity, is at most 8 + (λₙ + ε)u^(2/3) for sufficiently small positive u. Here λₙ is the nth scaled Airy level.

## Results and assumptions

The [proof guide](WHAT_TO_READ.md) lists the inputs, the passages of the cited works and the alternate proofs. The [claim map](CLAIM_MAP.tsv) gives a declaration for each result. The [statement file](IsingWeakFieldParticles/Paper/Statements.lean) contains all 17 numbered results. Three have no literature hypotheses. The remaining fourteen take one of the following nested structures from [the definitions](IsingWeakFieldParticles/Defs/Basic.lean).

| Numbered results | Assumptions in the theorem type |
|---|---|
| Lemmas 2.4, 2.5 and 3.1 | No external results assumed. |
| Proposition 2.1 and Lemma 2.3 | `PublishedZeroFieldInputs` gives clustering of the zero-field plus state along the diagonal, the diagonal form-factor expansion, short-distance bounds, the coupling asymptotic and near-critical spin limit for every real mass parameter, continuity at −2, and Bernstein's theorem. |
| Corollaries 1.2 and 3.2, Proposition 2.2, Lemmas 3.3 and 3.4, Theorem 3.5 | `PublishedBreakupInputs` adds positive-field moments and scaling limits for nonnegative smooth compactly supported tests separated by a positive time interval, spectral and joint field representations, and the particle and isolation theorem below twice the gap. Lemma 3.4 also takes a measure ρ₀ that vanishes below 8 and represents G₀. Proposition 2.1 supplies such a measure. |
| Theorems 1.1 and 4.1, Proposition 4.2 and Lemmas 4.3, 4.4 and 4.5 | `PublishedTrialInputs` adds the disordered scaling theory, its identification at mass parameter 2, continuity there, the pair asymptotic and an exponential bound on the lattice pair multiplied by R^(1/4), uniform for large R at scaled distances of at least one at coupling β_c − 1/R, disorder duality and correlation inequalities, row reconstruction and localization, and the Airy variational principle. |

The three structures are theorem parameters. Proofs of the cited external inputs are not formalized in Lean here. Their names refer to publicly available inputs, including the earlier preprints on reconstruction and particle spectra. The library proves the deductions from these inputs. It does not construct a joint realization of all the input structures. No external computer check is assumed. The Witte–Forrester series is an input. The library proves the diagonal coefficient bounds from it. It omits the paper's contour calculation and uses reflection and Ginibre's inequality in place of the transfer-operator proof for separated side lines. The other inputs include zero-field duality, the joint spectral law of the centered field, identification of the disordered limit and the smooth trial-space form of Rayleigh–Ritz. In the proof of Theorem 1.1(i), the paper derives the mass law (3.1) from the joint representation. Lean takes the joint law as input and proves the projection bound it needs. In Corollary 3.2 the pointwise bound is stated for positive field. The zero-field case in the paper compares the same covariance with itself.

**Field overlap.** A single Hilbert space models the mass fibers for all positive fields. The multiplicity of a mass is the dimension of its fiber eigenspace. The library does not construct the Poincaré representation. For every positive field u and each atom of ρᵤ in (8,16], Theorem 1.1 gives a smooth compactly supported test at positive times whose wave has positive projected weight after integration over momentum. The [matrix element statement](IsingWeakFieldParticles/Defs/FieldOverlap.lean) applies to every Hilbert realization (`K : Type`) with a unit vacuum, orthogonal joint projections that annihilate the vacuum away from the origin, and the specified joint law for the centered field. For the same test, Lean proves that some vector of that mass is orthogonal to the vacuum and has nonzero inner product with the field applied to the vacuum. The theorem quantifies over these realizations. The identification of the physical Ising field as one such realization belongs to the cited theory and is not proved in this library.

## Registry selection

The [standalone statements](RegistryChallenge.lean) cover all five parts of Theorem 1.1 and both parts of Theorem 4.1. For each fixed n ≥ 1 and ε > 0, Theorem 4.1 gives a direct count below the Airy threshold for sufficiently small positive u. The other fifteen numbered results remain in the library. Under `PublishedBreakupInputs` alone, Corollary 1.2 gives more than N distinct atoms in (8,16) for each fixed natural N and sufficiently small positive u. All lie below the two-particle threshold 2m(u). Theorem 3.5 gives the logarithmic atom count under the same inputs. Only the comparison file leaves the two proof bodies open. [RegistrySolution](RegistrySolution.lean) imports the proofs.

## Verification

Use Lean 4 and Lake with the version in `lean-toolchain`. Run this from the directory containing this file.

```sh
bash scripts/check.sh
```

The command builds the library and prints the types and axiom dependencies of the 17 numbered results. A successful run reports only Lean's three standard axioms in the dependency lists. The hypotheses in the theorem types remain explicit. The script also checks the file hashes and runs Comparator on the two selected theorems.

Copyright © 2026–now Dave Goel. Licensed under the [Apache License 2.0](../LICENSE).
