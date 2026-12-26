# Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/XMKRR.NCGDH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25656829  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25630119

## Abstract

In 1978 McCoy and Wu predicted what a weak magnetic field does to the ordered phase of the planar Ising model near its critical temperature. Without a field the two-point function has a cut in momentum space starting at twice the zero-field interface mass κ. By perturbation theory they predicted that in a weak field the cut breaks up into a sequence of isolated poles corresponding to stable particles, and computed leading approximations for their positions and residues. We prove the qualitative spectral breakup and quantitative particle-counting and mass bounds for the scaling limit. For every nonzero magnetic perturbation u, the smallest mass m(u) is strictly larger than μ = 2κ, and the mass spectral measure below 2μ is purely atomic with finitely many isolated atoms, each belonging to at least one stable particle created by the field. As u → 0, every fixed open subinterval of (μ, 2μ) contains at least c log(1/u) distinct atoms of the spectral measure and at least c/u stable particles counted with multiplicity, giving a lower bound of the expected order. Moreover, for every n the nth smallest particle mass mₙ(u) is bounded above by the nth level in the Airy formula of McCoy and Wu to leading order in u^(2/3). Matching lower bounds for the masses, the individual residues, and the dynamical identification of the particles as bound pairs of walls remain open. The proofs are short. They combine inequalities of Griffiths, Ginibre, Lebowitz, Newman, and Griffiths, Hurst and Sherman with the known theory without a field, Kramers–Wannier duality, and a theorem that all states of the theory in a field consist of particles.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32; two-theorem fixed snapshot at [`v1.01`](https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/tree/v1.01/lean)). All 17 numbered results of the paper — including Theorems 1.1 and 4.1 and Corollaries 1.2 and 3.2 — are proved in Lean 4 using only Lean's three standard axioms, with zero `sorry` and no custom axioms. Three lemmas (Lemmas 2.4, 2.5, and 3.1) assume no external results; the remaining fourteen take three nested structures of cited published, textbook, and preprint inputs (`PublishedZeroFieldInputs`, `PublishedBreakupInputs`, `PublishedTrialInputs`, including the earlier preprints on reconstruction and particle spectra) passed as theorem parameters, whose proofs are not formalized in Lean here. No step of this paper's own proofs and no external computer check is assumed. The matrix element in Theorem 1.1(i) is proved for every Hilbert realization with a unit vacuum, orthogonal energy–momentum projections annihilating the vacuum away from the origin, and the stated joint law of the centered field; identifying the physical field as such a realization is outside the formalization. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-ising-ordered-weak-field-particles/

## Contents

- `paper/ising_2d_ordered_weak_field_particles_v2.pdf`: the paper (v2, 18 pages).
- `paper/ising_2d_ordered_weak_field_particles_v2.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 13:20:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-ising-ordered-weak-field-particles/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 13:52:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981692** (`2026-12-26 13:55:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
