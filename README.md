# Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit

This repository contains Lean 4 proofs for [the paper by Dave Goel](https://doi.org/10.5281/zenodo.25630119). In the ordered planar Ising scaling limit, the number of stable particles strictly between two distinct fixed values a < b in [8,16] grows without bound as a positive magnetic field tends to zero. The library proves quantitative lower bounds and the leading Airy upper bounds, given named inputs from the literature.

The [Lean folder](lean/README.md) contains the statements, proofs, hypotheses, comparison files and verification instructions. From the repository root run

```sh
bash lean/scripts/check.sh
```

Copyright © 2026–now Dave Goel. Released under the [Apache License 2.0](LICENSE).
