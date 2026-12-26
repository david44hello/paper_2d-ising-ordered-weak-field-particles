#!/usr/bin/env bash
# Check the library and the declarations in Paper/Statements.lean.
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
lake build IsingWeakFieldParticles RegistrySolution RegistryChallenge
lake env lean PrintAxioms.lean
lake comparator
