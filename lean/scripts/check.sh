#!/usr/bin/env bash
# Check the library and the declarations in Paper/Statements.lean.
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build IsingWeakFieldParticles
lake env lean PrintAxioms.lean
