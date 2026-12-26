# Comparing the 17 numbered statements

[Challenge.lean](Challenge.lean) imports the definitions. Its theorem bodies are intentionally open. The library proves the same declarations in [Paper/Statements.lean](../lean/IsingWeakFieldParticles/Paper/Statements.lean). [comparator.json](comparator.json) lists all 17 names and the three permitted logical axioms.

## Run the comparison

Install the toolchain in [lean-toolchain](../lean/lean-toolchain). From the repository root, create an isolated project containing the library and challenge. Use a new directory on a filesystem with space for Mathlib.

```sh
stage=$(mktemp -d)
cp -R lean/. "$stage/"
cp comparator/{Challenge.lean,comparator.json,lakefile.toml} "$stage/"
cd "$stage"
lake build IsingWeakFieldParticles Challenge
lake comparator
```

Comparator checks agreement with the Lean statements and validates the submitted proofs. The hypotheses remain part of the statements. Comparing these statements with the paper is a separate reading task.
