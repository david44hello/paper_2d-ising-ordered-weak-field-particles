-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
-- Finite definitions adapted from CriticalGlauber.
public import Mathlib
@[expose] public section
namespace LatticeGibbs
/-- The value `±1` of a Boolean spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

section Finite

variable {V : Type*} [Fintype V]

/-- The exponent of the Gibbs weight.  For a symmetric `J` with zero diagonal, half of the
double sum over ordered pairs counts every unordered pair of vertices once. -/
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / ((2:ℕ):ℝ)) * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + ∑ u, g u * spin (σ u)

/-- The unnormalized Gibbs weight of a configuration. -/
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (interaction J g σ)

variable [DecidableEq V]

/-- The partition function. -/
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J g σ

omit [DecidableEq V] in
theorem weight_pos (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : 0 < weight J g σ :=
  Real.exp_pos _

theorem partitionFn_pos (J : V → V → ℝ) (g : V → ℝ) : 0 < partitionFn J g :=
  Finset.sum_pos (fun σ _ => weight_pos J g σ) Finset.univ_nonempty

/-- The Gibbs expectation of an observable. -/
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g

noncomputable def spinMean (J : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x))

noncomputable def spinCov (J : V → V → ℝ) (g : V → ℝ) (x y : V) : ℝ :=
  gibbsMean J g (fun σ => spin (σ x) * spin (σ y)) - spinMean J g x * spinMean J g y
end Finite
end LatticeGibbs
