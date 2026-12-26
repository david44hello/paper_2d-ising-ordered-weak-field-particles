-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import PartTwoCore.Hilbert.Ultra
public import PartTwoCore.Rows.ClustersMeas
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Row systems and limit data
A region can be in one row or in the disjoint union of finitely many copies.
The choice of position and configuration types allows real and discrete fields.
-/

@[expose] public section
noncomputable section

namespace PartTwoCore
open MeasureTheory Filter
open scoped InnerProductSpace

/-- At one scale, a probability law and the sigma-algebras of observations in regions. -/
structure LatticeLaw (X Ω : Type) [m : MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  obs : Set X → MeasurableSpace Ω
  obs_empty : obs ∅ = ⊥
  sub : ∀ A, obs A ≤ m
  mono : Monotone obs
  union : ∀ A B, obs (A ∪ B) = obs A ⊔ obs B

attribute [instance] LatticeLaw.prob

namespace LatticeLaw
variable {X Ω : Type} [ambient : MeasurableSpace Ω] (S : LatticeLaw X Ω)

abbrev H := Lp ℂ 2 S.μ

/-- Projection onto the functions observable in A. -/
def E (A : Set X) : S.H →L[ℂ] S.H := Clus.EE (S.obs A) (S.sub A) S.μ

/-- Conditional independence up to a factor for observations in U and the part of
X₀ outside B, given the part inside B. U may be a time translate of the source. -/
def H2 (U : MeasurableSpace Ω) (X₀ B : Set X) (δ : ℝ) : Prop :=
  letI : MeasurableSpace Ω := ambient
  Clus.Mix S.μ U (S.obs (X₀ \ B)) (S.obs (X₀ ∩ B)) (Real.exp δ)

/-- The time shift is taken on the ambient path space and compressed to the row. -/
def heat (shift : S.H →L[ℂ] S.H) : S.H →L[ℂ] S.H :=
  (S.E Set.univ).comp (shift.comp (S.E Set.univ))

end LatticeLaw

/-- Uniform finite-dimensional approximation of a sequence of operators along ω.
The rank bound can depend on the accuracy but is uniform in the scale. -/
def HasFiniteReadings {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)]
    [∀ k, InnerProductSpace ℂ (F k)] (ω : Ultrafilter ℕ) (A : ∀ k, E k →L[ℂ] F k) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ᶠ k in (ω : Filter ℕ), ∃ B : E k →L[ℂ] F k, ‖A k - B‖ ≤ ε ∧
    Module.Finite ℂ (LinearMap.range B.toLinearMap) ∧ Module.finrank ℂ (LinearMap.range B.toLinearMap) ≤ N

/-- Positive-time tests, their continuum vectors and their row representatives.
Only convergence of scalar products on tests is needed for the embedding.
Any application must justify this convergence from the model's reflected expectations. -/
structure OSData (Test H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] where
  vec : Test → H
  row : Test → ∀ k, E k
  total : (Submodule.span ℂ (Set.range vec)).topologicalClosure = ⊤
  gram : ∀ a b, Tendsto (fun k => ⟪row a k, row b k⟫_ℂ) atTop (nhds ⟪vec a, vec b⟫_ℂ)

namespace Clus

/-- Two laws agree on a sub-sigma-algebra up to a factor exp δ.
Adapted from IsingCompleteness.Rows.ClustersDensity. -/
def CloseOn {Ω : Type*} (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (P Q : Measure Ω) (δ : ℝ) : Prop :=
  ∀ s, MeasurableSet[m] s → P s ≤ ENNReal.ofReal (Real.exp δ) * Q s ∧ Q s ≤ ENNReal.ofReal (Real.exp δ) * P s

/-- A raw product map reads from the independent law P into the physical law Q.
The input region is encoded by m, and π selects the copies on the physical space.
The quantitative estimates refer to this projection, even for nonlocal f and g. -/
structure Reading {Ω Ψ : Type*} [m0 : MeasurableSpace Ω] [MeasurableSpace Ψ]
    (P : Measure Ω) (Q : Measure Ψ) (π : Ψ → Ω)
    (m : MeasurableSpace Ω) (hm : m ≤ m0) (δ : ℝ) (J : Lp ℂ 2 P →L[ℂ] Lp ℂ 2 Q) : Prop where
  fix : ∀ f, J (EE m hm P f) = J f
  ae : ∀ (f : Lp ℂ 2 P) (g : Ω → ℂ), StronglyMeasurable[m] g → f =ᵐ[P] g → J f =ᵐ[Q] fun σ => g (π σ)
  norm : ∀ f, ‖J f‖ ≤ Real.exp (δ / 2) * ‖f‖
  inner : ∀ f g, ‖⟪J f, J g⟫_ℂ - ⟪EE m hm P f, EE m hm P g⟫_ℂ‖ ≤
    4 * (Real.exp δ - 1) * (‖f‖ * ‖g‖)

end Clus
end PartTwoCore
end
