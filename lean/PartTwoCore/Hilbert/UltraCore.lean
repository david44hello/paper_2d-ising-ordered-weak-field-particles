-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified from IsingCompleteness.Hilbert.UltraCore for the model-independent library on Lean 4.37.1.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Lemmas on a single Hilbert space that the ultraproduct needs

The limit along an ultrafilter follows `HilbertUltraproduct.lean` of https://github.com/openai/math (Apache-2.0).
-/

@[expose] public section

namespace PartTwoCore.UltraCore
open scoped InnerProductSpace
open Filter

/-- A bounded sequence of numbers converges along an ultrafilter. Source: https://github.com/openai/math, `HilbertUltraproduct.lean`. -/
theorem tendsto_limUnder_of_bdd (ω : Ultrafilter ℕ) (f : ℕ → ℂ) (hf : ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C) :
    Tendsto f (ω : Filter ℕ) (nhds (limUnder (ω : Filter ℕ) f)) := by
  obtain ⟨C, hC⟩ := hf
  apply tendsto_nhds_limUnder
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds'
    (Ultrafilter.map f ω) (by
      change {i | f i ∈ Metric.closedBall 0 C} ∈ (ω : Filter ℕ)
      exact Filter.Eventually.of_forall (fun i => by simpa using hC i))
  exact ⟨x, hx⟩

/-- A telescoping sum with geometric increments. -/
theorem telescope {V : Type} [NormedAddCommGroup V] (zz : ℕ → V) (nn MM : ℕ) (hnM : nn ≤ MM)
    (h : ∀ m < MM, ‖zz (m + 1) - zz m‖ < 2 * (1 / 2 : ℝ) ^ m) :
    ‖zz MM - zz nn‖ ≤ 4 * (1 / 2 : ℝ) ^ nn - 4 * (1 / 2 : ℝ) ^ MM := by
  induction MM, hnM using Nat.le_induction with
  | base => simp
  | succ MM hnM ih =>
    have h1 := ih fun m hm => h m (hm.trans (Nat.lt_succ_self _))
    have h2 := h MM (Nat.lt_succ_self _)
    have h3 : ‖zz (MM + 1) - zz nn‖ ≤ ‖zz (MM + 1) - zz MM‖ + ‖zz MM - zz nn‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [pow_succ]
    linarith

/-- A subspace of dimension at most `N` has a frame of `N` vectors of norm at most one. -/
theorem exists_frame {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : Submodule ℂ F) (hS : Module.Finite ℂ S)
    (N : ℕ) (hN : Module.finrank ℂ S ≤ N) :
    ∃ e : Fin N → F, (∀ j, ‖e j‖ ≤ 1) ∧ ∀ y ∈ S, ∑ j, ⟪e j, y⟫_ℂ • e j = y := by
  classical
  let bb := stdOrthonormalBasis ℂ S
  let ee : Fin N → F := fun j => if h : j.1 < Module.finrank ℂ S then (bb ⟨j.1, h⟩ : F) else 0
  have he : ∀ i : Fin (Module.finrank ℂ S), ee (Fin.castLE hN i) = (bb i : F) := fun i => by simp [ee]
  refine ⟨ee, fun j => ?_, fun y hy => ?_⟩
  · by_cases h : j.1 < Module.finrank ℂ S
    · have h1 : ‖bb ⟨j.1, h⟩‖ = 1 := bb.orthonormal.1 _
      simp only [ee, h, dite_true]
      exact le_of_eq h1
    · simp [ee, h]
  · have h1 := congrArg Subtype.val (bb.sum_repr' ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h1
    refine Eq.trans ?_ h1
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective hN) _ _ (fun j hj => ?_) fun i => ?_).symm
    · have h2 : ¬ j.1 < Module.finrank ℂ S := fun h => hj ⟨⟨j.1, h⟩, by ext; simp⟩
      simp [ee, h2]
    · rw [he]

/-- The spectrum of an operator lies in the interval given by its norm. -/
theorem spectrum_mem_Icc {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (C : ℝ)
    (hC : ‖T‖ ≤ C) (x : ℝ) (hx : x ∈ spectrum ℝ T) : x ∈ Set.Icc (-C) C := by
  exact abs_le.1 ((spectrum.norm_le_norm_of_mem hx).trans hC)

/-- A function that is close to a polynomial on the spectrum gives a close operator. -/
theorem norm_cfc_sub_aeval_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (C : ℝ) (hC : ‖T‖ ≤ C) (f : ℝ → ℝ) (hf : Continuous f) (p : Polynomial ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x ∈ Set.Icc (-C) C, |p.eval x - f x| ≤ ε) : ‖cfc f T - Polynomial.aeval T p‖ ≤ ε := by
  rw [← cfc_polynomial p T hT, ← cfc_sub f p.eval T hf.continuousOn p.continuous.continuousOn]
  refine norm_cfc_le hε fun x hx => ?_
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact h x (spectrum_mem_Icc T C hC x hx)

/-- The functional calculus of a continuous function is bounded on bounded sets of operators. -/
theorem exists_norm_cfc_le (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) : ∃ D : ℝ, ∀ (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H), ‖T‖ ≤ C → ‖cfc f T‖ ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max D 0, fun H _ _ _ T hT => norm_cfc_le (le_max_right _ _) fun x hx => ?_⟩
  exact (hD x (spectrum_mem_Icc T C hT x hx)).trans (le_max_left _ _)

/-- An operator with values in a finite-dimensional subspace is compact. -/
theorem compact_of_mem {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (S : Submodule ℂ Y) [FiniteDimensional ℂ S] (h : ∀ v, T v ∈ S) : IsCompactOperator T := by
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  have h1 : IsCompactOperator (T.codRestrict S h) :=
    isCompactOperator_of_locallyCompactSpace_dom (T.codRestrict S h)
  exact h1.clm_comp S.subtypeL

end PartTwoCore.UltraCore
