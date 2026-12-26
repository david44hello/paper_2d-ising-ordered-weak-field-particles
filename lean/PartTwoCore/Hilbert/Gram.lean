-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Modified from IsingCompleteness.Limit.EmbeddingIso to isolate the dimension-free part.
module

public import PartTwoCore.Hilbert.UltraCore
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace PartTwoCore
open scoped InnerProductSpace

section hilbert
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

omit [CompleteSpace X] in
/-- A total family and a family with the same Gram matrix are related by an isometry. -/
theorem exists_isometry {α : Type} (u : α → X) (v : α → Y) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (h : ∀ a b, ⟪v a, v b⟫_ℂ = ⟪u a, u b⟫_ℂ) : ∃ U : X →ₗᵢ[ℂ] Y, ∀ a, U (u a) = v a := by
  have hd : DenseRange (Finsupp.linearCombination ℂ u) := by
    rw [← Finsupp.range_linearCombination, ← Submodule.dense_iff_topologicalClosure_eq_top] at hu
    exact hu
  have hn : ∀ c : α →₀ ℂ, ‖Finsupp.linearCombination ℂ v c‖ = ‖Finsupp.linearCombination ℂ u c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  have hb : ∃ C : ℝ, ∀ c, ‖Finsupp.linearCombination ℂ v c‖ ≤ C * ‖Finsupp.linearCombination ℂ u c‖ := ⟨1, fun c => by rw [one_mul, hn c]⟩
  set U := (Finsupp.linearCombination ℂ v).extendOfNorm (Finsupp.linearCombination ℂ u) with hU
  have he : ∀ c, U (Finsupp.linearCombination ℂ u c) = Finsupp.linearCombination ℂ v c := fun c => LinearMap.extendOfNorm_eq hd hb c
  refine ⟨⟨U.toLinearMap, fun x => ?_⟩, fun a => ?_⟩
  · refine hd.induction_on (p := fun x => ‖U x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_
    rw [he, hn]
  · have := he (Finsupp.single a 1)
    simpa using this

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Polynomials of intertwined operators are intertwined. -/
theorem aeval_intertwine (E : X →L[ℂ] Y) (A : X →L[ℂ] X) (K : Y →L[ℂ] Y) (h : ∀ x, E (A x) = K (E x)) (p : Polynomial ℝ) (x : X) :
    E (Polynomial.aeval A p x) = Polynomial.aeval K p (E x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C c =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    change E (c • x) = c • E x
    rw [← Complex.coe_smul, ← Complex.coe_smul, _root_.map_smul]
  | add p q hp hq => simp only [_root_.map_add, _root_.add_apply, hp, hq]
  | monomial n c hn =>
    simp only [pow_succ, ← mul_assoc]
    simp only [map_mul (Polynomial.aeval _) (_ * _) Polynomial.X, Polynomial.aeval_X]
    change E (Polynomial.aeval A _ (A x)) = Polynomial.aeval K _ (K (E x))
    rw [hn, h]

/-- Continuous functions of intertwined self-adjoint operators are intertwined. -/
theorem cfc_intertwine (E : X →L[ℂ] Y) (A : X →L[ℂ] X) (K : Y →L[ℂ] Y) (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K) (h : ∀ x, E (A x) = K (E x))
    (g : ℝ → ℝ) (hg : Continuous g) (x : X) : E (cfc g A x) = cfc g K (E x) := by
  set C := max ‖A‖ ‖K‖ with hC
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
  set D := 2 * (‖E‖ * ‖x‖) + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-C) C g hg.continuousOn (ε / D) (by positivity)
  have hp' : ∀ t ∈ Set.Icc (-C) C, |p.eval t - g t| ≤ ε / D := fun t ht => (hp t ht).le
  have h1 := UltraCore.norm_cfc_sub_aeval_le A hA C (le_max_left _ _) g hg p (ε / D) (by positivity) hp'
  have h2 := UltraCore.norm_cfc_sub_aeval_le K hK C (le_max_right _ _) g hg p (ε / D) (by positivity) hp'
  have e : E (cfc g A x) - cfc g K (E x) = E ((cfc g A - Polynomial.aeval A p) x) - (cfc g K - Polynomial.aeval K p) (E x) := by
    rw [_root_.sub_apply, _root_.sub_apply, _root_.map_sub, aeval_intertwine E A K h p x]; abel
  rw [e, zero_add]
  have h3 : ‖E ((cfc g A - Polynomial.aeval A p) x)‖ ≤ ε / D * (‖E‖ * ‖x‖) := by
    calc _ ≤ ‖E‖ * ‖(cfc g A - Polynomial.aeval A p) x‖ := E.le_opNorm _
      _ ≤ ‖E‖ * (ε / D * ‖x‖) := by gcongr; exact ((cfc g A - Polynomial.aeval A p).le_opNorm x).trans (by gcongr)
      _ = _ := by ring
  have h4 : ‖(cfc g K - Polynomial.aeval K p) (E x)‖ ≤ ε / D * (‖E‖ * ‖x‖) := by
    refine ((cfc g K - Polynomial.aeval K p).le_opNorm _).trans ?_
    gcongr
    exact E.le_opNorm x
  refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans ?_)
  have : ε / D * (‖E‖ * ‖x‖) + ε / D * (‖E‖ * ‖x‖) = ε * ((D - 1) / D) := by rw [hD]; field_simp; ring
  rw [this]
  refine mul_le_of_le_one_right hε.le ?_
  rw [div_le_one hD0]; linarith

end hilbert

end PartTwoCore
