-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Positivity

/-! # One momentum for a finite family of trial forms -/
@[expose] public section
noncomputable section

namespace PartTwoCore.Trial
open Filter MeasureTheory
open scoped InnerProductSpace Topology ComplexConjugate

variable {ι τ P : Type} {F : Type*} [Fintype ι] [Finite τ]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Reassemble the quadratic form from matrix elements, with the first slot antilinear. -/
def form (G : ι → ι → ℂ) (c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j * G i j

theorem form_eq (v : ι → F) (A : F →L[ℂ] F) (c : ι → ℂ) :
    ⟪∑ i, c i • v i, A (∑ i, c i • v i)⟫_ℂ =
      form (fun i j => ⟪v i, A (v j)⟫_ℂ) c := by
  simp only [form, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Uniform control for all coefficients, with no division by the dimension. -/
theorem form_error {G G' : ι → ι → ℂ} {ε : ℝ} (h : ∀ i j, ‖G i j - G' i j‖ ≤ ε)
    (c : ι → ℂ) : ‖form G c - form G' c‖ ≤ ε * (∑ i, ‖c i‖) ^ 2 := by
  simp only [form, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, ‖conj (c i) * c j * (G i j - G' i j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * ε := by
      simp only [norm_mul, Complex.norm_conj]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h i j) (by positivity)
    _ = _ := by
      rw [sq, mul_comm ε]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

variable [TopologicalSpace P] [MeasurableSpace P] {μ : Measure P} [μ.IsOpenPosMeasure]

/-- Intersect finitely many full-measure conditions before choosing p.
The same p works for all complex trial coefficients, including when the family is empty. -/
theorem common_momentum {p₀ : P} {D : Set P} (hd : D ∈ 𝓝 p₀)
    (v : P → ι → F) (A : τ → P → F →L[ℂ] F) (G : τ → ι → ι → P → ℂ)
    (hc : ∀ t i j, ContinuousAt (G t i j) p₀)
    (ha : ∀ t i j, ∀ᵐ p ∂μ, ⟪v p i, A t p (v p j)⟫_ℂ = G t i j p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ D, ∀ t (c : ι → ℂ),
      ‖⟪∑ i, c i • v p i, A t p (∑ i, c i • v p i)⟫_ℂ - form (fun i j => G t i j p₀) c‖ ≤
        ε * (∑ i, ‖c i‖) ^ 2 := by
  have near : ∀ᶠ p in 𝓝 p₀, ∀ t i j, ‖G t i j p - G t i j p₀‖ < ε := by
    refine eventually_all.2 fun t => eventually_all.2 fun i => eventually_all.2 fun j => ?_
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (hc t i j).eventually (Metric.ball_mem_nhds (G t i j p₀) hε)
  have good : ∀ᵐ p ∂μ, ∀ t i j, ⟪v p i, A t p (v p j)⟫_ℂ = G t i j p :=
    eventually_all.2 fun t => eventually_all.2 fun i => eventually_all.2 fun j => ha t i j
  obtain ⟨p,⟨hD,hnear⟩,hp⟩ := (mem_closure_iff_nhds.mp ((μ.dense_of_ae good) p₀))
    _ (inter_mem hd near)
  refine ⟨p, hD, fun t c => ?_⟩
  rw [form_eq]
  apply form_error
  intro i j
  rw [hp t i j]
  exact (hnear t i j).le

end PartTwoCore.Trial
end
