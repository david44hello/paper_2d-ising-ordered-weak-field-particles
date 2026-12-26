-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import PartTwoCore.Spectral.Decay
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Dense spectral tests and shifted grids
A spectral bound on one vector need not determine the spectral bottom.
A domination argument on a total family suffices, with a separate constant per test.
-/

@[expose] public section
namespace PartTwoCore.Spectral
open MeasureTheory Filter
open scoped Topology

/-- Adding the two FKG inequalities with swapped signs cancels the cross terms. -/
theorem fkg_cancel {LL LF FL FF : ℝ}
    (hp : 0 ≤ LL - LF + FL - FF) (hm : 0 ≤ LL + LF - FL - FF) : FF ≤ LL := by
  linarith

/-- Decay on a total family forces the low-energy projection to vanish.
Totality is in the excited sector H. -/
theorem dense_gap {α H ι : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : α → H) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (σ : α → Measure ℝ) [∀ a, IsFiniteMeasure (σ a)]
    (hs : ∀ a, ∀ᵐ E ∂σ a, 0 ≤ E)
    {ν : ℝ} (A : H →L[ℂ] H) (ha : ∀ a, σ a (Set.Iio ν) = ENNReal.ofReal (‖A (u a)‖ ^ 2))
    {l : Filter ι} [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop)
    (hd : ∀ a, ∃ C : ℝ, ∀ᶠ i in l, heat (σ a) (t i) ≤ C * Real.exp (-ν * t i)) :
    A = 0 := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hu) ?_
  rintro _ ⟨a,rfl⟩
  obtain ⟨C,hC⟩ := hd a
  have h := spectral_gap (hs a) ht hC
  rw [ha] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h) (sq_nonneg _)))

/-- A bound at grid time nT on the OS heat form at time nT − 1 suffices.
The constants in domination need not be uniform over the tests. -/
theorem shifted_grid_gap {α H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (u : α → H) (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (σ : α → Measure ℝ) [∀ a, IsFiniteMeasure (σ a)]
    (hs : ∀ a, ∀ᵐ E ∂σ a, 0 ≤ E)
    {ν C T m : ℝ} (A : H →L[ℂ] H) (ha : ∀ a, σ a (Set.Iio ν) = ENNReal.ofReal (‖A (u a)‖ ^ 2))
    (hbottom : m < ν → A ≠ 0) (hT : 0 < T) (cov : ℝ → ℝ)
    (hgrid : ∀ᶠ n : ℕ in atTop, cov (n * T - 1) ≤ C * Real.exp (-ν * (n * T)))
    (hdom : ∀ a, ∃ D ≥ 0, ∀ s ≥ 0, heat (σ a) s ≤ D * cov s) : ν ≤ m := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * T - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hT).eventually
      (eventually_ge_atTop (b + 1))] with n hn
    exact le_sub_iff_add_le.mpr hn
  by_contra! h
  apply hbottom h
  apply dense_gap u hu σ hs A ha ht
  intro a
  obtain ⟨D,hD,h⟩ := hdom a
  refine ⟨D * C * Real.exp (-ν), ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 0), hgrid] with n hn hg
  refine ((h _ hn).trans (mul_le_mul_of_nonneg_left hg hD)).trans_eq ?_
  rw [mul_assoc (D * C), ← Real.exp_add, show -ν + -ν * ((n:ℝ) * T - 1) = -ν * (n * T) by ring,
    mul_assoc]

end PartTwoCore.Spectral
