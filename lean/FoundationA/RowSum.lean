-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Transfer

@[expose] public section

namespace TransferGap

open Finset
open scoped InnerProductSpace

theorem rowAvg_eq_double_sum (C : ℕ → ℤ → ℝ) {L : ℕ} (hL : 0 < L) (n : ℕ) :
    RowAvg C L n =
      (L : ℝ)⁻¹ * ∑ i ∈ range L, ∑ j ∈ range L, C n ((j : ℤ) - i) := by
  let P := range L ×ˢ range L
  let d : ℕ × ℕ → ℤ := fun p => (p.2 : ℤ) - p.1
  have hcard (y : ℤ) :
      (P.filter fun p => d p = y).card = L - y.natAbs := by
    symm
    rw [← card_range (L - y.natAbs)]
    refine card_bij (fun k _ => (k + (-y).toNat, k + y.toNat)) ?_ ?_ ?_
    · intro k hk
      rw [mem_range] at hk
      simp only [P, d, mem_filter, mem_product, mem_range]
      omega
    · intro a _ b _ hab
      exact Nat.add_right_cancel (Prod.mk.inj hab).1
    · rintro ⟨i, j⟩ hij
      simp only [P, d, mem_filter, mem_product, mem_range] at hij
      refine ⟨min i j, mem_range.mpr (by omega), ?_⟩
      rw [Prod.mk.injEq]
      omega
  have hmem (p : ℕ × ℕ) (hp : p ∈ P) :
      d p ∈ Ioo (-(L : ℤ)) (L : ℤ) := by
    simp only [P, mem_product, mem_range] at hp
    rw [mem_Ioo]
    dsimp [d]
    omega
  have hL' : (L : ℝ) ≠ 0 := by positivity
  calc
    RowAvg C L n =
        (L : ℝ)⁻¹ * ∑ y ∈ Ioo (-(L : ℤ)) (L : ℤ),
          ∑ p ∈ P with d p = y, C n y := by
      rw [RowAvg, mul_sum]
      refine sum_congr rfl ?_
      intro y hy
      have hyL : y.natAbs ≤ L := by
        rw [mem_Ioo] at hy
        omega
      rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hyL]
      rw [← mul_assoc, mul_sub, inv_mul_cancel₀ hL', div_eq_mul_inv,
        mul_comm (y.natAbs : ℝ)]
    _ = (L : ℝ)⁻¹ * ∑ p ∈ P, C n (d p) := by
      simp only [sum_filter]
      rw [sum_comm]
      apply congrArg ((L : ℝ)⁻¹ * ·)
      refine sum_congr rfl ?_
      intro p hp
      rw [sum_eq_single_of_mem (d p) (hmem p hp)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
    _ = _ := by
      simp only [P, sum_product, d]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rowAvg_eq_inner {C : ℕ → ℤ → ℝ} (v : ℕ → H) (T : H →L[ℝ] H)
    (h : ∀ n i j : ℕ, ⟪v i, (T ^ n) (v j)⟫_ℝ = C n ((j : ℤ) - i))
    {L : ℕ} (hL : 0 < L) (n : ℕ) :
    RowAvg C L n =
      (L : ℝ)⁻¹ * ⟪∑ i ∈ range L, v i, (T ^ n) (∑ i ∈ range L, v i)⟫_ℝ := by
  rw [rowAvg_eq_double_sum C hL n, map_sum, sum_inner]
  simp only [inner_sum, h]

/-- Complete monotonicity of the triangularly weighted row sum, including lag zero. -/
theorem row_transfer_cm {C : ℕ → ℤ → ℝ} {T : H →L[ℝ] H} (hT : PositiveContraction T)
    (v : ℕ → H) (h : ∀ n i j : ℕ, ⟪v i, (T ^ n) (v j)⟫_ℝ = C n ((j : ℤ) - i))
    {L : ℕ} (hL : 0 < L) : CM (RowAvg C L) := by
  have heq : RowAvg C L = fun n => (L : ℝ)⁻¹ * correlation T (∑ i ∈ range L, v i) n :=
    funext (rowAvg_eq_inner v T h hL)
  rw [heq]
  exact (hT.cm _).const_mul (by positivity)

/-- For a finite strip only the pairings inside the averaging window are needed. -/
theorem row_transfer_cm_on {C : ℕ → ℤ → ℝ} {T : H →L[ℝ] H} (hT : PositiveContraction T)
    (v : ℕ → H) {L : ℕ} (hL : 0 < L) (h : ∀ n i j : ℕ, i < L → j < L →
      ⟪v i, (T ^ n) (v j)⟫_ℝ = C n ((j : ℤ) - i)) : CM (RowAvg C L) := by
  have heq : RowAvg C L = fun n => (L : ℝ)⁻¹ * correlation T (∑ i ∈ range L, v i) n := by
    funext n
    rw [rowAvg_eq_double_sum C hL n, correlation, map_sum, sum_inner]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    exact sum_congr rfl fun j hj => (h n i j (mem_range.mp hi) (mem_range.mp hj)).symm
  rw [heq]
  exact (hT.cm _).const_mul (by positivity)

end TransferGap
