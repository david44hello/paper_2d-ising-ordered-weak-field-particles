-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import FoundationA.Defs
public import FoundationA.State

@[expose] public section

open Filter Topology

namespace LatticeGibbs

variable {S : Type*}

private theorem monotone_spin_sum_add_sub {A : Finset S} {F : (S → Bool) → ℝ}
    {M : ℝ} (hF : ∀ σ τ : S → Bool, (∀ x ∈ A, σ x = τ x) → F σ = F τ)
    (hM : ∀ σ, |F σ| ≤ M) :
    Monotone (M • (∑ x ∈ A, coord x) + F) ∧
    Monotone (M • (∑ x ∈ A, coord x) - F) := by
  let U := M • (∑ x ∈ A, coord x)
  have hdiff (σ τ : S → Bool) (hστ : σ ≤ τ) :
      |F τ - F σ| ≤ U τ - U σ := by
    simp only [U, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [← mul_sub]
    by_cases ha : ∀ x ∈ A, σ x = τ x
    · have he : (∑ x ∈ A, coord x σ) = ∑ x ∈ A, coord x τ :=
        Finset.sum_congr rfl fun x hx => congrArg spin (ha x hx)
      simp [he, hF σ τ ha]
    push Not at ha
    obtain ⟨x, hx, hne⟩ := ha
    have hstep : coord x τ - coord x σ = 2 := by
      have step (a b : Bool) : a ≤ b → a ≠ b → spin b - spin a = 2 := by
        cases a <;> cases b <;> norm_num [spin]
      exact step _ _ (hστ x) hne
    have hsum := Finset.single_le_sum (f := fun y => coord y τ - coord y σ)
      (fun y _ => sub_nonneg.mpr (coord_mono y hστ)) hx
    rw [hstep, Finset.sum_sub_distrib] at hsum
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM σ)
    calc
      |F τ - F σ| ≤ |F τ| + |F σ| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM τ) (hM σ)
      _ = M * 2 := (mul_two M).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hM0
  constructor
  · intro σ τ hστ
    change U σ + F σ ≤ U τ + F τ
    linarith only [(abs_le.mp (hdiff σ τ hστ)).1]
  · intro σ τ hστ
    change U σ - F σ ≤ U τ - F τ
    linarith only [(abs_le.mp (hdiff σ τ hστ)).2]

noncomputable def covarianceForm {Ω : Type*} (E : (Ω → ℝ) →ₗ[ℝ] ℝ) :
    (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ := by
  have hc (F G : Ω → ℝ) : cov E F G = E (F * G) - E F * E G := rfl
  refine LinearMap.mk₂ ℝ (cov E) ?_ ?_ ?_ ?_
  · intro F G H
    simp only [hc, add_mul, map_add]
    ring
  · intro c F G
    simp only [hc, smul_mul_assoc, map_smul, smul_eq_mul]
    ring
  · intro F G H
    simp only [hc, mul_add, map_add]
    ring
  · intro c F G
    simp only [hc, mul_smul_comm, map_smul, smul_eq_mul]
    ring

variable [DecidableEq S] {J : S → S → ℝ} {h : S → ℝ}

theorem local_mixing (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {A B : Finset S} {F G : (S → Bool) → ℝ} {M N : ℝ}
    (hF : ∀ σ τ : S → Bool, (∀ x ∈ A, σ x = τ x) → F σ = F τ)
    (hG : ∀ σ τ : S → Bool, (∀ y ∈ B, σ y = τ y) → G σ = G τ)
    (hM : ∀ σ, |F σ| ≤ M) (hN : ∀ σ, |G σ| ≤ N) :
    |cov (state J b h) F G| ≤
      M * N * ∑ x ∈ A, ∑ y ∈ B, cov (state J b h) (coord x) (coord y) := by
  have hc := hJ.localConvergence hh b
  have hFl : Local F := ⟨A, hF⟩
  have hGl : Local G := ⟨B, hG⟩
  have hsum : Tendsto
      (fun Λ => ∑ x ∈ A, ∑ y ∈ B, cov (boxMean J b h Λ) (coord x) (coord y))
      atTop (𝓝 (∑ x ∈ A, ∑ y ∈ B, cov (state J b h) (coord x) (coord y))) := by
    refine tendsto_finsetSum A fun x _ => ?_
    exact tendsto_finsetSum B fun y _ => hc.cov_limit (coord_local x) (coord_local y)
  let U := M • (∑ x ∈ A, coord x)
  let V := N • (∑ y ∈ B, coord y)
  have hU : Monotone (U + F) ∧ Monotone (U - F) :=
    monotone_spin_sum_add_sub hF hM
  have hV : Monotone (V + G) ∧ Monotone (V - G) :=
    monotone_spin_sum_add_sub hG hN
  refine le_of_tendsto_of_tendsto (hc.cov_limit hFl hGl).abs
    (hsum.const_mul (M * N)) (Eventually.of_forall fun Λ => ?_)
  let E : ((S → Bool) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := boxMean J b h Λ
      map_add' := fun P Q => boxMean_add J b h Λ P Q
      map_smul' := fun c P => boxMean_const_mul J b h Λ c P }
  let C := covarianceForm E
  have hle : |C F G| ≤ C U V := by
    have hpp : 0 ≤ C (U + F) (V + G) := box_fkg hJ b h Λ hU.1 hV.1
    have hpm : 0 ≤ C (U + F) (V - G) := box_fkg hJ b h Λ hU.1 hV.2
    have hmp : 0 ≤ C (U - F) (V + G) := box_fkg hJ b h Λ hU.2 hV.1
    have hmm : 0 ≤ C (U - F) (V - G) := box_fkg hJ b h Λ hU.2 hV.2
    rw [C.map_add₂, map_add, map_add] at hpp
    rw [C.map_add₂, map_sub, map_sub] at hpm
    rw [C.map_sub₂, map_add, map_add] at hmp
    rw [C.map_sub₂, map_sub, map_sub] at hmm
    exact abs_le.mpr ⟨by linarith only [hpp, hmm], by linarith only [hpm, hmp]⟩
  change |C F G| ≤ M * N * ∑ x ∈ A, ∑ y ∈ B, C (coord x) (coord y)
  refine hle.trans_eq ?_
  unfold U V
  rw [C.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, C.map_sum₂]
  simp only [map_sum]

end LatticeGibbs
