-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4SideGeometry
public import IsingWeakFieldParticles.Proofs.Sec4Endpoints

/-! # Marked corners and the split between separated side boxes -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

open Endpoints SideGeometry

def Marked (R m : ℕ) (γ : Bonds) : Prop :=
  ∃ p : Fin m → Site, (∀ q, flux γ q = true ↔ ∃ i, p i = q) ∧
    ∀ i j, i ≠ j → (R:ℤ) ≤ span (p i) (p j)

def low (R : ℕ) (T s a : ℝ) : Site := (trapSteps R T,⌊a * R⌋ + cutLo R s)
def high (R : ℕ) (T s a : ℝ) : Site := (trapSteps R T,⌊a * R⌋ + cutHi R s)

lemma length_lower {R : ℕ} {r : ℝ} (hr : 1 ≤ r) : (R : ℤ) ≤ ⌊r * R⌋ := by
  rw [Int.le_floor, Int.cast_natCast]
  simpa using mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg R : 0 ≤ (R:ℝ))

lemma steps_lower {R : ℕ} {T : ℝ} (hT : 2 ≤ T) : (R : ℤ) ≤ (trapSteps R T : ℤ) := by
  have h : R ≤ ⌊T * R⌋₊ := (Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) R]))
  exact_mod_cast h.trans (le_max_right (2:ℕ) _)

lemma whole_marked {R : ℕ} {T r s : ℝ} (hR : 1 ≤ R) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (a : ℝ) : Marked R 4 (bondsL R T r s a) := by
  let p : Fin 4 → Site := ![(-1,cutLo R r),(-1,cutHi R r),low R T s a,high R T s a]
  refine ⟨p,fun q => ?_,?_⟩
  · rw [side_ends hR T r s a hr hs q]
    rw [decide_eq_true_eq]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · have ht := steps_lower (R := R) hT
    have h1 := length_lower (R := R) hr
    have h2 := length_lower (R := R) hs
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [p,low,high,span,cutHi,abs_eq_max_neg] at hij ⊢ <;> omega

lemma half_marked {R : ℕ} {T : ℝ} (hT : 2 ≤ T) (γ : Bonds) (l u : ℤ)
    (hf : ∀ q, flux γ q = true ↔ q = (-1,l) ∨ q = ((trapSteps R T:ℤ),u)) :
    Marked R 2 γ := by
  let p : Fin 2 → Site := ![(-1,l),(trapSteps R T,u)]
  refine ⟨p,fun q => ?_,?_⟩
  · rw [hf]
    simp [p,Fin.exists_fin_succ,eq_comm]
  · have ht := steps_lower (R := R) hT
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p,span,abs_eq_max_neg] at hij ⊢ <;> omega

def before (γ : Bonds) (b : ℤ) := γ.filter fun e => e.1.2 < b

lemma before_flux (γ : Bonds) (b : ℤ) (h : ∀ e ∈ γ, e.1.2 ≠ b) (p : Site) :
    flux (before γ b) p = (if p.2 ≤ b then flux γ p else false) := by
  have hn (i : ℤ) (z : Site) : ((i,b),z) ∉ γ := fun he => h _ he rfl
  rcases p with ⟨i,j⟩
  rcases lt_trichotomy j b with hlt|rfl|hgt
  · simp [flux,link,before,hlt,hlt.le,show j-1 < b by omega]
  · simp [flux,link,before,hn]
  · simp [flux,link,before,not_le.mpr hgt,not_lt.mpr hgt.le,show ¬ j-1 < b by omega]

lemma split_marks {R : ℕ} {T r s a : ℝ} (hR : 1 ≤ R) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (b : ℤ) (hl : cutLo R r ≤ b) (hu : b < cutHi R r)
    (hl' : ⌊a*R⌋+cutLo R s ≤ b) (hu' : b < ⌊a*R⌋+cutHi R s)
    (h : ∀ e ∈ bondsL R T r s a, e.1.2 ≠ b) :
    let γ := bondsL R T r s a
    Marked R 2 (before γ b) ∧ Marked R 2 (γ \ before γ b) := by
  intro γ
  have he (p : Site) := side_ends hR T r s a hr hs p
  have hbefore (p : Site) := before_flux γ b h p
  have hsub : before γ b ⊆ γ := Finset.filter_subset _ _
  constructor
  · apply half_marked hT _ (cutLo R r) (⌊a*R⌋ + cutLo R s)
    rintro ⟨i,j⟩
    rw [hbefore]
    unfold γ
    rw [he]
    by_cases hle : j ≤ b
    · simp [hle,Prod.mk.injEq]; omega
    · simp [hle,Prod.mk.injEq]; omega
  · apply half_marked hT _ (cutHi R r) (⌊a*R⌋ + cutHi R s)
    rintro ⟨i,j⟩
    rw [flux_sub hsub,hbefore]
    unfold γ
    rw [he]
    by_cases hle : j ≤ b
    · simp [hle,Prod.mk.injEq]; omega
    · simp [hle,Prod.mk.injEq]; omega

end IsingWeakFieldParticles.Reflection
