-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol

/-! # Disorder endpoints via parity around a plaquette -/
@[expose] public section
namespace IsingWeakFieldParticles.Endpoints
lemma link_boundary (S : Finset Site) (x y : Site)
    (hd : |x.1-y.1| + |x.2-y.2| = 1)
    (ho : x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2) :
    link (coboundaryBonds S) x y = (decide (x ∈ S) ^^ decide (y ∈ S)) := by
  have rev : (y,x) ∉ coboundaryBonds S := by
    intro h
    have := (wellOriented_coboundary S _ h).2
    dsimp only at this
    omega
  have hh := mem_coboundary_iff S x y hd
  rw [or_iff_left rev] at hh
  unfold link
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hh,hx,hy]

lemma flux_boundary (S : Finset Site) (p : Site) :
    flux (coboundaryBonds S) p = false := by
  rcases p with ⟨i,j⟩
  dsimp only [flux]
  rw [link_boundary S _ _ (by simp) (by simp),link_boundary S _ _ (by simp) (by simp),
    link_boundary S _ _ (by simp) (by simp),link_boundary S _ _ (by simp) (by simp)]
  generalize decide ((i,j-1) ∈ S) = a
  generalize decide ((i+1,j-1) ∈ S) = b
  generalize decide ((i,j) ∈ S) = c
  generalize decide ((i+1,j) ∈ S) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma flux_sub {γ δ : Bonds} (h : δ ⊆ γ) (p : Site) :
    flux (γ \ δ) p = (flux γ p ^^ flux δ p) := by
  have link_sub (x y) : link (γ \ δ) x y = (link γ x y ^^ link δ x y) := by
    unfold link
    by_cases hd : (x,y) ∈ δ
    · simp [hd,h hd]
    · simp [hd]
  simp only [flux,link_sub]
  have swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  conv_lhs =>
    lhs
    rw [swap]
  conv_lhs =>
    rhs
    rw [swap]
  rw [swap]

lemma flux_union {γ δ : Bonds} (h : Disjoint γ δ) (p : Site) :
    flux (γ ∪ δ) p = (flux γ p ^^ flux δ p) := by
  have link_un (x y) : link (γ ∪ δ) x y = (link γ x y ^^ link δ x y) := by
    unfold link
    by_cases hd : (x,y) ∈ γ
    · simp [hd,Finset.disjoint_left.mp h hd]
    · simp [hd]
  simp only [flux,link_un]
  have swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  conv_lhs =>
    lhs
    rw [swap]
  conv_lhs =>
    rhs
    rw [swap]
  rw [swap]

lemma link_row {i l h : ℤ} {x y : Site} :
    link (Columns.edges i l h) x y =
    decide (x.1=i ∧ y.1=i+1 ∧ x.2=y.2 ∧ l ≤ x.2 ∧ x.2<h) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  unfold link
  apply decide_eq_decide.mpr
  constructor
  · intro hh
    obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hh
    change ((i,z),(i+1,z)) = ((a,b),(c,d)) at he
    simp only [Prod.mk.injEq] at he
    simp only [Finset.mem_Ico] at hz
    dsimp
    omega
  · rintro ⟨rfl,rfl,rfl,hz⟩
    exact Finset.mem_map.mpr ⟨b,Finset.mem_Ico.mpr hz,rfl⟩

lemma flux_row (i l h : ℤ) (hlh : l < h) (p : Site) :
    flux (Columns.edges i l h) p = decide (p = (i,l) ∨ p = (i,h)) := by
  rcases p with ⟨a,b⟩
  simp only [flux,link_row,Prod.mk.injEq]
  by_cases hae : a = i
  · subst a
    rcases lt_trichotomy b l with hb|hb|hb
    · simp [show ¬l ≤ b-1 by omega,show ¬l ≤ b by omega,show b ≠ l by omega,show b ≠ h by omega]
    · subst b; simp [hlh,hlh.ne]
    · rcases lt_trichotomy b h with hs|hs|hs
      · simp [show l ≤ b-1 by omega,hb.le,hb.ne',hs,hs.ne,show b-1 < h by omega]
      · subst b; simp [show l ≤ h-1 by omega,hb.le,hb.ne']
      · simp [show ¬ b-1 < h by omega,show ¬ b < h by omega,hb.ne',hs.ne']
  · simp [hae]

lemma side_ends {R : ℕ} (hR : 1 ≤ R) (T r s a : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s) (p : Site) :
    let b := ⌊a * (R:ℝ)⌋
    let N : ℤ := trapSteps R T
    flux (bondsL R T r s a) p = decide
      (p = (-1,cutLo R r) ∨ p = (-1,cutHi R r) ∨
        p = (N,b+cutLo R s) ∨ p = (N,b+cutHi R s)) := by
  intro b N
  have hw (x : ℝ) (hx : 1 ≤ x) : cutLo R x < cutHi R x := by
    have hpos : (1:ℤ) ≤ ⌊x * R⌋ := by
      rw [Int.le_floor, Int.cast_one]
      exact one_le_mul_of_one_le_of_one_le hx (by exact_mod_cast hR)
    unfold cutHi; omega
  have hi : bondsI R r = Columns.edges (-1) (cutLo R r) (cutHi R r) := rfl
  have hj : bondsJ R T s a = Columns.edges N (b+cutLo R s) (b+cutHi R s) := rfl
  have hd : Disjoint (bondsI R r) (bondsJ R T s a) := by
    rw [Finset.disjoint_left,hi,hj]
    intro e he hf
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨z,_,heq⟩ := Finset.mem_map.mp hf
    have : (trapSteps R T : ℤ) = -1 := congrArg (fun w : Site × Site => w.1.1) heq
    omega
  rw [bondsL,flux_sub (bondsI_union_bondsJ_subset_coboundary _ _ _ _ _),
    flux_boundary, Bool.false_xor,flux_union hd,hi,hj,flux_row _ _ _ (hw r hr),
    flux_row _ _ _ (add_lt_add_right (hw s hs) b)]
  have hn : N ≠ -1 := by unfold N; omega
  by_cases hp : p.1 = -1
  · have hny (x : ℤ) : p ≠ (N,x) := fun he => hn (by rw [← hp,he])
    simp [hny]
  · have hny (x : ℤ) : p ≠ (-1,x) := fun he => hp (by rw [he])
    simp [hny]

end IsingWeakFieldParticles.Endpoints
