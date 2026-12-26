-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Frame
public import IsingWeakFieldParticles.Proofs.Sec4Endpoints

/-! # Transporting disorder chains and plaquette parity -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

open Endpoints

def orderBond (x y : Site) : Site × Site :=
  if x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 then (x,y) else (y,x)

def Frame.mapBond (f : Frame) (z : Site × Site) := orderBond (f.e z.1) (f.e z.2)

def Frame.chain (f : Frame) (γ : Bonds) := γ.image f.mapBond

def edge (γ : Bonds) (x y : Site) := decide ((x,y) ∈ γ ∨ (y,x) ∈ γ)

lemma edge_symm (γ : Bonds) (x y : Site) : edge γ x y = edge γ y x :=
  decide_eq_decide.mpr or_comm

lemma Frame.good (f : Frame) {γ : Bonds} (h : WellOrientedBonds γ) :
    WellOrientedBonds (f.chain γ) := by
  intro e he
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp he
  have hh := f.preserves 1 x y
  have hd : |x.1-y.1| + |x.2-y.2| = 1 := (h _ hxy).1
  simp only [J,hd,↓reduceIte,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at hh
  unfold mapBond orderBond
  dsimp only
  split
  · exact ⟨hh,by assumption⟩
  · rename_i hn
    have rev {i j k l : ℤ} (hd : |i-k|+|j-l|=1) (ho : ¬(i < k ∨ i=k ∧ j < l)) :
        |k-i|+|l-j|=1 ∧ (k < i ∨ k=i ∧ l < j) := by
      simp only [abs_eq_max_neg] at hd ⊢
      omega
    exact rev hh hn

lemma Frame.inject (f : Frame) {γ : Bonds} (h : WellOrientedBonds γ) :
    Set.InjOn f.mapBond (γ : Set (Site × Site)) := by
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
  have hn := h.not_symm (show (x,y) ∈ γ from hx)
  simp only [mapBond,orderBond] at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq] at he
  all_goals obtain ⟨rfl,rfl⟩ := he
  all_goals first | rfl | exact (hn hz).elim

lemma Frame.obs (f : Frame) {γ : Bonds} (h : WellOrientedBonds γ)
    (R : ℕ) (σ : Spins) :
    disorderObs R (f.chain γ) σ = disorderObs R γ (σ ∘ f.e) := by
  unfold disorderObs chain
  rw [Finset.prod_image (f.inject h)]
  apply Finset.prod_congr rfl
  intro z _
  unfold mapBond orderBond
  split
  · rfl
  · simp only [coord,Function.comp_apply]
    congr 1
    ring

lemma Frame.edge (f : Frame) (γ : Bonds) (x y : Site) :
    Reflection.edge (f.chain γ) (f.e x) (f.e y) = Reflection.edge γ x y := by
  apply decide_eq_decide.mpr
  constructor
  · rintro (h|h) <;> obtain ⟨⟨z,w⟩,hz,he⟩ := Finset.mem_image.mp h <;>
      simp only [mapBond,orderBond] at he <;>
      split at he <;> simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq] at he <;>
      obtain ⟨rfl,rfl⟩ := he <;> first | exact Or.inl hz | exact Or.inr hz
  · rintro (h|h)
    · have h' := Finset.mem_image_of_mem f.mapBond h
      change f.mapBond _ ∈ f.chain γ at h'
      simp only [mapBond,orderBond] at h'
      split at h' <;> first | exact Or.inl h' | exact Or.inr h'
    · have h' := Finset.mem_image_of_mem f.mapBond h
      change f.mapBond _ ∈ f.chain γ at h'
      simp only [mapBond,orderBond] at h'
      split at h' <;> first | exact Or.inl h' | exact Or.inr h'

lemma flux_edges {γ : Bonds} (h : WellOrientedBonds γ) (i j : ℤ) :
    flux γ (i,j) =
    ((edge γ (i,j-1) (i+1,j-1) ^^ edge γ (i,j) (i+1,j)) ^^
      (edge γ (i,j-1) (i,j) ^^ edge γ (i+1,j-1) (i+1,j))) := by
  have hw (x y : Site) (ho : x.1 < y.1 ∨ x.1=y.1 ∧ x.2 < y.2) :
      link γ x y = edge γ x y := by
    have hn : (y,x) ∉ γ := by
      intro hx
      have := (h _ hx).2
      dsimp only at this
      omega
    simp [link,edge,hn]
  simp only [flux]
  rw [hw _ _ (by simp),hw _ _ (by simp),hw _ _ (by simp),hw _ _ (by simp)]

def Grid (f : Frame) : Prop :=
  ∃ d : Equiv.Perm Site, (∀ p q, span (d p) (d q) = span p q) ∧
    ∀ γ δ : Bonds, WellOrientedBonds γ → WellOrientedBonds δ →
    (∀ x y, edge δ (f.e x) (f.e y) = edge γ x y) →
    ∀ p, flux δ (d p) = flux γ p

lemma Grid.thenFrame {f g : Frame} (hf : Grid f) (hg : Grid g) : Grid (f.thenFrame g) := by
  obtain ⟨d,hd,he⟩ := hf
  obtain ⟨b,hb,hk⟩ := hg
  refine ⟨d.trans b,fun p q => (hb _ _).trans (hd p q),?_⟩
  intro γ δ hγ hδ h p
  have h' : ∀ x y, edge δ (g.e x) (g.e y) = edge (f.chain γ) x y := by
    intro x y
    obtain ⟨x,rfl⟩ := f.e.surjective x
    obtain ⟨y,rfl⟩ := f.e.surjective y
    exact (h x y).trans (f.edge γ x y).symm
  exact (hk _ _ (f.good hγ) hδ h' (d p)).trans (he _ _ hγ (f.good hγ) (f.edge γ) p)

lemma grid_time : Grid time := by
  refine ⟨Equiv.refl _,fun _ _ => rfl,?_⟩
  rintro γ δ hγ hδ h ⟨i,j⟩
  change ∀ x y, edge δ x y = edge γ x y at h
  simp only [Equiv.refl_apply,flux_edges hγ,flux_edges hδ,h]

lemma grid_column : Grid column := by
  let d : Equiv.Perm Site := ⟨fun p => (p.2-1,p.1+1), fun p => (p.2-1,p.1+1),
    by intro p; simp,by intro p; simp⟩
  refine ⟨d,fun p q => by simp [span,d,max_comm],?_⟩
  rintro γ δ hγ hδ h ⟨i,j⟩
  have hs (a b c d : ℤ) : edge δ (b,a) (d,c) = edge γ (a,b) (c,d) := h (a,b) (c,d)
  simp only [d, Equiv.coe_fn_mk,flux_edges hδ,flux_edges hγ,add_sub_cancel_right,sub_add_cancel,hs]
  rw [Bool.xor_comm]

def reflFrame (n : ℕ) : Frame :=
  ⟨rowRef n,by intro β x y; simp [J,rowRef,abs_sub_comm]⟩

lemma grid_ref (n : ℕ) :
    ∀ γ δ : Bonds, WellOrientedBonds γ → WellOrientedBonds δ →
    (∀ x y, edge δ (rowRef n x) (rowRef n y) = edge γ x y) →
    ∀ p : Site, flux δ ((n:ℤ)-p.1-1,p.2) = flux γ p := by
  rintro γ δ hγ hδ h ⟨i,j⟩
  have hs (a b c d : ℤ) : edge δ ((n:ℤ)-a,b) ((n:ℤ)-c,d) = edge γ (a,b) (c,d) :=
    h (a,b) (c,d)
  simp only [flux_edges hγ,flux_edges hδ,sub_add_cancel]
  rw [show (n:ℤ)-i-1 = n-(i+1:ℤ) by omega,hs,hs,hs,hs,
    edge_symm γ (i+1,j-1) (i,j-1),edge_symm γ (i+1,j) (i,j),
    Bool.xor_comm (edge γ (i+1,j-1) (i+1,j))]

lemma grid_refl (n : ℕ) : Grid (reflFrame n) := by
  let d : Equiv.Perm Site := ⟨fun p => ((n:ℤ)-p.1-1,p.2),fun p => ((n:ℤ)-p.1-1,p.2),
    by intro p; ext <;> dsimp; omega,by intro p; ext <;> dsimp; omega⟩
  exact ⟨d,fun p q => by simp [d,span,abs_sub_comm],grid_ref n⟩

lemma Grid.back {f : Frame} (hf : Grid f) : Grid f.back := hf.thenFrame (grid_refl 0)
lemma Grid.other {f : Frame} (hf : Grid f) (n : ℕ) : Grid (f.other n) :=
  hf.thenFrame (grid_refl (n+1))

lemma Grid.move {f : Frame} (hf : Grid f) (k : ℤ) : Grid (f.move k) := by
  apply hf.thenFrame
  refine ⟨Equiv.addLeft (-k,0),fun p q => by simp [span],?_⟩
  rintro γ δ hγ hδ h ⟨i,j⟩
  have hs (a b c d : ℤ) : edge δ (-k+a,b) (-k+c,d) = edge γ (a,b) (c,d) := by
    simpa using h (a,b) (c,d)
  change flux δ ((-k,0) + (i,j)) = flux γ (i,j)
  simp only [Prod.mk_add_mk,zero_add,flux_edges hγ,flux_edges hδ,add_assoc,hs]

end IsingWeakFieldParticles.Reflection
