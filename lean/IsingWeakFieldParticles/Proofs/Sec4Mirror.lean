-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Move
public import IsingWeakFieldParticles.Proofs.Sec4Config
public import IsingWeakFieldParticles.Proofs.Sec4Wick
public import IsingWeakFieldParticles.Proofs.Sec4Mixed

/-! # Disjoint reflection doubles the number of marked sites -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

open Endpoints

def margin (R : ℕ) := (R:ℤ) / 3

def Deep (R : ℕ) (f : Frame) (γ : Bonds) : Prop :=
  ∀ e ∈ γ, (f.e e.1).1 ≤ -margin R ∧ (f.e e.2).1 ≤ -margin R

lemma Deep.chain {R : ℕ} {f : Frame} {γ : Bonds} (h : Deep R f γ)
    (e : Site × Site) (he : e ∈ f.chain γ) :
    e.1.1 ≤ -margin R ∧ e.2.1 ≤ -margin R := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
  unfold Frame.mapBond orderBond
  split
  · exact h _ hz
  · exact (h _ hz).symm

lemma Deep.flux {R : ℕ} {f : Frame} {γ : Bonds} (h : Deep R f γ)
    {q : Site} (he : flux (f.chain γ) q = true) : q.1 ≤ -margin R := by
  by_contra hn
  have hf (i j : ℤ) (y : Site) (hi : q.1 ≤ i) :
      link (f.chain γ) (i,j) y = false := by
    apply decide_eq_false
    intro hz
    exact hn (hi.trans (h.chain _ hz).1)
  dsimp only [Endpoints.flux] at he
  rw [hf _ _ _ le_rfl,hf _ _ _ le_rfl,hf _ _ _ le_rfl,hf _ _ _ (by omega)] at he
  contradiction

def reflected (p : Site) : Site := (-p.1,p.2)

lemma disjoint_chain {R : ℕ} {f : Frame} {γ : Bonds} (h : Deep R f γ) :
    Disjoint (f.chain γ) ((reflFrame 1).chain (f.chain γ)) := by
  rw [Finset.disjoint_left]
  intro e he hu
  have h1 := h.chain _ he
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  have h2 := h.chain _ hz
  simp only [Frame.mapBond,orderBond,reflFrame,rowRef,Equiv.coe_fn_mk,Nat.cast_one] at h1
  have hm : 0 ≤ margin R := by unfold margin; omega
  split at h1 <;> dsimp only at h1 <;> omega

lemma doubled {R m : ℕ} {f : Frame} {γ : Bonds} (hr : 24 ≤ R)
    (hf : Grid f) (hg : WellOrientedBonds γ) (h : Deep R f γ) (hp : Marked R m γ) :
    ∃ δ : Bonds, WellOrientedBonds δ ∧
    (∀ σ, disorderObs R δ σ = disorderObs R γ (σ ∘ f.e) * disorderObs R γ ((σ ∘ rowRef 1) ∘ f.e)) ∧
    ∃ p : Fin m × Bool → Site, (∀ q, flux δ q = true ↔ ∃ i, p i = q) ∧
      ∀ i j, i ≠ j → (R:ℤ)+2 ≤ 2*span (p i) (p j) := by
  let A := f.chain γ
  let B := (reflFrame 1).chain A
  have hA := f.good hg
  have hB : WellOrientedBonds B := (reflFrame 1).good hA
  have hd : Disjoint A B := disjoint_chain h
  refine ⟨A ∪ B,hA.union hB,?_,?_⟩
  · intro σ
    rw [show disorderObs R (A ∪ B) σ = disorderObs R A σ * disorderObs R B σ
      from Finset.prod_union hd]
    unfold B
    rw [(reflFrame 1).obs hA]
    unfold A
    rw [f.obs hg,f.obs hg]
    rfl
  obtain ⟨p,he,hs⟩ := hp
  obtain ⟨d,hdist,hflux⟩ := hf
  let z := d ∘ p
  have heA (q : Site) : flux A q = true ↔ ∃ i, z i = q := by
    obtain ⟨q,rfl⟩ := d.surjective q
    unfold A
    rw [hflux _ _ hg hA (f.edge γ),he]
    simp [z]
  have lowA (i) : (z i).1 ≤ -margin R := h.flux ((heA _).mpr ⟨i,rfl⟩)
  have heB (q : Site) : flux B q = true ↔ ∃ i, reflected (z i) = q := by
    have hh : flux B q = flux A (reflected q) := by
      have ht := grid_ref 1 A B hA hB ((reflFrame 1).edge A) (reflected q)
      rw [show (((1:ℕ):ℤ)-(reflected q).1-1,(reflected q).2) = q by
        ext <;> simp [reflected]] at ht
      exact ht
    rw [hh,heA]
    apply exists_congr
    intro i
    simp only [reflected,Prod.ext_iff]
    omega
  let w : Fin m × Bool → Site := fun i => if i.2 then reflected (z i.1) else z i.1
  have hN : 0 < margin R := by unfold margin; omega
  have hsep (i j) : (R:ℤ)+2 ≤ 2*span (z i) (reflected (z j)) := by
    have h1 := lowA i
    have h2 := lowA j
    unfold margin at *
    simp only [span,reflected,abs_eq_max_neg]
    omega
  have hsame (i j) (hij : i ≠ j) : (R:ℤ)+2 ≤ 2*span (z i) (z j) := by
    simp only [z,Function.comp_apply,hdist]
    have := hs i j hij
    omega
  refine ⟨w,fun q => ?_,?_⟩
  · have hboth : ¬ (flux A q = true ∧ flux B q = true) := by
      rintro ⟨ha,hb⟩
      obtain ⟨i,hi⟩ := (heA _).mp ha
      obtain ⟨j,hj⟩ := (heB _).mp hb
      have hh := hsep i j
      rw [hi,hj] at hh
      simp [span] at hh
      omega
    rw [flux_union hd]
    have hor : (flux A q ^^ flux B q) = true ↔ flux A q = true ∨ flux B q = true := by
      have aux (a b : Bool) (hn : ¬(a = true ∧ b = true)) :
          (a ^^ b) = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp at hn ⊢
      exact aux _ _ hboth
    rw [hor,heA,heB]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact ⟨(i,false),hi⟩
      · exact ⟨(i,true),hi⟩
    · rintro ⟨⟨i,_|_⟩,hi⟩
      · exact Or.inl ⟨i,hi⟩
      · exact Or.inr ⟨i,hi⟩
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ hij
    · exact hsame i j (fun he => hij (by rw [he]))
    · exact hsep i j
    · have hswap (x y : Site) : span x y = span y x := by
        simp only [span,abs_sub_comm x.1 y.1,abs_sub_comm x.2 y.2]
      rw [hswap]
      exact hsep j i
    · have hrr (x y : Site) : span (reflected x) (reflected y) = span x y := by
        simp only [span,reflected,abs_eq_max_neg]
        omega
      change (R:ℤ)+2 ≤ 2*span (reflected (z i)) (reflected (z j))
      rw [hrr]
      exact hsame i j (fun he => hij (by rw [he]))

end IsingWeakFieldParticles.Reflection
