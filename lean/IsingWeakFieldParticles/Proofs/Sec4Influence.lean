-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Position
public import IsingWeakFieldParticles.Proofs.Sec4Norm

/-! # Exponential influence of the side lines -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

open Endpoints
variable {R m : ℕ} {v d B ν : ℝ} {x : Site} {f : Frame} {γ : Bonds}

lemma Control.mean (h : Control R v B ν) {F : Spins → ℝ} (hl : Local F) (hb : Behind f 0 F)
    (hn : mirror (betaScale R) (fieldScale R v) f F ≤ B^2) : |law R v F| ≤ B := by
  have hβ := betaScale_nonneg R
  have hu := fieldScale_nonneg R h.pos
  have he := mean_sq_le hβ hu (f.past _ hl hb)
  change (E _ _ (fun σ => F (σ ∘ f.e)))^2 ≤ mirror _ _ f F at he
  rw [f.symm hβ hu hl] at he
  have h2 := he.trans hn
  rw [abs_le]
  unfold law
  constructor <;> nlinarith [h.nn]

def err (B ν d : ℝ) := B^2 * Real.exp (ν*2) * Real.exp (-ν*d)

lemma Control.outer (h : Control R v B ν) (hm : m = 2 ∨ m = 4) (hd : 2 ≤ d)
    (hg : WellOrientedBonds γ) (hp : Marked R m γ)
    (hf : Grid f) (hy : Distant R d f x γ) :
    |cov (law R v) (pathD R m γ) (spinX R x)| ≤ err B ν d := by
  obtain ⟨k,n,hn,hl,hx⟩ := hy.cut h.size hd
  exact cov_physical (betaScale_nonneg R) (fieldScale_nonneg R h.pos) h.hr h.rate h.decay
    (f.move k) n (localD R m γ) (localX R x) (behindD hl) (behindX (hx x le_rfl))
    (sq_nonneg _) (h.mirrorD hm (hf.move k) hg hl hp) (h.mirrorX x (hx x le_rfl)) hn

lemma Control.between (h : Control R v B ν) (hd : 2 ≤ d)
    {α β : Bonds} (ha : WellOrientedBonds α) (hb : WellOrientedBonds β)
    (hα : Distant R d column x α) (hβ : Distant R d column.back x β)
    (hp : Marked R 2 α) (hq : Marked R 2 β) :
    |cov (law R v) (fun σ => pathD R 2 α σ * pathD R 2 β σ) (spinX R x)| ≤
      (1+2*B) * err B ν d := by
  obtain ⟨k,n,hn,hl,hx⟩ := hα.cut h.size hd
  let g := column.move k
  have hs : Deep R (g.other n) β := by
    have hR : (24:ℝ) ≤ R := by exact_mod_cast h.size
    have hrd : 48 ≤ d*R := by nlinarith
    intro e he
    have he' := hβ e he
    simp [column,Frame.back,Frame.thenFrame,rowRef] at he'
    have h1 : (x.2:ℝ) ≤ e.1.2 := by linarith
    have h2 : (x.2:ℝ) ≤ e.2.2 := by linarith
    exact ⟨hx _ (show x.2 ≤ e.1.2 by exact_mod_cast h1),
      hx _ (show x.2 ≤ e.2.2 by exact_mod_cast h2)⟩
  have hg : Grid g := grid_column.move k
  have hb1 := h.mirrorD (Or.inl rfl) hg ha hl hp
  have hb2 := h.mirrorD (Or.inl rfl) (hg.other n) hb hs hq
  have hz := hx x le_rfl
  have hf := localD R 2 α
  have hG := localD R 2 β
  have hX := localX R x
  have hf' : Behind g 0 (pathD R 2 α) := behindD hl
  have hg' : Behind (g.other n) 0 (pathD R 2 β) := behindD hs
  have hx' : Behind (g.other n) 0 (spinX R x) := behindX hz
  have hrel {H : Spins → ℝ} (hL : Local H) (hP : Behind (g.other n) 0 H)
      (hB : mirror (betaScale R) (fieldScale R v) (g.other n) H ≤ B^2) :
      |cov (law R v) (pathD R 2 α) H| ≤ err B ν d :=
    cov_physical (betaScale_nonneg R) (fieldScale_nonneg R h.pos) h.hr h.rate h.decay
      g n hf hL hf' hP (sq_nonneg _) hb1 hB hn
  exact sandwich (h.mean hf hf' hb1) (h.mean hX hx' (h.mirrorX x hz))
    (hrel (hG.prod hX) (behind_prod hg' hx') (h.mirrorDX (Or.inl rfl) (hg.other n) hb hs hq x hz))
    (hrel hG hg' hb2) (h.outer (Or.inl rfl) hd hb hq grid_column.back hβ)

lemma fuse (hr : 1 ≤ R) {α β : Bonds} (hd : Disjoint α β) :
    pathD R 4 (α ∪ β) = fun σ => pathD R 2 α σ * pathD R 2 β σ := by
  funext σ
  unfold pathD disorderObs
  rw [Finset.prod_union hd,mul_mul_mul_comm ((R:ℝ)^((↑(2:ℕ):ℝ)/8)),
    scale_sq hr]
  norm_num

lemma Control.position (h : Control R v B ν) (hd : 2 ≤ d) (hg : WellOrientedBonds γ)
    (hp : Marked R 4 γ) (hy : Position R d x γ) :
    |cov (law R v) (pathD R 4 γ) (spinX R x)| ≤ (1+2*B)*err B ν d := by
  cases hy with
  | outer f hf hdist =>
    exact (h.outer (Or.inr rfl) hd hg hp hf hdist).trans
      (le_mul_of_one_le_left (by unfold err; positivity) (by linarith [h.cost]))
  | between α β hu hdis ha hb hm hn =>
    subst γ
    rw [fuse h.hr hdis]
    exact h.between hd (fun e he => hg e (Finset.mem_union_left _ he))
      (fun e he => hg e (Finset.mem_union_right _ he)) ha hb hm hn

theorem influence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (inp : PublishedTrialInputs H) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧ ∀ᶠ R : ℕ in atTop, ∀ (v T r s a : ℝ) (x : Site),
      1 ≤ R → 0 ≤ v → v ≤ 1 → 2 ≤ T → 1 ≤ r → 1 ≤ s → 2 ≤ sideDist R T r s a x →
      |qLines R v T r s a * siteSpinShift R v T r s a x| ≤
        C * Real.exp (-ν * sideDist R T r s a x) := by
  obtain ⟨B,ν,hB,hν,hc⟩ := control inp
  have hB' : 0 < B := by linarith
  refine ⟨(1+2*B)*(B^2*Real.exp (ν*2)),ν,by positivity,hν,?_⟩
  filter_upwards [hc] with R hR v T r s a x hr hv hv' hT hr' hs hd
  have h := hR v hv hv'
  have hp := h.position hd (wellOriented_bondsL _ _ _ _ _) (whole_marked hr hT hr' hs a)
    (side_position x h.size hT hr' hs hd le_rfl)
  have he : pathD R 4 (bondsL R T r s a) =
      fun σ => (R:ℝ)^(1/2:ℝ) * disorderObs R (bondsL R T r s a) σ := by
    funext σ
    norm_num [pathD]
  rw [he] at hp
  unfold spinX law at hp
  rw [normalized_cov (betaScale_nonneg R) (fieldScale_nonneg R hv) _ _
    (local_disorderObs R _) (coord_local x),err,← mul_assoc (1+2*B)] at hp
  rw [shift_covariance hv]
  exact hp

end IsingWeakFieldParticles.Reflection
