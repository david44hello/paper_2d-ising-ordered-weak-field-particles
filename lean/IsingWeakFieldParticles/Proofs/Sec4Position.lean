-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Mirror

/-! # Geometric alternatives for the two side boxes -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

open Endpoints SideGeometry

def Distant (R : ℕ) (d : ℝ) (f : Frame) (x : Site) (γ : Bonds) : Prop :=
  ∀ e ∈ γ, ((f.e e.1).1:ℝ) + d*R ≤ (f.e x).1 + (4:ℝ) ∧
    ((f.e e.2).1:ℝ) + d*R ≤ (f.e x).1 + (4:ℝ)

inductive Position (R : ℕ) (d : ℝ) (x : Site) (γ : Bonds) : Prop where
  | outer (f : Frame) (hf : Grid f) (hy : Distant R d f x γ)
  | between (α β : Bonds) (hu : γ = α ∪ β) (hd : Disjoint α β)
      (ha : Distant R d column x α) (hb : Distant R d column.back x β)
      (hm : Marked R 2 α) (hn : Marked R 2 β)

lemma axis {R : ℕ} {d lo hi : ℝ} (hR : 24 ≤ R) (hd : 2 ≤ d) (b : ℤ)
    (h : d ≤ intervalDist lo hi (b / (R:ℝ))) :
    hi * R + d*R ≤ (b:ℝ) ∨ (b:ℝ) + d*R ≤ lo * R := by
  have hp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  rw [intervalDist,le_max_iff,le_max_iff] at h
  rcases h with h | h | h
  · right
    have hh := (div_le_iff₀ hp).mp (show b / (R:ℝ) ≤ lo - d by linarith)
    linarith
  · left
    have hh := (le_div_iff₀ hp).mp (show hi + d ≤ b / (R:ℝ) by linarith)
    linarith
  · linarith

set_option maxHeartbeats 800000 in
lemma side_position {R : ℕ} {T r s a d : ℝ} (x : Site) (hR : 24 ≤ R)
    (hT : 2 ≤ T) (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : 2 ≤ d)
    (hdx : d ≤ sideDist R T r s a x) : Position R d x (bondsL R T r s a) := by
  let γ := bondsL R T r s a
  have hR' : (24:ℝ) ≤ R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by linarith
  have hdr : 48 ≤ d*R := by nlinarith
  simp only [sideDist,le_max_iff,le_min_iff] at hdx
  rcases hdx with ht|⟨ha,hb⟩
  · rcases axis hR hd _ ht with h|h
    · apply Position.outer time grid_time
      intro e he
      obtain ⟨_,h1,_,h2⟩ := side_rows he
      have hN : (trapSteps R T:ℝ) ≤ T*R := by
        have hw : (2:ℕ) ≤ ⌊T*R⌋₊ := Nat.le_floor (by push_cast; nlinarith)
        rw [trapSteps,max_eq_right hw]
        exact Nat.floor_le (by positivity)
      change (e.1.1:ℝ) + d*R ≤ (x.1:ℝ) + 4 ∧ (e.2.1:ℝ) + d*R ≤ (x.1:ℝ) + 4
      have h1' : (e.1.1:ℝ) ≤ (trapSteps R T:ℝ) := by exact_mod_cast h1
      have h2' : (e.2.1:ℝ) ≤ (trapSteps R T:ℝ) := by exact_mod_cast h2
      constructor <;> linarith
    · apply Position.outer time.back grid_time.back
      intro e he
      obtain ⟨h1,_,h2,_⟩ := side_rows he
      have h1' : 0 ≤ (e.1.1:ℝ) := by exact_mod_cast h1
      have h2' : 0 ≤ (e.2.1:ℝ) := by exact_mod_cast h2
      simp [Frame.back,Frame.thenFrame,time,rowRef]
      constructor <;> linarith
  have hleft := axis hR hd _ ha
  have hright := axis hR hd _ hb
  have left_max : max (-r/2) (a-s/2) * R ≤ max (r/2) (a+s/2) * R :=
    mul_le_mul_of_nonneg_right (max_le_max (by linarith) (by linarith)) hp.le
  have right_min : min (-r/2) (a-s/2) * R ≤ min (r/2) (a+s/2) * R :=
    mul_le_mul_of_nonneg_right (min_le_min (by linarith) (by linarith)) hp.le
  rcases hright with h|h
  · apply Position.outer column grid_column
    intro e he
    change (e.1.2:ℝ) + d*R ≤ (x.2:ℝ) + 4 ∧ (e.2.2:ℝ) + d*R ≤ (x.2:ℝ) + 4
    rcases side_near he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> unfold near at h1 h2 <;>
      constructor <;> linarith only [h1,h2,h,left_max]
  rcases hleft with hl|hl
  case inr =>
    apply Position.outer column.back grid_column.back
    intro e he
    simp [Frame.back,Frame.thenFrame,column,rowRef]
    rcases side_near he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> unfold near at h1 h2 <;>
      constructor <;> linarith only [h1,h2,hl,right_min]
  have hsplit (e : Site × Site) (he : e ∈ γ) :
      ((e.1.2:ℝ) + d*R ≤ (x.2:ℝ)+4 ∧ (e.2.2:ℝ)+d*R ≤ (x.2:ℝ)+4) ∨
      ((x.2:ℝ)+d*R ≤ (e.1.2:ℝ)+4 ∧ (x.2:ℝ)+d*R ≤ (e.2.2:ℝ)+4) := by
    rcases side_near he with ⟨h1,h2⟩|⟨h1,h2⟩
    · left; constructor <;> linarith only [h1.2,h2.2,hl]
    · right; constructor <;> linarith only [h1.1,h2.1,h]
  have hn : ∀ e ∈ γ, e.1.2 ≠ x.2 := by
    intro e he hbad
    have heq : (e.1.2:ℝ) = x.2 := by exact_mod_cast hbad
    rcases hsplit _ he with hh|hh <;> linarith only [heq,hh,hdr]
  have hcuts (t : ℝ) : (cutLo R t:ℝ) ≤ -t/2*R + 1 ∧ t/2*R-1 ≤ (cutHi R t:ℝ) := by
    simp only [cutHi,cutLo,Int.cast_add]
    constructor <;> linarith only [Int.ceil_lt_add_one (-t/2*R), Int.le_ceil (-t/2*R),
      Int.lt_floor_add_one (t*R)]
  have h1 : (cutLo R r:ℝ) ≤ x.2 := by
    linarith only [hl,hdr,(hcuts r).1,mul_le_mul_of_nonneg_right (le_max_left (-r/2) (a-s/2)) hp.le]
  have h2 : (x.2:ℝ) < cutHi R r := by
    linarith only [h,hdr,(hcuts r).2,mul_le_mul_of_nonneg_right (min_le_left (r/2) (a+s/2)) hp.le]
  have h3 : (⌊a*R⌋:ℝ) + cutLo R s ≤ x.2 := by
    linarith only [hl,hdr,(hcuts s).1,Int.floor_le (a*R),
      mul_le_mul_of_nonneg_right (le_max_right (-r/2) (a-s/2)) hp.le]
  have h4 : (x.2:ℝ) < (⌊a*R⌋:ℝ) + cutHi R s := by
    linarith only [h,hdr,(hcuts s).2,Int.lt_floor_add_one (a*R),
      mul_le_mul_of_nonneg_right (min_le_right (r/2) (a+s/2)) hp.le]
  obtain ⟨hm,hk⟩ := split_marks (a := a) (by omega : 1 ≤ R) hT hr hs x.2
    (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4) hn
  have hsub : before γ x.2 ⊆ γ := Finset.filter_subset _ _
  refine Position.between (before γ x.2) (γ \ before γ x.2) (Finset.union_sdiff_of_subset hsub).symm
    Finset.disjoint_sdiff ?_ ?_ hm hk
  · intro e he
    obtain ⟨hg,he⟩ := Finset.mem_filter.mp he
    rcases hsplit e hg with hh|hh
    · exact hh
    have hlt : (e.1.2:ℝ) < x.2 := by exact_mod_cast he
    linarith only [hlt,hh,hdr]
  · intro e he
    obtain ⟨hg,he⟩ := Finset.mem_sdiff.mp he
    have hge : (x.2:ℝ) ≤ e.1.2 := by
      exact_mod_cast (not_lt.mp fun hh => he (Finset.mem_filter.mpr ⟨hg,hh⟩))
    rcases hsplit e hg with hh|hh
    · linarith only [hge,hh,hdr]
    simp [Frame.back,Frame.thenFrame,column,rowRef]
    constructor <;> linarith only [hh]

lemma Distant.cut {R : ℕ} {d : ℝ} {f : Frame} {x : Site} {γ : Bonds}
    (hy : Distant R d f x γ) (hr : 24 ≤ R) (hd : 2 ≤ d) :
    ∃ (k : ℤ) (n : ℕ), d-2 ≤ (n:ℝ)/R ∧ Deep R (f.move k) γ ∧
      ∀ z : Site, (f.e x).1 ≤ (f.e z).1 → (((f.move k).other n).e z).1 ≤ -margin R := by
  let n := ⌈(d-2)*R⌉₊
  let k := (f.e x).1 - (n:ℤ) - 1 - margin R
  have hn : (d-2)*R ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < (d-2)*R + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg R))
  have hm : 3*(margin R:ℝ) ≤ R := by
    exact_mod_cast (show 3 * margin R ≤ (R:ℤ) by unfold margin; omega)
  have hR : (24:ℝ) ≤ R := by exact_mod_cast hr
  have aux (y : Site) (h : ((f.e y).1:ℝ) + d*R ≤ (f.e x).1 + (4:ℝ)) :
      ((f.move k).e y).1 ≤ -margin R := by
    change -k + (f.e y).1 ≤ -margin R
    unfold k
    have hle : -(((f.e x).1:ℝ) - n - 1 - margin R) + (f.e y).1 ≤ -(margin R:ℝ) := by
      linarith only [h,hn',hm,hR]
    exact_mod_cast hle
  refine ⟨k,n,(le_div_iff₀ (by linarith : (0:ℝ) < R)).mpr hn,
    fun e he => ⟨aux _ (hy _ he).1,aux _ (hy _ he).2⟩,?_⟩
  intro z hz
  change (↑(n+1:ℕ):ℤ) - (-k+(f.e z).1) ≤ -margin R
  unfold k
  omega

end IsingWeakFieldParticles.Reflection
