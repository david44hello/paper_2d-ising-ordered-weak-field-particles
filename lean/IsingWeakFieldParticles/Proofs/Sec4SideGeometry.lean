-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
/-! # Where the two side paths can run after rounding -/
@[expose] public section
namespace IsingWeakFieldParticles.SideGeometry

def near (R : ℕ) (x y : ℝ) (z : ℤ) : Prop :=
  min x y * R - 4 ≤ (z:ℝ) ∧ (z:ℝ) ≤ max x y * R + 4

lemma interpolate {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (R : ℕ) (x y : ℝ) :
    min x y * R ≤ ((1-θ)*x + θ*y) * R ∧ ((1-θ)*x + θ*y) * R ≤ max x y * R := by
  have hw : 0 ≤ 1-θ := by linarith
  constructor
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg R)
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left x y) hw,
      mul_le_mul_of_nonneg_left (min_le_right x y) h0]
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg R)
    nlinarith only [mul_le_mul_of_nonneg_left (le_max_left x y) hw,
      mul_le_mul_of_nonneg_left (le_max_right x y) h0]

lemma edges_approx (R : ℕ) (T r s a : ℝ) (k : ℕ) (hk : k ≤ trapSteps R T) :
    (min (-r/2) (a - s/2) * R - 2 ≤ (trapRowLo R T r s a k:ℝ) ∧
     (trapRowLo R T r s a k:ℝ) ≤ max (-r/2) (a - s/2) * R + 1) ∧
    (min (r/2) (a + s/2) * R - 3 ≤ (trapRowHi R T r s a k:ℝ) ∧
     (trapRowHi R T r s a k:ℝ) ≤ max (r/2) (a + s/2) * R + 1) := by
  let θ := (k:ℝ) / (trapSteps R T : ℝ)
  have hn : 0 < (trapSteps R T : ℝ) := by
    have hh : 2 ≤ trapSteps R T := le_max_left _ _
    exact_mod_cast (show 0 < trapSteps R T by omega)
  have h0 : 0 ≤ θ := by unfold θ; positivity
  have h1 : θ ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hk)
  have hw : 0 ≤ 1-θ := by linarith
  let v := (1-θ)*(cutLo R r : ℝ)+θ*((⌊a*R⌋ + cutLo R s : ℤ) : ℝ)
  let w := ((1-θ)*r + θ*s)*R
  let u := ((1-θ)*(-r/2)+θ*(a-s/2))*R
  have hbottom (t : ℝ) :
      -t/2 * R ≤ (cutLo R t:ℝ) ∧ (cutLo R t:ℝ) ≤ -t/2*R+1 :=
    ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le⟩
  have htop : (a-s/2)*R-1 ≤ ((⌊a*R⌋+cutLo R s : ℤ):ℝ) ∧
      ((⌊a*R⌋+cutLo R s : ℤ):ℝ) ≤ (a-s/2)*R+1 := by
    rw [Int.cast_add]
    constructor <;> linarith [hbottom s,Int.floor_le (a*R),Int.lt_floor_add_one (a*R)]
  have hu : u - 2 ≤ (⌊v⌋:ℝ) ∧ (⌊v⌋:ℝ) ≤ u+1 := by
    have hlo := add_le_add (mul_le_mul_of_nonneg_left (hbottom r).1 hw)
      (mul_le_mul_of_nonneg_left htop.1 h0)
    have hhi := add_le_add (mul_le_mul_of_nonneg_left (hbottom r).2 hw)
      (mul_le_mul_of_nonneg_left htop.2 h0)
    have hfv := Int.floor_le v
    have hcv := Int.lt_floor_add_one v
    unfold v at hfv hcv
    unfold v u
    constructor <;> linarith only [hfv,hcv,hlo,hhi,h1]
  have hs' : u+w = ((1-θ)*(r/2)+θ*(a+s/2))*R := by unfold u w; ring
  have ha := interpolate h0 h1 R (-r/2) (a-s/2)
  have hb := interpolate h0 h1 R (r/2) (a+s/2)
  change min _ _ * R ≤ u ∧ u ≤ max _ _ * R at ha
  rw [← hs'] at hb
  have hLo : trapRowLo R T r s a k = ⌊v⌋ := rfl
  have hHi : trapRowHi R T r s a k = ⌊v⌋ + ⌊w⌋ := rfl
  rw [hLo,hHi,Int.cast_add]
  constructor <;> constructor <;> linarith only [hu,ha,hb,Int.floor_le w,Int.lt_floor_add_one w]

lemma site_iff (R : ℕ) (T r s a : ℝ) (k : ℕ) (y : ℤ) :
    ((k:ℤ),y) ∈ trapezoidSites R T r s a ↔ k ≤ trapSteps R T ∧
      trapRowLo R T r s a k ≤ y ∧ y < trapRowHi R T r s a k := by
  simp only [trapezoidSites,Finset.mem_biUnion,Finset.mem_map,Finset.mem_Icc,Finset.mem_Ico]
  constructor
  · rintro ⟨j,⟨_,hj⟩,z,hz,he⟩
    have h : (j:ℤ) = k ∧ z = y := Prod.mk.inj he
    have := Int.ofNat.inj h.1
    have hy := h.2
    subst j; subst y
    exact ⟨hj,hz⟩
  · rintro ⟨hk,h⟩
    exact ⟨k,⟨Nat.zero_le _,hk⟩,y,h,rfl⟩

lemma mem_iff (R : ℕ) (T r s a : ℝ) (x : Site) :
    x ∈ trapezoidSites R T r s a ↔ (0 : ℤ) ≤ x.1 ∧ x.1 ≤ trapSteps R T ∧
      trapRowLo R T r s a x.1.toNat ≤ x.2 ∧ x.2 < trapRowHi R T r s a x.1.toNat := by
  rcases x with ⟨k,y⟩
  dsimp only
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp [site_iff]
  simp only [hk,false_and,iff_false]
  intro hm
  obtain ⟨j,hj,hmem⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨z,_,he⟩ := Finset.mem_map.mp hmem
  have : (j:ℤ) = k := congrArg Prod.fst he
  omega

lemma side_rows {R : ℕ} {T r s a : ℝ} {x y : Site}
    (h : (x,y) ∈ bondsL R T r s a) :
    (0 : ℤ) ≤ x.1 ∧ x.1 ≤ (trapSteps R T : ℤ) ∧
    (0 : ℤ) ≤ y.1 ∧ y.1 ≤ (trapSteps R T : ℤ) := by
  have hdir := wellOriented_bondsL R T r s a _ h
  obtain ⟨hd,ho⟩ := hdir
  dsimp only at hd ho
  have hsub := Finset.mem_sdiff.mp h
  have hx := (mem_coboundary_iff _ _ _ hd).mp (Or.inl hsub.1)
  rcases x with ⟨i,j⟩; rcases y with ⟨k,z⟩
  dsimp only at *
  have hn : (trapSteps R T : ℝ) ≠ 0 := by
    have : 2 ≤ trapSteps R T := le_max_left _ _
    exact_mod_cast (show trapSteps R T ≠ 0 by omega)
  have hxy : i + 1 = k ∧ j = z ∨ i = k ∧ j+1 = z := by
    simp only [abs_eq_max_neg] at hd; omega
  have hh : ((i,j) ∈ trapezoidSites R T r s a ∧ (k,z) ∉ trapezoidSites R T r s a) ∨
      ((k,z) ∈ trapezoidSites R T r s a ∧ (i,j) ∉ trapezoidSites R T r s a) := by
    by_cases h1 : (i,j) ∈ trapezoidSites R T r s a <;>
      by_cases h2 : (k,z) ∈ trapezoidSites R T r s a <;> simp_all only [ne_eq] <;> tauto
  rcases hh with ⟨h1,_⟩|⟨h2,_⟩
  · have hm := (mem_iff _ _ _ _ _ _).mp h1
    dsimp only at hm
    by_contra hbad
    have he : i = (trapSteps R T : ℤ) := by omega
    have he' : k = (trapSteps R T : ℤ) + 1 := by omega
    have he'' : z = j := by omega
    subst i k z
    apply hsub.2
    apply Finset.mem_union_right
    refine Finset.mem_map.mpr ⟨j,?_,rfl⟩
    obtain ⟨_,hrow⟩ := (site_iff _ _ _ _ _ _ _).mp h1
    simpa [trapRowHi,trapRowLo,cutHi,div_self hn,add_assoc,Finset.mem_Ico] using hrow
  · have hm := (mem_iff _ _ _ _ _ _).mp h2
    dsimp only at hm
    by_contra hbad
    have he : i = -1 := by omega
    have he' : k = 0 := by omega
    have he'' : z = j := by omega
    subst i k z
    apply hsub.2
    apply Finset.mem_union_left
    refine Finset.mem_map.mpr ⟨j,?_,rfl⟩
    obtain ⟨_,hrow⟩ := (site_iff R T r s a 0 j).mp h2
    simpa [trapRowHi,trapRowLo,cutHi,Finset.mem_Ico] using hrow

lemma side_near {R : ℕ} {T r s a : ℝ} {x y : Site}
    (h : (x,y) ∈ bondsL R T r s a) :
    (near R (-r/2) (a-s/2) x.2 ∧ near R (-r/2) (a-s/2) y.2) ∨
    (near R (r/2) (a+s/2) x.2 ∧ near R (r/2) (a+s/2) y.2) := by
  obtain ⟨hx,hx',hy,hy'⟩ := side_rows h
  have hxx := edges_approx R T r s a x.1.toNat (by omega)
  have hyy := edges_approx R T r s a y.1.toNat (by omega)
  have hd : |x.1-y.1|+|x.2-y.2| = 1 := (wellOriented_bondsL R T r s a _ h).1
  have hl : (x.2:ℝ) - y.2 ≤ 1 ∧ (y.2:ℝ) - x.2 ≤ 1 := by
    simp only [abs_eq_max_neg] at hd
    exact_mod_cast (show x.2 - y.2 ≤ 1 ∧ y.2 - x.2 ≤ 1 by omega)
  have hdiff := (mem_coboundary_iff _ _ _ hd).mp (Or.inl (Finset.mem_sdiff.mp h).1)
  simp only [mem_iff,hx,hx',hy,hy',true_and,ne_eq,propext_iff] at hdiff
  unfold near
  have cast {i j : ℤ} (h : i ≤ j) : (i : ℝ) ≤ j := by exact_mod_cast h
  by_cases hA : trapRowLo R T r s a x.1.toNat ≤ x.2 ∧ x.2 < trapRowHi R T r s a x.1.toNat
  · have hn := mt (fun hB => iff_of_true hA hB) hdiff
    push Not at hn
    by_cases hlo : trapRowLo R T r s a y.1.toNat ≤ y.2
    · right; constructor <;> constructor <;>
        linarith only [hxx.2,hyy.2,hl,cast (hn hlo),cast hA.2.le]
    · left; constructor <;> constructor <;>
        linarith only [hxx.1,hyy.1,hl,cast (not_le.mp hlo).le,cast hA.1]
  · have hB := Classical.byContradiction fun hn => hdiff (iff_of_false hA hn)
    push Not at hA
    by_cases hlo : trapRowLo R T r s a x.1.toNat ≤ x.2
    · right; constructor <;> constructor <;>
        linarith only [hxx.2,hyy.2,hl,cast (hA hlo),cast hB.2.le]
    · left; constructor <;> constructor <;>
        linarith only [hxx.1,hyy.1,hl,cast (not_le.mp hlo).le,cast hB.1]

end IsingWeakFieldParticles.SideGeometry
