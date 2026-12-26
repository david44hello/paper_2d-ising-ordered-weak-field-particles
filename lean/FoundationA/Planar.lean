-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Symmetry

/-! The ordered planar model. The site type is the pair of integers and the
coupling has precisely the four nearest neighbours, with common strength β. -/
@[expose] public section
namespace LatticeGibbs.Planar
abbrev Site := ℤ × ℤ

def J (β : ℝ) (x y : Site) : ℝ :=
  if |x.1 - y.1| + |x.2 - y.2| = 1 then β else 0

theorem ferro {β : ℝ} (hβ : 0 ≤ β) : Ferro (J β) := by
  constructor
  · intro x y
    unfold J
    rw [abs_sub_comm x.1, abs_sub_comm x.2]
  · intro x y
    unfold J; split <;> first | exact hβ | exact le_rfl
  · intro x
    apply summable_of_ne_finset_zero (s := {(x.1+1,x.2), (x.1-1,x.2), (x.1,x.2+1), (x.1,x.2-1)})
    rintro ⟨y,z⟩ hy
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
    unfold J
    dsimp only
    exact ite_eq_right (by simp only [abs_eq_max_neg]; omega)

theorem J_translate (β : ℝ) (a x y : Site) : J β (a+x) (a+y) = J β x y := by
  simp [J]

noncomputable def C (β u : ℝ) (b : Boundary) (x y : Site) : ℝ :=
  cov (state (J β) b (fun _ => u)) (coord x) (coord y)

variable {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (b : Boundary)

def face (k : ℤ) : Equiv.Perm Site where
  toFun x := (k - x.2, k - x.1)
  invFun x := (k - x.2, k - x.1)
  left_inv x := by simp
  right_inv x := by simp

theorem involutive (k : ℤ) : Function.Involutive (face k) :=
  fun x => (face k).left_inv x

theorem J_face (β : ℝ) (k : ℤ) (x y : Site) : J β (face k x) (face k y) = J β x y := by
  change J β (k-x.2,k-x.1) (k-y.2,k-y.1) = _
  simp only [J, sub_sub_sub_cancel_left, abs_sub_comm y.2 x.2, abs_sub_comm y.1 x.1, add_comm]

def left (k : ℤ) (x : Site) : Prop := x.1+x.2 < k

theorem face_disjoint (k : ℤ) (x : Site) (hx : left k x) : ¬ left k (face k x) := by
  change ¬ (k-x.2 + (k-x.1) < k)
  unfold left at hx
  omega

theorem across_zero (β : ℝ) (k : ℤ) (x y : Site)
    (hx : left k x) (hy : ¬ left k y) (hr : face k y ≠ y) : J β x y = 0 := by
  have hne : y.1+y.2 ≠ k := by
    intro he
    apply hr
    change (k-y.2, k-y.1) = y
    ext <;> dsimp <;> omega
  unfold left at hx hy
  exact ite_eq_right (by simp only [abs_eq_max_neg]; omega)

def posCoord (z : ℤ) : Equiv.Perm ℤ := if z < 0 then Equiv.neg ℤ else Equiv.refl ℤ

theorem posCoord_apply (z : ℤ) : posCoord z z = (z.natAbs : ℤ) := by
  unfold posCoord
  split <;> simp [abs_eq_max_neg] <;> omega

theorem posCoord_dist (z x y : ℤ) : |posCoord z x - posCoord z y| = |x-y| := by
  unfold posCoord
  split <;> simp [abs_eq_max_neg]; omega

include hβ hu in
theorem C_abs (y : Site) :
    C β u b 0 y = C β u b 0 (y.1.natAbs, y.2.natAbs) := by
  let e := Equiv.prodCongr (posCoord y.1) (posCoord y.2)
  have he (x z : Site) : J β (e x) (e z) = J β x z := by
    change J β (posCoord y.1 x.1,posCoord y.2 x.2) (posCoord y.1 z.1,posCoord y.2 z.2) = _
    simp only [J, posCoord_dist]
  have he0 : e 0 = 0 := by
    change (posCoord y.1 0, posCoord y.2 0) = ((0,0) : Site)
    unfold posCoord
    split_ifs <;> simp
  have hey : e y = ((y.1.natAbs, y.2.natAbs) : Site) := by
    exact Prod.ext (posCoord_apply y.1) (posCoord_apply y.2)
  have h := cov_symm (ferro hβ) (fun _ => hu) b e he (fun _ => rfl) 0 y
  rw [he0, hey] at h
  exact h.symm

include hβ hu in
theorem C_shift (x y : Site) : C β u b x y = C β u b 0 (y-x) := by
  have h := cov_translate (ferro hβ) hu b (J_translate β) x 0 (y-x)
  rw [add_zero, add_sub_cancel] at h
  exact h

end LatticeGibbs.Planar
