-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import FoundationA.Defs
public import FoundationA.Finite
public import FoundationA.Strip

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LatticeGibbs

theorem bond_reflection_positive {V : Type*} [Fintype V] [DecidableEq V]
    (K : V → V → ℝ) (g : V → ℝ) (r : Equiv.Perm V) (p : V → Prop) [DecidablePred p]
    (hK : ∀ x y, K x y = K y x) (hn : ∀ x y, 0 ≤ K x y)
    (hr : Function.Involutive r) (hKr : ∀ x y, K (r x) (r y) = K x y)
    (hgr : ∀ x, g (r x) = g x)
    (hp : ∀ x, p (r x) ↔ ¬ p x)
    (hcut : ∀ x y, p x → ¬ p y → y ≠ r x → K x y = 0)
    (F : (V → Bool) → ℝ)
    (hF : ∀ σ τ : V → Bool, (∀ x, p x → σ x = τ x) → F σ = F τ) :
    0 ≤ gibbsMean K g (fun σ => F σ * F (σ ∘ r)) := by
  let e : {x // p x} ≃ {x // ¬ p x} :=
    r.subtypeEquiv (p := p) (q := fun x => ¬ p x)
      (fun x => by simpa only [hr x] using hp (r x))
  have he (i : {x // p x}) : (e i).val = r i := rfl
  have hsum (f : {x // ¬ p x} → ℝ) :
      (∑ j, f j) = ∑ i : {x // p x}, f (e i) :=
    (Equiv.sum_comp e f).symm
  let s : TransferGap.Strip ({x // p x} → Bool) {x // p x} :=
    { weight := weight (fun i j : {x // p x} => K i j) (fun i => g i)
      x := fun i a => spin (a i)
      J := fun i => K i (r i)
      weight_pos := weight_pos _ _
      J_nonneg := fun i => hn i (r i) }
  have hw (σ : V → Bool) :
      weight K g σ = s.V (fun i => σ i) (fun i => σ (r i)) := by
    have hfield (i : {x // p x}) :
        (g i + ∑ j : {x // ¬ p x}, K i j * spin (σ j)) * spin (σ i) =
          g i * spin (σ i) + K i (r i) * spin (σ i) * spin (σ (r i)) := by
      have hz (j : {x // ¬ p x}) (hj : j ≠ e i) :
          K i j * spin (σ j) = 0 := by
        rw [hcut i j i.2 j.2 (fun h => hj (Subtype.ext (h.trans (he i).symm))),
          zero_mul]
      rw [Fintype.sum_eq_single (e i) hz, he, add_mul, mul_right_comm (K i (r i))]
    have h := quadratic_split p K hK g (fun x => spin (σ x))
    simp only [hfield, Finset.sum_add_distrib] at h
    simp only [hsum, he, hKr, hgr] at h
    rw [s.V_apply]
    simp only [s, weight, interaction, Nat.cast_ofNat, ← Real.exp_add]
    rw [h]
    congr 1
    ring
  let f (a : {x // p x} → Bool) :=
    F (fun x => if hx : p x then a ⟨x, hx⟩ else true)
  have hf (σ : V → Bool) : F σ = f (fun i => σ i) := by
    dsimp only [f]
    apply hF
    intro x hx
    simp [hx]
  let E : (V → Bool) ≃ ({x // p x} → Bool) × ({x // p x} → Bool) :=
    (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.refl _) (e.symm.arrowCongr (Equiv.refl Bool)))
  have hQ : 0 ≤ ∑ z : ({x // p x} → Bool) × ({x // p x} → Bool),
      f z.1 * (s.V z.1 z.2 * f z.2) := by
    rw [Fintype.sum_prod_type]
    simpa only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum] using
      s.V_posSemidef.dotProduct_mulVec_nonneg f
  rw [← Equiv.sum_comp E] at hQ
  unfold gibbsMean
  refine div_nonneg (hQ.trans (le_of_eq ?_)) (partitionFn_pos K g).le
  refine Finset.sum_congr rfl fun σ _ => ?_
  change f (fun i => σ i) *
      (s.V (fun i => σ i) (fun i => σ (r i)) * f (fun i => σ (r i))) =
    weight K g σ * (F σ * F (σ ∘ r))
  rw [hw σ, hf σ, hf (σ ∘ r)]
  exact mul_left_comm _ _ _

end LatticeGibbs

end
