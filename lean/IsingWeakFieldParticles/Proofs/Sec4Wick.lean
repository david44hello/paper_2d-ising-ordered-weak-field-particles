-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Endpoints
public import IsingWeakFieldParticles.Proofs.Sec4Dual

/-! # Bounds on dual spin products -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Endpoints

lemma two_bd {R : ℕ} (hR : 24 ≤ R) {a : ℕ → ℕ → ℤ → ℝ} {C c : ℝ} (hC : 0 < C)
    (hc : 0 < c) (ha : ∀ t y x b : ℝ, (1/2:ℝ) ≤ Real.sqrt (t^2 + y^2) →
      0 ≤ dualSample a R t y x b ∧ dualSample a R t y x b ≤ C * Real.exp (-c*Real.sqrt (t^2+y^2)))
    (p q : Site) (hd : (R:ℤ) + 2 ≤ 2 * span p q) :
    0 ≤ two a R p q ∧ two a R p q ≤ C := by
  let k := (span p q).toNat
  let j := min |p.1-q.1| |p.2-q.2|
  let t := ((k:ℝ)-1)/R
  let y := (j:ℝ)/R
  have hr : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hle : (1/2:ℝ) ≤ t := by
    unfold t
    rw [le_div_iff₀ hr]
    have hk : (R:ℝ) + 2 ≤ 2 * k := by exact_mod_cast (show R + 2 ≤ 2*k by unfold k; omega)
    linarith
  have ht : 0 < t := by linarith
  have he : trapSteps R |t| + 1 = k := by
    rw [trapSteps, abs_of_pos ht,show t * R = ((k - 1 : ℕ) : ℝ) by
      unfold t
      rw [div_mul_cancel₀ _ hr.ne',Nat.cast_sub (by unfold k; omega),Nat.cast_one], Nat.floor_natCast]
    unfold k
    omega
  have hh : dualSample a R t y 0 y = two a R p q := by
    rw [dualSample,ite_eq_right_iff.mpr (by intro h; exact (ht.ne' h).elim),he,
      zero_add,sub_self, add_sub_cancel_right,show y * R = (j:ℝ) from div_mul_cancel₀ _ hr.ne',
      Int.floor_intCast]
    rfl
  have hdist : 1/2 ≤ Real.sqrt (t^2 + y^2) :=
    hle.trans ((Real.sqrt_sq ht.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith)))
  rw [← hh]
  refine ⟨(ha t y 0 y hdist).1,(ha t y 0 y hdist).2.trans ?_⟩
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _)))

lemma wick_bd {R m : ℕ} {C : ℝ} {a : ℕ → ℕ → ℤ → ℝ} (hw : Wick a) (hr : 1 ≤ R)
    {γ : Bonds} (hg : WellOrientedBonds γ) (p : Fin m × Bool → Site)
    (he : ∀ q, flux γ q = true ↔ ∃ i, p i = q)
    (hsep : ∀ i j, i ≠ j → (R:ℤ)+2 ≤ 2*span (p i) (p j))
    (hd : ∀ x y, (R:ℤ)+2 ≤ 2*span x y → 0 ≤ two a R x y ∧ two a R x y ≤ C) :
    (R:ℝ)^((m:ℝ)/4) * state (J (betaScale R)) .plus (fun _ => 0) (disorderObs R γ) ≤
      (Fintype.card (Equiv.Perm (Fin m × Bool)):ℝ) * C^m := by
  classical
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hn
    have h := hsep i j hn
    simp [hij,span] at h
    omega
  refine (hw R hr γ hg m p hi he).trans ?_
  have hterm (π : Equiv.Perm (Fin m × Bool)) (i : Fin m) :=
    hd _ _ (hsep (π (i,false)) (π (i,true)) (π.injective.ne (by simp)))
  calc
    _ ≤ ∑ _π : Equiv.Perm (Fin m × Bool), ∏ _i : Fin m, C :=
      Finset.sum_le_sum fun π _ => Finset.prod_le_prod₀
        (fun i _ => (hterm π i).1) (fun i _ => (hterm π i).2)
    _ = _ := by simp

end IsingWeakFieldParticles.Endpoints
