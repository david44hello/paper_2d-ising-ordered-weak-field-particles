-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Adapted from CriticalGlauber for arbitrary finite graphs.

public import FoundationA.Basic

/-!
# Finite Ising models with an arbitrary external field

Genuine Gibbs weights on `±1` spins over a finite index set.  Everything in this file is proved:
the Fortuin-Kasteleyn-Ginibre monotonicity of a spin mean in the external field, the spin-flip
symmetry, invariance under relabelling, and the conditioning bound for a subset of the vertices.
-/

@[expose] public section

namespace LatticeGibbs

open Finset

section Finite

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

/-! ### Monotonicity in the field -/

theorem spin_mul_le (a b c d : Bool) :
    spin a * spin b + spin c * spin d
      ≤ spin (a ⊓ c) * spin (b ⊓ d) + spin (a ⊔ c) * spin (b ⊔ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]

theorem spin_add_eq (a c : Bool) : spin a + spin c = spin (a ⊓ c) + spin (a ⊔ c) := by
  cases a <;> cases c <;> norm_num [spin]

theorem spin_mono {a c : Bool} (h : a ≤ c) : spin a ≤ spin c := by
  revert h; cases a <;> cases c <;> norm_num [spin]

theorem neg_one_le_spin (a : Bool) : -1 ≤ spin a := by cases a <;> norm_num [spin]

theorem spin_le_one (a : Bool) : spin a ≤ 1 := by cases a <;> norm_num [spin]

theorem spin_not (a : Bool) : spin (!a) = -spin a := by cases a <;> norm_num [spin]

omit [DecidableEq V] in
theorem interaction_add_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (a b : V → Bool) :
    interaction J g a + interaction J g b ≤ interaction J g (a ⊓ b) + interaction J g (a ⊔ b) := by
  have hpair : ∑ u, ∑ v, J u v * (spin (a u) * spin (a v))
        + ∑ u, ∑ v, J u v * (spin (b u) * spin (b v))
      ≤ ∑ u, ∑ v, J u v * (spin ((a ⊓ b) u) * spin ((a ⊓ b) v))
        + ∑ u, ∑ v, J u v * (spin ((a ⊔ b) u) * spin ((a ⊔ b) v)) := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (spin_mul_le _ _ _ _) (hJ u v)
  have hfield : ∑ u, g u * spin (a u) + ∑ u, g u * spin (b u)
      = ∑ u, g u * spin ((a ⊓ b) u) + ∑ u, g u * spin ((a ⊔ b) u) := by
    simp only [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun u _ => by rw [spin_add_eq (a u) (b u)]; rfl
  unfold interaction
  linarith

/-- The mean of a spin does not decrease when the field is raised.  This is the finite inequality
of Fortuin, Kasteleyn and Ginibre, taken from Mathlib. -/
theorem spinMean_mono (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) {g k : V → ℝ} (hgk : ∀ v, g v ≤ k v)
    (x : V) : spinMean J g x ≤ spinMean J k x := by
  set tilt : (V → Bool) → ℝ := fun σ => Real.exp (∑ u, (k u - g u) * spin (σ u)) with htilt
  have hweight : ∀ σ, weight J k σ = weight J g σ * tilt σ := by
    intro σ
    rw [htilt, weight, weight, ← Real.exp_add]
    congr 1
    simp only [interaction, sub_mul, Finset.sum_sub_distrib]
    ring
  have hfkg := fkg (μ := weight J g) (f := fun σ => 1 + spin (σ x)) (g := tilt)
    (fun σ => (weight_pos J g σ).le)
    (fun σ => by have := neg_one_le_spin (σ x); simp only [Pi.zero_apply]; linarith)
    (fun σ => (Real.exp_pos _).le)
    (fun a b hab => by have := spin_mono (hab x); simp only; linarith)
    (fun a b hab => by
      rw [htilt]
      exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (spin_mono (hab u)) (sub_nonneg.mpr (hgk u))))
    (fun a b => by
      rw [weight, weight, weight, weight, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (interaction_add_le J hJ g a b))
  have hone : ∑ σ, weight J g σ * (1 + spin (σ x))
      = partitionFn J g + ∑ σ, weight J g σ * spin (σ x) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, partitionFn]
  have htwo : ∑ σ, weight J g σ * tilt σ = partitionFn J k := by
    simp only [partitionFn, hweight]
  have hthree : ∑ σ, weight J g σ * ((1 + spin (σ x)) * tilt σ)
      = partitionFn J k + ∑ σ, weight J k σ * spin (σ x) := by
    simp only [partitionFn, hweight, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hzero : ∑ σ, weight J g σ = partitionFn J g := rfl
  rw [hone, htwo, hthree, hzero] at hfkg
  unfold spinMean gibbsMean
  rw [div_le_div_iff₀ (partitionFn_pos J g) (partitionFn_pos J k)]
  nlinarith [hfkg]

/-! ### Spin flip -/

omit [DecidableEq V] in
theorem weight_flip (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) :
    weight J (fun v => -g v) (fun v => !σ v) = weight J g σ := by
  simp only [weight, interaction, spin_not, neg_mul_neg]

/-- Reversing the field reverses the mean of a spin. -/
theorem spinMean_neg (J : V → V → ℝ) (g : V → ℝ) (x : V) :
    spinMean J (fun v => -g v) x = -spinMean J g x := by
  have hflip : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by
    funext v; simp
  have hnum : ∑ σ : V → Bool, weight J (fun v => -g v) σ * spin (σ x)
      = -∑ σ : V → Bool, weight J g σ * spin (σ x) := by
    rw [← Equiv.sum_comp hflip.toPerm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change weight J (fun v => -g v) (fun v => !σ v) * spin (!σ x) = _
    rw [weight_flip, spin_not, mul_neg]
  have hden : partitionFn J (fun v => -g v) = partitionFn J g := by
    unfold partitionFn
    rw [← Equiv.sum_comp hflip.toPerm]
    exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ
  unfold spinMean gibbsMean
  rw [hnum, hden, neg_div]

/-! ### Relabelling the vertices -/

theorem gibbsMean_relabel {W : Type*} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (J : V → V → ℝ) (J' : W → W → ℝ) (g : V → ℝ) (g' : W → ℝ)
    (hJ : ∀ u v, J u v = J' (e u) (e v)) (hg : ∀ u, g u = g' (e u)) (F : (W → Bool) → ℝ) :
    gibbsMean J g (fun σ => F fun w => σ (e.symm w)) = gibbsMean J' g' F := by
  let lift : (W → Bool) ≃ (V → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
  have hlift : ∀ σ v, lift σ v = σ (e v) := fun σ v => rfl
  have hweight : ∀ σ, weight J g (lift σ) = weight J' g' σ := by
    intro σ
    simp only [weight, interaction, hlift, hJ, hg]
    rw [← Equiv.sum_comp e (fun u => g' u * spin (σ u)),
      ← Equiv.sum_comp e (fun u => ∑ v, J' u v * (spin (σ u) * spin (σ v)))]
    congr 3
    exact Finset.sum_congr rfl fun u _ =>
      Equiv.sum_comp e (fun v => J' (e u) v * (spin (σ (e u)) * spin (σ v)))
  unfold gibbsMean partitionFn
  rw [← Equiv.sum_comp lift, ← Equiv.sum_comp lift (fun σ => weight J g σ)]
  simp only [hweight, hlift, Equiv.apply_symm_apply]

theorem spinMean_relabel {W : Type*} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (J : V → V → ℝ) (J' : W → W → ℝ) (g : V → ℝ) (g' : W → ℝ)
    (hJ : ∀ u v, J u v = J' (e u) (e v)) (hg : ∀ u, g u = g' (e u)) (x : V) :
    spinMean J g x = spinMean J' g' (e x) := by
  have h := gibbsMean_relabel e J J' g g' hJ hg (fun σ => spin (σ (e x)))
  simp only [Equiv.symm_apply_apply] at h
  exact h

/-! ### Conditioning on the spins outside a set of vertices -/

/-- The field that the spins `η` outside `p` exert on a vertex inside `p`, together with the
external field. -/
noncomputable def inducedField (p : V → Prop) [DecidablePred p] (J : V → V → ℝ) (g : V → ℝ)
    (η : {v // ¬ p v} → Bool) (u : {v // p v}) : ℝ :=
  g u + ∑ v : {v // ¬ p v}, J u v * spin (η v)

omit [DecidableEq V] in
theorem quadratic_split (p : V → Prop) [DecidablePred p] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (g s : V → ℝ) :
    (1 / 2) * ∑ u, ∑ v, J u v * (s u * s v) + ∑ u, g u * s u
      = ((1 / 2) * ∑ u : {v // p v}, ∑ v : {v // p v}, J u v * (s u * s v)
          + ∑ u : {v // p v}, (g u + ∑ v : {v // ¬ p v}, J u v * s v) * s u)
        + ((1 / 2) * ∑ u : {v // ¬ p v}, ∑ v : {v // ¬ p v}, J u v * (s u * s v)
          + ∑ u : {v // ¬ p v}, g u * s u) := by
  have hsplit : ∀ f : V → ℝ, ∑ v, f v = ∑ v : {v // p v}, f v + ∑ v : {v // ¬ p v}, f v :=
    fun f => (Fintype.sum_subtype_add_sum_subtype p f).symm
  have hcross : ∑ u : {v // ¬ p v}, ∑ v : {v // p v}, J u v * (s u * s v)
      = ∑ u : {v // p v}, ∑ v : {v // ¬ p v}, J u v * (s u * s v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [hJ v u]; ring
  have hfield : ∑ u : {v // p v}, (g u + ∑ v : {v // ¬ p v}, J u v * s v) * s u
      = ∑ u : {v // p v}, g u * s u
        + ∑ u : {v // p v}, ∑ v : {v // ¬ p v}, J u v * (s u * s v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  have hdouble : ∑ u, ∑ v, J u v * (s u * s v)
      = (∑ u : {v // p v}, ∑ v : {v // p v}, J u v * (s u * s v)
          + ∑ u : {v // p v}, ∑ v : {v // ¬ p v}, J u v * (s u * s v))
        + (∑ u : {v // ¬ p v}, ∑ v : {v // p v}, J u v * (s u * s v)
          + ∑ u : {v // ¬ p v}, ∑ v : {v // ¬ p v}, J u v * (s u * s v)) := by
    rw [hsplit (fun u => ∑ v, J u v * (s u * s v)), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => hsplit (fun v => J u v * (s u * s v))
    · exact Finset.sum_congr rfl fun u _ => hsplit (fun v => J u v * (s u * s v))
  rw [hdouble, hfield, hcross, hsplit (fun u => g u * s u)]
  ring

/-- The weight of the spins outside `p` that does not depend on the spins inside. -/
noncomputable def outerWeight (p : V → Prop) [DecidablePred p] (J : V → V → ℝ) (g : V → ℝ)
    (η : {v // ¬ p v} → Bool) : ℝ :=
  Real.exp ((1 / 2) * ∑ u : {v // ¬ p v}, ∑ v : {v // ¬ p v}, J u v * (spin (η u) * spin (η v))
    + ∑ u : {v // ¬ p v}, g u * spin (η u))

/-- Summation over the spins outside `p` and then over the spins inside. -/
theorem sum_weight_split (p : V → Prop) [DecidablePred p] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (g : V → ℝ) (F : ({v // p v} → Bool) → ℝ)
    (G : ({v // ¬ p v} → Bool) → ℝ) :
    ∑ σ : V → Bool, weight J g σ * ((F fun v => σ v) * G fun v => σ v)
      = ∑ η, outerWeight p J g η * (G η
        * ∑ ξ, weight (fun u v : {v // p v} => J u v) (inducedField p J g η) ξ * F ξ) := by
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  have hin : ∀ ξ η (u : {v // p v}), join (ξ, η) u = ξ u := fun ξ η u => by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hout : ∀ ξ η (u : {v // ¬ p v}), join (ξ, η) u = η u := fun ξ η u => by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hweight : ∀ ξ η, weight J g (join (ξ, η)) = outerWeight p J g η
      * weight (fun u v : {v // p v} => J u v) (inducedField p J g η) ξ := by
    intro ξ η
    have := quadratic_split p J hJ g (fun v => spin (join (ξ, η) v))
    simp only [hin, hout] at this
    rw [weight, interaction, Nat.cast_ofNat, this, Real.exp_add, mul_comm]
    simp only [outerWeight, inducedField, weight, interaction, Nat.cast_ofNat]
  rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [hweight, hin, hout, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => by ring

/-- If every conditional mean of an observable of the spins in `p`, given the spins outside `p`, is
at most `c`, then its mean is at most `c`. -/
theorem gibbsMean_le_of_conditional (p : V → Prop) [DecidablePred p] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (g : V → ℝ) (F : ({v // p v} → Bool) → ℝ) (c : ℝ)
    (hc : ∀ η : {v // ¬ p v} → Bool,
      gibbsMean (fun u v : {v // p v} => J u v) (inducedField p J g η) F ≤ c) :
    gibbsMean J g (fun σ => F fun v => σ v) ≤ c := by
  have hcond : ∀ η, ∑ ξ, weight (fun u v : {v // p v} => J u v) (inducedField p J g η) ξ * F ξ
      ≤ c * ∑ ξ, weight (fun u v : {v // p v} => J u v) (inducedField p J g η) ξ * 1 := by
    intro η
    have := hc η
    unfold gibbsMean at this
    rw [div_le_iff₀ (partitionFn_pos _ _)] at this
    simpa only [mul_one, partitionFn] using this
  have h1 := sum_weight_split p J hJ g F fun _ => 1
  have h2 := sum_weight_split p J hJ g (fun _ => 1) fun _ => 1
  simp only [mul_one, one_mul] at h1 h2 hcond
  unfold gibbsMean
  rw [div_le_iff₀ (partitionFn_pos _ _), partitionFn, h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hcond η) (Real.exp_pos _).le

theorem gibbsMean_neg (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => -F σ) = -gibbsMean J g F := by
  simp only [gibbsMean, mul_neg, Finset.sum_neg_distrib, neg_div]

/-- The same bound from below. -/
theorem le_gibbsMean_of_conditional (p : V → Prop) [DecidablePred p] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (g : V → ℝ) (F : ({v // p v} → Bool) → ℝ) (c : ℝ)
    (hc : ∀ η : {v // ¬ p v} → Bool,
      c ≤ gibbsMean (fun u v : {v // p v} => J u v) (inducedField p J g η) F) :
    c ≤ gibbsMean J g (fun σ => F fun v => σ v) := by
  have h := gibbsMean_le_of_conditional p J hJ g (fun σ => -F σ) (-c) fun η => by
    rw [gibbsMean_neg]
    exact neg_le_neg (hc η)
  rw [gibbsMean_neg] at h
  linarith

theorem spinMean_le_of_conditional (p : V → Prop) [DecidablePred p] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (g : V → ℝ) (x : {v // p v}) (c : ℝ)
    (hc : ∀ η : {v // ¬ p v} → Bool,
      spinMean (fun u v : {v // p v} => J u v) (inducedField p J g η) x ≤ c) :
    spinMean J g x ≤ c :=
  gibbsMean_le_of_conditional p J hJ g (fun σ => spin (σ x)) c hc

theorem le_spinMean_of_conditional (p : V → Prop) [DecidablePred p] (J : V → V → ℝ)
    (hJ : ∀ u v, J u v = J v u) (g : V → ℝ) (x : {v // p v}) (c : ℝ)
    (hc : ∀ η : {v // ¬ p v} → Bool,
      c ≤ spinMean (fun u v : {v // p v} => J u v) (inducedField p J g η) x) :
    c ≤ spinMean J g x :=
  le_gibbsMean_of_conditional p J hJ g (fun σ => spin (σ x)) c hc

end Finite

/-- J. Ding, J. Song, R. Sun, *A new correlation inequality for Ising models with external fields*,
arXiv:2107.09243v3, Theorem 1.1, for finite fields: on a finite graph with nonnegative couplings
`J` and any field `g`, the influence of a nonnegative field `h` on a spin is largest when `g`
vanishes.  It is proved in `Lattice/DingSongSun.lean`. -/
def DingSongSunComparison : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
    (∀ u v, J u v = J v u) → (∀ u, J u u = 0) → (∀ u v, 0 ≤ J u v) →
    ∀ g h : V → ℝ, (∀ v, 0 ≤ h v) → ∀ o : V,
      spinMean J (fun v => g v + h v) o - spinMean J (fun v => g v - h v) o
        ≤ spinMean J h o - spinMean J (fun v => -h v) o

end LatticeGibbs
