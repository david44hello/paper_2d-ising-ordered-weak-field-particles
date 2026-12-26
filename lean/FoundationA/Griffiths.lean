-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Adapted from CriticalGlauber for arbitrary finite graphs.

public import FoundationA.Finite

/-!
# Griffiths' inequalities

For nonnegative couplings and fields every product of spins has a nonnegative mean, and this mean
does not decrease when couplings or fields are raised.  The second statement uses two copies of the
system.
-/

@[expose] public section

open Finset

namespace LatticeGibbs

section Finite

variable {V : Type*} [Fintype V]

/-- The product of the spins with multiplicities `e`. -/
noncomputable def spinProd (e : V → ℕ) (σ : V → Bool) : ℝ := ∏ v, spin (σ v) ^ e v

theorem spinProd_add (a b : V → ℕ) (σ : V → Bool) :
    spinProd (a + b) σ = spinProd a σ * spinProd b σ := by
  simp only [spinProd, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem spin_mul_self (a : Bool) : spin a * spin a = 1 := by cases a <;> norm_num [spin]

theorem spinProd_mul_self (e : V → ℕ) (σ : V → Bool) : spinProd e σ * spinProd e σ = 1 := by
  simp only [spinProd, ← Finset.prod_mul_distrib, ← mul_pow, spin_mul_self, one_pow,
    Finset.prod_const_one]

theorem spinProd_eq_or (e : V → ℕ) (σ : V → Bool) : spinProd e σ = 1 ∨ spinProd e σ = -1 :=
  mul_self_eq_one_iff.mp (spinProd_mul_self e σ)

theorem spinProd_le_one (e : V → ℕ) (σ : V → Bool) : spinProd e σ ≤ 1 := by
  rcases spinProd_eq_or e σ with h | h <;> rw [h]; norm_num

variable [DecidableEq V]

theorem spinProd_single (v : V) (σ : V → Bool) : spinProd (Pi.single v 1) σ = spin (σ v) := by
  rw [spinProd, Finset.prod_eq_single v]
  · simp
  · intro w _ hw; simp [Pi.single_eq_of_ne hw]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- A product over a finite list of sites is a product with multiplicities. -/
theorem prod_spin_eq_spinProd {k : ℕ} (z : Fin k → V) (σ : V → Bool) :
    ∏ i, spin (σ (z i)) = spinProd (∑ i, Pi.single (z i) 1) σ := by
  have h : ∀ i, spin (σ (z i)) = ∏ v, spin (σ v) ^ (Pi.single (z i) 1 : V → ℕ) v := fun i =>
    (spinProd_single (z i) σ).symm
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  simp only [spinProd, Finset.sum_apply]
  exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _

/-! ### The first inequality -/

theorem sum_spinProd_nonneg (e : V → ℕ) : 0 ≤ ∑ σ : V → Bool, spinProd e σ := by
  have h : ∑ σ : V → Bool, spinProd e σ = ∏ v, ∑ b : Bool, spin b ^ e v := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [h]
  refine Finset.prod_nonneg fun v _ => ?_
  rw [Fintype.sum_bool]
  rcases neg_one_pow_eq_or ℝ (e v) with h | h <;> simp [spin, h]

/-- A function whose sum against every product of spins is nonnegative. -/
def SpinPositive (F : (V → Bool) → ℝ) : Prop := ∀ e, 0 ≤ ∑ σ, F σ * spinProd e σ

theorem SpinPositive.mul_exp {F : (V → Bool) → ℝ} (hF : SpinPositive F) {c : ℝ} (hc : 0 ≤ c)
    (a : V → ℕ) : SpinPositive fun σ => F σ * Real.exp (c * spinProd a σ) := by
  intro e
  have hexp : ∀ σ, Real.exp (c * spinProd a σ) = Real.cosh c + spinProd a σ * Real.sinh c := by
    intro σ
    rcases spinProd_eq_or a σ with h | h
    · rw [h, mul_one, one_mul, Real.cosh_add_sinh]
    · rw [h, mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]
  have hsplit : ∑ σ, F σ * Real.exp (c * spinProd a σ) * spinProd e σ
      = Real.cosh c * ∑ σ, F σ * spinProd e σ
        + Real.sinh c * ∑ σ, F σ * spinProd (a + e) σ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hexp, spinProd_add]
    ring
  rw [hsplit]
  exact add_nonneg (mul_nonneg (Real.cosh_pos c).le (hF e))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hc) (hF _))

theorem spinPositive_exp_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (a : ι → V → ℕ) : SpinPositive fun σ => Real.exp (∑ i ∈ s, c i * spinProd (a i) σ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro e
    simpa using sum_spinProd_nonneg e
  | insert i s hi ih =>
    have h := ih.mul_exp (hc i) (a i)
    simp only [Finset.sum_insert hi, add_comm (c i * _), Real.exp_add]
    exact h

theorem weight_eq_exp_sum (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) :
    weight J g σ = Real.exp (∑ i : (V × V) ⊕ V,
      Sum.elim (fun p => J p.1 p.2 / 2) g i
        * spinProd (Sum.elim (fun p => Pi.single p.1 1 + Pi.single p.2 1)
          (fun v => Pi.single v 1) i) σ) := by
  rw [weight, interaction]
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, spinProd_add, spinProd_single,
    Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Griffiths' first inequality.** -/
theorem sum_weight_mul_spinProd_nonneg (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (e : V → ℕ) : 0 ≤ ∑ σ, weight J g σ * spinProd e σ := by
  simp only [weight_eq_exp_sum]
  refine spinPositive_exp_sum Finset.univ _ (fun i => ?_) _ e
  rcases i with p | v
  · exact div_nonneg (hJ _ _) zero_le_two
  · exact hg v

theorem gibbsMean_spinProd_nonneg (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (e : V → ℕ) : 0 ≤ gibbsMean J g (spinProd e) :=
  div_nonneg (sum_weight_mul_spinProd_nonneg J hJ g hg e) (partitionFn_pos J g).le

/-! ### Monotonicity in the couplings and the field -/

theorem spin_beq (a b : Bool) : spin (a == b) = spin a * spin b := by
  cases a <;> cases b <;> norm_num [spin]

omit [DecidableEq V] in
theorem spinProd_beq (e : V → ℕ) (σ τ : V → Bool) :
    spinProd e (fun v => σ v == τ v) = spinProd e σ * spinProd e τ := by
  simp only [spinProd, spin_beq, mul_pow, Finset.prod_mul_distrib]

omit [DecidableEq V] in
theorem weight_mul_weight_beq (J J' : V → V → ℝ) (g g' : V → ℝ) (σ τ : V → Bool) :
    weight J' g' σ * weight J g (fun v => σ v == τ v)
      = weight (fun u v => J' u v + J u v * (spin (τ u) * spin (τ v)))
          (fun v => g' v + g v * spin (τ v)) σ := by
  rw [weight, weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, spin_beq, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ u, ∑ v, J u v * (spin (σ u) * spin (τ u) * (spin (σ v) * spin (τ v)))
      = ∑ u, ∑ v, J u v * (spin (τ u) * spin (τ v)) * (spin (σ u) * spin (σ v)) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∑ u, g u * (spin (σ u) * spin (τ u)) = ∑ u, g u * spin (τ u) * spin (σ u) :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2]
  ring

/-- **Griffiths' second inequality**, as monotonicity: the mean of a product of spins does not
decrease when nonnegative couplings and nonnegative fields are raised. -/
theorem gibbsMean_spinProd_mono (J J' : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (hJJ : ∀ u v, J u v ≤ J' u v) (g g' : V → ℝ) (hg : ∀ v, 0 ≤ g v) (hgg : ∀ v, g v ≤ g' v)
    (e : V → ℕ) : gibbsMean J g (spinProd e) ≤ gibbsMean J' g' (spinProd e) := by
  have habs : ∀ a b : Bool, |spin a * spin b| ≤ 1 := fun a b => by
    cases a <;> cases b <;> norm_num [spin]
  have hpart : ∀ x y s : ℝ, 0 ≤ x → x ≤ y → |s| ≤ 1 → 0 ≤ y + x * s := fun x y s hx hxy hs => by
    have := (abs_le.mp hs).1
    nlinarith
  have hinv : ∀ σ : V → Bool, Function.Involutive fun (τ : V → Bool) v => σ v == τ v := by
    intro σ τ
    funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  have hkey : 0 ≤ ∑ σ, ∑ ρ, weight J' g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ) := by
    have hchange : ∀ σ : V → Bool,
        ∑ ρ, weight J' g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
          = ∑ τ, (1 - spinProd e τ) * (weight (fun u v => J' u v + J u v * (spin (τ u) * spin (τ v)))
              (fun v => g' v + g v * spin (τ v)) σ * spinProd e σ) := by
      intro σ
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change weight J' g' σ * weight J g (fun v => σ v == τ v)
        * (spinProd e σ - spinProd e fun v => σ v == τ v) = _
      rw [weight_mul_weight_beq, spinProd_beq]
      ring
    simp only [hchange]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr (spinProd_le_one e τ))
      (sum_weight_mul_spinProd_nonneg _ (fun u v => hpart _ _ _ (hJ u v) (hJJ u v) (habs _ _)) _
        (fun v => hpart _ _ _ (hg v) (hgg v) ?_) e)
    cases τ v <;> norm_num [spin]
  have hexpand : ∑ σ, ∑ ρ, weight J' g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
      = (∑ σ, weight J' g' σ * spinProd e σ) * partitionFn J g
        - (∑ σ, weight J g σ * spinProd e σ) * partitionFn J' g' := by
    have h1 : (∑ σ, weight J' g' σ * spinProd e σ) * partitionFn J g
        = ∑ σ, ∑ ρ, weight J' g' σ * spinProd e σ * weight J g ρ := by
      rw [partitionFn, Finset.sum_mul_sum]
    have h2 : (∑ σ, weight J g σ * spinProd e σ) * partitionFn J' g'
        = ∑ σ, ∑ ρ, weight J' g' σ * (weight J g ρ * spinProd e ρ) := by
      rw [mul_comm, partitionFn, Finset.sum_mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexpand] at hkey
  unfold gibbsMean
  rw [div_le_div_iff₀ (partitionFn_pos J g) (partitionFn_pos J' g')]
  linarith

theorem abs_gibbsMean_le (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) (c : ℝ)
    (hF : ∀ σ, |F σ| ≤ c) : |gibbsMean J g F| ≤ c := by
  have hsum : |∑ σ, weight J g σ * F σ| ≤ c * partitionFn J g := by
    rw [partitionFn, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_of_pos (weight_pos J g σ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hF σ) (weight_pos J g σ).le
  rw [gibbsMean, abs_div, abs_of_pos (partitionFn_pos J g), div_le_iff₀ (partitionFn_pos J g)]
  exact hsum

end Finite

end LatticeGibbs
