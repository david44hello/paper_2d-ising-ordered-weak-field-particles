-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Finite-Box Ising Identities and Correlation Inequalities (Sections 2, 3.1, 4.1–4.2)

The finite-box estimates below use `generalIsingExpect`.
1. `ginibre_flipped_bonds_box`: Ginibre's inequality (4.1) `|⟨σ_A⟩_u^γ| ≤ E_{R,u}[σ_A]` from
   Griffiths' first inequality via spin doubling.
2. `finBox_spin_flip_identity`: Exact spin-flip change of variables on a finite region `S ⊆ Λ`
   (equation (4.5)).
3. `finBox_flipped_ratio_antitone` & `finBox_flipped_ratio_pos_lower`: Field monotonicity
   `0 < E[D_γ](u) ≤ E[D_γ](0)` from `(d/du) log E[D_γ] ≤ 0` via Ginibre.
4. `finBox_meanX_upper_ginibre`: Ginibre upper bound `⟨X(S)⟩_u^ℓ ≤ E_{R,u}[X(S)]`.
5. `finBox_coshMoment_bound`: Uniform moment bound
   `⟨X(S)^2 cosh(2u X(S))⟩_u^ℓ ≤ 2 A^2 exp((4/A) ∑_{x∈S} w_x ⟨σ_x⟩_{h_max})` via power-series
   Ginibre + `z^2 cosh(3z) ≤ 2 cosh(4z)` + Griffiths I + FTC field-shift MGF bound.
6. `finBox_mag_hasDerivAt` and `finBox_mag_increment_bounds`: Finite-box magnetization
   derivative `(d/dh) ⟨σ_x⟩ = ∑_y Cov(σ_x, σ_y)` and GHS upper bound.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology Real BigOperators

namespace IsingWeakFieldParticles

/-! ### Part 1: Spin-Product Algebra and Ginibre's Inequality on Finite Boxes -/

private lemma spinVal_beq_box (a b : Bool) : spinVal (a == b) = spinVal a * spinVal b := by
  cases a <;> cases b <;> simp [spinVal]

private lemma beq_invol_box (a b : Bool) : ((a == b) == b) = a := by
  cases a <;> cases b <;> rfl

private lemma spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

private lemma spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> simp [spinVal]

private lemma abs_spinVal_box (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

private lemma abs_finSpinProd_box (Λ : Finset Site) (A : Finset Λ) (s : Λ → Bool) :
    |finSpinProd Λ A s| = 1 := by
  unfold finSpinProd
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun x _ => abs_spinVal_box (s x))

lemma generalIsingZ_pos_box (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ) :
    0 < generalIsingZ Λ J h := by
  unfold generalIsingZ generalIsingWeight
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

/-- **Ginibre's inequality (equation (4.1)) on finite boxes:**
For any finite box `Λ`, ferromagnetic coupling `J_base ≥ 0`, flipped coupling `|J_flip| ≤ J_base`,
nonnegative site fields `h ≥ 0`, and any subset `A ⊆ Λ`,
`|⟨σ_A⟩_{J_flip, h}| ≤ ⟨σ_A⟩_{J_base, h}` from Griffiths' first inequality. -/
theorem ginibre_flipped_bonds_box (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ) (h : Site → ℝ)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A))
    (A : Finset Λ) :
    |generalIsingExpect Λ J_flip h (finSpinProd Λ A)| ≤
      generalIsingExpect Λ J_base h (finSpinProd Λ A) := by
  have hZf : 0 < generalIsingZ Λ J_flip h := generalIsingZ_pos_box Λ J_flip h
  have hZb : 0 < generalIsingZ Λ J_base h := generalIsingZ_pos_box Λ J_base h
  have hsign : ∀ ε : ℝ, |ε| = 1 →
      0 ≤ (∑ σ : Λ → Bool, generalIsingWeight Λ J_flip h σ) *
            (∑ τ : Λ → Bool, generalIsingWeight Λ J_base h τ * finSpinProd Λ A τ) +
          ε * ((∑ σ : Λ → Bool, generalIsingWeight Λ J_flip h σ * finSpinProd Λ A σ) *
            (∑ τ : Λ → Bool, generalIsingWeight Λ J_base h τ)) := by
    intro ε hε
    have hcombine :
        (∑ σ : Λ → Bool, generalIsingWeight Λ J_flip h σ) *
          (∑ τ : Λ → Bool, generalIsingWeight Λ J_base h τ * finSpinProd Λ A τ) +
        ε * ((∑ σ : Λ → Bool, generalIsingWeight Λ J_flip h σ * finSpinProd Λ A σ) *
          (∑ τ : Λ → Bool, generalIsingWeight Λ J_base h τ)) =
        ∑ τ : Λ → Bool, ∑ σ : Λ → Bool,
          generalIsingWeight Λ J_flip h σ * generalIsingWeight Λ J_base h τ *
            (finSpinProd Λ A τ + ε * finSpinProd Λ A σ) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun σ _ => by ring)
    rw [hcombine]
    have hreindex : ∀ τ : Λ → Bool,
        (∑ σ : Λ → Bool, generalIsingWeight Λ J_flip h σ * generalIsingWeight Λ J_base h τ *
          (finSpinProd Λ A τ + ε * finSpinProd Λ A σ)) =
        ∑ s : Λ → Bool, generalIsingWeight Λ J_flip h (fun x => s x == τ x) *
          generalIsingWeight Λ J_base h τ *
          (finSpinProd Λ A τ + ε * finSpinProd Λ A (fun x => s x == τ x)) := by
      intro τ
      let e : (Λ → Bool) ≃ (Λ → Bool) :=
        { toFun := fun s x => s x == τ x
          invFun := fun s x => s x == τ x
          left_inv := fun s => funext (fun x => beq_invol_box (s x) (τ x))
          right_inv := fun s => funext (fun x => beq_invol_box (s x) (τ x)) }
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    simp_rw [hreindex]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun s _ => ?_)
    let sExt : Site → ℝ := fun x => if hx : x ∈ Λ then spinVal (s ⟨x, hx⟩) else 1
    have hsExt_abs : ∀ x : Site, |sExt x| = 1 := fun x => by
      dsimp [sExt]; split_ifs; exact abs_spinVal_box _; norm_num
    let J' : Site → Site → ℝ := fun x y => J_base x y + J_flip x y * sExt x * sExt y
    let h' : Site → ℝ := fun x => h x * (1 + sExt x)
    have hJ'_nn : ∀ x y, 0 ≤ J' x y := fun x y => by
      dsimp [J']
      have h1 : |J_flip x y * sExt x * sExt y| = |J_flip x y| := by
        rw [abs_mul, abs_mul, hsExt_abs x, hsExt_abs y, mul_one, mul_one]
      have h2 := neg_abs_le (J_flip x y * sExt x * sExt y)
      linarith [hJ_dom x y]
    have hh'_nn : ∀ x, 0 ≤ h' x := fun x => by
      dsimp [h']
      have h1 : -1 ≤ sExt x := by linarith [(abs_le.mp (hsExt_abs x).le).1]
      exact mul_nonneg (hh_nonneg x) (by linarith)
    have hweight : ∀ τ : Λ → Bool,
        generalIsingWeight Λ J_flip h (fun x => s x == τ x) * generalIsingWeight Λ J_base h τ =
        generalIsingWeight Λ J' h' τ := by
      intro τ
      unfold generalIsingWeight
      rw [← Real.exp_add]
      congr 1
      have hJ_sum :
          (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J_flip x.1 y.1 * spinVal (s x == τ x) * spinVal (s y == τ y)) +
          (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J_base x.1 y.1 * spinVal (τ x) * spinVal (τ y)) =
          (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J' x.1 y.1 * spinVal (τ x) * spinVal (τ y)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [spinVal_beq_box, spinVal_beq_box]
        have hx : sExt x.1 = spinVal (s x) := by dsimp [sExt]; rw [if_pos x.2]
        have hy : sExt y.1 = spinVal (s y) := by dsimp [sExt]; rw [if_pos y.2]
        dsimp [J']; rw [hx, hy]; ring
      have hh_sum :
          (∑ x : Λ, h x.1 * spinVal (s x == τ x)) + (∑ x : Λ, h x.1 * spinVal (τ x)) =
          ∑ x : Λ, h' x.1 * spinVal (τ x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [spinVal_beq_box]
        have hx : sExt x.1 = spinVal (s x) := by dsimp [sExt]; rw [if_pos x.2]
        dsimp [h']; rw [hx]; ring
      linarith
    have hprod : ∀ τ : Λ → Bool,
        finSpinProd Λ A (fun x => s x == τ x) = finSpinProd Λ A s * finSpinProd Λ A τ := by
      intro τ
      unfold finSpinProd
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun x _ => spinVal_beq_box (s x) (τ x))
    have hfactor :
        (∑ τ : Λ → Bool, generalIsingWeight Λ J_flip h (fun x => s x == τ x) *
          generalIsingWeight Λ J_base h τ *
          (finSpinProd Λ A τ + ε * finSpinProd Λ A (fun x => s x == τ x))) =
        (1 + ε * finSpinProd Λ A s) *
          (∑ τ : Λ → Bool, generalIsingWeight Λ J' h' τ * finSpinProd Λ A τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [hweight τ, hprod τ]; ring
    rw [hfactor]
    have hc_nn : 0 ≤ 1 + ε * finSpinProd Λ A s := by
      have habs : |ε * finSpinProd Λ A s| = 1 := by
        rw [abs_mul, hε, abs_finSpinProd_box, mul_one]
      linarith [(abs_le.mp habs.le).1]
    have hG1 := hGriffiths1 J' h' hJ'_nn hh'_nn A
    unfold generalIsingExpect at hG1
    have hZ'_pos : 0 < generalIsingZ Λ J' h' := generalIsingZ_pos_box Λ J' h'
    have hsum_nn : 0 ≤ ∑ τ : Λ → Bool, generalIsingWeight Λ J' h' τ * finSpinProd Λ A τ :=
      (div_nonneg_iff.mp hG1).elim (fun h => h.1) (fun h => by linarith)
    exact mul_nonneg hc_nn hsum_nn
  have h1 := hsign 1 (by norm_num)
  have h2 := hsign (-1) (by norm_num)
  unfold generalIsingExpect generalIsingZ at *
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff₀ hZb hZf]
    linarith
  · rw [div_le_div_iff₀ hZf hZb]
    linarith

/-! ### Part 2: Finite-Box Spin-Flip Identity (Equation (4.5)) -/

/-- **Finite-box spin-flip identity (equation (4.5)):**
Flipping all spins in a finite region `S ⊆ Λ` where the boundary field `h_bdry` vanishes transforms
the coupling `J₁` into `J₂` (flipping every bond crossing `∂S`) and introduces the exact factor
`exp(-2 * h_unif * ∑_{x ∈ S} σ_x)`. Dividing by `Z(J_base, h_tot)` yields
`E[D_{I ∪ J}] = E[D_ℓ] * ⟨exp(-2 h_unif ∑_{x ∈ S} σ_x)⟩^ℓ`, and at `h_unif = 0`,
`E_0[D_{I ∪ J}] = E_0[D_ℓ]`. -/
theorem finBox_spin_flip_identity (Λ S : Finset Site) (J_base J₁ J₂ : Site → Site → ℝ)
    (h_unif : ℝ) (h_bdry : Site → ℝ)
    (hbdry_zero : ∀ x ∈ S, h_bdry x = 0)
    (hJ_flip : ∀ x ∈ Λ, ∀ y ∈ Λ,
      J₁ x y * (if x ∈ S then (-1 : ℝ) else 1) * (if y ∈ S then (-1 : ℝ) else 1) = J₂ x y) :
    let h_tot : Site → ℝ := fun x => h_unif + h_bdry x
    let sumS : (Λ → Bool) → ℝ := fun σ => ∑ x : Λ, if x.1 ∈ S then spinVal (σ x) else 0
    generalIsingZ Λ J₁ h_tot / generalIsingZ Λ J_base h_tot =
      (generalIsingZ Λ J₂ h_tot / generalIsingZ Λ J_base h_tot) *
        generalIsingExpect Λ J₂ h_tot (fun σ => Real.exp (-2 * h_unif * sumS σ)) := by
  intro h_tot sumS
  have hZ2_pos : 0 < generalIsingZ Λ J₂ h_tot := generalIsingZ_pos_box Λ J₂ h_tot
  have hZb_pos : 0 < generalIsingZ Λ J_base h_tot := generalIsingZ_pos_box Λ J_base h_tot
  have hZ1_eq : generalIsingZ Λ J₁ h_tot =
      ∑ σ : Λ → Bool, generalIsingWeight Λ J₂ h_tot σ * Real.exp (-2 * h_unif * sumS σ) := by
    unfold generalIsingZ
    let e : (Λ → Bool) ≃ (Λ → Bool) :=
      { toFun := fun σ x => if x.1 ∈ S then !(σ x) else σ x
        invFun := fun σ x => if x.1 ∈ S then !(σ x) else σ x
        left_inv := fun σ => funext fun x => by dsimp; split_ifs <;> simp
        right_inv := fun σ => funext fun x => by dsimp; split_ifs <;> simp }
    rw [← Fintype.sum_equiv e (fun σ => generalIsingWeight Λ J₁ h_tot (e σ))
      (fun σ => generalIsingWeight Λ J₁ h_tot σ) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold generalIsingWeight
    rw [← Real.exp_add]
    congr 1
    have hJ_eq :
        (∑ x : Λ, ∑ y : Λ, J₁ x.1 y.1 * spinVal (e σ x) * spinVal (e σ y)) =
        (∑ x : Λ, ∑ y : Λ, J₂ x.1 y.1 * spinVal (σ x) * spinVal (σ y)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hx : spinVal (e σ x) = (if x.1 ∈ S then (-1 : ℝ) else 1) * spinVal (σ x) := by
        dsimp [e]; split_ifs <;> simp [spinVal_not]
      have hy : spinVal (e σ y) = (if y.1 ∈ S then (-1 : ℝ) else 1) * spinVal (σ y) := by
        dsimp [e]; split_ifs <;> simp [spinVal_not]
      rw [hx, hy]
      have hJxy := hJ_flip x.1 x.2 y.1 y.2
      calc J₁ x.1 y.1 * ((if x.1 ∈ S then (-1 : ℝ) else 1) * spinVal (σ x)) *
              ((if y.1 ∈ S then (-1 : ℝ) else 1) * spinVal (σ y))
          = (J₁ x.1 y.1 * (if x.1 ∈ S then (-1 : ℝ) else 1) * (if y.1 ∈ S then (-1 : ℝ) else 1)) *
              spinVal (σ x) * spinVal (σ y) := by ring
        _ = J₂ x.1 y.1 * spinVal (σ x) * spinVal (σ y) := by rw [hJxy]
    have hh_eq :
        (∑ x : Λ, h_tot x.1 * spinVal (e σ x)) =
        (∑ x : Λ, h_tot x.1 * spinVal (σ x)) + (-2 * h_unif * sumS σ) := by
      dsimp [sumS]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [e, h_tot]
      by_cases hx : x.1 ∈ S
      · rw [if_pos hx, if_pos hx, hbdry_zero x.1 hx, spinVal_not]; ring
      · rw [if_neg hx, if_neg hx]; ring
    rw [hJ_eq, hh_eq]
    ring
  unfold generalIsingExpect
  rw [hZ1_eq]
  field_simp

/-- Zero-field specialization of `finBox_spin_flip_identity`: at `h_unif = 0`,
`Z(J₁, h_bdry) / Z(J_base, h_bdry) = Z(J₂, h_bdry) / Z(J_base, h_bdry)`. -/
theorem finBox_spin_flip_identity_zero (Λ S : Finset Site) (J_base J₁ J₂ : Site → Site → ℝ)
    (h_bdry : Site → ℝ)
    (hbdry_zero : ∀ x ∈ S, h_bdry x = 0)
    (hJ_flip : ∀ x ∈ Λ, ∀ y ∈ Λ,
      J₁ x y * (if x ∈ S then (-1 : ℝ) else 1) * (if y ∈ S then (-1 : ℝ) else 1) = J₂ x y) :
    generalIsingZ Λ J₁ h_bdry / generalIsingZ Λ J_base h_bdry =
      generalIsingZ Λ J₂ h_bdry / generalIsingZ Λ J_base h_bdry := by
  have h := finBox_spin_flip_identity Λ S J_base J₁ J₂ 0 h_bdry hbdry_zero hJ_flip
  have hexp1 : generalIsingExpect Λ J₂ (fun x => 0 + h_bdry x)
      (fun σ => Real.exp (-2 * 0 * ∑ x : Λ, if x.1 ∈ S then spinVal (σ x) else 0)) = 1 := by
    unfold generalIsingExpect generalIsingZ
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact div_self (generalIsingZ_pos_box Λ J₂ (fun x => 0 + h_bdry x)).ne'
  dsimp only at h
  rw [hexp1, mul_one] at h
  simpa only [zero_add] using h

/-! ### Part 3: Partition-Function Derivatives, Flipped-Bond Monotonicity, and MGF Bound -/

/-- Exact derivative of `t ↦ generalIsingZ Λ J (fun x => h₀ x + t * c x)`. -/
theorem finBox_hasDerivAt_Z (Λ : Finset Site) (J : Site → Site → ℝ) (h₀ c : Site → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => generalIsingZ Λ J (fun x => h₀ x + s * c x))
      (∑ σ : Λ → Bool, generalIsingWeight Λ J (fun x => h₀ x + t * c x) σ *
        (∑ x : Λ, c x.1 * spinVal (σ x))) t := by
  unfold generalIsingZ
  have hterm : ∀ σ : Λ → Bool,
      HasDerivAt (fun s : ℝ => generalIsingWeight Λ J (fun x => h₀ x + s * c x) σ)
        (generalIsingWeight Λ J (fun x => h₀ x + t * c x) σ * (∑ x : Λ, c x.1 * spinVal (σ x))) t := by
    intro σ
    unfold generalIsingWeight
    have hexp_arg : HasDerivAt
        (fun s : ℝ => (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J x.1 y.1 * spinVal (σ x) * spinVal (σ y)) +
          ∑ x : Λ, (h₀ x.1 + s * c x.1) * spinVal (σ x))
        (∑ x : Λ, c x.1 * spinVal (σ x)) t := by
      have hsum : HasDerivAt (fun s : ℝ => ∑ x : Λ, (h₀ x.1 + s * c x.1) * spinVal (σ x))
          (∑ x : Λ, c x.1 * spinVal (σ x)) t := by
        have h1 : ∀ x : Λ, HasDerivAt (fun s : ℝ => (h₀ x.1 + s * c x.1) * spinVal (σ x))
            (c x.1 * spinVal (σ x)) t := fun x => by
          have ha : HasDerivAt (fun s : ℝ => h₀ x.1 + s * c x.1) (c x.1) t := by
            simpa using (hasDerivAt_const t (h₀ x.1)).fun_add ((hasDerivAt_id t).mul_const (c x.1))
          exact ha.mul_const (spinVal (σ x))
        simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => h1 x)
      simpa using (hasDerivAt_const t ((1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J x.1 y.1 * spinVal (σ x) * spinVal (σ y)))).fun_add hsum
    exact hexp_arg.exp
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)

/-- Exact derivative of `t ↦ log (generalIsingZ Λ J (fun x => h₀ x + t * c x))`:
equals `⟨∑_{x ∈ Λ} c_x σ_x⟩_{J, h₀ + t c}`. -/
theorem finBox_hasDerivAt_log_Z (Λ : Finset Site) (J : Site → Site → ℝ) (h₀ c : Site → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (generalIsingZ Λ J (fun x => h₀ x + s * c x)))
      (generalIsingExpect Λ J (fun x => h₀ x + t * c x) (fun σ => ∑ x : Λ, c x.1 * spinVal (σ x))) t := by
  have hZ_pos : generalIsingZ Λ J (fun x => h₀ x + t * c x) ≠ 0 :=
    (generalIsingZ_pos_box Λ J _).ne'
  simpa [generalIsingExpect] using (finBox_hasDerivAt_Z Λ J h₀ c t).log hZ_pos

/-- **Field monotonicity of flipped-bond expectations (Section 4.1):**
For any finite box `Λ`, ferromagnetic coupling `J_base ≥ 0`, flipped coupling `|J_flip| ≤ J_base`,
nonnegative boundary field `h₀ ≥ 0`, and nonnegative direction `c ≥ 0`, the ratio
`t ↦ Z(J_flip, h₀ + t c) / Z(J_base, h₀ + t c)` is strictly positive and antitone on `[0, ∞)`. -/
theorem finBox_flipped_ratio_antitone (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ)
    (h₀ c : Site → ℝ)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh₀_nonneg : ∀ x, 0 ≤ h₀ x)
    (hc_nonneg : ∀ x, 0 ≤ c x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A)) :
    AntitoneOn (fun t : ℝ =>
      generalIsingZ Λ J_flip (fun x => h₀ x + t * c x) /
      generalIsingZ Λ J_base (fun x => h₀ x + t * c x)) (Set.Ici (0 : ℝ)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log (generalIsingZ Λ J_flip (fun x => h₀ x + t * c x)) -
    Real.log (generalIsingZ Λ J_base (fun x => h₀ x + t * c x))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (generalIsingExpect Λ J_flip (fun x => h₀ x + t * c x) (fun σ => ∑ x : Λ, c x.1 * spinVal (σ x)) -
       generalIsingExpect Λ J_base (fun x => h₀ x + t * c x) (fun σ => ∑ x : Λ, c x.1 * spinVal (σ x))) t :=
    fun t => (finBox_hasDerivAt_log_Z Λ J_flip h₀ c t).sub (finBox_hasDerivAt_log_Z Λ J_base h₀ c t)
  have hg_nonpos : ∀ t ∈ Set.Ici (0 : ℝ), deriv g t ≤ 0 := by
    intro t ht
    rw [(hg_deriv t).deriv]
    have ht_nn : 0 ≤ t := Set.mem_Ici.mp ht
    have hh_nn : ∀ x, 0 ≤ h₀ x + t * c x := fun x => add_nonneg (hh₀_nonneg x) (mul_nonneg ht_nn (hc_nonneg x))
    have hexpand : ∀ (J : Site → Site → ℝ),
        generalIsingExpect Λ J (fun x => h₀ x + t * c x) (fun σ => ∑ x : Λ, c x.1 * spinVal (σ x)) =
          ∑ x : Λ, c x.1 * generalIsingExpect Λ J (fun x => h₀ x + t * c x) (finSpinProd Λ {x}) := by
      intro J
      unfold generalIsingExpect finSpinProd
      simp only [Finset.prod_singleton, Finset.mul_sum, mul_div_assoc', ← Finset.sum_div]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [hexpand J_flip, hexpand J_base, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun x _ => ?_
    rw [← mul_sub]
    have hgin := ginibre_flipped_bonds_box Λ J_base J_flip (fun x => h₀ x + t * c x)
      hJ_nonneg hJ_dom hh_nn hGriffiths1 {x}
    have hle := (abs_le.mp hgin).2
    exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg x.1) (sub_nonpos.mpr hle)
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => hg_nonpos t (interior_subset ht))
  intro s hs t ht hst
  have hle : g t ≤ g s := hg_anti hs ht hst
  have hre : ∀ r : ℝ, Real.exp (g r) =
      generalIsingZ Λ J_flip (fun x => h₀ x + r * c x) /
      generalIsingZ Λ J_base (fun x => h₀ x + r * c x) := by
    intro r
    dsimp [g]
    rw [Real.exp_sub, Real.exp_log (generalIsingZ_pos_box Λ J_flip _),
      Real.exp_log (generalIsingZ_pos_box Λ J_base _)]
  dsimp only
  rw [← hre t, ← hre s]
  exact Real.exp_le_exp.mpr hle

/-- **Pointwise lower bound for flipped-bond ratio:**
If `J_flip x y = J_base x y` outside a finite set of bonds `E_flip` (pairs in `Λ × Λ`), then
`Z(J_flip, h) / Z(J_base, h) ≥ exp(-(1/2) ∑_{(x,y) ∈ Λ×Λ} |J_base x y - J_flip x y|) > 0`
uniformly in `h` and `Λ`! -/
theorem finBox_flipped_ratio_pos_lower (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ) (h : Site → ℝ)
    (M : ℝ) (hM : (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, |J_base x.1 y.1 - J_flip x.1 y.1| ≤ M) :
    Real.exp (-M) ≤ generalIsingZ Λ J_flip h / generalIsingZ Λ J_base h := by
  have hZb_pos : 0 < generalIsingZ Λ J_base h := generalIsingZ_pos_box Λ J_base h
  rw [le_div_iff₀ hZb_pos]
  unfold generalIsingZ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  unfold generalIsingWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdiff :
      (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J_base x.1 y.1 * spinVal (σ x) * spinVal (σ y)) -
      (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J_flip x.1 y.1 * spinVal (σ x) * spinVal (σ y)) ≤ M := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    calc (1 / 2 : ℝ) * ∑ x : Λ, ((∑ y : Λ, J_base x.1 y.1 * spinVal (σ x) * spinVal (σ y)) -
            ∑ y : Λ, J_flip x.1 y.1 * spinVal (σ x) * spinVal (σ y))
        = (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, (J_base x.1 y.1 - J_flip x.1 y.1) * spinVal (σ x) * spinVal (σ y) := by
          congr 1; refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, |J_base x.1 y.1 - J_flip x.1 y.1| := by
          gcongr with x _ y _
          calc (J_base x.1 y.1 - J_flip x.1 y.1) * spinVal (σ x) * spinVal (σ y)
              ≤ |(J_base x.1 y.1 - J_flip x.1 y.1) * spinVal (σ x) * spinVal (σ y)| := le_abs_self _
            _ = |J_base x.1 y.1 - J_flip x.1 y.1| := by
                rw [abs_mul, abs_mul, abs_spinVal_box, abs_spinVal_box, mul_one, mul_one]
      _ ≤ M := hM
  linarith

/-- **Ginibre upper bound on linear observable `X = ∑ w_x σ_x` (`finBox_meanX_upper_ginibre`):** -/
theorem finBox_meanX_upper_ginibre (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ) (h w : Site → ℝ)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A)) :
    generalIsingExpect Λ J_flip h (fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)) ≤
      generalIsingExpect Λ J_base h (fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)) := by
  have hexpand : ∀ (J : Site → Site → ℝ),
      generalIsingExpect Λ J h (fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)) =
        ∑ x : Λ, w x.1 * generalIsingExpect Λ J h (finSpinProd Λ {x}) := by
    intro J
    unfold generalIsingExpect finSpinProd
    simp only [Finset.prod_singleton, Finset.mul_sum, mul_div_assoc', ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hexpand J_flip, hexpand J_base]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    ((abs_le.mp (ginibre_flipped_bonds_box Λ J_base J_flip h hJ_nonneg hJ_dom hh_nonneg hGriffiths1 {x})).2)
    (hw_nonneg x.1)

/-! ### Part 4: Power-Series Ginibre, Cosh Moment Bound, and MGF Field-Shift Bound -/

/-- Any tuple product of Ising spins `∏_{i : Fin k} σ_{f i}` equals `finSpinProd Λ A σ` for
the odd-multiplicity subset `A = {x ∈ Λ | Odd #{i | f i = x}}`. -/
private lemma prod_spinVal_eq_finSpinProd (Λ : Finset Site) {k : ℕ} (f : Fin k → Λ) :
    ∃ A : Finset Λ, ∀ σ : Λ → Bool, (∏ i : Fin k, spinVal (σ (f i))) = finSpinProd Λ A σ := by
  let A : Finset Λ := Finset.univ.filter fun x => Odd (Finset.univ.filter fun i : Fin k => f i = x).card
  refine ⟨A, fun σ => ?_⟩
  have hfib : (∏ i : Fin k, spinVal (σ (f i))) =
      ∏ x : Λ, (spinVal (σ x)) ^ (Finset.univ.filter fun i : Fin k => f i = x).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun x _ => ?_
    have heq : ∏ i ∈ Finset.univ.filter (fun i : Fin k => f i = x), spinVal (σ (f i)) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin k => f i = x), spinVal (σ x) :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [heq, Finset.prod_const]
  rw [hfib]
  have hpow : ∀ (b : Bool) (m : ℕ), spinVal b ^ m = if Odd m then spinVal b else 1 := by
    intro b m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      by_cases hm : Odd m
      · have hnot : ¬ Odd (m + 1) := by
          obtain ⟨r, rfl⟩ := hm; intro ⟨s, hs⟩; omega
        rw [if_pos hm, if_neg hnot, ← sq, spinVal_sq]
      · have hodd : Odd (m + 1) := by
          obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hm; exact ⟨r, by omega⟩
        rw [if_neg hm, if_pos hodd, one_mul]
  simp_rw [hpow]
  unfold finSpinProd
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- Power-moment Ginibre & Griffiths I inequality for `X(σ) = ∑ w_x σ_x` (`w ≥ 0`):
for every `k : ℕ`, `|⟨X^k⟩_flip| ≤ ⟨X^k⟩_base` and `0 ≤ ⟨X^k⟩_base`. -/
theorem finBox_pow_ginibre (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ) (h w : Site → ℝ)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A))
    (k : ℕ) :
    let X : (Λ → Bool) → ℝ := fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)
    |generalIsingExpect Λ J_flip h (fun σ => X σ ^ k)| ≤
      generalIsingExpect Λ J_base h (fun σ => X σ ^ k) ∧
    0 ≤ generalIsingExpect Λ J_base h (fun σ => X σ ^ k) := by
  intro X
  have hexp_pow : ∀ (J : Site → Site → ℝ),
      generalIsingExpect Λ J h (fun σ => X σ ^ k) =
        ∑ f : Fin k → Λ, (∏ i : Fin k, w (f i).1) *
          generalIsingExpect Λ J h (fun σ => ∏ i : Fin k, spinVal (σ (f i))) := by
    intro J
    have hXpow : ∀ σ : Λ → Bool,
        X σ ^ k = ∑ f : Fin k → Λ, (∏ i : Fin k, w (f i).1) * (∏ i : Fin k, spinVal (σ (f i))) := by
      intro σ
      dsimp [X]
      have hcard : k = (Finset.univ : Finset (Fin k)).card := by simp
      have hprod_eq : (∑ x : Λ, w x.1 * spinVal (σ x)) ^ k =
          ∏ _i : Fin k, ∑ x : Λ, w x.1 * spinVal (σ x) := by
        conv_lhs => rw [hcard, ← Finset.prod_const]
      change (∑ x : Λ, w x.1 * spinVal (σ x)) ^ k = _
      rw [hprod_eq, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hXpow]
    unfold generalIsingExpect
    simp only [Finset.mul_sum, mul_div_assoc', ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => by ring
  rw [hexp_pow J_flip, hexp_pow J_base]
  constructor
  · calc |∑ f : Fin k → Λ, (∏ i : Fin k, w (f i).1) *
            generalIsingExpect Λ J_flip h (fun σ => ∏ i : Fin k, spinVal (σ (f i)))|
        ≤ ∑ f : Fin k → Λ, |(∏ i : Fin k, w (f i).1) *
            generalIsingExpect Λ J_flip h (fun σ => ∏ i : Fin k, spinVal (σ (f i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : Fin k → Λ, (∏ i : Fin k, w (f i).1) *
            generalIsingExpect Λ J_base h (fun σ => ∏ i : Fin k, spinVal (σ (f i))) := by
          refine Finset.sum_le_sum fun f _ => ?_
          have hprod_nn : 0 ≤ ∏ i : Fin k, w (f i).1 :=
            Finset.prod_nonneg fun i _ => hw_nonneg (f i).1
          rw [abs_mul, abs_of_nonneg hprod_nn]
          obtain ⟨A, hA⟩ := prod_spinVal_eq_finSpinProd Λ f
          have hfun : (fun σ => ∏ i : Fin k, spinVal (σ (f i))) = finSpinProd Λ A := funext hA
          rw [hfun]
          exact mul_le_mul_of_nonneg_left
            (ginibre_flipped_bonds_box Λ J_base J_flip h hJ_nonneg hJ_dom hh_nonneg hGriffiths1 A)
            hprod_nn
  · refine Finset.sum_nonneg fun f _ => ?_
    have hprod_nn : 0 ≤ ∏ i : Fin k, w (f i).1 :=
      Finset.prod_nonneg fun i _ => hw_nonneg (f i).1
    obtain ⟨A, hA⟩ := prod_spinVal_eq_finSpinProd Λ f
    have hfun : (fun σ => ∏ i : Fin k, spinVal (σ (f i))) = finSpinProd Λ A := funext hA
    rw [hfun]
    exact mul_nonneg hprod_nn (hGriffiths1 J_base h hJ_nonneg hh_nonneg A)

/-- Elementary real inequality used in Proposition 4.2 Step 4:
`z^2 * cosh (3 * z) ≤ 2 * cosh (4 * z)` for all `z : ℝ`. -/
theorem sq_mul_cosh_three_le_two_cosh_four (z : ℝ) :
    z ^ 2 * Real.cosh (3 * z) ≤ 2 * Real.cosh (4 * z) := by
  have hpos : ∀ y : ℝ, 0 ≤ y → y ^ 2 * Real.cosh (3 * y) ≤ 2 * Real.cosh (4 * y) := by
    intro y hy
    have hsq_le_exp : y ^ 2 ≤ Real.exp y := by
      have h3 : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
        simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hy 4
      have hpoly : y ^ 2 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
        have : 0 ≤ y * (y - 3 / 2) ^ 2 + (3 / 4 : ℝ) * y + 6 := by positivity
        linarith
      linarith
    have he1 : y ^ 2 * Real.exp (3 * y) ≤ Real.exp (4 * y) := by
      have : Real.exp (4 * y) = Real.exp y * Real.exp (3 * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq_le_exp (Real.exp_pos _).le
    have he2 : y ^ 2 * Real.exp (-(3 * y)) ≤ Real.exp (4 * y) := by
      have : Real.exp (-(3 * y)) ≤ Real.exp (3 * y) := Real.exp_le_exp.mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left this (sq_nonneg y)).trans he1
    rw [Real.cosh_eq, Real.cosh_eq]
    have h4nn : 0 < Real.exp (-(4 * y)) := Real.exp_pos _
    linarith
  by_cases hz : 0 ≤ z
  · exact hpos z hz
  · have h := hpos (-z) (by linarith)
    simpa [Real.cosh_neg] using h

/-- Power series for `Real.cosh x`: `HasSum (fun m : ℕ => x ^ (2 * m) / ((2 * m).factorial : ℝ)) (Real.cosh x)`. -/
private lemma hasSum_cosh (x : ℝ) :
    HasSum (fun m : ℕ => x ^ (2 * m) / ((2 * m).factorial : ℝ)) (Real.cosh x) := by
  have hpos : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x)
  have hneg : HasSum (fun k : ℕ => (-x) ^ k / (k.factorial : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x))
  have havg : HasSum (fun k : ℕ => (x ^ k / (k.factorial : ℝ) + (-x) ^ k / (k.factorial : ℝ)) / 2)
      (Real.cosh x) := by
    rw [Real.cosh_eq]
    exact (hpos.add hneg).div_const 2
  have hterm : ∀ k : ℕ, (x ^ k / (k.factorial : ℝ) + (-x) ^ k / (k.factorial : ℝ)) / 2 =
      if Even k then x ^ k / (k.factorial : ℝ) else 0 := by
    intro k
    by_cases hk : Even k
    · rw [if_pos hk, hk.neg_pow]; ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rw [if_neg hk, hodd.neg_pow]; ring
  simp_rw [hterm] at havg
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
  have hzero : ∀ k ∉ Set.range (fun m : ℕ => 2 * m),
      (if Even k then x ^ k / (k.factorial : ℝ) else 0) = 0 := by
    intro k hk
    have hnot : ¬ Even k := fun ⟨m, hm⟩ => hk ⟨m, by dsimp; omega⟩
    rw [if_neg hnot]
  have hcomp := (Function.Injective.hasSum_iff hinj hzero).mpr havg
  refine hcomp.congr_fun fun m => ?_
  dsimp only [Function.comp_apply]
  rw [if_pos (even_two_mul m)]

/-- **Finite-box Ginibre domination for `X^2 cosh (a X)` (Proposition 4.2 Step 4a–4b):** -/
theorem finBox_coshMoment_le_unflipped (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ)
    (h w : Site → ℝ) (a : ℝ)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A)) :
    let X : (Λ → Bool) → ℝ := fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)
    generalIsingExpect Λ J_flip h (fun σ => X σ ^ 2 * Real.cosh (a * X σ)) ≤
      generalIsingExpect Λ J_base h (fun σ => X σ ^ 2 * Real.cosh (a * X σ)) := by
  intro X
  have hhas : ∀ (J : Site → Site → ℝ),
      HasSum (fun m : ℕ => (a ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          generalIsingExpect Λ J h (fun σ => X σ ^ (2 * m + 2)))
        (generalIsingExpect Λ J h (fun σ => X σ ^ 2 * Real.cosh (a * X σ))) := by
    intro J
    unfold generalIsingExpect
    have hsum_σ : ∀ σ : Λ → Bool,
        HasSum (fun m : ℕ =>
          generalIsingWeight Λ J h σ * (a ^ (2 * m) / ((2 * m).factorial : ℝ)) * X σ ^ (2 * m + 2))
          (generalIsingWeight Λ J h σ * (X σ ^ 2 * Real.cosh (a * X σ))) := by
      intro σ
      have h1 := ((hasSum_cosh (a * X σ)).mul_left (X σ ^ 2)).mul_left (generalIsingWeight Λ J h σ)
      refine h1.congr_fun fun m => ?_
      rw [mul_pow, pow_add]
      ring
    have hfin := (hasSum_sum fun σ (_ : σ ∈ Finset.univ) => hsum_σ σ).div_const (generalIsingZ Λ J h)
    refine hfin.congr_fun fun m => ?_
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by ring
  refine hasSum_le (fun m => ?_) (hhas J_flip) (hhas J_base)
  have hc_nn : 0 ≤ a ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    have ha : 0 ≤ a ^ (2 * m) := by rw [pow_mul]; positivity
    positivity
  have hgin := (finBox_pow_ginibre Λ J_base J_flip h w hJ_nonneg hJ_dom hh_nonneg hw_nonneg hGriffiths1 (2 * m + 2)).1
  exact mul_le_mul_of_nonneg_left (le_of_abs_le hgin) hc_nn

/-- **Finite-box Griffiths I comparison `E[cosh (b X)] ≤ E[exp (b X)]` for `b ≥ 0` (Proposition 4.2 Step 4d):** -/
theorem finBox_cosh_le_exp_of_griffiths1 (Λ : Finset Site) (J_base : Site → Site → ℝ)
    (h w : Site → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A)) :
    let X : (Λ → Bool) → ℝ := fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)
    generalIsingExpect Λ J_base h (fun σ => Real.cosh (b * X σ)) ≤
      generalIsingExpect Λ J_base h (fun σ => Real.exp (b * X σ)) := by
  intro X
  have hhas_exp : HasSum (fun k : ℕ => (b ^ k / (k.factorial : ℝ)) *
      generalIsingExpect Λ J_base h (fun σ => X σ ^ k))
      (generalIsingExpect Λ J_base h (fun σ => Real.exp (b * X σ))) := by
    unfold generalIsingExpect
    have hσ : ∀ σ : Λ → Bool,
        HasSum (fun k : ℕ => generalIsingWeight Λ J_base h σ * (b ^ k / (k.factorial : ℝ)) * X σ ^ k)
          (generalIsingWeight Λ J_base h σ * Real.exp (b * X σ)) := by
      intro σ
      have hexp_s : HasSum (fun k : ℕ => (b * X σ) ^ k / (k.factorial : ℝ)) (Real.exp (b * X σ)) := by
        simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
      have h1 := hexp_s.mul_left (generalIsingWeight Λ J_base h σ)
      refine h1.congr_fun fun k => ?_
      rw [mul_pow]; ring
    have hfin := (hasSum_sum fun σ (_ : σ ∈ Finset.univ) => hσ σ).div_const (generalIsingZ Λ J_base h)
    refine hfin.congr_fun fun k => ?_
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hhas_cosh : HasSum (fun k : ℕ => if Even k then
      (b ^ k / (k.factorial : ℝ)) * generalIsingExpect Λ J_base h (fun σ => X σ ^ k) else 0)
      (generalIsingExpect Λ J_base h (fun σ => Real.cosh (b * X σ))) := by
    have hsub : HasSum (fun m : ℕ => (b ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        generalIsingExpect Λ J_base h (fun σ => X σ ^ (2 * m)))
        (generalIsingExpect Λ J_base h (fun σ => Real.cosh (b * X σ))) := by
      unfold generalIsingExpect
      have hσ : ∀ σ : Λ → Bool,
          HasSum (fun m : ℕ => generalIsingWeight Λ J_base h σ *
              (b ^ (2 * m) / ((2 * m).factorial : ℝ)) * X σ ^ (2 * m))
            (generalIsingWeight Λ J_base h σ * Real.cosh (b * X σ)) := by
        intro σ
        have h1 := (hasSum_cosh (b * X σ)).mul_left (generalIsingWeight Λ J_base h σ)
        refine h1.congr_fun fun m => ?_
        rw [mul_pow]; ring
      have hfin := (hasSum_sum fun σ (_ : σ ∈ Finset.univ) => hσ σ).div_const (generalIsingZ Λ J_base h)
      refine hfin.congr_fun fun m => ?_
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => by ring
    have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a c h => by dsimp at h; omega
    have hzero : ∀ k ∉ Set.range (fun m : ℕ => 2 * m),
        (if Even k then (b ^ k / (k.factorial : ℝ)) *
          generalIsingExpect Λ J_base h (fun σ => X σ ^ k) else 0) = 0 := by
      intro k hk
      have hnot : ¬ Even k := fun ⟨m, hm⟩ => hk ⟨m, by dsimp; omega⟩
      rw [if_neg hnot]
    rw [← Function.Injective.hasSum_iff hinj hzero]
    refine hsub.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    rw [if_pos (even_two_mul m)]
  refine hasSum_le (fun k => ?_) hhas_cosh hhas_exp
  by_cases hk : Even k
  · rw [if_pos hk]
  · rw [if_neg hk]
    have hmom_nn := (finBox_pow_ginibre Λ J_base J_base h w hJ_nonneg
      (fun x y => by rw [abs_of_nonneg (hJ_nonneg x y)]) hh_nonneg hw_nonneg hGriffiths1 k).2
    exact mul_nonneg (div_nonneg (pow_nonneg hb k) (Nat.cast_nonneg _)) hmom_nn

/-- **Finite-box field-shift MGF bound (Proposition 4.2 Step 4e):**
For `X(σ) = ∑ w_x σ_x` (`w ≥ 0`) and `T ≥ 0`, if `h x + t * w x ≤ h_max x` for all `t ∈ [0, T]`
and Griffiths II holds (increasing nonnegative site fields increases `⟨σ_x⟩`), then
`E_{J_base, h}[exp(T * X)] ≤ exp(T * ∑_{x ∈ Λ} w_x ⟨σ_x⟩_{J_base, h_max})`. -/
theorem finBox_exp_mgf_bound (Λ : Finset Site) (J_base : Site → Site → ℝ)
    (h h_max w : Site → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hdom : ∀ x ∈ Λ, h x + T * w x ≤ h_max x)
    (hGriffiths2_mag : ∀ (h₁ h₂ : Site → ℝ), (∀ x, 0 ≤ h₁ x) → (∀ x, h₁ x ≤ h₂ x) →
      ∀ x : Λ, generalIsingExpect Λ J_base h₁ (finSpinProd Λ {x}) ≤
        generalIsingExpect Λ J_base h₂ (finSpinProd Λ {x})) :
    let X : (Λ → Bool) → ℝ := fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)
    generalIsingExpect Λ J_base h (fun σ => Real.exp (T * X σ)) ≤
      Real.exp (T * ∑ x : Λ, w x.1 * generalIsingExpect Λ J_base h_max (finSpinProd Λ {x})) := by
  intro X
  let M : ℝ → ℝ := fun t =>
    Real.log (generalIsingZ Λ J_base (fun x => h x + t * w x)) -
    Real.log (generalIsingZ Λ J_base h)
  have hM0 : M 0 = 0 := by
    dsimp [M]; simp
  have hM_deriv : ∀ t : ℝ, HasDerivAt M
      (generalIsingExpect Λ J_base (fun x => h x + t * w x) X) t := by
    intro t
    simpa [M, X] using (finBox_hasDerivAt_log_Z Λ J_base h w t).sub_const (Real.log (generalIsingZ Λ J_base h))
  set B : ℝ := ∑ x : Λ, w x.1 * generalIsingExpect Λ J_base h_max (finSpinProd Λ {x})
  have hM_deriv_le : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv M t ≤ B := by
    intro t ht
    rw [(hM_deriv t).deriv]
    have hexpand : generalIsingExpect Λ J_base (fun x => h x + t * w x) X =
        ∑ x : Λ, w x.1 * generalIsingExpect Λ J_base (fun x => h x + t * w x) (finSpinProd Λ {x}) := by
      unfold generalIsingExpect finSpinProd
      dsimp [X]
      simp only [Finset.prod_singleton, Finset.mul_sum, mul_div_assoc', ← Finset.sum_div]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [hexpand]
    -- Extend `h_max` outside `Λ` so `h x + t * w x ≤ h_max' x` everywhere on `Site`
    let h_max' : Site → ℝ := fun x => if x ∈ Λ then h_max x else h x + t * w x
    have hmax'_eq : ∀ x : Λ,
        generalIsingExpect Λ J_base h_max' (finSpinProd Λ {x}) =
        generalIsingExpect Λ J_base h_max (finSpinProd Λ {x}) := by
      intro x
      unfold generalIsingExpect generalIsingZ generalIsingWeight
      have hwt : ∀ σ : Λ → Bool,
          (∑ y : Λ, h_max' y.1 * spinVal (σ y)) = ∑ y : Λ, h_max y.1 * spinVal (σ y) :=
        fun σ => Finset.sum_congr rfl fun y _ => by dsimp [h_max']; rw [if_pos y.2]
      simp_rw [hwt]
    have h1_nn : ∀ x, 0 ≤ h x + t * w x := fun x => add_nonneg (hh_nonneg x) (mul_nonneg ht.1 (hw_nonneg x))
    have h1_le : ∀ x, h x + t * w x ≤ h_max' x := fun x => by
      dsimp [h_max']
      split_ifs with hx
      · have htw : t * w x ≤ T * w x := mul_le_mul_of_nonneg_right ht.2 (hw_nonneg x)
        linarith [hdom x hx]
      · exact le_rfl
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg x.1)
    rw [← hmax'_eq x]
    exact hGriffiths2_mag _ h_max' h1_nn h1_le x
  have hMT_le : M T ≤ T * B := by
    have hanti : AntitoneOn (fun t : ℝ => M t - t * B) (Set.Icc (0 : ℝ) T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t _ => ((hM_deriv t).fun_sub ((hasDerivAt_id t).mul_const B)).continuousAt.continuousWithinAt)
        (fun t _ => ((hM_deriv t).fun_sub ((hasDerivAt_id t).mul_const B)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have hd : HasDerivAt (fun s : ℝ => M s - s * B) (deriv M t - B) t := by
        rw [(hM_deriv t).deriv]
        simpa using (hM_deriv t).fun_sub ((hasDerivAt_id t).mul_const B)
      rw [hd.deriv]
      linarith [hM_deriv_le t (interior_subset ht)]
    have h0 := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
    dsimp only at h0
    rw [hM0, zero_mul, sub_zero] at h0
    linarith
  have hexp_eq : Real.exp (M T) = generalIsingExpect Λ J_base h (fun σ => Real.exp (T * X σ)) := by
    dsimp [M]
    rw [Real.exp_sub, Real.exp_log (generalIsingZ_pos_box Λ J_base _),
      Real.exp_log (generalIsingZ_pos_box Λ J_base h)]
    unfold generalIsingExpect generalIsingZ
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold generalIsingWeight
    rw [← Real.exp_add]
    congr 1
    dsimp [X]
    have hsum : (∑ x ∈ Λ.attach, (h x.1 + T * w x.1) * spinVal (σ x)) =
        (∑ x ∈ Λ.attach, h x.1 * spinVal (σ x)) + T * (∑ x ∈ Λ.attach, w x.1 * spinVal (σ x)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    change (1 / 2 : ℝ) * (∑ x ∈ Λ.attach, ∑ y ∈ Λ.attach, J_base x.1 y.1 * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Λ.attach, (h x.1 + T * w x.1) * spinVal (σ x)) = _
    rw [hsum]; ring
  rw [← hexp_eq]
  exact Real.exp_le_exp.mpr hMT_le

/-- **Complete finite-box `finBox_coshMoment_bound` (Proposition 4.2 Step 4):**
Combining power-series Ginibre, `z^2 cosh(3z) ≤ 2 cosh(4z)`, Griffiths I, and the MGF field-shift
bound gives `⟨X^2 cosh(2u X)⟩_flip ≤ 2 A^2 exp((4 / A) ∑ w_x ⟨σ_x⟩_{h_max})` whenever
`0 < A`, `0 ≤ u`, `u * A ≤ 3 / 2`, and `h x + (4 / A) * w x ≤ h_max x` on `Λ`. -/
theorem finBox_coshMoment_bound (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ)
    (h h_max w : Site → ℝ) {u A : ℝ}
    (hA : 0 < A) (hu : 0 ≤ u) (huA : u * A ≤ 3 / 2)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hdom : ∀ x ∈ Λ, h x + (4 / A) * w x ≤ h_max x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ S : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ S))
    (hGriffiths2_mag : ∀ (h₁ h₂ : Site → ℝ), (∀ x, 0 ≤ h₁ x) → (∀ x, h₁ x ≤ h₂ x) →
      ∀ x : Λ, generalIsingExpect Λ J_base h₁ (finSpinProd Λ {x}) ≤
        generalIsingExpect Λ J_base h₂ (finSpinProd Λ {x})) :
    let X : (Λ → Bool) → ℝ := fun σ => ∑ x : Λ, w x.1 * spinVal (σ x)
    generalIsingExpect Λ J_flip h (fun σ => X σ ^ 2 * Real.cosh (2 * u * X σ)) ≤
      2 * A ^ 2 * Real.exp ((4 / A) * ∑ x : Λ, w x.1 * generalIsingExpect Λ J_base h_max (finSpinProd Λ {x})) := by
  intro X
  have hstep1 := finBox_coshMoment_le_unflipped Λ J_base J_flip h w (2 * u)
    hJ_nonneg hJ_dom hh_nonneg hw_nonneg hGriffiths1
  have hpt : ∀ σ : Λ → Bool,
      X σ ^ 2 * Real.cosh (2 * u * X σ) ≤ 2 * A ^ 2 * Real.cosh ((4 / A) * X σ) := by
    intro σ
    set z : ℝ := |X σ| / A
    have hz_nn : 0 ≤ z := div_nonneg (abs_nonneg _) hA.le
    have hcosh_le : Real.cosh (2 * u * X σ) ≤ Real.cosh (3 * z) := by
      rw [← Real.cosh_abs (2 * u * X σ)]
      have harg : |2 * u * X σ| ≤ 3 * z := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * u)]
        dsimp [z]
        have h1 : 2 * u * A ≤ 3 := by linarith
        calc 2 * u * |X σ| = (2 * u * A) * (|X σ| / A) := by field_simp
          _ ≤ 3 * (|X σ| / A) := mul_le_mul_of_nonneg_right h1 hz_nn
      -- `cosh` is monotone on `[0, ∞)`
      rw [Real.cosh_eq, Real.cosh_eq]
      have h0 : 0 ≤ |2 * u * X σ| := abs_nonneg _
      have he1 : Real.exp |2 * u * X σ| ≤ Real.exp (3 * z) := Real.exp_le_exp.mpr harg
      have hdiff : (Real.exp (3 * z) - Real.exp |2 * u * X σ|) *
          (1 - Real.exp (-(3 * z + |2 * u * X σ|))) ≥ 0 := by
        refine mul_nonneg (by linarith) ?_
        have : Real.exp (-(3 * z + |2 * u * X σ|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have halg : (Real.exp (3 * z) + Real.exp (-(3 * z))) -
          (Real.exp |2 * u * X σ| + Real.exp (-|2 * u * X σ|)) =
          (Real.exp (3 * z) - Real.exp |2 * u * X σ|) *
          (1 - Real.exp (-(3 * z + |2 * u * X σ|))) := by
        have h1 : Real.exp (3 * z) * Real.exp (-(3 * z + |2 * u * X σ|)) = Real.exp (-|2 * u * X σ|) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp |2 * u * X σ| * Real.exp (-(3 * z + |2 * u * X σ|)) = Real.exp (-(3 * z)) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      linarith
    have hsq_eq : X σ ^ 2 = A ^ 2 * z ^ 2 := by
      dsimp [z]; rw [div_pow, sq_abs]; field_simp
    have h4z : Real.cosh (4 * z) = Real.cosh ((4 / A) * X σ) := by
      dsimp [z]
      rw [← Real.cosh_abs ((4 / A) * X σ), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / A)]
      congr 1; ring
    calc X σ ^ 2 * Real.cosh (2 * u * X σ)
        ≤ X σ ^ 2 * Real.cosh (3 * z) := mul_le_mul_of_nonneg_left hcosh_le (sq_nonneg _)
      _ = A ^ 2 * (z ^ 2 * Real.cosh (3 * z)) := by rw [hsq_eq]; ring
      _ ≤ A ^ 2 * (2 * Real.cosh (4 * z)) :=
          mul_le_mul_of_nonneg_left (sq_mul_cosh_three_le_two_cosh_four z) (sq_nonneg A)
      _ = 2 * A ^ 2 * Real.cosh ((4 / A) * X σ) := by rw [h4z]; ring
  have hstep2 : generalIsingExpect Λ J_base h (fun σ => X σ ^ 2 * Real.cosh (2 * u * X σ)) ≤
      2 * A ^ 2 * generalIsingExpect Λ J_base h (fun σ => Real.cosh ((4 / A) * X σ)) := by
    unfold generalIsingExpect
    have hZb_pos : 0 < generalIsingZ Λ J_base h := generalIsingZ_pos_box Λ J_base h
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) hZb_pos.le
    have hw_nn : 0 ≤ generalIsingWeight Λ J_base h σ := (Real.exp_pos _).le
    calc generalIsingWeight Λ J_base h σ * (X σ ^ 2 * Real.cosh (2 * u * X σ))
        ≤ generalIsingWeight Λ J_base h σ * (2 * A ^ 2 * Real.cosh ((4 / A) * X σ)) :=
          mul_le_mul_of_nonneg_left (hpt σ) hw_nn
      _ = 2 * A ^ 2 * (generalIsingWeight Λ J_base h σ * Real.cosh ((4 / A) * X σ)) := by ring
  have hstep3 := finBox_cosh_le_exp_of_griffiths1 Λ J_base h w (by positivity : 0 ≤ 4 / A)
    hJ_nonneg hh_nonneg hw_nonneg hGriffiths1
  have hstep4 := finBox_exp_mgf_bound Λ J_base h h_max w (by positivity : 0 ≤ 4 / A)
    hh_nonneg hw_nonneg hdom hGriffiths2_mag
  calc generalIsingExpect Λ J_flip h (fun σ => X σ ^ 2 * Real.cosh (2 * u * X σ))
      ≤ generalIsingExpect Λ J_base h (fun σ => X σ ^ 2 * Real.cosh (2 * u * X σ)) := hstep1
    _ ≤ 2 * A ^ 2 * generalIsingExpect Λ J_base h (fun σ => Real.cosh ((4 / A) * X σ)) := hstep2
    _ ≤ 2 * A ^ 2 * generalIsingExpect Λ J_base h (fun σ => Real.exp ((4 / A) * X σ)) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ ≤ 2 * A ^ 2 * Real.exp ((4 / A) * ∑ x : Λ, w x.1 * generalIsingExpect Λ J_base h_max (finSpinProd Λ {x})) :=
        mul_le_mul_of_nonneg_left hstep4 (by positivity)

/-! ### Part 5: Finite-Box Magnetization Derivative -/

/-- Finite-box covariance of two spins `σ_x, σ_y` under `generalIsingExpect`. -/
def finBoxCov (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ) (x y : Λ) : ℝ :=
  generalIsingExpect Λ J h (fun σ => spinVal (σ x) * spinVal (σ y)) -
    generalIsingExpect Λ J h (fun σ => spinVal (σ x)) *
    generalIsingExpect Λ J h (fun σ => spinVal (σ y))

/-- Exact derivative of finite-box magnetization `t ↦ ⟨σ_x⟩_{Λ, J, h₀ + t}`:
equals `∑_{y ∈ Λ} Cov_{Λ, J, h₀ + t}(σ_x, σ_y)`. -/
theorem finBox_mag_hasDerivAt (Λ : Finset Site) (J : Site → Site → ℝ) (h₀ : Site → ℝ) (x : Λ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => generalIsingExpect Λ J (fun z => h₀ z + s) (fun σ => spinVal (σ x)))
      (∑ y : Λ, finBoxCov Λ J (fun z => h₀ z + t) x y) t := by
  have hnum : HasDerivAt
      (fun s : ℝ => ∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + s) σ * spinVal (σ x))
      (∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ *
        (∑ y : Λ, spinVal (σ y)) * spinVal (σ x)) t := by
    have hterm : ∀ σ : Λ → Bool,
        HasDerivAt (fun s : ℝ => generalIsingWeight Λ J (fun z => h₀ z + s) σ * spinVal (σ x))
          (generalIsingWeight Λ J (fun z => h₀ z + t) σ * (∑ y : Λ, spinVal (σ y)) * spinVal (σ x)) t := by
      intro σ
      unfold generalIsingWeight
      have harg : HasDerivAt
          (fun s : ℝ => (1 / 2 : ℝ) * (∑ u : Λ, ∑ v : Λ, J u.1 v.1 * spinVal (σ u) * spinVal (σ v)) +
            ∑ u : Λ, (h₀ u.1 + s) * spinVal (σ u))
          (∑ u : Λ, spinVal (σ u)) t := by
        have hsum : HasDerivAt (fun s : ℝ => ∑ u : Λ, (h₀ u.1 + s) * spinVal (σ u))
            (∑ u : Λ, spinVal (σ u)) t := by
          have h1 : ∀ u : Λ, HasDerivAt (fun s : ℝ => (h₀ u.1 + s) * spinVal (σ u))
              (spinVal (σ u)) t := fun u => by
            simpa using ((hasDerivAt_const t (h₀ u.1)).fun_add (hasDerivAt_id t)).mul_const (spinVal (σ u))
          simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun u _ => h1 u)
        simpa using (hasDerivAt_const t ((1 / 2 : ℝ) * (∑ u : Λ, ∑ v : Λ, J u.1 v.1 * spinVal (σ u) * spinVal (σ v)))).fun_add hsum
      exact harg.exp.mul_const (spinVal (σ x))
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hterm σ)
  have hden : HasDerivAt
      (fun s : ℝ => generalIsingZ Λ J (fun z => h₀ z + s))
      (∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ * (∑ y : Λ, spinVal (σ y))) t := by
    simpa [mul_one] using finBox_hasDerivAt_Z Λ J h₀ (fun _ => 1) t
  have hZ_ne : generalIsingZ Λ J (fun z => h₀ z + t) ≠ 0 :=
    (generalIsingZ_pos_box Λ J _).ne'
  have hq := hnum.div hden hZ_ne
  refine hq.congr_deriv ?_
  unfold finBoxCov generalIsingExpect
  set Z := generalIsingZ Λ J (fun z => h₀ z + t)
  have hS1 : (∑ y : Λ, (∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ *
        (spinVal (σ x) * spinVal (σ y))) / Z) =
      (∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ *
        (∑ y : Λ, spinVal (σ y)) * spinVal (σ x)) / Z := by
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hS2 : (∑ y : Λ, ((∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ * spinVal (σ x)) / Z) *
        ((∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ * spinVal (σ y)) / Z)) =
      ((∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ * spinVal (σ x)) *
       (∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ * (∑ y : Λ, spinVal (σ y)))) / Z ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
    have hinner : (∑ σ : Λ → Bool, ∑ y : Λ, generalIsingWeight Λ J (fun z => h₀ z + t) σ * spinVal (σ y)) =
        ∑ σ : Λ → Bool, generalIsingWeight Λ J (fun z => h₀ z + t) σ * (∑ y : Λ, spinVal (σ y)) :=
      Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
    rw [hinner]
    ring
  rw [Finset.sum_sub_distrib, hS1, hS2]
  field_simp [hZ_ne]

/-- **Finite-box magnetization increment bound from Griffiths II + GHS (Proof of Prop 2.2):**
If `0 ≤ Cov_{Λ, h₀ + t}(σ_x, σ_y) ≤ Cov_{Λ, h₀}(σ_x, σ_y)` for all `t ∈ [0, h_val]` (Griffiths II + GHS),
then `0 ≤ ⟨σ_x⟩_{h₀ + h_val} - ⟨σ_x⟩_{h₀} ≤ h_val * ∑_{y ∈ Λ} Cov_{Λ, h₀}(σ_x, σ_y)`. -/
theorem finBox_mag_increment_bounds (Λ : Finset Site) (J : Site → Site → ℝ) (h₀ : Site → ℝ)
    (x : Λ) {h_val : ℝ} (hh : 0 ≤ h_val)
    (hG2 : ∀ t ∈ Set.Icc (0 : ℝ) h_val, ∀ y : Λ, 0 ≤ finBoxCov Λ J (fun z => h₀ z + t) x y)
    (hGHS : ∀ t ∈ Set.Icc (0 : ℝ) h_val, ∀ y : Λ,
      finBoxCov Λ J (fun z => h₀ z + t) x y ≤ finBoxCov Λ J h₀ x y) :
    0 ≤ generalIsingExpect Λ J (fun z => h₀ z + h_val) (fun σ => spinVal (σ x)) -
        generalIsingExpect Λ J h₀ (fun σ => spinVal (σ x)) ∧
    generalIsingExpect Λ J (fun z => h₀ z + h_val) (fun σ => spinVal (σ x)) -
        generalIsingExpect Λ J h₀ (fun σ => spinVal (σ x)) ≤
      h_val * ∑ y : Λ, finBoxCov Λ J h₀ x y := by
  let m : ℝ → ℝ := fun s => generalIsingExpect Λ J (fun z => h₀ z + s) (fun σ => spinVal (σ x))
  have hm0 : m 0 = generalIsingExpect Λ J h₀ (fun σ => spinVal (σ x)) := by
    dsimp [m]; simp
  have hm_deriv : ∀ s : ℝ, HasDerivAt m (∑ y : Λ, finBoxCov Λ J (fun z => h₀ z + s) x y) s :=
    fun s => finBox_mag_hasDerivAt Λ J h₀ x s
  constructor
  · have hmono : MonotoneOn m (Set.Icc (0 : ℝ) h_val) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 h_val)
        (fun s _ => (hm_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hm_deriv s).differentiableAt.differentiableWithinAt)
        fun s hs => by
          rw [(hm_deriv s).deriv]
          exact Finset.sum_nonneg fun y _ => hG2 s (interior_subset hs) y
    have h0 := hmono (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh
    rw [hm0] at h0; linarith
  · set B : ℝ := ∑ y : Λ, finBoxCov Λ J h₀ x y
    have hanti : AntitoneOn (fun s : ℝ => m s - s * B) (Set.Icc (0 : ℝ) h_val) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h_val)
        (fun s _ => ((hm_deriv s).fun_sub ((hasDerivAt_id s).mul_const B)).continuousAt.continuousWithinAt)
        (fun s _ => ((hm_deriv s).fun_sub ((hasDerivAt_id s).mul_const B)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hd : HasDerivAt (fun r : ℝ => m r - r * B) ((∑ y : Λ, finBoxCov Λ J (fun z => h₀ z + s) x y) - B) s := by
        simpa using (hm_deriv s).fun_sub ((hasDerivAt_id s).mul_const B)
      rw [hd.deriv]
      linarith [Finset.sum_le_sum fun (y : Λ) (_ : y ∈ Finset.univ) => hGHS s (interior_subset hs) y]
    have h0 := hanti (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh
    dsimp only at h0
    rw [hm0, zero_mul, sub_zero] at h0; linarith

end IsingWeakFieldParticles
