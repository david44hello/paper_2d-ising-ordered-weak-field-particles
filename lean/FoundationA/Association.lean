-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Defs
public import FoundationA.Pinned
public import FoundationA.Griffiths

/-! Gibbs association and the full spin-product covariance inequality.
The second replica is multiplied pointwise by the first one. In the new coordinates
each remaining weighted spin product has nonnegative expectation by Griffiths I. -/
@[expose] public section
open Finset
noncomputable section
namespace LatticeGibbs
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem gibbsMean_fkg (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (g : V → ℝ)
    {F G : (V → Bool) → ℝ} (hf : Monotone F) (hg : Monotone G) :
    0 ≤ cov (gibbsMean J g) F G := by
  have hw : IsSpinWeight (weight J g) :=
    ⟨weight_pos J g, fun a b => by
      simpa only [weight, ← Real.exp_add, Real.exp_le_exp] using
        (show Real.exp _ ≤ Real.exp _ from Real.exp_le_exp.mpr (interaction_add_le J hJ g a b))⟩
  have h := pinCov_nonneg hw ∅ (fun _ => true) hf hg
  simpa [pinCov, pinMean, pinWeight, cov, gibbsMean, partitionFn] using h

theorem griffithsII (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (e f : V → ℕ) : 0 ≤ cov (gibbsMean J g) (spinProd e) (spinProd f) := by
  let X := spinProd e
  let Y := spinProd f
  let w := weight J g
  have hinv (σ : V → Bool) : Function.Involutive (fun (τ : V → Bool) v => σ v == τ v) := by
    intro τ
    funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  let K (τ : V → Bool) (u v : V) := J u v + J u v * (spin (τ u) * spin (τ v))
  let k (τ : V → Bool) (v : V) := g v + g v * spin (τ v)
  have hK (τ : V → Bool) (u v : V) : 0 ≤ K τ u v := by
    have hu := hJ u v
    unfold K
    cases τ u <;> cases τ v <;> norm_num [spin] <;> linarith
  have hk (τ : V → Bool) (v : V) : 0 ≤ k τ v := by
    have hu := hg v
    unfold k
    cases τ v <;> norm_num [spin]; linarith
  have hkey : 0 ≤ ∑ σ, ∑ ρ, w σ * w ρ * (X σ * Y σ - X σ * Y ρ) := by
    have hc (σ : V → Bool) :
        ∑ ρ, w σ * w ρ * (X σ * Y σ - X σ * Y ρ) =
          ∑ τ, (1 - Y τ) * (weight (K τ) (k τ) σ * spinProd (e + f) σ) := by
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine sum_congr rfl fun τ _ => ?_
      change weight J g σ * weight J g (fun v => σ v == τ v) *
        (X σ * Y σ - X σ * spinProd f (fun v => σ v == τ v)) = _
      rw [weight_mul_weight_beq, spinProd_beq, spinProd_add]
      unfold X Y K k
      ring
    simp only [hc]
    rw [sum_comm]
    refine sum_nonneg fun τ _ => ?_
    rw [← mul_sum]
    exact mul_nonneg (sub_nonneg.mpr (spinProd_le_one f τ))
      (sum_weight_mul_spinProd_nonneg _ (hK τ) _ (hk τ) _)
  have he : (∑ σ, ∑ ρ, w σ * w ρ * (X σ * Y σ - X σ * Y ρ)) =
      (∑ σ, w σ * (X σ * Y σ)) * partitionFn J g -
      (∑ σ, w σ * X σ) * ∑ σ, w σ * Y σ := by
    rw [partitionFn, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ρ _ => by unfold w; ring
  rw [he] at hkey
  have hz := partitionFn_pos J g
  unfold cov gibbsMean
  rw [sub_nonneg, div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz]
  exact (mul_le_mul_of_nonneg_right (sub_nonneg.mp hkey) hz.le).trans_eq (mul_assoc _ _ _)

variable {S : Type*} [DecidableEq S] {J : S → S → ℝ} {h : S → ℝ}

omit [DecidableEq S] in
theorem Ferro.field_nonneg (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) (Λ : Finset S) (x : Λ) : 0 ≤ boxField J b h Λ x := by
  cases b with
  | free => exact hh _
  | plus => exact add_nonneg (hh x) (sub_nonneg.mpr
      (Summable.sum_le_tsum Λ (fun y _ => hJ.nonneg x y) (hJ.summable x)))

theorem box_fkg (hJ : Ferro J) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    {F G : (S → Bool) → ℝ} (hf : Monotone F) (hg : Monotone G) :
    0 ≤ cov (boxMean J b h Λ) F G := by
  have hm : Monotone (extend Λ) := by
    intro σ τ hστ x
    unfold extend
    split
    · exact hστ _
    · exact le_rfl
  exact gibbsMean_fkg (boxJ J Λ) (fun x y => hJ.nonneg x y) (boxField J b h Λ)
    (hf.comp hm) (hg.comp hm)

theorem monomial_on_box {A Λ : Finset S} (hA : A ⊆ Λ) :
    ∃ e : Λ → ℕ, (fun σ => monomial A (extend Λ σ)) = spinProd e := by
  let z : A → Λ := fun x => ⟨x, hA x.2⟩
  refine ⟨∑ i : A, Pi.single (z i) 1, ?_⟩
  funext σ
  unfold monomial
  rw [← prod_attach]
  have he (i : A) : coord (i : S) (extend Λ σ) = spinProd (Pi.single (z i) 1) σ := by
    rw [spinProd_single]
    simp [coord, extend, hA i.2, z]
  rw [prod_congr rfl (fun i _ => he i)]
  simp only [spinProd, Finset.sum_apply]
  rw [prod_comm]
  exact prod_congr rfl fun v _ => prod_pow_eq_pow_sum _ _ _

theorem box_griffithsI (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {A Λ : Finset S} (hA : A ⊆ Λ) : 0 ≤ boxMean J b h Λ (monomial A) := by
  obtain ⟨e,he⟩ := monomial_on_box hA
  rw [boxMean, he]
  exact gibbsMean_spinProd_nonneg (boxJ J Λ) (fun u v => hJ.nonneg u v) _ (hJ.field_nonneg hh b Λ) e

theorem box_griffithsII (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {A B Λ : Finset S} (hA : A ⊆ Λ) (hB : B ⊆ Λ) :
    0 ≤ cov (boxMean J b h Λ) (monomial A) (monomial B) := by
  obtain ⟨e,he⟩ := monomial_on_box hA
  obtain ⟨f,hf⟩ := monomial_on_box hB
  have hc := griffithsII (boxJ J Λ) (fun u v => hJ.nonneg u v) _ (hJ.field_nonneg hh b Λ) e f
  rw [← he, ← hf] at hc
  exact hc

end LatticeGibbs
end
