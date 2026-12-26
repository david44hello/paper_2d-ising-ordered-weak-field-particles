-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField
public import IsingWeakFieldParticles.Proofs.Sec3Breakup
public import IsingWeakFieldParticles.Proofs.Sec3Bridges
public import IsingWeakFieldParticles.Proofs.Sec4DerivSplit
public import IsingWeakFieldParticles.Proofs.Sec4Influence
public import IsingWeakFieldParticles.Proofs.Sec4Matrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.1–4.3: Flipped Bonds, Ginibre, Influence Bound, Trapezoid Estimate, and Matrix Elements

Proves Ginibre's inequality (4.1) on finite boxes from Griffiths' first inequality,
the field estimate from the disordered pair bounds of Section 4.3,
Lemma 4.3 (`trial:influence`), Proposition 4.2 (`trial:field`), and Lemma 4.4 (`trial:matrix`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles

/-! ### Part 1: Ginibre's Inequality (4.1) on Finite Boxes via Spin Doubling -/

private lemma spinVal_beq (a b : Bool) : spinVal (a == b) = spinVal a * spinVal b := by
  cases a <;> cases b <;> simp [spinVal]

private lemma beq_invol (a b : Bool) : ((a == b) == b) = a := by
  cases a <;> cases b <;> rfl

private lemma abs_spinVal (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

private lemma abs_finSpinProd (Λ : Finset Site) (A : Finset Λ) (s : Λ → Bool) :
    |finSpinProd Λ A s| = 1 := by
  unfold finSpinProd
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun x _ => abs_spinVal (s x))

private lemma generalIsingZ_pos (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ) :
    0 < generalIsingZ Λ J h := by
  unfold generalIsingZ generalIsingWeight
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

/-- **Ginibre's inequality (equation (4.1)) on finite boxes:**
For any finite box `Λ`, ferromagnetic coupling `β ≥ 0`, nonnegative external field `h ≥ 0`,
any subset of flipped bonds `γ` (changing `+β` to `-β`), and any finite set `A ⊆ Λ`,
`|⟨σ_A⟩_u^γ| ≤ E_{R,u}[σ_A]`, proved by the paper's spin-doubling argument `σ_x = s_x τ_x`
and Griffiths' first inequality. -/
theorem ginibre_flipped_bonds (Λ : Finset Site) (J_base J_flip : Site → Site → ℝ) (h : Site → ℝ)
    (hJ_nonneg : ∀ x y, 0 ≤ J_base x y)
    (hJ_dom : ∀ x y, |J_flip x y| ≤ J_base x y)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hGriffiths1 : ∀ (J' : Site → Site → ℝ) (h' : Site → ℝ),
      (∀ x y, 0 ≤ J' x y) → (∀ x, 0 ≤ h' x) →
      ∀ A : Finset Λ, 0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A))
    (A : Finset Λ) :
    |generalIsingExpect Λ J_flip h (finSpinProd Λ A)| ≤
      generalIsingExpect Λ J_base h (finSpinProd Λ A) := by
  have hZf : 0 < generalIsingZ Λ J_flip h := generalIsingZ_pos Λ J_flip h
  have hZb : 0 < generalIsingZ Λ J_base h := generalIsingZ_pos Λ J_base h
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
    -- Reindex `σ` by `s ↦ (fun x => s x == τ x)` for each `τ`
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
          left_inv := fun s => funext (fun x => beq_invol (s x) (τ x))
          right_inv := fun s => funext (fun x => beq_invol (s x) (τ x)) }
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    simp_rw [hreindex]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun s _ => ?_)
    -- Define extended `sExt` on `Site` so `J'` and `h'` are ferromagnetic and nonnegative everywhere
    let sExt : Site → ℝ := fun x => if hx : x ∈ Λ then spinVal (s ⟨x, hx⟩) else 1
    have hsExt_abs : ∀ x : Site, |sExt x| = 1 := fun x => by
      dsimp [sExt]; split_ifs; exact abs_spinVal _; norm_num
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
        rw [spinVal_beq, spinVal_beq]
        have hx : sExt x.1 = spinVal (s x) := by dsimp [sExt]; rw [if_pos x.2]
        have hy : sExt y.1 = spinVal (s y) := by dsimp [sExt]; rw [if_pos y.2]
        dsimp [J']; rw [hx, hy]; ring
      have hh_sum :
          (∑ x : Λ, h x.1 * spinVal (s x == τ x)) + (∑ x : Λ, h x.1 * spinVal (τ x)) =
          ∑ x : Λ, h' x.1 * spinVal (τ x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [spinVal_beq]
        have hx : sExt x.1 = spinVal (s x) := by dsimp [sExt]; rw [if_pos x.2]
        dsimp [h']; rw [hx]; ring
      linarith
    have hprod : ∀ τ : Λ → Bool,
        finSpinProd Λ A (fun x => s x == τ x) = finSpinProd Λ A s * finSpinProd Λ A τ := by
      intro τ
      unfold finSpinProd
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun x _ => spinVal_beq (s x) (τ x))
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
        rw [abs_mul, hε, abs_finSpinProd, mul_one]
      linarith [(abs_le.mp habs.le).1]
    have hG1 := hGriffiths1 J' h' hJ'_nn hh'_nn A
    unfold generalIsingExpect at hG1
    have hZ'_pos : 0 < generalIsingZ Λ J' h' := generalIsingZ_pos Λ J' h'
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

/-! ### Influence and the uniform trapezoid estimate -/

theorem lem_4_3 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
      ∀ᶠ R : ℕ in atTop, ∀ (v T r r' a : ℝ) (x : Site),
        1 ≤ R → 0 ≤ v → v ≤ 1 → 2 ≤ T → 1 ≤ r → 1 ≤ r' → 2 ≤ sideDist R T r r' a x →
        |siteSpinShift R v T r r' a x| ≤
          (C / qLines R v T r r' a) * Real.exp (-ν * sideDist R T r r' a x) := by
  obtain ⟨C, ν, hC, hν, hb⟩ := Reflection.influence inp
  refine ⟨C, ν, hC, hν, ?_⟩
  filter_upwards [hb] with R hbR
  intro v T r r' a x hR hv0 hv1 hT hr hr' hd
  have hqpos : 0 < qLines R v T r r' a := (qLines_pos_thm R hR hv0 T r r' a).1
  have hcov := hbR v T r r' a x hR hv0 hv1 hT hr hr' hd
  rw [abs_mul, abs_of_pos hqpos] at hcov
  rw [div_mul_eq_mul_div, le_div_iff₀ hqpos]
  linarith

private lemma exp_neg_le_one_sub_add_sq_cosh (w : ℝ) :
    Real.exp (-w) ≤ 1 - w + w ^ 2 * Real.cosh w := by
  have hcosh : (1 / 2 : ℝ) * Real.exp |w| ≤ Real.cosh w := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw]; linarith [Real.exp_pos (-w)]
    · rw [abs_of_neg hw]; linarith [Real.exp_pos w]
  suffices h : Real.exp (-w) ≤ 1 - w + (1 / 2 : ℝ) * w ^ 2 * Real.exp |w| by
    have h1 := mul_le_mul_of_nonneg_left hcosh (sq_nonneg w)
    linarith
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    have hf : MonotoneOn (fun t : ℝ => 1 - t + t ^ 2 / 2 - Real.exp (-t)) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro t _
      have hd : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (-1 + t + Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          have := ((hasDerivAt_id t).fun_pow 2).div_const 2
          refine this.congr_deriv ?_; simp
        have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).fun_neg.exp
        have h4 := (h1.add h2).sub h3
        refine h4.congr_deriv ?_; ring
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
    have h0 := hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      neg_zero, Real.exp_zero, sub_self] at h0
    have hexp1 : 1 ≤ Real.exp w := Real.one_le_exp hw
    nlinarith [sq_nonneg w]
  · set t : ℝ := -w
    have ht : 0 ≤ t := by linarith
    have habs : |w| = t := by rw [abs_of_neg hw]
    have h2 : w ^ 2 = t ^ 2 := by dsimp [t]; ring
    have h3 : 1 - w = 1 + t := by dsimp [t]; ring
    rw [habs, h2, h3]
    -- Show `g(t) = 1 + t + (1/2) t^2 e^t - e^t ≥ 0` for `t ≥ 0` via `g'(t) ≥ 0`
    have hg' : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 + (x + x ^ 2 / 2 - 1) * Real.exp x := by
      have hm : MonotoneOn (fun x : ℝ => 1 + (x + x ^ 2 / 2 - 1) * Real.exp x) (Set.Ici (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
        intro x hx
        have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
        have hd : HasDerivAt (fun y : ℝ => 1 + (y + y ^ 2 / 2 - 1) * Real.exp y)
            ((2 * x + x ^ 2 / 2) * Real.exp x) x := by
          have hp : HasDerivAt (fun y : ℝ => y + y ^ 2 / 2 - 1) (1 + x) x := by
            have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
              have := ((hasDerivAt_id x).fun_pow 2).div_const 2; refine this.congr_deriv ?_; simp
            have h3 := ((hasDerivAt_id x).fun_add h2).sub_const 1
            refine h3.congr_deriv ?_; ring
          have hmul := (hp.mul (Real.hasDerivAt_exp x)).const_add 1
          refine hmul.congr_deriv ?_; ring
        rw [hd.deriv]; positivity
      intro x hx
      have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp at h0; exact h0
    have hg : MonotoneOn (fun x : ℝ => 1 + x + (1 / 2 : ℝ) * x ^ 2 * Real.exp x - Real.exp x) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
      intro x hx
      have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
      have hd : HasDerivAt (fun y : ℝ => 1 + y + (1 / 2 : ℝ) * y ^ 2 * Real.exp y - Real.exp y)
          (1 + (x + x ^ 2 / 2 - 1) * Real.exp x) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
        have h2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * y ^ 2) x x := by
          have := ((hasDerivAt_id x).fun_pow 2).const_mul (1 / 2 : ℝ)
          refine this.congr_deriv ?_; simp
        have h3 := (h1.fun_add (h2.mul (Real.hasDerivAt_exp x))).fun_sub (Real.hasDerivAt_exp x)
        refine h3.congr_deriv ?_; ring
      rw [hd.deriv]
      exact hg' x hx0
    have h0 := hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp at h0; linarith

private lemma expMoment_jensen_and_taylor {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) (R : ℕ) (u T r r' a : ℝ)
    (hR : 1 ≤ R) (hu : 0 ≤ u) (hT : 2 ≤ T) (hr : 1 ≤ r) (hr' : 1 ≤ r') :
    Real.exp (-2 * u * inp.meanX R u T r r' a) ≤ inp.expMomentX R u T r r' a ∧
    inp.expMomentX R u T r r' a ≤
      1 - 2 * u * inp.meanX R u T r r' a + 4 * u ^ 2 * inp.coshMomentX R u T r r' a := by
  haveI : IsProbabilityMeasure (xLaw R u T r r' a) := xLaw_prob_thm R hu T r r' a
  have hint_x : Integrable (fun x : ℝ => x) (xLaw R u T r r' a) := xLaw_integrable_any R u T r r' a _
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-2 * u * x)) (xLaw R u T r r' a) := xLaw_integrable_any R u T r r' a _
  have hint_cosh : Integrable (fun x : ℝ => x ^ 2 * Real.cosh (2 * u * x)) (xLaw R u T r r' a) := xLaw_integrable_any R u T r r' a _
  set μ := xLaw R u T r r' a
  set m : ℝ := ∫ x, x ∂μ
  constructor
  · -- Jensen via `Real.add_one_le_exp`
    have hpt : ∀ x : ℝ, Real.exp (-2 * u * m) * (1 - 2 * u * (x - m)) ≤ Real.exp (-2 * u * x) := by
      intro x
      have h1 := Real.add_one_le_exp (-2 * u * (x - m))
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 - 2 * u * (x - m) ≤ Real.exp (-2 * u * (x - m)))
        (Real.exp_pos (-2 * u * m)).le
      rw [← Real.exp_add] at h2
      have harg : -2 * u * m + -2 * u * (x - m) = -2 * u * x := by ring
      rwa [harg] at h2
    have hint_lhs : Integrable (fun x : ℝ => Real.exp (-2 * u * m) * (1 - 2 * u * (x - m))) μ :=
      ((integrable_const (1 : ℝ)).sub ((hint_x.sub (integrable_const m)).const_mul (2 * u))).const_mul _
    have hmono := integral_mono hint_lhs hint_exp hpt
    have hlhs_eq : (∫ x : ℝ, Real.exp (-2 * u * m) * (1 - 2 * u * (x - m)) ∂μ) = Real.exp (-2 * u * m) := by
      rw [integral_const_mul,
        integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => 2 * u * (x - m))
          (integrable_const 1) ((hint_x.sub (integrable_const m)).const_mul (2 * u)),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul,
        integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => m) hint_x (integrable_const m),
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        sub_self, mul_zero, sub_zero, mul_one]
    rw [hlhs_eq] at hmono
    exact hmono
  · -- Taylor via `exp_neg_le_one_sub_add_sq_cosh`
    have hpt : ∀ x : ℝ, Real.exp (-2 * u * x) ≤ 1 - 2 * u * x + 4 * u ^ 2 * (x ^ 2 * Real.cosh (2 * u * x)) := by
      intro x
      have h := exp_neg_le_one_sub_add_sq_cosh (2 * u * x)
      rw [show -(2 * u * x) = -2 * u * x by ring] at h
      linarith [show (2 * u * x) ^ 2 * Real.cosh (2 * u * x) = 4 * u ^ 2 * (x ^ 2 * Real.cosh (2 * u * x)) by ring]
    have hint_rhs : Integrable (fun x : ℝ => 1 - 2 * u * x + 4 * u ^ 2 * (x ^ 2 * Real.cosh (2 * u * x))) μ :=
      ((integrable_const (1 : ℝ)).sub (hint_x.const_mul (2 * u))).add (hint_cosh.const_mul (4 * u ^ 2))
    have hmono := integral_mono hint_exp hint_rhs hpt
    have hrhs_eq : (∫ x : ℝ, 1 - 2 * u * x + 4 * u ^ 2 * (x ^ 2 * Real.cosh (2 * u * x)) ∂μ) =
        1 - 2 * u * m + 4 * u ^ 2 * (∫ x : ℝ, x ^ 2 * Real.cosh (2 * u * x) ∂μ) := by
      rw [integral_add (f := fun x : ℝ => 1 - 2 * u * x)
            (g := fun x : ℝ => 4 * u ^ 2 * (x ^ 2 * Real.cosh (2 * u * x)))
            ((integrable_const 1).sub (hint_x.const_mul (2 * u))) (hint_cosh.const_mul (4 * u ^ 2)),
          integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => 2 * u * x)
            (integrable_const 1) (hint_x.const_mul (2 * u)),
          integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
          integral_const_mul, integral_const_mul]
    rw [hrhs_eq] at hmono
    exact hmono

set_option maxHeartbeats 800000 in
/-- Uniform-in-`(r, r', a)` version of Proposition 4.2 (`trial:field`) on `1 ≤ r, r' ≤ r₁`,
used directly by both `prop_4_2` and `lem_4_4`. -/
theorem prop_4_2_uniform {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {b : ℝ} (hb : 1 ≤ b) :
    TrapezoidEstimate b := by
  obtain ⟨Cb_a, hCb_a_pos, ha_low⟩ := (aLimit_bounds inp).2 b hb
  set Cb : ℝ := 2 * Cb_a + 1
  have hCb_pos : 0 < Cb := by positivity
  obtain ⟨C_cosh, hC_cosh_pos, hcosh_bnd⟩ := coshMoment_bound_thm inp.toPublishedBreakupInputs
  obtain ⟨_, hsusc_lim⟩ := tendsto_susceptibility_sum inp.toPublishedZeroFieldInputs
  have hm0_lim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) atTop (𝓝 M0) :=
    (prop_2_1 inp.toPublishedZeroFieldInputs).1
  set I0 : ℝ := ∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
  set Ks : ℝ := max I0 0 + 1
  have hKs_pos : 0 < Ks := by positivity
  set M_bd : ℝ := M0 + 1 + Ks
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  have hM_bd_pos : 0 < M_bd := by positivity
  obtain ⟨Ci, ν, hCi, hν, hcov⟩ := Reflection.influence inp
  set C' : ℝ := max 1 ((Cb + 1) / ν)
  have hC'_ge1 : 1 ≤ C' := le_max_left _ _
  obtain ⟨C_near, C_far, hC_near_pos, hC_far_pos, hderiv_split⟩ :=
    qLines_deriv_split_thm inp.toPublishedZeroFieldInputs hν hCi
      hcov hb hC'_ge1
  set L_const : ℝ := 2 * C_near * M_bd + 2 * C_far * Ci
  have hL_pos : 0 < L_const := by
    have := hCi; positivity
  set c0 : ℝ := min 1 (Real.log 2 / (2 * L_const))
  have hc0_pos : 0 < c0 := lt_min one_pos (div_pos (Real.log_pos (by norm_num)) (by positivity))
  set C : ℝ := 2 * L_const + 16 * C_cosh + 2 * Ks + 2 * M_bd + 6
  refine ⟨C, c0, by positivity, hc0_pos, ?_⟩
  intro T r₁ u hT hr₁ hu0 hu1 huT
  obtain ⟨C_disc, hC_disc_pos, hdisc⟩ := discArea_tendsto_thm T r₁ hT hr₁
  have hR_aLat := aLat_tendsto_aLimit_strip inp T (b * T) hT (by positivity)
  have hR_m0_hi : ∀ᶠ (R : ℕ) in atTop, (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R ≤ M0 + 1 :=
    hm0_lim.eventually (Iic_mem_nhds (by linarith : M0 < M0 + 1))
  have hR_m0_close : ∀ᶠ (R : ℕ) in atTop, |(R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R - M0| ≤ u := by
    have := hm0_lim.eventually (Metric.ball_mem_nhds M0 hu0)
    exact this.mono fun R hR => le_of_lt (by simpa [Real.dist_eq] using hR)
  have hR_susc : ∀ᶠ (R : ℕ) in atTop, (R : ℝ) ^ (-(7 / 4 : ℝ)) * (∑' y : Site, cov0Lat R y) ≤ Ks :=
    hsusc_lim.eventually (Iic_mem_nhds (by dsimp [Ks]; linarith [le_max_left I0 0]))
  -- Large `R` so discretization error `C_disc * (r₁ + T) / R ≤ min (1 / 2) u`
  have hR_disc : ∀ᶠ (R : ℕ) in atTop, C_disc * (r₁ + T) / (R : ℝ) ≤ min (1 / 2 : ℝ) u := by
    have hlim : Tendsto (fun R : ℕ => C_disc * (r₁ + T) / (R : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (C_disc * (r₁ + T))
    exact hlim.eventually (Iic_mem_nhds (lt_min (by norm_num) hu0))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hR_aLat, hR_m0_hi, hR_m0_close, hR_susc, hR_disc, hderiv_split] with
    R hR haLat hm0_hi hm0_close hsusc hdisc_small hsplit
  intro r r' a hr hrr₁ hr' hr'r₁ ha1 ha2 huS
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set S : ℝ := trapezoidArea T r r'
  have hS_ge2 : 2 ≤ S := by unfold S trapezoidArea; nlinarith
  have hS_pos : 0 < S := by linarith
  -- Uniform bound on `R^(1/8) * mLat R v` for `v ∈ [0, 1]`
  have hMv_bnd : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      0 ≤ (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v - (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R ∧
      (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v - (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R ≤ v * Ks ∧
      (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v ≤ M_bd := by
    intro v hv0 hv1
    have hghs := ghs_mag_deriv_bound_thm R hv0 (summable_cov0Lat inp.toPublishedZeroFieldInputs R hR)
    rw [mLat_zero R] at hghs
    have hpow : (R : ℝ) ^ (1 / 8 : ℝ) * fieldScale R v = v * (R : ℝ) ^ (-(7 / 4 : ℝ)) := by
      have hdiv : fieldScale R v = v * (R : ℝ) ^ (-(15 / 8 : ℝ)) := by
        unfold fieldScale; rw [Real.rpow_neg hR_pos.le, ← div_eq_mul_inv]
      rw [hdiv]
      calc (R : ℝ) ^ (1 / 8 : ℝ) * (v * (R : ℝ) ^ (-(15 / 8 : ℝ)))
          = v * ((R : ℝ) ^ (1 / 8 : ℝ) * (R : ℝ) ^ (-(15 / 8 : ℝ))) := by ring
        _ = v * (R : ℝ) ^ (-(7 / 4 : ℝ)) := by rw [← Real.rpow_add hR_pos]; norm_num
    have hdiff_ge : 0 ≤ (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v - (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R := by
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ (1 / 8 : ℝ)) hghs.1; linarith
    have hdiff_le : (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v - (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R ≤ v * Ks := by
      calc (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v - (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R
          = (R : ℝ) ^ (1 / 8 : ℝ) * (mLat R v - m0Lat R) := by ring
        _ ≤ (R : ℝ) ^ (1 / 8 : ℝ) * (fieldScale R v * ∑' y : Site, cov0Lat R y) :=
            mul_le_mul_of_nonneg_left hghs.2 (by positivity)
        _ = v * ((R : ℝ) ^ (-(7 / 4 : ℝ)) * ∑' y : Site, cov0Lat R y) := by rw [← mul_assoc, hpow, mul_assoc]
        _ ≤ v * Ks := mul_le_mul_of_nonneg_left hsusc hv0
    exact ⟨hdiff_ge, hdiff_le, by dsimp [M_bd]; nlinarith⟩
  -- Lower bound `exp(-Cb * T) ≤ qLines R 0 T r r' a` from `lebowitz_four_bound` + `aLimit_bounds`
  have hq0_low : Real.exp (-Cb * T) ≤ qLines R 0 T r r' a := by
    have hsf0 := (spin_flip_identity_thm R hR le_rfl T r r' a).2
    have hleb := (inp.lebowitz_four_bound R T r r' a hR (by linarith only [hT]) hr hr').1
    have ha1_low := (haLat (a - (r' - r) / 2) (-r / 2) a ha1).1
    have ha2_low := (haLat (a + (r' - r) / 2) (r / 2) a ha2).1
    have hlim1 := ha_low T (a - (r' - r) / 2) hT ha1
    have hlim2 := ha_low T (a + (r' - r) / 2) hT ha2
    have hprod : (1 / 4 : ℝ) * Real.exp (-2 * Cb_a * T) ≤
        dualSample inp.dualPair R T (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R T (a + (r' - r) / 2) (r / 2) a := by
      have h1 : (1 / 2 : ℝ) * Real.exp (-Cb_a * T) ≤ dualSample inp.dualPair R T (a - (r' - r) / 2) (-r / 2) a :=
        le_trans (mul_le_mul_of_nonneg_left hlim1 (by norm_num)) ha1_low
      have h2 : (1 / 2 : ℝ) * Real.exp (-Cb_a * T) ≤ dualSample inp.dualPair R T (a + (r' - r) / 2) (r / 2) a :=
        le_trans (mul_le_mul_of_nonneg_left hlim2 (by norm_num)) ha2_low
      have hmul := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
      have hlhs : (1 / 2 : ℝ) * Real.exp (-Cb_a * T) * ((1 / 2 : ℝ) * Real.exp (-Cb_a * T)) =
          (1 / 4 : ℝ) * Real.exp (-2 * Cb_a * T) := by
        rw [show (1 / 2 : ℝ) * Real.exp (-Cb_a * T) * ((1 / 2 : ℝ) * Real.exp (-Cb_a * T)) =
          (1 / 4 : ℝ) * (Real.exp (-Cb_a * T) * Real.exp (-Cb_a * T)) by ring, ← Real.exp_add]
        congr 2; ring
      linarith
    have hquarter : Real.exp (-T) ≤ 1 / 4 := by
      have h1 : (4 : ℝ) ≤ Real.exp T := by
        have h2 : 1 + T + T ^ 2 / 2 ≤ Real.exp T := by
          have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ T) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        nlinarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h1
    have hexp_le : Real.exp (-Cb * T) ≤ (1 / 4 : ℝ) * Real.exp (-2 * Cb_a * T) := by
      have hsplit : Real.exp (-Cb * T) = Real.exp (-T) * Real.exp (-2 * Cb_a * T) := by
        rw [← Real.exp_add]; congr 1; dsimp [Cb]; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hquarter (Real.exp_pos _).le
    linarith
  -- Step 2: 1D continuity bootstrap for `qLines R v ≥ (1/2) * qLines R 0` on `[0, u]`
  obtain ⟨hcont_log, hlog_lb, hmean_lb⟩ := hsplit T r r' a hR hT hr hr' ha1 ha2
  have hC'T_ge2 : 2 ≤ C' * T := by nlinarith
  have hgap_C'T : (Cb + 1) * T ≤ ν * (C' * T) := by
    have h1 : (Cb + 1) / ν ≤ C' := le_max_right _ _
    have h2 : Cb + 1 ≤ ν * C' := by
      have := (div_le_iff₀ hν).mp h1; linarith
    nlinarith
  have hderiv_step : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      (1 / 2 : ℝ) * qLines R 0 T r r' a ≤ qLines R v T r r' a →
      -C_near * T ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) -
        C_far * T * (Ci / qLines R v T r r' a) *
          Real.exp (-ν * (C' * T)) ≥ -(L_const * T ^ 2) := by
    intro v hv0 hv1 hqv_ge
    have hqv_pos : 0 < qLines R v T r r' a := (qLines_pos_thm R hR hv0 T r r' a).1
    have h1 : C_near * T ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) ≤
        2 * C_near * M_bd * T ^ 2 := by
      have hm := (hMv_bnd v hv0 hv1).2.2
      have hcT : 0 ≤ C_near * T ^ 2 := by positivity
      nlinarith
    have h2 : C_far * T * (Ci / qLines R v T r r' a) *
        Real.exp (-ν * (C' * T)) ≤ 2 * C_far * Ci * T ^ 2 := by
      have hqv_exp : (1 / 2 : ℝ) * Real.exp (-Cb * T) ≤ qLines R v T r r' a := by linarith
      have hdiv_le : Ci / qLines R v T r r' a ≤
          2 * Ci * Real.exp (Cb * T) := by
        rw [div_le_iff₀ hqv_pos]
        have hprod : 2 * Ci * Real.exp (Cb * T) * ((1 / 2 : ℝ) * Real.exp (-Cb * T)) =
            Ci := by
          rw [show 2 * Ci * Real.exp (Cb * T) * ((1 / 2 : ℝ) * Real.exp (-Cb * T)) =
            Ci * (Real.exp (Cb * T) * Real.exp (-Cb * T)) by ring, ← Real.exp_add]
          simp
        have hmul := mul_le_mul_of_nonneg_left hqv_exp
          (by have := hCi; positivity : 0 ≤ 2 * Ci * Real.exp (Cb * T))
        linarith
      have hexp_prod : Real.exp (Cb * T) * Real.exp (-ν * (C' * T)) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hT_le : T ≤ T ^ 2 := by nlinarith
      calc C_far * T * (Ci / qLines R v T r r' a) * Real.exp (-ν * (C' * T))
          ≤ C_far * T * (2 * Ci * Real.exp (Cb * T)) * Real.exp (-ν * (C' * T)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (Real.exp_pos _).le
        _ = 2 * C_far * Ci * T * (Real.exp (Cb * T) * Real.exp (-ν * (C' * T))) := by ring
        _ ≤ 2 * C_far * Ci * T * 1 :=
            mul_le_mul_of_nonneg_left hexp_prod (by have := hCi; positivity)
        _ ≤ 2 * C_far * Ci * T ^ 2 := by
            have hcf : 0 ≤ 2 * C_far * Ci := by
              have := hCi; positivity
            simpa [mul_one] using mul_le_mul_of_nonneg_left hT_le hcf
    dsimp [L_const]; linarith
  have huL_lt : u * (L_const * T ^ 2) ≤ Real.log 2 / 2 := by
    have hc0_le : c0 ≤ Real.log 2 / (2 * L_const) := min_le_right _ _
    have h1 : u * T ^ 2 ≤ Real.log 2 / (2 * L_const) := le_trans huT hc0_le
    have hrhs : Real.log 2 / (2 * L_const) * L_const = Real.log 2 / 2 := by field_simp [hL_pos.ne']
    calc u * (L_const * T ^ 2) = (u * T ^ 2) * L_const := by ring
      _ ≤ (Real.log 2 / (2 * L_const)) * L_const := mul_le_mul_of_nonneg_right h1 hL_pos.le
      _ = Real.log 2 / 2 := hrhs
  have hq_ge_half : ∀ v ∈ Set.Icc (0 : ℝ) u, (1 / 2 : ℝ) * qLines R 0 T r r' a ≤ qLines R v T r r' a := by
    let φ : ℝ → ℝ := fun s => Real.log (qLines R s T r r' a) - Real.log (qLines R 0 T r r' a)
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) u) :=
      (hcont_log.mono (Set.Icc_subset_Icc_right hu1)).sub continuousOn_const
    have hq0_pos : 0 < qLines R 0 T r r' a := (qLines_pos_thm R hR le_rfl T r r' a).1
    have hφ_iff : ∀ s ∈ Set.Icc (0 : ℝ) u,
        -Real.log 2 ≤ φ s ↔ (1 / 2 : ℝ) * qLines R 0 T r r' a ≤ qLines R s T r r' a := by
      intro s hs
      have hqs_pos : 0 < qLines R s T r r' a :=
        (qLines_pos_thm R hR hs.1 T r r' a).1
      have hlog_eq : -Real.log 2 = Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]
      dsimp [φ]
      rw [hlog_eq, ← Real.log_div hqs_pos.ne' hq0_pos.ne',
        Real.log_le_log_iff (by norm_num) (div_pos hqs_pos hq0_pos), le_div_iff₀ hq0_pos]
    intro v hv
    rw [← hφ_iff v hv]
    by_contra hlt
    push Not at hlt
    let Sbad : Set ℝ := {s ∈ Set.Icc (0 : ℝ) u | φ s ≤ -Real.log 2}
    have hSbad_ne : Sbad.Nonempty := ⟨v, hv, hlt.le⟩
    have hSbad_bdd : BddBelow Sbad := ⟨0, fun _ hs => hs.1.1⟩
    have hSbad_closed : IsClosed Sbad :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set vstar : ℝ := sInf Sbad
    have hvstar_mem : vstar ∈ Sbad := hSbad_closed.csInf_mem hSbad_ne hSbad_bdd
    have hvstar_pos : 0 < vstar := by
      rcases eq_or_lt_of_le hvstar_mem.1.1 with h0 | hpos
      · exfalso
        have hφ0 : φ 0 = 0 := by dsimp [φ]; ring
        have hle := hvstar_mem.2
        rw [← h0, hφ0] at hle
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · exact hpos
    have hφ_ge_on : ∀ s ∈ Set.Icc (0 : ℝ) vstar, -Real.log 2 ≤ φ s := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · -- At `vstar`: limit from the left on `[0, vstar)` where `φ > -log 2`
        have hleft : ∀ x ∈ Set.Ico (0 : ℝ) vstar, -Real.log 2 ≤ φ x := by
          intro x hx
          by_contra hbad
          push Not at hbad
          have hx_mem : x ∈ Sbad := ⟨⟨hx.1, le_trans hx.2.le hvstar_mem.1.2⟩, hbad.le⟩
          exact not_lt.mpr (csInf_le hSbad_bdd hx_mem) hx.2
        -- Use continuity at `vstar` along `x_n = vstar * (n + 1) / (n + 2)`
        have hseq_lim : Tendsto (fun n : ℕ => vstar * ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 vstar) := by
          have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
            have hinv : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
              have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa [sub_zero] using tendsto_const_nhds.sub h0
            refine hinv.congr (fun n => by field_simp; ring)
          simpa [mul_div_assoc] using hrat.const_mul vstar
        have hseq_mem : ∀ n : ℕ, vstar * ((n : ℝ) + 1) / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) u := fun n =>
          ⟨by positivity, le_trans (by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hvstar_pos, hvstar_mem.1.2]) hvstar_mem.1.2⟩
        have hseq_lt : ∀ n : ℕ, vstar * ((n : ℝ) + 1) / ((n : ℝ) + 2) < vstar := fun n => by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hφ_seq : Tendsto (fun n : ℕ => φ (vstar * ((n : ℝ) + 1) / ((n : ℝ) + 2))) atTop (𝓝 (φ vstar)) :=
          (hφ_cont.continuousWithinAt hvstar_mem.1).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim (Eventually.of_forall hseq_mem))
        exact ge_of_tendsto hφ_seq (Eventually.of_forall fun n => hleft _ ⟨(hseq_mem n).1, hseq_lt n⟩)
      · by_contra hbad
        push Not at hbad
        have hs_mem : s ∈ Sbad := ⟨⟨hs.1, le_trans hs.2 hvstar_mem.1.2⟩, hbad.le⟩
        exact not_lt.mpr (csInf_le hSbad_bdd hs_mem) hslt
    have hlog_vstar := hlog_lb vstar hvstar_pos (le_trans hvstar_mem.1.2 hu1) (-(L_const * T ^ 2))
      (fun s hs => hderiv_step s hs.1 (le_trans (le_trans hs.2 hvstar_mem.1.2) hu1)
        ((hφ_iff s ⟨hs.1, le_trans hs.2 hvstar_mem.1.2⟩).mp (hφ_ge_on s hs)))
    have hφ_gt : -Real.log 2 < φ vstar := by
      have hLT : 0 ≤ L_const * T ^ 2 := mul_nonneg hL_pos.le (sq_nonneg T)
      have h1 : -(u * (L_const * T ^ 2)) ≤ vstar * -(L_const * T ^ 2) := by
        nlinarith [hvstar_mem.1.2]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      change Real.log (qLines R vstar T r r' a) - Real.log (qLines R 0 T r r' a) > -Real.log 2
      linarith
    linarith [hvstar_mem.2]
  -- Deduce `qLines R u ≥ (1 - L_const * u * T^2) * qLines R 0` and `meanX ≥ M_{R,u} * A_R - L_const * T^2`
  have hq0_pos : 0 < qLines R 0 T r r' a := (qLines_pos_thm R hR le_rfl T r r' a).1
  have hqu_pos : 0 < qLines R u T r r' a := (qLines_pos_thm R hR hu0.le T r r' a).1
  have hqu_le_q0 : qLines R u T r r' a ≤ qLines R 0 T r r' a :=
    (qLines_pos_thm R hR hu0.le T r r' a).2
  have hlog_u := hlog_lb u hu0 hu1 (-(L_const * T ^ 2))
    (fun s hs => hderiv_step s hs.1 (le_trans hs.2 hu1) (hq_ge_half s hs))
  have hqu_ge : (1 - L_const * u * T ^ 2) * qLines R 0 T r r' a ≤ qLines R u T r r' a := by
    have h1 : Real.exp (-(L_const * u * T ^ 2)) ≤ qLines R u T r r' a / qLines R 0 T r r' a := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos hqu_pos hq0_pos),
        Real.log_exp, Real.log_div hqu_pos.ne' hq0_pos.ne']
      linarith
    have h2 : 1 - L_const * u * T ^ 2 ≤ Real.exp (-(L_const * u * T ^ 2)) := by
      linarith [Real.add_one_le_exp (-(L_const * u * T ^ 2))]
    have h3 := le_trans h2 h1
    rwa [le_div_iff₀ hq0_pos] at h3
  have hmean_ge : (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u * discArea R T r r' a - L_const * T ^ 2 ≤
      inp.meanX R u T r r' a := by
    have h1 := hmean_lb u hu0 hu1
    have h2 := hderiv_step u hu0.le hu1 (hq_ge_half u ⟨hu0.le, le_rfl⟩)
    unfold PublishedTrialInputs.meanX
    linarith
  -- Step 3 & 4: Lower and upper bounds on `qTrapezoid R u`
  obtain ⟨hsf_u, hsf_0⟩ := spin_flip_identity_thm R hR hu0.le T r r' a
  obtain ⟨hjensen, htaylor⟩ := expMoment_jensen_and_taylor inp R u T r r' a hR hu0.le hT hr hr'
  set AR : ℝ := discArea R T r r' a
  set M_Ru : ℝ := (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u
  have hAR_err : |AR - S| ≤ min (1 / 2 : ℝ) u :=
    le_trans (hdisc R r r' a hR hr hrr₁ hr' hr'r₁) hdisc_small
  have hAR_ge_half : (1 / 2 : ℝ) ≤ AR := by linarith [(abs_le.mp hAR_err).1, min_le_left (1 / 2 : ℝ) u]
  have hAR_le_2S : AR ≤ 2 * S := by linarith [(abs_le.mp hAR_err).2, min_le_left (1 / 2 : ℝ) u]
  have huAR_le : u * AR ≤ 3 / 2 := by
    have h1 : AR ≤ S + 1 / 2 := by linarith [(abs_le.mp hAR_err).2, min_le_left (1 / 2 : ℝ) u]
    nlinarith
  have hMRu_nn : 0 ≤ M_Ru := by
    have := (hMv_bnd u hu0.le hu1).1
    have h0 := m0Lat_nonneg R
    have : 0 ≤ (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R := by positivity
    linarith
  have hMRu_diff : |M_Ru - M0| ≤ u * (Ks + 1) := by
    have h1 := (hMv_bnd u hu0.le hu1).1
    have h2 := (hMv_bnd u hu0.le hu1).2.1
    rw [abs_le] at hm0_close ⊢
    constructor <;> linarith
  have hcross_err : |2 * u * M_Ru * AR - 2 * u * M0 * S| ≤ (2 * Ks + 2 * M_bd + 4) * u ^ 2 * S ^ 2 := by
    have hsplit : 2 * u * M_Ru * AR - 2 * u * M0 * S =
        2 * u * (M_Ru - M0) * S + 2 * u * M_Ru * (AR - S) := by ring
    rw [hsplit]
    have h1 : |2 * u * (M_Ru - M0) * S| ≤ (2 * Ks + 2) * u ^ 2 * S ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hu0, abs_of_pos hS_pos]
      have hS_le : S ≤ S ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ S) hS_pos.le
        linarith
      calc 2 * u * |M_Ru - M0| * S
          ≤ 2 * u * (u * (Ks + 1)) * S := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMRu_diff (by positivity)) hS_pos.le
        _ = (2 * Ks + 2) * u ^ 2 * S := by ring
        _ ≤ (2 * Ks + 2) * u ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left hS_le (by positivity)
    have h2 : |2 * u * M_Ru * (AR - S)| ≤ 2 * M_bd * u ^ 2 * S ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hu0, abs_of_nonneg hMRu_nn]
      have hAR_u : |AR - S| ≤ u := le_trans hAR_err (min_le_right _ _)
      have hMRu_le : M_Ru ≤ M_bd := (hMv_bnd u hu0.le hu1).2.2
      have h1S : 1 ≤ S ^ 2 := by
        have := mul_le_mul (by linarith : (1 : ℝ) ≤ S) (by linarith : (1 : ℝ) ≤ S) zero_le_one hS_pos.le
        linarith
      calc 2 * u * M_Ru * |AR - S|
          ≤ 2 * u * M_bd * u := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hMRu_le (by positivity)) hAR_u (abs_nonneg _) (by positivity)
        _ = 2 * M_bd * u ^ 2 * 1 := by ring
        _ ≤ 2 * M_bd * u ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left h1S (by positivity)
    have htri := abs_add_le (2 * u * (M_Ru - M0) * S) (2 * u * M_Ru * (AR - S))
    have h4uS : 0 ≤ 4 * u ^ 2 * S ^ 2 := by positivity
    linarith
  -- Lower bound on `qTrapezoid R u`
  have hlow_u : (1 - 2 * u * M_Ru * AR - L_const * u * T ^ 2) * qLines R 0 T r r' a ≤
      qTrapezoid R u T r r' a := by
    have hmean_up := meanX_upper_ginibre_thm R hR hu0.le T r r' a
    have hexp_ge : 1 - 2 * u * M_Ru * AR ≤ inp.expMomentX R u T r r' a :=
      calc 1 - 2 * u * M_Ru * AR
          ≤ Real.exp (-2 * u * M_Ru * AR) := by linarith [Real.add_one_le_exp (-2 * u * M_Ru * AR)]
        _ ≤ Real.exp (-2 * u * inp.meanX R u T r r' a) := Real.exp_le_exp.mpr (by
            unfold PublishedTrialInputs.meanX; dsimp [M_Ru, AR]
            have := mul_le_mul_of_nonneg_left hmean_up (by positivity : 0 ≤ 2 * u)
            linarith)
        _ ≤ inp.expMomentX R u T r r' a := hjensen
    have hq_step : qLines R u T r r' a * (1 - 2 * u * M_Ru * AR) ≤ qTrapezoid R u T r r' a := by
      rw [hsf_u]; exact mul_le_mul_of_nonneg_left hexp_ge hqu_pos.le
    have hfactor : (1 - 2 * u * M_Ru * AR - L_const * u * T ^ 2) * qLines R 0 T r r' a ≤
        qLines R u T r r' a * (1 - 2 * u * M_Ru * AR) := by
      by_cases hpos : 0 ≤ 1 - 2 * u * M_Ru * AR
      · have h1 := mul_le_mul_of_nonneg_right hqu_ge hpos
        have hcross : 0 ≤ (L_const * u * T ^ 2) * (2 * u * M_Ru * AR) := by
          have : 0 ≤ AR := by linarith
          positivity
        have h2 : (1 - 2 * u * M_Ru * AR - L_const * u * T ^ 2) ≤
            (1 - L_const * u * T ^ 2) * (1 - 2 * u * M_Ru * AR) := by linarith
        have h3 := mul_le_mul_of_nonneg_right h2 hq0_pos.le
        linarith
      · push Not at hpos
        have h1 : qLines R 0 T r r' a * (1 - 2 * u * M_Ru * AR) ≤
            qLines R u T r r' a * (1 - 2 * u * M_Ru * AR) :=
          mul_le_mul_of_nonpos_right hqu_le_q0 hpos.le
        have h2 : 0 ≤ L_const * u * T ^ 2 * qLines R 0 T r r' a := by positivity
        linarith
    exact le_trans hfactor hq_step
  -- Upper bound on `qTrapezoid R u`
  have hup_u : qTrapezoid R u T r r' a ≤
      (1 - 2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2) *
        qLines R 0 T r r' a := by
    have hcosh := hcosh_bnd R u T r r' a hR hu0.le hu1 hT hr hr' hAR_ge_half huAR_le
    have hAR2 : AR ^ 2 ≤ 4 * S ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ AR) hAR_le_2S 2
      linarith
    have hexp_up : inp.expMomentX R u T r r' a ≤
        1 - 2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2 := by
      have h1 : -2 * u * inp.meanX R u T r r' a ≤ -2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 := by
        have := mul_le_mul_of_nonneg_left hmean_ge (by positivity : 0 ≤ 2 * u)
        linarith
      have h2 : 4 * u ^ 2 * inp.coshMomentX R u T r r' a ≤ 16 * C_cosh * u ^ 2 * S ^ 2 := by
        have h3 : 4 * u ^ 2 * inp.coshMomentX R u T r r' a ≤ 4 * u ^ 2 * (C_cosh * AR ^ 2) :=
          mul_le_mul_of_nonneg_left hcosh (by positivity)
        have h4 : 4 * u ^ 2 * (C_cosh * AR ^ 2) ≤ 4 * u ^ 2 * (C_cosh * (4 * S ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAR2 hC_cosh_pos.le) (by positivity)
        linarith
      linarith
    have hexp_nn : 0 ≤ inp.expMomentX R u T r r' a := by
      have : 0 ≤ Real.exp (-2 * u * inp.meanX R u T r r' a) := (Real.exp_pos _).le
      linarith
    rw [hsf_u]
    calc qLines R u T r r' a * inp.expMomentX R u T r r' a
        ≤ qLines R 0 T r r' a * inp.expMomentX R u T r r' a :=
          mul_le_mul_of_nonneg_right hqu_le_q0 hexp_nn
      _ ≤ qLines R 0 T r r' a *
            (1 - 2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_up hq0_pos.le
      _ = (1 - 2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2) *
            qLines R 0 T r r' a := mul_comm _ _
  -- Combine lower and upper bounds with `hcross_err`
  rw [hsf_0, abs_le]
  have hcross_l := (abs_le.mp hcross_err).1
  have hcross_u := (abs_le.mp hcross_err).2
  have hC_ge1 : L_const ≤ C := by dsimp [C]; linarith [hL_pos, hC_cosh_pos, hKs_pos, hM_bd_pos]
  have hC_ge2 : 2 * L_const ≤ C := by dsimp [C]; linarith [hL_pos, hC_cosh_pos, hKs_pos, hM_bd_pos]
  have hC_ge3 : 16 * C_cosh + (2 * Ks + 2 * M_bd + 4) ≤ C := by dsimp [C]; linarith
  have hbound_lo : -(C * (u * T ^ 2 + u ^ 2 * S ^ 2)) ≤
      (1 - 2 * u * M_Ru * AR - L_const * u * T ^ 2) - (1 - 2 * u * M0 * S) := by
    have h1 : (1 - 2 * u * M_Ru * AR - L_const * u * T ^ 2) - (1 - 2 * u * M0 * S) =
        -(2 * u * M_Ru * AR - 2 * u * M0 * S) - L_const * u * T ^ 2 := by ring
    rw [h1]
    have hA : L_const * (u * T ^ 2) ≤ C * (u * T ^ 2) := mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
    have hB : (2 * Ks + 2 * M_bd + 4) * (u ^ 2 * S ^ 2) ≤ C * (u ^ 2 * S ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hbound_hi : (1 - 2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2) -
      (1 - 2 * u * M0 * S) ≤ C * (u * T ^ 2 + u ^ 2 * S ^ 2) := by
    have h1 : (1 - 2 * u * M_Ru * AR + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2) -
        (1 - 2 * u * M0 * S) =
        -(2 * u * M_Ru * AR - 2 * u * M0 * S) + 2 * L_const * u * T ^ 2 + 16 * C_cosh * u ^ 2 * S ^ 2 := by ring
    rw [h1]
    have hA : (2 * L_const) * (u * T ^ 2) ≤ C * (u * T ^ 2) := mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
    have hB : (16 * C_cosh + (2 * Ks + 2 * M_bd + 4)) * (u ^ 2 * S ^ 2) ≤ C * (u ^ 2 * S ^ 2) :=
      mul_le_mul_of_nonneg_right hC_ge3 (by positivity)
    linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hbound_lo hq0_pos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hbound_hi hq0_pos.le
    linarith

/-- **Proposition 4.2 (`trial:field`):** Let `b ≥ 1`. There exist `C, c_0 > 0` such that if
`|y_i - y_i'| ≤ b T`, `0 < u ≤ 1`, `u T^2 ≤ c_0`, `u |S| ≤ 1`, then for large `R`,
`|Q_u(I, J) - (1 - 2 u M_0 |S|) Q_0(I, J)| ≤ C (u T^2 + u^2 |S|^2) Q_0(I, J)`. -/
theorem prop_4_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {b : ℝ} (hb : 1 ≤ b) :
    ∃ C c0 : ℝ, 0 < C ∧ 0 < c0 ∧
      ∀ (T r r' a u : ℝ),
        2 ≤ T → 1 ≤ r → 1 ≤ r' →
        |a - (r' - r) / 2| ≤ b * T → |a + (r' - r) / 2| ≤ b * T →
        0 < u → u ≤ 1 → u * T ^ 2 ≤ c0 → u * trapezoidArea T r r' ≤ 1 →
        ∀ᶠ (R : ℕ) in atTop,
          |qTrapezoid R u T r r' a -
            (1 - 2 * u * M0 * trapezoidArea T r r') * qTrapezoid R 0 T r r' a| ≤
            C * (u * T ^ 2 + u ^ 2 * trapezoidArea T r r' ^ 2) * qTrapezoid R 0 T r r' a := by
  obtain ⟨C, c0, hC, hc0, hunif⟩ := prop_4_2_uniform inp hb
  refine ⟨C, c0, hC, hc0, fun T r r' a u hT hr hr' ha1 ha2 hu0 hu1 huT huS => ?_⟩
  filter_upwards [hunif T (max r r') u hT (le_trans hr (le_max_left _ _)) hu0 hu1 huT] with R hR
  exact hR r r' a hr (le_max_left _ _) hr' (le_max_right _ _) ha1 ha2 huS

/-- **Lemma 4.4 (`trial:matrix`):** There exist `C, c_0 > 0` such that for `T ≥ 2`,
continuous `f, g` supported in `[r_0, r_1]` with `r_0 ≥ C T`, `u T^2 ≤ c_0`, `u T r_1 ≤ c_0`,
`|G_T(f, g) - ⟨f, (A_T - u M_0 T (r A_T + A_T r)) g⟩| ≤
  C ((u T^2 + u^2 T^2 r_1^2) e^{-2 κ T} + e^{-5 κ T}) ‖f‖ ‖g‖`. -/
theorem lem_4_4 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    ∃ C c0 : ℝ, 0 < C ∧ 0 < c0 ∧
      ∀ (T : ℕ) (u r0 r1 : ℝ) (f g : ℝ → ℂ),
        2 ≤ T → 0 < u → C * (T : ℝ) ≤ r0 → r0 ≤ r1 →
        u * (T : ℝ) ^ 2 ≤ c0 → u * (T : ℝ) * r1 ≤ c0 →
        Continuous f → (∀ r, r ∉ Set.Icc r0 r1 → f r = 0) →
        Continuous g → (∀ r, r ∉ Set.Icc r0 r1 → g r = 0) →
        ‖inp.trialForm u T f g -
          (inp.opAT T f g - ((u * M0 * (T : ℝ) : ℝ) : ℂ) * inp.opATWeight T f g)‖ ≤
          C * ((u * (T : ℝ) ^ 2 + u ^ 2 * (T : ℝ) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (T : ℝ)) +
            Real.exp (-5 * kappa * (T : ℝ))) *
          Real.sqrt (∫ r : ℝ, ‖f r‖ ^ 2) * Real.sqrt (∫ r : ℝ, ‖g r‖ ^ 2) :=
  matrix_of_trapezoid inp (prop_4_2_uniform inp (by norm_num))

end IsingWeakFieldParticles
