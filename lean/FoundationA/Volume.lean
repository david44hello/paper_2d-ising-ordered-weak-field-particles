-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Defs
public import FoundationA.Griffiths

@[expose] public section

open Filter Topology

noncomputable section

namespace LatticeGibbs

universe u

variable {S : Type u} [DecidableEq S]
variable {J : S → S → ℝ} {h : S → ℝ} {A Λ Δ : Finset S}

private theorem monomial_extend_eq_spinProd (A Δ : Finset S) :
    ∃ m : Δ → ℕ, (fun σ : Δ → Bool => monomial A (extend Δ σ)) = spinProd m := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    funext σ
    simp [monomial, spinProd]
  | insert x A hx ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases hxΔ : x ∈ Δ
    · refine ⟨Pi.single (⟨x, hxΔ⟩ : Δ) 1 + m, ?_⟩
      funext σ
      rw [spinProd_add, spinProd_single, ← congrFun hm σ]
      simp only [monomial, Finset.prod_insert hx, coord, extend, dite_eq_left hxΔ]
    · refine ⟨m, ?_⟩
      funext σ
      rw [← congrFun hm σ]
      simp [monomial, Finset.prod_insert hx, coord, extend, hxΔ, spin]

private def subboxEquiv (hΛΔ : Λ ⊆ Δ) : {v : Δ // (v : S) ∈ Λ} ≃ Λ where
  toFun v := ⟨v.1.1, v.2⟩
  invFun w := ⟨⟨w.1, hΛΔ w.2⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem extend_subbox (hΛΔ : Λ ⊆ Δ) (σ : Δ → Bool) {x : S} (hx : x ∈ Λ) :
    extend Λ (fun w => σ ((subboxEquiv hΛΔ).symm w).1) x = extend Δ σ x := by
  simp only [extend, dite_eq_left hx, dite_eq_left (hΛΔ hx)]; rfl

theorem free_mono (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (hA : A ⊆ Λ) (hΛΔ : Λ ⊆ Δ) :
    boxMean J .free h Λ (monomial A) ≤ boxMean J .free h Δ (monomial A) := by
  let p : Δ → Prop := fun v => (v : S) ∈ Λ
  let cut : Δ → Δ → ℝ := fun u v => if p u ∧ p v then J u v else 0
  let g := boxField J .free h Δ
  have hcut0 (u v : Δ) : 0 ≤ cut u v := by
    simp only [cut]
    split_ifs
    · exact hJ.nonneg u v
    · exact le_rfl
  have hcutle (u v : Δ) : cut u v ≤ boxJ J Δ u v := by
    simp only [cut, boxJ]
    split_ifs
    · exact le_rfl
    · exact hJ.nonneg u v
  have hcutsymm (u v : Δ) : cut u v = cut v u := by
    simp only [cut, and_comm (a := p u), hJ.symm (u : S) (v : S)]
  let e : {v // p v} ≃ Λ := subboxEquiv hΛΔ
  let F : ({v // p v} → Bool) → ℝ :=
    fun ξ => monomial A (extend Λ (fun w => ξ (e.symm w)))
  have hsmall (η : {v // ¬ p v} → Bool) :
      gibbsMean (fun u v : {v // p v} => cut u v) (inducedField p cut g η) F =
        boxMean J .free h Λ (monomial A) := by
    refine gibbsMean_relabel e (fun u v : {v // p v} => cut u v) (boxJ J Λ)
      (inducedField p cut g η) (boxField J .free h Λ) ?_ ?_
      (fun σ => monomial A (extend Λ σ))
    · intro u v
      simp only [cut, u.2, v.2, and_self, ite_true]; rfl
    · intro u
      have hz : (∑ v : {v // ¬ p v}, cut u v * spin (η v)) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          simp only [cut, v.2, and_false, ite_false, zero_mul]
      rw [inducedField, hz, add_zero]; rfl
  have hext : (fun σ : Δ → Bool => F (fun v => σ v)) =
      (fun σ : Δ → Bool => monomial A (extend Δ σ)) := by
    funext σ
    dsimp only [F, monomial, coord]
    refine Finset.prod_congr rfl fun x hx => ?_
    exact congrArg spin (extend_subbox hΛΔ σ (hA hx))
  calc
    boxMean J .free h Λ (monomial A)
        ≤ gibbsMean cut g (fun σ => F (fun v => σ v)) :=
      le_gibbsMean_of_conditional p cut hcutsymm g F _ fun η => (hsmall η).ge
    _ ≤ boxMean J .free h Δ (monomial A) := by
      obtain ⟨m, hm⟩ := monomial_extend_eq_spinProd A Δ
      rw [hext, boxMean, hm]
      exact gibbsMean_spinProd_mono cut (boxJ J Δ) hcut0 hcutle g g
        (fun v => hh v) (fun _ => le_rfl) m

section

variable {V : Type u}

private def raisedField (p : V → Prop) [DecidablePred p] (g : V → ℝ)
    (t : ℝ) (v : V) : ℝ :=
  g v + if p v then 0 else t

private theorem le_raisedField (p : V → Prop) [DecidablePred p] (g : V → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (v : V) : g v ≤ raisedField p g t v := by
  unfold raisedField
  apply le_add_of_nonneg_right
  split_ifs
  · exact le_rfl
  · exact ht

variable [Fintype V] [DecidableEq V]

private theorem tendsto_raised_mean (p : V → Prop) [DecidablePred p]
    (K : V → V → ℝ) (hK : ∀ u v, K u v = K v u) (g : V → ℝ)
    (H : (V → Bool) → ℝ) (F : ({v // p v} → Bool) → ℝ)
    (hF : ∀ σ : V → Bool, (∀ v : {v // ¬ p v}, σ v = true) →
      H σ = F (fun v => σ v)) :
    Tendsto (fun t : ℝ => gibbsMean K (raisedField p g t) H) atTop
      (𝓝 (gibbsMean (fun u v : {v // p v} => K u v)
        (inducedField p K g (fun _ => true)) F)) := by
  classical
  let η₀ : {v // ¬ p v} → Bool := fun _ => true
  let G : ({v // ¬ p v} → Bool) → ℝ := fun η => if η = η₀ then 1 else 0
  let c : ℝ := ∑ _v : {v // ¬ p v}, (1 : ℝ)
  let Z : ℝ → ℝ := fun t => Real.exp (t * c)
  have hw (σ : V → Bool) :
      Tendsto (fun t : ℝ => weight K (raisedField p g t) σ / Z t) atTop
        (𝓝 (weight K g σ * G (fun v => σ v))) := by
    let η : {v // ¬ p v} → Bool := fun v => σ v
    let d : ℝ := (∑ v, spin (η v)) - c
    have heq : (fun t : ℝ => weight K (raisedField p g t) σ / Z t) =
        (fun t : ℝ => weight K g σ * Real.exp (t * d)) := by
      funext t
      have hs : (∑ v, (if p v then (0 : ℝ) else t) * spin (σ v)) =
          t * ∑ v, spin (η v) := by
        rw [← Fintype.sum_subtype_add_sum_subtype p
          (fun v => (if p v then (0 : ℝ) else t) * spin (σ v))]
        have hz : (∑ v : {v // p v}, (if p v.1 then (0 : ℝ) else t) * spin (σ v)) = 0 :=
          Finset.sum_eq_zero fun v _ => by simp only [ite_eq_left v.2, zero_mul]
        rw [hz, zero_add, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by simp only [ite_eq_right v.2, η]
      dsimp only [weight, Z]
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      simp only [interaction, raisedField, add_mul, Finset.sum_add_distrib, hs, d]
      ring
    have hfactor : Tendsto (fun t : ℝ => Real.exp (t * d)) atTop (𝓝 (G η)) := by
      by_cases hη : η = η₀
      · have hd : d = 0 := by simp [d, c, hη, η₀, spin]
        simp only [hd, mul_zero, Real.exp_zero, G, ite_eq_left hη]
        exact tendsto_const_nhds
      · have hne : ¬ ∀ v, η v = true := fun he => hη (funext he)
        obtain ⟨v, hv⟩ := not_forall.mp hne
        have hd : d < 0 := by
          dsimp only [d, c]
          refine sub_neg.mpr (Finset.sum_lt_sum (fun w _ => spin_le_one (η w))
            ⟨v, Finset.mem_univ v, ?_⟩)
          norm_num [spin, hv]
        have hbot : Tendsto (fun t : ℝ => t * d) atTop atBot := by
          refine tendsto_atBot.2 fun b => ?_
          filter_upwards [eventually_ge_atTop (b / d)] with t ht
          exact (mul_le_mul_of_nonpos_right ht hd.le).trans_eq (div_mul_cancel₀ b hd.ne)
        simp only [G, ite_eq_right hη]
        exact Real.tendsto_exp_atBot.comp hbot
    rw [heq]
    exact hfactor.const_mul (weight K g σ)
  let K₀ : {v // p v} → {v // p v} → ℝ := fun u v => K u v
  let g₀ := inducedField p K g η₀
  let a := outerWeight p K g η₀
  have hsum (U : (V → Bool) → ℝ) (f : ({v // p v} → Bool) → ℝ)
      (hu : ∀ σ : V → Bool, (∀ v : {v // ¬ p v}, σ v = true) →
        U σ = f (fun v => σ v)) :
      Tendsto (fun t : ℝ => (∑ σ, weight K (raisedField p g t) σ * U σ) / Z t)
        atTop (𝓝 (a * ∑ ξ, weight K₀ g₀ ξ * f ξ)) := by
    have heq : (∑ σ : V → Bool, weight K g σ * G (fun v => σ v) * U σ) =
        a * ∑ ξ, weight K₀ g₀ ξ * f ξ := by
      calc
        _ = ∑ σ : V → Bool, weight K g σ * (f (fun v => σ v) * G (fun v => σ v)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : (fun v : {v // ¬ p v} => σ v) = η₀
          · rw [hu σ (fun v => congrFun hσ v)]
            ring
          · simp only [G, ite_eq_right hσ, mul_zero, zero_mul]
        _ = _ := by
          rw [sum_weight_split p K hK g f G, Fintype.sum_eq_single η₀]
          · simp [G, a, K₀, g₀]
          · intro η hη
            simp [G, hη]
    rw [← heq]
    simp only [Finset.sum_div]
    refine tendsto_finsetSum _ fun σ _ => ?_
    simpa only [div_mul_eq_mul_div] using (hw σ).mul_const (U σ)
  have hden : Tendsto (fun t : ℝ => partitionFn K (raisedField p g t) / Z t)
      atTop (𝓝 (a * partitionFn K₀ g₀)) := by
    simpa only [partitionFn, mul_one] using
      hsum (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  have ha : 0 < a := Real.exp_pos _
  have hlim := (hsum H F hF).div hden (mul_pos ha (partitionFn_pos K₀ g₀)).ne'
  rw [mul_div_mul_left _ _ ha.ne'] at hlim
  refine hlim.congr fun t => ?_
  have ht : 0 < Z t := Real.exp_pos _
  rw [Pi.div_apply, gibbsMean, div_div_eq_mul_div, div_mul_cancel₀ _ ht.ne']

end

omit [DecidableEq S] in
private theorem plusField_nonneg (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (Δ : Finset S) (x : Δ) : 0 ≤ boxField J .plus h Δ x := by
  change 0 ≤ h x + ((∑' y, J x y) - ∑ y ∈ Δ, J x y)
  exact add_nonneg (hh x) (sub_nonneg.mpr
    ((hJ.summable x).sum_le_tsum Δ (fun y _ => hJ.nonneg x y)))

private theorem tendsto_plus_box (hJ : Ferro J) (h : S → ℝ) (hΛΔ : Λ ⊆ Δ)
    (F : (S → Bool) → ℝ) :
    Tendsto (fun t : ℝ => gibbsMean (boxJ J Δ)
      (raisedField (fun v : Δ => (v : S) ∈ Λ) (boxField J .plus h Δ) t)
      (fun σ => F (extend Δ σ))) atTop (𝓝 (boxMean J .plus h Λ F)) := by
  let p : Δ → Prop := fun v => (v : S) ∈ Λ
  let e : {v // p v} ≃ Λ := subboxEquiv hΛΔ
  let G : ({v // p v} → Bool) → ℝ :=
    fun ξ => F (extend Λ (fun w => ξ (e.symm w)))
  have hsum (f : S → ℝ) :
      (∑ v : {v // ¬ p v}, f v.1.1) = (∑ y ∈ Δ, f y) - ∑ y ∈ Λ, f y := by
    rw [← Finset.sum_sdiff_eq_sub hΛΔ]
    refine Finset.sum_bij (fun (v : {v // ¬ p v}) _ => v.1.1) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩
    · intro v _ w _ hvw
      exact Subtype.ext (Subtype.ext hvw)
    · intro y hy
      obtain ⟨hyΔ, hyΛ⟩ := Finset.mem_sdiff.mp hy
      exact ⟨⟨⟨y, hyΔ⟩, hyΛ⟩, Finset.mem_univ _, rfl⟩
    · intro v _
      rfl
  have hfield (u : {v // p v}) :
      inducedField p (boxJ J Δ) (boxField J .plus h Δ) (fun _ => true) u =
        boxField J .plus h Λ (e u) := by
    have hu : (e u).1 = u.1.1 := rfl
    have hone : spin true = 1 := by simp [spin]
    simp only [inducedField, boxJ, boxField, hu, hone, mul_one]
    rw [hsum (J u.1.1)]
    ring
  have hsmall :
      gibbsMean (fun u v : {v // p v} => boxJ J Δ u v)
        (inducedField p (boxJ J Δ) (boxField J .plus h Δ) (fun _ => true)) G =
        boxMean J .plus h Λ F :=
    gibbsMean_relabel e (fun u v : {v // p v} => boxJ J Δ u v) (boxJ J Λ)
      (inducedField p (boxJ J Δ) (boxField J .plus h Δ) (fun _ => true))
      (boxField J .plus h Λ) (fun _ _ => rfl) hfield (fun σ => F (extend Λ σ))
  rw [← hsmall]
  refine tendsto_raised_mean p (boxJ J Δ) (fun u v => hJ.symm u v)
    (boxField J .plus h Δ) (fun σ => F (extend Δ σ)) G ?_
  intro σ hσ
  change F (extend Δ σ) = F (extend Λ (fun w => σ (e.symm w).1))
  refine congrArg F ?_
  funext x
  by_cases hx : x ∈ Λ
  · exact (extend_subbox hΛΔ σ hx).symm
  · by_cases hxΔ : x ∈ Δ
    · simp only [extend, dite_eq_left hxΔ, dite_eq_right hx]
      exact hσ ⟨⟨x, hxΔ⟩, hx⟩
    · simp only [extend, dite_eq_right hxΔ, dite_eq_right hx]

theorem plus_anti (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (hΛΔ : Λ ⊆ Δ) :
    boxMean J .plus h Δ (monomial A) ≤ boxMean J .plus h Λ (monomial A) := by
  let p : Δ → Prop := fun v => (v : S) ∈ Λ
  let g := boxField J .plus h Δ
  refine ge_of_tendsto (tendsto_plus_box hJ h hΛΔ (monomial A)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  obtain ⟨m, hm⟩ := monomial_extend_eq_spinProd A Δ
  rw [boxMean, hm]
  exact gibbsMean_spinProd_mono (boxJ J Δ) (boxJ J Δ)
    (fun u v => hJ.nonneg u v) (fun _ _ => le_rfl)
    g (raisedField p g t) (plusField_nonneg hJ hh Δ) (le_raisedField p g ht) m

theorem plus_cov_mono
    (hanti : ∀ (V : Type u) [Fintype V] [DecidableEq V] (K : V → V → ℝ),
      (∀ x y, 0 ≤ K x y) → ∀ g k : V → ℝ, (∀ v, 0 ≤ g v) → (∀ v, g v ≤ k v) →
        ∀ x y, spinCov K k x y ≤ spinCov K g x y)
    (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) {x y : S}
    (hΛΔ : Λ ⊆ Δ) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    cov (boxMean J .plus h Λ) (coord x) (coord y) ≤
      cov (boxMean J .plus h Δ) (coord x) (coord y) := by
  let p : Δ → Prop := fun v => (v : S) ∈ Λ
  let g := boxField J .plus h Δ
  have hlim := (tendsto_plus_box hJ h hΛΔ
    (fun σ => coord x σ * coord y σ)).sub
      ((tendsto_plus_box hJ h hΛΔ (coord x)).mul
        (tendsto_plus_box hJ h hΛΔ (coord y)))
  unfold cov
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hxy := hanti (↥Δ) (boxJ J Δ) (fun u v => hJ.nonneg u v)
    g (raisedField p g t) (plusField_nonneg hJ hh Δ) (le_raisedField p g ht)
    ⟨x, hΛΔ hx⟩ ⟨y, hΛΔ hy⟩
  simpa only [spinCov, spinMean, boxMean, coord, extend, dite_eq_left (hΛΔ hx),
    dite_eq_left (hΛΔ hy), Pi.sub_apply, Pi.mul_apply, p, g] using hxy

end LatticeGibbs

end
