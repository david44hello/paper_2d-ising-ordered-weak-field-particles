-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import FoundationA.Defs
public import FoundationA.Exponential

@[expose] public section

noncomputable section

namespace LatticeGibbs

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem gibbsMean_condition_mul (p : V → Prop) [DecidablePred p]
    (K : V → V → ℝ) (hK : ∀ x y, K x y = K y x) (g : V → ℝ)
    (f : ({x // p x} → Bool) → ℝ) (a : ({x // ¬ p x} → Bool) → ℝ) :
    gibbsMean K g (fun σ => f (fun v => σ v) * a (fun v => σ v)) =
      gibbsMean K g (fun σ => a (fun v => σ v) *
        gibbsMean (fun u v : {x // p x} => K u v)
          (inducedField p K g (fun v => σ v)) f) := by
  let J : {x // p x} → {x // p x} → ℝ := fun u v => K u v
  let q (η : {x // ¬ p x} → Bool) := gibbsMean J (inducedField p K g η) f
  have h₁ := sum_weight_split p K hK g f a
  have h₂ := sum_weight_split p K hK g (fun _ => 1) (fun η => a η * q η)
  simp only [one_mul, mul_one] at h₂
  refine congrArg (fun t : ℝ => t / partitionFn K g)
    (h₁.trans (Eq.trans ?_ h₂.symm))
  refine Finset.sum_congr rfl fun η _ => ?_
  have hq : q η * partitionFn J (inducedField p K g η) =
      ∑ ξ, weight J (inducedField p K g η) ξ * f ξ :=
    div_mul_cancel₀ _ (partitionFn_pos J (inducedField p K g η)).ne'
  rw [mul_assoc (a η)]
  exact congrArg (fun t : ℝ => outerWeight p K g η * (a η * t)) hq.symm

private theorem cov_eq_gibbsMean_centered (K : V → V → ℝ) (g : V → ℝ)
    (F G : (V → Bool) → ℝ) (c : ℝ) :
    cov (gibbsMean K g) F G =
      gibbsMean K g (fun σ => (F σ - gibbsMean K g F) * (G σ - c)) := by
  have hsub (A B : (V → Bool) → ℝ) :
      gibbsMean K g (fun σ => A σ - B σ) =
        gibbsMean K g A - gibbsMean K g B := by
    simp only [gibbsMean, mul_sub, Finset.sum_sub_distrib, sub_div]
  have hz : gibbsMean K g (fun σ => c * (F σ - gibbsMean K g F)) = 0 := by
    rw [gibbsMean_const_mul, hsub F (fun _ => gibbsMean K g F),
      gibbsMean_const, sub_self, mul_zero]
  have he : (fun σ => (F σ - gibbsMean K g F) * (G σ - c)) =
      (fun σ => (F σ * G σ - gibbsMean K g F * G σ) -
        c * (F σ - gibbsMean K g F)) := by
    funext σ
    ring
  rw [cov, he, hsub, hz, sub_zero, hsub, gibbsMean_const_mul]

private theorem gibbsMean_mul_sq_le (K : V → V → ℝ) (g : V → ℝ)
    (F G : (V → Bool) → ℝ) :
    gibbsMean K g (fun σ => F σ * G σ) ^ 2 ≤
      gibbsMean K g (fun σ => F σ * F σ) *
        gibbsMean K g (fun σ => G σ * G σ) := by
  unfold gibbsMean
  rw [div_pow, div_mul_div_comm, ← pow_two (partitionFn K g)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ ?_ ?_ ?_
  · intro σ _
    exact mul_nonneg (weight_pos K g σ).le (mul_self_nonneg (F σ))
  · intro σ _
    exact mul_nonneg (weight_pos K g σ).le (mul_self_nonneg (G σ))
  · intro σ _
    apply le_of_eq
    ring

variable (K : V → V → ℝ) (g : V → ℝ) (r : Equiv.Perm V)
variable (p : V → Prop) [DecidablePred p]
variable (hK : ∀ x y, K x y = K y x) (hr : Function.Involutive r)
variable (hKr : ∀ x y, K (r x) (r y) = K x y) (hgr : ∀ x, g (r x) = g x)
variable (hp : ∀ x, p x → ¬ p (r x))
variable (hcut : ∀ x y, p x → ¬ p y → r y ≠ y → K x y = 0)

include hK hr hKr hgr hp hcut

private theorem reflection_factorization :
    ∃ Q : ((V → Bool) → ℝ) → (V → Bool) → ℝ,
      ∀ F G : (V → Bool) → ℝ,
        (∀ σ τ : V → Bool, (∀ x, p x → σ x = τ x) → F σ = F τ) →
        (∀ σ τ : V → Bool, (∀ x, p x → σ x = τ x) → G σ = G τ) →
        gibbsMean K g (fun σ => F σ * G (σ ∘ r)) =
          gibbsMean K g (fun σ => Q F σ * Q G σ) := by
  let J : {x // p x} → {x // p x} → ℝ := fun u v => K u v
  let f (F : (V → Bool) → ℝ) (ξ : {x // p x} → Bool) :=
    F (fun x => if hx : p x then ξ ⟨x, hx⟩ else true)
  let q (F : (V → Bool) → ℝ) (η : {x // ¬ p x} → Bool) :=
    gibbsMean J (inducedField p K g η) (f F)
  let Q (F : (V → Bool) → ℝ) (σ : V → Bool) :=
    q F (fun v => σ v)
  have hcond (F G : (V → Bool) → ℝ)
      (hF : ∀ σ τ : V → Bool, (∀ x, p x → σ x = τ x) → F σ = F τ)
      (hG : ∀ σ τ : V → Bool, (∀ x, ¬ p x → σ x = τ x) → G σ = G τ) :
      gibbsMean K g (fun σ => F σ * G σ) =
        gibbsMean K g (fun σ => G σ * Q F σ) := by
    let a (η : {x // ¬ p x} → Bool) :=
      G (fun x => if hx : p x then true else η ⟨x, hx⟩)
    have hf (σ : V → Bool) : F σ = f F (fun v => σ v) := by
      dsimp only [f]
      apply hF
      intro x hx
      simp [hx]
    have ha (σ : V → Bool) : G σ = a (fun v => σ v) := by
      dsimp only [a]
      apply hG
      intro x hx
      simp [hx]
    calc
      _ = gibbsMean K g (fun σ => f F (fun v => σ v) * a (fun v => σ v)) := by
        apply congrArg (gibbsMean K g)
        funext σ
        rw [hf σ, ha σ]
      _ = gibbsMean K g (fun σ => a (fun v => σ v) * Q F σ) :=
        gibbsMean_condition_mul p K hK g (f F) a
      _ = _ := by
        apply congrArg (gibbsMean K g)
        funext σ
        rw [ha σ]
  have hQr (F : (V → Bool) → ℝ) (σ : V → Bool) :
      Q F (σ ∘ r) = Q F σ := by
    have he : inducedField p K g (fun v => σ (r v)) =
        inducedField p K g (fun v => σ v) := by
      funext u
      unfold inducedField
      refine congrArg (fun t : ℝ => g u + t) (Finset.sum_congr rfl fun v _ => ?_)
      by_cases hv : r v = v.1
      · simp only [hv]
      · simp only [hcut u v u.2 v.2 hv, zero_mul]
    exact congrArg (fun t => gibbsMean J t (f F)) he
  refine ⟨Q, ?_⟩
  intro F G hF hG
  have href : gibbsMean K g (fun σ => G (σ ∘ r) * Q F (σ ∘ r)) =
      gibbsMean K g (fun σ => G σ * Q F σ) := by
    have h := gibbsMean_relabel r K K g g
      (fun x y => (hKr x y).symm) (fun x => (hgr x).symm)
      (fun σ => G σ * Q F σ)
    rw [Function.Involutive.symm_eq_self_of_involutive r hr] at h
    exact h
  simp only [hQr] at href
  calc
    _ = gibbsMean K g (fun σ => G (σ ∘ r) * Q F σ) :=
      hcond F (fun σ => G (σ ∘ r)) hF fun σ τ he =>
        hG (σ ∘ r) (τ ∘ r) fun x hx => he (r x) (hp x hx)
    _ = gibbsMean K g (fun σ => G σ * Q F σ) := href
    _ = _ := by
      apply hcond G (Q F) hG
      intro σ τ he
      exact congrArg (q F) (funext fun v : {x // ¬ p x} => he v v.2)

theorem reflection_positive (F : (V → Bool) → ℝ)
    (hF : ∀ σ τ : V → Bool, (∀ x, p x → σ x = τ x) → F σ = F τ) :
    0 ≤ gibbsMean K g (fun σ => F σ * F (σ ∘ r)) := by
  obtain ⟨Q, hQ⟩ := reflection_factorization K g r p hK hr hKr hgr hp hcut
  rw [hQ F F hF hF]
  calc
    0 = gibbsMean K g (fun _ => 0) := (gibbsMean_const K g 0).symm
    _ ≤ gibbsMean K g (fun σ => Q F σ * Q F σ) :=
      gibbsMean_mono K g fun σ => mul_self_nonneg (Q F σ)

theorem cov_reflection_cs {x y : V} (hx : p x) (hy : p y) :
    cov (gibbsMean K g) (coord x) (coord (r y)) ^ 2 ≤
      cov (gibbsMean K g) (coord x) (coord (r x)) *
        cov (gibbsMean K g) (coord y) (coord (r y)) := by
  obtain ⟨Q, hQ⟩ := reflection_factorization K g r p hK hr hKr hgr hp hcut
  let C (z : V) (σ : V → Bool) := coord z σ - gibbsMean K g (coord z)
  have hC (z : V) (hz : p z) (σ τ : V → Bool)
      (he : ∀ v, p v → σ v = τ v) : C z σ = C z τ :=
    congrArg (fun b => spin b - gibbsMean K g (coord z)) (he z hz)
  have hcov (u v : V) (hu : p u) (hv : p v) :
      cov (gibbsMean K g) (coord u) (coord (r v)) =
        gibbsMean K g (fun σ => Q (C u) σ * Q (C v) σ) := by
    rw [cov_eq_gibbsMean_centered K g (coord u) (coord (r v))
      (gibbsMean K g (coord v))]
    exact hQ (C u) (C v) (hC u hu) (hC v hv)
  rw [hcov x y hx hy, hcov x x hx hx, hcov y y hy hy]
  exact gibbsMean_mul_sq_le K g (Q (C x)) (Q (C y))

end LatticeGibbs

end
