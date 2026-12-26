-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Adapted from CriticalGlauber for arbitrary finite graphs.

public import FoundationA.Finite

/-!
# Conditional means of increasing functions on finite spin systems

A positive weight on spin configurations of a finite set that satisfies the lattice condition of
Fortuin, Kasteleyn and Ginibre.  `pinMean w P η F` is the mean of `F` given that the spins in `P`
have the values `η`.

* The conditional mean of an increasing function increases with the pinned values.
* `pinRange w P η B F` is the range `D(F, B)` of the conditional mean over the assignments of `B`.
  Revealing further spins does not increase it on average (3.1).
* `abs_pinCov_le_reveal`: when a separating set is revealed patch by patch, the covariance of an
  increasing function `F` with `W` is at most the sum over the patches of the largest step of `W`
  times the range of `F` on the patch.  This is the martingale bound behind (3.4).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Finset

namespace LatticeGibbs

variable {V : Type*}

/-- A positive weight with the lattice condition. -/
structure IsSpinWeight (w : (V → Bool) → ℝ) : Prop where
  pos : ∀ σ, 0 < w σ
  super : ∀ a b, w a * w b ≤ w (a ⊓ b) * w (a ⊔ b)

open scoped Classical in
/-- The weight restricted to the configurations that agree with `η` on `P`. -/
noncomputable def pinWeight (w : (V → Bool) → ℝ) (P : Set V) (η σ : V → Bool) : ℝ :=
  if ∀ x ∈ P, σ x = η x then w σ else 0

open scoped Classical in
/-- The configuration `η`, changed to the constant value `b` on `B`. -/
noncomputable def setOn (B : Set V) (b : Bool) (η : V → Bool) (x : V) : Bool :=
  if x ∈ B then b else η x

variable [Fintype V] [DecidableEq V]

/-- The mean of `F` given that the spins in `P` have the values `η`. -/
noncomputable def pinMean (w : (V → Bool) → ℝ) (P : Set V) (η : V → Bool)
    (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, pinWeight w P η σ * F σ) / ∑ σ, pinWeight w P η σ

/-- The conditional covariance. -/
noncomputable def pinCov (w : (V → Bool) → ℝ) (P : Set V) (η : V → Bool)
    (F G : (V → Bool) → ℝ) : ℝ :=
  pinMean w P η (fun σ => F σ * G σ) - pinMean w P η F * pinMean w P η G

/-- The range of the conditional mean of an increasing function over the assignments of `B`. -/
noncomputable def pinRange (w : (V → Bool) → ℝ) (P : Set V) (η : V → Bool) (B : Set V)
    (F : (V → Bool) → ℝ) : ℝ :=
  pinMean w (P ∪ B) (setOn B true η) F - pinMean w (P ∪ B) (setOn B false η) F

theorem pinWeight_of_agree (w : (V → Bool) → ℝ) {P : Set V} {η σ : V → Bool}
    (h : ∀ x ∈ P, σ x = η x) : pinWeight w P η σ = w σ := by
  simp only [pinWeight, ite_eq_left h]

theorem pinWeight_of_not (w : (V → Bool) → ℝ) {P : Set V} {η σ : V → Bool}
    (h : ¬ ∀ x ∈ P, σ x = η x) : pinWeight w P η σ = 0 := by
  simp only [pinWeight, ite_eq_right h]

theorem pinWeight_congr (w : (V → Bool) → ℝ) {P : Set V} {η η' : V → Bool}
    (h : ∀ x ∈ P, η x = η' x) (σ : V → Bool) : pinWeight w P η σ = pinWeight w P η' σ := by
  have hiff : (∀ x ∈ P, σ x = η x) ↔ ∀ x ∈ P, σ x = η' x :=
    ⟨fun hs x hx => (hs x hx).trans (h x hx), fun hs x hx => (hs x hx).trans (h x hx).symm⟩
  by_cases hs : ∀ x ∈ P, σ x = η x
  · rw [pinWeight_of_agree w hs, pinWeight_of_agree w (hiff.mp hs)]
  · rw [pinWeight_of_not w hs, pinWeight_of_not w fun h' => hs (hiff.mpr h')]

section Basic

variable {w : (V → Bool) → ℝ} (hw : IsSpinWeight w)

include hw

theorem pinWeight_nonneg (P : Set V) (η σ : V → Bool) : 0 ≤ pinWeight w P η σ := by
  by_cases h : ∀ x ∈ P, σ x = η x
  · rw [pinWeight_of_agree w h]; exact (hw.pos σ).le
  · rw [pinWeight_of_not w h]

theorem sum_pinWeight_pos (P : Set V) (η : V → Bool) : 0 < ∑ σ, pinWeight w P η σ := by
  refine Finset.sum_pos' (fun σ _ => pinWeight_nonneg hw P η σ) ⟨η, mem_univ _, ?_⟩
  rw [pinWeight_of_agree w fun _ _ => rfl]
  exact hw.pos η

theorem pinMean_const (P : Set V) (η : V → Bool) (c : ℝ) : pinMean w P η (fun _ => c) = c := by
  rw [pinMean, ← Finset.sum_mul, mul_div_assoc, mul_comm, div_mul_cancel₀]
  exact (sum_pinWeight_pos hw P η).ne'

omit hw in
theorem pinMean_add (P : Set V) (η : V → Bool) (F G : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => F σ + G σ) = pinMean w P η F + pinMean w P η G := by
  simp only [pinMean, mul_add, Finset.sum_add_distrib, add_div]

omit hw in
theorem pinMean_sub (P : Set V) (η : V → Bool) (F G : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => F σ - G σ) = pinMean w P η F - pinMean w P η G := by
  simp only [pinMean, mul_sub, Finset.sum_sub_distrib, sub_div]

omit hw in
theorem pinMean_const_mul (P : Set V) (η : V → Bool) (c : ℝ) (F : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => c * F σ) = c * pinMean w P η F := by
  simp only [pinMean, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

omit hw in
theorem pinMean_mul_const (P : Set V) (η : V → Bool) (c : ℝ) (F : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => F σ * c) = pinMean w P η F * c := by
  simp only [mul_comm _ c, pinMean_const_mul]

omit hw in
theorem pinMean_list_sum {ι : Type*} (P : Set V) (η : V → Bool) (l : List ι)
    (F : ι → (V → Bool) → ℝ) :
    pinMean w P η (fun σ => (l.map fun i => F i σ).sum)
      = (l.map fun i => pinMean w P η (F i)).sum := by
  induction l with
  | nil => simp [pinMean]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [pinMean_add, ih]

omit hw in
theorem pinMean_sum {ι : Type*} (P : Set V) (η : V → Bool) (s : Finset ι)
    (F : ι → (V → Bool) → ℝ) :
    pinMean w P η (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, pinMean w P η (F i) := by
  simp only [pinMean, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Only the configurations that agree with the pins matter. -/
theorem pinMean_le_pinMean (P : Set V) (η : V → Bool) {F G : (V → Bool) → ℝ}
    (h : ∀ σ, (∀ x ∈ P, σ x = η x) → F σ ≤ G σ) : pinMean w P η F ≤ pinMean w P η G := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_)
    (sum_pinWeight_pos hw P η).le
  by_cases hs : ∀ x ∈ P, σ x = η x
  · exact mul_le_mul_of_nonneg_left (h σ hs) (pinWeight_nonneg hw P η σ)
  · rw [pinWeight_of_not w hs, zero_mul, zero_mul]

omit hw in
theorem pinMean_congr (P : Set V) {η η' : V → Bool} (hη : ∀ x ∈ P, η x = η' x)
    {F G : (V → Bool) → ℝ} (h : ∀ σ, (∀ x ∈ P, σ x = η x) → F σ = G σ) :
    pinMean w P η F = pinMean w P η' G := by
  unfold pinMean
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← pinWeight_congr w hη σ]
    by_cases hs : ∀ x ∈ P, σ x = η x
    · rw [h σ hs]
    · rw [pinWeight_of_not w hs, zero_mul, zero_mul]
  · exact Finset.sum_congr rfl fun σ _ => pinWeight_congr w hη σ

theorem abs_pinMean_le (P : Set V) (η : V → Bool) (F : (V → Bool) → ℝ) :
    |pinMean w P η F| ≤ pinMean w P η fun σ => |F σ| := by
  rw [abs_le]
  constructor
  · have h := pinMean_le_pinMean hw P η (F := fun σ => (-1) * |F σ|) (G := F)
      fun σ _ => by have := neg_abs_le (F σ); linarith
    rw [pinMean_const_mul] at h
    linarith
  · exact pinMean_le_pinMean hw P η fun σ _ => le_abs_self _

theorem abs_pinMean_le_of_le (P : Set V) (η : V → Bool) {F : (V → Bool) → ℝ} {c : ℝ}
    (h : ∀ σ, (∀ x ∈ P, σ x = η x) → |F σ| ≤ c) : |pinMean w P η F| ≤ c := by
  refine (abs_pinMean_le hw P η F).trans ?_
  have := pinMean_le_pinMean hw P η (G := fun _ => c) h
  rwa [pinMean_const hw] at this

/-! ### Association and monotonicity -/

theorem pinWeight_super {P : Set V} {η η' : V → Bool} (h : ∀ x ∈ P, η x ≤ η' x)
    (a b : V → Bool) :
    pinWeight w P η a * pinWeight w P η' b ≤ pinWeight w P η (a ⊓ b) * pinWeight w P η' (a ⊔ b) := by
  by_cases ha : ∀ x ∈ P, a x = η x
  · by_cases hb : ∀ x ∈ P, b x = η' x
    · have hinf : ∀ x ∈ P, (a ⊓ b) x = η x := fun x hx => by
        rw [Pi.inf_apply, ha x hx, hb x hx, inf_eq_left.mpr (h x hx)]
      have hsup : ∀ x ∈ P, (a ⊔ b) x = η' x := fun x hx => by
        rw [Pi.sup_apply, ha x hx, hb x hx, sup_eq_right.mpr (h x hx)]
      rw [pinWeight_of_agree w ha, pinWeight_of_agree w hb, pinWeight_of_agree w hinf,
        pinWeight_of_agree w hsup]
      exact hw.super a b
    · rw [pinWeight_of_not w hb, mul_zero]
      exact mul_nonneg (pinWeight_nonneg hw _ _ _) (pinWeight_nonneg hw _ _ _)
  · rw [pinWeight_of_not w ha, zero_mul]
    exact mul_nonneg (pinWeight_nonneg hw _ _ _) (pinWeight_nonneg hw _ _ _)

omit hw in
theorem exists_shift_nonneg (F : (V → Bool) → ℝ) : ∃ c : ℝ, ∀ σ, 0 ≤ F σ + c :=
  ⟨∑ σ, |F σ|, fun σ => by
    have h1 := Finset.single_le_sum (f := fun σ => |F σ|) (fun τ _ => abs_nonneg (F τ)) (mem_univ σ)
    have h2 := neg_abs_le (F σ)
    linarith⟩

/-- The conditional mean of an increasing function increases with the pinned values. -/
theorem pinMean_mono_pins {P : Set V} {η η' : V → Bool} (h : ∀ x ∈ P, η x ≤ η' x)
    {F : (V → Bool) → ℝ} (hF : Monotone F) : pinMean w P η F ≤ pinMean w P η' F := by
  obtain ⟨c, hc⟩ := exists_shift_nonneg F
  have hZ := sum_pinWeight_pos hw P η
  have hZ' := sum_pinWeight_pos hw P η'
  have key := holley (μ := fun σ => F σ + c)
    (f := fun σ => pinWeight w P η σ / ∑ σ, pinWeight w P η σ)
    (g := fun σ => pinWeight w P η' σ / ∑ σ, pinWeight w P η' σ)
    hc (fun σ => div_nonneg (pinWeight_nonneg hw P η σ) hZ.le)
    (fun σ => div_nonneg (pinWeight_nonneg hw P η' σ) hZ'.le)
    (fun a b hab => by have := hF hab; simp only; linarith)
    (by rw [← Finset.sum_div, ← Finset.sum_div, div_self hZ.ne', div_self hZ'.ne'])
    (fun a b => by
      rw [div_mul_div_comm, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (pinWeight_super hw h a b) (mul_pos hZ hZ').le)
  have hform : ∀ ζ : V → Bool,
      ∑ σ, (F σ + c) * (pinWeight w P ζ σ / ∑ σ, pinWeight w P ζ σ) = pinMean w P ζ F + c := by
    intro ζ
    have h1 := pinMean_add (w := w) P ζ F fun _ => c
    rw [pinMean_const hw] at h1
    rw [← h1, pinMean, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hform, hform] at key
  linarith

/-- Increasing functions are positively correlated. -/
theorem pinCov_nonneg (P : Set V) (η : V → Bool) {F G : (V → Bool) → ℝ} (hF : Monotone F)
    (hG : Monotone G) : 0 ≤ pinCov w P η F G := by
  obtain ⟨c, hc⟩ := exists_shift_nonneg F
  obtain ⟨d, hd⟩ := exists_shift_nonneg G
  have hZ := sum_pinWeight_pos hw P η
  have key := fkg (μ := pinWeight w P η) (f := fun σ => F σ + c) (g := fun σ => G σ + d)
    (pinWeight_nonneg hw P η) hc hd (fun a b hab => by have := hF hab; simp only; linarith)
    (fun a b hab => by have := hG hab; simp only; linarith)
    (fun a b => pinWeight_super hw (fun _ _ => le_rfl) a b)
  have h1 : pinMean w P η (fun σ => F σ + c) * pinMean w P η (fun σ => G σ + d)
      ≤ pinMean w P η fun σ => (F σ + c) * (G σ + d) := by
    unfold pinMean
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
    nlinarith [key]
  have h2 : (fun σ => (F σ + c) * (G σ + d))
      = fun σ => F σ * G σ + (F σ * d + (c * G σ + c * d)) := by funext σ; ring
  rw [h2, pinMean_add, pinMean_add, pinMean_add, pinMean_add, pinMean_add, pinMean_mul_const,
    pinMean_const_mul, pinMean_const hw, pinMean_const hw, pinMean_const hw] at h1
  unfold pinCov
  linarith

/-! ### The tower property -/

/-- Averaging over the spins of a larger pinned set gives back the conditional mean. -/
theorem pinMean_tower {P Q : Set V} (hPQ : P ⊆ Q) (η : V → Bool) (F : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => pinMean w Q σ F) = pinMean w P η F := by
  have hsym : ∀ σ τ, pinWeight w P η σ * (pinWeight w Q σ τ / ∑ ρ, pinWeight w Q σ ρ)
      = pinWeight w P η τ * (pinWeight w Q τ σ / ∑ ρ, pinWeight w Q τ ρ) := by
    intro σ τ
    by_cases h : ∀ x ∈ Q, τ x = σ x
    · have h' : ∀ x ∈ Q, σ x = τ x := fun x hx => (h x hx).symm
      have hZ : ∑ ρ, pinWeight w Q σ ρ = ∑ ρ, pinWeight w Q τ ρ :=
        Finset.sum_congr rfl fun ρ _ => pinWeight_congr w h' ρ
      rw [pinWeight_of_agree w h, pinWeight_of_agree w h', hZ]
      by_cases hs : ∀ x ∈ P, σ x = η x
      · have ht : ∀ x ∈ P, τ x = η x := fun x hx => (h x (hPQ hx)).trans (hs x hx)
        rw [pinWeight_of_agree w hs, pinWeight_of_agree w ht]
        ring
      · have ht : ¬ ∀ x ∈ P, τ x = η x := fun ht =>
          hs fun x hx => (h' x (hPQ hx)).trans (ht x hx)
        rw [pinWeight_of_not w hs, pinWeight_of_not w ht, zero_mul, zero_mul]
    · have h' : ¬ ∀ x ∈ Q, σ x = τ x := fun h' => h fun x hx => (h' x hx).symm
      rw [pinWeight_of_not w h, pinWeight_of_not w h', zero_div, zero_div, mul_zero, mul_zero]
  unfold pinMean
  congr 1
  calc ∑ σ, pinWeight w P η σ * ((∑ τ, pinWeight w Q σ τ * F τ) / ∑ ρ, pinWeight w Q σ ρ)
      = ∑ σ, ∑ τ, pinWeight w P η σ * (pinWeight w Q σ τ / ∑ ρ, pinWeight w Q σ ρ) * F τ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ τ, ∑ σ, pinWeight w P η τ * (pinWeight w Q τ σ / ∑ ρ, pinWeight w Q τ ρ) * F τ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by rw [hsym]
    _ = ∑ τ, pinWeight w P η τ * F τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
          div_self (sum_pinWeight_pos hw Q τ).ne', mul_one]

/-- A factor that depends on the pinned spins only can be taken out. -/
theorem pinMean_mul_of_dependsOn {Q : Set V} (σ : V → Bool) {φ : (V → Bool) → ℝ}
    (hφ : ∀ a b : V → Bool, (∀ x ∈ Q, a x = b x) → φ a = φ b) (F : (V → Bool) → ℝ) :
    pinMean w Q σ (fun τ => φ τ * F τ) = φ σ * pinMean w Q σ F := by
  rw [← pinMean_const_mul]
  exact pinMean_congr Q (fun _ _ => rfl) fun τ hτ => by rw [hφ τ σ hτ]

omit hw in
theorem pinMean_dependsOn (Q : Set V) (F : (V → Bool) → ℝ) (a b : V → Bool)
    (h : ∀ x ∈ Q, a x = b x) : pinMean w Q a F = pinMean w Q b F :=
  pinMean_congr Q h fun _ _ => rfl

/-- The covariance of a function with a conditional mean. -/
theorem pinMean_mul_tower {P Q : Set V} (hPQ : P ⊆ Q) (η : V → Bool) {φ : (V → Bool) → ℝ}
    (hφ : ∀ a b : V → Bool, (∀ x ∈ Q, a x = b x) → φ a = φ b) (F : (V → Bool) → ℝ) :
    pinMean w P η (fun σ => φ σ * F σ) = pinMean w P η fun σ => φ σ * pinMean w Q σ F := by
  rw [← pinMean_tower hw hPQ η fun σ => φ σ * F σ]
  exact congrArg _ (funext fun σ => pinMean_mul_of_dependsOn hw σ hφ F)

/-- The law of total covariance. -/
theorem pinCov_total {P Q : Set V} (hPQ : P ⊆ Q) (η : V → Bool) (F G : (V → Bool) → ℝ) :
    pinCov w P η F G = pinCov w P η (fun σ => pinMean w Q σ F) (fun σ => pinMean w Q σ G)
      + pinMean w P η fun σ => pinCov w Q σ F G := by
  unfold pinCov
  rw [pinMean_sub, pinMean_tower hw hPQ, pinMean_tower hw hPQ, pinMean_tower hw hPQ]
  ring

/-! ### The range of a conditional mean -/

omit hw in
theorem setOn_of_mem {B : Set V} {b : Bool} {η : V → Bool} {x : V} (h : x ∈ B) :
    setOn B b η x = b := by simp only [setOn, ite_eq_left h]

omit hw in
theorem setOn_of_notMem {B : Set V} {b : Bool} {η : V → Bool} {x : V} (h : x ∉ B) :
    setOn B b η x = η x := by simp only [setOn, ite_eq_right h]

omit hw in
theorem setOn_mono (B : Set V) (b : Bool) : Monotone (setOn B b) := fun η η' h x => by
  by_cases hx : x ∈ B
  · rw [setOn_of_mem hx, setOn_of_mem hx]
  · rw [setOn_of_notMem hx, setOn_of_notMem hx]; exact h x

omit hw in
theorem le_setOn_true (B : Set V) (η : V → Bool) (x : V) : η x ≤ setOn B true η x := by
  by_cases hx : x ∈ B
  · rw [setOn_of_mem hx]; exact Bool.le_true _
  · rw [setOn_of_notMem hx]

omit hw in
theorem setOn_false_le (B : Set V) (η : V → Bool) (x : V) : setOn B false η x ≤ η x := by
  by_cases hx : x ∈ B
  · rw [setOn_of_mem hx]; exact Bool.false_le _
  · rw [setOn_of_notMem hx]

/-- The conditional mean given the spins on `P ∪ B` lies between the two extreme ones. -/
theorem pinMean_le_top {P B : Set V} {η σ : V → Bool} (hσ : ∀ x ∈ P, σ x = η x)
    {Q : Set V} (hPQ : P ⊆ Q) (hQ : Q ⊆ P ∪ B) {F : (V → Bool) → ℝ} (hF : Monotone F) :
    pinMean w Q σ F ≤ pinMean w (P ∪ B) (setOn B true η) F := by
  rw [← pinMean_tower hw hQ σ F]
  have h := pinMean_le_pinMean hw Q σ (F := fun τ => pinMean w (P ∪ B) τ F)
    (G := fun _ => pinMean w (P ∪ B) (setOn B true η) F) fun τ hτ => by
      refine pinMean_mono_pins hw (fun x hx => ?_) hF
      by_cases hxB : x ∈ B
      · rw [setOn_of_mem hxB]; exact Bool.le_true _
      · have hxP : x ∈ P := hx.resolve_right hxB
        rw [setOn_of_notMem hxB, hτ x (hPQ hxP), hσ x hxP]
  rwa [pinMean_const hw] at h

theorem bot_le_pinMean {P B : Set V} {η σ : V → Bool} (hσ : ∀ x ∈ P, σ x = η x)
    {Q : Set V} (hPQ : P ⊆ Q) (hQ : Q ⊆ P ∪ B) {F : (V → Bool) → ℝ} (hF : Monotone F) :
    pinMean w (P ∪ B) (setOn B false η) F ≤ pinMean w Q σ F := by
  rw [← pinMean_tower hw hQ σ F]
  have h := pinMean_le_pinMean hw Q σ (G := fun τ => pinMean w (P ∪ B) τ F)
    (F := fun _ => pinMean w (P ∪ B) (setOn B false η) F) fun τ hτ => by
      refine pinMean_mono_pins hw (fun x hx => ?_) hF
      by_cases hxB : x ∈ B
      · rw [setOn_of_mem hxB]; exact Bool.false_le _
      · have hxP : x ∈ P := hx.resolve_right hxB
        rw [setOn_of_notMem hxB, hτ x (hPQ hxP), hσ x hxP]
  rwa [pinMean_const hw] at h

theorem pinRange_nonneg (P : Set V) (η : V → Bool) (B : Set V) {F : (V → Bool) → ℝ}
    (hF : Monotone F) : 0 ≤ pinRange w P η B F := by
  have h1 := pinMean_le_top hw (P := P) (Q := P) (B := B) (η := η) (σ := η) (fun x _ => rfl)
    subset_rfl Set.subset_union_left hF
  have h2 := bot_le_pinMean hw (P := P) (Q := P) (B := B) (η := η) (σ := η) (fun x _ => rfl)
    subset_rfl Set.subset_union_left hF
  unfold pinRange
  linarith

/-- Two conditional means with pins inside `P ∪ B` differ by at most the range. -/
theorem abs_pinMean_sub_le_range {P B : Set V} {η σ τ : V → Bool} (hσ : ∀ x ∈ P, σ x = η x)
    (hτ : ∀ x ∈ P, τ x = η x) {Q Q' : Set V} (hPQ : P ⊆ Q) (hQ : Q ⊆ P ∪ B) (hPQ' : P ⊆ Q')
    (hQ' : Q' ⊆ P ∪ B) {F : (V → Bool) → ℝ} (hF : Monotone F) :
    |pinMean w Q σ F - pinMean w Q' τ F| ≤ pinRange w P η B F := by
  have h1 := pinMean_le_top hw hσ hPQ hQ hF
  have h2 := bot_le_pinMean hw hσ hPQ hQ hF
  have h3 := pinMean_le_top hw hτ hPQ' hQ' hF
  have h4 := bot_le_pinMean hw hτ hPQ' hQ' hF
  unfold pinRange
  rw [abs_le]
  constructor <;> linarith

/-- The range grows with the set. -/
theorem pinRange_mono (P : Set V) (η : V → Bool) {B B' : Set V} (h : B ⊆ B')
    {F : (V → Bool) → ℝ} (hF : Monotone F) : pinRange w P η B F ≤ pinRange w P η B' F := by
  have h1 := pinMean_le_pinMean hw (P ∪ B) (setOn B true η)
    (F := fun τ => pinMean w (P ∪ B') τ F)
    (G := fun _ => pinMean w (P ∪ B') (setOn B' true η) F) fun τ hτ => by
      refine pinMean_mono_pins hw (fun x hx => ?_) hF
      by_cases hxB : x ∈ B'
      · rw [setOn_of_mem hxB]; exact Bool.le_true _
      · have hxP : x ∈ P := hx.resolve_right hxB
        rw [setOn_of_notMem hxB, hτ x (Or.inl hxP), setOn_of_notMem fun hh => hxB (h hh)]
  have h2 := pinMean_le_pinMean hw (P ∪ B) (setOn B false η)
    (G := fun τ => pinMean w (P ∪ B') τ F)
    (F := fun _ => pinMean w (P ∪ B') (setOn B' false η) F) fun τ hτ => by
      refine pinMean_mono_pins hw (fun x hx => ?_) hF
      by_cases hxB : x ∈ B'
      · rw [setOn_of_mem hxB]; exact Bool.false_le _
      · have hxP : x ∈ P := hx.resolve_right hxB
        rw [setOn_of_notMem hxB, hτ x (Or.inl hxP), setOn_of_notMem fun hh => hxB (h hh)]
  rw [pinMean_const hw, pinMean_tower hw (Set.union_subset_union_right P h)] at h1 h2
  unfold pinRange
  linarith

/-- **(3.1).**  Revealing further spins does not increase the range on average. -/
theorem pinMean_pinRange_le {P Q : Set V} (hPQ : P ⊆ Q) (η : V → Bool) (B : Set V)
    {F : (V → Bool) → ℝ} (hF : Monotone F) :
    pinMean w P η (fun σ => pinRange w Q σ B F) ≤ pinRange w P η B F := by
  have hsub : P ∪ B ⊆ Q ∪ B := Set.union_subset_union_left B hPQ
  have hmono : ∀ b : Bool, Monotone fun σ => pinMean w (Q ∪ B) (setOn B b σ) F := fun b σ τ h =>
    pinMean_mono_pins hw (fun x _ => setOn_mono B b h x) hF
  have hself : ∀ b : Bool, pinMean w (P ∪ B) (setOn B b η)
      (fun τ => pinMean w (Q ∪ B) (setOn B b τ) F) = pinMean w (P ∪ B) (setOn B b η) F := by
    intro b
    rw [← pinMean_tower hw hsub (setOn B b η) F]
    refine pinMean_congr _ (fun _ _ => rfl) fun τ hτ => pinMean_congr _ (fun x _ => ?_)
      fun _ _ => rfl
    by_cases hx : x ∈ B
    · rw [setOn_of_mem hx, hτ x (Or.inr hx), setOn_of_mem hx]
    · rw [setOn_of_notMem hx]
  have htop := pinMean_le_top hw (P := P) (Q := P) (B := B) (σ := η) (η := η) (fun x _ => rfl)
    subset_rfl Set.subset_union_left (hmono true)
  have hbot := bot_le_pinMean hw (P := P) (Q := P) (B := B) (σ := η) (η := η) (fun x _ => rfl)
    subset_rfl Set.subset_union_left (hmono false)
  rw [hself] at htop hbot
  unfold pinRange
  rw [pinMean_sub]
  linarith

/-! ### Revealing a separating set patch by patch -/

/-- **The reveal bound.**  `F` is increasing, `W` is any function.  The patches `T i`, `i ∈ l`, are
revealed one after the other, starting from the pins on `P`.  If every step changes the conditional
mean of `W` by at most `a i`, and `F` and `W` are uncorrelated when all patches are pinned, then the
covariance is at most the sum of `a i` times the range of `F` on `T i`. -/
theorem abs_pinCov_le_reveal {ι : Type*} (S : Set V) (T : ι → Set V) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {F W : (V → Bool) → ℝ} (hF : Monotone F)
    (hstep : ∀ i, ∀ Q ⊆ S, ∀ σ, |pinMean w (Q ∪ T i) σ W - pinMean w Q σ W| ≤ a i)
    (l : List ι) (hT : ∀ i ∈ l, T i ⊆ S) (P : Set V) (hP : P ⊆ S) (η : V → Bool)
    (hfree : ∀ σ, pinCov w (P ∪ ⋃ i ∈ l, T i) σ F W = 0) :
    |pinCov w P η F W| ≤ (l.map fun i => a i * pinRange w P η (T i) F).sum := by
  induction l generalizing P η with
  | nil =>
    have h := hfree η
    simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty] at h
    simp [h]
  | cons i l ih =>
    have hPQ : P ⊆ P ∪ T i := Set.subset_union_left
    have hQS : P ∪ T i ⊆ S := Set.union_subset hP (hT i List.mem_cons_self)
    rw [pinCov_total hw hPQ η F W, List.map_cons, List.sum_cons]
    have hfirst : |pinCov w P η (fun σ => pinMean w (P ∪ T i) σ F)
        fun σ => pinMean w (P ∪ T i) σ W| ≤ a i * pinRange w P η (T i) F := by
      have hcentre : pinCov w P η (fun σ => pinMean w (P ∪ T i) σ F)
          (fun σ => pinMean w (P ∪ T i) σ W)
          = pinMean w P η fun σ => (pinMean w (P ∪ T i) σ F - pinMean w P η F)
            * (pinMean w (P ∪ T i) σ W - pinMean w P η W) := by
        have hexp : (fun σ => (pinMean w (P ∪ T i) σ F - pinMean w P η F)
            * (pinMean w (P ∪ T i) σ W - pinMean w P η W))
            = fun σ => pinMean w (P ∪ T i) σ F * pinMean w (P ∪ T i) σ W
              - (pinMean w (P ∪ T i) σ F * pinMean w P η W
                + (pinMean w P η F * pinMean w (P ∪ T i) σ W
                  - pinMean w P η F * pinMean w P η W)) := by funext σ; ring
        rw [hexp, pinMean_sub, pinMean_add, pinMean_sub, pinMean_mul_const, pinMean_const_mul,
          pinMean_const hw, pinCov, pinMean_tower hw hPQ, pinMean_tower hw hPQ]
        ring
      rw [hcentre]
      refine abs_pinMean_le_of_le hw P η fun σ hσ => ?_
      rw [abs_mul, mul_comm]
      have hW : pinMean w P η W = pinMean w P σ W :=
        pinMean_dependsOn P W η σ fun x hx => (hσ x hx).symm
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (ha i)
      · rw [hW]; exact hstep i P hP σ
      · exact abs_pinMean_sub_le_range hw hσ (fun _ _ => rfl) hPQ subset_rfl subset_rfl hPQ hF
    have hsecond : |pinMean w P η fun σ => pinCov w (P ∪ T i) σ F W|
        ≤ (l.map fun j => a j * pinRange w P η (T j) F).sum := by
      refine (abs_pinMean_le hw P η _).trans ?_
      have h1 := pinMean_le_pinMean hw P η
        (F := fun σ => |pinCov w (P ∪ T i) σ F W|)
        (G := fun σ => (l.map fun j => a j * pinRange w (P ∪ T i) σ (T j) F).sum)
        fun σ _ => ih (fun j hj => hT j (List.mem_cons_of_mem i hj)) (P ∪ T i) hQS σ
          fun τ => by
            have := hfree τ
            simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, ← Set.union_assoc] at this
            exact this
      refine h1.trans ?_
      rw [pinMean_list_sum]
      refine List.sum_le_sum fun j _ => ?_
      rw [pinMean_const_mul]
      exact mul_le_mul_of_nonneg_left (pinMean_pinRange_le hw hPQ η (T j) hF) (ha j)
    exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

end Basic

end LatticeGibbs
