-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Adapted from CriticalGlauber for arbitrary finite graphs.

public import FoundationA.Finite

/-!
# The comparison inequality of Ding, Song and Sun

J. Ding, J. Song, R. Sun, *A new correlation inequality for Ising models with external fields*,
arXiv:2107.09243v3, Theorem 1.1, for finite fields.  The proof follows their induction on the number
of vertices and the number of sites where `h` does not vanish.  Fixing a spin is written as a change
of the field on its neighbours, so no infinite field occurs.
-/

@[expose] public section

open Finset

namespace LatticeGibbs

/-! ### The elementary inequality -/

/-- The choice of the auxiliary field, first case. -/
theorem exists_field_of_nonneg {a b c : ℝ} (_hb : -1 < b) (hab : b ≤ a) (_ha : a < 1)
    (hc0 : 0 ≤ c) (_hc1 : c < 1) (hs : 0 ≤ a + b) :
    ∃ d, -1 < d ∧ d < 1 ∧ (1 - d) * (1 + a * c) ≤ (1 + (a - b) / 2 * c) * (1 + a * d) ∧
      (1 + d) * (1 - b * c) ≤ (1 + (a - b) / 2 * c) * (1 + b * d) := by
  have ha0 : 0 ≤ a := by linarith
  set N := 1 + (a - b) / 2 * c with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    have : 0 ≤ (a - b) / 2 * c := mul_nonneg (by linarith) hc0
    linarith
  have hac : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hden : 0 < 1 + a * c + a * N := by
    have : 0 ≤ a * N := mul_nonneg ha0 (by linarith)
    linarith
  set d := (a + b) * c / 2 / (1 + a * c + a * N) with hd
  have hdeq : d * (1 + a * c + a * N) = (a + b) * c / 2 := div_mul_cancel₀ _ hden.ne'
  have hd0 : 0 ≤ d := div_nonneg (div_nonneg (mul_nonneg hs hc0) zero_le_two) hden.le
  have hd1 : d < 1 := by
    rw [hd, div_lt_one hden]
    have h1 : (a + b) * c ≤ 2 * a * c := mul_le_mul_of_nonneg_right (by linarith) hc0
    have : 0 ≤ a * N := mul_nonneg ha0 (by linarith)
    linarith
  -- the first inequality is an equality for this choice
  have hfirst : (1 - d) * (1 + a * c) = N * (1 + a * d) := by
    have hNval : N = 1 + (a - b) / 2 * c := hN
    have : (1 - d) * (1 + a * c) - N * (1 + a * d)
        = (1 + a * c - N) - d * (1 + a * c + a * N) := by ring
    rw [hdeq] at this
    have h2 : 1 + a * c - N = (a + b) * c / 2 := by rw [hNval]; ring
    linarith
  refine ⟨d, by linarith, hd1, hfirst.le, ?_⟩
  -- the two left sides over N add up to two
  have hsum : (1 + a * c) + (1 - b * c) = 2 * N := by rw [hN]; ring
  have hkey : 2 * (1 - d) * (1 + d) ≤ (1 + a * d) * (1 + d) + (1 + b * d) * (1 - d) := by
    nlinarith [mul_nonneg hs hd0, mul_nonneg (by linarith : 0 ≤ 2 + a - b) (sq_nonneg d)]
  have h1d : 0 < 1 - d := by linarith
  have h2 : (1 - d) * ((1 + d) * (1 - b * c)) ≤ (1 - d) * (N * (1 + b * d)) := by
    have e1 : (1 - d) * ((1 + d) * (1 - b * c))
        = 2 * (1 - d) * (1 + d) * N - (1 + d) * ((1 - d) * (1 + a * c)) := by
      have : 1 - b * c = 2 * N - (1 + a * c) := by linarith
      rw [this]; ring
    rw [e1, hfirst]
    nlinarith [mul_le_mul_of_nonneg_right hkey (by linarith : 0 ≤ N)]
  exact le_of_mul_le_mul_left h2 h1d

/-- The choice of the auxiliary field. -/
theorem exists_field {a b c : ℝ} (hb : -1 < b) (hab : b ≤ a) (ha : a < 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    ∃ d, -1 < d ∧ d < 1 ∧ (1 - d) * (1 + a * c) ≤ (1 + (a - b) / 2 * c) * (1 + a * d) ∧
      (1 + d) * (1 - b * c) ≤ (1 + (a - b) / 2 * c) * (1 + b * d) := by
  rcases le_total 0 (a + b) with hs | hs
  · exact exists_field_of_nonneg hb hab ha hc0 hc1 hs
  · obtain ⟨d, h1, h2, h3, h4⟩ := exists_field_of_nonneg (a := -b) (b := -a) (c := c)
      (by linarith) (by linarith) (by linarith) hc0 hc1 (by linarith)
    refine ⟨-d, by linarith, by linarith, ?_, ?_⟩
    · calc (1 - -d) * (1 + a * c) = (1 + d) * (1 - -a * c) := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    · calc (1 + -d) * (1 - b * c) = (1 - d) * (1 + -b * c) := by ring
        _ ≤ _ := h3
        _ = _ := by ring

/-- The step of the induction as an inequality between real numbers.  `P, Q` are the conditional
means given a plus or minus spin at the chosen vertex under `g + h`, `P', Q'` the same under `g - h`,
`P₀, Q₀` under `h`; `a, b, w` are the means at the chosen vertex without its own part `h_v`, and
`c = tanh h_v`. -/
theorem comparison_step {P Q P' Q' P₀ Q₀ a b w c : ℝ} (hPQ : Q ≤ P) (hPQ' : Q' ≤ P')
    (_hPQ₀ : Q₀ ≤ P₀) (hb : -1 < b) (hab : b ≤ a) (ha : a < 1) (hw : w < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hpin : P - Q' ≤ 2 * P₀)
    (hfield : ∀ d, -1 < d → d < 1 →
      ((P + Q) / 2 + (P - Q) / 2 * ((a + d) / (1 + a * d)))
        - ((P' + Q') / 2 + (P' - Q') / 2 * ((b + d) / (1 + b * d)))
        ≤ 2 * ((P₀ + Q₀) / 2 + (P₀ - Q₀) / 2 * w))
    (hvertex : a - b ≤ 2 * w) :
    ((P + Q) / 2 + (P - Q) / 2 * ((a + c) / (1 + a * c)))
        - ((P' + Q') / 2 + (P' - Q') / 2 * ((b - c) / (1 - b * c)))
      ≤ 2 * ((P₀ + Q₀) / 2 + (P₀ - Q₀) / 2 * ((w + c) / (1 + w * c))) := by
  obtain ⟨d, hd0, hd1, hd2, hd3⟩ := exists_field hb hab ha hc0 hc1
  have hw0 : 0 ≤ w := by linarith
  have hprod : ∀ {s t : ℝ}, -1 < s → s < 1 → -1 < t → t < 1 → 0 < 1 + s * t := by
    intro s t h1 h2 h3 h4
    nlinarith [mul_pos (by linarith : 0 < 1 + s) (by linarith : 0 < 1 + t),
      mul_pos (by linarith : 0 < 1 - s) (by linarith : 0 < 1 - t)]
  have hac : 0 < 1 + a * c := hprod (by linarith) ha (by linarith) hc1
  have hbc : 0 < 1 - b * c := by
    have := hprod (s := b) (t := -c) hb (by linarith) (by linarith) (by linarith)
    linarith
  have had : 0 < 1 + a * d := hprod (by linarith) ha hd0 hd1
  have hbd : 0 < 1 + b * d := hprod hb (by linarith) hd0 hd1
  have hwc : 0 < 1 + w * c := by nlinarith
  set N := 1 + (a - b) / 2 * c with hN
  have hNpos : 0 < N := by
    have : 0 ≤ (a - b) / 2 * c := mul_nonneg (by linarith) hc0
    linarith
  have hNw : N ≤ 1 + w * c := by
    have : (a - b) / 2 * c ≤ w * c := mul_le_mul_of_nonneg_right (by linarith) hc0
    linarith
  set α := (1 - c) / (1 + w * c) with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hwc.le
  have hαN : α * N ≤ 1 - c := by
    rw [hα, div_mul_eq_mul_div, div_le_iff₀ hwc]
    exact mul_le_mul_of_nonneg_left hNw (by linarith)
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hwc]
    have := mul_nonneg hw0 hc0
    linarith
  -- the three rational functions
  have e1 : (a + c) / (1 + a * c) = 1 - (1 - a) * (1 - c) / (1 + a * c) := by field_simp; ring
  have e2 : (b - c) / (1 - b * c) = (1 + b) * (1 - c) / (1 - b * c) - 1 := by field_simp; ring
  have e3 : (a + d) / (1 + a * d) = 1 - (1 - a) * (1 - d) / (1 + a * d) := by field_simp; ring
  have e4 : (b + d) / (1 + b * d) = (1 + b) * (1 + d) / (1 + b * d) - 1 := by field_simp; ring
  have e5 : (w + c) / (1 + w * c) = α * w + (1 - α) := by rw [hα]; field_simp; ring
  have h1 : α * ((1 - a) * (1 - d) / (1 + a * d)) ≤ (1 - a) * (1 - c) / (1 + a * c) := by
    rw [mul_div_assoc', div_le_div_iff₀ had hac]
    have : α * ((1 - d) * (1 + a * c)) ≤ (1 - c) * (1 + a * d) := by
      calc α * ((1 - d) * (1 + a * c)) ≤ α * (N * (1 + a * d)) :=
            mul_le_mul_of_nonneg_left hd2 hα0
        _ = α * N * (1 + a * d) := by ring
        _ ≤ (1 - c) * (1 + a * d) := mul_le_mul_of_nonneg_right hαN had.le
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - a)]
  have h2 : α * ((1 + b) * (1 + d) / (1 + b * d)) ≤ (1 + b) * (1 - c) / (1 - b * c) := by
    rw [mul_div_assoc', div_le_div_iff₀ hbd hbc]
    have : α * ((1 + d) * (1 - b * c)) ≤ (1 - c) * (1 + b * d) := by
      calc α * ((1 + d) * (1 - b * c)) ≤ α * (N * (1 + b * d)) :=
            mul_le_mul_of_nonneg_left hd3 hα0
        _ = α * N * (1 + b * d) := by ring
        _ ≤ (1 - c) * (1 + b * d) := mul_le_mul_of_nonneg_right hαN hbd.le
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + b)]
  have hf := mul_le_mul_of_nonneg_left (hfield d hd0 hd1) hα0
  have hp := mul_le_mul_of_nonneg_left hpin (sub_nonneg.mpr hα1)
  have h1' := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (P - Q) / 2)
  have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (P' - Q') / 2)
  rw [e3, e4] at hf
  rw [e1, e2, e5]
  clear_value α
  generalize (1 - a) * (1 - d) / (1 + a * d) = X at hf h1'
  generalize (1 + b) * (1 + d) / (1 + b * d) = Y at hf h2'
  generalize (1 - a) * (1 - c) / (1 + a * c) = X' at h1' ⊢
  generalize (1 + b) * (1 - c) / (1 - b * c) = Y' at h2' ⊢
  linarith

/-! ### One vertex -/

section Vertex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Raising the field at one vertex by `H` changes the mean of the spin at that vertex by the
addition formula of the hyperbolic tangent. -/
theorem spinMean_add_field (J : V → V → ℝ) (k k' : V → ℝ) (v : V) (H : ℝ)
    (hoff : ∀ u, u ≠ v → k' u = k u) (hv : k' v = k v + H) :
    0 < 1 + spinMean J k v * Real.tanh H ∧
      spinMean J k' v = (spinMean J k v + Real.tanh H) / (1 + spinMean J k v * Real.tanh H) := by
  have hcosh := Real.cosh_pos H
  have hweight : ∀ σ, weight J k' σ
      = Real.cosh H * (weight J k σ * (1 + spin (σ v) * Real.tanh H)) := by
    intro σ
    have hfield : ∑ u, k' u * spin (σ u) = ∑ u, k u * spin (σ u) + H * spin (σ v) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ v), ← Finset.add_sum_erase _ _ (mem_univ v), hv,
        Finset.sum_congr rfl fun u hu => by rw [hoff u (Finset.ne_of_mem_erase hu)]]
      ring
    have hexp : Real.exp (H * spin (σ v)) = Real.cosh H * (1 + spin (σ v) * Real.tanh H) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      cases σ v
      · simp only [spin, Bool.false_eq_true, ite_false, mul_neg, mul_one, neg_mul, one_mul]
        rw [← Real.cosh_sub_sinh]; field_simp; ring
      · simp only [spin, ite_true, mul_one, one_mul]
        rw [← Real.cosh_add_sinh]; field_simp
    rw [weight, weight, interaction, interaction, hfield, ← add_assoc, Real.exp_add, hexp]
    ring
  set Z := partitionFn J k with hZ
  set M := ∑ σ, weight J k σ * spin (σ v) with hM
  have hZpos : 0 < Z := partitionFn_pos J k
  have hZ' : partitionFn J k' = Real.cosh H * (Z + M * Real.tanh H) := by
    rw [partitionFn, Finset.sum_congr rfl fun σ _ => hweight σ, ← Finset.mul_sum, hZ, partitionFn,
      hM, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun σ _ => by ring)
  have hM' : ∑ σ, weight J k' σ * spin (σ v) = Real.cosh H * (M + Z * Real.tanh H) := by
    rw [Finset.sum_congr rfl fun σ _ => by rw [hweight σ], hZ, partitionFn, hM, Finset.sum_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsq : spin (σ v) * spin (σ v) = 1 := by cases σ v <;> norm_num [spin]
    linear_combination Real.cosh H * weight J k σ * Real.tanh H * hsq
  have hpos : 0 < Z + M * Real.tanh H := by
    have := partitionFn_pos J k'
    rw [hZ'] at this
    exact (mul_pos_iff_of_pos_left hcosh).mp this
  have hm : spinMean J k v = M / Z := rfl
  have hm' : spinMean J k' v = (Real.cosh H * (M + Z * Real.tanh H)) / partitionFn J k' := by
    rw [← hM']; rfl
  constructor
  · rw [hm, show 1 + M / Z * Real.tanh H = (Z + M * Real.tanh H) / Z by field_simp]
    exact div_pos hpos hZpos
  · rw [hm', hZ', hm]
    have := hpos.ne'
    field_simp

theorem abs_spinMean_lt_one (J : V → V → ℝ) (k : V → ℝ) (v : V) :
    -1 < spinMean J k v ∧ spinMean J k v < 1 := by
  have hZ := partitionFn_pos J k
  have hlt : ∀ s : Bool, 0 < ∑ σ : V → Bool, weight J k σ * (1 + spin s * spin (σ v)) := by
    intro s
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (weight_pos J k σ).le ?_)
      ⟨fun _ => s, mem_univ _, mul_pos (weight_pos J k _) ?_⟩
    · cases s <;> cases σ v <;> norm_num [spin]
    · cases s <;> norm_num [spin]
  have hexpand : ∀ s : Bool, ∑ σ : V → Bool, weight J k σ * (1 + spin s * spin (σ v))
      = partitionFn J k + spin s * ∑ σ, weight J k σ * spin (σ v) := by
    intro s
    rw [partitionFn, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h1 := hlt true
  have h2 := hlt false
  rw [hexpand] at h1 h2
  simp only [spin, ite_true, Bool.false_eq_true, ite_false, one_mul] at h1 h2
  unfold spinMean gibbsMean
  rw [lt_div_iff₀ hZ, div_lt_one hZ]
  simp only [spin] at h1 h2 ⊢
  constructor <;> linarith

/-- The mean at `o` given a plus or minus spin at `v`. -/
noncomputable def pinnedMean (J : V → V → ℝ) (k : V → ℝ) (v o : V) (ho : o ≠ v) (s : Bool) : ℝ :=
  spinMean (fun u w : {u // u ≠ v} => J u w) (fun u => k u + J u v * spin s) ⟨o, ho⟩

/-- Conditioning on the spin at `v`. -/
theorem spinMean_eq_pinned (J : V → V → ℝ) (hJ : ∀ u w, J u w = J w u) (k : V → ℝ) (v o : V)
    (ho : o ≠ v) :
    spinMean J k o = (pinnedMean J k v o ho true + pinnedMean J k v o ho false) / 2
      + (pinnedMean J k v o ho true - pinnedMean J k v o ho false) / 2 * spinMean J k v := by
  let p : V → Prop := fun u => u ≠ v
  have hnp : ¬ p v := fun h => h rfl
  have hall : ∀ w : {u // ¬ p u}, w = ⟨v, hnp⟩ := fun w => Subtype.ext (not_not.mp w.2)
  have hind : ∀ η : {u // ¬ p u} → Bool, inducedField p J k η
      = fun u : {u // p u} => k u + J u v * spin (η ⟨v, hnp⟩) := by
    intro η
    funext u
    rw [inducedField, Fintype.sum_eq_single (⟨v, hnp⟩ : {u // ¬ p u})
      fun w hw => absurd (hall w) hw]
  set A := pinnedMean J k v o ho true
  set B := pinnedMean J k v o ho false
  have hcond : ∀ η : {u // ¬ p u} → Bool,
      ∑ ξ, weight (fun u w : {u // p u} => J u w) (inducedField p J k η) ξ * spin (ξ ⟨o, ho⟩)
        = ((A + B) / 2 + (A - B) / 2 * spin (η ⟨v, hnp⟩))
          * ∑ ξ, weight (fun u w : {u // p u} => J u w) (inducedField p J k η) ξ * 1 := by
    intro η
    have hval : pinnedMean J k v o ho (η ⟨v, hnp⟩)
        = (A + B) / 2 + (A - B) / 2 * spin (η ⟨v, hnp⟩) := by
      cases η ⟨v, hnp⟩ <;> simp only [spin, ite_true, Bool.false_eq_true, ite_false, A, B] <;> ring
    rw [← hval, hind η]
    have hZ := partitionFn_pos (fun u w : {u // p u} => J u w)
      (fun u : {u // p u} => k u + J u v * spin (η ⟨v, hnp⟩))
    simp only [mul_one]
    change _ = spinMean _ _ _ * partitionFn _ _
    unfold spinMean gibbsMean
    rw [div_mul_cancel₀ _ hZ.ne']
  have h1 := sum_weight_split p J hJ k (fun ξ => spin (ξ ⟨o, ho⟩)) fun _ => 1
  have h2 := sum_weight_split p J hJ k (fun _ => 1) fun _ => 1
  have h3 := sum_weight_split p J hJ k (fun _ => 1) fun η => spin (η ⟨v, hnp⟩)
  simp only [hcond] at h1
  have hsum : ∑ σ : V → Bool, weight J k σ * spin (σ o)
      = (A + B) / 2 * ∑ σ : V → Bool, weight J k σ
        + (A - B) / 2 * ∑ σ : V → Bool, weight J k σ * spin (σ v) := by
    simp only [mul_one, one_mul] at h1 h2 h3
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun η _ => by ring
  have hZ := partitionFn_pos J k
  unfold spinMean gibbsMean
  rw [hsum]
  change ((A + B) / 2 * partitionFn J k + _) / _ = _
  field_simp

end Vertex

/-! ### The induction -/

/-- **The theorem of Ding, Song and Sun** for finite fields. -/
theorem dingSongSunComparison : DingSongSunComparison := by
  suffices H : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (J : V → V → ℝ), (∀ u v, J u v = J v u) → (∀ u v, 0 ≤ J u v) →
      ∀ m : ℕ, ∀ h : V → ℝ, (∀ v, 0 ≤ h v) → (univ.filter fun v => h v ≠ 0).card = m →
      ∀ (g : V → ℝ) (o : V), spinMean J (fun v => g v + h v) o - spinMean J (fun v => g v - h v) o
        ≤ 2 * spinMean J h o by
    intro V _ _ J hJ _ hJ0 g h hh o
    have := H _ V rfl J hJ hJ0 _ h hh rfl g o
    rw [spinMean_neg]
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro V _ _ hcard J hJ hJ0 m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro h hh hm g o
  have hzero : ∀ v, spinMean J (fun _ => 0) v = 0 := fun v => by
    have := spinMean_neg J (fun _ => 0) v
    simp only [neg_zero] at this
    linarith
  by_cases hex : ∃ v, v ≠ o ∧ h v ≠ 0
  · -- a vertex different from `o` where `h` does not vanish
    obtain ⟨v, hvo, hhv⟩ := hex
    have hov : o ≠ v := hvo.symm
    -- `h` without its part at `v`
    let h' : V → ℝ := Function.update h v 0
    have hh'v : h' v = 0 := Function.update_self _ _ _
    have hh'off : ∀ u, u ≠ v → h' u = h u := fun u hu => Function.update_of_ne hu _ _
    have hh'0 : ∀ u, 0 ≤ h' u := fun u => by
      by_cases hu : u = v
      · rw [hu, hh'v]
      · rw [hh'off u hu]; exact hh u
    have hsmaller : (univ.filter fun u => h' u ≠ 0).card < m := by
      rw [← hm]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_, fun heq => ?_⟩)
      · simp only [mem_filter, mem_univ, true_and] at hu ⊢
        by_cases huv : u = v
        · rw [huv, hh'v] at hu; exact absurd rfl hu
        · rwa [hh'off u huv] at hu
      · have : v ∈ univ.filter fun u => h' u ≠ 0 := by rw [heq]; simp [hhv]
        simp [hh'v] at this
    have ih' := ihm _ hsmaller h' hh'0 rfl
    -- the vertex removed
    have hcard' : Fintype.card {u // u ≠ v} < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (x := v) (by simp)
    let J' : {u // u ≠ v} → {u // u ≠ v} → ℝ := fun u w => J u w
    have hpin := ihn _ hcard' {u // u ≠ v} rfl J' (fun u w => hJ u w) (fun u w => hJ0 u w) _
      (fun u => h u + J u v) (fun u => add_nonneg (hh u) (hJ0 u v)) rfl (fun u => g u) ⟨o, hov⟩
    -- names for the conditional means
    set P := pinnedMean J (fun u => g u + h u) v o hov true with hP
    set Q := pinnedMean J (fun u => g u + h u) v o hov false with hQ
    set P' := pinnedMean J (fun u => g u - h u) v o hov true with hP'
    set Q' := pinnedMean J (fun u => g u - h u) v o hov false with hQ'
    set P₀ := pinnedMean J h v o hov true with hP₀
    set Q₀ := pinnedMean J h v o hov false with hQ₀
    have hmono : ∀ k : V → ℝ, pinnedMean J k v o hov false ≤ pinnedMean J k v o hov true := by
      intro k
      refine spinMean_mono (V := {u // u ≠ v}) _ (fun u w => hJ0 u w) (fun u => ?_) _
      have := hJ0 u v
      simp only [spin, ite_true, Bool.false_eq_true, ite_false]
      linarith
    have hcongr : ∀ (k k' : V → ℝ) (s : Bool), (∀ u, u ≠ v → k u = k' u) →
        pinnedMean J k v o hov s = pinnedMean J k' v o hov s := by
      intro k k' s hk
      unfold pinnedMean
      congr 1
      funext u
      rw [hk u u.2]
    have hpin' : P - Q' ≤ 2 * P₀ := by
      have e1 : P = spinMean J' (fun u => g u + (h u + J u v)) ⟨o, hov⟩ := by
        rw [hP, pinnedMean]; congr 1; funext u; simp only [spin, ite_true]; ring
      have e2 : Q' = spinMean J' (fun u => g u - (h u + J u v)) ⟨o, hov⟩ := by
        rw [hQ', pinnedMean]; congr 1; funext u
        simp only [spin, Bool.false_eq_true, ite_false]; ring
      have e3 : P₀ = spinMean J' (fun u => h u + J u v) ⟨o, hov⟩ := by
        rw [hP₀, pinnedMean]; congr 1; funext u; simp only [spin, ite_true]; ring
      rw [e1, e2, e3]
      exact hpin
    -- the means at `v` without the part `h v`
    set a := spinMean J (fun u => g u + h' u) v with ha
    set b := spinMean J (fun u => g u - h' u) v with hb
    set w := spinMean J h' v with hw
    have hvertex : a - b ≤ 2 * w := ih' g v
    have hab : b ≤ a := spinMean_mono J hJ0 (fun u => by linarith [hh'0 u]) v
    have hca := spinMean_add_field J (fun u => g u + h' u) (fun u => g u + h u) v (h v)
      (fun u hu => by rw [hh'off u hu]) (by rw [hh'v]; ring)
    have hcb := spinMean_add_field J (fun u => g u - h' u) (fun u => g u - h u) v (-h v)
      (fun u hu => by rw [hh'off u hu]) (by rw [hh'v]; ring)
    have hcw := spinMean_add_field J h' h v (h v) (fun u hu => (hh'off u hu).symm)
      (by rw [hh'v]; ring)
    have hc0 : 0 ≤ Real.tanh (h v) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (hh v)) (Real.cosh_pos _).le
    have hc1 : Real.tanh (h v) < 1 := Real.tanh_lt_one _
    have hstep := comparison_step (hmono _) (hmono _) (hmono h)
      (abs_spinMean_lt_one J (fun u => g u - h' u) v).1 hab
      (abs_spinMean_lt_one J (fun u => g u + h' u) v).2 (abs_spinMean_lt_one J h' v).2 hc0 hc1
      hpin' (fun d hd0 hd1 => ?_) hvertex
    · rw [spinMean_eq_pinned J hJ (fun u => g u + h u) v o hov,
        spinMean_eq_pinned J hJ (fun u => g u - h u) v o hov, spinMean_eq_pinned J hJ h v o hov,
        hca.2, hcb.2, hcw.2, Real.tanh_neg]
      have e1 : b + -Real.tanh (h v) = b - Real.tanh (h v) := by ring
      have e2 : 1 + b * -Real.tanh (h v) = 1 - b * Real.tanh (h v) := by ring
      rw [e1, e2]
      exact hstep
    · -- the same comparison with an auxiliary field at `v`
      let H := Real.artanh d
      have hH : Real.tanh H = d := Real.tanh_artanh ⟨hd0, hd1⟩
      let gH : V → ℝ := Function.update g v (g v + H)
      have hgv : gH v = g v + H := Function.update_self _ _ _
      have hgoff : ∀ u, u ≠ v → gH u = g u := fun u hu => Function.update_of_ne hu _ _
      have hi := ih' gH o
      have h1 := spinMean_add_field J (fun u => g u + h' u) (fun u => gH u + h' u) v H
        (fun u hu => by rw [hgoff u hu]) (by rw [hgv]; ring)
      have h2 := spinMean_add_field J (fun u => g u - h' u) (fun u => gH u - h' u) v H
        (fun u hu => by rw [hgoff u hu]) (by rw [hgv]; ring)
      rw [spinMean_eq_pinned J hJ (fun u => gH u + h' u) v o hov,
        spinMean_eq_pinned J hJ (fun u => gH u - h' u) v o hov, spinMean_eq_pinned J hJ h' v o hov,
        h1.2, h2.2, hH] at hi
      have c1 : ∀ s, pinnedMean J (fun u => gH u + h' u) v o hov s
          = pinnedMean J (fun u => g u + h u) v o hov s := fun s =>
        hcongr _ _ s fun u hu => by rw [hgoff u hu, hh'off u hu]
      have c2 : ∀ s, pinnedMean J (fun u => gH u - h' u) v o hov s
          = pinnedMean J (fun u => g u - h u) v o hov s := fun s =>
        hcongr _ _ s fun u hu => by rw [hgoff u hu, hh'off u hu]
      have c3 : ∀ s, pinnedMean J h' v o hov s = pinnedMean J h v o hov s := fun s =>
        hcongr _ _ s hh'off
      rw [c1, c1, c2, c2, c3, c3] at hi
      exact hi
  · -- `h` vanishes away from `o`
    push Not at hex
    have h1 := spinMean_add_field J g (fun u => g u + h u) o (h o)
      (fun u hu => by rw [hex u hu, add_zero]) rfl
    have h2 := spinMean_add_field J g (fun u => g u - h u) o (-h o)
      (fun u hu => by rw [hex u hu, sub_zero]) (by ring)
    have h3 := spinMean_add_field J (fun _ => 0) h o (h o) (fun u hu => hex u hu) (by ring)
    rw [hzero, zero_mul, add_zero, zero_add, div_one] at h3
    rw [h1.2, h2.2, h3.2, Real.tanh_neg]
    have hp1 := h1.1
    have hp2 := h2.1
    rw [Real.tanh_neg] at hp2
    set t := spinMean J g o
    set c := Real.tanh (h o)
    have hc0 : 0 ≤ c := by
      simp only [c]
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (hh o)) (Real.cosh_pos _).le
    have hc1 : c < 1 := Real.tanh_lt_one _
    rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_iff₀ (mul_pos hp1 hp2)]
    nlinarith [mul_nonneg hc0 (mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ 1 - c ^ 2))]

end LatticeGibbs
