-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Adapted from CriticalGlauber for arbitrary finite graphs.

public import FoundationA.Finite
public import FoundationA.Griffiths
public import FoundationA.Exponential

/-!
# The inequality of Griffiths, Hurst and Sherman

For an Ising model on a finite set with nonnegative couplings and a nonnegative field the third
cumulant of three spins is not positive.  So the mean of a spin is a concave function of a constant
field, and the sum of its covariances with all spins is at most the mean divided by the field.

The proof uses four independent copies of the model and an orthogonal change of the four spins at
each site.
-/

@[expose] public section

open Finset

namespace LatticeGibbs.GHS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The orthogonal change of four spins. -/
noncomputable def rot (s : Fin 4 → Bool) : Fin 4 → ℝ :=
  ![(spin (s 0) + spin (s 1) + spin (s 2) + spin (s 3)) / 2,
    (spin (s 0) + spin (s 1) - spin (s 2) - spin (s 3)) / 2,
    (spin (s 0) - spin (s 1) + spin (s 2) - spin (s 3)) / 2,
    (-spin (s 0) + spin (s 1) + spin (s 2) - spin (s 3)) / 2]

theorem rot_orthogonal (s t : Fin 4 → Bool) :
    ∑ i, rot s i * rot t i = ∑ i, spin (s i) * spin (t i) := by
  norm_num [rot, Fin.sum_univ_four]; ring

theorem two_mul_rot_zero (s : Fin 4 → Bool) : 2 * rot s 0 = ∑ i, spin (s i) := by
  norm_num [rot, Fin.sum_univ_four]; ring

private theorem four_bool_univ :
    (Finset.univ : Finset (Fin 4 → Bool)) =
      {![false, false, false, false],
       ![false, false, false, true],
       ![false, false, true, false],
       ![false, false, true, true],
       ![false, true, false, false],
       ![false, true, false, true],
       ![false, true, true, false],
       ![false, true, true, true],
       ![true, false, false, false],
       ![true, false, false, true],
       ![true, false, true, false],
       ![true, false, true, true],
       ![true, true, false, false],
       ![true, true, false, true],
       ![true, true, true, false],
       ![true, true, true, true]} := by
  decide

private theorem sum_rot_monomial_eq (e : Fin 4 → ℕ) :
    (∑ s : Fin 4 → Bool, ∏ i, rot s i ^ e i) =
      ((2 : ℝ) ^ e 0 + (-2 : ℝ) ^ e 0) *
          (0 : ℝ) ^ e 1 * (0 : ℝ) ^ e 2 * (0 : ℝ) ^ e 3
      + ((2 : ℝ) ^ e 1 + (-2 : ℝ) ^ e 1) *
          (0 : ℝ) ^ e 0 * (0 : ℝ) ^ e 2 * (0 : ℝ) ^ e 3
      + ((2 : ℝ) ^ e 2 + (-2 : ℝ) ^ e 2) *
          (0 : ℝ) ^ e 0 * (0 : ℝ) ^ e 1 * (0 : ℝ) ^ e 3
      + ((2 : ℝ) ^ e 3 + (-2 : ℝ) ^ e 3) *
          (0 : ℝ) ^ e 0 * (0 : ℝ) ^ e 1 * (0 : ℝ) ^ e 2
      + (((1 + (-1 : ℝ) ^ e 0) * (1 + (-1 : ℝ) ^ e 1) *
            (1 + (-1 : ℝ) ^ e 2) * (1 + (-1 : ℝ) ^ e 3)
          + (1 - (-1 : ℝ) ^ e 0) * (1 - (-1 : ℝ) ^ e 1) *
            (1 - (-1 : ℝ) ^ e 2) * (1 - (-1 : ℝ) ^ e 3)) / 2) := by
  rw [four_bool_univ]
  simp (disch := decide) only
    [Finset.sum_insert, Finset.sum_singleton]
  norm_num [Fin.prod_univ_four, rot, spin]; ring

/-- All moments of the four rotated spins at one site are nonnegative. -/
theorem sum_rot_monomial_nonneg (e : Fin 4 → ℕ) :
    0 ≤ ∑ s : Fin 4 → Bool, ∏ i, rot s i ^ e i := by
  have htwo (n : ℕ) : 0 ≤ (2 : ℝ) ^ n + (-2 : ℝ) ^ n := by
    have hb : |(-2 : ℝ) ^ n| ≤ (2 : ℝ) ^ n := by
      norm_num [abs_pow]
    have hl := (abs_le.mp hb).1
    linarith
  have hsign (n : ℕ) :
      0 ≤ 1 + (-1 : ℝ) ^ n ∧ 0 ≤ 1 - (-1 : ℝ) ^ n := by
    have hb : |(-1 : ℝ) ^ n| ≤ 1 := by
      norm_num [abs_pow]
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    constructor <;> linarith
  have htwo0 := htwo (e 0)
  have htwo1 := htwo (e 1)
  have htwo2 := htwo (e 2)
  have htwo3 := htwo (e 3)
  obtain ⟨hplus0, hminus0⟩ := hsign (e 0)
  obtain ⟨hplus1, hminus1⟩ := hsign (e 1)
  obtain ⟨hplus2, hminus2⟩ := hsign (e 2)
  obtain ⟨hplus3, hminus3⟩ := hsign (e 3)
  rw [sum_rot_monomial_eq]
  positivity

/-- A monomial in the rotated spins of all sites. -/
noncomputable def mono (e : V → Fin 4 → ℕ) (σ : V → Fin 4 → Bool) : ℝ :=
  ∏ v, ∏ i, rot (σ v) i ^ e v i

omit [DecidableEq V] in
theorem mono_add (a b : V → Fin 4 → ℕ) (σ : V → Fin 4 → Bool) :
    mono (a + b) σ = mono a σ * mono b σ := by
  simp only [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq V] in
private theorem mono_nsmul (k : ℕ) (a : V → Fin 4 → ℕ)
    (σ : V → Fin 4 → Bool) :
    mono (k • a) σ = mono a σ ^ k := by
  induction k with
  | zero =>
      simp [mono]
  | succ k ih =>
      simp only [succ_nsmul, mono_add, ih, pow_succ]

theorem sum_mono_nonneg (e : V → Fin 4 → ℕ) : 0 ≤ ∑ σ : V → Fin 4 → Bool, mono e σ := by
  classical
  have h :
      0 ≤ ∏ v : V, ∑ s : Fin 4 → Bool, ∏ i, rot s i ^ e v i :=
    Finset.prod_nonneg (fun v _ => sum_rot_monomial_nonneg (e v))
  change 0 ≤ ∑ σ : V → Fin 4 → Bool, ∏ v, ∏ i, rot (σ v) i ^ e v i
  simpa only [Fintype.prod_sum] using h

/-- A function of four copies whose product with every monomial has a nonnegative sum. -/
def RotPositive (F : (V → Fin 4 → Bool) → ℝ) : Prop :=
  ∀ e : V → Fin 4 → ℕ, 0 ≤ ∑ σ, F σ * mono e σ

theorem RotPositive.mul_exp {F : (V → Fin 4 → Bool) → ℝ} (hF : RotPositive F) {c : ℝ} (hc : 0 ≤ c)
    (a : V → Fin 4 → ℕ) : RotPositive fun σ => F σ * Real.exp (c * mono a σ) := by
  classical
  intro e
  have hone (σ : V → Fin 4 → Bool) :
      HasSum
        (fun k : ℕ => F σ * ((c * mono a σ) ^ k / k.factorial) * mono e σ)
        (F σ * Real.exp (c * mono a σ) * mono e σ) := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (c * mono a σ)
    rw [← Real.exp_eq_exp_ℝ] at hs
    exact (hs.mul_left (F σ)).mul_right (mono e σ)
  have hall := hasSum_sum fun σ (_ : σ ∈ univ) => hone σ
  have hseries :
      HasSum
        (fun k : ℕ => c ^ k / k.factorial *
          ∑ σ : V → Fin 4 → Bool, F σ * mono (k • a + e) σ)
        (∑ σ : V → Fin 4 → Bool, F σ * Real.exp (c * mono a σ) * mono e σ) := by
    refine hall.congr_fun fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mono_add, mono_nsmul, mul_pow]
    ring
  rw [← hseries.tsum_eq]
  exact tsum_nonneg fun k =>
    mul_nonneg (div_nonneg (pow_nonneg hc k) (by positivity)) (hF (k • a + e))

theorem mono_single_rot (v : V) (i : Fin 4) (σ : V → Fin 4 → Bool) :
    mono (Pi.single v (Pi.single i 1)) σ = rot (σ v) i := by
  classical
  unfold mono
  rw [Finset.prod_eq_single v]
  · simp [Pi.single_apply]
  · intro w _ hw
    simp [hw]
  · simp

theorem rotPositive_exp_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (a : ι → V → Fin 4 → ℕ) :
    RotPositive fun σ => Real.exp (∑ i ∈ s, c i * mono (a i) σ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro e
      simpa only [Finset.sum_empty, Real.exp_zero, one_mul] using sum_mono_nonneg e
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi, Real.exp_add, mul_comm] using
        (ih.mul_exp (hc i) (a i))

/-- The product of the weights of four copies. -/
noncomputable def fourWeight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Fin 4 → Bool) : ℝ :=
  ∏ i, weight J g fun v => σ v i

theorem fourWeight_positive (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) : RotPositive (fourWeight J g) := by
  classical
  let c : (((V × V) × Fin 4) ⊕ V) → ℝ :=
    Sum.elim (fun p => J p.1.1 p.1.2 / 2) (fun v => 2 * g v)
  let a : (((V × V) × Fin 4) ⊕ V) → V → Fin 4 → ℕ :=
    Sum.elim
      (fun p => Pi.single p.1.1 (Pi.single p.2 1) +
        Pi.single p.1.2 (Pi.single p.2 1))
      (fun v => Pi.single v (Pi.single 0 1))
  have hc : ∀ k, 0 ≤ c k := by
    intro k
    rcases k with p | v
    · exact div_nonneg (hJ p.1.1 p.1.2) (by norm_num)
    · exact mul_nonneg (by norm_num) (hg v)
  have hweight (σ : V → Fin 4 → Bool) :
      fourWeight J g σ = Real.exp (∑ k, c k * mono (a k) σ) := by
    have hpair :
        (∑ i : Fin 4, (1 / 2 : ℝ) *
          ∑ u, ∑ v, J u v * (spin (σ u i) * spin (σ v i))) =
        ∑ u, ∑ v, ∑ i : Fin 4,
          J u v / 2 * (rot (σ u) i * rot (σ v) i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      calc
        (∑ i : Fin 4, (1 / 2 : ℝ) *
            (J u v * (spin (σ u i) * spin (σ v i)))) =
            J u v / 2 * ∑ i : Fin 4, spin (σ u i) * spin (σ v i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        _ = J u v / 2 * ∑ i : Fin 4, rot (σ u) i * rot (σ v) i := by
          rw [rot_orthogonal]
        _ = ∑ i : Fin 4, J u v / 2 * (rot (σ u) i * rot (σ v) i) := by
          rw [Finset.mul_sum]
    have hfield :
        (∑ i : Fin 4, ∑ u, g u * spin (σ u i)) =
          ∑ u, 2 * g u * rot (σ u) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, ← two_mul_rot_zero]
      ring
    simp only [fourWeight, weight, ← Real.exp_sum]
    congr 1
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, c, a,
      Sum.elim_inl, Sum.elim_inr, mono_add, mono_single_rot]
    simp only [interaction, Nat.cast_ofNat, Finset.sum_add_distrib]
    rw [hpair, hfield]
  have hp := rotPositive_exp_sum (V := V) Finset.univ c hc a
  intro e
  simpa only [hweight] using hp e

private theorem sum_fourWeight_mul_prod (J : V → V → ℝ) (g : V → ℝ)
    (F : Fin 4 → (V → Bool) → ℝ) :
    (∑ σ : V → Fin 4 → Bool,
      fourWeight J g σ * ∏ i, F i (fun v => σ v i)) =
      ∏ i, ∑ τ : V → Bool, weight J g τ * F i τ := by
  classical
  calc
    _ = ∑ σ : V → Fin 4 → Bool,
        ∏ i, weight J g (fun v => σ v i) * F i (fun v => σ v i) := by
      simp only [fourWeight, Finset.prod_mul_distrib]
    _ = ∑ τ : Fin 4 → V → Bool, ∏ i, weight J g (τ i) * F i (τ i) := by
      refine Fintype.sum_equiv
        (Equiv.piComm fun (_ : V) (_ : Fin 4) => Bool) _ _ ?_
      intro σ
      rfl
    _ = _ := by
      simp only [Fintype.prod_sum]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem sum_fourWeight_rot_cubic (J : V → V → ℝ) (g : V → ℝ) (x y z : V) :
    (∑ σ : V → Fin 4 → Bool,
      fourWeight J g σ * (rot (σ x) 1 * rot (σ y) 2 * rot (σ z) 3)) =
      -(partitionFn J g / 2) *
        ((∑ τ : V → Bool, weight J g τ *
            (spin (τ x) * spin (τ y) * spin (τ z))) * partitionFn J g ^ 2
          - (∑ τ : V → Bool, weight J g τ * (spin (τ x) * spin (τ y))) *
              (∑ τ : V → Bool, weight J g τ * spin (τ z)) * partitionFn J g
          - (∑ τ : V → Bool, weight J g τ * (spin (τ x) * spin (τ z))) *
              (∑ τ : V → Bool, weight J g τ * spin (τ y)) * partitionFn J g
          - (∑ τ : V → Bool, weight J g τ * (spin (τ y) * spin (τ z))) *
              (∑ τ : V → Bool, weight J g τ * spin (τ x)) * partitionFn J g
          + 2 * (∑ τ : V → Bool, weight J g τ * spin (τ x)) *
              (∑ τ : V → Bool, weight J g τ * spin (τ y)) *
              (∑ τ : V → Bool, weight J g τ * spin (τ z))) := by
  classical
  let b : Fin 4 → ℝ := ![1, 1, -1, -1]
  let c : Fin 4 → ℝ := ![1, -1, 1, -1]
  let d : Fin 4 → ℝ := ![-1, 1, 1, -1]
  have hprod (i : Fin 4) (f : Fin 4 → ℝ) :
      (∏ l : Fin 4, if i = l then f l else 1) = f i := by
    fin_cases i <;> simp
  have hfactor (i j k : Fin 4) :
      (∑ σ : V → Fin 4 → Bool,
        fourWeight J g σ *
          (spin (σ x i) * spin (σ y j) * spin (σ z k))) =
        ∏ l : Fin 4, ∑ τ : V → Bool, weight J g τ *
          ((if i = l then spin (τ x) else 1) *
            (if j = l then spin (τ y) else 1) *
            (if k = l then spin (τ z) else 1)) := by
    calc
      _ = ∑ σ : V → Fin 4 → Bool, fourWeight J g σ *
          ∏ l : Fin 4,
            ((if i = l then spin (σ x l) else 1) *
              (if j = l then spin (σ y l) else 1) *
              (if k = l then spin (σ z l) else 1)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 1
        simp only [Finset.prod_mul_distrib, hprod]
      _ = _ := sum_fourWeight_mul_prod J g (fun l τ =>
        (if i = l then spin (τ x) else 1) *
          (if j = l then spin (τ y) else 1) *
          (if k = l then spin (τ z) else 1))
  have hrot (σ : V → Fin 4 → Bool) :
      fourWeight J g σ * (rot (σ x) 1 * rot (σ y) 2 * rot (σ z) 3) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          (b i * c j * d k / 8) *
            (fourWeight J g σ *
              (spin (σ x i) * spin (σ y j) * spin (σ z k))) := by
    norm_num [rot, b, c, d, Fin.sum_univ_four]; ring
  calc
    _ = ∑ σ : V → Fin 4 → Bool,
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          (b i * c j * d k / 8) *
            (fourWeight J g σ *
              (spin (σ x i) * spin (σ y j) * spin (σ z k))) := by
      exact Finset.sum_congr rfl fun σ _ => hrot σ
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        ∑ σ : V → Fin 4 → Bool,
          (b i * c j * d k / 8) *
            (fourWeight J g σ *
              (spin (σ x i) * spin (σ y j) * spin (σ z k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        (b i * c j * d k / 8) *
          ∏ l : Fin 4, ∑ τ : V → Bool, weight J g τ *
            ((if i = l then spin (τ x) else 1) *
              (if j = l then spin (τ y) else 1) *
              (if k = l then spin (τ z) else 1)) := by
      simp_rw [← Finset.mul_sum, hfactor]
    _ = _ := by
      norm_num [Fin.sum_univ_four, Fin.prod_univ_four, b, c, d, partitionFn]; ring

/-- The third cumulant of three spins is not positive. -/
theorem third_cumulant_nonpos (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (x y z : V) :
    gibbsMean J g (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
      - gibbsMean J g (fun σ => spin (σ x) * spin (σ y)) * spinMean J g z
      - gibbsMean J g (fun σ => spin (σ x) * spin (σ z)) * spinMean J g y
      - gibbsMean J g (fun σ => spin (σ y) * spin (σ z)) * spinMean J g x
      + 2 * spinMean J g x * spinMean J g y * spinMean J g z ≤ 0 := by
  classical
  let e : V → Fin 4 → ℕ :=
    Pi.single x (Pi.single 1 1) + Pi.single y (Pi.single 2 1) +
      Pi.single z (Pi.single 3 1)
  have hm (σ : V → Fin 4 → Bool) :
      mono e σ = rot (σ x) 1 * rot (σ y) 2 * rot (σ z) 3 := by
    simp only [e, mono_add, mono_single_rot]
  have hp := fourWeight_positive J hJ g hg e
  have hsum :
      0 ≤ ∑ σ : V → Fin 4 → Bool,
        fourWeight J g σ * (rot (σ x) 1 * rot (σ y) 2 * rot (σ z) 3) := by
    simpa only [hm] using hp
  rw [sum_fourWeight_rot_cubic] at hsum
  let K : ℝ :=
    (∑ τ : V → Bool, weight J g τ *
        (spin (τ x) * spin (τ y) * spin (τ z))) * partitionFn J g ^ 2
      - (∑ τ : V → Bool, weight J g τ * (spin (τ x) * spin (τ y))) *
          (∑ τ : V → Bool, weight J g τ * spin (τ z)) * partitionFn J g
      - (∑ τ : V → Bool, weight J g τ * (spin (τ x) * spin (τ z))) *
          (∑ τ : V → Bool, weight J g τ * spin (τ y)) * partitionFn J g
      - (∑ τ : V → Bool, weight J g τ * (spin (τ y) * spin (τ z))) *
          (∑ τ : V → Bool, weight J g τ * spin (τ x)) * partitionFn J g
      + 2 * (∑ τ : V → Bool, weight J g τ * spin (τ x)) *
          (∑ τ : V → Bool, weight J g τ * spin (τ y)) *
          (∑ τ : V → Bool, weight J g τ * spin (τ z))
  change 0 ≤ -(partitionFn J g / 2) * K at hsum
  have hZ : 0 < partitionFn J g := partitionFn_pos J g
  have hK : K ≤ 0 := by
    by_contra hn
    have hkp : 0 < K := lt_of_not_ge hn
    exact (not_lt_of_ge hsum)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hZ)) hkp)
  have hdiv : K / partitionFn J g ^ 3 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hK (le_of_lt (pow_pos hZ 3))
  convert hdiv using 1
  dsimp only [K]
  simp only [spinMean, gibbsMean]
  field_simp [ne_of_gt hZ]

private theorem hasDerivAt_gibbsMean_const (J : V → V → ℝ)
    (F : (V → Bool) → ℝ) (h : ℝ) :
    HasDerivAt (fun t => gibbsMean J (fun _ => t) F)
      (∑ y, (gibbsMean J (fun _ => h) (fun σ => F σ * spin (σ y))
        - gibbsMean J (fun _ => h) F * spinMean J (fun _ => h) y)) h := by
  classical
  let S : (V → Bool) → ℝ := fun σ => ∑ y, spin (σ y)
  have ht (t : ℝ) (σ : V → Bool) :
      weight J (fun _ => t) σ =
        weight J (fun _ => 0) σ * Real.exp (t * S σ) := by
    simpa [linearSpin, S] using
      (weight_eq_tilt J (fun _ => (1 : ℝ)) t σ)
  have hw (σ : V → Bool) :
      HasDerivAt (fun t => weight J (fun _ => t) σ)
        (weight J (fun _ => h) σ * S σ) h := by
    convert
      (((hasDerivAt_id h).mul_const (S σ)).exp.const_mul
        (weight J (fun _ => 0) σ)) using 1
    · ext t
      exact ht t σ
    · rw [ht h σ]
      simp only [id_eq, one_mul, mul_assoc, mul_comm]
  have hN :
      HasDerivAt (fun t => ∑ σ : V → Bool, weight J (fun _ => t) σ * F σ)
        (∑ σ : V → Bool, weight J (fun _ => h) σ * S σ * F σ) h := by
    exact HasDerivAt.fun_sum (fun σ _ => (hw σ).mul_const (F σ))
  have hZ :
      HasDerivAt (fun t => partitionFn J (fun _ => t))
        (∑ σ : V → Bool, weight J (fun _ => h) σ * S σ) h := by
    unfold partitionFn
    exact HasDerivAt.fun_sum (fun σ _ => hw σ)
  have hsumF :
      (∑ y, gibbsMean J (fun _ => h) (fun σ => F σ * spin (σ y))) =
        (∑ σ : V → Bool, weight J (fun _ => h) σ * S σ * F σ) /
          partitionFn J (fun _ => h) := by
    simp only [gibbsMean, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [S, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hsumS :
      (∑ y, spinMean J (fun _ => h) y) =
        (∑ σ : V → Bool, weight J (fun _ => h) σ * S σ) /
          partitionFn J (fun _ => h) := by
    simp only [spinMean, gibbsMean, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [S, Finset.mul_sum]
  have hd := hN.div hZ (ne_of_gt (partitionFn_pos J (fun _ => h)))
  change HasDerivAt (fun t => gibbsMean J (fun _ => t) F) _ h at hd
  convert hd using 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumF, hsumS]
  unfold gibbsMean
  field_simp [ne_of_gt (partitionFn_pos J (fun _ => h))]

/-- The derivative of a spin mean in a constant field is the sum of the covariances. -/
theorem hasDerivAt_spinMean_const (J : V → V → ℝ) (x : V) (h : ℝ) :
    HasDerivAt (fun h => spinMean J (fun _ => h) x)
      (∑ y, (gibbsMean J (fun _ => h) (fun σ => spin (σ x) * spin (σ y))
        - spinMean J (fun _ => h) x * spinMean J (fun _ => h) y)) h := by
  simpa only [spinMean] using
    (hasDerivAt_gibbsMean_const J (fun σ => spin (σ x)) h)

private theorem hasDerivAt_covariance_const (J : V → V → ℝ) (x y : V) (h : ℝ) :
    HasDerivAt
      (fun t =>
        gibbsMean J (fun _ => t) (fun σ => spin (σ x) * spin (σ y))
          - spinMean J (fun _ => t) x * spinMean J (fun _ => t) y)
      (∑ z, (
        gibbsMean J (fun _ => h) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
          - gibbsMean J (fun _ => h) (fun σ => spin (σ x) * spin (σ y)) *
              spinMean J (fun _ => h) z
          - gibbsMean J (fun _ => h) (fun σ => spin (σ x) * spin (σ z)) *
              spinMean J (fun _ => h) y
          - gibbsMean J (fun _ => h) (fun σ => spin (σ y) * spin (σ z)) *
              spinMean J (fun _ => h) x
          + 2 * spinMean J (fun _ => h) x * spinMean J (fun _ => h) y *
              spinMean J (fun _ => h) z)) h := by
  have hd :=
    (hasDerivAt_gibbsMean_const J (fun σ => spin (σ x) * spin (σ y)) h).sub
      ((hasDerivAt_spinMean_const J x h).mul (hasDerivAt_spinMean_const J y h))
  convert hd using 1
  rw [Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [spinMean]
  ring

/-- In a constant positive field the sum of the covariances of one spin is at most its mean divided
by the field. -/
theorem sum_covariance_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (x : V) {h : ℝ} (hh : 0 < h) :
    ∑ y, (gibbsMean J (fun _ => h) (fun σ => spin (σ x) * spin (σ y))
        - spinMean J (fun _ => h) x * spinMean J (fun _ => h) y)
      ≤ spinMean J (fun _ => h) x / h := by
  classical
  let C : ℝ → ℝ := fun t =>
    ∑ y, (gibbsMean J (fun _ => t) (fun σ => spin (σ x) * spin (σ y))
      - spinMean J (fun _ => t) x * spinMean J (fun _ => t) y)
  let T : ℝ → V → V → ℝ := fun t y z =>
    gibbsMean J (fun _ => t) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
      - gibbsMean J (fun _ => t) (fun σ => spin (σ x) * spin (σ y)) *
          spinMean J (fun _ => t) z
      - gibbsMean J (fun _ => t) (fun σ => spin (σ x) * spin (σ z)) *
          spinMean J (fun _ => t) y
      - gibbsMean J (fun _ => t) (fun σ => spin (σ y) * spin (σ z)) *
          spinMean J (fun _ => t) x
      + 2 * spinMean J (fun _ => t) x * spinMean J (fun _ => t) y *
          spinMean J (fun _ => t) z
  have hC (t : ℝ) : HasDerivAt C (∑ y, ∑ z, T t y z) t := by
    dsimp only [C, T]
    exact HasDerivAt.fun_sum (fun y _ => hasDerivAt_covariance_const J x y t)
  have hT (t : ℝ) (ht : 0 ≤ t) (y z : V) : T t y z ≤ 0 := by
    exact third_cumulant_nonpos J hJ (fun _ => t) (fun _ => ht) x y z
  have hanti : AntitoneOn C (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro t ht
      exact (hC t).continuousAt.continuousWithinAt
    · intro t ht
      exact (hC t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hC t).deriv]
      have ht0 : 0 ≤ t := by
        have ht' : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
        exact ht'
      exact Finset.sum_nonpos fun y _ =>
        Finset.sum_nonpos fun z _ => hT t ht0 y z
  let f : ℝ → ℝ := fun t => spinMean J (fun _ => t) x
  have hf (t : ℝ) : HasDerivAt f (C t) t :=
    hasDerivAt_spinMean_const J x t
  obtain ⟨ξ, hξ, heq⟩ :=
    exists_hasDerivAt_eq_slope f C hh
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => hf t)
  have heq' : C ξ = spinMean J (fun _ => h) x / h := by
    simpa only [f, spinMean_zero_field, sub_zero] using heq
  have hle : C h ≤ C ξ :=
    hanti (le_of_lt hξ.1) (le_of_lt hh) (le_of_lt hξ.2)
  change C h ≤ spinMean J (fun _ => h) x / h
  exact hle.trans heq'.le

end LatticeGibbs.GHS
