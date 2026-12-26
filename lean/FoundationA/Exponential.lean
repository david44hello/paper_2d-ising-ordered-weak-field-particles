-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
-- Adapted from CriticalGlauber for arbitrary finite graphs.

public import FoundationA.DingSongSun
public import FoundationA.Griffiths

/-!
# Exponential moments at zero field

For a linear combination `S` of spins with nonnegative coefficients, the zero-field mean of
`exp (u S)` is at most `exp (u² E[S²] / 2)`.  The derivative of the logarithm of the left side is the
mean of `S` under the tilted field, and the comparison inequality of Ding, Song and Sun bounds this
mean by `u E[S²]`.
-/

@[expose] public section

open Filter Topology Finset

namespace LatticeGibbs

section Finite

variable {V : Type*} [Fintype V]

/-- The linear combination of the spins with coefficients `φ`. -/
noncomputable def linearSpin (φ : V → ℝ) (σ : V → Bool) : ℝ := ∑ v, φ v * spin (σ v)

/-- A field is a tilt of the zero-field weight. -/
theorem weight_eq_tilt (J : V → V → ℝ) (φ : V → ℝ) (u : ℝ) (σ : V → Bool) :
    weight J (fun v => u * φ v) σ = weight J (fun _ => 0) σ * Real.exp (u * linearSpin φ σ) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, linearSpin, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum,
    mul_assoc]

variable [DecidableEq V]

theorem gibbsMean_const (J : V → V → ℝ) (g : V → ℝ) (c : ℝ) : gibbsMean J g (fun _ => c) = c := by
  rw [gibbsMean, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ (partitionFn_pos J g).ne'

theorem gibbsMean_mono (J : V → V → ℝ) (g : V → ℝ) {F G : (V → Bool) → ℝ} (h : ∀ σ, F σ ≤ G σ) :
    gibbsMean J g F ≤ gibbsMean J g G := by
  unfold gibbsMean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (partitionFn_pos J g).le
  exact mul_le_mul_of_nonneg_left (h σ) (weight_pos J g σ).le

theorem gibbsMean_sum {ι : Type*} (J : V → V → ℝ) (g : V → ℝ) (s : Finset ι)
    (F : ι → (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, gibbsMean J g (F i) := by
  unfold gibbsMean
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem gibbsMean_const_mul (J : V → V → ℝ) (g : V → ℝ) (c : ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => c * F σ) = c * gibbsMean J g F := by
  unfold gibbsMean
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- Expectations under a field are ratios of zero-field expectations. -/
theorem gibbsMean_tilt (J : V → V → ℝ) (φ : V → ℝ) (u : ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => u * φ v) F
      = gibbsMean J (fun _ => 0) (fun σ => F σ * Real.exp (u * linearSpin φ σ))
        / gibbsMean J (fun _ => 0) (fun σ => Real.exp (u * linearSpin φ σ)) := by
  have hZ := (partitionFn_pos J (fun _ : V => (0 : ℝ))).ne'
  unfold gibbsMean
  rw [div_div_div_cancel_right₀ hZ, partitionFn]
  simp only [weight_eq_tilt]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem spinMean_zero_field (J : V → V → ℝ) (v : V) : spinMean J (fun _ => 0) v = 0 := by
  have := spinMean_neg J (fun _ => 0) v
  simp only [neg_zero] at this
  linarith

theorem gibbsMean_linearSpin (J : V → V → ℝ) (g φ : V → ℝ) :
    gibbsMean J g (linearSpin φ) = ∑ v, φ v * spinMean J g v := by
  unfold linearSpin
  rw [gibbsMean_sum]
  exact Finset.sum_congr rfl fun v _ => gibbsMean_const_mul J g _ _

/-- The logarithmic derivative of the tilted partition function. -/
noncomputable def tiltMean (J : V → V → ℝ) (φ : V → ℝ) (u : ℝ) : ℝ :=
  gibbsMean J (fun v => u * φ v) (linearSpin φ)

theorem tiltMean_zero (J : V → V → ℝ) (φ : V → ℝ) : tiltMean J φ 0 = 0 := by
  rw [tiltMean, gibbsMean_linearSpin]
  simp only [zero_mul, spinMean_zero_field, mul_zero, Finset.sum_const_zero]

end Finite

section Bound

variable {V : Type} [Fintype V] [DecidableEq V]

theorem tiltMean_step (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) (a : ℝ) {e : ℝ} (he : 0 ≤ e) :
    tiltMean J φ (a + e) - tiltMean J φ (a - e) ≤ 2 * tiltMean J φ e := by
  simp only [tiltMean, gibbsMean_linearSpin, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h := dingSongSunComparison V J hJ hJ' hJ0 (fun u => a * φ u) (fun u => e * φ u)
    (fun u => mul_nonneg he (hφ u)) v
  rw [spinMean_neg] at h
  simp only [← add_mul, ← sub_mul] at h
  calc φ v * spinMean J (fun u => (a + e) * φ u) v - φ v * spinMean J (fun u => (a - e) * φ u) v
      = φ v * (spinMean J (fun u => (a + e) * φ u) v - spinMean J (fun u => (a - e) * φ u) v) := by
        ring
    _ ≤ φ v * (2 * spinMean J (fun u => e * φ u) v) :=
        mul_le_mul_of_nonneg_left (by linarith) (hφ v)
    _ = 2 * (φ v * spinMean J (fun u => e * φ u) v) := by ring

theorem tiltMean_nat_mul (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) {e : ℝ} (he : 0 ≤ e) (n : ℕ) :
    tiltMean J φ (n * e) ≤ n * tiltMean J φ e := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tiltMean_zero]
  | one => simp
  | more n h1 _ =>
    have h := tiltMean_step J hJ hJ' hJ0 φ hφ ((n + 1 : ℕ) * e) he
    have e1 : ((n + 1 : ℕ) : ℝ) * e + e = ((n + 2 : ℕ) : ℝ) * e := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℝ) * e - e = (n : ℝ) * e := by push_cast; ring
    rw [e1, e2] at h
    push_cast at h ⊢
    linarith

/-- The zero-field expectation of `exp (u S)`. -/
noncomputable def expMoment (J : V → V → ℝ) (φ : V → ℝ) (u : ℝ) : ℝ :=
  gibbsMean J (fun _ => 0) fun σ => Real.exp (u * linearSpin φ σ)

theorem expMoment_pos (J : V → V → ℝ) (φ : V → ℝ) (u : ℝ) : 0 < expMoment J φ u :=
  div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos _ _ σ) (Real.exp_pos _))
    Finset.univ_nonempty) (partitionFn_pos _ _)

theorem hasDerivAt_weighted_exp (J : V → V → ℝ) (φ : V → ℝ) (F : (V → Bool) → ℝ) (u : ℝ) :
    HasDerivAt (fun u => gibbsMean J (fun _ => 0) fun σ => F σ * Real.exp (u * linearSpin φ σ))
      (gibbsMean J (fun _ => 0) fun σ => F σ * linearSpin φ σ * Real.exp (u * linearSpin φ σ))
      u := by
  unfold gibbsMean
  refine HasDerivAt.div_const (HasDerivAt.fun_sum fun σ _ => ?_) _
  have h : HasDerivAt (fun u : ℝ => Real.exp (u * linearSpin φ σ))
      (Real.exp (u * linearSpin φ σ) * (1 * linearSpin φ σ)) u :=
    ((hasDerivAt_id u).mul_const _).exp
  convert (h.const_mul (weight J (fun _ => 0) σ * F σ)) using 1
  · funext u; ring
  · ring

theorem hasDerivAt_expMoment (J : V → V → ℝ) (φ : V → ℝ) (u : ℝ) :
    HasDerivAt (expMoment J φ) (expMoment J φ u * tiltMean J φ u) u := by
  have h := hasDerivAt_weighted_exp J φ (fun _ => 1) u
  simp only [one_mul] at h
  have hval : expMoment J φ u * tiltMean J φ u = gibbsMean J (fun _ => 0) fun σ =>
      linearSpin φ σ * Real.exp (u * linearSpin φ σ) := by
    rw [tiltMean, gibbsMean_tilt]
    exact mul_div_cancel₀ _ (expMoment_pos J φ u).ne'
  rw [hval]
  exact h

/-- The zero-field mean of the square of `S`. -/
noncomputable def secondMoment (J : V → V → ℝ) (φ : V → ℝ) : ℝ :=
  gibbsMean J (fun _ => 0) fun σ => linearSpin φ σ ^ 2

theorem hasDerivAt_tiltMean_zero (J : V → V → ℝ) (φ : V → ℝ) :
    HasDerivAt (tiltMean J φ) (secondMoment J φ) 0 := by
  have hnum := hasDerivAt_weighted_exp J φ (linearSpin φ) 0
  have hden := hasDerivAt_expMoment J φ 0
  have hone : expMoment J φ 0 = 1 := by
    simp only [expMoment, zero_mul, Real.exp_zero, gibbsMean_const]
  have h := hnum.div hden (expMoment_pos J φ 0).ne'
  have hfun : tiltMean J φ = fun u =>
      gibbsMean J (fun _ => 0) (fun σ => linearSpin φ σ * Real.exp (u * linearSpin φ σ))
        / expMoment J φ u := by
    funext u
    rw [tiltMean, gibbsMean_tilt]
    rfl
  rw [hfun]
  convert h using 1
  rw [tiltMean_zero, hone]
  simp only [zero_mul, Real.exp_zero, mul_one, mul_zero, sub_zero, div_one, secondMoment,
    pow_two]

theorem tiltMean_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) {u : ℝ} (hu : 0 ≤ u) :
    tiltMean J φ u ≤ u * secondMoment J φ := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [tiltMean_zero, zero_mul]
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_tiltMean_zero J φ))
  have hseq : Tendsto (fun n : ℕ => u / (n + 1 : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_const_div_atTop_nhds_zero_nat u |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp
    · exact (div_pos hu (by positivity)).ne'
  have hlim := (hslope.comp hseq).const_mul u
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h := tiltMean_nat_mul J hJ hJ' hJ0 φ hφ (e := u / (n + 1)) (by positivity) (n + 1)
  push_cast at h
  rw [mul_div_cancel₀ _ hn.ne'] at h
  simp only [Function.comp_apply, zero_add, tiltMean_zero, sub_zero, smul_eq_mul]
  refine h.trans_eq ?_
  field_simp

/-- **Exponential moments at zero field.** -/
theorem expMoment_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u) (hJ' : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) {u : ℝ} (hu : 0 ≤ u) :
    expMoment J φ u ≤ Real.exp (u ^ 2 * secondMoment J φ / 2) := by
  set c := secondMoment J φ
  have hderiv : ∀ x, HasDerivAt (fun x => expMoment J φ x * Real.exp (-(x ^ 2 * c / 2)))
      (expMoment J φ x * Real.exp (-(x ^ 2 * c / 2)) * (tiltMean J φ x - x * c)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 * c / 2)) (-(x * c)) x := by
      have := (((hasDerivAt_pow 2 x).mul_const c).div_const 2).neg
      convert this using 1
      norm_num
      ring
    convert (hasDerivAt_expMoment J φ x).mul h1.exp using 1
    ring
  have hanti : AntitoneOn (fun x => expMoment J φ x * Real.exp (-(x ^ 2 * c / 2))) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (expMoment_pos J φ x).le (Real.exp_pos _).le)
      (sub_nonpos.mpr (tiltMean_le J hJ hJ' hJ0 φ hφ (le_of_lt hx)))
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have hone : expMoment J φ 0 = 1 := by
    simp only [expMoment, zero_mul, Real.exp_zero, gibbsMean_const]
  simp only [hone, one_mul] at h
  rw [Real.exp_neg] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, neg_zero,
    Real.exp_zero] at h
  rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h

end Bound

end LatticeGibbs
