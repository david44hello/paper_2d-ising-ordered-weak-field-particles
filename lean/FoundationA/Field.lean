-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import FoundationA.Defs
public import FoundationA.GHS

@[expose] public section

namespace LatticeGibbs

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hasDerivAt_gibbsMean_field (J : V → V → ℝ) (g d : V → ℝ)
    (F : (V → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun t => gibbsMean J (fun v => g v + t * d v) F)
      (∑ y, d y * cov (gibbsMean J (fun v => g v + s * d v)) F (coord y)) s := by
  let h : ℝ → V → ℝ := fun t v => g v + t * d v
  have hw (σ : V → Bool) :
      HasDerivAt (fun t => weight J (h t) σ)
        (weight J (h s) σ * linearSpin d σ) s := by
    have he : (fun t => interaction J (h t) σ) =
        fun t => interaction J g σ + t * linearSpin d σ := by
      funext t
      simp only [interaction, h, linearSpin, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc, add_assoc]
    have hi : HasDerivAt (fun t => interaction J (h t) σ) (linearSpin d σ) s := by
      rw [he]
      simpa only [id_eq, one_mul, zero_add] using
        (hasDerivAt_const s (interaction J g σ)).fun_add
          ((hasDerivAt_id s).mul_const (linearSpin d σ))
    exact hi.exp
  have hN :
      HasDerivAt (fun t => ∑ σ : V → Bool, weight J (h t) σ * F σ)
        (∑ σ : V → Bool, weight J (h s) σ * (F σ * linearSpin d σ)) s := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    refine ((hw σ).mul_const (F σ)).congr_deriv ?_
    ring
  have hZ :
      HasDerivAt (fun t => partitionFn J (h t))
        (∑ σ : V → Bool, weight J (h s) σ * linearSpin d σ) s := by
    unfold partitionFn
    exact HasDerivAt.fun_sum fun σ _ => hw σ
  have hd : HasDerivAt (fun t => gibbsMean J (h t) F)
      (cov (gibbsMean J (h s)) F (linearSpin d)) s := by
    refine (hN.div hZ (partitionFn_pos J (h s)).ne').congr_deriv ?_
    simp only [cov, gibbsMean]
    field_simp [(partitionFn_pos J (h s)).ne']
  have hcov : cov (gibbsMean J (h s)) F (linearSpin d) =
      ∑ y, d y * cov (gibbsMean J (h s)) F (coord y) := by
    simp only [cov, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [linearSpin, Finset.mul_sum]
      rw [gibbsMean_sum J (h s) Finset.univ
        (fun y σ => F σ * (d y * spin (σ y)))]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← gibbsMean_const_mul]
      exact congrArg (gibbsMean J (h s))
        (funext fun σ => mul_left_comm (F σ) (d y) (spin (σ y)))
    · rw [gibbsMean_linearSpin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ =>
        mul_left_comm (gibbsMean J (h s) F) (d y) (spinMean J (h s) y)
  rw [hcov] at hd
  exact hd

theorem hasDerivAt_cov_field (J : V → V → ℝ) (g d : V → ℝ)
    (F G : (V → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun t => cov (gibbsMean J (fun v => g v + t * d v)) F G)
      (∑ z, d z * third (gibbsMean J (fun v => g v + s * d v)) F G (coord z)) s := by
  have hd :=
    (hasDerivAt_gibbsMean_field J g d (fun σ => F σ * G σ) s).sub
      ((hasDerivAt_gibbsMean_field J g d F s).mul
        (hasDerivAt_gibbsMean_field J g d G s))
  refine hd.congr_deriv ?_
  rw [Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [cov, third]
  ring

theorem hasDerivAt_spinMean_field (J : V → V → ℝ) (g d : V → ℝ)
    (x : V) (s : ℝ) :
    HasDerivAt (fun t => spinMean J (fun v => g v + t * d v) x)
      (∑ y, d y * spinCov J (fun v => g v + s * d v) x y) s :=
  hasDerivAt_gibbsMean_field J g d (coord x) s

theorem hasDerivAt_spinCov_field (J : V → V → ℝ) (g d : V → ℝ)
    (x y : V) (s : ℝ) :
    HasDerivAt (fun t => spinCov J (fun v => g v + t * d v) x y)
      (∑ z, d z * third (gibbsMean J (fun v => g v + s * d v))
        (coord x) (coord y) (coord z)) s :=
  hasDerivAt_cov_field J g d (coord x) (coord y) s

theorem spinCov_antitone (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g k : V → ℝ) (hg : ∀ v, 0 ≤ g v) (hgk : ∀ v, g v ≤ k v) (x y : V) :
    spinCov J k x y ≤ spinCov J g x y := by
  let d : V → ℝ := fun v => k v - g v
  have hd (v : V) : 0 ≤ d v := sub_nonneg.mpr (hgk v)
  let h : ℝ → V → ℝ := fun s v => g v + s * d v
  let C : ℝ → ℝ := fun s => spinCov J (h s) x y
  let D : ℝ → ℝ := fun s =>
    ∑ z, d z * third (gibbsMean J (h s)) (coord x) (coord y) (coord z)
  have hC (s : ℝ) : HasDerivAt C (D s) s :=
    hasDerivAt_spinCov_field J g d x y s
  obtain ⟨s, hs, heq⟩ :=
    exists_hasDerivAt_eq_slope C D (show (0 : ℝ) < 1 from zero_lt_one)
      (fun t _ => (hC t).continuousAt.continuousWithinAt)
      (fun t _ => hC t)
  have hnonneg (v : V) : 0 ≤ h s v :=
    add_nonneg (hg v) (mul_nonneg hs.1.le (hd v))
  have hD : D s ≤ 0 := by
    refine Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (hd z) ?_
    exact GHS.third_cumulant_nonpos J hJ (h s) hnonneg x y z
  have h0 : h 0 = g := by
    funext v
    simp only [h, zero_mul, add_zero]
  have h1 : h 1 = k := by
    funext v
    simp only [h, d, one_mul]
    ring
  rw [heq] at hD
  apply sub_nonpos.mp
  simpa only [C, h0, h1, sub_zero, div_one] using hD

theorem spinMean_increment (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (x : V) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ spinMean J (fun v => g v + t) x - spinMean J g x ∧
    spinMean J (fun v => g v + t) x - spinMean J g x ≤
      t * ∑ y, spinCov J g x y := by
  constructor
  · exact sub_nonneg.mpr
      (spinMean_mono J hJ (g := g) (k := fun v => g v + t)
        (fun _ => le_add_of_nonneg_right ht) x)
  · rcases ht.eq_or_lt with rfl | ht'
    · simp
    let m : ℝ → ℝ := fun s => spinMean J (fun v => g v + s) x
    let D : ℝ → ℝ := fun s => ∑ y, spinCov J (fun v => g v + s) x y
    have hm (s : ℝ) : HasDerivAt m (D s) s := by
      simpa only [m, D, mul_one, one_mul] using
        (hasDerivAt_spinMean_field J g (fun _ => 1) x s)
    obtain ⟨s, hs, heq⟩ :=
      exists_hasDerivAt_eq_slope m D ht'
        (fun r _ => (hm r).continuousAt.continuousWithinAt)
        (fun r _ => hm r)
    have hD : D s ≤ ∑ y, spinCov J g x y := by
      refine Finset.sum_le_sum fun y _ => ?_
      exact spinCov_antitone J hJ g (fun v => g v + s) hg
        (fun _ => le_add_of_nonneg_right hs.1.le) x y
    rw [heq, sub_zero] at hD
    rw [mul_comm t]
    simpa only [m, add_zero] using (div_le_iff₀ ht').mp hD

end LatticeGibbs
