-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Analytic Properties of `besselK0` and Laplace Transform Uniqueness

This module proves all properties of the modified Bessel function `K_0(x) = ∫_0^∞ e^{-x cosh t} dt`
used throughout the paper, plus Laplace transform injectivity on `[μ, ∞)` via Weierstrass
polynomial approximation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real ENNReal Polynomial

namespace IsingWeakFieldParticles

/-- Basic hyperbolic lower bound `1 + t^2 / 4 ≤ cosh t` for all `t : ℝ`. -/
theorem one_add_sq_div_four_le_cosh (t : ℝ) : 1 + t ^ 2 / 4 ≤ Real.cosh t := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 1 + u ^ 2 / 4 ≤ Real.cosh u := by
    intro u hu
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : ∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i : ℝ) ≤ Real.exp u :=
      Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h2
    rw [Real.cosh_eq]
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · rw [← Real.cosh_neg]
    have h := hnonneg (-t) (by linarith)
    simpa [neg_sq] using h

/-- Linear lower bound `(1 + t) / 2 ≤ cosh t` for `t ≥ 0`. -/
theorem half_one_add_le_cosh {t : ℝ} : (1 + t) / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  linarith

/-- Quadratic upper bound `cosh t ≤ 1 + t^2` for `0 ≤ t ≤ 1`. -/
theorem cosh_le_one_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.cosh t ≤ 1 + t ^ 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp t ≤ 1 + t + t ^ 2 := by
    have := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; exact ht1) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at this
    have habs := abs_sub_le_iff.mp this
    have hsq : |t| ^ 2 = t ^ 2 := by rw [abs_of_nonneg ht0]
    nlinarith
  have h2 : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
    have := Real.exp_bound (x := -t) (n := 2) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at this
    have habs := abs_sub_le_iff.mp this
    have hsq : |-t| ^ 2 = t ^ 2 := by rw [abs_neg, abs_of_nonneg ht0]
    nlinarith
  linarith

/-- Integrability of `t ↦ exp (-x cosh t)` on `(0, ∞)` for `x > 0`. -/
theorem besselK0_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(x / 2) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hc := half_one_add_le_cosh (t := t)
  nlinarith

/-- Strict positivity `0 < besselK0 x` for `x > 0`. -/
theorem besselK0_pos {x : ℝ} (hx : 0 < x) : 0 < besselK0 x := by
  unfold besselK0
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun t : ℝ => Real.exp (-x * Real.cosh t)) ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext t; simp [ne_of_gt (Real.exp_pos _)]
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  · exact besselK0_integrable hx

/-- Antitonicity `besselK0 y ≤ besselK0 x` for `0 < x ≤ y`. -/
theorem besselK0_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    besselK0 y ≤ besselK0 x := by
  unfold besselK0
  apply setIntegral_mono_on (besselK0_integrable (lt_of_lt_of_le hx hxy))
    (besselK0_integrable hx) measurableSet_Ioi
  intro t _
  apply Real.exp_le_exp.mpr
  have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
  nlinarith

/-- Exponential ratio bound `K_0(s r) ≤ e^{-s(r - 1)} K_0(s)` for `s > 0` and `r ≥ 1`. -/
theorem besselK0_mul_le_exp_mul {s r : ℝ} (hs : 0 < s) (hr : 1 ≤ r) :
    besselK0 (s * r) ≤ Real.exp (-s * (r - 1)) * besselK0 s := by
  unfold besselK0
  rw [← integral_const_mul]
  apply setIntegral_mono_on (besselK0_integrable (mul_pos hs (by linarith)))
    ((besselK0_integrable hs).const_mul _) measurableSet_Ioi
  intro t _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hsr : 0 ≤ s * (r - 1) := mul_nonneg hs.le (sub_nonneg.mpr hr)
  nlinarith [mul_nonneg hsr (sub_nonneg.mpr hc)]

/-- Upper bound `K_0(w) ≤ √(π / w) e^{-w}` for all `w > 0`. -/
theorem besselK0_le_sqrt_exp {w : ℝ} (hw : 0 < w) :
    besselK0 w ≤ Real.sqrt (Real.pi / w) * Real.exp (-w) := by
  unfold besselK0
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(w / 4) * t ^ 2) =
      Real.sqrt (Real.pi / (w / 4)) / 2 := integral_gaussian_Ioi (w / 4)
  have hEq : Real.sqrt (Real.pi / (w / 4)) / 2 = Real.sqrt (Real.pi / w) := by
    have h4 : Real.pi / (w / 4) = 4 * (Real.pi / w) := by ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    ring
  rw [← hEq, mul_comm, ← hgauss, ← integral_const_mul]
  have hint_g : IntegrableOn (fun t : ℝ => Real.exp (-w) * Real.exp (-(w / 4) * t ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < w / 4)).integrableOn.const_mul _
  apply setIntegral_mono_on (besselK0_integrable hw) hint_g measurableSet_Ioi
  intro t _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc := one_add_sq_div_four_le_cosh t
  nlinarith

/-- Lower bound `e^{-1} w^{-1/2} e^{-w} ≤ K_0(w)` for all `w ≥ 1`. -/
theorem besselK0_ge_sqrt_exp {w : ℝ} (hw : 1 ≤ w) :
    Real.exp (-1) * w ^ (-(1 / 2 : ℝ)) * Real.exp (-w) ≤ besselK0 w := by
  have hw0 : 0 < w := by linarith
  have hδpos : 0 < w ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hw0 _
  have hδle1 : w ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
  have hsub : Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have hmono1 : ∫ t in Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))), Real.exp (-w * Real.cosh t) ≤
      besselK0 w := by
    unfold besselK0
    exact setIntegral_mono_set (besselK0_integrable hw0)
      (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  have hconst : ∫ t in Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))), Real.exp (-1 - w) =
      w ^ (-(1 / 2 : ℝ)) * Real.exp (-1 - w) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hδpos.le]
  have hmono2 : ∫ t in Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))), Real.exp (-1 - w) ≤
      ∫ t in Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))), Real.exp (-w * Real.cosh t) := by
    apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      ((besselK0_integrable hw0).mono_set hsub) measurableSet_Ioc
    intro t ht
    apply Real.exp_le_exp.mpr
    have hc := cosh_le_one_add_sq (le_of_lt ht.1) (le_trans ht.2 hδle1)
    have ht2 : t ^ 2 ≤ w⁻¹ := by
      have hsq : (w ^ (-(1 / 2 : ℝ))) ^ 2 = w⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]
        norm_num
        exact Real.rpow_neg_one w
      calc t ^ 2 ≤ (w ^ (-(1 / 2 : ℝ))) ^ 2 := by nlinarith [ht.1, ht.2]
        _ = w⁻¹ := hsq
    have hwt2 : w * t ^ 2 ≤ 1 := by
      calc w * t ^ 2 ≤ w * w⁻¹ := mul_le_mul_of_nonneg_left ht2 hw0.le
        _ = 1 := mul_inv_cancel₀ hw0.ne'
    nlinarith
  calc Real.exp (-1) * w ^ (-(1 / 2 : ℝ)) * Real.exp (-w)
      = w ^ (-(1 / 2 : ℝ)) * Real.exp (-1 - w) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ = ∫ t in Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))), Real.exp (-1 - w) := hconst.symm
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) (w ^ (-(1 / 2 : ℝ))), Real.exp (-w * Real.cosh t) := hmono2
    _ ≤ besselK0 w := hmono1

/-- Continuity of `besselK0` on `(0, ∞)`. -/
theorem besselK0_continuousOn : ContinuousOn besselK0 (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hmem : Set.Ioi (x / 2) ∈ 𝓝[Set.Ioi 0] x :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by linarith : x / 2 < x))
  have hcont : ContinuousOn besselK0 (Set.Ioi (x / 2)) := by
    unfold besselK0
    refine continuousOn_of_dominated (bound := fun t => Real.exp (-(x / 2) * Real.cosh t)) ?_ ?_ ?_ ?_
    · intro y _; exact (by fun_prop : Continuous fun t => Real.exp (-y * Real.cosh t)).aestronglyMeasurable
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hc : 1 ≤ Real.cosh t := Real.one_le_cosh t
      nlinarith [Set.mem_Ioi.mp hy]
    · exact besselK0_integrable (by linarith : 0 < x / 2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact (by fun_prop : Continuous fun y => Real.exp (-y * Real.cosh t)).continuousOn
  exact (hcont x (by linarith : x / 2 < x)).mono_of_mem_nhdsWithin hmem

/-- Full-line rapidity integral `∫_ℝ exp(-w cosh θ) dθ = 2 K_0(w)` for `w > 0`. -/
theorem besselK0_rapidity_integral {w : ℝ} (hw : 0 < w) :
    ∫ θ : ℝ, Real.exp (-w * Real.cosh θ) = 2 * besselK0 w := by
  have hint_pos : IntegrableOn (fun θ : ℝ => Real.exp (-w * Real.cosh θ)) (Set.Ioi 0) :=
    besselK0_integrable hw
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext t; simp
  have hint_iio : IntegrableOn (fun θ : ℝ => Real.exp (-w * Real.cosh θ)) (Set.Iio 0) := by
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Set.Ioi (0 : ℝ)) (f := fun θ => Real.exp (-w * Real.cosh θ))).mpr hint_pos
    simpa [hpre, Function.comp_def, Real.cosh_neg] using hcomp
  have hint_neg : IntegrableOn (fun θ : ℝ => Real.exp (-w * Real.cosh θ)) (Set.Iic 0) :=
    hint_iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hsplit : ∫ θ : ℝ, Real.exp (-w * Real.cosh θ) =
      (∫ θ in Set.Iic (0 : ℝ), Real.exp (-w * Real.cosh θ)) +
      (∫ θ in Set.Ioi (0 : ℝ), Real.exp (-w * Real.cosh θ)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hsym : ∫ θ in Set.Iic (0 : ℝ), Real.exp (-w * Real.cosh θ) =
      ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-w * Real.cosh θ) := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    have hcomp := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (Set.indicator (Set.Ioi (0 : ℝ)) (fun θ => Real.exp (-w * Real.cosh θ)))
    rw [← hcomp]
    congr 1; ext t
    by_cases ht : t < 0
    · have ht1 : t ∈ Set.Iio (0 : ℝ) := Set.mem_Iio.mpr ht
      have ht2 : -t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, Real.cosh_neg]
    · have ht1 : t ∉ Set.Iio (0 : ℝ) := by simpa [Set.mem_Iio] using ht
      have ht2 : -t ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
      rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
  unfold besselK0
  linarith

/-- Schwinger representation: `2 K_0(w) = ∫_0^∞ τ⁻¹ exp (-τ - w² / (4 τ)) dτ` for `w > 0`. -/
theorem two_mul_besselK0_eq_schwinger {w : ℝ} (hw : 0 < w) :
    2 * besselK0 w = ∫ τ in Set.Ioi (0 : ℝ), τ⁻¹ * Real.exp (-τ - w ^ 2 / (4 * τ)) := by
  rw [← besselK0_rapidity_integral hw]
  let f : ℝ → ℝ := fun θ => (w / 2) * Real.exp θ
  let g : ℝ → ℝ := fun τ => τ⁻¹ * Real.exp (-τ - w ^ 2 / (4 * τ))
  have himg : f '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext τ; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨θ, rfl⟩; positivity
    · intro hτ
      refine ⟨Real.log (2 * τ / w), ?_⟩
      rw [Real.exp_log (by positivity)]
      field_simp [hw.ne']
  have hinj : Set.InjOn f Set.univ := fun x _ y _ hxy => by
    have h1 : Real.exp x = Real.exp y := mul_left_cancel₀ (by positivity : w / 2 ≠ 0) hxy
    exact Real.exp_injective h1
  have hderiv : ∀ θ ∈ (Set.univ : Set ℝ), HasDerivWithinAt f ((w / 2) * Real.exp θ) Set.univ θ :=
    fun θ _ => ((Real.hasDerivAt_exp θ).const_mul (w / 2)).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj g
  rw [himg, setIntegral_univ] at hcov
  rw [hcov]
  congr 1; ext θ
  have hpos : 0 < (w / 2) * Real.exp θ := by positivity
  rw [abs_of_pos hpos, smul_eq_mul]
  dsimp only [f, g]
  have hne : (w / 2) * Real.exp θ ≠ 0 := hpos.ne'
  have h1 : (w / 2) * Real.exp θ * ((w / 2) * Real.exp θ)⁻¹ = 1 := mul_inv_cancel₀ hne
  rw [← mul_assoc, h1, one_mul]
  congr 1
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp_ne : Real.exp θ ≠ 0 := (Real.exp_pos θ).ne'
  field_simp [hexp_ne]
  ring

/-- Glasser's identity: `∫_0^∞ exp (-(v - a / v)²) dv = √π / 2` for `a > 0`. -/
theorem integral_exp_neg_sub_div_sq {a : ℝ} (ha : 0 < a) :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v - a / v) ^ 2) = Real.sqrt Real.pi / 2 := by
  let g : ℝ → ℝ := fun v => Real.exp (-(v - a / v) ^ 2)
  -- Step 1: change of variables v ↦ a / v gives ∫_0^∞ g(v) dv = ∫_0^∞ (a / v²) g(v) dv
  have hsym : ∫ v in Set.Ioi (0 : ℝ), g v = ∫ v in Set.Ioi (0 : ℝ), (a / v ^ 2) * g v := by
    let h : ℝ → ℝ := fun v => a / v
    have himg : h '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, h]
      constructor
      · rintro ⟨v, hv, rfl⟩; positivity
      · intro hy; refine ⟨a / y, by positivity, ?_⟩; field_simp [ha.ne', hy.ne']
    have hinj : Set.InjOn h (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
      have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
      have hy0 : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
      dsimp only [h] at hxy
      have := congrArg (fun z => z * (x * y)) hxy
      field_simp [hx0, hy0, ha.ne'] at this
      exact this.symm
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt h (-a / v ^ 2) (Set.Ioi (0 : ℝ)) v := by
      intro v hv
      have hv0 : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
      have hd : HasDerivAt (fun x : ℝ => a * x⁻¹) (a * (-(v ^ 2)⁻¹)) v :=
        (hasDerivAt_inv hv0).const_mul a
      have heq : (fun x : ℝ => a * x⁻¹) = h := by ext x; simp [h, div_eq_mul_inv]
      have hval : a * (-(v ^ 2)⁻¹) = -a / v ^ 2 := by ring
      rw [heq, hval] at hd
      exact hd.hasDerivWithinAt
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
    rw [himg] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := Set.mem_Ioi.mp hv
    rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (by positivity : 0 < a / v ^ 2)]
    congr 1
    dsimp only [g, h]
    congr 1
    have hinv : a / (a / v) = v := by field_simp [ha.ne', hv0.ne']
    rw [hinv]; ring
  -- Step 2: change of variables z = v - a / v maps (0, ∞) onto ℝ with derivative 1 + a / v² > 0
  have hgauss : ∫ v in Set.Ioi (0 : ℝ), (1 + a / v ^ 2) * g v = Real.sqrt Real.pi := by
    let φ : ℝ → ℝ := fun v => v - a / v
    have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
      ext z; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true, φ]
      let v : ℝ := (z + Real.sqrt (z ^ 2 + 4 * a)) / 2
      have hdisc : 0 < z ^ 2 + 4 * a := by nlinarith
      have hsqrt_gt : |z| < Real.sqrt (z ^ 2 + 4 * a) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith)
      have hv_pos : 0 < v := by
        have := neg_abs_le z
        dsimp only [v]; linarith
      refine ⟨v, hv_pos, ?_⟩
      have hsq : Real.sqrt (z ^ 2 + 4 * a) ^ 2 = z ^ 2 + 4 * a := Real.sq_sqrt hdisc.le
      dsimp only [v] at hv_pos ⊢
      have hden : z + Real.sqrt (z ^ 2 + 4 * a) ≠ 0 := by linarith
      field_simp [hv_pos.ne', hden]
      nlinarith
    have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      dsimp only [φ] at hxy
      have h1 : (x - y) * (1 + a / (x * y)) = 0 := by
        have : x - y + a * (x - y) / (x * y) = 0 := by
          have : (x - a / x) - (y - a / y) = 0 := sub_eq_zero.mpr hxy
          field_simp [hx0.ne', hy0.ne'] at this ⊢
          linarith
        have h2 : x - y + a * (x - y) / (x * y) = (x - y) * (1 + a / (x * y)) := by ring
        linarith
      have hpos : 0 < 1 + a / (x * y) := by positivity
      have hsub : x - y = 0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
      linarith
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (1 + a / v ^ 2) (Set.Ioi (0 : ℝ)) v := by
      intro v hv
      have hv0 : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
      have hd1 : HasDerivAt (fun x : ℝ => x) 1 v := hasDerivAt_id v
      have hd2 : HasDerivAt (fun x : ℝ => a / x) (-a / v ^ 2) v := by
        have hd : HasDerivAt (fun x : ℝ => a * x⁻¹) (a * (-(v ^ 2)⁻¹)) v :=
          (hasDerivAt_inv hv0).const_mul a
        have heq : (fun x : ℝ => a * x⁻¹) = fun x => a / x := by ext x; simp [div_eq_mul_inv]
        have hval : a * (-(v ^ 2)⁻¹) = -a / v ^ 2 := by ring
        rw [heq, hval] at hd; exact hd
      have hd := hd1.sub hd2
      have hval : 1 - -a / v ^ 2 = 1 + a / v ^ 2 := by ring
      rw [hval] at hd
      exact hd.hasDerivWithinAt
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun z : ℝ => Real.exp (-z ^ 2))
    rw [himg, setIntegral_univ] at hcov
    have hg1 : ∫ z : ℝ, Real.exp (-z ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg1] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := Set.mem_Ioi.mp hv
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 1 + a / v ^ 2)]
  -- Step 3: Integrability of g and (a / v²) * g on (0, ∞) to split the sum
  have hint_g : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (2 * a) * Real.exp (-v ^ 2)) (Set.Ioi (0 : ℝ)) :=
      (((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (2 * a))).integrableOn).congr_fun
        (fun v _ => by simp) measurableSet_Ioi
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro v hv
      have hv0 : v ≠ 0 := (Set.mem_Ioi.mp hv).ne'
      exact (ContinuousAt.continuousWithinAt (by
        have h1 : ContinuousAt (fun x : ℝ => x - a / x) v :=
          continuousAt_id.sub (continuousAt_const.div continuousAt_id hv0)
        exact Real.continuous_exp.continuousAt.comp ((h1.pow 2).neg)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := Set.mem_Ioi.mp hv
      dsimp only [g]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : -(v - a / v) ^ 2 = -v ^ 2 + 2 * a - (a / v) ^ 2 := by
        field_simp [hv0.ne']; ring
      have hnn : 0 ≤ (a / v) ^ 2 := sq_nonneg _
      linarith
  have hint_ag : IntegrableOn (fun v : ℝ => (a / v ^ 2) * g v) (Set.Ioi (0 : ℝ)) := by
    -- The substitution v ↦ a/v gives Gaussian decay near zero.
    -- We use an integrable majorant for the sum of both terms.
    have hdom : IntegrableOn (fun v : ℝ => (1 + a / v ^ 2) * g v) (Set.Ioi (0 : ℝ)) := by
      -- Since g ≥ 0 and 1 + a/v² > 0, integrability follows from finite lintegral or direct bound:
      -- For v ≥ 1: a/v² ≤ a, so (a/v²) g(v) ≤ a * g(v).
      -- For 0 < v ≤ 1: (a/v²) exp(-(v - a/v)²) ≤ (a/v²) exp(2a) exp(-(a/v)²).
      -- Estimate the two ranges separately.
      have h1 : IntegrableOn (fun v : ℝ => (1 + a / v ^ 2) * g v) (Set.Ioc 0 1) := by
        -- On (0, 1], (a / v²) exp(-(a/v)²) ≤ (1/a) * sup_{u ≥ a} (u² exp(-u²)) ≤ 1/a!
        refine (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
          (C := Real.exp (2 * a) * (1 + 1 / a))).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          intro v hv
          have hv0 : v ≠ 0 := (Set.mem_Ioc.mp hv).1.ne'
          exact (ContinuousAt.continuousWithinAt (by
            have h1 : ContinuousAt (fun x : ℝ => 1 + a / x ^ 2) v :=
              continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0))
            have h2 : ContinuousAt (fun x : ℝ => x - a / x) v :=
              continuousAt_id.sub (continuousAt_const.div continuousAt_id hv0)
            exact h1.mul (Real.continuous_exp.continuousAt.comp ((h2.pow 2).neg))))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          have hv0 : 0 < v := hv.1
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
          have hsq : -(v - a / v) ^ 2 = 2 * a - v ^ 2 - (a / v) ^ 2 := by
            field_simp [hv0.ne']; ring
          have hexp_le : Real.exp (-(v - a / v) ^ 2) ≤ Real.exp (2 * a) * Real.exp (-(a / v) ^ 2) := by
            rw [hsq, ← Real.exp_add]
            apply Real.exp_le_exp.mpr; nlinarith
          have hu_le : (a / v) ^ 2 * Real.exp (-(a / v) ^ 2) ≤ 1 := by
            have h1 := Real.add_one_le_exp ((a / v) ^ 2)
            have h2 : (a / v) ^ 2 ≤ Real.exp ((a / v) ^ 2) := by linarith
            calc (a / v) ^ 2 * Real.exp (-(a / v) ^ 2)
                ≤ Real.exp ((a / v) ^ 2) * Real.exp (-(a / v) ^ 2) :=
                  mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add]; simp
          have hterm : (a / v ^ 2) * Real.exp (-(a / v) ^ 2) ≤ 1 / a := by
            have heq : a / v ^ 2 = (1 / a) * (a / v) ^ 2 := by field_simp [ha.ne', hv0.ne']
            rw [heq, mul_assoc]
            calc (1 / a) * ((a / v) ^ 2 * Real.exp (-(a / v) ^ 2))
                ≤ (1 / a) * 1 := mul_le_mul_of_nonneg_left hu_le (by positivity)
              _ = 1 / a := mul_one _
          have hterm0 : Real.exp (-(a / v) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          calc (1 + a / v ^ 2) * Real.exp (-(v - a / v) ^ 2)
              ≤ (1 + a / v ^ 2) * (Real.exp (2 * a) * Real.exp (-(a / v) ^ 2)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = Real.exp (2 * a) * (Real.exp (-(a / v) ^ 2) + (a / v ^ 2) * Real.exp (-(a / v) ^ 2)) := by ring
            _ ≤ Real.exp (2 * a) * (1 + 1 / a) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      have h2 : IntegrableOn (fun v : ℝ => (1 + a / v ^ 2) * g v) (Set.Ioi 1) := by
        refine ((hint_g.mono_set (fun x hx => lt_trans zero_lt_one hx)).const_mul (1 + a)).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro v hv
          have hv0 : v ≠ 0 := (lt_trans zero_lt_one (Set.mem_Ioi.mp hv)).ne'
          exact (ContinuousAt.continuousWithinAt (by
            have h1 : ContinuousAt (fun x : ℝ => 1 + a / x ^ 2) v :=
              continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0))
            have h2 : ContinuousAt (fun x : ℝ => x - a / x) v :=
              continuousAt_id.sub (continuousAt_const.div continuousAt_id hv0)
            exact h1.mul (Real.continuous_exp.continuousAt.comp ((h2.pow 2).neg))))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv1 : 1 < v := hv
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
          have hdiv : a / v ^ 2 ≤ a := div_le_self ha.le (by nlinarith)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion]; exact h1.union h2
    refine (hdom.sub hint_g).congr_fun (fun v _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hadd : ∫ v in Set.Ioi (0 : ℝ), (1 + a / v ^ 2) * g v =
      (∫ v in Set.Ioi (0 : ℝ), g v) + ∫ v in Set.Ioi (0 : ℝ), (a / v ^ 2) * g v := by
    rw [← integral_add hint_g hint_ag]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
  linarith

/-- Line integral of `K_0`: `∫_ℝ K_0(s √(t^2 + y^2)) dy = π s⁻¹ e^{-t s}` for `s > 0, t > 0`. -/
theorem besselK0_line_integral {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ y : ℝ, besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) = Real.pi * s⁻¹ * Real.exp (-t * s) := by
  -- Use Tonelli on 2 * besselK0 (s * √(t² + y²)) = ∫_{τ > 0} τ⁻¹ exp(-τ - (s²t² + s²y²)/(4τ)) dτ
  let K : ℝ → ℝ → ℝ≥0∞ := fun y τ =>
    ENNReal.ofReal (τ⁻¹ * Real.exp (-τ - (s ^ 2 * (t ^ 2 + y ^ 2)) / (4 * τ)))
  have hK_meas : Measurable (Function.uncurry K) := by
    refine ENNReal.measurable_ofReal.comp (measurable_snd.inv.mul (Real.continuous_exp.measurable.comp ?_))
    exact measurable_snd.neg.sub ((measurable_const.mul (measurable_const.add (measurable_fst.pow_const 2))).div
      (measurable_const.mul measurable_snd))
  -- For each y, ENNReal.ofReal (2 * K_0(s √(t² + y²))) = ∫⁻ τ in Ioi 0, K y τ
  have hrow : ∀ y : ℝ, ENNReal.ofReal (2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) =
      ∫⁻ τ in Set.Ioi (0 : ℝ), K y τ := by
    intro y
    have hw : 0 < s * Real.sqrt (t ^ 2 + y ^ 2) :=
      mul_pos hs (Real.sqrt_pos.mpr (by positivity))
    rw [two_mul_besselK0_eq_schwinger hw]
    have hsq : (s * Real.sqrt (t ^ 2 + y ^ 2)) ^ 2 = s ^ 2 * (t ^ 2 + y ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp_rw [hsq]
    have hint_τ : IntegrableOn (fun τ : ℝ => τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ)))
        (Set.Ioi (0 : ℝ)) := by
      have hpos_c : 0 < s ^ 2 * (t ^ 2 + y ^ 2) / 4 := by positivity
      have h1 : IntegrableOn (fun τ : ℝ => τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ)))
          (Set.Ioc 0 1) := by
        refine (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
          (C := (s ^ 2 * (t ^ 2 + y ^ 2) / 4)⁻¹)).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          intro τ hτ
          have hτ0 : τ ≠ 0 := hτ.1.ne'
          exact (ContinuousAt.continuousWithinAt (by
            have h1 : ContinuousAt (fun x : ℝ => -x - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * x)) τ :=
              continuousAt_id.neg.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))
            exact (continuousAt_inv₀ hτ0).mul (Real.continuous_exp.continuousAt.comp h1)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hτ0 : 0 < τ := hτ.1
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hτ0.le) (Real.exp_pos _).le)]
          set c := s ^ 2 * (t ^ 2 + y ^ 2) / 4
          have hexp1 : Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ)) ≤ Real.exp (-(c / τ)) := by
            apply Real.exp_le_exp.mpr
            have : s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ) = c / τ := by dsimp only [c]; ring
            linarith
          have hlin : (c / τ) * Real.exp (-(c / τ)) ≤ 1 := by
            have h := Real.add_one_le_exp (c / τ)
            calc (c / τ) * Real.exp (-(c / τ))
                ≤ Real.exp (c / τ) * Real.exp (-(c / τ)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add]; simp
          have hmul : τ⁻¹ * Real.exp (-(c / τ)) ≤ c⁻¹ := by
            have heq : τ⁻¹ = c⁻¹ * (c / τ) := by field_simp [hpos_c.ne', hτ0.ne']
            rw [heq, mul_assoc]
            calc c⁻¹ * ((c / τ) * Real.exp (-(c / τ)))
                ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hpos_c.le)
              _ = c⁻¹ := mul_one _
          exact le_trans (mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr hτ0.le)) hmul
      have h2 : IntegrableOn (fun τ : ℝ => τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ)))
          (Set.Ioi 1) := by
        have hdom2 : IntegrableOn (fun τ : ℝ => Real.exp (-τ)) (Set.Ioi 1) :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
            (fun τ _ => by simp) measurableSet_Ioi
        refine hdom2.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          intro τ hτ
          have hτ0 : τ ≠ 0 := (lt_trans zero_lt_one (Set.mem_Ioi.mp hτ)).ne'
          exact (ContinuousAt.continuousWithinAt (by
            have h1 : ContinuousAt (fun x : ℝ => -x - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * x)) τ :=
              continuousAt_id.neg.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))
            exact (continuousAt_inv₀ hτ0).mul (Real.continuous_exp.continuousAt.comp h1)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
          have hτ1 : 1 < τ := hτ
          rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.exp_pos _).le)]
          have hinv1 : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ1.le
          have hnn : 0 ≤ s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ) := by positivity
          have hexp : Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ)) ≤ Real.exp (-τ) :=
            Real.exp_le_exp.mpr (by linarith)
          calc τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ))
              ≤ 1 * Real.exp (-τ) := mul_le_mul hinv1 hexp (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-τ) := one_mul _
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
    rw [ofReal_integral_eq_lintegral_ofReal hint_τ]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hτ)) (Real.exp_pos _).le
  -- Compute the swapped double lintegral
  have hcol : ∀ τ ∈ Set.Ioi (0 : ℝ),
      (∫⁻ y : ℝ, K y τ) =
        ENNReal.ofReal ((2 * Real.sqrt Real.pi / s) * (τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ))) := by
    intro τ hτ
    have hτ0 : 0 < τ := Set.mem_Ioi.mp hτ
    have hfact : ∀ y : ℝ, τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ)) =
        (τ⁻¹ * Real.exp (-τ - (s * t / 2) ^ 2 / τ)) * Real.exp (-(s ^ 2 / (4 * τ)) * y ^ 2) := by
      intro y
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hint_y : Integrable (fun y : ℝ => τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ))) volume := by
      simp_rw [hfact]
      exact (integrable_exp_neg_mul_sq (by positivity : 0 < s ^ 2 / (4 * τ))).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (Filter.Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr hτ0.le) (Real.exp_pos _).le)]
    congr 1
    simp_rw [hfact]
    rw [integral_const_mul, integral_gaussian (s ^ 2 / (4 * τ))]
    have hsqrt_eq : Real.sqrt (Real.pi / (s ^ 2 / (4 * τ))) = (2 * Real.sqrt Real.pi / s) * Real.sqrt τ := by
      have h1 : Real.pi / (s ^ 2 / (4 * τ)) = (2 / s) ^ 2 * Real.pi * τ := by
        field_simp [hs.ne', hτ0.ne']; ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity : 0 ≤ 2 / s)]
      ring
    have hτ_pow : τ⁻¹ * Real.sqrt τ = τ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one τ, ← Real.rpow_add hτ0]
      norm_num
    rw [hsqrt_eq]
    calc τ⁻¹ * Real.exp (-τ - (s * t / 2) ^ 2 / τ) * (2 * Real.sqrt Real.pi / s * Real.sqrt τ)
        = (2 * Real.sqrt Real.pi / s) * ((τ⁻¹ * Real.sqrt τ) * Real.exp (-τ - (s * t / 2) ^ 2 / τ)) := by ring
      _ = (2 * Real.sqrt Real.pi / s) * (τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ)) := by rw [hτ_pow]
  -- Evaluate ∫_{τ > 0} τ^{-1/2} exp(-τ - a²/τ) dτ via τ = v² and Glasser's identity
  have houter_eval : ∫ τ in Set.Ioi (0 : ℝ),
      τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ) =
      Real.sqrt Real.pi * Real.exp (-t * s) := by
    let a : ℝ := s * t / 2
    have ha : 0 < a := by positivity
    let f : ℝ → ℝ := fun v => v ^ 2
    let g : ℝ → ℝ := fun τ => τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - a ^ 2 / τ)
    have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext τ; simp only [Set.mem_image, Set.mem_Ioi, f]
      constructor
      · rintro ⟨v, hv, rfl⟩; positivity
      · intro hτ; exact ⟨Real.sqrt τ, Real.sqrt_pos.mpr hτ, Real.sq_sqrt hτ.le⟩
    have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      dsimp only [f] at hxy
      nlinarith
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (2 * v) (Set.Ioi (0 : ℝ)) v := fun v _ => by
      simpa using (hasDerivAt_pow 2 v).hasDerivWithinAt
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
    rw [himg] at hcov
    change ∫ τ in Set.Ioi (0 : ℝ), g τ = _
    rw [hcov]
    have hcongr : ∫ v in Set.Ioi (0 : ℝ), |2 * v| • g (f v) =
        2 * Real.exp (-2 * a) * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(v - a / v) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := Set.mem_Ioi.mp hv
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * v)]
      dsimp only [f, g]
      have hpow : (v ^ 2) ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]
        norm_num
        exact Real.rpow_neg_one v
      rw [hpow, ← mul_assoc, mul_assoc 2 v v⁻¹, mul_inv_cancel₀ hv0.ne', mul_one, mul_assoc, ← Real.exp_add]
      congr 2
      field_simp [hv0.ne']; ring
    rw [hcongr, integral_exp_neg_sub_div_sq ha]
    have h2a : -2 * a = -t * s := by dsimp only [a]; ring
    rw [h2a]; ring
  have houter_int : IntegrableOn
      (fun τ : ℝ => (2 * Real.sqrt Real.pi / s) * (τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ)))
      (Set.Ioi (0 : ℝ)) := by
    refine Integrable.const_mul ?_ _
    have h1 : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ))
        (Set.Ioc 0 1) := by
      have hdom : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro τ hτ
        have hτ0 : 0 < τ := hτ.1
        exact (ContinuousAt.continuousWithinAt (by
          have h1 : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) τ :=
            Real.continuousAt_rpow_const τ _ (Or.inl hτ0.ne')
          have h2 : ContinuousAt (fun x : ℝ => -x - (s * t / 2) ^ 2 / x) τ :=
            continuousAt_id.neg.sub (continuousAt_const.div continuousAt_id hτ0.ne')
          exact h1.mul (Real.continuous_exp.continuousAt.comp h2)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ0 : 0 < τ := hτ.1
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.exp_pos _).le)]
        have hnn : 0 ≤ (s * t / 2) ^ 2 / τ := by positivity
        have hexp : Real.exp (-τ - (s * t / 2) ^ 2 / τ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        calc τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ)
            ≤ τ ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hτ0.le _)
          _ = τ ^ (-(1 / 2 : ℝ)) := mul_one _
    have h2 : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ))
        (Set.Ioi 1) := by
      have hdom2 : IntegrableOn (fun τ : ℝ => Real.exp (-τ)) (Set.Ioi 1) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
          (fun τ _ => by simp) measurableSet_Ioi
      refine hdom2.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro τ hτ
        have hτ0 : 0 < τ := lt_trans zero_lt_one hτ
        exact (ContinuousAt.continuousWithinAt (by
          have h1 : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) τ :=
            Real.continuousAt_rpow_const τ _ (Or.inl hτ0.ne')
          have h2 : ContinuousAt (fun x : ℝ => -x - (s * t / 2) ^ 2 / x) τ :=
            continuousAt_id.neg.sub (continuousAt_const.div continuousAt_id hτ0.ne')
          exact h1.mul (Real.continuous_exp.continuousAt.comp h2)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hτ1 : 1 < τ := hτ
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
        have hpow1 : τ ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ1.le (by norm_num)
        have hnn : 0 ≤ (s * t / 2) ^ 2 / τ := by positivity
        have hexp : Real.exp (-τ - (s * t / 2) ^ 2 / τ) ≤ Real.exp (-τ) :=
          Real.exp_le_exp.mpr (by linarith)
        calc τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ)
            ≤ 1 * Real.exp (-τ) := mul_le_mul hpow1 hexp (Real.exp_pos _).le zero_le_one
          _ = Real.exp (-τ) := one_mul _
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
  -- Combine via Tonelli
  have htonelli : (∫⁻ y : ℝ, ENNReal.ofReal (2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)))) =
      ENNReal.ofReal (2 * (Real.pi * s⁻¹ * Real.exp (-t * s))) := by
    calc (∫⁻ y : ℝ, ENNReal.ofReal (2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))))
        = ∫⁻ y : ℝ, ∫⁻ τ in Set.Ioi (0 : ℝ), K y τ := lintegral_congr hrow
      _ = ∫⁻ τ in Set.Ioi (0 : ℝ), ∫⁻ y : ℝ, K y τ := lintegral_lintegral_swap hK_meas.aemeasurable
      _ = ∫⁻ τ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((2 * Real.sqrt Real.pi / s) *
              (τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ))) :=
          setLIntegral_congr_fun measurableSet_Ioi hcol
      _ = ENNReal.ofReal (∫ τ in Set.Ioi (0 : ℝ),
            (2 * Real.sqrt Real.pi / s) *
              (τ ^ (-(1 / 2 : ℝ)) * Real.exp (-τ - (s * t / 2) ^ 2 / τ))) := by
          rw [ofReal_integral_eq_lintegral_ofReal houter_int]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
          exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (le_of_lt hτ) _) (Real.exp_pos _).le)
      _ = ENNReal.ofReal (2 * (Real.pi * s⁻¹ * Real.exp (-t * s))) := by
          rw [integral_const_mul, houter_eval]
          congr 1
          have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
          calc 2 * Real.sqrt Real.pi / s * (Real.sqrt Real.pi * Real.exp (-t * s))
              = 2 * ((Real.sqrt Real.pi * Real.sqrt Real.pi) * s⁻¹ * Real.exp (-t * s)) := by ring
            _ = 2 * (Real.pi * s⁻¹ * Real.exp (-t * s)) := by rw [hsqpi]
  -- Convert back to Bochner integral
  have hint_lhs : Integrable (fun y : ℝ => 2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) volume := by
    have hcont : Continuous (fun y : ℝ => 2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) :=
      continuous_const.mul (besselK0_continuousOn.comp_continuous
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
        fun y => Set.mem_Ioi.mpr (mul_pos hs (Real.sqrt_pos.mpr (by positivity))))
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ y : ℝ, ‖2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))‖ₑ) =
        ∫⁻ y : ℝ, ENNReal.ofReal (2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) := by
      refine lintegral_congr fun y => Real.eNorm_eq_ofReal
        (mul_nonneg zero_le_two (besselK0_pos (mul_pos hs (Real.sqrt_pos.mpr (by positivity)))).le)
    rw [heq, htonelli]
    exact ENNReal.ofReal_lt_top
  have hboch : (∫ y : ℝ, 2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) =
      2 * (Real.pi * s⁻¹ * Real.exp (-t * s)) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Filter.Eventually.of_forall fun y =>
        mul_nonneg zero_le_two (besselK0_pos (mul_pos hs (Real.sqrt_pos.mpr (by positivity)))).le)
    rw [htonelli] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun y => mul_nonneg zero_le_two (besselK0_pos (mul_pos hs (Real.sqrt_pos.mpr (by positivity)))).le)
      (by positivity)).mp h1
  rw [integral_const_mul] at hboch
  linarith

/-- Laplace transform uniqueness on `[a, ∞)` (`a > 0`): if two Borel measures supported on `[a, ∞)`
have finite and equal Laplace transforms `∫ e^{-t s} dμ_i` for all `t > 1`, then `μ₁ = μ₂`. -/
theorem laplace_measure_eq_of_eq_on_Ioi {a : ℝ} (ha : 0 < a) {μ₁ μ₂ : Measure ℝ}
    (h1 : μ₁ (Set.Iio a) = 0) (h2 : μ₂ (Set.Iio a) = 0)
    (hint1 : ∀ t : ℝ, 1 < t → Integrable (fun s => Real.exp (-t * s)) μ₁)
    (hint2 : ∀ t : ℝ, 1 < t → Integrable (fun s => Real.exp (-t * s)) μ₂)
    (heq : ∀ t : ℝ, 1 < t → (∫ s, Real.exp (-t * s) ∂μ₁) = ∫ s, Real.exp (-t * s) ∂μ₂) :
    μ₁ = μ₂ := by
  -- Step 1: Tilted finite measures ν_i = exp(-2 s) μ_i
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-2 * s))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp (by fun_prop)
  let ν₁ : Measure ℝ := μ₁.withDensity w
  let ν₂ : Measure ℝ := μ₂.withDensity w
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint1 2 (by norm_num))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint2 2 (by norm_num))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hν₁_supp : ν₁ (Set.Iio a) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr h1, lintegral_zero_measure]
  have hν₂_supp : ν₂ (Set.Iio a) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr h2, lintegral_zero_measure]
  -- Step 2: Push forward along φ(s) = exp(-s) onto [0, 1]
  let φ : ℝ → ℝ := fun s => Real.exp (-s)
  have hφ_meas : Measurable φ := by fun_prop
  let σ₁ : Measure ℝ := ν₁.map φ
  let σ₂ : Measure ℝ := ν₂.map φ
  have hσ₁_fin : IsFiniteMeasure σ₁ := Measure.isFiniteMeasure_map ν₁ φ
  have hσ₂_fin : IsFiniteMeasure σ₂ := Measure.isFiniteMeasure_map ν₂ φ
  have hσ_supp : ∀ {ν : Measure ℝ}, ν (Set.Iio a) = 0 → (ν.map φ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro ν hν
    rw [Measure.map_apply hφ_meas measurableSet_Icc.compl]
    refine measure_mono_null (fun s hs => ?_) hν
    by_contra hge
    have hs_ge : a ≤ s := not_lt.mp hge
    apply hs
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hσ₁_supp : σ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := hσ_supp hν₁_supp
  have hσ₂_supp : σ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := hσ_supp hν₂_supp
  -- Step 3: All monomials x^k have equal integrals under σ₁ and σ₂
  have hmom : ∀ k : ℕ, (∫ x, x ^ k ∂σ₁) = ∫ x, x ^ k ∂σ₂ := by
    intro k
    have hpow_int : ∀ (ν : Measure ℝ) (μ : Measure ℝ), ν = μ.withDensity w →
        ∫ x, x ^ k ∂(ν.map φ) = ∫ s, Real.exp (-((k : ℝ) + 2) * s) ∂μ := by
      intro ν μ hν_eq
      rw [integral_map hφ_meas.aemeasurable (by fun_prop : Continuous fun x : ℝ => x ^ k).aestronglyMeasurable,
        hν_eq, integral_withDensity_eq_integral_toReal_smul hw_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [w, φ, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    rw [hpow_int ν₁ μ₁ rfl, hpow_int ν₂ μ₂ rfl]
    exact heq ((k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  -- Helper: any continuous function is integrable on a finite measure supported on [0, 1]
  have hcont_int : ∀ (m : Measure ℝ) [IsFiniteMeasure m], m (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∀ g : ℝ → ℝ, Continuous g → Integrable g m := by
    intro m _ hm g hg
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
    refine (integrable_const C).mono' hg.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂m, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact hm
    filter_upwards [hae] with x hx
    exact hC x hx
  -- Step 4: All polynomials have equal integrals under σ₁ and σ₂
  have hpoly : ∀ p : ℝ[X], (∫ x, p.eval x ∂σ₁) = ∫ x, p.eval x ∂σ₂ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hcont_int σ₁ hσ₁_supp _ p.continuous) (hcont_int σ₁ hσ₁_supp _ q.continuous),
        integral_add (hcont_int σ₂ hσ₂_supp _ p.continuous) (hcont_int σ₂ hσ₂_supp _ q.continuous), hp, hq]
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul, hmom n]
  -- Step 5: Every continuous function on ℝ has equal integrals under σ₁ and σ₂ (Weierstrass on [0, 1])
  have hcont_eq : ∀ f : ℝ → ℝ, Continuous f → (∫ x, f x ∂σ₁) = ∫ x, f x ∂σ₂ := by
    intro f hf
    have hf1 : Integrable f σ₁ := hcont_int σ₁ hσ₁_supp f hf
    have hf2 : Integrable f σ₂ := hcont_int σ₂ hσ₂_supp f hf
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [Real.dist_eq]
    set M := σ₁.real Set.univ + σ₂.real Set.univ + 1
    have hM : 0 < M := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (ε / (2 * M)) (by positivity)
    have hp1 : Integrable (fun x => p.eval x) σ₁ := hcont_int σ₁ hσ₁_supp _ p.continuous
    have hp2 : Integrable (fun x => p.eval x) σ₂ := hcont_int σ₂ hσ₂_supp _ p.continuous
    have hb1 : |(∫ x, f x ∂σ₁) - (∫ x, p.eval x ∂σ₁)| ≤ (ε / (2 * M)) * σ₁.real Set.univ := by
      rw [← integral_sub hf1 hp1]
      calc |∫ x, (f x - p.eval x) ∂σ₁|
          = ‖∫ x, (f x - p.eval x) ∂σ₁‖ := (Real.norm_eq_abs _).symm
        _ ≤ (ε / (2 * M)) * σ₁.real Set.univ := by
            refine norm_integral_le_of_norm_le_const ?_
            have hae : ∀ᵐ x ∂σ₁, x ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hσ₁_supp
            filter_upwards [hae] with x hx
            rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp x hx).le
    have hb2 : |(∫ x, p.eval x ∂σ₂) - (∫ x, f x ∂σ₂)| ≤ (ε / (2 * M)) * σ₂.real Set.univ := by
      rw [← integral_sub hp2 hf2]
      calc |∫ x, (p.eval x - f x) ∂σ₂|
          = ‖∫ x, (p.eval x - f x) ∂σ₂‖ := (Real.norm_eq_abs _).symm
        _ ≤ (ε / (2 * M)) * σ₂.real Set.univ := by
            refine norm_integral_le_of_norm_le_const ?_
            have hae : ∀ᵐ x ∂σ₂, x ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hσ₂_supp
            filter_upwards [hae] with x hx
            rw [Real.norm_eq_abs]; exact (hp x hx).le
    have htri : (∫ x, f x ∂σ₁) - (∫ x, f x ∂σ₂) =
        ((∫ x, f x ∂σ₁) - (∫ x, p.eval x ∂σ₁)) + ((∫ x, p.eval x ∂σ₂) - (∫ x, f x ∂σ₂)) := by
      rw [hpoly p]; ring
    have hsum : |(∫ x, f x ∂σ₁) - (∫ x, f x ∂σ₂)| ≤
        (ε / (2 * M)) * σ₁.real Set.univ + (ε / (2 * M)) * σ₂.real Set.univ := by
      rw [htri]
      exact le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
    have hle_eps : (ε / (2 * M)) * σ₁.real Set.univ + (ε / (2 * M)) * σ₂.real Set.univ ≤ ε := by
      have : σ₁.real Set.univ + σ₂.real Set.univ ≤ M := by dsimp only [M]; linarith
      calc (ε / (2 * M)) * σ₁.real Set.univ + (ε / (2 * M)) * σ₂.real Set.univ
          = (ε / (2 * M)) * (σ₁.real Set.univ + σ₂.real Set.univ) := by ring
        _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 2 := by field_simp [hM.ne']
        _ ≤ ε := by linarith
    linarith
  -- Step 6: σ₁ = σ₂ via regularity + Urysohn bump functions
  have hσ_le : ∀ (m₁ m₂ : Measure ℝ) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂],
      (∀ f : ℝ → ℝ, Continuous f → (∫ x, f x ∂m₁) = ∫ x, f x ∂m₂) → m₁ ≤ m₂ := by
    intro m₁ m₂ _ _ heq_m
    have hreg1 : m₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₁
    have hreg2 : m₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m₂
    have hK_le : ∀ K : Set ℝ, IsCompact K → m₁ K ≤ m₂ K := by
      intro K hK
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨V, hKV, hV_open, hV_le⟩ :=
        exists_isOpen_le_add K m₂ (ne_of_gt (ENNReal.coe_lt_coe.mpr hδ))
      obtain ⟨g0, hg1, _, hg3, hg4⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
      have hg_int1 : Integrable (fun x => g0 x) m₁ :=
        (integrable_const (1 : ℝ)).mono' g0.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg4 x).1]; exact (hg4 x).2)
      have hg_int2 : Integrable (fun x => g0 x) m₂ :=
        (integrable_const (1 : ℝ)).mono' g0.continuous.aestronglyMeasurable
          (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg4 x).1]; exact (hg4 x).2)
      have hreal : m₁.real K ≤ m₂.real V := by
        calc m₁.real K
            = ∫ x, K.indicator (1 : ℝ → ℝ) x ∂m₁ := (integral_indicator_one hK.measurableSet).symm
          _ ≤ ∫ x, g0 x ∂m₁ := integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) hg_int1 fun x => by
              by_cases hx : x ∈ K
              · rw [Set.indicator_of_mem hx, Pi.one_apply, hg1 hx]; rfl
              · rw [Set.indicator_of_notMem hx]; exact (hg4 x).1
          _ = ∫ x, g0 x ∂m₂ := heq_m g0 g0.continuous
          _ ≤ ∫ x, V.indicator (1 : ℝ → ℝ) x ∂m₂ := integral_mono hg_int2 ((integrable_const (1 : ℝ)).indicator hV_open.measurableSet) fun x => by
              by_cases hx : x ∈ tsupport (g0 : ℝ → ℝ)
              · rw [Set.indicator_of_mem (hg3 hx), Pi.one_apply]; exact (hg4 x).2
              · rw [image_eq_zero_of_notMem_tsupport hx]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
          _ = m₂.real V := integral_indicator_one hV_open.measurableSet
      have hmK : m₁ K ≤ m₂ V := by
        rw [← ENNReal.toReal_le_toReal (measure_ne_top m₁ K) (measure_ne_top m₂ V)]
        exact hreal
      exact hmK.trans hV_le
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top m₁ s)]
    exact iSup₂_le fun K hKs => iSup_le fun hK => (hK_le K hK).trans (measure_mono hKs)
  have hσ_eq : σ₁ = σ₂ := le_antisymm (hσ_le σ₁ σ₂ hcont_eq) (hσ_le σ₂ σ₁ fun f hf => (hcont_eq f hf).symm)
  -- Step 7: Pull back along x ↦ -log x to get ν₁ = ν₂, then multiply by exp(2 s) to get μ₁ = μ₂
  have hν_eq : ν₁ = ν₂ := by
    let ψ : ℝ → ℝ := fun x => -Real.log x
    have hψ_meas : Measurable ψ := by fun_prop
    have hinv : ∀ ν : Measure ℝ, (ν.map φ).map ψ = ν := by
      intro ν
      rw [Measure.map_map hψ_meas hφ_meas]
      have hcomp : ψ ∘ φ = id := by ext s; simp [ψ, φ]
      rw [hcomp, Measure.map_id]
    have hmap := congrArg (fun m : Measure ℝ => m.map ψ) hσ_eq
    simpa [σ₁, σ₂, hinv] using hmap
  have hinv_wd : ∀ μ : Measure ℝ, (μ.withDensity w).withDensity (fun s => ENNReal.ofReal (Real.exp (2 * s))) = μ := by
    intro μ
    have hmeas2 : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (2 * s))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    refine Measure.ext fun A hA => ?_
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul μ hw_meas (hmeas2.indicator hA)]
    calc (∫⁻ s, w s * A.indicator (fun s => ENNReal.ofReal (Real.exp (2 * s))) s ∂μ)
        = ∫⁻ s, A.indicator (1 : ℝ → ℝ≥0∞) s ∂μ := by
          refine lintegral_congr fun s => ?_
          by_cases hsA : s ∈ A
          · simp only [Set.indicator_of_mem hsA, Pi.one_apply, w]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            have : -2 * s + 2 * s = 0 := by ring
            rw [this, Real.exp_zero, ENNReal.ofReal_one]
          · simp only [Set.indicator_of_notMem hsA, mul_zero]
      _ = μ A := lintegral_indicator_one hA
  have hwd := congrArg (fun m : Measure ℝ => m.withDensity (fun s => ENNReal.ofReal (Real.exp (2 * s)))) hν_eq
  simpa [ν₁, ν₂, hinv_wd] using hwd

end IsingWeakFieldParticles
