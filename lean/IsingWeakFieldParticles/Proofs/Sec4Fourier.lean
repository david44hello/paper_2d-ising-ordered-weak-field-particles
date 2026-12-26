-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.3. The Fourier multiplier and the Schur test

The Schwinger parameter integrals reduce the product of two propagators to
a Gaussian convolution. Integrating against the spectral measure gives the
two kernel formulas for the multiplier and its weighted form. The Schur bound
uses the arithmetic–geometric mean inequality with an adjustable parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped ComplexConjugate ENNReal

namespace IsingWeakFieldParticles

lemma ae_prod_and {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α → Prop} {q : β → Prop} (hp : ∀ᵐ x ∂μ, p x) (hq : ∀ᵐ y ∂ν, q y) :
    ∀ᵐ z : α × β ∂(μ.prod ν), p z.1 ∧ q z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hq)

lemma ofReal_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ((∫ a, f a ∂μ : ℝ) : ℂ) = ∫ a, (f a : ℂ) ∂μ :=
  (integral_ofReal (𝕜 := ℂ)).symm

/-! ### Part 1: Schwinger–Gaussian Convolution-to-Plancherel Identity -/

/-- Schwinger representation of `e^{-t ω_s(p)} / (2 ω_s(p))` for `s > 0, t > 0, p ∈ ℝ`. -/
lemma schwinger_omegaDisp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (p : ℝ) :
    Real.exp (-t * omegaDisp s p) / (2 * omegaDisp s p) =
      (1 / (2 * Real.sqrt Real.pi)) *
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (-(1 / 2 : ℝ)) * Real.exp (-u * (s ^ 2 + p ^ 2) - t ^ 2 / (4 * u)) := by
  set ω : ℝ := omegaDisp s p
  have hω_sq : ω ^ 2 = s ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  let φ : ℝ → ℝ := fun v => v ^ 2 / ω ^ 2
  let g : ℝ → ℝ := fun u => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u * (s ^ 2 + p ^ 2) - t ^ 2 / (4 * u))
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro hu
      refine ⟨Real.sqrt u * ω, by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hu.le, mul_div_cancel_right₀ _ (pow_ne_zero 2 hω_pos.ne')]
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun x hx y hy hxy => by
    dsimp only [φ] at hxy
    have hsq : x ^ 2 = y ^ 2 := by
      have := congrArg (fun z => z * ω ^ 2) hxy
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hω_pos.ne'),
        div_mul_cancel₀ _ (pow_ne_zero 2 hω_pos.ne')] at this
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    nlinarith [sq_nonneg (x - y)]
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (2 * v / ω ^ 2) (Set.Ioi (0 : ℝ)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / ω ^ 2) (2 * v / ω ^ 2) v := by
      have := (hasDerivAt_pow 2 v).div_const (ω ^ 2)
      simpa [pow_one] using this
    exact h1.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  have hintegrand : ∀ v ∈ Set.Ioi (0 : ℝ),
      |2 * v / ω ^ 2| • g (φ v) =
        ((2 / ω) * Real.exp (-t * ω)) * Real.exp (-(v - (t * ω / 2) / v) ^ 2) := by
    intro v hv
    have hv_pos : 0 < v := hv
    rw [abs_of_pos (by positivity), smul_eq_mul]
    dsimp only [g, φ]
    have hpow : (v ^ 2 / ω ^ 2) ^ (-(1 / 2 : ℝ)) = ω / v := by
      rw [show v ^ 2 / ω ^ 2 = (v / ω) ^ 2 by rw [div_pow],
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity), inv_div]
    rw [hpow]
    have hcoeff : (2 * v / ω ^ 2) * (ω / v) = 2 / ω := by field_simp [hv_pos.ne', hω_pos.ne']
    have hexp : -(v ^ 2 / ω ^ 2) * (s ^ 2 + p ^ 2) - t ^ 2 / (4 * (v ^ 2 / ω ^ 2)) =
        -t * ω + -(v - (t * ω / 2) / v) ^ 2 := by
      rw [← hω_sq]
      field_simp [hv_pos.ne', hω_pos.ne']
      ring
    rw [← mul_assoc, hcoeff, hexp, Real.exp_add]
    ring
  rw [show ∫ u in Set.Ioi (0 : ℝ), g u =
      ∫ v in Set.Ioi (0 : ℝ), ((2 / ω) * Real.exp (-t * ω)) * Real.exp (-(v - (t * ω / 2) / v) ^ 2) from
    hcov.trans (setIntegral_congr_fun measurableSet_Ioi hintegrand)]
  rw [integral_const_mul, integral_exp_neg_sub_div_sq (by positivity : 0 < t * ω / 2)]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_pi, hω_pos.ne']

/-- Integrability of `u^{-1/2} e^{-u s² - t²/(4u)}` on `(0, ∞)` for `s > 0, t > 0`. -/
lemma integrableOn_schwinger_neg_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u * s ^ 2 - t ^ 2 / (4 * u)))
      (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 4 / t ^ 2) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioc
      have hu0 : u ≠ 0 := hu.1.ne'
      exact ((ContinuousAt.rpow_const continuousAt_id (Or.inl hu0)).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_id.neg.mul continuousAt_const).sub
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero (by norm_num) hu0))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : u ≤ 1 := hu.2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)]
      have h1 : u ^ (-(1 / 2 : ℝ)) ≤ u⁻¹ := by
        rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ hu0 (by
          conv_lhs => rw [← Real.sqrt_sq hu0.le]
          exact Real.sqrt_le_sqrt (by nlinarith))
      have h2 : Real.exp (-u * s ^ 2 - t ^ 2 / (4 * u)) ≤ Real.exp (-(t ^ 2 / (4 * u))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : (t ^ 2 / (4 * u)) * Real.exp (-(t ^ 2 / (4 * u))) ≤ 1 := by
        have hx := Real.add_one_le_exp (t ^ 2 / (4 * u))
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have h4 : u⁻¹ * Real.exp (-(t ^ 2 / (4 * u))) ≤ 4 / t ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / t ^ 2)
        have hlhs : (4 / t ^ 2) * (t ^ 2 / (4 * u) * Real.exp (-(t ^ 2 / (4 * u)))) =
            u⁻¹ * Real.exp (-(t ^ 2 / (4 * u))) := by field_simp [hu0.ne', ht.ne']
        linarith
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le (inv_nonneg.mpr hu0.le)).trans h4
  · refine (integrableOn_exp_mul_Ioi (show -(s ^ 2) < 0 by nlinarith) 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu0 : u ≠ 0 := (lt_trans zero_lt_one hu).ne'
      exact ((ContinuousAt.rpow_const continuousAt_id (Or.inl hu0)).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_id.neg.mul continuousAt_const).sub
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero (by norm_num) hu0))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)]
      have h1 : u ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
        exact inv_le_one_of_one_le₀ (by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1.le)
      have h2 : Real.exp (-u * s ^ 2 - t ^ 2 / (4 * u)) ≤ Real.exp (-(s ^ 2) * u) := by
        apply Real.exp_le_exp.mpr
        have ht0 : 0 ≤ t ^ 2 / (4 * u) := by positivity
        linarith
      have := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      simpa using this

/-- Integrability of `u^{-1} e^{-u s² - t²/(4u)}` on `(0, ∞)` for `s > 0, t > 0`. -/
lemma integrableOn_schwinger_neg_one {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u⁻¹ * Real.exp (-u * s ^ 2 - t ^ 2 / (4 * u)))
      (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := 4 / t ^ 2) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioc
      have hu0 : u ≠ 0 := hu.1.ne'
      exact ((continuousAt_inv₀ hu0).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_id.neg.mul continuousAt_const).sub
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero (by norm_num) hu0))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu0.le) (Real.exp_pos _).le)]
      have h2 : Real.exp (-u * s ^ 2 - t ^ 2 / (4 * u)) ≤ Real.exp (-(t ^ 2 / (4 * u))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : (t ^ 2 / (4 * u)) * Real.exp (-(t ^ 2 / (4 * u))) ≤ 1 := by
        have hx := Real.add_one_le_exp (t ^ 2 / (4 * u))
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have h4 : u⁻¹ * Real.exp (-(t ^ 2 / (4 * u))) ≤ 4 / t ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / t ^ 2)
        have hlhs : (4 / t ^ 2) * (t ^ 2 / (4 * u) * Real.exp (-(t ^ 2 / (4 * u)))) =
            u⁻¹ * Real.exp (-(t ^ 2 / (4 * u))) := by field_simp [hu0.ne', ht.ne']
        linarith
      exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hu0.le)).trans h4
  · refine (integrableOn_exp_mul_Ioi (show -(s ^ 2) < 0 by nlinarith) 1).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu0 : u ≠ 0 := (lt_trans zero_lt_one hu).ne'
      exact ((continuousAt_inv₀ hu0).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_id.neg.mul continuousAt_const).sub
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero (by norm_num) hu0))))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu0.le) (Real.exp_pos _).le)]
      have h1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1.le
      have h2 : Real.exp (-u * s ^ 2 - t ^ 2 / (4 * u)) ≤ Real.exp (-(s ^ 2) * u) := by
        apply Real.exp_le_exp.mpr
        have ht0 : 0 ≤ t ^ 2 / (4 * u) := by positivity
        linarith
      have := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      simpa using this

/-- Schwinger representation of `(1 / (2π)) K_0(s √(t² + y²))` in the `u`-variable (`τ = s² u`). -/
lemma besselK0_eq_u_schwinger {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y : ℝ) :
    (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) =
      (1 / (4 * Real.pi)) *
        ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * Real.exp (-u * s ^ 2 - (t ^ 2 + y ^ 2) / (4 * u)) := by
  have hw : 0 < s * Real.sqrt (t ^ 2 + y ^ 2) := mul_pos hs (Real.sqrt_pos.mpr (by positivity))
  have hsch := two_mul_besselK0_eq_schwinger hw
  have hsq : (s * Real.sqrt (t ^ 2 + y ^ 2)) ^ 2 = s ^ 2 * (t ^ 2 + y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq] at hsch
  let φ : ℝ → ℝ := fun u => s ^ 2 * u
  let g : ℝ → ℝ := fun τ => τ⁻¹ * Real.exp (-τ - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * τ))
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext τ; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro hτ; exact ⟨τ / s ^ 2, by positivity, by field_simp [hs.ne']⟩
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun x _ y _ hxy =>
    mul_left_cancel₀ (pow_ne_zero 2 hs.ne') hxy
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (s ^ 2) (Set.Ioi (0 : ℝ)) u := fun u _ =>
    (by simpa using (hasDerivAt_id u).const_mul (s ^ 2) : HasDerivAt φ (s ^ 2) u).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  have heq : ∫ τ in Set.Ioi (0 : ℝ), g τ =
      ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * Real.exp (-u * s ^ 2 - (t ^ 2 + y ^ 2) / (4 * u)) := by
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    rw [abs_of_pos (by positivity : 0 < s ^ 2), smul_eq_mul]
    dsimp only [g, φ]
    have h1 : s ^ 2 * (s ^ 2 * u)⁻¹ = u⁻¹ := by field_simp [hs.ne', hu0.ne']
    have h2 : -(s ^ 2 * u) - s ^ 2 * (t ^ 2 + y ^ 2) / (4 * (s ^ 2 * u)) =
        -u * s ^ 2 - (t ^ 2 + y ^ 2) / (4 * u) := by field_simp [hs.ne', hu0.ne']
    rw [← mul_assoc, h1, h2]
  rw [heq] at hsch
  calc (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))
      = (1 / (4 * Real.pi)) * (2 * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) := by ring
    _ = _ := by rw [hsch]

/-- Complex Gaussian Fourier integral:
`∫_ℝ exp(-a p² - i p z) dp = √(π / a) * exp(-z² / (4 a))` for `a > 0, z ∈ ℝ`. -/
lemma integral_cexp_neg_mul_sq_sub_I_mul {a : ℝ} (ha : 0 < a) (z : ℝ) :
    ∫ p : ℝ, Complex.exp (-((a : ℂ) * (p : ℂ) ^ 2) - Complex.I * (p : ℂ) * (z : ℂ)) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-z ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hcomp : ∀ p : ℝ,
      Complex.exp (-((a : ℂ) * (p : ℂ) ^ 2) - Complex.I * (p : ℂ) * (z : ℂ)) =
        Complex.exp (((-z ^ 2 / (4 * a) : ℝ) : ℂ)) *
          Complex.exp (-(a : ℂ) * ((p : ℂ) + ((z / (2 * a) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    apply Complex.ext <;>
      simp only [sq, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
        zero_add, sub_zero, mul_one, one_mul, neg_zero, zero_sub] <;>
      field_simp [ha.ne'] <;> ring
  simp_rw [hcomp]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (a : ℂ)) (by simpa using ha) (z / (2 * a))]
  have hcpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [hcpow, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm]

/-- Real Gaussian convolution integral:
`∫_ℝ exp(-y² / (4 u₁) - (y + z)² / (4 u₂)) dy = √(4 π u₁ u₂ / (u₁ + u₂)) * exp(-z² / (4 (u₁ + u₂)))`. -/
lemma integral_exp_neg_quad_conv {u1 u2 : ℝ} (hu1 : 0 < u1) (hu2 : 0 < u2) (z : ℝ) :
    ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * u1) - (y + z) ^ 2 / (4 * u2)) =
      Real.sqrt (4 * Real.pi * u1 * u2 / (u1 + u2)) * Real.exp (-z ^ 2 / (4 * (u1 + u2))) := by
  have hu12 : 0 < u1 + u2 := add_pos hu1 hu2
  set α : ℝ := (u1 + u2) / (4 * u1 * u2)
  set c : ℝ := u1 * z / (u1 + u2)
  have hcomp : ∀ y : ℝ,
      Real.exp (-y ^ 2 / (4 * u1) - (y + z) ^ 2 / (4 * u2)) =
        Real.exp (-z ^ 2 / (4 * (u1 + u2))) * Real.exp (-α * (y + c) ^ 2) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    dsimp only [α, c]
    field_simp [hu1.ne', hu2.ne', hu12.ne']
    ring
  simp_rw [hcomp]
  rw [integral_const_mul, integral_add_right_eq_self (fun y => Real.exp (-α * y ^ 2)) c,
    integral_gaussian α, mul_comm]
  congr 2
  dsimp only [α]
  field_simp [hu1.ne', hu2.ne', hu12.ne']

/-- Exact Fourier-convolution identity for two relativistic propagators (`s₁, s₂, t > 0, z ∈ ℝ`):
`(1/(2π)) ∫ e^{-ipz} (e^{-t ω_{s₁}(p)}/(2 ω_{s₁}(p))) (e^{-t ω_{s₂}(p)}/(2 ω_{s₂}(p))) dp
  = ∫ ((1/(2π)) K_0(s₁ √(t² + y²))) ((1/(2π)) K_0(s₂ √(t² + (y + z)²))) dy`. -/
theorem fourier_omegaDisp_mul_eq_besselK0_conv {s1 s2 t : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (ht : 0 < t) (z : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ p : ℝ,
        (((Real.exp (-t * omegaDisp s1 p) / (2 * omegaDisp s1 p)) *
          (Real.exp (-t * omegaDisp s2 p) / (2 * omegaDisp s2 p)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) =
    ((∫ y : ℝ,
        ((1 / (2 * Real.pi)) * besselK0 (s1 * Real.sqrt (t ^ 2 + y ^ 2))) *
        ((1 / (2 * Real.pi)) * besselK0 (s2 * Real.sqrt (t ^ 2 + (y + z) ^ 2))) : ℝ) : ℂ) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let Φ1 : ℝ → ℝ := fun u => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u * s1 ^ 2 - t ^ 2 / (4 * u))
  let Φ2 : ℝ → ℝ := fun u => u ^ (-(1 / 2 : ℝ)) * Real.exp (-u * s2 ^ 2 - t ^ 2 / (4 * u))
  let Ψ1 : ℝ → ℝ := fun u => u⁻¹ * Real.exp (-u * s1 ^ 2 - t ^ 2 / (4 * u))
  let Ψ2 : ℝ → ℝ := fun u => u⁻¹ * Real.exp (-u * s2 ^ 2 - t ^ 2 / (4 * u))
  have hΦ1_int : Integrable Φ1 μI := integrableOn_schwinger_neg_half hs1 ht
  have hΦ2_int : Integrable Φ2 μI := integrableOn_schwinger_neg_half hs2 ht
  have hΨ1_int : Integrable Ψ1 μI := integrableOn_schwinger_neg_one hs1 ht
  have hΨ2_int : Integrable Ψ2 μI := integrableOn_schwinger_neg_one hs2 ht
  have hae_pos : ∀ᵐ u : ℝ × ℝ ∂(μI.prod μI), 0 < u.1 ∧ 0 < u.2 :=
    ae_prod_and (ae_restrict_mem measurableSet_Ioi) (ae_restrict_mem measurableSet_Ioi)
  -- Common double integral over `(u₁, u₂) ∈ (0, ∞)²`
  let K_core : ℝ × ℝ → ℝ := fun u =>
    Φ1 u.1 * Φ2 u.2 * Real.sqrt (Real.pi / (u.1 + u.2)) * Real.exp (-z ^ 2 / (4 * (u.1 + u.2)))
  let J_core : ℝ := (1 / (8 * Real.pi ^ 2)) * ∫ u : ℝ × ℝ, K_core u ∂(μI.prod μI)
  -- Helper: `Φ1 u1 * Φ2 u2 * √(π / (u1 + u2)) ≤ √π * (Ψ1 u1 * Φ2 u2)` for `u1, u2 > 0`
  have hdom_u : ∀ u1 u2 : ℝ, 0 < u1 → 0 < u2 →
      Φ1 u1 * Φ2 u2 * Real.sqrt (Real.pi / (u1 + u2)) ≤ Real.sqrt Real.pi * (Ψ1 u1 * Φ2 u2) := by
    intro u1 u2 hu1 hu2
    have hsqrt_le : Real.sqrt (Real.pi / (u1 + u2)) ≤ Real.sqrt Real.pi * u1 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.rpow_neg hu1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hu1)
        (Real.sqrt_le_sqrt (by linarith))
    have hΦ1_mul : Φ1 u1 * u1 ^ (-(1 / 2 : ℝ)) = Ψ1 u1 := by
      dsimp only [Φ1, Ψ1]
      rw [mul_right_comm, ← Real.rpow_add hu1]
      norm_num
      rw [Real.rpow_neg_one]
    have hΦ2_nn : 0 ≤ Φ2 u2 := mul_nonneg (Real.rpow_nonneg hu2.le _) (Real.exp_pos _).le
    have hΦ1_nn : 0 ≤ Φ1 u1 := mul_nonneg (Real.rpow_nonneg hu1.le _) (Real.exp_pos _).le
    calc Φ1 u1 * Φ2 u2 * Real.sqrt (Real.pi / (u1 + u2))
        ≤ Φ1 u1 * Φ2 u2 * (Real.sqrt Real.pi * u1 ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hΦ1_nn hΦ2_nn)
      _ = Real.sqrt Real.pi * ((Φ1 u1 * u1 ^ (-(1 / 2 : ℝ))) * Φ2 u2) := by ring
      _ = Real.sqrt Real.pi * (Ψ1 u1 * Φ2 u2) := by rw [hΦ1_mul]
  -- Step 1: LHS = `(J_core : ℂ)` via Schwinger + Fubini + complex Gaussian integral
  have hlhs : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ p : ℝ,
        (((Real.exp (-t * omegaDisp s1 p) / (2 * omegaDisp s1 p)) *
          (Real.exp (-t * omegaDisp s2 p) / (2 * omegaDisp s2 p)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) = (J_core : ℂ) := by
    let F : ℝ × (ℝ × ℝ) → ℂ := fun ⟨p, u1, u2⟩ =>
      ((Φ1 u1 * Φ2 u2 : ℝ) : ℂ) *
        Complex.exp (-(((u1 + u2 : ℝ) : ℂ) * (p : ℂ) ^ 2) - Complex.I * (p : ℂ) * (z : ℂ))
    have hpt : ∀ p : ℝ,
        (((Real.exp (-t * omegaDisp s1 p) / (2 * omegaDisp s1 p)) *
          (Real.exp (-t * omegaDisp s2 p) / (2 * omegaDisp s2 p)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) =
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          ∫ u : ℝ × ℝ, F (p, u) ∂(μI.prod μI) := by
      intro p
      rw [schwinger_omegaDisp hs1 ht p, schwinger_omegaDisp hs2 ht p]
      have hconst : (1 / (2 * Real.sqrt Real.pi)) * (1 / (2 * Real.sqrt Real.pi)) = 1 / (4 * Real.pi) := by
        rw [one_div_mul_one_div, show (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi) =
          4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) by ring, Real.mul_self_sqrt Real.pi_pos.le]
      have hprod_real :
          (∫ u1 : ℝ, u1 ^ (-(1 / 2 : ℝ)) * Real.exp (-u1 * (s1 ^ 2 + p ^ 2) - t ^ 2 / (4 * u1)) ∂μI) *
          (∫ u2 : ℝ, u2 ^ (-(1 / 2 : ℝ)) * Real.exp (-u2 * (s2 ^ 2 + p ^ 2) - t ^ 2 / (4 * u2)) ∂μI) =
          ∫ u : ℝ × ℝ,
            (Φ1 u.1 * Φ2 u.2) * Real.exp (-(u.1 + u.2) * p ^ 2) ∂(μI.prod μI) := by
        rw [← integral_prod_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only [Φ1, Φ2]
        have h1 : Real.exp (-u.1 * (s1 ^ 2 + p ^ 2) - t ^ 2 / (4 * u.1)) =
            Real.exp (-u.1 * s1 ^ 2 - t ^ 2 / (4 * u.1)) * Real.exp (-u.1 * p ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-u.2 * (s2 ^ 2 + p ^ 2) - t ^ 2 / (4 * u.2)) =
            Real.exp (-u.2 * s2 ^ 2 - t ^ 2 / (4 * u.2)) * Real.exp (-u.2 * p ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-u.1 * p ^ 2) * Real.exp (-u.2 * p ^ 2) = Real.exp (-(u.1 + u.2) * p ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1, h2, ← h3]; ring
      have hfactor : ((1 / (2 * Real.sqrt Real.pi)) *
            ∫ u1 : ℝ, u1 ^ (-(1 / 2 : ℝ)) * Real.exp (-u1 * (s1 ^ 2 + p ^ 2) - t ^ 2 / (4 * u1)) ∂μI) *
          ((1 / (2 * Real.sqrt Real.pi)) *
            ∫ u2 : ℝ, u2 ^ (-(1 / 2 : ℝ)) * Real.exp (-u2 * (s2 ^ 2 + p ^ 2) - t ^ 2 / (4 * u2)) ∂μI) =
          (1 / (4 * Real.pi)) *
            ∫ u : ℝ × ℝ, (Φ1 u.1 * Φ2 u.2) * Real.exp (-(u.1 + u.2) * p ^ 2) ∂(μI.prod μI) := by
        rw [← hprod_real, ← hconst]; ring
      rw [hfactor, Complex.ofReal_mul, mul_assoc]
      congr 1
      rw [ofReal_integral_eq, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [F]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpt]
    rw [integral_const_mul, ← mul_assoc]
    have hF_meas_m : Measurable F := by
      refine (Complex.continuous_ofReal.measurable.comp ?_).mul
        (Complex.continuous_exp.measurable.comp ?_)
      · have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) => Φ1 q.2.1) :=
          ((measurable_fst.comp measurable_snd).pow_const _).mul
            (Real.continuous_exp.measurable.comp
              (((measurable_fst.comp measurable_snd).neg.mul measurable_const).sub
                (measurable_const.div (measurable_const.mul (measurable_fst.comp measurable_snd)))))
        have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) => Φ2 q.2.2) :=
          ((measurable_snd.comp measurable_snd).pow_const _).mul
            (Real.continuous_exp.measurable.comp
              (((measurable_snd.comp measurable_snd).neg.mul measurable_const).sub
                (measurable_const.div (measurable_const.mul (measurable_snd.comp measurable_snd)))))
        exact hm1.mul hm2
      · exact ((Complex.continuous_ofReal.measurable.comp
            ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))).mul
          ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const 2)).neg.sub
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
            measurable_const)
    have hF_int : Integrable F (volume.prod (μI.prod μI)) := by
      rw [integrable_prod_iff' hF_meas_m.aestronglyMeasurable]
      have hnorm_eq : ∀ u : ℝ × ℝ, 0 < u.1 → 0 < u.2 →
          ∀ p : ℝ, ‖F (p, u)‖ = (Φ1 u.1 * Φ2 u.2) * Real.exp (-(u.1 + u.2) * p ^ 2) := by
        intro u hu1 hu2 p
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (Real.rpow_nonneg hu1.le _) (Real.exp_pos _).le)
          (mul_nonneg (Real.rpow_nonneg hu2.le _) (Real.exp_pos _).le)), Complex.norm_exp]
        congr 2
        simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          sq]
        ring
      constructor
      · filter_upwards [hae_pos] with u hu
        have hu12 : 0 < u.1 + u.2 := add_pos hu.1 hu.2
        have hdom_p : Integrable (fun p : ℝ => (Φ1 u.1 * Φ2 u.2) * Real.exp (-(u.1 + u.2) * p ^ 2)) volume :=
          (integrable_exp_neg_mul_sq hu12).const_mul _
        exact hdom_p.mono' (hF_meas_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun p => (hnorm_eq u hu.1 hu.2 p).le)
      · have hmaj : Integrable (fun u : ℝ × ℝ => Real.sqrt Real.pi * (Ψ1 u.1 * Φ2 u.2)) (μI.prod μI) :=
          (hΨ1_int.mul_prod hΦ2_int).const_mul _
        refine hmaj.mono' (hF_meas_m.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable ?_
        filter_upwards [hae_pos] with u hu
        have hu12 : 0 < u.1 + u.2 := add_pos hu.1 hu.2
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        simp_rw [hnorm_eq u hu.1 hu.2]
        rw [integral_const_mul, integral_gaussian (u.1 + u.2)]
        exact hdom_u u.1 u.2 hu.1 hu.2
    rw [integral_integral_swap (f := fun p u => F (p, u)) hF_int]
    have hinner : ∀ᵐ u : ℝ × ℝ ∂(μI.prod μI),
        (∫ p : ℝ, F (p, u)) = ((K_core u : ℝ) : ℂ) := by
      filter_upwards [hae_pos] with u hu
      dsimp only [F, K_core]
      rw [integral_const_mul, integral_cexp_neg_mul_sq_sub_I_mul (add_pos hu.1 hu.2) z,
        ← Complex.ofReal_mul]
      congr 1; ring
    rw [integral_congr_ae hinner, ← ofReal_integral_eq]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; dsimp only [J_core]; ring
  -- Step 2: RHS = `(J_core : ℂ)` via `besselK0_eq_u_schwinger` + Fubini + real Gaussian convolution
  have hrhs : ((∫ y : ℝ,
        ((1 / (2 * Real.pi)) * besselK0 (s1 * Real.sqrt (t ^ 2 + y ^ 2))) *
        ((1 / (2 * Real.pi)) * besselK0 (s2 * Real.sqrt (t ^ 2 + (y + z) ^ 2))) : ℝ) : ℂ) = (J_core : ℂ) := by
    congr 1
    let G : ℝ × (ℝ × ℝ) → ℝ := fun ⟨y, u1, u2⟩ =>
      Ψ1 u1 * Ψ2 u2 * Real.exp (-y ^ 2 / (4 * u1) - (y + z) ^ 2 / (4 * u2))
    have hpt_y : ∀ y : ℝ,
        ((1 / (2 * Real.pi)) * besselK0 (s1 * Real.sqrt (t ^ 2 + y ^ 2))) *
        ((1 / (2 * Real.pi)) * besselK0 (s2 * Real.sqrt (t ^ 2 + (y + z) ^ 2))) =
        (1 / (16 * Real.pi ^ 2)) * ∫ u : ℝ × ℝ, G (y, u) ∂(μI.prod μI) := by
      intro y
      rw [besselK0_eq_u_schwinger hs1 ht y, besselK0_eq_u_schwinger hs2 ht (y + z)]
      have hprod_y :
          (∫ u1 : ℝ, u1⁻¹ * Real.exp (-u1 * s1 ^ 2 - (t ^ 2 + y ^ 2) / (4 * u1)) ∂μI) *
          (∫ u2 : ℝ, u2⁻¹ * Real.exp (-u2 * s2 ^ 2 - (t ^ 2 + (y + z) ^ 2) / (4 * u2)) ∂μI) =
          ∫ u : ℝ × ℝ, G (y, u) ∂(μI.prod μI) := by
        rw [← integral_prod_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only [G, Ψ1, Ψ2]
        have h1 : Real.exp (-u.1 * s1 ^ 2 - (t ^ 2 + y ^ 2) / (4 * u.1)) =
            Real.exp (-u.1 * s1 ^ 2 - t ^ 2 / (4 * u.1)) * Real.exp (-y ^ 2 / (4 * u.1)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-u.2 * s2 ^ 2 - (t ^ 2 + (y + z) ^ 2) / (4 * u.2)) =
            Real.exp (-u.2 * s2 ^ 2 - t ^ 2 / (4 * u.2)) * Real.exp (-(y + z) ^ 2 / (4 * u.2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (-y ^ 2 / (4 * u.1)) * Real.exp (-(y + z) ^ 2 / (4 * u.2)) =
            Real.exp (-y ^ 2 / (4 * u.1) - (y + z) ^ 2 / (4 * u.2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1, h2, ← h3]; ring
      set I1 : ℝ := ∫ u1 : ℝ, u1⁻¹ * Real.exp (-u1 * s1 ^ 2 - (t ^ 2 + y ^ 2) / (4 * u1)) ∂μI
      set I2 : ℝ := ∫ u2 : ℝ, u2⁻¹ * Real.exp (-u2 * s2 ^ 2 - (t ^ 2 + (y + z) ^ 2) / (4 * u2)) ∂μI
      calc ((1 / (4 * Real.pi)) * I1) * ((1 / (4 * Real.pi)) * I2)
          = (1 / (16 * Real.pi ^ 2)) * (I1 * I2) := by ring
        _ = (1 / (16 * Real.pi ^ 2)) * ∫ u : ℝ × ℝ, G (y, u) ∂(μI.prod μI) := by rw [hprod_y]
    simp_rw [hpt_y]
    rw [integral_const_mul]
    have hG_meas_m : Measurable G := by
      have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) => Ψ1 q.2.1) :=
        (measurable_fst.comp measurable_snd).inv.mul
          (Real.continuous_exp.measurable.comp
            (((measurable_fst.comp measurable_snd).neg.mul measurable_const).sub
              (measurable_const.div (measurable_const.mul (measurable_fst.comp measurable_snd)))))
      have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) => Ψ2 q.2.2) :=
        (measurable_snd.comp measurable_snd).inv.mul
          (Real.continuous_exp.measurable.comp
            (((measurable_snd.comp measurable_snd).neg.mul measurable_const).sub
              (measurable_const.div (measurable_const.mul (measurable_snd.comp measurable_snd)))))
      have hm3 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          Real.exp (-q.1 ^ 2 / (4 * q.2.1) - (q.1 + z) ^ 2 / (4 * q.2.2))) :=
        Real.continuous_exp.measurable.comp
          (((measurable_fst.pow_const 2).neg.div (measurable_const.mul (measurable_fst.comp measurable_snd))).sub
            (((measurable_fst.add measurable_const).pow_const 2).div
              (measurable_const.mul (measurable_snd.comp measurable_snd))))
      exact (hm1.mul hm2).mul hm3
    have hident_u : ∀ u1 u2 : ℝ, 0 < u1 → 0 < u2 →
        Ψ1 u1 * Ψ2 u2 * Real.sqrt (4 * Real.pi * u1 * u2 / (u1 + u2)) =
          2 * (Φ1 u1 * Φ2 u2 * Real.sqrt (Real.pi / (u1 + u2))) := by
      intro u1 u2 hu1 hu2
      have hsqrt : Real.sqrt (4 * Real.pi * u1 * u2 / (u1 + u2)) =
          2 * Real.sqrt u1 * Real.sqrt u2 * Real.sqrt (Real.pi / (u1 + u2)) := by
        rw [show 4 * Real.pi * u1 * u2 / (u1 + u2) = 4 * u1 * u2 * (Real.pi / (u1 + u2)) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h1 : u1⁻¹ * Real.sqrt u1 = u1 ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu1.le, ← Real.sqrt_eq_rpow]
        have hs : Real.sqrt u1 ≠ 0 := (Real.sqrt_pos.mpr hu1).ne'
        field_simp [hu1.ne', hs]; rw [Real.sq_sqrt hu1.le]
      have h2 : u2⁻¹ * Real.sqrt u2 = u2 ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu2.le, ← Real.sqrt_eq_rpow]
        have hs : Real.sqrt u2 ≠ 0 := (Real.sqrt_pos.mpr hu2).ne'
        field_simp [hu2.ne', hs]; rw [Real.sq_sqrt hu2.le]
      dsimp only [Ψ1, Ψ2, Φ1, Φ2]
      rw [hsqrt]
      calc u1⁻¹ * Real.exp (-u1 * s1 ^ 2 - t ^ 2 / (4 * u1)) *
            (u2⁻¹ * Real.exp (-u2 * s2 ^ 2 - t ^ 2 / (4 * u2))) *
            (2 * Real.sqrt u1 * Real.sqrt u2 * Real.sqrt (Real.pi / (u1 + u2)))
          = 2 * ((u1⁻¹ * Real.sqrt u1) * Real.exp (-u1 * s1 ^ 2 - t ^ 2 / (4 * u1)) *
              ((u2⁻¹ * Real.sqrt u2) * Real.exp (-u2 * s2 ^ 2 - t ^ 2 / (4 * u2))) *
              Real.sqrt (Real.pi / (u1 + u2))) := by ring
        _ = _ := by rw [h1, h2]
    have hG_int : Integrable G (volume.prod (μI.prod μI)) := by
      rw [integrable_prod_iff' hG_meas_m.aestronglyMeasurable]
      constructor
      · filter_upwards [hae_pos] with u hu
        have hu1 : 0 < u.1 := hu.1
        have hu2 : 0 < u.2 := hu.2
        have hdom_y : Integrable (fun y : ℝ => (Ψ1 u.1 * Ψ2 u.2) * Real.exp (-(1 / (4 * u.1)) * y ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * u.1))).const_mul _
        refine hdom_y.mono' (hG_meas_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        dsimp only [G]
        have hnn : 0 ≤ Ψ1 u.1 * Ψ2 u.2 :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr hu1.le) (Real.exp_pos _).le)
            (mul_nonneg (inv_nonneg.mpr hu2.le) (Real.exp_pos _).le)
        rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnn
        have hq : 0 ≤ (y + z) ^ 2 / (4 * u.2) := by positivity
        have he : -(1 / (4 * u.1)) * y ^ 2 = -y ^ 2 / (4 * u.1) := by ring
        linarith
      · have hmaj : Integrable (fun u : ℝ × ℝ => (2 * Real.sqrt Real.pi) * (Ψ1 u.1 * Φ2 u.2)) (μI.prod μI) :=
          (hΨ1_int.mul_prod hΦ2_int).const_mul _
        refine hmaj.mono' (hG_meas_m.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable ?_
        filter_upwards [hae_pos] with u hu
        have hu1 : 0 < u.1 := hu.1
        have hu2 : 0 < u.2 := hu.2
        have hnn : 0 ≤ Ψ1 u.1 * Ψ2 u.2 :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr hu1.le) (Real.exp_pos _).le)
            (mul_nonneg (inv_nonneg.mpr hu2.le) (Real.exp_pos _).le)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hnorm_y : ∀ y : ℝ, ‖G (y, u)‖ = G (y, u) := fun y =>
          Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)
        simp_rw [hnorm_y]
        dsimp only [G]
        rw [integral_const_mul, integral_exp_neg_quad_conv hu1 hu2 z, ← mul_assoc,
          hident_u u.1 u.2 hu1 hu2]
        have hexp1 : Real.exp (-z ^ 2 / (4 * (u.1 + u.2))) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          rw [neg_div]
          have hq : 0 ≤ z ^ 2 / (4 * (u.1 + u.2)) := by positivity
          linarith
        have h1 : 2 * (Φ1 u.1 * Φ2 u.2 * Real.sqrt (Real.pi / (u.1 + u.2))) *
            Real.exp (-z ^ 2 / (4 * (u.1 + u.2))) ≤
            2 * (Φ1 u.1 * Φ2 u.2 * Real.sqrt (Real.pi / (u.1 + u.2))) :=
          mul_le_of_le_one_right (by
            have hΦ1_nn : 0 ≤ Φ1 u.1 := mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le
            have hΦ2_nn : 0 ≤ Φ2 u.2 := mul_nonneg (Real.rpow_nonneg hu.2.le _) (Real.exp_pos _).le
            positivity) hexp1
        have h2 := mul_le_mul_of_nonneg_left (hdom_u u.1 u.2 hu1 hu2) (by norm_num : (0 : ℝ) ≤ 2)
        calc 2 * (Φ1 u.1 * Φ2 u.2 * Real.sqrt (Real.pi / (u.1 + u.2))) *
              Real.exp (-z ^ 2 / (4 * (u.1 + u.2)))
            ≤ 2 * (Φ1 u.1 * Φ2 u.2 * Real.sqrt (Real.pi / (u.1 + u.2))) := h1
          _ ≤ 2 * (Real.sqrt Real.pi * (Ψ1 u.1 * Φ2 u.2)) := h2
          _ = 2 * Real.sqrt Real.pi * (Ψ1 u.1 * Φ2 u.2) := by ring
    rw [integral_integral_swap (f := fun y u => G (y, u)) hG_int]
    have hinner_y : ∀ᵐ u : ℝ × ℝ ∂(μI.prod μI),
        (∫ y : ℝ, G (y, u)) = 2 * K_core u := by
      filter_upwards [hae_pos] with u hu
      dsimp only [G, K_core]
      rw [integral_const_mul, integral_exp_neg_quad_conv hu.1 hu.2 z, ← mul_assoc,
        hident_u u.1 u.2 hu.1 hu.2]
      ring
    rw [integral_congr_ae hinner_y, integral_const_mul]
    dsimp only [J_core]
    ring
  exact hlhs.trans hrhs.symm

/-- Elementary bound `besselK0 (s * √(T² + y²)) ≤ (2 * √(π / (2 κ))) * (e^{-s} / s) * e^{-(κ/4) |y|}`
for `T ≥ 2`, `s ≥ κ > 0`, `y ∈ ℝ`. -/
private lemma besselK0_spectral_dom {T s : ℝ} (hT : 2 ≤ T) (hs : kappa ≤ s) (y : ℝ) :
    (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (T ^ 2 + y ^ 2)) ≤
      (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) * (Real.exp (-s) / s) *
        Real.exp (-(kappa / 4) * |y|) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hs_pos : 0 < s := lt_of_lt_of_le hκ_pos hs
  have hr_ge : (3 / 2 : ℝ) + |y| / 4 ≤ Real.sqrt (T ^ 2 + y ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 2 : ℝ) + |y| / 4)]
    apply Real.sqrt_le_sqrt
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| - 1)]
  have hr_ge2 : 2 ≤ Real.sqrt (T ^ 2 + y ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hw_pos : 0 < s * Real.sqrt (T ^ 2 + y ^ 2) := by positivity
  have hK := besselK0_le_sqrt_exp hw_pos
  have hsqrt_le : Real.sqrt (Real.pi / (s * Real.sqrt (T ^ 2 + y ^ 2))) ≤
      Real.sqrt (Real.pi / (2 * kappa)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by nlinarith))
  have hexp_le : Real.exp (-(s * Real.sqrt (T ^ 2 + y ^ 2))) ≤
      2 * (Real.exp (-s) / s) * Real.exp (-(kappa / 4) * |y|) := by
    have h1 : -(s * Real.sqrt (T ^ 2 + y ^ 2)) ≤ -s + -(s / 2) + -(kappa / 4) * |y| := by
      have hsy : (kappa / 4) * |y| ≤ s * (|y| / 4) := by nlinarith [abs_nonneg y]
      nlinarith
    have h2 : Real.exp (-(s / 2)) ≤ 2 / s := by
      have hx := Real.add_one_le_exp (s / 2)
      rw [Real.exp_neg, le_div_iff₀ hs_pos]
      have h3 : (s / 2) * (Real.exp (s / 2))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      linarith
    calc Real.exp (-(s * Real.sqrt (T ^ 2 + y ^ 2)))
        ≤ Real.exp (-s + -(s / 2) + -(kappa / 4) * |y|) := Real.exp_le_exp.mpr h1
      _ = Real.exp (-s) * Real.exp (-(s / 2)) * Real.exp (-(kappa / 4) * |y|) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-s) * (2 / s) * Real.exp (-(kappa / 4) * |y|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = 2 * (Real.exp (-s) / s) * Real.exp (-(kappa / 4) * |y|) := by ring
  calc (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (T ^ 2 + y ^ 2))
      ≤ (1 / (2 * Real.pi)) * (Real.sqrt (Real.pi / (2 * kappa)) *
          (2 * (Real.exp (-s) / s) * Real.exp (-(kappa / 4) * |y|))) := by
        refine mul_le_mul_of_nonneg_left (hK.trans ?_) (by positivity)
        exact mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ = (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) * (Real.exp (-s) / s) *
          Real.exp (-(kappa / 4) * |y|) := by ring

/-- Elementary bound `e^{-T ω_s(p)} / (2 ω_s(p)) ≤ (e^{-s} / s) * e^{-|p|}` for `T ≥ 2, s > 0`. -/
private lemma omegaDisp_spectral_dom {T s : ℝ} (hT : 2 ≤ T) (hs : 0 < s) (p : ℝ) :
    Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p) ≤
      (Real.exp (-s) / s) * Real.exp (-|p|) := by
  have hω_ge_s : s ≤ omegaDisp s p := by
    unfold omegaDisp
    conv_lhs => rw [← Real.sqrt_sq hs.le]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p])
  have hω_pos : 0 < omegaDisp s p := lt_of_lt_of_le hs hω_ge_s
  have h2ω : s + |p| ≤ 2 * omegaDisp s p := by
    unfold omegaDisp
    conv_lhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ s + |p|)]
    rw [show 2 * Real.sqrt (s ^ 2 + p ^ 2) = Real.sqrt (4 * (s ^ 2 + p ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt
    have hp2 : |p| ^ 2 = p ^ 2 := sq_abs p
    nlinarith [sq_nonneg (s - |p|)]
  have hexp : Real.exp (-T * omegaDisp s p) ≤ Real.exp (-s) * Real.exp (-|p|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)
      ≤ (Real.exp (-s) * Real.exp (-|p|)) / s :=
        div_le_div₀ (by positivity) hexp hs (by linarith)
    _ = (Real.exp (-s) / s) * Real.exp (-|p|) := by ring

/-- Elementary `Integrable` helper for `e^{-c |x|}` on `ℝ` (`c > 0`). -/
lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (c * x)) (Set.Iic (0 : ℝ)) :=
    integrableOn_exp_mul_Iic hc 0
  have hunion : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  rw [← integrableOn_univ, hunion]
  refine IntegrableOn.union ?_ ?_
  · exact h2.congr_fun (fun x hx => by
      have hx0 : x ≤ 0 := hx
      rw [abs_of_nonpos hx0]; ring) measurableSet_Iic
  · exact h1.congr_fun (fun x hx => by
      have hx0 : 0 < x := hx
      rw [abs_of_pos hx0]) measurableSet_Ioi

/-- Deduces `SigmaFinite aTildeRho` from `aTildeRho (Iio aKappaPrime) = 0` and
`Integrable (fun s => exp (-s) / s) aTildeRho` (`0 < aKappaPrime`). -/
lemma sigmaFinite_of_exp_div_integrable
    {aKappaPrime : ℝ} (hkp : 0 < aKappaPrime) {aTildeRho : Measure ℝ}
    (hsupp : aTildeRho (Set.Iio aKappaPrime) = 0)
    (hfin : Integrable (fun s => Real.exp (-s) / s) aTildeRho) :
    SigmaFinite aTildeRho := by
  let S : ℕ → Set ℝ := fun n => Set.Iic (aKappaPrime + (n : ℝ))
  refine ⟨⟨{
    set := S
    set_mem := fun _ => trivial
    finite := fun n => by
      have hdecomp : S n ⊆ Set.Iio aKappaPrime ∪ Set.Icc aKappaPrime (aKappaPrime + (n : ℝ)) := by
        intro s hs
        by_cases h : s < aKappaPrime
        · exact Or.inl h
        · exact Or.inr ⟨not_lt.mp h, hs⟩
      refine lt_of_le_of_lt (measure_mono hdecomp) ?_
      refine lt_of_le_of_lt (measure_union_le _ _) ?_
      rw [hsupp, zero_add]
      set c : ℝ := Real.exp (-(aKappaPrime + (n : ℝ))) / (aKappaPrime + (n : ℝ))
      have hc : 0 < c := by positivity
      have hle : ENNReal.ofReal c * aTildeRho (Set.Icc aKappaPrime (aKappaPrime + (n : ℝ))) ≤
          ∫⁻ s, ‖Real.exp (-s) / s‖ₑ ∂aTildeRho := by
        calc ENNReal.ofReal c * aTildeRho (Set.Icc aKappaPrime (aKappaPrime + (n : ℝ)))
            = ∫⁻ _s in Set.Icc aKappaPrime (aKappaPrime + (n : ℝ)), ENNReal.ofReal c ∂aTildeRho := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ s in Set.Icc aKappaPrime (aKappaPrime + (n : ℝ)), ‖Real.exp (-s) / s‖ₑ ∂aTildeRho := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
              have hs_pos : 0 < s := lt_of_lt_of_le hkp hs.1
              rw [Real.eNorm_eq_ofReal (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hs.2])) hs_pos hs.2
          _ ≤ ∫⁻ s, ‖Real.exp (-s) / s‖ₑ ∂aTildeRho := setLIntegral_le_lintegral _ _
      have hlt : ENNReal.ofReal c * aTildeRho (Set.Icc aKappaPrime (aKappaPrime + (n : ℝ))) < ⊤ :=
        lt_of_le_of_lt hle hfin.2
      have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_ne] at hlt
      exact lt_irrefl ⊤ hlt
    spanning := by
      ext s; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Iic]
      obtain ⟨n, hn⟩ := exists_nat_gt (s - aKappaPrime)
      exact ⟨n, by linarith⟩
  }⟩⟩

/-- Spectral-measure Fourier-convolution identity:
`(1/(2π)) ∫ e^{-ipz} â_T(p)² dp = ∫ a(T, a - z/2) a(T, a + z/2) da`. -/
theorem fourier_aHat_sq_eq_aLimit_conv
    (aZ aKappaPrime : ℝ) (aTildeRho : Measure ℝ)
    (haZ : 0 < aZ) (hkp : kappa < aKappaPrime)
    (hsupp : aTildeRho (Set.Iio aKappaPrime) = 0)
    (hfin : Integrable (fun s => Real.exp (-s) / s) aTildeRho)
    {T : ℝ} (hT : 2 ≤ T) (z : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ p : ℝ, (((aHatFromSpectral aZ aTildeRho T p) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) =
    ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho T (a - z / 2) *
        aLimitFromSpectral aZ aTildeRho T (a + z / 2) : ℝ) : ℂ) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hkp_pos : 0 < aKappaPrime := lt_trans hκ_pos hkp
  have hT_pos : 0 < T := by linarith
  have : SigmaFinite aTildeRho := sigmaFinite_of_exp_div_integrable hkp_pos hsupp hfin
  let ρ : Measure ℝ := ENNReal.ofReal aZ • Measure.dirac kappa + aTildeRho
  have : IsFiniteMeasure (ENNReal.ofReal aZ • Measure.dirac kappa) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have : SigmaFinite ρ := inferInstance
  have hρ_ae : ∀ᵐ s ∂ρ, kappa ≤ s := by
    rw [ae_iff]
    change (ENNReal.ofReal aZ • Measure.dirac kappa + aTildeRho) {s | ¬ kappa ≤ s} = 0
    have hset : {s : ℝ | ¬ kappa ≤ s} = Set.Iio kappa := by ext s; exact not_le
    rw [hset]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iio]
    have h2 : aTildeRho (Set.Iio kappa) = 0 :=
      measure_mono_null (fun s hs => lt_trans hs hkp) hsupp
    simp [h2]
  have hρ_ae_prod : ∀ᵐ s : ℝ × ℝ ∂(ρ.prod ρ), kappa ≤ s.1 ∧ kappa ≤ s.2 :=
    ae_prod_and hρ_ae hρ_ae
  have hρ_fin : Integrable (fun s => Real.exp (-s) / s) ρ :=
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure hfin
  have hae_tilde : ∀ᵐ s ∂aTildeRho, kappa ≤ s := by
    rw [ae_iff]
    exact measure_mono_null (fun s hs => lt_trans (not_le.mp hs) hkp) hsupp
  -- Measurability of `omegaDisp` and `besselK0` kernels
  have hmeas_ω : Measurable (fun q : ℝ × ℝ => Real.exp (-T * omegaDisp q.2 q.1) / (2 * omegaDisp q.2 q.1)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).div
      (measurable_const.mul
        (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))
  have hm_bessel : Measurable besselK0 := by
    have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-q.1 * Real.cosh q.2)) :=
      (Real.continuous_exp.comp (continuous_fst.neg.mul (Real.continuous_cosh.comp continuous_snd))).stronglyMeasurable
    exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
  have hmeas_K0 : Measurable (fun q : ℝ × ℝ => (1 / (2 * Real.pi)) * besselK0 (q.2 * Real.sqrt (T ^ 2 + q.1 ^ 2))) :=
    measurable_const.mul (hm_bessel.comp (measurable_snd.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_fst.pow_const 2)))))
  -- Rewrite `aHatFromSpectral` and `aLimitFromSpectral` as integrals over `ρ`
  have haHat_eq : ∀ p : ℝ, aHatFromSpectral aZ aTildeRho T p =
      ∫ s, (Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)) ∂ρ := by
    intro p
    have hint_t : Integrable (fun s => Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)) aTildeRho := by
      refine (hfin.mul_const (Real.exp (-|p|))).mono'
        (hmeas_ω.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [hae_tilde] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hκ_pos hs
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))]
      exact omegaDisp_spectral_dom hT hs_pos p
    have hint_d : Integrable (fun s => Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p))
        (ENNReal.ofReal aZ • Measure.dirac kappa) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint_d hint_t, integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal haZ.le]
    unfold aHatFromSpectral; ring
  have haLim_eq : ∀ y : ℝ, aLimitFromSpectral aZ aTildeRho T y =
      ∫ s, ((1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (T ^ 2 + y ^ 2))) ∂ρ := by
    intro y
    have hint_t : Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (T ^ 2 + y ^ 2))) aTildeRho := by
      refine ((hfin.const_mul (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi)).mul_const
        (Real.exp (-(kappa / 4) * |y|))).mono'
        (hmeas_K0.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [hae_tilde] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hκ_pos hs
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (besselK0_pos (mul_pos hs_pos (Real.sqrt_pos.mpr (by positivity)))).le)]
      exact besselK0_spectral_dom hT hs y
    have hint_d : Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (T ^ 2 + y ^ 2)))
        (ENNReal.ofReal aZ • Measure.dirac kappa) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint_d hint_t, integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal haZ.le]
    unfold aLimitFromSpectral
    congr 1; ring
  -- Rewrite LHS by expanding `aHat^2` as a product integral over `ρ.prod ρ` and swapping `∫ p` inside
  let Fp : ℝ × (ℝ × ℝ) → ℂ := fun ⟨p, s1, s2⟩ =>
    (((Real.exp (-T * omegaDisp s1 p) / (2 * omegaDisp s1 p)) *
      (Real.exp (-T * omegaDisp s2 p) / (2 * omegaDisp s2 p)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ)))
  have hFp_meas : Measurable Fp := by
    have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-T * omegaDisp q.2.1 q.1) / (2 * omegaDisp q.2.1 q.1)) :=
      hmeas_ω.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-T * omegaDisp q.2.2 q.1) / (2 * omegaDisp q.2.2 q.1)) :=
      hmeas_ω.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (Complex.continuous_ofReal.measurable.comp (hm1.mul hm2)).mul
      (Complex.continuous_exp.measurable.comp
        (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
          measurable_const).neg))
  have hFp_int : Integrable Fp (volume.prod (ρ.prod ρ)) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        Real.exp (-2 * |q.1|) * ((Real.exp (-q.2.1) / q.2.1) * (Real.exp (-q.2.2) / q.2.2)))
        (volume.prod (ρ.prod ρ)) :=
      (integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 2)).mul_prod (hρ_fin.mul_prod hρ_fin)
    refine hdom.mono' hFp_meas.aestronglyMeasurable ?_
    have hae_all : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(volume.prod (ρ.prod ρ)), kappa ≤ q.2.1 ∧ kappa ≤ q.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae hρ_ae_prod
    filter_upwards [hae_all] with q hq
    have hs1 : 0 < q.2.1 := lt_of_lt_of_le hκ_pos hq.1
    have hs2 : 0 < q.2.2 := lt_of_lt_of_le hκ_pos hq.2
    dsimp only [Fp]
    have hnorm_e : ‖Complex.exp (-(Complex.I * (q.1 : ℂ) * (z : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hnorm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))
        (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity)))]
    have h1 := omegaDisp_spectral_dom hT hs1 q.1
    have h2 := omegaDisp_spectral_dom hT hs2 q.1
    have hmul := mul_le_mul h1 h2 (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity)) (by positivity)
    have hcombine : (Real.exp (-q.2.1) / q.2.1 * Real.exp (-|q.1|)) * (Real.exp (-q.2.2) / q.2.2 * Real.exp (-|q.1|)) =
        Real.exp (-2 * |q.1|) * ((Real.exp (-q.2.1) / q.2.1) * (Real.exp (-q.2.2) / q.2.2)) := by
      have hexp : Real.exp (-|q.1|) * Real.exp (-|q.1|) = Real.exp (-2 * |q.1|) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = (Real.exp (-|q.1|) * Real.exp (-|q.1|)) * ((Real.exp (-q.2.1) / q.2.1) * (Real.exp (-q.2.2) / q.2.2)) := by ring
        _ = _ := by rw [hexp]
    linarith
  have hlhs_swap : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ p : ℝ, (((aHatFromSpectral aZ aTildeRho T p) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) =
      ∫ s : ℝ × ℝ, ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ p : ℝ, Fp (p, s)) ∂(ρ.prod ρ) := by
    have hsq : ∀ p : ℝ, (((aHatFromSpectral aZ aTildeRho T p) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) =
        ∫ s : ℝ × ℝ, Fp (p, s) ∂(ρ.prod ρ) := by
      intro p
      rw [sq, haHat_eq p, ← integral_prod_mul, ofReal_integral_eq, ← integral_mul_const]
    simp_rw [hsq]
    rw [integral_integral_swap (f := fun p s => Fp (p, s)) hFp_int, ← integral_const_mul]
  -- Rewrite RHS by shifting `a ↦ y + z / 2` and swapping `∫ y` inside `∫ (s1, s2)`
  let Gy : ℝ × (ℝ × ℝ) → ℝ := fun ⟨y, s1, s2⟩ =>
    ((1 / (2 * Real.pi)) * besselK0 (s1 * Real.sqrt (T ^ 2 + y ^ 2))) *
    ((1 / (2 * Real.pi)) * besselK0 (s2 * Real.sqrt (T ^ 2 + (y + z) ^ 2)))
  have hGy_meas : Measurable Gy :=
    (hmeas_K0.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hmeas_K0.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.comp measurable_snd)))
  have hGy_int : Integrable Gy (volume.prod (ρ.prod ρ)) := by
    set Ck : ℝ := (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) ^ 2
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        (Ck * Real.exp (-(kappa / 4) * |q.1|)) *
          ((Real.exp (-q.2.1) / q.2.1) * (Real.exp (-q.2.2) / q.2.2)))
        (volume.prod (ρ.prod ρ)) :=
      ((integrable_exp_neg_abs (by positivity : 0 < kappa / 4)).const_mul Ck).mul_prod
        (hρ_fin.mul_prod hρ_fin)
    refine hdom.mono' hGy_meas.aestronglyMeasurable ?_
    have hae_all : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(volume.prod (ρ.prod ρ)), kappa ≤ q.2.1 ∧ kappa ≤ q.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae hρ_ae_prod
    filter_upwards [hae_all] with q hq
    have hs1 : 0 < q.2.1 := lt_of_lt_of_le hκ_pos hq.1
    have hs2 : 0 < q.2.2 := lt_of_lt_of_le hκ_pos hq.2
    dsimp only [Gy]
    have h1_nn : 0 ≤ (1 / (2 * Real.pi)) * besselK0 (q.2.1 * Real.sqrt (T ^ 2 + q.1 ^ 2)) :=
      mul_nonneg (by positivity) (besselK0_pos (mul_pos hs1 (Real.sqrt_pos.mpr (by positivity)))).le
    have h2_nn : 0 ≤ (1 / (2 * Real.pi)) * besselK0 (q.2.2 * Real.sqrt (T ^ 2 + (q.1 + z) ^ 2)) :=
      mul_nonneg (by positivity) (besselK0_pos (mul_pos hs2 (Real.sqrt_pos.mpr (by positivity)))).le
    rw [Real.norm_of_nonneg (mul_nonneg h1_nn h2_nn)]
    have hb1 := besselK0_spectral_dom hT hq.1 q.1
    have hb2 := besselK0_spectral_dom hT hq.2 (q.1 + z)
    have hexp2 : Real.exp (-(kappa / 4) * |q.1 + z|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (q.1 + z)])
    have hb2' : (1 / (2 * Real.pi)) * besselK0 (q.2.2 * Real.sqrt (T ^ 2 + (q.1 + z) ^ 2)) ≤
        (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) * (Real.exp (-q.2.2) / q.2.2) := by
      calc _ ≤ _ := hb2
        _ ≤ (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) * (Real.exp (-q.2.2) / q.2.2) * 1 :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = _ := mul_one _
    have hmul := mul_le_mul hb1 hb2' h2_nn (by positivity)
    dsimp only [Ck]
    linarith [show (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi * (Real.exp (-q.2.1) / q.2.1) *
        Real.exp (-(kappa / 4) * |q.1|)) *
        (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi * (Real.exp (-q.2.2) / q.2.2)) =
      ((Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) ^ 2 * Real.exp (-(kappa / 4) * |q.1|)) *
        (Real.exp (-q.2.1) / q.2.1 * (Real.exp (-q.2.2) / q.2.2)) by ring]
  have hrhs_swap : ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho T (a - z / 2) *
        aLimitFromSpectral aZ aTildeRho T (a + z / 2) : ℝ) : ℂ) =
      ∫ s : ℝ × ℝ, ((∫ y : ℝ, Gy (y, s) : ℝ) : ℂ) ∂(ρ.prod ρ) := by
    have hshift : (∫ a : ℝ, aLimitFromSpectral aZ aTildeRho T (a - z / 2) *
        aLimitFromSpectral aZ aTildeRho T (a + z / 2)) =
        ∫ y : ℝ, aLimitFromSpectral aZ aTildeRho T y *
          aLimitFromSpectral aZ aTildeRho T (y + z) := by
      have := integral_add_right_eq_self (μ := volume) (fun y : ℝ =>
        aLimitFromSpectral aZ aTildeRho T y * aLimitFromSpectral aZ aTildeRho T (y + z)) (-(z / 2))
      rw [← this]
      congr 1; ext a
      rw [show a + -(z / 2) = a - z / 2 by ring, show a - z / 2 + z = a + z / 2 by ring]
    rw [hshift]
    have hprod_y : ∀ y : ℝ, aLimitFromSpectral aZ aTildeRho T y *
        aLimitFromSpectral aZ aTildeRho T (y + z) =
        ∫ s : ℝ × ℝ, Gy (y, s) ∂(ρ.prod ρ) := fun y => by
      rw [haLim_eq y, haLim_eq (y + z), ← integral_prod_mul]
    simp_rw [hprod_y]
    rw [integral_integral_swap (f := fun y s => Gy (y, s)) hGy_int, ofReal_integral_eq]
  rw [hlhs_swap, hrhs_swap]
  refine integral_congr_ae ?_
  filter_upwards [hρ_ae_prod] with s hs
  exact fourier_omegaDisp_mul_eq_besselK0_conv
    (lt_of_lt_of_le hκ_pos hs.1) (lt_of_lt_of_le hκ_pos hs.2) hT_pos z

/-- Identification of `opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f g` with the
convolution kernel integral of `aLimitFromSpectral` on `[r0, r1]²`. -/
theorem opAT_eq_kernel_integral
    (aZ aKappaPrime : ℝ) (aTildeRho : Measure ℝ)
    (haZ : 0 < aZ) (hkp : kappa < aKappaPrime)
    (hsupp : aTildeRho (Set.Iio aKappaPrime) = 0)
    (hfin : Integrable (fun s => Real.exp (-s) / s) aTildeRho)
    {T : ℕ} (hT : 2 ≤ T) {r0 r1 : ℝ} (_hr01 : r0 ≤ r1)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0)
    (hg_cont : Continuous g) (hg_supp : ∀ r, r ∉ Set.Icc r0 r1 → g r = 0) :
    opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f g =
      ∫ r in Set.Icc r0 r1, ∫ r' in Set.Icc r0 r1,
        starRingEnd ℂ (f r) * g r' *
          ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (r' - r) / 2) *
              aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (r' - r) / 2) : ℝ) : ℂ) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hae_tilde : ∀ᵐ s ∂aTildeRho, kappa ≤ s := by
    rw [ae_iff]
    exact measure_mono_null (fun s hs => lt_trans (not_le.mp hs) hkp) hsupp
  -- Uniform exponential bound `0 ≤ aHatFromSpectral T p ≤ C_hat * exp (-|p|)`
  set C_hat : ℝ := aZ * (Real.exp (-kappa) / kappa) + ∫ s, Real.exp (-s) / s ∂aTildeRho
  have haHat_bnd : ∀ p : ℝ, 0 ≤ aHatFromSpectral aZ aTildeRho (T : ℝ) p ∧
      aHatFromSpectral aZ aTildeRho (T : ℝ) p ≤ C_hat * Real.exp (-|p|) := by
    intro p
    unfold aHatFromSpectral
    have h1_nn : 0 ≤ (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p) :=
      mul_nonneg (div_nonneg haZ.le (by unfold omegaDisp; positivity)) (Real.exp_pos _).le
    have h1_le : (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p) ≤
        aZ * (Real.exp (-kappa) / kappa) * Real.exp (-|p|) := by
      have hdom := omegaDisp_spectral_dom hTr hκ_pos p
      calc (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p)
          = aZ * (Real.exp (-(T : ℝ) * omegaDisp kappa p) / (2 * omegaDisp kappa p)) := by ring
        _ ≤ aZ * ((Real.exp (-kappa) / kappa) * Real.exp (-|p|)) := mul_le_mul_of_nonneg_left hdom haZ.le
        _ = _ := by ring
    have h2_nn : 0 ≤ ∫ s, (Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) ∂aTildeRho :=
      integral_nonneg fun s => div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity)
    have h2_int : Integrable (fun s => Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) aTildeRho := by
      have hm : Measurable (fun s : ℝ => Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))).div
          (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))
      refine (hfin.mul_const (Real.exp (-|p|))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hae_tilde] with s hs
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))]
      exact omegaDisp_spectral_dom hTr (lt_of_lt_of_le hκ_pos hs) p
    have h2_le : (∫ s, (Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) ∂aTildeRho) ≤
        (∫ s, Real.exp (-s) / s ∂aTildeRho) * Real.exp (-|p|) := by
      rw [← integral_mul_const]
      refine integral_mono_ae h2_int (hfin.mul_const _) ?_
      filter_upwards [hae_tilde] with s hs
      exact omegaDisp_spectral_dom hTr (lt_of_lt_of_le hκ_pos hs) p
    exact ⟨add_nonneg h1_nn h2_nn, by dsimp only [C_hat]; linarith⟩
  have haHat_meas : Measurable (fun p : ℝ => aHatFromSpectral aZ aTildeRho (T : ℝ) p) := by
    unfold aHatFromSpectral
    have hm1 : Measurable (fun p : ℝ => (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p)) :=
      (measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_id.pow_const 2))))).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_id.pow_const 2)))))
    have hm2 : Measurable (fun p : ℝ => ∫ s, Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p) ∂aTildeRho) := by
      have : SigmaFinite aTildeRho := sigmaFinite_of_exp_div_integrable (lt_trans hκ_pos hkp) hsupp hfin
      have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-(T : ℝ) * omegaDisp q.2 q.1) / (2 * omegaDisp q.2 q.1)) :=
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).div
          (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).stronglyMeasurable
      exact (hsm.integral_prod_right (ν := aTildeRho)).measurable
    exact hm1.add hm2
  -- Restrict the Fourier transforms of `f` and `g` to `Set.Icc r0 r1`
  let μI : Measure ℝ := volume.restrict (Set.Icc r0 r1)
  have hf_hat : ∀ p : ℝ, (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r) =
      ∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r ∂μI := fun p => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr; simp [hf_supp r hr]
  have hg_hat : ∀ p : ℝ, (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * g r) =
      ∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * g r ∂μI := fun p => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr; simp [hg_supp r hr]
  -- Expand `opATFromSymbol` as a triple integral over `volume.prod (μI.prod μI)` and swap `∫ p` inside
  let H : ℝ × (ℝ × ℝ) → ℂ := fun ⟨p, r, r'⟩ =>
    (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (f r) * g r' * Complex.exp (-(Complex.I * (p : ℂ) * ((r' - r : ℝ) : ℂ))))
  have hH_meas : Measurable H := by
    have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) => (((aHatFromSpectral aZ aTildeRho (T : ℝ) q.1) ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((haHat_meas.comp measurable_fst).pow_const 2)
    have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) => starRingEnd ℂ (f q.2.1)) :=
      (Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_fst.comp measurable_snd)
    have hm3 : Measurable (fun q : ℝ × (ℝ × ℝ) => g q.2.2) :=
      hg_cont.measurable.comp (measurable_snd.comp measurable_snd)
    have hm4 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        Complex.exp (-(Complex.I * (q.1 : ℂ) * ((q.2.2 - q.2.1 : ℝ) : ℂ)))) :=
      Complex.continuous_exp.measurable.comp
        (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)))).neg)
    exact hm1.mul ((hm2.mul hm3).mul hm4)
  have hH_int : Integrable H (volume.prod (μI.prod μI)) := by
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hf_cont.continuousOn
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hg_cont.continuousOn
    have hMf_nn : 0 ≤ max Mf 0 := le_max_right _ _
    have hMg_nn : 0 ≤ max Mg 0 := le_max_right _ _
    have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
    have hdom_p : Integrable (fun p : ℝ => (C_hat ^ 2 * max Mf 0 * max Mg 0) * Real.exp (-2 * |p|)) volume :=
      (integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 2)).const_mul _
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        ((C_hat ^ 2 * max Mf 0 * max Mg 0) * Real.exp (-2 * |q.1|)) * (1 : ℝ)) (volume.prod (μI.prod μI)) :=
      hdom_p.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hH_meas.aestronglyMeasurable ?_
    have hae_Icc : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(volume.prod (μI.prod μI)),
        q.2.1 ∈ Set.Icc r0 r1 ∧ q.2.2 ∈ Set.Icc r0 r1 :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_prod_and (ae_restrict_mem measurableSet_Icc) (ae_restrict_mem measurableSet_Icc))
    filter_upwards [hae_Icc] with q hq
    dsimp only [H]
    have he1 : ‖Complex.exp (-(Complex.I * (q.1 : ℂ) * ((q.2.2 - q.2.1 : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, norm_mul, he1, mul_one, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_one]
    have ha := haHat_bnd q.1
    have hC_hat_nn : 0 ≤ C_hat := by
      have : 0 ≤ ∫ s, Real.exp (-s) / s ∂aTildeRho :=
        integral_nonneg_of_ae (by filter_upwards [hae_tilde] with s hs
                                  have := lt_of_lt_of_le hκ_pos hs; positivity)
      dsimp only [C_hat]; positivity
    have ha_sq : (aHatFromSpectral aZ aTildeRho (T : ℝ) q.1) ^ 2 ≤ C_hat ^ 2 * Real.exp (-2 * |q.1|) := by
      have hsq := sq_le_sq' (by linarith [ha.1, mul_nonneg hC_hat_nn (Real.exp_pos (-|q.1|)).le]) ha.2
      rw [mul_pow, ← Real.exp_natCast_mul] at hsq
      simpa [show (2 : ℝ) * -|q.1| = -2 * |q.1| by ring] using hsq
    have hf_le : ‖f q.2.1‖ ≤ max Mf 0 := (hMf q.2.1 hq.1).trans (le_max_left _ 0)
    have hg_le : ‖g q.2.2‖ ≤ max Mg 0 := (hMg q.2.2 hq.2).trans (le_max_left _ 0)
    have hfg : ‖f q.2.1‖ * ‖g q.2.2‖ ≤ max Mf 0 * max Mg 0 :=
      mul_le_mul hf_le hg_le (norm_nonneg _) hMf_nn
    have hmul := mul_le_mul ha_sq hfg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    linarith
  have hexpand : ∀ p : ℝ,
      (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r) *
        (∫ r' : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r' : ℂ))) * g r') =
      ∫ u : ℝ × ℝ, H (p, u) ∂(μI.prod μI) := by
    intro p
    rw [hf_hat p, hg_hat p, ← integral_conj, mul_assoc, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [H]
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-(Complex.I * (p : ℂ) * (u.1 : ℂ))) = Complex.I * (p : ℂ) * (u.1 : ℂ) := by
      simp
    rw [hconj]
    have hexp : Complex.exp (Complex.I * (p : ℂ) * (u.1 : ℂ)) *
        Complex.exp (-(Complex.I * (p : ℂ) * (u.2 : ℂ))) =
        Complex.exp (-(Complex.I * (p : ℂ) * ((u.2 - u.1 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (p : ℂ) * (u.1 : ℂ)) * starRingEnd ℂ (f u.1) *
            (Complex.exp (-(Complex.I * (p : ℂ) * (u.2 : ℂ))) * g u.2))
        = (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ (f u.1) * g u.2 *
              (Complex.exp (Complex.I * (p : ℂ) * (u.1 : ℂ)) *
                Complex.exp (-(Complex.I * (p : ℂ) * (u.2 : ℂ))))) := by ring
      _ = _ := by rw [hexp]
  unfold opATFromSymbol
  simp_rw [hexpand]
  rw [integral_integral_swap (f := fun p u => H (p, u)) hH_int, ← integral_const_mul,
    integral_prod _ (hH_int.integral_prod_right.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
  dsimp only [H]
  have hpull : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ p : ℝ, (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (f r) * g r' * Complex.exp (-(Complex.I * (p : ℂ) * ((r' - r : ℝ) : ℂ))))) =
      starRingEnd ℂ (f r) * g r' *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ p : ℝ, (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (p : ℂ) * ((r' - r : ℝ) : ℂ)))) := by
    have hre : ∀ p : ℝ, (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (f r) * g r' * Complex.exp (-(Complex.I * (p : ℂ) * ((r' - r : ℝ) : ℂ)))) =
        (starRingEnd ℂ (f r) * g r') *
          ((((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (p : ℂ) * ((r' - r : ℝ) : ℂ)))) := fun p => by ring
    simp_rw [hre]
    rw [integral_const_mul]; ring
  rw [hpull, fourier_aHat_sq_eq_aLimit_conv aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hTr (r' - r)]

/-- Identification of `opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g` with the
`(r + r')`-weighted convolution kernel integral on `[r0, r1]²`. -/
theorem opATWeight_eq_kernel_integral
    (aZ aKappaPrime : ℝ) (aTildeRho : Measure ℝ)
    (haZ : 0 < aZ) (hkp : kappa < aKappaPrime)
    (hsupp : aTildeRho (Set.Iio aKappaPrime) = 0)
    (hfin : Integrable (fun s => Real.exp (-s) / s) aTildeRho)
    {T : ℕ} (hT : 2 ≤ T) {r0 r1 : ℝ} (hr01 : r0 ≤ r1)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0)
    (hg_cont : Continuous g) (hg_supp : ∀ r, r ∉ Set.Icc r0 r1 → g r = 0) :
    opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g =
      ∫ r in Set.Icc r0 r1, ∫ r' in Set.Icc r0 r1,
        starRingEnd ℂ (f r) * g r' * (((r + r' : ℝ) : ℂ) *
          ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (r' - r) / 2) *
              aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (r' - r) / 2) : ℝ) : ℂ)) := by
  have h1 := opAT_eq_kernel_integral aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hT hr01
    (f := fun r => (r : ℂ) * f r) (g := g)
    (Complex.continuous_ofReal.mul hf_cont) (fun r hr => by simp [hf_supp r hr])
    hg_cont hg_supp
  have h2 := opAT_eq_kernel_integral aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hT hr01
    (f := f) (g := fun r => (r : ℂ) * g r)
    hf_cont hf_supp
    (Complex.continuous_ofReal.mul hg_cont) (fun r hr => by simp [hg_supp r hr])
  have hsplit : opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g =
      opATFromSymbol (aHatFromSpectral aZ aTildeRho) T (fun r => (r : ℂ) * f r) g +
      opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f (fun r => (r : ℂ) * g r) := by
    -- Split the `p`-integral in `opATWeightFromSymbol` as sum of two integrable `p`-integrands
    have hκ_pos : 0 < kappa := by unfold kappa; norm_num
    have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hae_tilde : ∀ᵐ s ∂aTildeRho, kappa ≤ s := by
      rw [ae_iff]
      exact measure_mono_null (fun s hs => lt_trans (not_le.mp hs) hkp) hsupp
    set C_hat : ℝ := aZ * (Real.exp (-kappa) / kappa) + ∫ s, Real.exp (-s) / s ∂aTildeRho
    have hint_op : ∀ (φ ψ : ℝ → ℂ), Continuous φ → (∀ r, r ∉ Set.Icc r0 r1 → φ r = 0) →
        Continuous ψ → (∀ r, r ∉ Set.Icc r0 r1 → ψ r = 0) →
        Integrable (fun p : ℝ =>
          (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
            starRingEnd ℂ (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * φ r) *
            (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * ψ r)) volume := by
      intro φ ψ hφc hφs hψc hψs
      have : SigmaFinite aTildeRho := sigmaFinite_of_exp_div_integrable (lt_trans hκ_pos hkp) hsupp hfin
      have haHat_meas : Measurable (fun p : ℝ => aHatFromSpectral aZ aTildeRho (T : ℝ) p) := by
        unfold aHatFromSpectral
        have hm1 : Measurable (fun p : ℝ => (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p)) :=
          (measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            (measurable_const.add (measurable_id.pow_const 2))))).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_id.pow_const 2)))))
        have hm2 : Measurable (fun p : ℝ => ∫ s, Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p) ∂aTildeRho) := by
          have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-(T : ℝ) * omegaDisp q.2 q.1) / (2 * omegaDisp q.2 q.1)) :=
            ((Real.continuous_exp.measurable.comp (measurable_const.mul
              (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).div
              (measurable_const.mul
                (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).stronglyMeasurable
          exact (hsm.integral_prod_right (ν := aTildeRho)).measurable
        exact hm1.add hm2
      have hhat_meas : ∀ (χ : ℝ → ℂ), Continuous χ →
          Measurable (fun p : ℝ => ∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * χ r) := fun χ hχ => by
        have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Complex.exp (-(Complex.I * (q.1 : ℂ) * (q.2 : ℂ))) * χ q.2) :=
          ((Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp continuous_snd)).neg)).mul (hχ.comp continuous_snd)).stronglyMeasurable
        exact (hsm.integral_prod_right (ν := volume)).measurable
      have hhat_bnd : ∀ (χ : ℝ → ℂ), Continuous χ → (∀ r, r ∉ Set.Icc r0 r1 → χ r = 0) →
          ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ, ‖∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * χ r‖ ≤ M := by
        intro χ hχc hχs
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hχc.continuousOn
        refine ⟨max M 0 * (r1 - r0), mul_nonneg (le_max_right _ _) (by linarith), fun p => ?_⟩
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc r0 r1) (fun r hr => by simp [hχs r hr])]
        calc ‖∫ r in Set.Icc r0 r1, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * χ r‖
            ≤ ∫ r in Set.Icc r0 r1, ‖Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * χ r‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _r in Set.Icc r0 r1, max M 0 := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc fun r hr => ?_
              · exact (Continuous.norm ((Complex.continuous_exp.comp
                  ((continuous_const.mul Complex.continuous_ofReal).neg)).mul hχc)).continuousOn.integrableOn_Icc
              · rw [norm_mul, Complex.norm_exp]
                simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul,
                  Complex.I_im, one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
                  Complex.mul_im, neg_zero, Real.exp_zero, one_mul]
                exact (hM r hr).trans (le_max_left _ 0)
          _ = max M 0 * (r1 - r0) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hr01, mul_comm]
      obtain ⟨Mφ, hMφ_nn, hMφ⟩ := hhat_bnd φ hφc hφs
      obtain ⟨Mψ, hMψ_nn, hMψ⟩ := hhat_bnd ψ hψc hψs
      refine ((integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 2)).const_mul (C_hat ^ 2 * Mφ * Mψ)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp (haHat_meas.pow_const 2)).mul
          (Complex.continuous_conj.measurable.comp (hhat_meas φ hφc))).mul (hhat_meas ψ hψc) |>.aestronglyMeasurable
      · refine Eventually.of_forall fun p => ?_
        have ha_nn : 0 ≤ aHatFromSpectral aZ aTildeRho (T : ℝ) p := by
          unfold aHatFromSpectral
          exact add_nonneg (mul_nonneg (div_nonneg haZ.le (by unfold omegaDisp; positivity)) (Real.exp_pos _).le)
            (integral_nonneg fun _ => div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))
        have ha_le : aHatFromSpectral aZ aTildeRho (T : ℝ) p ≤ C_hat * Real.exp (-|p|) := by
          unfold aHatFromSpectral
          have h1 := omegaDisp_spectral_dom hTr hκ_pos p
          have h2_int : Integrable (fun s => Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) aTildeRho := by
            have hm : Measurable (fun s : ℝ => Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) :=
              (Real.continuous_exp.measurable.comp (measurable_const.mul
                (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))).div
                (measurable_const.mul
                  (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))
            refine (hfin.mul_const (Real.exp (-|p|))).mono' hm.aestronglyMeasurable ?_
            filter_upwards [hae_tilde] with s hs
            rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))]
            exact omegaDisp_spectral_dom hTr (lt_of_lt_of_le hκ_pos hs) p
          have h2 : (∫ s, Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p) ∂aTildeRho) ≤
              (∫ s, Real.exp (-s) / s ∂aTildeRho) * Real.exp (-|p|) := by
            rw [← integral_mul_const]
            refine integral_mono_ae h2_int (hfin.mul_const _) ?_
            filter_upwards [hae_tilde] with s hs
            exact omegaDisp_spectral_dom hTr (lt_of_lt_of_le hκ_pos hs) p
          have h1' : (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p) ≤
              aZ * (Real.exp (-kappa) / kappa) * Real.exp (-|p|) := by
            calc _ = aZ * (Real.exp (-(T : ℝ) * omegaDisp kappa p) / (2 * omegaDisp kappa p)) := by ring
              _ ≤ aZ * ((Real.exp (-kappa) / kappa) * Real.exp (-|p|)) := mul_le_mul_of_nonneg_left h1 haZ.le
              _ = _ := by ring
          dsimp only [C_hat]; linarith
        have ha_sq : (aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 ≤ C_hat ^ 2 * Real.exp (-2 * |p|) := by
          have hsq := sq_le_sq' (by linarith [ha_nn, mul_nonneg (by
            have : 0 ≤ ∫ s, Real.exp (-s) / s ∂aTildeRho :=
              integral_nonneg_of_ae (by filter_upwards [hae_tilde] with s hs
                                        have := lt_of_lt_of_le hκ_pos hs; positivity)
            dsimp only [C_hat]; positivity : 0 ≤ C_hat) (Real.exp_pos (-|p|)).le]) ha_le
          rw [mul_pow, ← Real.exp_natCast_mul] at hsq
          simpa [show (2 : ℝ) * -|p| = -2 * |p| by ring] using hsq
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        calc (aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 *
              ‖∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * φ r‖ *
              ‖∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * ψ r‖
            ≤ (C_hat ^ 2 * Real.exp (-2 * |p|)) * Mφ * Mψ :=
              mul_le_mul (mul_le_mul ha_sq (hMφ p) (norm_nonneg _) (by positivity))
                (hMψ p) (norm_nonneg _) (by positivity)
          _ = C_hat ^ 2 * Mφ * Mψ * Real.exp (-2 * |p|) := by ring
    unfold opATWeightFromSymbol opATFromSymbol
    rw [← mul_add, ← integral_add
      (hint_op (fun r => (r : ℂ) * f r) g (Complex.continuous_ofReal.mul hf_cont)
        (fun r hr => by simp [hf_supp r hr]) hg_cont hg_supp)
      (hint_op f (fun r => (r : ℂ) * g r) hf_cont hf_supp
        (Complex.continuous_ofReal.mul hg_cont) (fun r hr => by simp [hg_supp r hr]))]
    congr 2; ext p; ring
  rw [hsplit, h1, h2]
  -- Combine the two outer integrals on `[r0, r1]`
  have hconv_cont : Continuous (fun z : ℝ =>
      ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - z / 2) *
          aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + z / 2) : ℝ) : ℂ)) := by
    have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hκ_pos : 0 < kappa := by unfold kappa; norm_num
    have hae_tilde : ∀ᵐ s ∂aTildeRho, kappa ≤ s := by
      rw [ae_iff]
      exact measure_mono_null (fun s hs => lt_trans (not_le.mp hs) hkp) hsupp
    set C_hat : ℝ := aZ * (Real.exp (-kappa) / kappa) + ∫ s, Real.exp (-s) / s ∂aTildeRho
    have hconv_eq : ∀ z : ℝ, ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - z / 2) *
          aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + z / 2) : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ p : ℝ, (((aHatFromSpectral aZ aTildeRho (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ))) := fun z =>
      (fourier_aHat_sq_eq_aLimit_conv aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hTr z).symm
    simp_rw [hconv_eq]
    refine continuous_const.mul ?_
    refine continuous_of_dominated
      (bound := fun p => C_hat ^ 2 * Real.exp (-2 * |p|)) ?_ ?_
      ((integrable_exp_neg_abs (by norm_num : (0 : ℝ) < 2)).const_mul _) ?_
    · intro z
      have : SigmaFinite aTildeRho := sigmaFinite_of_exp_div_integrable (lt_trans hκ_pos hkp) hsupp hfin
      have haHat_meas : Measurable (fun p : ℝ => aHatFromSpectral aZ aTildeRho (T : ℝ) p) := by
        unfold aHatFromSpectral
        have hm1 : Measurable (fun p : ℝ => (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p)) :=
          (measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            (measurable_const.add (measurable_id.pow_const 2))))).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_id.pow_const 2)))))
        have hm2 : Measurable (fun p : ℝ => ∫ s, Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p) ∂aTildeRho) := by
          have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-(T : ℝ) * omegaDisp q.2 q.1) / (2 * omegaDisp q.2 q.1)) :=
            ((Real.continuous_exp.measurable.comp (measurable_const.mul
              (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).div
              (measurable_const.mul
                (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))))).stronglyMeasurable
          exact (hsm.integral_prod_right (ν := aTildeRho)).measurable
        exact hm1.add hm2
      exact ((Complex.continuous_ofReal.measurable.comp (haHat_meas.pow_const 2)).mul
        (Complex.continuous_exp.measurable.comp
          (((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).neg))).aestronglyMeasurable
    · intro z; refine Eventually.of_forall fun p => ?_
      have he : ‖Complex.exp (-(Complex.I * (p : ℂ) * (z : ℂ)))‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have ha_nn : 0 ≤ aHatFromSpectral aZ aTildeRho (T : ℝ) p := by
        unfold aHatFromSpectral
        exact add_nonneg (mul_nonneg (div_nonneg haZ.le (by unfold omegaDisp; positivity)) (Real.exp_pos _).le)
          (integral_nonneg fun _ => div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))
      have ha_le : aHatFromSpectral aZ aTildeRho (T : ℝ) p ≤ C_hat * Real.exp (-|p|) := by
        unfold aHatFromSpectral
        have h1 := omegaDisp_spectral_dom hTr hκ_pos p
        have h2_int : Integrable (fun s => Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) aTildeRho := by
          have hm : Measurable (fun s : ℝ => Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p)) :=
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))).div
              (measurable_const.mul
                (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))
          refine (hfin.mul_const (Real.exp (-|p|))).mono' hm.aestronglyMeasurable ?_
          filter_upwards [hae_tilde] with s hs
          rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by unfold omegaDisp; positivity))]
          exact omegaDisp_spectral_dom hTr (lt_of_lt_of_le hκ_pos hs) p
        have h2 : (∫ s, Real.exp (-(T : ℝ) * omegaDisp s p) / (2 * omegaDisp s p) ∂aTildeRho) ≤
            (∫ s, Real.exp (-s) / s ∂aTildeRho) * Real.exp (-|p|) := by
          rw [← integral_mul_const]
          refine integral_mono_ae h2_int (hfin.mul_const _) ?_
          filter_upwards [hae_tilde] with s hs
          exact omegaDisp_spectral_dom hTr (lt_of_lt_of_le hκ_pos hs) p
        have h1' : (aZ / (2 * omegaDisp kappa p)) * Real.exp (-(T : ℝ) * omegaDisp kappa p) ≤
            aZ * (Real.exp (-kappa) / kappa) * Real.exp (-|p|) := by
          calc _ = aZ * (Real.exp (-(T : ℝ) * omegaDisp kappa p) / (2 * omegaDisp kappa p)) := by ring
            _ ≤ aZ * ((Real.exp (-kappa) / kappa) * Real.exp (-|p|)) := mul_le_mul_of_nonneg_left h1 haZ.le
            _ = _ := by ring
        dsimp only [C_hat]; linarith
      have hsq := sq_le_sq' (by linarith [ha_nn, mul_nonneg (by
        have : 0 ≤ ∫ s, Real.exp (-s) / s ∂aTildeRho :=
          integral_nonneg_of_ae (by filter_upwards [hae_tilde] with s hs
                                    have := lt_of_lt_of_le hκ_pos hs; positivity)
        dsimp only [C_hat]; positivity : 0 ≤ C_hat) (Real.exp_pos (-|p|)).le]) ha_le
      rw [mul_pow, ← Real.exp_natCast_mul] at hsq
      simpa [show (2 : ℝ) * -|p| = -2 * |p| by ring] using hsq
    · refine Eventually.of_forall fun p => ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg))
  have hint_outer : ∀ (φ ψ : ℝ → ℂ), Continuous φ → Continuous ψ →
      IntegrableOn (fun r => ∫ r' in Set.Icc r0 r1,
        starRingEnd ℂ (φ r) * ψ r' *
          ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (r' - r) / 2) *
              aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (r' - r) / 2) : ℝ) : ℂ)) (Set.Icc r0 r1) := by
    intro φ ψ hφ hψ
    have hcont : Continuous (fun r => ∫ r' in Set.Icc r0 r1,
        starRingEnd ℂ (φ r) * ψ r' *
          ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (r' - r) / 2) *
              aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (r' - r) / 2) : ℝ) : ℂ)) := by
      have h2c : Continuous (fun q : ℝ × ℝ =>
          starRingEnd ℂ (φ q.1) * ψ q.2 *
            ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (q.2 - q.1) / 2) *
                aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (q.2 - q.1) / 2) : ℝ) : ℂ)) :=
        ((Complex.continuous_conj.comp (hφ.comp continuous_fst)).mul (hψ.comp continuous_snd)).mul
          (hconv_cont.comp (continuous_snd.sub continuous_fst))
      have : IsFiniteMeasure (volume.restrict (Set.Icc r0 r1)) := ⟨by simp [Real.volume_Icc]⟩
      refine continuous_iff_continuousAt.mpr fun r_0 => ?_
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc (r_0 - 1) (r_0 + 1) ×ˢ Set.Icc r0 r1) h2c.continuousOn
      refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun r =>
          (h2c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Icc_mem_nhds (show r_0 - 1 < r_0 by linarith) (show r_0 < r_0 + 1 by linarith)] with r hr
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
        exact (hM (r, r') ⟨hr, hr'⟩).trans (le_max_left _ 0)
      · exact Eventually.of_forall fun r' =>
          (h2c.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact hcont.continuousOn.integrableOn_Icc
  rw [← integral_add
    (hint_outer (fun r => (r : ℂ) * f r) g (Complex.continuous_ofReal.mul hf_cont) hg_cont)
    (hint_outer f (fun r => (r : ℂ) * g r) hf_cont (Complex.continuous_ofReal.mul hg_cont))]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  have hin1 : IntegrableOn (fun r' : ℝ =>
      starRingEnd ℂ ((r : ℂ) * f r) * g r' *
        ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (r' - r) / 2) *
            aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (r' - r) / 2) : ℝ) : ℂ)) (Set.Icc r0 r1) :=
    ((continuous_const.mul hg_cont).mul (hconv_cont.comp (continuous_id.sub continuous_const))).continuousOn.integrableOn_Icc
  have hin2 : IntegrableOn (fun r' : ℝ =>
      starRingEnd ℂ (f r) * ((r' : ℂ) * g r') *
        ((∫ a : ℝ, aLimitFromSpectral aZ aTildeRho (T : ℝ) (a - (r' - r) / 2) *
            aLimitFromSpectral aZ aTildeRho (T : ℝ) (a + (r' - r) / 2) : ℝ) : ℂ)) (Set.Icc r0 r1) :=
    ((continuous_const.mul (Complex.continuous_ofReal.mul hg_cont)).mul
      (hconv_cont.comp (continuous_id.sub continuous_const))).continuousOn.integrableOn_Icc
  rw [← integral_add hin1 hin2]
  refine setIntegral_congr_fun measurableSet_Icc fun r' _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  push_cast; ring

/-! ### Part 2: AM-GM Schur Test for Integral Kernels on `L²([r₀, r₁])` -/

/-- **Schur test for integral kernels on `L²([r₀, r₁])`:**
If `K : ℝ → ℝ → ℝ` is jointly integrable on `[r₀, r₁]²` with row and column `L¹`-norms `≤ B`,
then `‖∬ conj(f(r)) g(r') K(r, r')‖ ≤ B ‖f‖₂ ‖g‖₂` for continuous `f, g` supported in `[r₀, r₁]`. -/
theorem schur_test_Icc {r0 r1 B : ℝ} (_hr01 : r0 ≤ r1) (hB : 0 ≤ B)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0)
    (hg_cont : Continuous g) (hg_supp : ∀ r, r ∉ Set.Icc r0 r1 → g r = 0)
    {K : ℝ → ℝ → ℝ}
    (hK_int : Integrable (Function.uncurry K) ((volume.restrict (Set.Icc r0 r1)).prod (volume.restrict (Set.Icc r0 r1))))
    (hrow : ∀ r ∈ Set.Icc r0 r1, (∫ r' in Set.Icc r0 r1, |K r r'|) ≤ B)
    (hcol : ∀ r' ∈ Set.Icc r0 r1, (∫ r in Set.Icc r0 r1, |K r r'|) ≤ B) :
    ‖∫ r in Set.Icc r0 r1, ∫ r' in Set.Icc r0 r1, starRingEnd ℂ (f r) * g r' * (K r r' : ℂ)‖ ≤
      B * Real.sqrt (∫ r : ℝ, ‖f r‖ ^ 2) * Real.sqrt (∫ r : ℝ, ‖g r‖ ^ 2) := by
  let μI : Measure ℝ := volume.restrict (Set.Icc r0 r1)
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hf_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hg_cont.continuousOn
  set Mf' : ℝ := max Mf 0
  set Mg' : ℝ := max Mg 0
  have hMf'_nn : 0 ≤ Mf' := le_max_right _ _
  have hMg'_nn : 0 ≤ Mg' := le_max_right _ _
  -- Step 1: Norm bound `‖∬ ...‖ ≤ ∬ ‖f r‖ * ‖g r'‖ * |K r r'|`
  have hnorm_prod_int : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ * ‖g q.2‖ * |K q.1 q.2|) (μI.prod μI) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ => ‖f q.1‖ * ‖g q.2‖ * |K q.1 q.2|) (μI.prod μI) :=
      (((hf_cont.norm.comp continuous_fst).mul (hg_cont.norm.comp continuous_snd)).aestronglyMeasurable).mul
        hK_int.aestronglyMeasurable.norm
    refine (hK_int.norm.const_mul (Mf' * Mg')).mono' hmeas ?_
    have hae : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.1 ∈ Set.Icc r0 r1 ∧ q.2 ∈ Set.Icc r0 r1 :=
      ae_prod_and (ae_restrict_mem measurableSet_Icc) (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _))]
    have h1 : ‖f q.1‖ ≤ Mf' := (hMf q.1 hq.1).trans (le_max_left _ 0)
    have h2 : ‖g q.2‖ ≤ Mg' := (hMg q.2 hq.2).trans (le_max_left _ 0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hMf'_nn) (abs_nonneg _)
  have hstep1 : ‖∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * (K r r' : ℂ) ∂μI) ∂μI‖ ≤
      ∫ q : ℝ × ℝ, ‖f q.1‖ * ‖g q.2‖ * |K q.1 q.2| ∂(μI.prod μI) := by
    rw [integral_prod _ hnorm_prod_int]
    calc ‖∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * (K r r' : ℂ) ∂μI) ∂μI‖
        ≤ ∫ r : ℝ, ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * (K r r' : ℂ) ∂μI‖ ∂μI :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ, (∫ r' : ℝ, ‖f r‖ * ‖g r'‖ * |K r r'| ∂μI) ∂μI := by
          refine integral_mono_ae ?_ (hnorm_prod_int.integral_prod_left) ?_
          · refine (hnorm_prod_int.integral_prod_left).mono' ?_ ?_
            · have hC_int : Integrable (fun q : ℝ × ℝ => starRingEnd ℂ (f q.1) * g q.2 * (K q.1 q.2 : ℂ)) (μI.prod μI) := by
                refine hnorm_prod_int.mono' ?_ (Eventually.of_forall fun q => ?_)
                · exact (((Complex.continuous_conj.comp hf_cont).comp continuous_fst).mul
                    (hg_cont.comp continuous_snd)).aestronglyMeasurable.mul
                    (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable)
                · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
              exact (hC_int.integral_prod_left).aestronglyMeasurable.norm
            · refine Eventually.of_forall fun r => ?_
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              calc ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * (K r r' : ℂ) ∂μI‖
                  ≤ ∫ r' : ℝ, ‖starRingEnd ℂ (f r) * g r' * (K r r' : ℂ)‖ ∂μI :=
                    norm_integral_le_integral_norm _
                _ = ∫ r' : ℝ, ‖f r‖ * ‖g r'‖ * |K r r'| ∂μI := by
                    congr 1; ext r'
                    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
          · refine Eventually.of_forall fun r => ?_
            calc ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * (K r r' : ℂ) ∂μI‖
                ≤ ∫ r' : ℝ, ‖starRingEnd ℂ (f r) * g r' * (K r r' : ℂ)‖ ∂μI :=
                  norm_integral_le_integral_norm _
              _ = ∫ r' : ℝ, ‖f r‖ * ‖g r'‖ * |K r r'| ∂μI := by
                  congr 1; ext r'
                  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  -- Step 2: AM-GM bound for every `t > 0`
  set F2 : ℝ := ∫ r : ℝ, ‖f r‖ ^ 2
  set G2 : ℝ := ∫ r' : ℝ, ‖g r'‖ ^ 2
  have hF2_eq : (∫ r : ℝ, ‖f r‖ ^ 2 ∂μI) = F2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by simp [hf_supp r hr]
  have hG2_eq : (∫ r' : ℝ, ‖g r'‖ ^ 2 ∂μI) = G2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r' hr' => by simp [hg_supp r' hr']
  have hF2_nn : 0 ≤ F2 := integral_nonneg fun _ => sq_nonneg _
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ => sq_nonneg _
  have hF_int_K : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ ^ 2 * |K q.1 q.2|) (μI.prod μI) := by
    refine (hK_int.norm.const_mul (Mf' ^ 2)).mono'
      (((hf_cont.norm.pow 2).comp continuous_fst).aestronglyMeasurable.mul
        hK_int.aestronglyMeasurable.norm) ?_
    have hae : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.1 ∈ Set.Icc r0 r1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    have h1 : ‖f q.1‖ ≤ Mf' := (hMf q.1 hq).trans (le_max_left _ 0)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (f q.1)]) h1) (abs_nonneg _)
  have hG_int_K : Integrable (fun q : ℝ × ℝ => ‖g q.2‖ ^ 2 * |K q.1 q.2|) (μI.prod μI) := by
    refine (hK_int.norm.const_mul (Mg' ^ 2)).mono'
      (((hg_cont.norm.pow 2).comp continuous_snd).aestronglyMeasurable.mul
        hK_int.aestronglyMeasurable.norm) ?_
    have hae : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.2 ∈ Set.Icc r0 r1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with q hq
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    have h2 : ‖g q.2‖ ≤ Mg' := (hMg q.2 hq).trans (le_max_left _ 0)
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (g q.2)]) h2) (abs_nonneg _)
  have htermF : (∫ q : ℝ × ℝ, ‖f q.1‖ ^ 2 * |K q.1 q.2| ∂(μI.prod μI)) ≤ B * F2 := by
    rw [integral_prod _ hF_int_K, ← hF2_eq, ← integral_const_mul]
    refine integral_mono_ae hF_int_K.integral_prod_left
      (((hf_cont.norm.pow 2).continuousOn.integrableOn_Icc).const_mul B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [integral_const_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hrow r hr) (sq_nonneg _)
  have htermG : (∫ q : ℝ × ℝ, ‖g q.2‖ ^ 2 * |K q.1 q.2| ∂(μI.prod μI)) ≤ B * G2 := by
    rw [integral_prod_symm _ hG_int_K, ← hG2_eq, ← integral_const_mul]
    refine integral_mono_ae hG_int_K.integral_prod_right
      (((hg_cont.norm.pow 2).continuousOn.integrableOn_Icc).const_mul B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
    rw [integral_const_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hcol r' hr') (sq_nonneg _)
  have hamgm : ∀ t : ℝ, 0 < t →
      (∫ q : ℝ × ℝ, ‖f q.1‖ * ‖g q.2‖ * |K q.1 q.2| ∂(μI.prod μI)) ≤
        (t / 2) * (B * F2) + (1 / (2 * t)) * (B * G2) := by
    intro t ht
    have hpt : ∀ q : ℝ × ℝ, ‖f q.1‖ * ‖g q.2‖ * |K q.1 q.2| ≤
        (t / 2) * (‖f q.1‖ ^ 2 * |K q.1 q.2|) + (1 / (2 * t)) * (‖g q.2‖ ^ 2 * |K q.1 q.2|) := by
      intro q
      have hsq : 0 ≤ (t * ‖f q.1‖ - ‖g q.2‖) ^ 2 / (2 * t) := by positivity
      have hid : (t / 2) * ‖f q.1‖ ^ 2 + (1 / (2 * t)) * ‖g q.2‖ ^ 2 - ‖f q.1‖ * ‖g q.2‖ =
          (t * ‖f q.1‖ - ‖g q.2‖) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
      have h1 : ‖f q.1‖ * ‖g q.2‖ ≤ (t / 2) * ‖f q.1‖ ^ 2 + (1 / (2 * t)) * ‖g q.2‖ ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (K q.1 q.2))
      linarith
    calc (∫ q : ℝ × ℝ, ‖f q.1‖ * ‖g q.2‖ * |K q.1 q.2| ∂(μI.prod μI))
        ≤ ∫ q : ℝ × ℝ, ((t / 2) * (‖f q.1‖ ^ 2 * |K q.1 q.2|) +
            (1 / (2 * t)) * (‖g q.2‖ ^ 2 * |K q.1 q.2|)) ∂(μI.prod μI) :=
          integral_mono hnorm_prod_int ((hF_int_K.const_mul _).add (hG_int_K.const_mul _)) hpt
      _ = (t / 2) * (∫ q : ℝ × ℝ, ‖f q.1‖ ^ 2 * |K q.1 q.2| ∂(μI.prod μI)) +
          (1 / (2 * t)) * (∫ q : ℝ × ℝ, ‖g q.2‖ ^ 2 * |K q.1 q.2| ∂(μI.prod μI)) := by
          rw [integral_add (hF_int_K.const_mul _) (hG_int_K.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (t / 2) * (B * F2) + (1 / (2 * t)) * (B * G2) :=
          add_le_add (mul_le_mul_of_nonneg_left htermF (by positivity))
            (mul_le_mul_of_nonneg_left htermG (by positivity))
  -- Step 3: Optimize over `t > 0`
  refine hstep1.trans ?_
  by_cases hF0 : F2 = 0
  · rw [hF0, Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have h1 := hamgm ((B * G2 + 1) / ε) (by positivity)
    rw [hF0, mul_zero, mul_zero, zero_add] at h1
    have h2 : 1 / (2 * ((B * G2 + 1) / ε)) * (B * G2) ≤ ε := by
      have hpos : 0 < B * G2 + 1 := by positivity
      have heq : 1 / (2 * ((B * G2 + 1) / ε)) * (B * G2) = (ε / 2) * (B * G2 / (B * G2 + 1)) := by
        field_simp [hε.ne', hpos.ne']
      rw [heq]
      have hfrac : B * G2 / (B * G2 + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      nlinarith
    exact h1.trans h2
  · by_cases hG0 : G2 = 0
    · rw [hG0, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have h1 := hamgm (ε / (B * F2 + 1)) (by positivity)
      rw [hG0, mul_zero, mul_zero, add_zero] at h1
      have h2 : ε / (B * F2 + 1) / 2 * (B * F2) ≤ ε := by
        have hpos : 0 < B * F2 + 1 := by positivity
        have heq : ε / (B * F2 + 1) / 2 * (B * F2) = (ε / 2) * (B * F2 / (B * F2 + 1)) := by
          field_simp [hpos.ne']
        rw [heq]
        have hfrac : B * F2 / (B * F2 + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        nlinarith
      exact h1.trans h2
    · have hF_pos : 0 < F2 := lt_of_le_of_ne hF2_nn (Ne.symm hF0)
      have hG_pos : 0 < G2 := lt_of_le_of_ne hG2_nn (Ne.symm hG0)
      have h1 := hamgm (Real.sqrt G2 / Real.sqrt F2) (by positivity)
      have hEq : (Real.sqrt G2 / Real.sqrt F2 / 2) * (B * F2) +
          (1 / (2 * (Real.sqrt G2 / Real.sqrt F2))) * (B * G2) =
          B * Real.sqrt F2 * Real.sqrt G2 := by
        have hsF : Real.sqrt F2 ≠ 0 := (Real.sqrt_pos.mpr hF_pos).ne'
        have hsG : Real.sqrt G2 ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
        field_simp [hsF, hsG]
        rw [Real.sq_sqrt hF2_nn, Real.sq_sqrt hG2_nn]
        ring
      linarith

set_option maxHeartbeats 400000 in
/-- Clean product-integral form of `opAT - (u * M0 * T) * opATWeight` for continuous compactly
supported `f, g` on `[r0, r1]`. -/
lemma opAT_sub_weight_eq_prod_integral
    (aZ aKappaPrime : ℝ) (aTildeRho : Measure ℝ)
    (haZ : 0 < aZ) (hkp : kappa < aKappaPrime)
    (hsupp : aTildeRho (Set.Iio aKappaPrime) = 0)
    (hfin : Integrable (fun s => Real.exp (-s) / s) aTildeRho)
    {T : ℕ} (hT : 2 ≤ T) {u r0 r1 : ℝ} (hu0 : 0 < u) (hr0 : 1 ≤ r0) (hr01 : r0 ≤ r1)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0)
    (hg_cont : Continuous g) (hg_supp : ∀ r, r ∉ Set.Icc r0 r1 → g r = 0) :
    opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f g -
      ((u * M0 * (T : ℝ) : ℝ) : ℂ) * opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g =
      ∫ q : (ℝ × ℝ) × ℝ,
        starRingEnd ℂ (f q.1.1) * g q.1.2 *
          ((aLimitFromSpectral aZ aTildeRho (T : ℝ) (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho (T : ℝ) (q.2 + (q.1.2 - q.1.1) / 2) *
              (1 - 2 * u * M0 * trapezoidArea (T : ℝ) q.1.1 q.1.2) : ℝ) : ℂ)
        ∂(((volume.restrict (Set.Icc r0 r1)).prod (volume.restrict (Set.Icc r0 r1))).prod volume) := by
  set Tr : ℝ := (T : ℝ)
  have hTr : 2 ≤ Tr := by dsimp [Tr]; exact_mod_cast hT
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  let μI : Measure ℝ := volume.restrict (Set.Icc r0 r1)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  have hae_tilde : ∀ᵐ s ∂aTildeRho, kappa ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s hs => lt_trans (not_le.mp hs) hkp) hsupp
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hf_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hg_cont.continuousOn
  set Mf' : ℝ := max Mf 0
  set Mg' : ℝ := max Mg 0
  have hMf'_nn : 0 ≤ Mf' := le_max_right _ _
  have hMg'_nn : 0 ≤ Mg' := le_max_right _ _
  set M_wt : ℝ := 1 + 2 * u * M0 * (Tr * r1)
  have hr1_nn : 0 ≤ r1 := by linarith
  have hM_wt_pos : 0 < M_wt := by positivity
  set C_al : ℝ := (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) *
    (aZ * (Real.exp (-kappa) / kappa) + ∫ s, Real.exp (-s) / s ∂aTildeRho)
  have hC_al_nn : 0 ≤ C_al := by
    have : 0 ≤ ∫ s, Real.exp (-s) / s ∂aTildeRho :=
      integral_nonneg_of_ae (by filter_upwards [hae_tilde] with s hs
                                have := lt_of_lt_of_le hκ_pos hs; positivity)
    dsimp only [C_al]; positivity
  have hm_bessel : Measurable besselK0 := by
    have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Real.exp (-q.1 * Real.cosh q.2)) :=
      (Real.continuous_exp.comp (continuous_fst.neg.mul (Real.continuous_cosh.comp continuous_snd))).stronglyMeasurable
    exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
  have haLim_bnd : ∀ y : ℝ, 0 ≤ aLimitFromSpectral aZ aTildeRho Tr y ∧
      aLimitFromSpectral aZ aTildeRho Tr y ≤ C_al * Real.exp (-(kappa / 4) * |y|) := by
    intro y
    unfold aLimitFromSpectral
    have h1_nn : 0 ≤ (aZ / (2 * Real.pi)) * besselK0 (kappa * Real.sqrt (Tr ^ 2 + y ^ 2)) :=
      mul_nonneg (by positivity) (besselK0_pos (mul_pos hκ_pos (Real.sqrt_pos.mpr (by positivity)))).le
    have h2_nn : 0 ≤ ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (Tr ^ 2 + y ^ 2)) ∂aTildeRho :=
      integral_nonneg_of_ae (by
        filter_upwards [hae_tilde] with s hs
        exact mul_nonneg (by positivity)
          (besselK0_pos (mul_pos (lt_of_lt_of_le hκ_pos hs) (Real.sqrt_pos.mpr (by positivity)))).le)
    have hb1 := besselK0_spectral_dom hTr le_rfl y
    have h1_le : (aZ / (2 * Real.pi)) * besselK0 (kappa * Real.sqrt (Tr ^ 2 + y ^ 2)) ≤
        aZ * ((Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) * (Real.exp (-kappa) / kappa) *
          Real.exp (-(kappa / 4) * |y|)) := by
      calc _ = aZ * ((1 / (2 * Real.pi)) * besselK0 (kappa * Real.sqrt (Tr ^ 2 + y ^ 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb1 haZ.le
    have h2_int : Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (Tr ^ 2 + y ^ 2))) aTildeRho := by
      refine ((hfin.const_mul (Real.sqrt (Real.pi / (2 * kappa)) / Real.pi)).mul_const
        (Real.exp (-(kappa / 4) * |y|))).mono'
        (measurable_const.mul (hm_bessel.comp (measurable_id.mul measurable_const))).aestronglyMeasurable ?_
      filter_upwards [hae_tilde] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (besselK0_pos (mul_pos (lt_of_lt_of_le hκ_pos hs) (Real.sqrt_pos.mpr (by positivity)))).le)]
      exact besselK0_spectral_dom hTr hs y
    have h2_le : (∫ s, (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (Tr ^ 2 + y ^ 2)) ∂aTildeRho) ≤
        ((Real.sqrt (Real.pi / (2 * kappa)) / Real.pi) * (∫ s, Real.exp (-s) / s ∂aTildeRho)) *
          Real.exp (-(kappa / 4) * |y|) := by
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_mono_ae h2_int ((hfin.const_mul _).mul_const _) ?_
      filter_upwards [hae_tilde] with s hs
      exact besselK0_spectral_dom hTr hs y
    exact ⟨add_nonneg h1_nn h2_nn, by dsimp only [C_al]; linarith⟩
  have hm_aLim : Measurable (fun y : ℝ => aLimitFromSpectral aZ aTildeRho Tr y) := by
    have : SigmaFinite aTildeRho := sigmaFinite_of_exp_div_integrable (lt_trans hκ_pos hkp) hsupp hfin
    unfold aLimitFromSpectral
    refine (measurable_const.mul (hm_bessel.comp (measurable_const.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_id.pow_const 2)))))).add ?_
    have hsm : StronglyMeasurable (fun q : ℝ × ℝ => (1 / (2 * Real.pi)) * besselK0 (q.2 * Real.sqrt (Tr ^ 2 + q.1 ^ 2))) :=
      (measurable_const.mul (hm_bessel.comp (measurable_snd.mul
        (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_fst.pow_const 2)))))).stronglyMeasurable
    exact (hsm.integral_prod_right (ν := aTildeRho)).measurable
  have haLim_prod_le : ∀ r r' a : ℝ,
      aLimitFromSpectral aZ aTildeRho Tr (a - (r' - r) / 2) *
      aLimitFromSpectral aZ aTildeRho Tr (a + (r' - r) / 2) ≤
        C_al ^ 2 * Real.exp (-(kappa / 2) * |a|) := by
    intro r r' a
    have h1 := haLim_bnd (a - (r' - r) / 2)
    have h2 := haLim_bnd (a + (r' - r) / 2)
    have htri : 2 * |a| ≤ |a - (r' - r) / 2| + |a + (r' - r) / 2| := by
      have h := abs_add_le (a - (r' - r) / 2) (a + (r' - r) / 2)
      rw [show (a - (r' - r) / 2) + (a + (r' - r) / 2) = 2 * a by ring,
        abs_mul, abs_of_pos two_pos] at h; exact h
    have hexp_add : Real.exp (-(kappa / 4) * |a - (r' - r) / 2|) * Real.exp (-(kappa / 4) * |a + (r' - r) / 2|) =
        Real.exp (-(kappa / 4) * (|a - (r' - r) / 2| + |a + (r' - r) / 2|)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ ≤ (C_al * Real.exp (-(kappa / 4) * |a - (r' - r) / 2|)) *
          (C_al * Real.exp (-(kappa / 4) * |a + (r' - r) / 2|)) :=
          mul_le_mul h1.2 h2.2 h2.1 (by positivity)
      _ = C_al ^ 2 * (Real.exp (-(kappa / 4) * |a - (r' - r) / 2|) *
          Real.exp (-(kappa / 4) * |a + (r' - r) / 2|)) := by ring
      _ = C_al ^ 2 * Real.exp (-(kappa / 4) * (|a - (r' - r) / 2| + |a + (r' - r) / 2|)) := by rw [hexp_add]
      _ ≤ C_al ^ 2 * Real.exp (-(kappa / 2) * |a|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
  -- Joint integrability for any continuous bounded weight `w : ℝ → ℝ → ℝ`
  have hae_q : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μI.prod μI).prod volume), q.1.1 ∈ Set.Icc r0 r1 ∧ q.1.2 ∈ Set.Icc r0 r1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_prod_and (ae_restrict_mem measurableSet_Icc) (ae_restrict_mem measurableSet_Icc))
  have hint_wt : ∀ (w : ℝ → ℝ → ℝ), Continuous (Function.uncurry w) →
      ∀ (M : ℝ), 0 ≤ M → (∀ r ∈ Set.Icc r0 r1, ∀ r' ∈ Set.Icc r0 r1, |w r r'| ≤ M) →
      Integrable (fun q : (ℝ × ℝ) × ℝ =>
        starRingEnd ℂ (f q.1.1) * g q.1.2 *
          ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) * w q.1.1 q.1.2 : ℝ) : ℂ))
        ((μI.prod μI).prod volume) := by
    intro w hw M hM_nn hwb
    have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        starRingEnd ℂ (f q.1.1) * g q.1.2 *
          ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) * w q.1.1 q.1.2 : ℝ) : ℂ)) :=
      (((Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_fst.comp measurable_fst)).mul
        (hg_cont.measurable.comp (measurable_snd.comp measurable_fst))).mul
        (Complex.continuous_ofReal.measurable.comp
          (((hm_aLim.comp (measurable_snd.sub
              (((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)).div_const 2))).mul
            (hm_aLim.comp (measurable_snd.add
              (((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)).div_const 2)))).mul
            (hw.measurable.comp measurable_fst)))
    refine ((integrable_const (1 : ℝ)).mul_prod
      ((integrable_exp_neg_abs (by positivity : 0 < kappa / 2)).const_mul (Mf' * Mg' * C_al ^ 2 * M))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [hae_q] with q hq
    rw [one_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg (haLim_bnd _).1, abs_of_nonneg (haLim_bnd _).1]
    have hf_le : ‖f q.1.1‖ ≤ Mf' := (hMf q.1.1 hq.1).trans (le_max_left _ 0)
    have hg_le : ‖g q.1.2‖ ≤ Mg' := (hMg q.1.2 hq.2).trans (le_max_left _ 0)
    have hfg := mul_le_mul hf_le hg_le (norm_nonneg _) hMf'_nn
    have hker := mul_le_mul (haLim_prod_le q.1.1 q.1.2 q.2) (hwb q.1.1 hq.1 q.1.2 hq.2)
      (abs_nonneg _) (by positivity)
    have hall := mul_le_mul hfg hker (mul_nonneg (mul_nonneg (haLim_bnd _).1 (haLim_bnd _).1) (abs_nonneg _))
      (mul_nonneg hMf'_nn hMg'_nn)
    linarith
  -- Apply `hint_wt` to `w1 = 1` and `w2 = u * M0 * Tr * (r + r')`
  have h1_int : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      starRingEnd ℂ (f q.1.1) * g q.1.2 *
        ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
          aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) * (1 : ℝ) : ℝ) : ℂ))
      ((μI.prod μI).prod volume) :=
    hint_wt (fun _ _ => (1 : ℝ)) continuous_const 1 zero_le_one fun _ _ _ _ => by norm_num
  have h2_int : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      starRingEnd ℂ (f q.1.1) * g q.1.2 *
        ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
          aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) *
            (u * M0 * Tr * (q.1.1 + q.1.2)) : ℝ) : ℂ))
      ((μI.prod μI).prod volume) := by
    refine hint_wt (fun r r' => u * M0 * Tr * (r + r'))
      (continuous_const.mul (continuous_fst.add continuous_snd))
      (u * M0 * Tr * (2 * r1)) (by positivity) fun r hr r' hr' => ?_
    have hrr_nn : 0 ≤ r + r' := by linarith [hr.1, hr'.1]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2, hr'.2]) (by positivity)
  have hop1 := opAT_eq_kernel_integral aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hT hr01
    hf_cont hf_supp hg_cont hg_supp
  have hop2 := opATWeight_eq_kernel_integral aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hT hr01
    hf_cont hf_supp hg_cont hg_supp
  have hlhs1 : opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f g =
      ∫ q : (ℝ × ℝ) × ℝ,
        starRingEnd ℂ (f q.1.1) * g q.1.2 *
          ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) * (1 : ℝ) : ℝ) : ℂ)
        ∂((μI.prod μI).prod volume) := by
    rw [hop1, integral_prod _ h1_int, integral_prod _ h1_int.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
    dsimp only
    rw [ofReal_integral_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only [Tr]; rw [mul_one]
  have hlhs2 : ((u * M0 * Tr : ℝ) : ℂ) * opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g =
      ∫ q : (ℝ × ℝ) × ℝ,
        starRingEnd ℂ (f q.1.1) * g q.1.2 *
          ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) *
              (u * M0 * Tr * (q.1.1 + q.1.2)) : ℝ) : ℂ)
        ∂((μI.prod μI).prod volume) := by
    rw [hop2, integral_prod _ h2_int, integral_prod _ h2_int.integral_prod_left, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
    dsimp only
    rw [ofReal_integral_eq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    push_cast; ring
  rw [hlhs1, hlhs2, ← integral_sub h1_int h2_int]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  unfold trapezoidArea; push_cast; ring

end IsingWeakFieldParticles
