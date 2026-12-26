-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import IsingWeakFieldParticles.Proofs.Sec2Stieltjes
public import IsingWeakFieldParticles.Proofs.Sec3Bridges
public import IsingWeakFieldParticles.Proofs.Sec2Diagonal
public import IsingWeakFieldParticles.Proofs.Sec2Factors
import all IsingWeakFieldParticles.Proofs.Sec2Factors

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Section 2: The Ordered Phase Without a Field

Proves Lemma 2.3 (`zero:diag`), Lemma 2.4 (`zero:scale`), Lemma 2.5 (`zero:twowalls`),
Proposition 2.1 (`zero:pair`), and Proposition 2.2 (`zero:jump`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles

/-! ### Lemma 2.4 (`κ_R → 4` and two-wall integral comparison) -/

private lemma tendsto_kappaR : Tendsto kappaR atTop (𝓝 kappa) := by
  let f : ℝ → ℝ := fun x => Real.log (Real.sinh (2 * betaC + 2 * x))
  have hf0 : f 0 = 0 := by dsimp [f]; simp [sinh_two_betaC]
  have hf_deriv : HasDerivAt f (2 * Real.sqrt 2) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * betaC + 2 * x) 2 0 := by
      have := (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      simpa using this.const_add (2 * betaC)
    have h2 : HasDerivAt (fun x : ℝ => Real.sinh (2 * betaC + 2 * x)) (Real.cosh (2 * betaC) * 2) 0 := by
      have := h1.sinh
      simpa using this
    have h3 := h2.log (by simp [sinh_two_betaC] : Real.sinh (2 * betaC + 2 * 0) ≠ 0)
    have hval : Real.cosh (2 * betaC) * 2 / Real.sinh (2 * betaC + 2 * 0) = 2 * Real.sqrt 2 := by
      simp [sinh_two_betaC, cosh_two_betaC]; ring
    rwa [hval] at h3
  have hslope : Tendsto (fun x : ℝ => (f x - f 0) / x) (𝓝[≠] 0) (𝓝 (2 * Real.sqrt 2)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hf_deriv
    refine h.congr (fun x => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hinv_tend : Tendsto (fun R : ℕ => (1 : ℝ) / (R : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, eventually_atTop.mpr ⟨1, fun R hR => ?_⟩⟩
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    exact ne_of_gt (by positivity)
  have hcomp := hslope.comp hinv_tend
  have hmul : Tendsto (fun R : ℕ => Real.sqrt 2 * ((f (1 / (R : ℝ)) - f 0) / (1 / (R : ℝ))))
      atTop (𝓝 (Real.sqrt 2 * (2 * Real.sqrt 2))) := hcomp.const_mul (Real.sqrt 2)
  have hlim_val : Real.sqrt 2 * (2 * Real.sqrt 2) = kappa := by
    unfold kappa
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith
  rw [hlim_val] at hmul
  refine hmul.congr' (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  unfold kappaR aScale kLat betaScale
  rw [hf0, sub_zero]
  dsimp [f]
  have h2b : 2 * (betaC + 1 / (R : ℝ)) = 2 * betaC + 2 * (1 / (R : ℝ)) := by ring
  rw [h2b]
  have hlog_eq : Real.log (1 / (Real.sinh (2 * betaC + 2 * (1 / (R : ℝ))))⁻¹ ^ 2) =
      2 * Real.log (Real.sinh (2 * betaC + 2 * (1 / (R : ℝ)))) := by
    rw [one_div, inv_pow, inv_inv, Real.log_pow]
    push_cast; ring
  rw [hlog_eq]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs2, hRne]
  rw [hsq2]

private lemma twoWallE_integrable {κv r : ℝ} (hκ : 0 < κv) (hr : 0 < r) :
    Integrable (fun p : ℝ × ℝ =>
      ((Real.sinh p.1 ^ 2 + Real.sinh p.2 ^ 2) / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
        Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have h1d : IntegrableOn (fun θ : ℝ => Real.exp (-(κv * r) * Real.cosh θ)) (Set.Ioi (0 : ℝ)) volume :=
    besselK0_integrable (mul_pos hκ hr)
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    h1d.mul_prod h1d
  refine Integrable.mono' hprod ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_; fun_prop
  · refine ae_of_all _ (fun p => ?_)
    have hden_pos : 0 < Real.cosh p.1 + Real.cosh p.2 := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
    have hfrac_nn : 0 ≤ (Real.sinh p.1 ^ 2 + Real.sinh p.2 ^ 2) / (Real.cosh p.1 + Real.cosh p.2) ^ 2 := by
      positivity
    have hfrac_le1 : (Real.sinh p.1 ^ 2 + Real.sinh p.2 ^ 2) / (Real.cosh p.1 + Real.cosh p.2) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hden_pos)]
      have h1 : Real.sinh p.1 ^ 2 ≤ Real.cosh p.1 ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq p.1]
      have h2 : Real.sinh p.2 ^ 2 ≤ Real.cosh p.2 ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq p.2]
      have h3 : 0 ≤ Real.cosh p.1 * Real.cosh p.2 := mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg hfrac_nn (Real.exp_pos _).le)]
    have hexp_eq : Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2)) =
        Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    calc ((Real.sinh p.1 ^ 2 + Real.sinh p.2 ^ 2) / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
          (Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2))
        ≤ 1 * (Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2)) :=
          mul_le_mul_of_nonneg_right hfrac_le1 (by positivity)
      _ = _ := one_mul _

private lemma twoWallE_eq_asym {κv r : ℝ} (hκ : 0 < κv) (hr : 0 < r) :
    twoWallE κv r =
      (1 / Real.pi ^ 2) *
        ∫ θ₁ in Set.Ioi (0 : ℝ), ∫ θ₂ in Set.Ioi (0 : ℝ),
          (Real.sinh θ₁ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
            Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint_prod := twoWallE_integrable hκ hr
  have hint1 : Integrable (fun p : ℝ × ℝ =>
      (Real.sinh p.1 ^ 2 / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
        Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2))) (μ.prod μ) := by
    refine Integrable.mono' hint_prod ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_; fun_prop
    · refine ae_of_all _ (fun p => ?_)
      have hden : 0 < (Real.cosh p.1 + Real.cosh p.2) ^ 2 := sq_pos_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (Real.sinh p.2)]) hden.le
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      (Real.sinh p.2 ^ 2 / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
        Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2))) (μ.prod μ) := by
    refine Integrable.mono' hint_prod ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_; fun_prop
    · refine ae_of_all _ (fun p => ?_)
      have hden : 0 < (Real.cosh p.1 + Real.cosh p.2) ^ 2 := sq_pos_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (Real.sinh p.1)]) hden.le
  have hswap : (∫ θ₁, (∫ θ₂,
      (Real.sinh θ₂ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
        Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) ∂μ) ∂μ) =
      ∫ θ₁, (∫ θ₂,
      (Real.sinh θ₁ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
        Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) ∂μ) ∂μ := by
    rw [integral_integral_swap hint2]
    congr 1; ext θ₁; congr 1; ext θ₂; ring_nf
  have hsum : (∫ θ₁, (∫ θ₂,
      ((Real.sinh θ₁ ^ 2 + Real.sinh θ₂ ^ 2) / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
        Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) ∂μ) ∂μ) =
      (∫ θ₁, (∫ θ₂,
        (Real.sinh θ₁ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
          Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) ∂μ) ∂μ) +
      (∫ θ₁, (∫ θ₂,
        (Real.sinh θ₂ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
          Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) ∂μ) ∂μ) := by
    rw [← integral_prod _ hint_prod, ← integral_prod _ hint1, ← integral_prod _ hint2,
        ← integral_add hint1 hint2]
    congr 1; ext p; ring
  unfold twoWallE
  rw [hsum, hswap]
  ring

private lemma integral_Ioo_kLat_comp_cosh {R : ℕ} (hR : 1 ≤ R) (F : ℝ → ℝ) :
    ∫ z in Set.Ioo (0 : ℝ) (kLat R), F z =
      ∫ θ in Set.Ioi (0 : ℝ),
        (aScale R * kappaR R * Real.sinh θ * Real.exp (-aScale R * kappaR R * Real.cosh θ)) *
          F (Real.exp (-aScale R * kappaR R * Real.cosh θ)) := by
  have ha := aScale_pos hR
  have hκ := kappaR_pos hR
  set c : ℝ := aScale R * kappaR R
  have hc : 0 < c := mul_pos ha hκ
  let φ : ℝ → ℝ := fun θ => Real.exp (-c * Real.cosh θ)
  let φ' : ℝ → ℝ := fun θ => -c * Real.sinh θ * Real.exp (-c * Real.cosh θ)
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (kLat R) := by
    ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hcosh : 1 < Real.cosh θ := one_lt_cosh_of_pos hθ
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← exp_neg_aScale_kappaR hR]
      exact Real.exp_lt_exp.mpr (by dsimp [c]; nlinarith)
    · rintro ⟨hz0, hzk⟩
      set y : ℝ := -Real.log z / c
      have hy_gt1 : 1 < y := by
        dsimp [y]
        rw [one_lt_div hc]
        have h1 : Real.log z < Real.log (kLat R) := Real.log_lt_log hz0 hzk
        rw [← exp_neg_aScale_kappaR hR, Real.log_exp] at h1
        dsimp [c]; linarith
      set θ : ℝ := Real.log (y + Real.sqrt (y ^ 2 - 1))
      have harg_gt1 : 1 < y + Real.sqrt (y ^ 2 - 1) := by
        have hsq : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
        linarith
      have hθ_pos : 0 < θ := Real.log_pos harg_gt1
      refine ⟨θ, hθ_pos, ?_⟩
      have hcosh_eq : Real.cosh θ = y := by
        rw [Real.cosh_eq]
        have hexp : Real.exp θ = y + Real.sqrt (y ^ 2 - 1) := Real.exp_log (by linarith)
        have hexp_neg : Real.exp (-θ) = y - Real.sqrt (y ^ 2 - 1) := by
          rw [Real.exp_neg, hexp]
          have hprod : (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by
            have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
            nlinarith
          have hne : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := by linarith
          field_simp [hne]; linarith
        rw [hexp, hexp_neg]; ring
      dsimp [φ]
      rw [hcosh_eq]
      dsimp [y]
      rw [show -c * (-Real.log z / c) = Real.log z by field_simp [hc.ne']]
      exact Real.exp_log hz0
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    dsimp [φ] at hEq
    have h1 : -c * Real.cosh θ₁ = -c * Real.cosh θ₂ := Real.exp_injective hEq
    have h2 : Real.cosh θ₁ = Real.cosh θ₂ := mul_left_cancel₀ (neg_ne_zero.mpr hc.ne') h1
    exact cosh_strictMonoOn_Ici.injOn hθ₁.le hθ₂.le h2
  have hderiv : ∀ θ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' θ) (Set.Ioi (0 : ℝ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => -c * Real.cosh t) (-c * Real.sinh θ) θ := by
      simpa using (Real.hasDerivAt_cosh θ).const_mul (-c)
    have h2 : HasDerivAt φ (Real.exp (-c * Real.cosh θ) * (-c * Real.sinh θ)) θ := h1.exp
    exact (by simpa [φ', mul_comm, mul_assoc, mul_left_comm] using h2 : HasDerivAt φ (φ' θ) θ).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F]
  refine setIntegral_congr_fun measurableSet_Ioi (fun θ hθ => ?_)
  have hsinh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hneg : φ' θ ≤ 0 := by
    dsimp [φ']
    have := mul_pos hc hsinh
    have := Real.exp_pos (-c * Real.cosh θ)
    nlinarith
  rw [smul_eq_mul, abs_of_nonpos hneg]
  dsimp [φ', φ, c]
  ring

private lemma e1Diag_cosh_integrand_le {R N : ℕ} (hR : 1 ≤ R) (_hN : 1 ≤ N)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let c := aScale R * kappaR R
    let z₁ := Real.exp (-c * Real.cosh θ₁)
    let z₂ := Real.exp (-c * Real.cosh θ₂)
    0 ≤ (c * Real.sinh θ₁ * z₁) * (c * Real.sinh θ₂ * z₂) *
          Real.sqrt (qLat R z₁ / qLat R z₂) * ((z₁ * z₂) ^ N / (1 - z₁ * z₂) ^ 2) ∧
    (c * Real.sinh θ₁ * z₁) * (c * Real.sinh θ₂ * z₂) *
          Real.sqrt (qLat R z₁ / qLat R z₂) * ((z₁ * z₂) ^ N / (1 - z₁ * z₂) ^ 2) ≤
      (Real.sinh θ₁ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
        Real.exp (-kappaR R * (((N : ℝ) - 1 / 2) * aScale R) * (Real.cosh θ₁ + Real.cosh θ₂)) := by
  intro c z₁ z₂
  have ha := aScale_pos hR
  have hκ := kappaR_pos hR
  have hc : 0 < c := mul_pos ha hκ
  have hsh1 : 0 < Real.sinh θ₁ := Real.sinh_pos_iff.mpr hθ₁
  have hsh2 : 0 < Real.sinh θ₂ := Real.sinh_pos_iff.mpr hθ₂
  have hch1 : 1 < Real.cosh θ₁ := one_lt_cosh_of_pos hθ₁
  have hch2 : 1 < Real.cosh θ₂ := one_lt_cosh_of_pos hθ₂
  have hz1_pos : 0 < z₁ := Real.exp_pos _
  have hz2_pos : 0 < z₂ := Real.exp_pos _
  have hz1_lt : z₁ < kLat R := by
    rw [← exp_neg_aScale_kappaR hR]; exact Real.exp_lt_exp.mpr (by dsimp [c]; nlinarith)
  have hz2_lt : z₂ < kLat R := by
    rw [← exp_neg_aScale_kappaR hR]; exact Real.exp_lt_exp.mpr (by dsimp [c]; nlinarith)
  have hq1_pos : 0 < qLat R z₁ := qLat_pos hR hz1_pos hz1_lt
  have hq2_pos : 0 < qLat R z₂ := qLat_pos hR hz2_pos hz2_lt
  refine ⟨by positivity, ?_⟩
  have h1sub_le : ∀ w : ℝ, 0 ≤ w → 1 - Real.exp (-w) ≤ w := fun w _ => by
    linarith [Real.add_one_le_exp (-w)]
  have h1sub_ge : ∀ w : ℝ, 0 ≤ w → w * Real.exp (-w) ≤ 1 - Real.exp (-w) := fun w _ => by
    have h := Real.add_one_le_exp w
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-w)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hexp_sub_le : ∀ w : ℝ, 0 ≤ w → Real.exp w - 1 ≤ w * Real.exp w := fun w _ => by
    have h := Real.add_one_le_exp (-w)
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos w).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hexp_sub_ge : ∀ w : ℝ, 0 ≤ w → w ≤ Real.exp w - 1 := fun w _ => by
    linarith [Real.add_one_le_exp w]
  have hq1_le : qLat R z₁ ≤ c ^ 2 * Real.sinh θ₁ ^ 2 * Real.exp (c * (Real.cosh θ₁ - 1)) := by
    unfold qLat
    have hkz : kLat R * z₁ = Real.exp (-(c * (Real.cosh θ₁ + 1))) := by
      rw [← exp_neg_aScale_kappaR hR]; dsimp [z₁, c]; rw [← Real.exp_add]; congr 1; ring
    have hkd : kLat R / z₁ = Real.exp (c * (Real.cosh θ₁ - 1)) := by
      rw [← exp_neg_aScale_kappaR hR]; dsimp [z₁, c]; rw [← Real.exp_sub]; congr 1; ring
    rw [hkz, hkd]
    have hw1 : 0 ≤ c * (Real.cosh θ₁ + 1) := by nlinarith
    have hw2 : 0 ≤ c * (Real.cosh θ₁ - 1) := by nlinarith
    have h1 := h1sub_le _ hw1
    have h2 := hexp_sub_le _ hw2
    have hsh_sq : (Real.cosh θ₁ + 1) * (Real.cosh θ₁ - 1) = Real.sinh θ₁ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ₁]
    calc (1 - Real.exp (-(c * (Real.cosh θ₁ + 1)))) * (Real.exp (c * (Real.cosh θ₁ - 1)) - 1)
        ≤ (c * (Real.cosh θ₁ + 1)) * (c * (Real.cosh θ₁ - 1) * Real.exp (c * (Real.cosh θ₁ - 1))) :=
          mul_le_mul h1 h2 (by linarith [Real.one_le_exp hw2]) hw1
      _ = c ^ 2 * ((Real.cosh θ₁ + 1) * (Real.cosh θ₁ - 1)) * Real.exp (c * (Real.cosh θ₁ - 1)) := by ring
      _ = c ^ 2 * Real.sinh θ₁ ^ 2 * Real.exp (c * (Real.cosh θ₁ - 1)) := by rw [hsh_sq]
  have hq2_ge : c ^ 2 * Real.sinh θ₂ ^ 2 * Real.exp (-(c * (Real.cosh θ₂ + 1))) ≤ qLat R z₂ := by
    unfold qLat
    have hkz : kLat R * z₂ = Real.exp (-(c * (Real.cosh θ₂ + 1))) := by
      rw [← exp_neg_aScale_kappaR hR]; dsimp [z₂, c]; rw [← Real.exp_add]; congr 1; ring
    have hkd : kLat R / z₂ = Real.exp (c * (Real.cosh θ₂ - 1)) := by
      rw [← exp_neg_aScale_kappaR hR]; dsimp [z₂, c]; rw [← Real.exp_sub]; congr 1; ring
    rw [hkz, hkd]
    have hw1 : 0 ≤ c * (Real.cosh θ₂ + 1) := by nlinarith
    have hw2 : 0 ≤ c * (Real.cosh θ₂ - 1) := by nlinarith
    have h1 := h1sub_ge _ hw1
    have h2 := hexp_sub_ge _ hw2
    have hsh_sq : (Real.cosh θ₂ + 1) * (Real.cosh θ₂ - 1) = Real.sinh θ₂ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ₂]
    calc c ^ 2 * Real.sinh θ₂ ^ 2 * Real.exp (-(c * (Real.cosh θ₂ + 1)))
        = (c * (Real.cosh θ₂ + 1) * Real.exp (-(c * (Real.cosh θ₂ + 1)))) * (c * (Real.cosh θ₂ - 1)) := by
          rw [← hsh_sq]; ring
      _ ≤ (1 - Real.exp (-(c * (Real.cosh θ₂ + 1)))) * (Real.exp (c * (Real.cosh θ₂ - 1)) - 1) :=
          mul_le_mul h1 h2 hw2 (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(c * (Real.cosh θ₂ + 1)) ≤ 0)])
  have hratio : Real.sqrt (qLat R z₁ / qLat R z₂) ≤
      (Real.sinh θ₁ / Real.sinh θ₂) * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2) := by
    have hdiv_le : qLat R z₁ / qLat R z₂ ≤
        (Real.sinh θ₁ / Real.sinh θ₂) ^ 2 * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂)) := by
      have hpos2 : 0 < c ^ 2 * Real.sinh θ₂ ^ 2 * Real.exp (-(c * (Real.cosh θ₂ + 1))) := by positivity
      calc qLat R z₁ / qLat R z₂
          ≤ (c ^ 2 * Real.sinh θ₁ ^ 2 * Real.exp (c * (Real.cosh θ₁ - 1))) /
              (c ^ 2 * Real.sinh θ₂ ^ 2 * Real.exp (-(c * (Real.cosh θ₂ + 1)))) :=
            div_le_div₀ (by positivity) hq1_le hpos2 hq2_ge
        _ = (Real.sinh θ₁ / Real.sinh θ₂) ^ 2 *
              (Real.exp (c * (Real.cosh θ₁ - 1)) / Real.exp (-(c * (Real.cosh θ₂ + 1)))) := by
            have hcne : c ≠ 0 := hc.ne'; field_simp [hcne, hsh2.ne']
        _ = (Real.sinh θ₁ / Real.sinh θ₂) ^ 2 * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂)) := by
            rw [← Real.exp_sub]; congr 2; ring
    calc Real.sqrt (qLat R z₁ / qLat R z₂)
        ≤ Real.sqrt ((Real.sinh θ₁ / Real.sinh θ₂) ^ 2 * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂))) :=
          Real.sqrt_le_sqrt hdiv_le
      _ = Real.sqrt ((Real.sinh θ₁ / Real.sinh θ₂) ^ 2) *
            Real.sqrt (Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂))) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (Real.sinh θ₁ / Real.sinh θ₂) * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2) := by
          rw [Real.sqrt_sq (by positivity)]
          have hsq_exp : Real.sqrt (Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂))) =
              Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2) := by
            conv_lhs => rw [show c * (Real.cosh θ₁ + Real.cosh θ₂) =
              (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2) + (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2) by ring]
            rw [Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
          rw [hsq_exp]
  have hsinh_ge : ∀ w : ℝ, 0 ≤ w → w ≤ Real.sinh w := by
    intro w hw
    have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (by fun_prop : Continuous fun t : ℝ => Real.sinh t - t).continuousOn
        (by fun_prop : Differentiable ℝ fun t : ℝ => Real.sinh t - t).differentiableOn
        (fun x _ => by
          have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
            (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          rw [hd.deriv]; linarith [Real.one_le_cosh x])
    have := hmono (Set.mem_Ici.mpr le_rfl) hw hw
    simp only [Real.sinh_zero, sub_self] at this
    linarith
  set w : ℝ := c * (Real.cosh θ₁ + Real.cosh θ₂) / 2
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hzz_eq : z₁ * z₂ = Real.exp (-2 * w) := by
    dsimp [z₁, z₂, w]; rw [← Real.exp_add]; congr 1; ring
  have hden_eq : (1 - z₁ * z₂) ^ 2 = 4 * Real.sinh w ^ 2 * (z₁ * z₂) := by
    rw [hzz_eq, Real.sinh_eq]
    have h1 : (Real.exp w - Real.exp (-w)) ^ 2 * Real.exp (-2 * w) =
        (1 - Real.exp (-2 * w)) ^ 2 := by
      have hexp2 : Real.exp (-2 * w) = Real.exp (-w) * Real.exp (-w) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul1 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (Real.exp w - Real.exp (-w)) ^ 2 * Real.exp (-2 * w)
          = ((Real.exp w - Real.exp (-w)) * Real.exp (-w)) ^ 2 := by rw [hexp2]; ring
        _ = (Real.exp w * Real.exp (-w) - Real.exp (-w) * Real.exp (-w)) ^ 2 := by ring
        _ = (1 - Real.exp (-2 * w)) ^ 2 := by rw [hmul1, ← hexp2]
    linarith
  have hden_ge : c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2 * (z₁ * z₂) ≤ (1 - z₁ * z₂) ^ 2 := by
    rw [hden_eq]
    have h1 : w ^ 2 ≤ Real.sinh w ^ 2 := pow_le_pow_left₀ hw_pos.le (hsinh_ge w hw_pos.le) 2
    have h2 : 4 * w ^ 2 = c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2 := by dsimp [w]; ring
    nlinarith [mul_pos hz1_pos hz2_pos]
  have hzz_div_le : (z₁ * z₂) / (1 - z₁ * z₂) ^ 2 ≤ 1 / (c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) := by
    have hpos_l : 0 < c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2 * (z₁ * z₂) := by positivity
    have hinv := inv_anti₀ hpos_l hden_ge
    have hmul := mul_le_mul_of_nonneg_left hinv (mul_pos hz1_pos hz2_pos).le
    have hne : z₁ * z₂ ≠ 0 := (mul_pos hz1_pos hz2_pos).ne'
    have h1 : (z₁ * z₂) * (c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2 * (z₁ * z₂))⁻¹ =
        1 / (c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) := by field_simp [hne]
    rw [← div_eq_mul_inv] at hmul
    linarith
  have hpow_exp : (z₁ * z₂) ^ N * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2) =
      Real.exp (-kappaR R * (((N : ℝ) - 1 / 2) * aScale R) * (Real.cosh θ₁ + Real.cosh θ₂)) := by
    rw [hzz_eq, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; dsimp [w, c]; ring
  have hstep1 :
      (c * Real.sinh θ₁ * z₁) * (c * Real.sinh θ₂ * z₂) *
        Real.sqrt (qLat R z₁ / qLat R z₂) * ((z₁ * z₂) ^ N / (1 - z₁ * z₂) ^ 2) =
      c ^ 2 * Real.sinh θ₁ * Real.sinh θ₂ * Real.sqrt (qLat R z₁ / qLat R z₂) *
        ((z₁ * z₂) / (1 - z₁ * z₂) ^ 2) * (z₁ * z₂) ^ N := by ring
  rw [hstep1]
  have hstep2 :
      c ^ 2 * Real.sinh θ₁ * Real.sinh θ₂ * Real.sqrt (qLat R z₁ / qLat R z₂) *
        ((z₁ * z₂) / (1 - z₁ * z₂) ^ 2) ≤
      c ^ 2 * Real.sinh θ₁ * Real.sinh θ₂ *
        ((Real.sinh θ₁ / Real.sinh θ₂) * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2)) *
        (1 / (c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2)) := by
    have hA : c ^ 2 * Real.sinh θ₁ * Real.sinh θ₂ * Real.sqrt (qLat R z₁ / qLat R z₂) ≤
        c ^ 2 * Real.sinh θ₁ * Real.sinh θ₂ *
          ((Real.sinh θ₁ / Real.sinh θ₂) * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    exact mul_le_mul hA hzz_div_le (by positivity) (by positivity)
  have hstep3 := mul_le_mul_of_nonneg_right hstep2 (pow_nonneg (mul_pos hz1_pos hz2_pos).le N)
  have hsimpl :
      c ^ 2 * Real.sinh θ₁ * Real.sinh θ₂ *
        ((Real.sinh θ₁ / Real.sinh θ₂) * Real.exp (c * (Real.cosh θ₁ + Real.cosh θ₂) / 2)) *
        (1 / (c ^ 2 * (Real.cosh θ₁ + Real.cosh θ₂) ^ 2)) * (z₁ * z₂) ^ N =
      (Real.sinh θ₁ ^ 2 / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
        Real.exp (-kappaR R * (((N : ℝ) - 1 / 2) * aScale R) * (Real.cosh θ₁ + Real.cosh θ₂)) := by
    rw [← hpow_exp]
    have hcne : c ≠ 0 := hc.ne'
    have hchne : Real.cosh θ₁ + Real.cosh θ₂ ≠ 0 := (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
    field_simp [hcne, hsh2.ne', hchne]
  linarith

private lemma e1Diag_eq_cosh_double_integral {R N : ℕ} (hR : 1 ≤ R) :
    e1Diag R N =
      (1 / Real.pi ^ 2) *
        ∫ θ₁ in Set.Ioi (0 : ℝ), ∫ θ₂ in Set.Ioi (0 : ℝ),
          let c := aScale R * kappaR R
          let z₁ := Real.exp (-c * Real.cosh θ₁)
          let z₂ := Real.exp (-c * Real.cosh θ₂)
          (c * Real.sinh θ₁ * z₁) * (c * Real.sinh θ₂ * z₂) *
            Real.sqrt (qLat R z₁ / qLat R z₂) * ((z₁ * z₂) ^ N / (1 - z₁ * z₂) ^ 2) := by
  unfold e1Diag
  congr 1
  rw [integral_Ioo_kLat_comp_cosh hR]
  refine setIntegral_congr_fun measurableSet_Ioi (fun θ₁ _ => ?_)
  rw [integral_Ioo_kLat_comp_cosh hR, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun θ₂ _ => ?_)
  ring

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun w : ℝ => (1 - Real.exp (-w)) / w) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun w : ℝ => 1 - Real.exp (-w)) 1 0 := by
    have h1 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1
    norm_num
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine h.congr (fun w => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_exp_sub_one_div :
    Tendsto (fun w : ℝ => (Real.exp w - 1) / w) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun w : ℝ => Real.exp w - 1) 1 0 := by
    convert (Real.hasDerivAt_exp 0).sub (hasDerivAt_const (0 : ℝ) (1 : ℝ)) using 1
    norm_num
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine h.congr (fun w => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_sinh_div :
    Tendsto (fun w : ℝ => Real.sinh w / w) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  have h := hasDerivAt_iff_tendsto_slope_zero.mp hd
  refine h.congr (fun w => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

/-- **Lemma 2.4 (`zero:scale`):** `κ_R → 4`, `e_1(N) ≤ E(κ_R, (N - 1/2) a_R)` for `N ≥ 1`,
and `e_1(N_R) → E(4, r)` as `R → ∞` with `N_R a_R → r > 0`. -/
theorem lem_2_4 :
    Tendsto kappaR atTop (𝓝 kappa) ∧
    (∀ R N : ℕ, 1 ≤ R → 1 ≤ N →
      e1Diag R N ≤ twoWallE (kappaR R) (((N : ℝ) - 1 / 2) * aScale R)) ∧
    (∀ (r : ℝ), 0 < r → ∀ (NR : ℕ → ℕ),
      Tendsto (fun R : ℕ => (NR R : ℝ) * aScale R) atTop (𝓝 r) →
      Tendsto (fun R : ℕ => e1Diag R (NR R)) atTop (𝓝 (twoWallE kappa r))) := by
  refine ⟨tendsto_kappaR, ?_, ?_⟩
  · intro R N hR hN
    have ha := aScale_pos hR
    have hκ := kappaR_pos hR
    have hNr : 0 < ((N : ℝ) - 1 / 2) * aScale R := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    rw [e1Diag_eq_cosh_double_integral hR, twoWallE_eq_asym hκ hNr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let F : ℝ × ℝ → ℝ := fun p =>
      let c := aScale R * kappaR R
      let z₁ := Real.exp (-c * Real.cosh p.1)
      let z₂ := Real.exp (-c * Real.cosh p.2)
      (c * Real.sinh p.1 * z₁) * (c * Real.sinh p.2 * z₂) *
        Real.sqrt (qLat R z₁ / qLat R z₂) * ((z₁ * z₂) ^ N / (1 - z₁ * z₂) ^ 2)
    let G : ℝ × ℝ → ℝ := fun p =>
      (Real.sinh p.1 ^ 2 / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
        Real.exp (-kappaR R * (((N : ℝ) - 1 / 2) * aScale R) * (Real.cosh p.1 + Real.cosh p.2))
    have hG_int : Integrable G (μ.prod μ) := by
      refine Integrable.mono' (twoWallE_integrable hκ hNr) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_; dsimp [G]; fun_prop
      · refine ae_of_all _ (fun p => ?_)
        have hden : 0 < (Real.cosh p.1 + Real.cosh p.2) ^ 2 :=
          sq_pos_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
        rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (Real.sinh p.2)]) hden.le
    have hF_le : ∀ᵐ p ∂(μ.prod μ), 0 ≤ F p ∧ F p ≤ G p := by
      filter_upwards [ae_prod_Ioi] with p hp
      exact e1Diag_cosh_integrand_le hR hN hp.1 hp.2
    have hF_int : Integrable F (μ.prod μ) := by
      refine Integrable.mono' hG_int ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_; dsimp [F]; unfold qLat; fun_prop
      · filter_upwards [hF_le] with p hp
        rw [Real.norm_of_nonneg hp.1]; exact hp.2
    rw [← integral_prod F hF_int, ← integral_prod G hG_int]
    exact integral_mono_ae hF_int hG_int (hF_le.mono fun _ h => h.2)
  · intro r hr NR hNR
    have hκ_pos : 0 < kappa := by unfold kappa; norm_num
    rw [twoWallE_eq_asym hκ_pos hr]
    set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let F : ℕ → ℝ × ℝ → ℝ := fun R p =>
      let c := aScale R * kappaR R
      let z₁ := Real.exp (-c * Real.cosh p.1)
      let z₂ := Real.exp (-c * Real.cosh p.2)
      (c * Real.sinh p.1 * z₁) * (c * Real.sinh p.2 * z₂) *
        Real.sqrt (qLat R z₁ / qLat R z₂) * ((z₁ * z₂) ^ (NR R) / (1 - z₁ * z₂) ^ 2)
    let G : ℝ × ℝ → ℝ := fun p =>
      (Real.sinh p.1 ^ 2 / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
        Real.exp (-kappa * r * (Real.cosh p.1 + Real.cosh p.2))
    let bound : ℝ × ℝ → ℝ := fun p =>
      (Real.sinh p.1 ^ 2 / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
        Real.exp (-r * (Real.cosh p.1 + Real.cosh p.2))
    have haScale_tend : Tendsto aScale atTop (𝓝 0) := by
      unfold aScale
      simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.sqrt 2)).congr
        (fun R => by ring)
    have hc_tend : Tendsto (fun R : ℕ => aScale R * kappaR R) atTop (𝓝 0) := by
      simpa using haScale_tend.mul tendsto_kappaR
    have hNR_ge1 : ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ 1 ≤ NR R ∧ 2 ≤ kappaR R ∧
        r / 2 ≤ ((NR R : ℝ) - 1 / 2) * aScale R := by
      have h1 : ∀ᶠ R : ℕ in atTop, 2 ≤ kappaR R :=
        tendsto_kappaR.eventually (Ici_mem_nhds (by unfold kappa; norm_num))
      have h2 : ∀ᶠ R : ℕ in atTop, r / 2 ≤ ((NR R : ℝ) - 1 / 2) * aScale R := by
        have hsub : Tendsto (fun R : ℕ => ((NR R : ℝ) - 1 / 2) * aScale R) atTop (𝓝 r) := by
          have h0 : Tendsto (fun R : ℕ => (NR R : ℝ) * aScale R - (1 / 2 : ℝ) * aScale R)
              atTop (𝓝 (r - (1 / 2 : ℝ) * 0)) := hNR.sub (haScale_tend.const_mul (1 / 2 : ℝ))
          rw [mul_zero, sub_zero] at h0
          exact h0.congr (fun R => by ring)
        exact hsub.eventually (Ici_mem_nhds (by linarith))
      have h3 : ∀ᶠ R : ℕ in atTop, 1 ≤ R := eventually_atTop.mpr ⟨1, fun _ h => h⟩
      filter_upwards [h1, h2, h3] with R hκ2 hr2 hR1
      have hNR1 : 1 ≤ NR R := by
        by_contra h0
        have hNR0 : NR R = 0 := by omega
        rw [hNR0] at hr2
        have ha := aScale_pos hR1
        nlinarith
      exact ⟨hR1, hNR1, hκ2, hr2⟩
    have hbound_int : Integrable bound (μ.prod μ) := by
      have h1 := twoWallE_integrable (κv := 1) (r := r) zero_lt_one hr
      refine Integrable.mono' h1 ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_; dsimp [bound]; fun_prop
      · refine ae_of_all _ (fun p => ?_)
        have hden : 0 < (Real.cosh p.1 + Real.cosh p.2) ^ 2 :=
          sq_pos_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
        change ‖bound p‖ ≤ _
        rw [Real.norm_of_nonneg (by dsimp [bound]; positivity)]
        dsimp [bound]
        have hexp : Real.exp (-r * (Real.cosh p.1 + Real.cosh p.2)) =
            Real.exp (-1 * r * (Real.cosh p.1 + Real.cosh p.2)) := by congr 1; ring
        rw [hexp]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (Real.sinh p.2)]) hden.le
    have hG_int : Integrable G (μ.prod μ) := by
      refine Integrable.mono' (twoWallE_integrable hκ_pos hr) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_; dsimp [G]; fun_prop
      · refine ae_of_all _ (fun p => ?_)
        have hden : 0 < (Real.cosh p.1 + Real.cosh p.2) ^ 2 :=
          sq_pos_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
        change ‖G p‖ ≤ _
        rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]
        dsimp [G]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (Real.sinh p.2)]) hden.le
    have hpt_tend : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun R : ℕ => F R p) atTop (𝓝 (G p)) := by
      filter_upwards [ae_prod_Ioi] with p hp
      have hsh1 : 0 < Real.sinh p.1 := Real.sinh_pos_iff.mpr hp.1
      have hsh2 : 0 < Real.sinh p.2 := Real.sinh_pos_iff.mpr hp.2
      have hch1 : 1 < Real.cosh p.1 := one_lt_cosh_of_pos hp.1
      have hch2 : 1 < Real.cosh p.2 := one_lt_cosh_of_pos hp.2
      have hc_nhds_ne : ∀ d : ℝ, 0 < d →
          Tendsto (fun R : ℕ => aScale R * kappaR R * d) atTop (𝓝[≠] 0) := by
        intro d hd
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using hc_tend.mul_const d, eventually_atTop.mpr ⟨1, fun R hR => ?_⟩⟩
        exact ne_of_gt (mul_pos (mul_pos (aScale_pos hR) (kappaR_pos hR)) hd)
      have hq_lim : ∀ θ : ℝ, 0 < θ → 1 < Real.cosh θ →
          Tendsto (fun R : ℕ => qLat R (Real.exp (-(aScale R * kappaR R) * Real.cosh θ)) /
            (aScale R * kappaR R) ^ 2) atTop (𝓝 (Real.sinh θ ^ 2)) := by
        intro θ hθ hch
        have ht1 := tendsto_one_sub_exp_neg_div.comp (hc_nhds_ne (Real.cosh θ + 1) (by linarith))
        have ht2 := tendsto_exp_sub_one_div.comp (hc_nhds_ne (Real.cosh θ - 1) (by linarith))
        have hsh_sq : (Real.cosh θ + 1) * (Real.cosh θ - 1) = Real.sinh θ ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq θ]
        have hprod : Tendsto (fun R : ℕ =>
            ((1 - Real.exp (-(aScale R * kappaR R * (Real.cosh θ + 1)))) /
              (aScale R * kappaR R * (Real.cosh θ + 1))) *
            ((Real.exp (aScale R * kappaR R * (Real.cosh θ - 1)) - 1) /
              (aScale R * kappaR R * (Real.cosh θ - 1))) *
            ((Real.cosh θ + 1) * (Real.cosh θ - 1))) atTop (𝓝 (1 * 1 * Real.sinh θ ^ 2)) := by
          rw [← hsh_sq]; exact (ht1.mul ht2).mul_const _
        rw [one_mul, one_mul] at hprod
        refine hprod.congr' (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩)
        dsimp only
        have hcne : aScale R * kappaR R ≠ 0 := (mul_pos (aScale_pos hR) (kappaR_pos hR)).ne'
        have h1 : Real.cosh θ + 1 ≠ 0 := by linarith
        have h2 : Real.cosh θ - 1 ≠ 0 := by linarith
        unfold qLat
        have hkz : kLat R * Real.exp (-(aScale R * kappaR R) * Real.cosh θ) =
            Real.exp (-(aScale R * kappaR R * (Real.cosh θ + 1))) := by
          rw [← exp_neg_aScale_kappaR hR, ← Real.exp_add]; congr 1; ring
        have hkd : kLat R / Real.exp (-(aScale R * kappaR R) * Real.cosh θ) =
            Real.exp (aScale R * kappaR R * (Real.cosh θ - 1)) := by
          rw [← exp_neg_aScale_kappaR hR, ← Real.exp_sub]; congr 1; ring
        rw [hkz, hkd]
        field_simp [hcne, h1, h2]
      have hq1 := hq_lim p.1 hp.1 hch1
      have hq2 := hq_lim p.2 hp.2 hch2
      have hsqrt_ratio : Tendsto (fun R : ℕ =>
          Real.sqrt (qLat R (Real.exp (-(aScale R * kappaR R) * Real.cosh p.1)) /
            qLat R (Real.exp (-(aScale R * kappaR R) * Real.cosh p.2))))
          atTop (𝓝 (Real.sinh p.1 / Real.sinh p.2)) := by
        have hdiv : Tendsto (fun R : ℕ =>
            (qLat R (Real.exp (-(aScale R * kappaR R) * Real.cosh p.1)) / (aScale R * kappaR R) ^ 2) /
            (qLat R (Real.exp (-(aScale R * kappaR R) * Real.cosh p.2)) / (aScale R * kappaR R) ^ 2))
            atTop (𝓝 (Real.sinh p.1 ^ 2 / Real.sinh p.2 ^ 2)) :=
          hq1.div hq2 (pow_ne_zero 2 hsh2.ne')
        have hsq := (Real.continuous_sqrt.tendsto _).comp hdiv
        have hval : Real.sqrt (Real.sinh p.1 ^ 2 / Real.sinh p.2 ^ 2) = Real.sinh p.1 / Real.sinh p.2 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsh1.le, Real.sqrt_sq hsh2.le]
        rw [hval] at hsq
        refine hsq.congr' (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩)
        dsimp only [Function.comp_apply]
        have hcne : (aScale R * kappaR R) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (mul_pos (aScale_pos hR) (kappaR_pos hR)).ne'
        congr 1
        exact div_div_div_cancel_right₀ hcne _ _
      have hden_lim : Tendsto (fun R : ℕ =>
          (aScale R * kappaR R) ^ 2 *
            (Real.exp (-(aScale R * kappaR R) * Real.cosh p.1) *
              Real.exp (-(aScale R * kappaR R) * Real.cosh p.2)) /
            (1 - Real.exp (-(aScale R * kappaR R) * Real.cosh p.1) *
              Real.exp (-(aScale R * kappaR R) * Real.cosh p.2)) ^ 2)
          atTop (𝓝 (1 / (Real.cosh p.1 + Real.cosh p.2) ^ 2)) := by
        have hch_sum_pos : 0 < (Real.cosh p.1 + Real.cosh p.2) / 2 := by linarith
        have hsh_lim := tendsto_sinh_div.comp (hc_nhds_ne ((Real.cosh p.1 + Real.cosh p.2) / 2) hch_sum_pos)
        have hinv_sq : Tendsto (fun R : ℕ =>
            ((Real.sinh (aScale R * kappaR R * ((Real.cosh p.1 + Real.cosh p.2) / 2)) /
              (aScale R * kappaR R * ((Real.cosh p.1 + Real.cosh p.2) / 2))) ^ 2)⁻¹ /
            (Real.cosh p.1 + Real.cosh p.2) ^ 2)
            atTop (𝓝 (((1 : ℝ) ^ 2)⁻¹ / (Real.cosh p.1 + Real.cosh p.2) ^ 2)) :=
          ((hsh_lim.pow 2).inv₀ (by norm_num)).div_const _
        simp only [one_pow, inv_one] at hinv_sq
        refine hinv_sq.congr' (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩)
        dsimp only
        set w := aScale R * kappaR R * ((Real.cosh p.1 + Real.cosh p.2) / 2)
        have hw_pos : 0 < w := mul_pos (mul_pos (aScale_pos hR) (kappaR_pos hR)) hch_sum_pos
        have hzz : Real.exp (-(aScale R * kappaR R) * Real.cosh p.1) *
            Real.exp (-(aScale R * kappaR R) * Real.cosh p.2) = Real.exp (-2 * w) := by
          rw [← Real.exp_add]; congr 1; dsimp [w]; ring
        have h1sub : (1 - Real.exp (-2 * w)) ^ 2 = 4 * Real.sinh w ^ 2 * Real.exp (-2 * w) := by
          rw [Real.sinh_eq]
          have hexp2 : Real.exp (-2 * w) = Real.exp (-w) * Real.exp (-w) := by
            rw [← Real.exp_add]; congr 1; ring
          have hmul1 : Real.exp w * Real.exp (-w) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hcalc : (Real.exp w - Real.exp (-w)) ^ 2 * Real.exp (-2 * w) =
              (1 - Real.exp (-2 * w)) ^ 2 := by
            calc (Real.exp w - Real.exp (-w)) ^ 2 * Real.exp (-2 * w)
                = ((Real.exp w - Real.exp (-w)) * Real.exp (-w)) ^ 2 := by rw [hexp2]; ring
              _ = (Real.exp w * Real.exp (-w) - Real.exp (-w) * Real.exp (-w)) ^ 2 := by ring
              _ = (1 - Real.exp (-2 * w)) ^ 2 := by rw [hmul1, ← hexp2]
          linarith
        rw [hzz, h1sub]
        have hsh_ne : Real.sinh w ≠ 0 := (Real.sinh_pos_iff.mpr hw_pos).ne'
        have hexp_ne : Real.exp (-2 * w) ≠ 0 := (Real.exp_pos _).ne'
        have hch_ne : Real.cosh p.1 + Real.cosh p.2 ≠ 0 := by linarith
        have hc_ne : aScale R * kappaR R ≠ 0 := (mul_pos (aScale_pos hR) (kappaR_pos hR)).ne'
        dsimp [w] at hsh_ne hexp_ne ⊢
        field_simp [hsh_ne, hexp_ne, hch_ne, hc_ne]
        ring
      have hexp_lim : Tendsto (fun R : ℕ =>
          (Real.exp (-(aScale R * kappaR R) * Real.cosh p.1) *
            Real.exp (-(aScale R * kappaR R) * Real.cosh p.2)) ^ (NR R))
          atTop (𝓝 (Real.exp (-kappa * r * (Real.cosh p.1 + Real.cosh p.2)))) := by
        have harg : Tendsto (fun R : ℕ =>
            -(kappaR R * ((NR R : ℝ) * aScale R)) * (Real.cosh p.1 + Real.cosh p.2))
            atTop (𝓝 (-(kappa * r) * (Real.cosh p.1 + Real.cosh p.2))) :=
          ((tendsto_kappaR.mul hNR).neg).mul_const _
        have h1 := (Real.continuous_exp.tendsto _).comp harg
        have hrew : -(kappa * r) * (Real.cosh p.1 + Real.cosh p.2) =
            -kappa * r * (Real.cosh p.1 + Real.cosh p.2) := by ring
        rw [hrew] at h1
        refine h1.congr (fun R => ?_)
        dsimp only [Function.comp_apply]
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1; ring
      have htot := (((hsqrt_ratio.mul hden_lim).mul hexp_lim).const_mul (Real.sinh p.1 * Real.sinh p.2))
      have hlim_eq : Real.sinh p.1 * Real.sinh p.2 *
          ((Real.sinh p.1 / Real.sinh p.2) * (1 / (Real.cosh p.1 + Real.cosh p.2) ^ 2) *
            Real.exp (-kappa * r * (Real.cosh p.1 + Real.cosh p.2))) = G p := by
        dsimp [G]; field_simp [hsh2.ne']
      rw [hlim_eq] at htot
      refine htot.congr (fun R => ?_)
      dsimp [F]
      have h1 : -(aScale R * kappaR R) * Real.cosh p.1 = -aScale R * kappaR R * Real.cosh p.1 := by ring
      have h2 : -(aScale R * kappaR R) * Real.cosh p.2 = -aScale R * kappaR R * Real.cosh p.2 := by ring
      rw [h1, h2]; ring
    have hdom : ∀ᶠ R : ℕ in atTop, ∀ᵐ p ∂(μ.prod μ), ‖F R p‖ ≤ bound p := by
      filter_upwards [hNR_ge1] with R ⟨hR1, hNR1, hκ2, hr2⟩
      filter_upwards [ae_prod_Ioi] with p hp
      have hbnd := e1Diag_cosh_integrand_le hR1 hNR1 hp.1 hp.2
      rw [Real.norm_of_nonneg hbnd.1]
      refine hbnd.2.trans ?_
      dsimp [bound]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hch_pos : 0 < Real.cosh p.1 + Real.cosh p.2 := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
      have hprod_ge : r ≤ kappaR R * (((NR R : ℝ) - 1 / 2) * aScale R) := by nlinarith
      nlinarith
    have hmeas_F : ∀ᶠ R : ℕ in atTop, AEStronglyMeasurable (F R) (μ.prod μ) :=
      Filter.Eventually.of_forall (fun R => (by dsimp [F]; unfold qLat; fun_prop : Measurable (F R)).aestronglyMeasurable)
    have hlim_int := tendsto_integral_filter_of_dominated_convergence bound hmeas_F hdom hbound_int hpt_tend
    have hlim_mul := hlim_int.const_mul (1 / Real.pi ^ 2)
    rw [integral_prod G hG_int] at hlim_mul
    refine hlim_mul.congr' ?_
    filter_upwards [hNR_ge1] with R ⟨hR1, hNR1, hκ2, hr2⟩
    rw [e1Diag_eq_cosh_double_integral hR1]
    congr 1
    have hFR_int : Integrable (F R) (μ.prod μ) := by
      refine Integrable.mono' hbound_int (by dsimp [F]; unfold qLat; fun_prop : Measurable (F R)).aestronglyMeasurable ?_
      filter_upwards [ae_prod_Ioi] with p hp
      have hbnd := e1Diag_cosh_integrand_le hR1 hNR1 hp.1 hp.2
      rw [Real.norm_of_nonneg hbnd.1]
      refine hbnd.2.trans ?_
      dsimp [bound]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hch_pos : 0 < Real.cosh p.1 + Real.cosh p.2 := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
      have hprod_ge : r ≤ kappaR R * (((NR R : ℝ) - 1 / 2) * aScale R) := by nlinarith
      nlinarith
    exact integral_prod (F R) hFR_int

/-! ### Lemma 2.5 (Two-wall Källén–Lehmann representation and `r^{-2} e^{-2κ r}` bound) -/

private lemma tanh_half_add (a b : ℝ) :
    Real.tanh ((a + b) / 2) = (Real.sinh a + Real.sinh b) / (Real.cosh a + Real.cosh b) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq,
      Real.cosh_eq, Real.cosh_eq]
  have e1p : Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) := by rw [← Real.exp_add]; congr 1; ring
  have e1m : Real.exp (-a) = Real.exp (-(a / 2)) * Real.exp (-(a / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have e2p : Real.exp b = Real.exp (b / 2) * Real.exp (b / 2) := by rw [← Real.exp_add]; congr 1; ring
  have e2m : Real.exp (-b) = Real.exp (-(b / 2)) * Real.exp (-(b / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have ep : Real.exp ((a + b) / 2) = Real.exp (a / 2) * Real.exp (b / 2) := by rw [← Real.exp_add]; congr 1; ring
  have em : Real.exp (-((a + b) / 2)) = Real.exp (-(a / 2)) * Real.exp (-(b / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hp1 : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp2 : Real.exp (b / 2) * Real.exp (-(b / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd1 : (Real.exp ((a + b) / 2) + Real.exp (-((a + b) / 2))) / 2 ≠ 0 := by positivity
  have hd2 : (Real.exp a + Real.exp (-a)) / 2 + (Real.exp b + Real.exp (-b)) / 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2, e1p, e1m, e2p, e2m, ep, em]
  set x := Real.exp (a / 2); set y := Real.exp (-(a / 2))
  set u := Real.exp (b / 2); set v := Real.exp (-(b / 2))
  have hZ : x * u * v * v - y * v * u * u + x * u * y * y - y * v * x * x = 0 := by
    calc x * u * v * v - y * v * u * u + x * u * y * y - y * v * x * x
        = x * (u * v) * v - y * u * (u * v) + (x * y) * y * u - (x * y) * x * v := by ring
      _ = x * 1 * v - y * u * 1 + 1 * y * u - 1 * x * v := by rw [hp1, hp2]
      _ = 0 := by ring
  linarith

private lemma tanh_half_add_sub_sq (θ₁ θ₂ : ℝ) :
    (Real.sinh θ₁ ^ 2 + Real.sinh θ₂ ^ 2) / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2 =
      (1 / 2 : ℝ) * (Real.tanh ((θ₁ + θ₂) / 2) ^ 2 + Real.tanh ((θ₁ - θ₂) / 2) ^ 2) := by
  have h1 := tanh_half_add θ₁ θ₂
  have h2 : Real.tanh ((θ₁ - θ₂) / 2) = (Real.sinh θ₁ - Real.sinh θ₂) / (Real.cosh θ₁ + Real.cosh θ₂) := by
    simpa [sub_eq_add_neg, Real.sinh_neg, Real.cosh_neg] using tanh_half_add θ₁ (-θ₂)
  rw [h1, h2]
  have hden : Real.cosh θ₁ + Real.cosh θ₂ ≠ 0 := (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  field_simp [hden]
  ring

private lemma integral_univ_eq_two_mul_Ioi_of_even {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr (fun x h1 h2 => lt_asymm h1 h2)
  have hneg_eq : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [integral_Iio_zero_eq_Ioi_zero]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => heven x)
  have hsplit : ∫ x : ℝ, f x = (∫ x in Set.Iio (0 : ℝ), f x) + (∫ x in Set.Ioi (0 : ℝ), f x) := by
    by_cases hint : Integrable f volume
    · rw [← setIntegral_univ, ← setIntegral_congr_set Iio_union_Ioi_ae_univ,
          setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    · have hnot : ¬ IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
        intro hpos
        have hneg : IntegrableOn f (Set.Iio (0 : ℝ)) volume := by
          have hcomp := hpos.comp_neg
          have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
            ext x; simp
          change IntegrableOn (fun x => f (-x)) ((fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ)) volume at hcomp
          rw [hpre] at hcomp
          exact hcomp.congr_fun (fun x _ => heven x) measurableSet_Iio
        have hun : IntegrableOn f (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) volume := hneg.union hpos
        have huniv : IntegrableOn f Set.univ volume := hun.congr_set_ae Iio_union_Ioi_ae_univ.symm
        exact hint (integrableOn_univ.mp huniv)
      have hneg_not : ¬ IntegrableOn f (Set.Iio (0 : ℝ)) volume := by
        intro hneg
        have hpos : IntegrableOn f (Set.Ioi (0 : ℝ)) volume := by
          have hcomp := hneg.comp_neg
          have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
            ext x; simp
          change IntegrableOn (fun x => f (-x)) ((fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ)) volume at hcomp
          rw [hpre] at hcomp
          exact hcomp.congr_fun (fun x _ => heven x) measurableSet_Ioi
        exact hnot hpos
      rw [integral_undef hint, integral_undef hnot, integral_undef hneg_not, add_zero]
  rw [hsplit, hneg_eq]; ring

private lemma integrable_exp_neg_mul_cosh_univ {w : ℝ} (hw : 0 < w) :
    Integrable (fun ϑ : ℝ => Real.exp (-w * Real.cosh ϑ)) volume := by
  have hpos : IntegrableOn (fun ϑ : ℝ => Real.exp (-w * Real.cosh ϑ)) (Set.Ioi 0) volume :=
    besselK0_integrable hw
  have hneg : IntegrableOn (fun ϑ : ℝ => Real.exp (-w * Real.cosh ϑ)) (Set.Iio 0) volume := by
    have hcomp := hpos.comp_neg
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    change IntegrableOn (fun x => Real.exp (-w * Real.cosh (-x))) ((fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ)) volume at hcomp
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ => by simp [Real.cosh_neg]) measurableSet_Iio
  exact integrableOn_univ.mp ((hneg.union hpos).congr_set_ae Iio_union_Ioi_ae_univ.symm)

/-- **Lemma 2.5 (`zero:twowalls`):** For `κv > 0` and `r > 0`,
`E(κv, r) = ∫_{2 κv}^∞ (1/(2π)) K_0(s r) (2/π) √(s^2 - (2 κv)^2) / s^2 ds`, and there exists
`C > 0` (depending on `κv`) such that `E(κv, r) ≤ C r^{-2} e^{-2 κv r}` for all `r ≥ 1/2`. -/
theorem lem_2_5 {κv : ℝ} (hκ : 0 < κv) :
    (∀ r : ℝ, 0 < r →
      twoWallE κv r =
        ∫ s in Set.Ici (2 * κv),
          (1 / (2 * Real.pi)) * besselK0 (s * r) *
            ((2 / Real.pi) * (Real.sqrt (s ^ 2 - (2 * κv) ^ 2) / s ^ 2))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 / 2 ≤ r →
      twoWallE κv r ≤ C * r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r)) := by
  have hident : ∀ r : ℝ, 0 < r →
      twoWallE κv r =
        ∫ s in Set.Ici (2 * κv),
          (1 / (2 * Real.pi)) * besselK0 (s * r) *
            ((2 / Real.pi) * (Real.sqrt (s ^ 2 - (2 * κv) ^ 2) / s ^ 2)) := by
    intro r hr
    have h1d := integrable_exp_neg_mul_cosh_univ (mul_pos hκ hr)
    have htanh_le1 : ∀ x : ℝ, Real.tanh x ^ 2 ≤ 1 := fun x => by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (sq_pos_of_pos (Real.cosh_pos _))]
      linarith [Real.cosh_sq_sub_sinh_sq x]
    have hcont_prod : Continuous (fun p : ℝ × ℝ =>
        Real.tanh ((p.1 - p.2) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2))) := by
      refine Continuous.mul ?_ (by fun_prop)
      exact (continuous_tanh.comp (by fun_prop)).pow 2
    have hint_univ : Integrable (fun p : ℝ × ℝ =>
        Real.tanh ((p.1 - p.2) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2)))
        (volume.prod volume) := by
      refine Integrable.mono' (h1d.mul_prod h1d) hcont_prod.aestronglyMeasurable ?_
      refine ae_of_all _ (fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-κv * r * (Real.cosh p.1 + Real.cosh p.2)) =
          Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      calc Real.tanh ((p.1 - p.2) / 2) ^ 2 *
            (Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2))
          ≤ 1 * (Real.exp (-(κv * r) * Real.cosh p.1) * Real.exp (-(κv * r) * Real.cosh p.2)) :=
            mul_le_mul_of_nonneg_right (htanh_le1 _) (by positivity)
        _ = _ := one_mul _
    have h4eq :
        ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
          Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
        4 * ∫ θ₁ in Set.Ioi (0 : ℝ), ∫ θ₂ in Set.Ioi (0 : ℝ),
          ((Real.sinh θ₁ ^ 2 + Real.sinh θ₂ ^ 2) / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
            Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) := by
      have hinner_split : ∀ θ₁ : ℝ,
          ∫ θ₂ : ℝ, Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
          ∫ θ₂ in Set.Ioi (0 : ℝ),
            (Real.tanh ((θ₁ + θ₂) / 2) ^ 2 + Real.tanh ((θ₁ - θ₂) / 2) ^ 2) *
              Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) := by
        intro θ₁
        have hcont_in : Continuous (fun θ₂ : ℝ =>
            Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂))) :=
          ((continuous_tanh.comp (by fun_prop)).pow 2).mul (by fun_prop)
        have hf_int : Integrable (fun θ₂ : ℝ =>
            Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂))) volume := by
          refine Integrable.mono' (h1d.const_mul (Real.exp (-(κv * r) * Real.cosh θ₁)))
            hcont_in.aestronglyMeasurable (ae_of_all _ (fun θ₂ => ?_))
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp : Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
              Real.exp (-(κv * r) * Real.cosh θ₁) * Real.exp (-(κv * r) * Real.cosh θ₂) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          have hle := htanh_le1 ((θ₁ - θ₂) / 2)
          have hpos := mul_pos (Real.exp_pos (-(κv * r) * Real.cosh θ₁)) (Real.exp_pos (-(κv * r) * Real.cosh θ₂))
          nlinarith
        have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
          Set.disjoint_left.mpr (fun x h1 h2 => lt_asymm h1 h2)
        rw [← setIntegral_univ, ← setIntegral_congr_set Iio_union_Ioi_ae_univ,
            setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
        have hneg_sub : ∫ θ₂ in Set.Iio (0 : ℝ),
            Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
            ∫ θ₂ in Set.Ioi (0 : ℝ),
              Real.tanh ((θ₁ + θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) := by
          rw [integral_Iio_zero_eq_Ioi_zero]
          refine setIntegral_congr_fun measurableSet_Ioi (fun θ₂ _ => ?_)
          rw [Real.cosh_neg]; congr 2; ring
        have hplus_int : IntegrableOn (fun θ₂ : ℝ =>
            Real.tanh ((θ₁ + θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)))
            (Set.Ioi 0) volume := by
          have hcomp := (hf_int.integrableOn (s := Set.Iio 0)).comp_neg
          have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
          change IntegrableOn (fun θ₂ => Real.tanh ((θ₁ - (-θ₂)) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh (-θ₂))))
            ((fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ)) volume at hcomp
          rw [hpre] at hcomp
          exact hcomp.congr_fun (fun θ₂ _ => by dsimp only; rw [Real.cosh_neg]; congr 2; ring) measurableSet_Ioi
        rw [hneg_sub, ← integral_add hplus_int hf_int.integrableOn]
        refine setIntegral_congr_fun measurableSet_Ioi (fun θ₂ _ => by ring)
      simp_rw [hinner_split]
      have heven_outer : ∀ θ₁ : ℝ,
          (∫ θ₂ in Set.Ioi (0 : ℝ),
            (Real.tanh ((-θ₁ + θ₂) / 2) ^ 2 + Real.tanh ((-θ₁ - θ₂) / 2) ^ 2) *
              Real.exp (-κv * r * (Real.cosh (-θ₁) + Real.cosh θ₂))) =
          (∫ θ₂ in Set.Ioi (0 : ℝ),
            (Real.tanh ((θ₁ + θ₂) / 2) ^ 2 + Real.tanh ((θ₁ - θ₂) / 2) ^ 2) *
              Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂))) := by
        intro θ₁
        refine setIntegral_congr_fun measurableSet_Ioi (fun θ₂ _ => ?_)
        rw [Real.cosh_neg]
        have h1 : Real.tanh ((-θ₁ + θ₂) / 2) ^ 2 = Real.tanh ((θ₁ - θ₂) / 2) ^ 2 := by
          rw [show (-θ₁ + θ₂) / 2 = -((θ₁ - θ₂) / 2) by ring, Real.tanh_neg, neg_sq]
        have h2 : Real.tanh ((-θ₁ - θ₂) / 2) ^ 2 = Real.tanh ((θ₁ + θ₂) / 2) ^ 2 := by
          rw [show (-θ₁ - θ₂) / 2 = -((θ₁ + θ₂) / 2) by ring, Real.tanh_neg, neg_sq]
        rw [h1, h2]; ring
      rw [integral_univ_eq_two_mul_Ioi_of_even heven_outer]
      have hfactor : ∀ θ₁ θ₂ : ℝ,
          (Real.tanh ((θ₁ + θ₂) / 2) ^ 2 + Real.tanh ((θ₁ - θ₂) / 2) ^ 2) *
            Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
          2 * (((Real.sinh θ₁ ^ 2 + Real.sinh θ₂ ^ 2) / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
            Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂))) := by
        intro θ₁ θ₂
        rw [tanh_half_add_sub_sq θ₁ θ₂]; ring
      simp_rw [hfactor, integral_const_mul]
      ring
    have hchange :
        ∫ θ₁ : ℝ, ∫ θ₂ : ℝ,
          Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
        8 * ∫ α in Set.Ioi (0 : ℝ), Real.tanh α ^ 2 * besselK0 (2 * κv * r * Real.cosh α) := by
      rw [integral_integral_swap hint_univ]
      have hstep1 : ∀ θ₂ : ℝ,
          ∫ θ₁ : ℝ, Real.tanh ((θ₁ - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
          ∫ u : ℝ, Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂)) := by
        intro θ₂
        rw [← integral_add_right_eq_self (fun x => Real.tanh ((x - θ₂) / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh x + Real.cosh θ₂))) θ₂]
        congr 1; ext u; ring_nf
      simp_rw [hstep1]
      have hcont_uθ₂ : Continuous (fun p : ℝ × ℝ =>
          Real.tanh (p.2 / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (p.2 + p.1) + Real.cosh p.1))) :=
        ((continuous_tanh.comp (by fun_prop)).pow 2).mul (by fun_prop)
      have hint_uθ₂ : Integrable (fun p : ℝ × ℝ =>
          Real.tanh (p.2 / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (p.2 + p.1) + Real.cosh p.1)))
          (volume.prod volume) := by
        rw [integrable_prod_iff hcont_uθ₂.aestronglyMeasurable]
        have hstep_le : ∀ θ₂ u : ℝ,
            ‖Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂))‖ ≤
            Real.exp (-(κv * r) * Real.cosh θ₂) * Real.exp (-(κv * r) * Real.cosh (u + θ₂)) := by
          intro θ₂ u
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp : Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂)) =
              Real.exp (-(κv * r) * Real.cosh θ₂) * Real.exp (-(κv * r) * Real.cosh (u + θ₂)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]
          have hle := htanh_le1 (u / 2)
          have hpos := mul_pos (Real.exp_pos (-(κv * r) * Real.cosh θ₂)) (Real.exp_pos (-(κv * r) * Real.cosh (u + θ₂)))
          nlinarith
        refine ⟨ae_of_all _ (fun θ₂ => ?_), ?_⟩
        · have hdom : Integrable (fun u : ℝ => Real.exp (-(κv * r) * Real.cosh θ₂) * Real.exp (-(κv * r) * Real.cosh (u + θ₂))) volume :=
            (h1d.comp_add_right θ₂).const_mul _
          exact Integrable.mono' hdom (hcont_uθ₂.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_of_all _ (hstep_le θ₂))
        · have hmeas_outer : StronglyMeasurable (fun θ₂ : ℝ =>
              ∫ u : ℝ, ‖Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂))‖) :=
            StronglyMeasurable.integral_prod_right' hcont_uθ₂.norm.stronglyMeasurable
          refine Integrable.mono' (h1d.const_mul (∫ u : ℝ, Real.exp (-(κv * r) * Real.cosh u)))
            hmeas_outer.aestronglyMeasurable (ae_of_all _ (fun θ₂ => ?_))
          have hnn : 0 ≤ ∫ u : ℝ, ‖Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂))‖ :=
            integral_nonneg (fun _ => norm_nonneg _)
          rw [Real.norm_of_nonneg hnn]
          have hdom_u : Integrable (fun u : ℝ => Real.exp (-(κv * r) * Real.cosh θ₂) * Real.exp (-(κv * r) * Real.cosh (u + θ₂))) volume :=
            (h1d.comp_add_right θ₂).const_mul _
          have hint_n : Integrable (fun u : ℝ => ‖Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂))‖) volume :=
            Integrable.mono' hdom_u (hcont_uθ₂.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable
              (ae_of_all _ (fun u => by rw [norm_norm]; exact hstep_le θ₂ u))
          calc ∫ u : ℝ, ‖Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂))‖
              ≤ ∫ u : ℝ, Real.exp (-(κv * r) * Real.cosh θ₂) * Real.exp (-(κv * r) * Real.cosh (u + θ₂)) :=
                integral_mono hint_n hdom_u (hstep_le θ₂)
            _ = Real.exp (-(κv * r) * Real.cosh θ₂) * ∫ u : ℝ, Real.exp (-(κv * r) * Real.cosh (u + θ₂)) :=
                integral_const_mul _ _
            _ = (∫ u : ℝ, Real.exp (-(κv * r) * Real.cosh u)) * Real.exp (-(κv * r) * Real.cosh θ₂) := by
                rw [integral_add_right_eq_self (fun x => Real.exp (-(κv * r) * Real.cosh x)) θ₂, mul_comm]
      rw [integral_integral_swap hint_uθ₂]
      have hinner_θ₂ : ∀ u : ℝ,
          ∫ θ₂ : ℝ, Real.tanh (u / 2) ^ 2 * Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂)) =
          2 * Real.tanh (u / 2) ^ 2 * besselK0 (2 * κv * r * Real.cosh (u / 2)) := by
        intro u
        rw [integral_const_mul]
        have hcosh_id : ∀ θ₂ : ℝ,
            Real.cosh (u + θ₂) + Real.cosh θ₂ = 2 * Real.cosh (u / 2) * Real.cosh (θ₂ + u / 2) := by
          intro θ₂
          rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
          have h1 : Real.exp (u + θ₂) = Real.exp (u / 2) * Real.exp (θ₂ + u / 2) := by rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (-(u + θ₂)) = Real.exp (-(u / 2)) * Real.exp (-(θ₂ + u / 2)) := by rw [← Real.exp_add]; congr 1; ring
          have h3 : Real.exp θ₂ = Real.exp (-(u / 2)) * Real.exp (θ₂ + u / 2) := by rw [← Real.exp_add]; congr 1; ring
          have h4 : Real.exp (-θ₂) = Real.exp (u / 2) * Real.exp (-(θ₂ + u / 2)) := by rw [← Real.exp_add]; congr 1; ring
          rw [h1, h2, h3, h4]; ring
        have hrew : (fun θ₂ : ℝ => Real.exp (-κv * r * (Real.cosh (u + θ₂) + Real.cosh θ₂))) =
            fun θ₂ => Real.exp (-(2 * κv * r * Real.cosh (u / 2)) * Real.cosh (θ₂ + u / 2)) := by
          funext θ₂; rw [hcosh_id]; congr 1; ring
        rw [hrew,
            integral_add_right_eq_self (fun ϑ => Real.exp (-(2 * κv * r * Real.cosh (u / 2)) * Real.cosh ϑ)) (u / 2),
            integral_univ_eq_two_mul_Ioi_of_even (fun ϑ => by simp [Real.cosh_neg])]
        unfold besselK0
        ring
      simp_rw [hinner_θ₂]
      have hscale :
          ∫ u : ℝ, 2 * Real.tanh (u / 2) ^ 2 * besselK0 (2 * κv * r * Real.cosh (u / 2)) =
          4 * ∫ α : ℝ, Real.tanh α ^ 2 * besselK0 (2 * κv * r * Real.cosh α) := by
        have h := Measure.integral_comp_mul_left
          (fun u : ℝ => 2 * Real.tanh (u / 2) ^ 2 * besselK0 (2 * κv * r * Real.cosh (u / 2))) (2 : ℝ)
        simp only [smul_eq_mul] at h
        have hsimp : (fun α : ℝ => 2 * Real.tanh (2 * α / 2) ^ 2 * besselK0 (2 * κv * r * Real.cosh (2 * α / 2))) =
            fun α => 2 * (Real.tanh α ^ 2 * besselK0 (2 * κv * r * Real.cosh α)) := by
          funext α; ring_nf
        rw [hsimp, integral_const_mul] at h
        have habs2 : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := abs_of_pos (by norm_num)
        rw [habs2] at h
        linarith
      rw [hscale, integral_univ_eq_two_mul_Ioi_of_even
        (fun α => by simp [Real.tanh_neg, Real.cosh_neg])]
      ring
    have hα_eq : twoWallE κv r =
        (1 / Real.pi ^ 2) * ∫ α in Set.Ioi (0 : ℝ), Real.tanh α ^ 2 * besselK0 (2 * κv * r * Real.cosh α) := by
      unfold twoWallE
      have hmid :
          ∫ θ₁ in Set.Ioi (0 : ℝ), ∫ θ₂ in Set.Ioi (0 : ℝ),
            ((Real.sinh θ₁ ^ 2 + Real.sinh θ₂ ^ 2) / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
              Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂)) =
          2 * ∫ α in Set.Ioi (0 : ℝ), Real.tanh α ^ 2 * besselK0 (2 * κv * r * Real.cosh α) := by
        linarith [h4eq, hchange]
      rw [hmid]; ring
    rw [hα_eq, MeasureTheory.integral_Ici_eq_integral_Ioi]
    let ψ : ℝ → ℝ := fun α => 2 * κv * Real.cosh α
    let ψ' : ℝ → ℝ := fun α => 2 * κv * Real.sinh α
    have himg : ψ '' Set.Ioi (0 : ℝ) = Set.Ioi (2 * κv) := by
      ext s
      constructor
      · rintro ⟨α, hα, rfl⟩
        have hch : 1 < Real.cosh α := one_lt_cosh_of_pos hα
        change 2 * κv < 2 * κv * Real.cosh α
        nlinarith
      · intro hs
        set y : ℝ := s / (2 * κv)
        have hy : 1 < y := by dsimp [y]; rw [one_lt_div (by positivity)]; exact hs
        set α : ℝ := Real.log (y + Real.sqrt (y ^ 2 - 1))
        have hα_pos : 0 < α := Real.log_pos (by have : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith); linarith)
        refine ⟨α, hα_pos, ?_⟩
        have hcosh_eq : Real.cosh α = y := by
          rw [Real.cosh_eq]
          have hexp : Real.exp α = y + Real.sqrt (y ^ 2 - 1) := Real.exp_log (by
            have : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith); linarith)
          have hexp_neg : Real.exp (-α) = y - Real.sqrt (y ^ 2 - 1) := by
            rw [Real.exp_neg, hexp]
            have hprod : (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by
              have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
              nlinarith
            have hne : y + Real.sqrt (y ^ 2 - 1) ≠ 0 := by
              have : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith); linarith
            field_simp [hne]; linarith
          rw [hexp, hexp_neg]; ring
        dsimp [ψ]; rw [hcosh_eq]; dsimp [y]; field_simp [hκ.ne']
    have hinj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := by
      intro a ha b hb hEq
      dsimp [ψ] at hEq
      exact cosh_strictMonoOn_Ici.injOn ha.le hb.le (mul_left_cancel₀ (by positivity : 2 * κv ≠ 0) hEq)
    have hderiv : ∀ α ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' α) (Set.Ioi (0 : ℝ)) α :=
      fun α _ => ((Real.hasDerivAt_cosh α).const_mul (2 * κv)).hasDerivWithinAt
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
        ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun α hα => ?_)
    have hsh : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα
    have hch : 0 < Real.cosh α := Real.cosh_pos α
    rw [smul_eq_mul, abs_of_pos (mul_pos (by positivity) hsh)]
    dsimp [ψ, ψ']
    have hsqrt : Real.sqrt ((2 * κv * Real.cosh α) ^ 2 - (2 * κv) ^ 2) = 2 * κv * Real.sinh α := by
      have h1 : (2 * κv * Real.cosh α) ^ 2 - (2 * κv) ^ 2 = (2 * κv * Real.sinh α) ^ 2 := by
        have := Real.cosh_sq_sub_sinh_sq α; nlinarith
      rw [h1, Real.sqrt_sq (by positivity)]
    rw [hsqrt, Real.tanh_eq_sinh_div_cosh]
    have hsr : 2 * κv * Real.cosh α * r = 2 * κv * r * Real.cosh α := by ring
    rw [hsr]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hκ.ne', hch.ne', hpi]
  -- Step 2: Decay bound E(κv, r) ≤ C * r^{-2} * exp(-2 κv r) for r ≥ 1/2
  refine ⟨hident, ?_⟩
  set CK : ℝ := Real.sqrt Real.pi
  have hCK_pos : 0 < CK := Real.sqrt_pos.mpr Real.pi_pos
  have hCK : ∀ w : ℝ, 0 < w → besselK0 w ≤ CK * w ^ (-(1 / 2 : ℝ)) * Real.exp (-w) := by
    intro w hw
    have h := besselK0_le_sqrt_exp hw
    have hrew : Real.sqrt (Real.pi / w) = CK * w ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow w, ← Real.rpow_neg hw.le]
    rwa [hrew] at h
  have hint_t : IntegrableOn (fun t : ℝ => Real.sqrt (t * (4 * κv + 2 * t)) * Real.exp (-t))
      (Set.Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (2 * κv + 2 * t + 1) * Real.exp (-t)) (Set.Ioi (0 : ℝ)) volume := by
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi (0 : ℝ)) volume := by
        simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have h2 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi (0 : ℝ)) volume := by
        have hhalf : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi (0 : ℝ)) volume :=
          integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0
        refine Integrable.mono' (hhalf.const_mul 2) (by fun_prop : Measurable _).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-t)).le
        have hcomb : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(1 / 2 : ℝ) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hcomb] at hmul; linarith
      have heq : (fun t : ℝ => (2 * κv + 2 * t + 1) * Real.exp (-t)) =
          fun t => (2 * κv + 1) * Real.exp (-t) + 2 * (t * Real.exp (-t)) := by funext t; ring
      rw [heq]; exact (h1.const_mul _).add (h2.const_mul 2)
    refine Integrable.mono' hdom (by fun_prop : Measurable _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hsq : t * (4 * κv + 2 * t) ≤ (2 * κv + 2 * t + 1) ^ 2 := by nlinarith
    calc Real.sqrt (t * (4 * κv + 2 * t)) ≤ Real.sqrt ((2 * κv + 2 * t + 1) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * κv + 2 * t + 1 := Real.sqrt_sq (by linarith)
  set I0 : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.sqrt (t * (4 * κv + 2 * t)) * Real.exp (-t)
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by positivity)
  set C : ℝ := (1 / Real.pi ^ 2) * (CK / Real.sqrt (2 * κv)) * (1 / (2 * κv) ^ 2) * (I0 + 1)
  refine ⟨C, by positivity, ?_⟩
  intro r hr
  have hr_pos : 0 < r := by linarith
  rw [hident r hr_pos, MeasureTheory.integral_Ici_eq_integral_Ioi]
  let φ : ℝ → ℝ := fun t => 2 * κv + t / r
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (2 * κv) := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      change 2 * κv < 2 * κv + t / r
      have : 0 < t / r := div_pos ht0 hr_pos; linarith
    · intro hs
      have hs0 : 2 * κv < s := Set.mem_Ioi.mp hs
      refine ⟨(s - 2 * κv) * r, Set.mem_Ioi.mpr (by nlinarith), ?_⟩
      dsimp [φ]; field_simp [hr_pos.ne']; ring
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun t₁ _ t₂ _ hEq => by
    dsimp [φ] at hEq; have : t₁ / r = t₂ / r := by linarith
    exact (div_left_inj₀ hr_pos.ne').mp this
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (1 / r) (Set.Ioi (0 : ℝ)) t := fun t _ => by
    have h := (hasDerivAt_id t).div_const r
    simpa [φ, one_div] using (h.const_add (2 * κv)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hpt_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      |(1 : ℝ) / r| • ((1 / (2 * Real.pi)) * besselK0 (φ t * r) *
        ((2 / Real.pi) * (Real.sqrt (φ t ^ 2 - (2 * κv) ^ 2) / φ t ^ 2))) ≤
      ((1 / Real.pi ^ 2) * (CK / Real.sqrt (2 * κv)) * (1 / (2 * κv) ^ 2) *
        r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r)) *
      (Real.sqrt (t * (4 * κv + 2 * t)) * Real.exp (-t)) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    rw [smul_eq_mul, abs_of_pos (div_pos one_pos hr_pos)]
    have hs_ge : 2 * κv ≤ φ t := by dsimp [φ]; have : 0 ≤ t / r := div_nonneg ht0.le hr_pos.le; linarith
    have hs_pos : 0 < φ t := by linarith
    have hK_bnd := hCK (φ t * r) (mul_pos hs_pos hr_pos)
    have hsr_rpow : (φ t * r) ^ (-(1 / 2 : ℝ)) ≤ (2 * κv) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hs_pos.le hr_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr_pos.le _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hs_ge (by norm_num)
    have h2k_rpow : (2 * κv) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * κv))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    have hexp_eq : Real.exp (-(φ t * r)) = Real.exp (-(2 * κv) * r) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; dsimp [φ]; field_simp [hr_pos.ne']; ring
    have hsqrt_le : Real.sqrt (φ t ^ 2 - (2 * κv) ^ 2) ≤
        r ^ (-(1 / 2 : ℝ)) * Real.sqrt (t * (4 * κv + 2 * t)) := by
      have h1 : φ t ^ 2 - (2 * κv) ^ 2 = (t / r) * (4 * κv + t / r) := by dsimp [φ]; ring
      have h2 : t / r ≤ 2 * t := by rw [div_le_iff₀ hr_pos]; nlinarith
      have h3 : (t / r) * (4 * κv + t / r) ≤ r⁻¹ * (t * (4 * κv + 2 * t)) := by
        have : (t / r) * (4 * κv + t / r) = r⁻¹ * (t * (4 * κv + t / r)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ht0.le) (inv_nonneg.mpr hr_pos.le)
      rw [h1]
      calc Real.sqrt ((t / r) * (4 * κv + t / r))
          ≤ Real.sqrt (r⁻¹ * (t * (4 * κv + 2 * t))) := Real.sqrt_le_sqrt h3
        _ = Real.sqrt (r⁻¹) * Real.sqrt (t * (4 * κv + 2 * t)) := Real.sqrt_mul (inv_nonneg.mpr hr_pos.le) _
        _ = r ^ (-(1 / 2 : ℝ)) * Real.sqrt (t * (4 * κv + 2 * t)) := by
            rw [Real.sqrt_eq_rpow, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
    have hden_le : (φ t ^ 2)⁻¹ ≤ ((2 * κv) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hs_ge 2)
    have hr_pow : (1 / r) * r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) = r ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
      congr 1; norm_num
    have hK_step : besselK0 (φ t * r) ≤
        (CK / Real.sqrt (2 * κv)) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * κv) * r) * Real.exp (-t) := by
      calc besselK0 (φ t * r)
          ≤ CK * (φ t * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(φ t * r)) := hK_bnd
        _ ≤ CK * ((2 * κv) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) * (Real.exp (-(2 * κv) * r) * Real.exp (-t)) := by
            rw [hexp_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsr_rpow hCK_pos.le) (by positivity)
        _ = (CK / Real.sqrt (2 * κv)) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * κv) * r) * Real.exp (-t) := by
            rw [h2k_rpow]; ring
    have hsqrt_div : Real.sqrt (φ t ^ 2 - (2 * κv) ^ 2) / φ t ^ 2 ≤
        (1 / (2 * κv) ^ 2) * r ^ (-(1 / 2 : ℝ)) * Real.sqrt (t * (4 * κv + 2 * t)) := by
      rw [div_eq_mul_inv, one_div]
      calc Real.sqrt (φ t ^ 2 - (2 * κv) ^ 2) * (φ t ^ 2)⁻¹
          ≤ (r ^ (-(1 / 2 : ℝ)) * Real.sqrt (t * (4 * κv + 2 * t))) * ((2 * κv) ^ 2)⁻¹ :=
            mul_le_mul hsqrt_le hden_le (by positivity) (by positivity)
        _ = ((2 * κv) ^ 2)⁻¹ * r ^ (-(1 / 2 : ℝ)) * Real.sqrt (t * (4 * κv + 2 * t)) := by ring
    have hconst_eq :
        (1 / r) * ((1 / (2 * Real.pi)) *
          ((CK / Real.sqrt (2 * κv)) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * κv) * r) * Real.exp (-t)) *
          ((2 / Real.pi) * ((1 / (2 * κv) ^ 2) * r ^ (-(1 / 2 : ℝ)) * Real.sqrt (t * (4 * κv + 2 * t))))) =
        ((1 / Real.pi ^ 2) * (CK / Real.sqrt (2 * κv)) * (1 / (2 * κv) ^ 2) *
          r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r)) *
        (Real.sqrt (t * (4 * κv + 2 * t)) * Real.exp (-t)) := by
      rw [← hr_pow]; ring
    rw [← hconst_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left hK_step (by positivity)
    · exact mul_le_mul_of_nonneg_left hsqrt_div (by positivity)
  set C_r : ℝ := (1 / Real.pi ^ 2) * (CK / Real.sqrt (2 * κv)) * (1 / (2 * κv) ^ 2) *
      r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r)
  have hint_lhs : IntegrableOn (fun t : ℝ =>
      |(1 : ℝ) / r| • ((1 / (2 * Real.pi)) * besselK0 (φ t * r) *
        ((2 / Real.pi) * (Real.sqrt (φ t ^ 2 - (2 * κv) ^ 2) / φ t ^ 2))))
      (Set.Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' (hint_t.const_mul C_r) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have hK_meas : Measurable (fun t : ℝ => besselK0 (φ t * r)) := by
        unfold besselK0
        have hsm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-(φ p.1 * r) * Real.cosh p.2)) :=
          (by dsimp [φ]; fun_prop : Measurable _).stronglyMeasurable
        exact (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
      dsimp [φ]; fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
      have hK_nn : 0 ≤ besselK0 (φ t * r) := by
        unfold besselK0; exact setIntegral_nonneg measurableSet_Ioi (fun _ _ => (Real.exp_pos _).le)
      rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity)]
      exact hpt_le t ht
  have hmono := setIntegral_mono_on hint_lhs (hint_t.const_mul C_r) measurableSet_Ioi hpt_le
  rw [integral_const_mul] at hmono
  calc ∫ t in Set.Ioi (0 : ℝ),
        |(1 : ℝ) / r| • ((1 / (2 * Real.pi)) * besselK0 (φ t * r) *
          ((2 / Real.pi) * (Real.sqrt (φ t ^ 2 - (2 * κv) ^ 2) / φ t ^ 2)))
      ≤ ((1 / Real.pi ^ 2) * (CK / Real.sqrt (2 * κv)) * (1 / (2 * κv) ^ 2) *
          r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r)) * I0 := hmono
    _ ≤ C * r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r) := by
        dsimp [C]
        have hpos_r : 0 ≤ (1 / Real.pi ^ 2) * (CK / Real.sqrt (2 * κv)) * (1 / (2 * κv) ^ 2) *
            r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r) := by positivity
        nlinarith

/-! ### Scaling limit of `m_{R,0}`, `zero_two_wall_diff`, and uniform lattice bounds -/

private lemma exp_sub_one_le_mul_exp {x : ℝ} (_hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have h1 : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right (by linarith) hexp.le
  rw [Real.exp_neg, inv_mul_cancel₀ hexp.ne'] at h1
  linarith

private lemma besselK0_le_sqrt_rpow {w : ℝ} (hw : 0 < w) :
    besselK0 w ≤ Real.sqrt Real.pi * w ^ (-(1 / 2 : ℝ)) * Real.exp (-w) := by
  have h := besselK0_le_sqrt_exp hw
  have hsq : Real.sqrt (Real.pi / w) = Real.sqrt Real.pi * w ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow w, ← Real.rpow_neg hw.le]
  rwa [hsq] at h

private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable' (fun k => ?_)
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext x; simp
  rw [hpre]; exact measurableSet_Ico

private lemma tendsto_const_sub_inv (c : ℝ) :
    Tendsto (fun R : ℕ => c - 1 / (R : ℝ)) atTop (𝓝 c) := by
  have h : Tendsto (fun R : ℕ => c - ((R : ℝ))⁻¹) atTop (𝓝 (c - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h
  simpa [one_div] using h

private lemma measurable_antitoneOn_pos {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi (0 : ℝ))) :
    Measurable (fun u : ℝ => if 0 < u then f u else 0) := by
  refine measurable_of_Ioi (fun c => ?_)
  have hpre : (fun u : ℝ => if 0 < u then f u else 0) ⁻¹' Set.Ioi c =
      ({u ∈ Set.Ioi (0 : ℝ) | c < f u}) ∪ (if c < 0 then Set.Iic (0 : ℝ) else ∅) := by
    ext u; by_cases hu : 0 < u
    · by_cases hc : c < 0 <;> simp [hu, hc, Set.mem_Iic, not_le.mpr hu]
    · by_cases hc : c < 0 <;> simp [hu, hc, Set.mem_Iic, not_lt.mp hu]
  rw [hpre]
  refine MeasurableSet.union ?_ (by split_ifs <;> simp [measurableSet_Iic])
  exact (⟨fun x hx y hy z hz => ⟨lt_of_lt_of_le hx.1 hz.1,
    lt_of_lt_of_le hy.2 (hf (lt_of_lt_of_le hx.1 hz.1) hy.1 hz.2)⟩⟩ :
    OrdConnected {u ∈ Set.Ioi (0 : ℝ) | c < f u}).measurableSet

private lemma hasDerivAt_sqrt_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x := by
  have h1 := hf.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  have heq : (fun t => f t ^ (1 / 2 : ℝ)) = (fun t => Real.sqrt (f t)) := by
    ext t; exact (Real.sqrt_eq_rpow (f t)).symm
  rw [heq] at h1
  refine h1.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma tendsto_finset_sum_aux {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma tendsto_cesaro_int_sum {a : ℤ → ℝ} (ha_nn : ∀ y, 0 ≤ a y) (ha_sum : Summable a) :
    Tendsto (fun L : ℕ => ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (1 - (y.natAbs : ℝ) / (L : ℝ)) * a y)
      atTop (𝓝 (∑' y : ℤ, a y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhs : Tendsto (fun s : Finset ℤ => ∑ b ∈ s, a b) atTop (𝓝 (∑' b : ℤ, a b)) :=
    ha_sum.hasSum
  rw [Metric.tendsto_atTop] at hhs
  obtain ⟨s₀, hs₀⟩ := hhs (ε / 2) (half_pos hε)
  set M : ℕ := s₀.sup Int.natAbs + 1
  set S : ℝ := ∑' y : ℤ, a y
  have hS_nn : 0 ≤ S := tsum_nonneg ha_nn
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((M : ℝ) * (S + 1) / (ε / 2))
  refine ⟨max (M + 1) (L₀ + 1), fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hs₀_sub : s₀ ⊆ Finset.Ioo (-(L : ℤ)) (L : ℤ) := by
    intro y hy
    have hle : y.natAbs ≤ s₀.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hy
    rw [Finset.mem_Ioo]; omega
  have hupper : ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (1 - (y.natAbs : ℝ) / (L : ℝ)) * a y ≤ S := by
    calc ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (1 - (y.natAbs : ℝ) / (L : ℝ)) * a y
        ≤ ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), a y := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          have : 0 ≤ (y.natAbs : ℝ) / (L : ℝ) := by positivity
          nlinarith [ha_nn y]
      _ ≤ S := ha_sum.sum_le_tsum _ (fun y _ => ha_nn y)
  have hlower_s₀ : (1 - (M : ℝ) / (L : ℝ)) * (∑ y ∈ s₀, a y) ≤
      ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (1 - (y.natAbs : ℝ) / (L : ℝ)) * a y := by
    rw [Finset.mul_sum]
    calc ∑ y ∈ s₀, (1 - (M : ℝ) / (L : ℝ)) * a y
        ≤ ∑ y ∈ s₀, (1 - (y.natAbs : ℝ) / (L : ℝ)) * a y := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hle : (y.natAbs : ℝ) ≤ (M : ℝ) := by
            have := Finset.le_sup (f := Int.natAbs) hy
            exact_mod_cast (by omega : y.natAbs ≤ M)
          have hdiv : (y.natAbs : ℝ) / (L : ℝ) ≤ (M : ℝ) / (L : ℝ) :=
            div_le_div_of_nonneg_right hle hL_pos.le
          exact mul_le_mul_of_nonneg_right (by linarith) (ha_nn y)
      _ ≤ ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (1 - (y.natAbs : ℝ) / (L : ℝ)) * a y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hs₀_sub (fun y hy _ => ?_)
          have hlt : y.natAbs < L := by rw [Finset.mem_Ioo] at hy; omega
          have hdiv : (y.natAbs : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hlt.le)
          exact mul_nonneg (by linarith) (ha_nn y)
  have hs₀_close : S - ε / 2 < ∑ y ∈ s₀, a y := by
    have := hs₀ s₀ le_rfl
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hs₀_le_S : ∑ y ∈ s₀, a y ≤ S := ha_sum.sum_le_tsum s₀ (fun y _ => ha_nn y)
  have hML : (M : ℝ) / (L : ℝ) * S < ε / 2 := by
    have hL_gt : (M : ℝ) * (S + 1) / (ε / 2) < (L : ℝ) :=
      lt_of_lt_of_le hL₀ (by exact_mod_cast (by omega : L₀ ≤ L))
    have h1 : (M : ℝ) * (S + 1) < (L : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hL_gt
    have h2 : (M : ℝ) * S < (L : ℝ) * (ε / 2) := by nlinarith [show (0 : ℝ) < (M : ℝ) by positivity]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL_pos]; linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  have hML_s₀ : (M : ℝ) / (L : ℝ) * (∑ y ∈ s₀, a y) ≤ (M : ℝ) / (L : ℝ) * S :=
    mul_le_mul_of_nonneg_left hs₀_le_S (by positivity)
  linarith

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  constructor
  · have h := Real.add_one_le_exp x
    have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have h1 : (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h hexp.le
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hmul] at h1
    have h2 : (x + 1) * Real.exp (-x) = x * Real.exp (-x) + Real.exp (-x) := by ring
    linarith
  · have h := Real.add_one_le_exp (-x)
    linarith

private lemma tendsto_m0Lat_scaled (inp : PublishedZeroFieldInputs) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) atTop (𝓝 M0) := by
  have hkappa : Tendsto kappaR atTop (𝓝 kappa) := lem_2_4.1
  have hRw : Tendsto (fun R : ℕ => (R : ℝ) * (2 * aScale R * kappaR R)) atTop
      (𝓝 (8 * Real.sqrt 2)) := by
    have heq : ∀ᶠ (R : ℕ) in atTop,
        (R : ℝ) * (2 * aScale R * kappaR R) = 2 * Real.sqrt 2 * kappaR R := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      unfold aScale
      field_simp [hR_pos.ne']
    have hlim : Tendsto (fun R : ℕ => 2 * Real.sqrt 2 * kappaR R) atTop
        (𝓝 (2 * Real.sqrt 2 * kappa)) := hkappa.const_mul (2 * Real.sqrt 2)
    have hval : 2 * Real.sqrt 2 * kappa = 8 * Real.sqrt 2 := by unfold kappa; ring
    rw [hval] at hlim
    exact hlim.congr' (heq.mono fun _ h => h.symm)
  have hw0 : Tendsto (fun R : ℕ => 2 * aScale R * kappaR R) atTop (𝓝 (0 : ℝ)) := by
    have hinv : Tendsto (fun R : ℕ => ((R : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hRw.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    field_simp [hR_pos.ne']
  have hR_one_sub : Tendsto (fun R : ℕ => (R : ℝ) * (1 - kLat R ^ 2)) atTop
      (𝓝 (8 * Real.sqrt 2)) := by
    have hlow : Tendsto (fun R : ℕ =>
        ((R : ℝ) * (2 * aScale R * kappaR R)) * Real.exp (-(2 * aScale R * kappaR R))) atTop
        (𝓝 (8 * Real.sqrt 2)) := by
      have hexp : Tendsto (fun R : ℕ => Real.exp (-(2 * aScale R * kappaR R))) atTop (𝓝 (1 : ℝ)) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (by simpa using hw0.neg)
      simpa using hRw.mul hexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hRw ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have hk := kLat_pos_lt_one hR
      have ha_pos : 0 < aScale R := by unfold aScale; positivity
      have hk_eq : kLat R ^ 2 = Real.exp (-(2 * aScale R * kappaR R)) := by
        unfold kappaR
        have h1 : -(2 * aScale R * (1 / aScale R * Real.log (1 / kLat R))) =
            2 * Real.log (kLat R) := by
          rw [show (1 : ℝ) / kLat R = (kLat R)⁻¹ from one_div (kLat R), Real.log_inv]
          field_simp [ha_pos.ne']
        rw [h1, show (2 : ℝ) * Real.log (kLat R) = Real.log (kLat R) + Real.log (kLat R) by ring,
          Real.exp_add, Real.exp_log hk.1, sq]
      have hw_nn : 0 ≤ 2 * aScale R * kappaR R := by
        unfold kappaR
        have hlog_pos : 0 < Real.log (1 / kLat R) :=
          Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr hk)
        positivity
      rw [hk_eq]
      have hb := (one_sub_exp_neg_bounds hw_nn).1
      nlinarith [hR_pos]
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have hk := kLat_pos_lt_one hR
      have ha_pos : 0 < aScale R := by unfold aScale; positivity
      have hk_eq : kLat R ^ 2 = Real.exp (-(2 * aScale R * kappaR R)) := by
        unfold kappaR
        have h1 : -(2 * aScale R * (1 / aScale R * Real.log (1 / kLat R))) =
            2 * Real.log (kLat R) := by
          rw [show (1 : ℝ) / kLat R = (kLat R)⁻¹ from one_div (kLat R), Real.log_inv]
          field_simp [ha_pos.ne']
        rw [h1, show (2 : ℝ) * Real.log (kLat R) = Real.log (kLat R) + Real.log (kLat R) by ring,
          Real.exp_add, Real.exp_log hk.1, sq]
      have hw_nn : 0 ≤ 2 * aScale R * kappaR R := by
        unfold kappaR
        have hlog_pos : 0 < Real.log (1 / kLat R) :=
          Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr hk)
        positivity
      rw [hk_eq]
      have hb := (one_sub_exp_neg_bounds hw_nn).2
      nlinarith [hR_pos]
  have hrpow : Tendsto (fun R : ℕ => ((R : ℝ) * (1 - kLat R ^ 2)) ^ (1 / 8 : ℝ)) atTop (𝓝 M0) := by
    unfold M0
    have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / 8 : ℝ)) (8 * Real.sqrt 2) :=
      Real.continuousAt_rpow_const (8 * Real.sqrt 2) (1 / 8 : ℝ) (Or.inl (by positivity))
    exact hcont.tendsto.comp hR_one_sub
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hk := kLat_pos_lt_one hR
  have h1k_nn : 0 ≤ 1 - kLat R ^ 2 := by nlinarith [hk.1, hk.2]
  have hm2 : m0Lat R ^ 2 = (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) := (lem_2_3 inp R 1 hR le_rfl).1
  have hm_eq : m0Lat R = (1 - kLat R ^ 2) ^ (1 / 8 : ℝ) := by
    have hnn := m0Lat_nonneg R
    have hsq : ((1 - kLat R ^ 2) ^ (1 / 8 : ℝ)) ^ 2 = m0Lat R ^ 2 := by
      rw [hm2, ← Real.rpow_natCast ((1 - kLat R ^ 2) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul h1k_nn]
      norm_num
    nlinarith [Real.rpow_nonneg h1k_nn (1 / 8 : ℝ)]
  rw [Real.mul_rpow hR_nn h1k_nn, hm_eq]

/-- Deduced from `CIM` Thm 1.1 + `PartFour` §5 continuity +
Griffiths squeeze (`cim_griffiths_squeeze_thm`) + `tendsto_m0Lat_scaled`. -/
lemma cim_scaling_limit_thm (inp : PublishedZeroFieldInputs) (x : ℝ × ℝ) (hx : x ≠ (0, 0))
    (xR : ℕ → Site)
    (hx1 : Tendsto (fun R : ℕ => ((xR R).1 : ℝ) / (R : ℝ)) atTop (𝓝 x.1))
    (hx2 : Tendsto (fun R : ℕ => ((xR R).2 : ℝ) / (R : ℝ)) atTop (𝓝 x.2)) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (xR R)) atTop
      (𝓝 (inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))) := by
  have h := pair_limit_of_squeeze (-2) M0 m0Lat twoPt0Lat
    (fun R m' y => LatticeGibbs.state (LatticeGibbs.Planar.J (inp.betaCIM R m')) .plus (fun _ => 0)
      (fun σ => LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord y σ))
    inp.G0Full (tendsto_m0Lat_scaled inp) inp.G0Full_cont inp.cim_full_limit
    (fun ε hε => cim_griffiths_squeeze_thm inp hε) x hx xR hx1 hx2
  simpa only [cov0Lat_def, PublishedZeroFieldInputs.G0Radial] using h

private lemma tsum_ge_two_le_sq_mul_exp {e : ℕ → ℝ} {w : ℝ}
    (he0 : e 0 = 0) (he1 : e 1 = w) (hw : 0 ≤ w)
    (hbnd : ∀ j : ℕ, 1 ≤ j → 0 ≤ e j ∧ e j ≤ w ^ j / (Nat.factorial j : ℝ))
    (hsum : Summable e) :
    0 ≤ (∑' j : ℕ, e j) - w ∧ (∑' j : ℕ, e j) - w ≤ w ^ 2 * Real.exp w := by
  have hsplit1 : ∑' j : ℕ, e j = e 0 + ∑' j : ℕ, e (j + 1) := hsum.tsum_eq_zero_add
  have hsum1 : Summable (fun j : ℕ => e (j + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hsplit2 : ∑' j : ℕ, e (j + 1) = e 1 + ∑' k : ℕ, e (k + 2) := hsum1.tsum_eq_zero_add
  have hsum2 : Summable (fun k : ℕ => e (k + 2)) := (summable_nat_add_iff 2).mpr hsum
  have hdiff : (∑' j : ℕ, e j) - w = ∑' k : ℕ, e (k + 2) := by
    rw [hsplit1, he0, zero_add, hsplit2, he1]; ring
  rw [hdiff]
  constructor
  · exact tsum_nonneg (fun k => (hbnd (k + 2) (by omega)).1)
  · have hmaj_sum : Summable (fun k : ℕ => w ^ 2 * (w ^ k / (Nat.factorial k : ℝ))) :=
      (hasSum_exp_div_factorial w).summable.mul_left (w ^ 2)
    have hmaj_eq : ∑' k : ℕ, w ^ 2 * (w ^ k / (Nat.factorial k : ℝ)) = w ^ 2 * Real.exp w := by
      rw [tsum_mul_left, (hasSum_exp_div_factorial w).tsum_eq]
    rw [← hmaj_eq]
    refine hsum2.tsum_le_tsum (fun k => ?_) hmaj_sum
    have hle := (hbnd (k + 2) (by omega)).2
    have hfact : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hpow : w ^ (k + 2) = w ^ 2 * w ^ k := by ring
    rw [hpow] at hle
    calc e (k + 2) ≤ w ^ 2 * w ^ k / (Nat.factorial (k + 2) : ℝ) := hle
      _ ≤ w ^ 2 * w ^ k / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hfact_pos hfact
      _ = w ^ 2 * (w ^ k / (Nat.factorial k : ℝ)) := by ring

private lemma twoWallE_nonneg {κv r : ℝ} : 0 ≤ twoWallE κv r := by
  unfold twoWallE
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg measurableSet_Ioi (fun _ _ => ?_)
  refine setIntegral_nonneg measurableSet_Ioi (fun _ _ => ?_)
  positivity

private lemma twoWallE_rescale {κv r c : ℝ} (hc : 0 < c) :
    twoWallE κv r = twoWallE (κv / c) (c * r) := by
  unfold twoWallE
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun θ₁ _ => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun θ₂ _ => ?_)
  congr 1; congr 1
  field_simp [hc.ne']

private lemma twoWallE_anti_prod {κ₁ r₁ κ₂ r₂ : ℝ} (hκ₁ : 0 < κ₁) (hr₁ : 0 < r₁)
    (hle : κ₁ * r₁ ≤ κ₂ * r₂) :
    twoWallE κ₂ r₂ ≤ twoWallE κ₁ r₁ := by
  have hκ₂r₂ : 0 < κ₂ * r₂ := lt_of_lt_of_le (mul_pos hκ₁ hr₁) hle
  have hres : ∀ κv r : ℝ, twoWallE κv r = twoWallE 1 (κv * r) := fun κv r => by
    unfold twoWallE; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun _ _ => ?_)
    refine setIntegral_congr_fun measurableSet_Ioi (fun _ _ => ?_)
    congr 1; congr 1; ring
  rw [hres κ₂ r₂, hres κ₁ r₁, (lem_2_5 one_pos).1 (κ₂ * r₂) hκ₂r₂, (lem_2_5 one_pos).1 (κ₁ * r₁) (mul_pos hκ₁ hr₁)]
  have hint : ∀ w : ℝ, 0 < w →
      IntegrableOn (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * w) *
        ((2 / Real.pi) * (Real.sqrt (s ^ 2 - (2 * (1 : ℝ)) ^ 2) / s ^ 2)))
        (Set.Ici (2 * (1 : ℝ))) volume := by
    intro w hw
    have hK_meas : Measurable (fun s : ℝ => besselK0 (s * w)) := by
      unfold besselK0
      have hsm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-(p.1 * w) * Real.cosh p.2)) :=
        (by fun_prop : Measurable _).stronglyMeasurable
      exact (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
    have hint_exp : IntegrableOn (fun s : ℝ => Real.exp (-w * s)) (Set.Ici (2 * (1 : ℝ))) volume := by
      rw [mul_one, IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact integrableOn_exp_mul_Ioi (by linarith : -w < 0) 2
    refine Integrable.mono' (hint_exp.const_mul (Real.sqrt Real.pi * (1 / Real.pi ^ 2) * (2 * w) ^ (-(1 / 2 : ℝ)))) ?_ ?_
    · exact (by fun_prop : Measurable _).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun s hs => ?_))
      have hs2 : (2 : ℝ) ≤ s := by simpa using hs
      have hsw_pos : 0 < s * w := by positivity
      have hK_nn : 0 ≤ besselK0 (s * w) := (besselK0_pos hsw_pos).le
      rw [Real.norm_of_nonneg (by positivity)]
      have hKb := besselK0_le_sqrt_rpow hsw_pos
      have hsqrt_le : Real.sqrt (s ^ 2 - (2 * (1 : ℝ)) ^ 2) / s ^ 2 ≤ 1 := by
        have h1 : Real.sqrt (s ^ 2 - (2 * (1 : ℝ)) ^ 2) ≤ s := by
          calc Real.sqrt (s ^ 2 - (2 * (1 : ℝ)) ^ 2) ≤ Real.sqrt (s ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = s := Real.sqrt_sq (by linarith)
        rw [div_le_one (by positivity)]
        nlinarith
      have hrpow_le : (s * w) ^ (-(1 / 2 : ℝ)) ≤ (2 * w) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
      calc (1 / (2 * Real.pi)) * besselK0 (s * w) *
            ((2 / Real.pi) * (Real.sqrt (s ^ 2 - (2 * (1 : ℝ)) ^ 2) / s ^ 2))
          ≤ (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (s * w) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * w))) *
            ((2 / Real.pi) * 1) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hKb (by positivity))
                (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by positivity) (by positivity)
        _ ≤ (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (2 * w) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * w))) *
            ((2 / Real.pi) * 1) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (by positivity))
                (by positivity)) (by positivity)
        _ = Real.sqrt Real.pi * (1 / Real.pi ^ 2) * (2 * w) ^ (-(1 / 2 : ℝ)) * Real.exp (-w * s) := by
              rw [show -(s * w) = -w * s by ring]; ring
  refine setIntegral_mono_on (hint _ hκ₂r₂) (hint _ (mul_pos hκ₁ hr₁)) measurableSet_Ici (fun s hs => ?_)
  have hs2 : (2 : ℝ) ≤ s := by simpa using hs
  have hs_pos : 0 < s := by linarith
  have hKb : besselK0 (s * (κ₂ * r₂)) ≤ besselK0 (s * (κ₁ * r₁)) :=
    besselK0_anti (mul_pos hs_pos (mul_pos hκ₁ hr₁)) (mul_le_mul_of_nonneg_left hle hs_pos.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKb (by positivity)) (by positivity)

/-- The two-wall upper bound in the proof of Proposition 2.1 is equation (2.6).
`0 ≤ G_0(r) - M_0^2 E(4, r) ≤ M_0^2 E(4, r)^2 exp(E(4, r)) ≤ C r^{-4} e^{-2 μ r}` for `r ≥ 1`. -/
theorem zero_two_wall_diff (inp : PublishedZeroFieldInputs) :
    (∀ r : ℝ, 0 < r →
      0 ≤ inp.G0Radial r - M0 ^ 2 * twoWallE kappa r ∧
      inp.G0Radial r - M0 ^ 2 * twoWallE kappa r ≤
        M0 ^ 2 * twoWallE kappa r ^ 2 * Real.exp (twoWallE kappa r)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      inp.G0Radial r - M0 ^ 2 * twoWallE kappa r ≤ C * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := by
  have hm0_lim : Tendsto (fun R : ℕ => ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2) atTop (𝓝 (M0 ^ 2)) :=
    (tendsto_m0Lat_scaled inp).pow 2
  have hpart1 : ∀ r : ℝ, 0 < r →
      0 ≤ inp.G0Radial r - M0 ^ 2 * twoWallE kappa r ∧
      inp.G0Radial r - M0 ^ 2 * twoWallE kappa r ≤
        M0 ^ 2 * twoWallE kappa r ^ 2 * Real.exp (twoWallE kappa r) := by
    intro r hr
    let NR : ℕ → ℕ := fun R => max 1 (Nat.floor (r / aScale R))
    have hNR_ge1 : ∀ R, 1 ≤ NR R := fun R => le_max_left _ _
    have ha_tendsto : Tendsto aScale atTop (𝓝 (0 : ℝ)) := by
      unfold aScale
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.sqrt 2)
    have hdiv_top : Tendsto (fun R : ℕ => r / aScale R) atTop atTop := by
      have heq : ∀ᶠ (R : ℕ) in atTop, r / aScale R = (r / Real.sqrt 2) * (R : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        unfold aScale; field_simp [hR_pos.ne']
      refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hNR_mul_a : Tendsto (fun R : ℕ => (NR R : ℝ) * aScale R) atTop (𝓝 r) := by
      have hlow : Tendsto (fun R : ℕ => r - aScale R) atTop (𝓝 r) := by
        simpa using tendsto_const_nhds.sub ha_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ), hdiv_top.eventually_ge_atTop (2 : ℝ)] with R hR hge
        have ha_pos : 0 < aScale R := by unfold aScale; positivity
        have hfl_ge : 1 ≤ Nat.floor (r / aScale R) := Nat.le_floor (by norm_cast; linarith)
        have hNR_eq : NR R = Nat.floor (r / aScale R) := max_eq_right hfl_ge
        rw [hNR_eq]
        have hlt : r / aScale R - 1 < (Nat.floor (r / aScale R) : ℝ) := by
          linarith [Nat.lt_floor_add_one (r / aScale R)]
        have := mul_lt_mul_of_pos_right hlt ha_pos
        rw [sub_mul, one_mul, div_mul_cancel₀ _ ha_pos.ne'] at this
        exact this.le
      · filter_upwards [eventually_ge_atTop (1 : ℕ), hdiv_top.eventually_ge_atTop (2 : ℝ)] with R hR hge
        have ha_pos : 0 < aScale R := by unfold aScale; positivity
        have hfl_ge : 1 ≤ Nat.floor (r / aScale R) := Nat.le_floor (by norm_cast; linarith)
        have hNR_eq : NR R = Nat.floor (r / aScale R) := max_eq_right hfl_ge
        rw [hNR_eq]
        have hle : (Nat.floor (r / aScale R) : ℝ) ≤ r / aScale R := Nat.floor_le (by positivity)
        have := mul_le_mul_of_nonneg_right hle ha_pos.le
        rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
    have hNR_div_R : Tendsto (fun R : ℕ => (NR R : ℝ) / (R : ℝ)) atTop (𝓝 (r / Real.sqrt 2)) := by
      have h := hNR_mul_a.div_const (Real.sqrt 2)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      unfold aScale; field_simp [hR_pos.ne']
    have hx_ne : ((r / Real.sqrt 2, r / Real.sqrt 2) : ℝ × ℝ) ≠ (0, 0) := by
      intro h; have h1 := congrArg Prod.fst h; simp only at h1
      have : 0 < r / Real.sqrt 2 := by positivity
      linarith
    have hx_norm : Real.sqrt ((r / Real.sqrt 2) ^ 2 + (r / Real.sqrt 2) ^ 2) = r := by
      have hsq : (r / Real.sqrt 2) ^ 2 + (r / Real.sqrt 2) ^ 2 = r ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hsq, Real.sqrt_sq hr.le]
    have hcov_lim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (NR R, NR R))
        atTop (𝓝 (inp.G0Radial r)) := by
      have h := cim_scaling_limit_thm inp (r / Real.sqrt 2, r / Real.sqrt 2) hx_ne
        (fun R => ((NR R : ℤ), (NR R : ℤ)))
        (by simpa using hNR_div_R) (by simpa using hNR_div_R)
      simpa [hx_norm] using h
    have he1_lim : Tendsto (fun R : ℕ => e1Diag R (NR R)) atTop (𝓝 (twoWallE kappa r)) :=
      lem_2_4.2.2 r hr NR hNR_mul_a
    have hdiff_lim : Tendsto (fun R : ℕ =>
        (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (NR R, NR R) -
          ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * e1Diag R (NR R)) atTop
        (𝓝 (inp.G0Radial r - M0 ^ 2 * twoWallE kappa r)) :=
      hcov_lim.sub (hm0_lim.mul he1_lim)
    have hrhs_lim : Tendsto (fun R : ℕ =>
        ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * e1Diag R (NR R) ^ 2 * Real.exp (e1Diag R (NR R)))
        atTop (𝓝 (M0 ^ 2 * twoWallE kappa r ^ 2 * Real.exp (twoWallE kappa r))) :=
      (hm0_lim.mul (he1_lim.pow 2)).mul (Real.continuous_exp.continuousAt.tendsto.comp he1_lim)
    have hev : ∀ᶠ (R : ℕ) in atTop,
        0 ≤ (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (NR R, NR R) -
          ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * e1Diag R (NR R) ∧
        (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (NR R, NR R) -
          ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * e1Diag R (NR R) ≤
          ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * e1Diag R (NR R) ^ 2 * Real.exp (e1Diag R (NR R)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      obtain ⟨_, e, he0, he1, hbnd, hsum, hcov_eq⟩ := lem_2_3 inp R (NR R) hR (hNR_ge1 R)
      have he1_nn : 0 ≤ e1Diag R (NR R) := by
        have := (hbnd 1 le_rfl).1; rwa [he1] at this
      have hts := tsum_ge_two_le_sq_mul_exp he0 he1 he1_nn hbnd hsum
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      have hR_pow : ((R : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (R : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hR_nn]; norm_num
      have hfac : (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (NR R, NR R) -
          ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * e1Diag R (NR R) =
          ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2 * ((∑' j : ℕ, e j) - e1Diag R (NR R)) := by
        rw [hcov_eq, mul_pow, hR_pow]; ring
      rw [hfac]
      exact ⟨mul_nonneg (sq_nonneg _) hts.1,
        by
          have := mul_le_mul_of_nonneg_left hts.2 (sq_nonneg ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R))
          linarith⟩
    exact ⟨ge_of_tendsto hdiff_lim (hev.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hdiff_lim hrhs_lim (hev.mono fun _ h => h.2)⟩
  refine ⟨hpart1, ?_⟩
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  obtain ⟨CE, hCE_pos, hCE⟩ := (lem_2_5 hκ_pos).2
  refine ⟨M0 ^ 2 * CE ^ 2 * Real.exp CE + 1, by positivity, ?_⟩
  intro r hr
  have hr_pos : 0 < r := by linarith
  have hE_bnd := hCE r (by linarith)
  have hE_le_CE : twoWallE kappa r ≤ CE := by
    have h1 : r ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
    have h2 : Real.exp (-(2 * kappa) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold kappa; linarith)
    calc twoWallE kappa r ≤ CE * r ^ (-2 : ℝ) * Real.exp (-(2 * kappa) * r) := hE_bnd
      _ ≤ CE * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hCE_pos.le) h2 (by positivity) (by positivity)
      _ = CE := by ring
  have h2k : 2 * kappa = mu := rfl
  have hE_sq : twoWallE kappa r ^ 2 ≤ CE ^ 2 * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := by
    have hnn := twoWallE_nonneg (κv := kappa) (r := r)
    calc twoWallE kappa r ^ 2
        ≤ (CE * r ^ (-2 : ℝ) * Real.exp (-(2 * kappa) * r)) ^ 2 :=
          pow_le_pow_left₀ hnn hE_bnd 2
      _ = CE ^ 2 * (r ^ (-2 : ℝ)) ^ 2 * (Real.exp (-mu * r)) ^ 2 := by rw [h2k]; ring
      _ = CE ^ 2 * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := by
          rw [← Real.rpow_natCast (r ^ (-2 : ℝ)) 2, ← Real.rpow_mul hr_pos.le,
            ← Real.exp_nat_mul]
          congr 2 <;> norm_num <;> ring
  have hle1 := (hpart1 r hr_pos).2
  calc inp.G0Radial r - M0 ^ 2 * twoWallE kappa r
      ≤ M0 ^ 2 * twoWallE kappa r ^ 2 * Real.exp (twoWallE kappa r) := hle1
    _ ≤ M0 ^ 2 * (CE ^ 2 * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r)) * Real.exp CE := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hE_sq (sq_nonneg M0))
          (Real.exp_le_exp.mpr hE_le_CE) (by positivity) (by positivity)
    _ = (M0 ^ 2 * CE ^ 2 * Real.exp CE) * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := by ring
    _ ≤ (M0 ^ 2 * CE ^ 2 * Real.exp CE + 1) * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := by
        have : 0 ≤ r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := by positivity
        nlinarith

private lemma siteNorm_ge_one {y : Site} (hy : y ≠ (0, 0)) : 1 ≤ siteNorm y := by
  unfold siteNorm
  have h1 : (1 : ℝ) ≤ (y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2 := by
    by_contra hlt
    push_neg at hlt
    have h1' : y.1 ^ 2 + y.2 ^ 2 < 1 := by exact_mod_cast hlt
    have hsq1 : 0 ≤ y.1 ^ 2 := sq_nonneg y.1
    have hsq2 : 0 ≤ y.2 ^ 2 := sq_nonneg y.2
    have hz1 : y.1 = 0 := by nlinarith
    have hz2 : y.2 = 0 := by nlinarith
    exact hy (Prod.ext hz1 hz2)
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1

private lemma siteNorm_le_l1 (y : Site) :
    siteNorm y ≤ (y.1.natAbs : ℝ) + (y.2.natAbs : ℝ) := by
  unfold siteNorm
  have h1 : (y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2 ≤ ((y.1.natAbs : ℝ) + (y.2.natAbs : ℝ)) ^ 2 := by
    have ha : (y.1 : ℝ) ^ 2 = (y.1.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs (y.1 : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; norm_cast
    have hb : (y.2 : ℝ) ^ 2 = (y.2.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs (y.2 : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; norm_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) y.1.natAbs, Nat.cast_nonneg (α := ℝ) y.2.natAbs]
  calc Real.sqrt ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2)
      ≤ Real.sqrt (((y.1.natAbs : ℝ) + (y.2.natAbs : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = (y.1.natAbs : ℝ) + (y.2.natAbs : ℝ) := Real.sqrt_sq (by positivity)

private lemma exists_pos_lower_kappaR : ∃ κmin : ℝ, 0 < κmin ∧ ∀ R : ℕ, 1 ≤ R → κmin ≤ kappaR R := by
  have hlim : Tendsto kappaR atTop (𝓝 kappa) := lem_2_4.1
  have hev : ∀ᶠ (R : ℕ) in atTop, 2 ≤ kappaR R := by
    have := hlim.eventually (Ici_mem_nhds (by unfold kappa; norm_num : (2 : ℝ) < kappa))
    exact this
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R0, hR0⟩ := hev
  have hpos : ∀ R : ℕ, 1 ≤ R → 0 < kappaR R := by
    intro R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hk := kLat_pos_lt_one hR
    unfold kappaR aScale
    have hlog : 0 < Real.log (1 / kLat R) :=
      Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr hk)
    positivity
  let S : Finset ℕ := Finset.Ico 1 (max 2 R0)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let m0 : ℝ := S.inf' hS_ne kappaR
  have hm0_pos : 0 < m0 := by
    rw [Finset.lt_inf'_iff]
    intro R hR
    exact hpos R (Finset.mem_Ico.mp hR).1
  refine ⟨min 2 m0, lt_min (by norm_num) hm0_pos, ?_⟩
  intro R hR
  by_cases hlt : R < max 2 R0
  · exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hR, hlt⟩))
  · exact le_trans (min_le_left _ _) (hR0 R (by omega))

private lemma exists_upper_m0Lat_scaled (inp : PublishedZeroFieldInputs) :
    ∃ Mmax : ℝ, 0 < Mmax ∧ ∀ R : ℕ, 1 ≤ R → (R : ℝ) ^ (1 / 4 : ℝ) * m0Lat R ^ 2 ≤ Mmax := by
  have hlim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * m0Lat R ^ 2) atTop (𝓝 (M0 ^ 2)) := by
    have h := (tendsto_m0Lat_scaled inp).pow 2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg R)]
    norm_num
  have hev := hlim.eventually (Iic_mem_nhds (by linarith : M0 ^ 2 < M0 ^ 2 + 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R0, hR0⟩ := hev
  let S : Finset ℕ := Finset.Ico 1 (max (2 : ℕ) R0)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let M1 : ℝ := S.sup' hS_ne (fun R => (R : ℝ) ^ (1 / 4 : ℝ) * m0Lat R ^ 2)
  refine ⟨max (M0 ^ 2 + 1) (max M1 1), by positivity, ?_⟩
  intro R hR
  by_cases hlt : R < max (2 : ℕ) R0
  · exact le_trans (Finset.le_sup' (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * m0Lat R ^ 2)
      (Finset.mem_Ico.mpr ⟨hR, hlt⟩)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hR0 R (by omega)) (le_max_left _ _)

private lemma uniform_lattice_and_G0_bounds (inp : PublishedZeroFieldInputs) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (R : ℕ) (y : Site), 1 ≤ R → y ≠ (0, 0) →
        (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y ≤
          C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ))) ∧
      (∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ C * r ^ (-2 : ℝ) * Real.exp (-mu * r)) ∧
      (∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ C * Real.exp (-mu * r)) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ inp.G0Radial r ∧
        inp.G0Radial r ≤ C * r ^ (-(1 / 4 : ℝ)) * Real.exp (-c * r))) ∧
    AntitoneOn inp.G0Radial (Set.Ioi (0 : ℝ)) := by
  -- 1. Continuum bounds from `zero_two_wall_diff` and `lem_2_5`
  obtain ⟨hdiff_all, Cdiff, hCdiff_pos, hdiff_decay⟩ := zero_two_wall_diff inp
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  obtain ⟨CE, hCE_pos, hCE⟩ := (lem_2_5 hκ_pos).2
  set Ccont : ℝ := Cdiff + M0 ^ 2 * CE
  have hCcont_pos : 0 < Ccont := by positivity
  have hG0_r2 : ∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ Ccont * r ^ (-2 : ℝ) * Real.exp (-mu * r) := by
    intro r hr
    have h1 := hdiff_decay r hr
    have h2 := hCE r (by linarith)
    have h2k : 2 * kappa = mu := rfl
    rw [h2k] at h2
    have hr4 : r ^ (-4 : ℝ) ≤ r ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    have hexp2 : Real.exp (-2 * mu * r) ≤ Real.exp (-mu * r) :=
      Real.exp_le_exp.mpr (by unfold mu kappa; linarith)
    have h1' : inp.G0Radial r - M0 ^ 2 * twoWallE kappa r ≤ Cdiff * r ^ (-2 : ℝ) * Real.exp (-mu * r) :=
      calc inp.G0Radial r - M0 ^ 2 * twoWallE kappa r
          ≤ Cdiff * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) := h1
        _ ≤ Cdiff * r ^ (-2 : ℝ) * Real.exp (-mu * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr4 hCdiff_pos.le) hexp2 (by positivity) (by positivity)
    have h2' : M0 ^ 2 * twoWallE kappa r ≤ M0 ^ 2 * CE * r ^ (-2 : ℝ) * Real.exp (-mu * r) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg M0); linarith
    dsimp [Ccont]; linarith
  have hG0_exp : ∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ Ccont * Real.exp (-mu * r) := by
    intro r hr
    have hr2 : r ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
    calc inp.G0Radial r ≤ Ccont * r ^ (-2 : ℝ) * Real.exp (-mu * r) := hG0_r2 r hr
      _ ≤ Ccont * 1 * Real.exp (-mu * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hCcont_pos.le) (by positivity)
      _ = Ccont * Real.exp (-mu * r) := by ring
  -- 2. Uniform lattice bound (2.1)
  obtain ⟨Csd, hCsd_pos, hsd⟩ := inp.short_dist_bound
  obtain ⟨κmin, hκmin_pos, hκmin⟩ := exists_pos_lower_kappaR
  obtain ⟨Mmax, hMmax_pos, hMmax⟩ := exists_upper_m0Lat_scaled inp
  obtain ⟨CE2, hCE2_pos, hCE2⟩ := (lem_2_5 (half_pos hκmin_pos)).2
  set c : ℝ := κmin * (Real.sqrt 2 / 2)
  have hc_pos : 0 < c := by positivity
  set Emax : ℝ := CE2 * (1 / 2 : ℝ) ^ (-2 : ℝ)
  have hEmax_pos : 0 < Emax := by positivity
  set Cfar : ℝ := Mmax * Real.exp Emax * CE2 * (Real.sqrt 2 / 2) ^ (-2 : ℝ)
  set Csmall : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (4 * c)
  set Cshort : ℝ := Csd * Real.exp c
  set C : ℝ := max (max Ccont Cshort) (max Cfar Csmall)
  have hC_pos : 0 < C := lt_of_lt_of_le hCcont_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlat : ∀ (R : ℕ) (y : Site), 1 ≤ R → y ≠ (0, 0) →
      (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y ≤
        C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) := by
    intro R y hR hy
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hny_ge1 : 1 ≤ siteNorm y := siteNorm_ge_one hy
    have hny_pos : 0 < siteNorm y := by linarith
    by_cases hleR : siteNorm y ≤ (R : ℝ)
    · -- Short distance `|y| ≤ R`
      have hcov_le : cov0Lat R y ≤ twoPt0Lat R y := by
        rw [cov0Lat_def]; linarith [sq_nonneg (m0Lat R)]
      have h1 : twoPt0Lat R y ≤ Csd * (siteNorm y) ^ (-(1 / 4 : ℝ)) := hsd R y hR hy hleR
      have hexp : Real.exp (-c) ≤ Real.exp (-c * siteNorm y / (R : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [show -c * siteNorm y / (R : ℝ) = -c * (siteNorm y / (R : ℝ)) by ring]
        have hdiv_le : siteNorm y / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr hleR
        nlinarith
      have hpow : (R : ℝ) ^ (1 / 4 : ℝ) * (siteNorm y) ^ (-(1 / 4 : ℝ)) =
          ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hR_pos.le hny_pos.le, Real.rpow_neg hny_pos.le]
        exact (div_eq_mul_inv _ _).symm
      have hC_ge : Cshort ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y
          ≤ (R : ℝ) ^ (1 / 4 : ℝ) * (Csd * (siteNorm y) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans hcov_le h1) (by positivity)
        _ = Csd * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) := by rw [← hpow]; ring
        _ = Cshort * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c) := by
            dsimp [Cshort]; rw [mul_assoc, mul_comm (((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ)), ← mul_assoc,
              mul_assoc Csd, ← Real.exp_add]; simp
        _ ≤ C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hexp (by positivity) (by positivity)
    · -- Long distance `|y| > R`
      push_neg at hleR
      set S : ℕ := y.1.natAbs + y.2.natAbs
      set N : ℕ := S / 2
      have hS_ge2 : 2 ≤ S := by
        have h1 : (R : ℝ) < (S : ℝ) := lt_of_lt_of_le hleR (by simpa [S] using siteNorm_le_l1 y)
        have h2 : R < S := by exact_mod_cast h1
        omega
      have hN_ge1 : 1 ≤ N := by dsimp [N]; omega
      have hN_le : N ≤ S - N := by dsimp [N]; omega
      have hrefl := diag_reflection_bound_thm R y hN_ge1
      have hanti : cov0Lat R (((S - N : ℕ) : ℤ), ((S - N : ℕ) : ℤ)) ≤ cov0Lat R ((N : ℤ), (N : ℤ)) :=
        diag_antitone_of_clustering R (inp.cov0Lat_diag_tendsto_zero R hR) hN_le
      have hcov_nn : 0 ≤ cov0Lat R y := cov0Lat_nonneg R y
      have hcovN_nn : 0 ≤ cov0Lat R ((N : ℤ), (N : ℤ)) := cov0Lat_nonneg R (N, N)
      have hSN_eq : ((S - N : ℕ) : ℤ) = (y.1.natAbs : ℤ) + (y.2.natAbs : ℤ) - (((y.1.natAbs + y.2.natAbs) / 2 : ℕ) : ℤ) := by
        dsimp [N, S]; omega
      have hcov_le_N : cov0Lat R y ≤ cov0Lat R ((N : ℤ), (N : ℤ)) := by
        have hsq : cov0Lat R y ^ 2 ≤ cov0Lat R ((N : ℤ), (N : ℤ)) ^ 2 :=
          calc cov0Lat R y ^ 2
              ≤ cov0Lat R ((N : ℤ), (N : ℤ)) * cov0Lat R (((S - N : ℕ) : ℤ), ((S - N : ℕ) : ℤ)) := by
                  rw [hSN_eq]; exact hrefl
            _ ≤ cov0Lat R ((N : ℤ), (N : ℤ)) * cov0Lat R ((N : ℤ), (N : ℤ)) :=
                mul_le_mul_of_nonneg_left hanti hcovN_nn
            _ = cov0Lat R ((N : ℤ), (N : ℤ)) ^ 2 := (sq _).symm
        nlinarith
      by_cases hny4 : 4 ≤ siteNorm y
      · -- `|y| ≥ 4` and `|y| > R`
        obtain ⟨_, e, he0, he1, hbnd, hsum, hcovN_eq⟩ := lem_2_3 inp R N hR hN_ge1
        have he1_nn : 0 ≤ e1Diag R N := by
          have := (hbnd 1 le_rfl).1; rwa [he1] at this
        have hsum_le : ∑' j : ℕ, e j ≤ Real.exp (e1Diag R N) - 1 := by
          have h1 := (hasSum_exp_div_factorial (e1Diag R N)).tsum_eq
          have h2 : (∑' j : ℕ, (e1Diag R N) ^ j / (Nat.factorial j : ℝ)) =
              1 + ∑' j : ℕ, (e1Diag R N) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
            rw [(hasSum_exp_div_factorial (e1Diag R N)).summable.tsum_eq_zero_add]; simp
          have h3 : (∑' j : ℕ, e j) = ∑' j : ℕ, e (j + 1) := by
            rw [hsum.tsum_eq_zero_add, he0, zero_add]
          rw [h3, ← h1, h2, add_sub_cancel_left]
          exact ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum
            (fun j => (hbnd (j + 1) (by omega)).2)
            ((summable_nat_add_iff 1).mpr (hasSum_exp_div_factorial (e1Diag R N)).summable)
        have hN_half : siteNorm y / 4 ≤ (N : ℝ) - 1 / 2 := by
          have hS_real : siteNorm y ≤ (S : ℝ) := by simpa [S] using siteNorm_le_l1 y
          have h2N : S ≤ 2 * N + 1 := by dsimp [N]; omega
          have h2N_r : (S : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast h2N
          linarith
        set r0 : ℝ := (Real.sqrt 2 / 4) * (siteNorm y / (R : ℝ))
        have hr0_pos : 0 < r0 := by positivity
        have hr0_le : r0 ≤ ((N : ℝ) - 1 / 2) * aScale R := by
          unfold aScale
          have : r0 = (siteNorm y / 4) * (Real.sqrt 2 / (R : ℝ)) := by dsimp [r0]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hN_half (by positivity)
        have h2r0_ge : 1 / 2 ≤ 2 * r0 := by
          have hgt1 : 1 < siteNorm y / (R : ℝ) := (one_lt_div hR_pos).mpr hleR
          have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          dsimp [r0]; nlinarith
        have he1_le_E : e1Diag R N ≤ twoWallE (κmin / 2) (2 * r0) := by
          calc e1Diag R N
              ≤ twoWallE (kappaR R) (((N : ℝ) - 1 / 2) * aScale R) := lem_2_4.2.1 R N hR hN_ge1
            _ ≤ twoWallE κmin r0 := twoWallE_anti_prod hκmin_pos hr0_pos
                (mul_le_mul (hκmin R hR) hr0_le hr0_pos.le (le_trans hκmin_pos.le (hκmin R hR)))
            _ = twoWallE (κmin / 2) (2 * r0) := twoWallE_rescale (by norm_num : (0 : ℝ) < 2)
        have hE_bnd : twoWallE (κmin / 2) (2 * r0) ≤
            CE2 * (2 * r0) ^ (-2 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) := by
          have h := hCE2 (2 * r0) h2r0_ge
          have harg : -(2 * (κmin / 2)) * (2 * r0) = -c * siteNorm y / (R : ℝ) := by
            dsimp [c, r0]; ring
          rwa [harg] at h
        have he1_le_Emax : e1Diag R N ≤ Emax := by
          have h1 : (2 * r0) ^ (-2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h2r0_ge (by norm_num)
          have h2 : Real.exp (-c * siteNorm y / (R : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [show -c * siteNorm y / (R : ℝ) = -(c * siteNorm y / (R : ℝ)) by ring]; linarith [show 0 < c * siteNorm y / (R : ℝ) by positivity])
          calc e1Diag R N ≤ CE2 * (2 * r0) ^ (-2 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) :=
                le_trans he1_le_E hE_bnd
            _ ≤ CE2 * (1 / 2 : ℝ) ^ (-2 : ℝ) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hCE2_pos.le) h2 (by positivity) (by positivity)
            _ = Emax := by dsimp [Emax]; ring
        have h2r0_pow : (2 * r0) ^ (-2 : ℝ) =
            (Real.sqrt 2 / 2) ^ (-2 : ℝ) * ((R : ℝ) / siteNorm y) ^ (2 : ℝ) := by
          have h1 : 2 * r0 = (Real.sqrt 2 / 2) * (siteNorm y / (R : ℝ)) := by dsimp [r0]; ring
          rw [h1, Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow hny_pos.le hR_pos.le, Real.div_rpow hR_pos.le hny_pos.le,
            Real.rpow_neg hny_pos.le, Real.rpow_neg hR_pos.le]
          field_simp
        have hratio_le : ((R : ℝ) / siteNorm y) ^ (2 : ℝ) ≤ ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) := by
          have hlt1 : (R : ℝ) / siteNorm y ≤ 1 := (div_le_one hny_pos).mpr hleR.le
          exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 (by norm_num)
        have hC_ge : Cfar ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y
            ≤ (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (N, N) :=
              mul_le_mul_of_nonneg_left hcov_le_N (by positivity)
          _ = ((R : ℝ) ^ (1 / 4 : ℝ) * m0Lat R ^ 2) * (∑' j : ℕ, e j) := by
              rw [hcovN_eq]; ring
          _ ≤ Mmax * (Real.exp (e1Diag R N) - 1) :=
              mul_le_mul (hMmax R hR) hsum_le (tsum_nonneg fun j => by
                by_cases hj : j = 0
                · subst hj; rw [he0]
                · exact (hbnd j (Nat.one_le_iff_ne_zero.mpr hj)).1) hMmax_pos.le
          _ ≤ Mmax * (e1Diag R N * Real.exp (e1Diag R N)) :=
              mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp he1_nn) hMmax_pos.le
          _ ≤ Mmax * ((CE2 * (2 * r0) ^ (-2 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ))) * Real.exp Emax) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (le_trans he1_le_E hE_bnd) (Real.exp_le_exp.mpr he1_le_Emax) (by positivity) (by positivity))
                hMmax_pos.le
          _ = Cfar * ((R : ℝ) / siteNorm y) ^ (2 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) := by
              rw [h2r0_pow]; dsimp [Cfar]; ring
          _ ≤ C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hC_ge hratio_le (by positivity) hC_pos.le) (by positivity)
      · -- `R < |y| < 4` (so `1 ≤ R ≤ 3` and `|y| / R < 4`)
        push_neg at hny4
        have hR_le3 : (R : ℝ) ≤ 3 := by
          have : R < 4 := by exact_mod_cast (lt_trans hleR hny4)
          exact_mod_cast (by omega : R ≤ 3)
        have hcov_le1 : cov0Lat R y ≤ 1 := by
          have h1 : cov0Lat R (N, N) ≤ cov0Lat R (0, 0) :=
            diag_antitone_of_clustering R (inp.cov0Lat_diag_tendsto_zero R hR) (Nat.zero_le N)
          have h2 : cov0Lat R (0, 0) ≤ 1 := by
            rw [cov0Lat_def, twoPt0Lat_zero R]
            linarith [sq_nonneg (m0Lat R)]
          linarith
        have hdiv_lt4 : siteNorm y / (R : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hR_pos]
          have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          nlinarith
        have hinv_ge : (1 / 4 : ℝ) ≤ (R : ℝ) / siteNorm y := by
          rw [div_le_div_iff₀ (by norm_num) hny_pos]
          have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          nlinarith
        have hpow_ge : (4 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
            ← one_div]
          exact Real.rpow_le_rpow (by positivity) hinv_ge (by norm_num)
        have hexp_ge : Real.exp (-4 * c) ≤ Real.exp (-c * siteNorm y / (R : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [show -c * siteNorm y / (R : ℝ) = -c * (siteNorm y / (R : ℝ)) by ring]
          nlinarith
        have hC_ge : Csmall ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        have h1 : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hR_pos.le hR_le3 (by norm_num)
        have hprod : Csmall * (4 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-4 * c) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
          dsimp [Csmall]
          have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; norm_num
          have he : Real.exp (4 * c) * Real.exp (-4 * c) = 1 := by
            rw [← Real.exp_add]; simp
          calc (3 : ℝ) ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (4 * c) *
                (4 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-4 * c)
              = (3 : ℝ) ^ (1 / 4 : ℝ) * ((4 : ℝ) ^ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(1 / 4 : ℝ))) *
                (Real.exp (4 * c) * Real.exp (-4 * c)) := by ring
            _ = (3 : ℝ) ^ (1 / 4 : ℝ) := by rw [h4, he]; ring
        calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y
            ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * 1 := mul_le_mul h1 hcov_le1 hcov_nn (by positivity)
          _ = Csmall * (4 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-4 * c) := by rw [mul_one, hprod]
          _ ≤ C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ)) :=
              mul_le_mul (mul_le_mul hC_ge hpow_ge (by positivity) hC_pos.le)
                hexp_ge (by positivity) (by positivity)
  -- 3. Deduce `0 ≤ G0Radial r ≤ C * r^(-1/4) * exp(-c * r)` for all `r > 0`
  have hG0_all : ∀ r : ℝ, 0 < r → 0 ≤ inp.G0Radial r ∧
      inp.G0Radial r ≤ C * r ^ (-(1 / 4 : ℝ)) * Real.exp (-c * r) := by
    intro r hr
    let xR : ℕ → Site := fun R => ((max 1 (Nat.floor (r * (R : ℝ))) : ℤ), 0)
    have hxR_tendsto : Tendsto (fun R : ℕ => ((xR R).1 : ℝ) / (R : ℝ)) atTop (𝓝 r) := by
      have hlow : Tendsto (fun R : ℕ => r - 1 / (R : ℝ)) atTop (𝓝 r) := tendsto_const_sub_inv r
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ),
          (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)] with R hR hge
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        have hfl_ge : 1 ≤ Nat.floor (r * (R : ℝ)) := Nat.le_floor (by norm_cast; linarith)
        have h1 : ((xR R).1 : ℝ) = (Nat.floor (r * (R : ℝ)) : ℝ) := by
          dsimp only [xR]; norm_cast; rw [max_eq_right hfl_ge]
        rw [h1, le_div_iff₀ hR_pos, sub_mul, one_div_mul_cancel hR_pos.ne']
        linarith [Nat.lt_floor_add_one (r * (R : ℝ))]
      · filter_upwards [eventually_ge_atTop (1 : ℕ),
          (Tendsto.const_mul_atTop hr tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)] with R hR hge
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        have hfl_ge : 1 ≤ Nat.floor (r * (R : ℝ)) := Nat.le_floor (by norm_cast; linarith)
        have h1 : ((xR R).1 : ℝ) = (Nat.floor (r * (R : ℝ)) : ℝ) := by
          dsimp only [xR]; norm_cast; rw [max_eq_right hfl_ge]
        rw [h1, div_le_iff₀ hR_pos]
        exact Nat.floor_le (by positivity)
    have hlim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (xR R)) atTop
        (𝓝 (inp.G0Radial r)) := by
      have h := cim_scaling_limit_thm inp (r, 0) (fun h => by linarith [congrArg Prod.fst h]) xR
        hxR_tendsto (by simp [xR])
      simpa [Real.sqrt_sq hr.le] using h
    have hnorm_tendsto : Tendsto (fun R : ℕ => siteNorm (xR R) / (R : ℝ)) atTop (𝓝 r) := by
      refine hxR_tendsto.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      unfold siteNorm
      have h1 : (0 : ℝ) ≤ ((xR R).1 : ℝ) := by
        dsimp only [xR]; positivity
      have hx2 : ((xR R).2 : ℝ) = 0 := by simp [xR]
      rw [hx2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h1]
    have hrhs_lim : Tendsto (fun R : ℕ =>
        C * ((R : ℝ) / siteNorm (xR R)) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm (xR R) / (R : ℝ)))
        atTop (𝓝 (C * r ^ (-(1 / 4 : ℝ)) * Real.exp (-c * r))) := by
      have hinv : Tendsto (fun R : ℕ => (siteNorm (xR R) / (R : ℝ))⁻¹) atTop (𝓝 r⁻¹) :=
        hnorm_tendsto.inv₀ hr.ne'
      have hpow : Tendsto (fun R : ℕ => ((siteNorm (xR R) / (R : ℝ))⁻¹) ^ (1 / 4 : ℝ)) atTop
          (𝓝 (r ^ (-(1 / 4 : ℝ)))) := by
        have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) r⁻¹ :=
          Real.continuousAt_rpow_const r⁻¹ (1 / 4 : ℝ) (Or.inl (inv_pos.mpr hr).ne')
        have hval : (r⁻¹) ^ (1 / 4 : ℝ) = r ^ (-(1 / 4 : ℝ)) := by
          rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le]
        rw [← hval]; exact hcont.tendsto.comp hinv
      have hexp : Tendsto (fun R : ℕ => Real.exp (-c * (siteNorm (xR R) / (R : ℝ)))) atTop
          (𝓝 (Real.exp (-c * r))) :=
        (Real.continuous_exp.tendsto _).comp (hnorm_tendsto.const_mul (-c))
      refine ((hpow.const_mul C).mul hexp).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      rw [inv_div, show -c * (siteNorm (xR R) / (R : ℝ)) = -c * siteNorm (xR R) / (R : ℝ) by ring]
    constructor
    · refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      exact mul_nonneg (by positivity) (cov0Lat_nonneg R (xR R))
    · refine le_of_tendsto_of_tendsto hlim hrhs_lim ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hxne : xR R ≠ (0, 0) := by
        intro h; have := congrArg Prod.fst h; dsimp [xR] at this; omega
      exact hlat R (xR R) hR hxne
  -- 4. Antitonicity of `G0Radial` on `(0, ∞)` via diagonal `diag_antitone`
  have hanti : AntitoneOn inp.G0Radial (Set.Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hr₁_pos : 0 < r₁ := Set.mem_Ioi.mp hr₁
    have hr₂_pos : 0 < r₂ := Set.mem_Ioi.mp hr₂
    let N1 : ℕ → ℕ := fun R => max 1 (Nat.floor (r₁ / aScale R))
    let N2 : ℕ → ℕ := fun R => max 1 (Nat.floor (r₂ / aScale R))
    have hN_le : ∀ R, N1 R ≤ N2 R := fun R =>
      max_le_max le_rfl (Nat.floor_mono (div_le_div_of_nonneg_right hle (by unfold aScale; positivity)))
    have hdiag_lim : ∀ (r : ℝ), 0 < r →
        Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) *
          cov0Lat R ((max 1 (Nat.floor (r / aScale R)) : ℤ), (max 1 (Nat.floor (r / aScale R)) : ℤ)))
          atTop (𝓝 (inp.G0Radial r)) := by
      intro r hr
      have ha_tendsto : Tendsto aScale atTop (𝓝 (0 : ℝ)) := by
        unfold aScale
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.sqrt 2)
      have hdiv_top : Tendsto (fun R : ℕ => r / aScale R) atTop atTop := by
        have heq : ∀ᶠ (R : ℕ) in atTop, r / aScale R = (r / Real.sqrt 2) * (R : ℝ) := by
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
          have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
          unfold aScale; field_simp [hR_pos.ne']
        exact (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop).congr'
          (heq.mono fun _ h => h.symm)
      have hNR_div_R : Tendsto (fun R : ℕ => ((max 1 (Nat.floor (r / aScale R)) : ℕ) : ℝ) / (R : ℝ))
          atTop (𝓝 (r / Real.sqrt 2)) := by
        have hlow : Tendsto (fun R : ℕ => r / Real.sqrt 2 - 1 / (R : ℝ)) atTop (𝓝 (r / Real.sqrt 2)) :=
          tendsto_const_sub_inv (r / Real.sqrt 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℕ), hdiv_top.eventually_ge_atTop (2 : ℝ)] with R hR hge
          have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
          have hfl : 1 ≤ Nat.floor (r / aScale R) := Nat.le_floor (by norm_cast; linarith)
          rw [max_eq_right hfl, le_div_iff₀ hR_pos, sub_mul, one_div_mul_cancel hR_pos.ne']
          have harg : r / aScale R = r / Real.sqrt 2 * (R : ℝ) := by unfold aScale; field_simp [hR_pos.ne']
          rw [← harg]; linarith [Nat.lt_floor_add_one (r / aScale R)]
        · filter_upwards [eventually_ge_atTop (1 : ℕ), hdiv_top.eventually_ge_atTop (2 : ℝ)] with R hR hge
          have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
          have hfl : 1 ≤ Nat.floor (r / aScale R) := Nat.le_floor (by norm_cast; linarith)
          rw [max_eq_right hfl, div_le_iff₀ hR_pos]
          have harg : r / aScale R = r / Real.sqrt 2 * (R : ℝ) := by unfold aScale; field_simp [hR_pos.ne']
          rw [← harg]; exact Nat.floor_le (by positivity)
      have hx_ne : ((r / Real.sqrt 2, r / Real.sqrt 2) : ℝ × ℝ) ≠ (0, 0) := by
        intro h; have := congrArg Prod.fst h; simp only at this; linarith [show 0 < r / Real.sqrt 2 by positivity]
      have hx_norm : Real.sqrt ((r / Real.sqrt 2) ^ 2 + (r / Real.sqrt 2) ^ 2) = r := by
        have hsq : (r / Real.sqrt 2) ^ 2 + (r / Real.sqrt 2) ^ 2 = r ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
        rw [hsq, Real.sqrt_sq hr.le]
      have h := cim_scaling_limit_thm inp (r / Real.sqrt 2, r / Real.sqrt 2) hx_ne
        (fun R => ((max 1 (Nat.floor (r / aScale R)) : ℤ), (max 1 (Nat.floor (r / aScale R)) : ℤ)))
        (by simpa using hNR_div_R) (by simpa using hNR_div_R)
      simpa [hx_norm] using h
    refine le_of_tendsto_of_tendsto (hdiag_lim r₂ hr₂_pos) (hdiag_lim r₁ hr₁_pos) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
    have hanti_R := diag_antitone_of_clustering R (inp.cov0Lat_diag_tendsto_zero R hR) (hN_le R)
    exact mul_le_mul_of_nonneg_left (by simpa [N1, N2] using hanti_R) (by positivity)
  exact ⟨⟨C, c, hC_pos, hc_pos, hlat,
    fun r hr => le_trans (hG0_r2 r hr) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)) (by positivity)),
    fun r hr => le_trans (hG0_exp r hr) (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)),
    hG0_all⟩, hanti⟩

/-! ### Elementary Abel inversion, step-sum integrals, and spectral measure `ρ_0` -/

private lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) volume := by
  have hIoi : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Set.Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  have hIio : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Set.Iio (0 : ℝ)) volume := by
    have hcomp := (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).comp_neg
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext y; simp
    have hIio' : IntegrableOn (fun y : ℝ => Real.exp (-c * (-y))) (Set.Iio (0 : ℝ)) volume := by
      simpa [IntegrableOn, hpre] using hcomp
    refine hIio'.congr_fun (fun y hy => ?_) measurableSet_Iio
    rw [abs_of_neg (Set.mem_Iio.mp hy)]
  have hunion := hIio.union hIoi
  rw [IntegrableOn, Measure.restrict_congr_set Iio_union_Ioi_ae_univ, Measure.restrict_univ] at hunion
  exact hunion

private lemma besselK0_line_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun y : ℝ => besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) volume := by
  have hK_meas : Measurable (fun y : ℝ => besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) := by
    unfold besselK0
    exact (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
      Real.exp (-(s * Real.sqrt (t ^ 2 + p.1 ^ 2)) * Real.cosh p.2))).stronglyMeasurable).integral_prod_right'
      (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
  refine ((integrable_exp_neg_abs hs).const_mul (Real.sqrt Real.pi * (s * t) ^ (-(1 / 2 : ℝ)))).mono'
    hK_meas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hr_pos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_ge_t : t ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
      _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hr_ge_y : |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
    calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
      _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.norm_of_nonneg (besselK0_pos (mul_pos hs hr_pos)).le]
  have hKb := besselK0_le_sqrt_rpow (mul_pos hs hr_pos)
  have hpow : (s * Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) ≤ (s * t) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hs ht) (mul_le_mul_of_nonneg_left hr_ge_t hs.le) (by norm_num)
  have hexp : Real.exp (-(s * Real.sqrt (t ^ 2 + y ^ 2))) ≤ Real.exp (-s * |y|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))
      ≤ Real.sqrt Real.pi * (s * Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(s * Real.sqrt (t ^ 2 + y ^ 2))) := hKb
    _ ≤ Real.sqrt Real.pi * (s * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-s * |y|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)) hexp (by positivity) (by positivity)

private lemma countable_not_continuousAt_of_antitoneOn {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ioi (0 : ℝ))) :
    Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousAt f r} := by
  have hgap : ∀ r : ℝ, 0 < r → ¬ ContinuousAt f r →
      ∃ q : ℚ, (∀ x, r < x → f x < (q : ℝ)) ∧ (∀ x, 0 < x → x < r → (q : ℝ) < f x) := by
    intro r hr hnc
    set L : ℝ := sInf (f '' Set.Ioo 0 r)
    set U : ℝ := sSup (f '' Set.Ioi r)
    have hneL : (f '' Set.Ioo 0 r).Nonempty := ⟨f (r / 2), r / 2, ⟨half_pos hr, half_lt_self hr⟩, rfl⟩
    have hbddL : BddBelow (f '' Set.Ioo 0 r) := ⟨f r, by
      rintro _ ⟨x, hx, rfl⟩; exact hf hx.1 hr hx.2.le⟩
    have hneU : (f '' Set.Ioi r).Nonempty := ⟨f (r + 1), r + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
    have hbddU : BddAbove (f '' Set.Ioi r) := ⟨f r, by
      rintro _ ⟨x, hx, rfl⟩; exact hf hr (lt_trans hr hx) (le_of_lt hx)⟩
    have hU_le_fr : U ≤ f r := csSup_le hneU (by rintro _ ⟨x, hx, rfl⟩; exact hf hr (lt_trans hr hx) (le_of_lt hx))
    have hfr_le_L : f r ≤ L := le_csInf hneL (by rintro _ ⟨x, hx, rfl⟩; exact hf hx.1 hr hx.2.le)
    have hU_lt_L : U < L := by
      by_contra hge
      push_neg at hge
      have hUL : U = L := le_antisymm (le_trans hU_le_fr hfr_le_L) hge
      have hfr_eq_L : f r = L := le_antisymm hfr_le_L (by linarith)
      have hfr_eq_U : f r = U := le_antisymm (by linarith) hU_le_fr
      apply hnc
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hL_lt : L < L + ε := by linarith
      obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hx₁_lt⟩ := exists_lt_of_csInf_lt hneL hL_lt
      have hU_gt : U - ε < U := by linarith
      obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hx₂_gt⟩ := exists_lt_of_lt_csSup hneU hU_gt
      refine ⟨min (r - x₁) (x₂ - r), lt_min (by linarith [hx₁.2]) (by linarith [Set.mem_Ioi.mp hx₂]), ?_⟩
      intro x hx
      rw [Real.dist_eq] at hx ⊢
      have hx_gt : x₁ < x := by linarith [(abs_lt.mp hx).1, min_le_left (r - x₁) (x₂ - r)]
      have hx_lt : x < x₂ := by linarith [(abs_lt.mp hx).2, min_le_right (r - x₁) (x₂ - r)]
      have hx_pos : 0 < x := lt_trans hx₁.1 hx_gt
      have h1 : f x ≤ f x₁ := hf hx₁.1 hx_pos hx_gt.le
      have h2 : f x₂ ≤ f x := hf hx_pos (lt_trans hr (Set.mem_Ioi.mp hx₂)) hx_lt.le
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨q, hUq, hqL⟩ := exists_rat_btwn hU_lt_L
    refine ⟨q, fun x hx => ?_, fun x hx0 hxr => ?_⟩
    · exact lt_of_le_of_lt (le_csSup hbddU ⟨x, hx, rfl⟩) hUq
    · exact lt_of_lt_of_le hqL (csInf_le hbddL ⟨x, ⟨hx0, hxr⟩, rfl⟩)
  choose q hq using fun r : {r : ℝ // 0 < r ∧ ¬ ContinuousAt f r} => hgap r.1 r.2.1 r.2.2
  have hinj : Function.Injective q := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · set m : ℝ := (a.1 + b.1) / 2
      have h1 : f m < (q a : ℝ) := (hq a).1 m (by dsimp [m]; linarith)
      have h2 : (q b : ℝ) < f m := (hq b).2 m (by dsimp [m]; linarith [a.2.1]) (by dsimp [m]; linarith)
      rw [hab] at h1; linarith
    · set m : ℝ := (a.1 + b.1) / 2
      have h1 : f m < (q b : ℝ) := (hq b).1 m (by dsimp [m]; linarith)
      have h2 : (q a : ℝ) < f m := (hq a).2 m (by dsimp [m]; linarith [b.2.1]) (by dsimp [m]; linarith)
      rw [hab] at h2; linarith
  exact Set.countable_coe_iff.mp (hinj.countable)

private lemma abel_kernel_integral {r u : ℝ} (hr : 0 < r) (hru : r < u) :
    ∫ t in Set.Ioo r u, t / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - t ^ 2)) =
      Real.pi / 2 := by
  have hd_pos : 0 < u ^ 2 - r ^ 2 := by nlinarith
  let φ : ℝ → ℝ := fun θ => Real.sqrt (r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2)
  have hφ_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < φ θ := fun θ _ =>
    Real.sqrt_pos.mpr (by positivity)
  have hφ_deriv_at : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt φ ((u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ) θ := by
    intro θ hθ
    have hq_pos : 0 < r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2 := by positivity
    have hq_deriv : HasDerivAt (fun x : ℝ => r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin x ^ 2)
        (2 * (u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ) θ := by
      have hsin : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
        have h := (Real.hasDerivAt_sin θ).pow 2
        refine h.congr_deriv ?_; ring
      have h2 := (hsin.const_mul (u ^ 2 - r ^ 2)).const_add (r ^ 2)
      refine h2.congr_deriv ?_; ring
    have hsq := hasDerivAt_sqrt_comp hq_deriv hq_pos
    refine hsq.congr_deriv ?_
    dsimp [φ]; field_simp [(hφ_pos θ hθ).ne']
  have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ ((u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ)
        (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ :=
    fun θ hθ => (hφ_deriv_at θ hθ).hasDerivWithinAt
  have hφ_deriv_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      0 < (u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ := by
    intro θ hθ
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hφp := hφ_pos θ hθ
    positivity
  have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    have hmono : StrictMonoOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · intro θ hθ
        rw [interior_Ioo] at hθ
        rw [(hφ_deriv_at θ hθ).deriv]
        exact hφ_deriv_pos θ hθ
    exact hmono.injOn
  have hφ_img : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo r u := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hsin_lt : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      constructor
      · calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
          _ < Real.sqrt (r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2) :=
              Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith [sq_pos_of_pos hsin])
      · calc Real.sqrt (r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2)
            < Real.sqrt (u ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
          _ = u := Real.sqrt_sq (by linarith)
    · intro ht
      have htr : 0 < t ^ 2 - r ^ 2 := by nlinarith [ht.1]
      set s : ℝ := Real.sqrt ((t ^ 2 - r ^ 2) / (u ^ 2 - r ^ 2))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos htr hd_pos)
      have hs_lt1 : s < 1 := by
        calc s < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg htr.le hd_pos.le)
              ((div_lt_one hd_pos).mpr (by nlinarith [ht.2, ht.1]))
          _ = 1 := Real.sqrt_one
      refine ⟨Real.arcsin s, ⟨Real.arcsin_pos.mpr hs_pos,
        lt_of_le_of_ne (Real.arcsin_le_pi_div_two s) (fun h => by
          have := congrArg Real.sin h
          rw [Real.sin_arcsin (by linarith) hs_lt1.le, Real.sin_pi_div_two] at this
          linarith)⟩, ?_⟩
      dsimp [φ]
      rw [Real.sin_arcsin (by linarith) hs_lt1.le,
        Real.sq_sqrt (div_nonneg htr.le hd_pos.le),
        mul_div_cancel₀ _ hd_pos.ne']
      have : r ^ 2 + (t ^ 2 - r ^ 2) = t ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith [ht.1])]
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
  have hcongr : Set.EqOn (fun θ : ℝ =>
      |(u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ| •
        (φ θ / (Real.sqrt (φ θ ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - φ θ ^ 2))))
      (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ hθ
    dsimp only
    rw [smul_eq_mul, abs_of_pos (hφ_deriv_pos θ hθ)]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hφ_sq : φ θ ^ 2 = r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : Real.sqrt (φ θ ^ 2 - r ^ 2) = Real.sqrt (u ^ 2 - r ^ 2) * Real.sin θ := by
      rw [hφ_sq, add_sub_cancel_left, Real.sqrt_mul hd_pos.le, Real.sqrt_sq hsin.le]
    have h2 : Real.sqrt (u ^ 2 - φ θ ^ 2) = Real.sqrt (u ^ 2 - r ^ 2) * Real.cos θ := by
      have hsub : u ^ 2 - φ θ ^ 2 = (u ^ 2 - r ^ 2) * Real.cos θ ^ 2 := by
        rw [hφ_sq]; nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hsub, Real.sqrt_mul hd_pos.le, Real.sqrt_sq hcos.le]
    rw [h1, h2]
    have hsqd : Real.sqrt (u ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - r ^ 2) = u ^ 2 - r ^ 2 :=
      Real.mul_self_sqrt hd_pos.le
    have hφne : φ θ ≠ 0 := (hφ_pos θ hθ).ne'
    have hsdne : Real.sqrt (u ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hφne, hsdne, hsin.ne', hcos.ne']
    nlinarith [hsqd]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

private lemma abel_inversion_eq {f h : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Ioi (0 : ℝ)))
    (hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ)))
    (hf_int_line : ∀ t : ℝ, 0 < t → Integrable (fun y : ℝ => f (Real.sqrt (t ^ 2 + y ^ 2))) volume)
    (hh_int_line : ∀ t : ℝ, 0 < t → Integrable (fun y : ℝ => h (Real.sqrt (t ^ 2 + y ^ 2))) volume)
    (hdiff_u_int : ∀ r : ℝ, 0 < r → IntegrableOn (fun u : ℝ => u * |f u - h u|) (Set.Ioi r) volume)
    (hline_eq : ∀ t : ℝ, 0 < t →
      (∫ y : ℝ, f (Real.sqrt (t ^ 2 + y ^ 2))) = ∫ y : ℝ, h (Real.sqrt (t ^ 2 + y ^ 2))) :
    ∀ r : ℝ, 0 < r → f r = h r := by
  let g : ℝ → ℝ := fun u => f u - h u
  have hg_meas : AEMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hf_meas : Measurable (fun u : ℝ => if 0 < u then f u else 0) :=
      measurable_antitoneOn_pos hf_anti
    have hf_ae : AEMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) :=
      hf_meas.aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun u hu => by simp [Set.mem_Ioi.mp hu]))
    have hh_ae : AEMeasurable h (volume.restrict (Set.Ioi (0 : ℝ))) :=
      hh_cont.aemeasurable measurableSet_Ioi
    exact hf_ae.sub hh_ae
  -- Step 1: For every `t > 0`, `∫ u in Ioi t, (u / √(u^2 - t^2)) * g u = 0`
  have hstep1 : ∀ t : ℝ, 0 < t → ∫ u in Set.Ioi t, (u / Real.sqrt (u ^ 2 - t ^ 2)) * g u = 0 := by
    intro t ht
    have hg_int : Integrable (fun y : ℝ => g (Real.sqrt (t ^ 2 + y ^ 2))) volume :=
      (hf_int_line t ht).sub (hh_int_line t ht)
    have hg_zero : ∫ y : ℝ, g (Real.sqrt (t ^ 2 + y ^ 2)) = 0 := by
      dsimp [g]
      rw [integral_sub (hf_int_line t ht) (hh_int_line t ht), hline_eq t ht, sub_self]
    have hsplit : (∫ y : ℝ, g (Real.sqrt (t ^ 2 + y ^ 2))) =
        2 * ∫ y in Set.Ioi (0 : ℝ), g (Real.sqrt (t ^ 2 + y ^ 2)) := by
      rw [← setIntegral_univ, ← setIntegral_congr_set Iio_union_Ioi_ae_univ,
        setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
          hg_int.integrableOn hg_int.integrableOn,
        integral_Iio_zero_eq_Ioi_zero]
      have heven : (fun y : ℝ => g (Real.sqrt (t ^ 2 + (-y) ^ 2))) =
          (fun y : ℝ => g (Real.sqrt (t ^ 2 + y ^ 2))) := by ext y; simp [neg_sq]
      rw [heven]; ring
    have hIoi_zero : ∫ y in Set.Ioi (0 : ℝ), g (Real.sqrt (t ^ 2 + y ^ 2)) = 0 := by linarith
    -- Change of variables `y = √(u^2 - t^2)` on `u ∈ Ioi t`
    let ψ : ℝ → ℝ := fun u => Real.sqrt (u ^ 2 - t ^ 2)
    have hψ_deriv : ∀ u ∈ Set.Ioi t,
        HasDerivWithinAt ψ (u / Real.sqrt (u ^ 2 - t ^ 2)) (Set.Ioi t) u := by
      intro u hu
      have hpos : 0 < u ^ 2 - t ^ 2 := by nlinarith [Set.mem_Ioi.mp hu]
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - t ^ 2) (2 * u) u := by
        have h := ((hasDerivAt_id u).pow 2).sub_const (t ^ 2)
        refine h.congr_deriv ?_; simp
      have h2 := hasDerivAt_sqrt_comp h1 hpos
      refine h2.hasDerivWithinAt.congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    have hψ_inj : Set.InjOn ψ (Set.Ioi t) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hsq : u₁ ^ 2 - t ^ 2 = u₂ ^ 2 - t ^ 2 := by
        have := congrArg (fun x : ℝ => x ^ 2) hEq
        dsimp [ψ] at this
        rwa [Real.sq_sqrt (by nlinarith [Set.mem_Ioi.mp hu₁]),
          Real.sq_sqrt (by nlinarith [Set.mem_Ioi.mp hu₂])] at this
      nlinarith [Set.mem_Ioi.mp hu₁, Set.mem_Ioi.mp hu₂]
    have hψ_img : ψ '' Set.Ioi t = Set.Ioi (0 : ℝ) := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩; exact Real.sqrt_pos.mpr (by nlinarith [Set.mem_Ioi.mp hu])
      · intro hy
        refine ⟨Real.sqrt (t ^ 2 + y ^ 2), ?_, ?_⟩
        · exact Set.mem_Ioi.mpr (by
            calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
              _ < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg t) (by nlinarith [Set.mem_Ioi.mp hy]))
        · dsimp [ψ]
          rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq (Set.mem_Ioi.mp hy).le]
    rw [← hψ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj] at hIoi_zero
    rw [← hIoi_zero]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hpos : 0 < u ^ 2 - t ^ 2 := by nlinarith [Set.mem_Ioi.mp hu]
    have hu_pos : 0 < u := lt_trans ht (Set.mem_Ioi.mp hu)
    rw [smul_eq_mul, abs_of_pos (div_pos hu_pos (Real.sqrt_pos.mpr hpos))]
    congr 1
    dsimp [ψ]
    rw [Real.sq_sqrt hpos.le, add_sub_cancel, Real.sqrt_sq hu_pos.le]
  -- Step 2: For every `r > 0`, `∫ u in Ioi r, u * g u = 0` via Fubini + `abel_kernel_integral`
  have hstep2 : ∀ r : ℝ, 0 < r → ∫ u in Set.Ioi r, u * g u = 0 := by
    intro r hr
    let F : ℝ × ℝ → ℝ := fun p =>
      if p.1 < p.2 then (p.1 / Real.sqrt (p.1 ^ 2 - r ^ 2)) * (p.2 / Real.sqrt (p.2 ^ 2 - p.1 ^ 2)) * g p.2 else 0
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioi r)).prod (volume.restrict (Set.Ioi r))) := by
      have hg_r : AEMeasurable g (volume.restrict (Set.Ioi r)) :=
        hg_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hr.le) le_rfl)
      have hg_prod : AEMeasurable (fun p : ℝ × ℝ => g p.2)
          ((volume.restrict (Set.Ioi r)).prod (volume.restrict (Set.Ioi r))) :=
        hg_r.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hcoeff : Measurable (fun p : ℝ × ℝ =>
          (p.1 / Real.sqrt (p.1 ^ 2 - r ^ 2)) * (p.2 / Real.sqrt (p.2 ^ 2 - p.1 ^ 2))) := by
        fun_prop
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
      have hprod_meas : AEMeasurable (fun p : ℝ × ℝ =>
          (p.1 / Real.sqrt (p.1 ^ 2 - r ^ 2)) * (p.2 / Real.sqrt (p.2 ^ 2 - p.1 ^ 2)) * g p.2)
          ((volume.restrict (Set.Ioi r)).prod (volume.restrict (Set.Ioi r))) :=
        hcoeff.aemeasurable.mul hg_prod
      have hF_eq : F = Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p =>
          (p.1 / Real.sqrt (p.1 ^ 2 - r ^ 2)) * (p.2 / Real.sqrt (p.2 ^ 2 - p.1 ^ 2)) * g p.2) := by
        ext p; simp [F, Set.indicator]
      rw [hF_eq]
      exact (hprod_meas.indicator hset).aestronglyMeasurable
    have hF_int : Integrable F ((volume.restrict (Set.Ioi r)).prod (volume.restrict (Set.Ioi r))) := by
      rw [integrable_prod_iff' hF_meas]
      constructor
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
        have hru : r < u := Set.mem_Ioi.mp hu
        -- `t ↦ F (t, u)` is integrable on `Ioi r` since `‖F (t, u)‖` integrates to `(π/2) * u * |g u|`
        have hker_int : IntegrableOn (fun t : ℝ => t / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - t ^ 2)))
            (Set.Ioo r u) volume := by
          -- Prove integrability using the same substitution in both integrals.
          -- This also justifies evaluating the set integral.
          have hd_pos : 0 < u ^ 2 - r ^ 2 := by nlinarith
          let φ : ℝ → ℝ := fun θ => Real.sqrt (r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2)
          have hφ_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < φ θ := fun θ _ =>
            Real.sqrt_pos.mpr (by positivity)
          have hφ_deriv_at : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
              HasDerivAt φ ((u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ) θ := by
            intro θ hθ
            have hq_pos : 0 < r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2 := by positivity
            have hq_deriv : HasDerivAt (fun x : ℝ => r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin x ^ 2)
                (2 * (u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ) θ := by
              have hsin : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
                have h := (Real.hasDerivAt_sin θ).pow 2; refine h.congr_deriv ?_; ring
              have h2 := (hsin.const_mul (u ^ 2 - r ^ 2)).const_add (r ^ 2)
              refine h2.congr_deriv ?_; ring
            have hsq := hasDerivAt_sqrt_comp hq_deriv hq_pos
            refine hsq.congr_deriv ?_
            dsimp [φ]; field_simp [(hφ_pos θ hθ).ne']
          have hφ_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
              HasDerivWithinAt φ ((u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ)
                (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ :=
            fun θ hθ => (hφ_deriv_at θ hθ).hasDerivWithinAt
          have hφ_deriv_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
              0 < (u ^ 2 - r ^ 2) * Real.sin θ * Real.cos θ / φ θ := by
            intro θ hθ
            have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
            have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
            have hφp := hφ_pos θ hθ; positivity
          have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
            refine (strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
              (Continuous.continuousOn (by fun_prop)) (fun θ hθ => by
                rw [interior_Ioo] at hθ
                rw [(hφ_deriv_at θ hθ).deriv]
                exact hφ_deriv_pos θ hθ)).injOn
          have hφ_img : φ '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo r u := by
            ext t; constructor
            · rintro ⟨θ, hθ, rfl⟩
              have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
              have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
              have hsin_lt : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
              exact ⟨by calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr.le).symm
                  _ < φ θ := Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith [sq_pos_of_pos hsin]),
                by calc φ θ < Real.sqrt (u ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
                  _ = u := Real.sqrt_sq (by linarith)⟩
            · intro ht
              have htr : 0 < t ^ 2 - r ^ 2 := by nlinarith [ht.1]
              set s : ℝ := Real.sqrt ((t ^ 2 - r ^ 2) / (u ^ 2 - r ^ 2))
              have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos htr hd_pos)
              have hs_lt1 : s < 1 := by
                calc s < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg htr.le hd_pos.le)
                      ((div_lt_one hd_pos).mpr (by nlinarith [ht.2, ht.1]))
                  _ = 1 := Real.sqrt_one
              refine ⟨Real.arcsin s, ⟨Real.arcsin_pos.mpr hs_pos,
                lt_of_le_of_ne (Real.arcsin_le_pi_div_two s) (fun h => by
                  have := congrArg Real.sin h
                  rw [Real.sin_arcsin (by linarith) hs_lt1.le, Real.sin_pi_div_two] at this; linarith)⟩, ?_⟩
              dsimp [φ]
              rw [Real.sin_arcsin (by linarith) hs_lt1.le,
                Real.sq_sqrt (div_nonneg htr.le hd_pos.le),
                mul_div_cancel₀ _ hd_pos.ne']
              have : r ^ 2 + (t ^ 2 - r ^ 2) = t ^ 2 := by ring
              rw [this, Real.sqrt_sq (by linarith [ht.1])]
          rw [← hφ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj]
          refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).congr_fun
            (fun θ hθ => ?_) measurableSet_Ioo
          dsimp only
          rw [smul_eq_mul, abs_of_pos (hφ_deriv_pos θ hθ)]
          have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
          have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
          have hφ_sq : φ θ ^ 2 = r ^ 2 + (u ^ 2 - r ^ 2) * Real.sin θ ^ 2 := Real.sq_sqrt (by positivity)
          have h1 : Real.sqrt (φ θ ^ 2 - r ^ 2) = Real.sqrt (u ^ 2 - r ^ 2) * Real.sin θ := by
            rw [hφ_sq, add_sub_cancel_left, Real.sqrt_mul hd_pos.le, Real.sqrt_sq hsin.le]
          have h2 : Real.sqrt (u ^ 2 - φ θ ^ 2) = Real.sqrt (u ^ 2 - r ^ 2) * Real.cos θ := by
            have hsub : u ^ 2 - φ θ ^ 2 = (u ^ 2 - r ^ 2) * Real.cos θ ^ 2 := by
              rw [hφ_sq]; nlinarith [Real.sin_sq_add_cos_sq θ]
            rw [hsub, Real.sqrt_mul hd_pos.le, Real.sqrt_sq hcos.le]
          rw [h1, h2]
          have hsqd : Real.sqrt (u ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - r ^ 2) = u ^ 2 - r ^ 2 :=
            Real.mul_self_sqrt hd_pos.le
          have hφne : φ θ ≠ 0 := (hφ_pos θ hθ).ne'
          have hsdne : Real.sqrt (u ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          symm; field_simp [hφne, hsdne, hsin.ne', hcos.ne']; nlinarith [hsqd]
        have hscaled : Integrable (Set.indicator (Set.Ioo r u) (fun t : ℝ =>
            t / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - t ^ 2)) * (u * g u))) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr (hker_int.mul_const (u * g u))
        have heq_t : Set.EqOn (fun t : ℝ => F (t, u))
            (Set.indicator (Set.Ioo r u) (fun t : ℝ =>
              t / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - t ^ 2)) * (u * g u)))
            (Set.Ioi r) := by
          intro t ht
          have hrt : r < t := Set.mem_Ioi.mp ht
          by_cases htu : t < u
          · simp only [F, htu, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hrt, htu⟩)]; ring
          · simp only [F, htu, ↓reduceIte, Set.indicator_of_notMem (fun h : t ∈ Set.Ioo r u => htu h.2)]
        exact (hscaled.integrableOn (s := Set.Ioi r)).congr_fun (fun t ht => (heq_t ht).symm) measurableSet_Ioi
      · refine ((hdiff_u_int r hr).const_mul (Real.pi / 2)).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
        have hru : r < u := Set.mem_Ioi.mp hu
        have hu_pos : 0 < u := lt_trans hr hru
        have hnorm_eq : ∫ t in Set.Ioi r, ‖F (t, u)‖ =
            (u * |g u|) * ∫ t in Set.Ioo r u, t / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - t ^ 2)) := by
          rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
            ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          by_cases hrt : r < t
          · by_cases htu : t < u
            · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hrt),
                Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hrt, htu⟩), F, htu, ↓reduceIte, Real.norm_eq_abs]
              have hpos1 : 0 < t / Real.sqrt (t ^ 2 - r ^ 2) :=
                div_pos (lt_trans hr hrt) (Real.sqrt_pos.mpr (by nlinarith))
              have hpos2 : 0 < u / Real.sqrt (u ^ 2 - t ^ 2) :=
                div_pos hu_pos (Real.sqrt_pos.mpr (by nlinarith))
              rw [abs_mul, abs_mul, abs_of_pos hpos1, abs_of_pos hpos2]; ring
            · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hrt),
                Set.indicator_of_notMem (fun h : t ∈ Set.Ioo r u => htu h.2), F, htu, ↓reduceIte, norm_zero]
          · simp only [Set.indicator_of_notMem (fun h : t ∈ Set.Ioi r => hrt (Set.mem_Ioi.mp h)),
              Set.indicator_of_notMem (fun h : t ∈ Set.Ioo r u => hrt h.1)]
        dsimp only
        rw [hnorm_eq, abel_kernel_integral hr hru]; dsimp [g]; ring
    have hswap := integral_integral_swap (f := fun t u => F (t, u)) hF_int
    -- LHS of `hswap` is `∫ t in Ioi r, (t / √(t^2 - r^2)) * ∫ u in Ioi t, (u / √(u^2 - t^2)) * g u = 0`
    have hlhs : (∫ t in Set.Ioi r, ∫ u in Set.Ioi r, F (t, u)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun t ht => ?_)
      have hrt : r < t := Set.mem_Ioi.mp ht
      have ht_pos : 0 < t := lt_trans hr hrt
      have hinner : (∫ u in Set.Ioi r, F (t, u)) =
          (t / Real.sqrt (t ^ 2 - r ^ 2)) * ∫ u in Set.Ioi t, (u / Real.sqrt (u ^ 2 - t ^ 2)) * g u := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        by_cases htu : t < u
        · have hru : r < u := lt_trans hrt htu
          simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hru),
            Set.indicator_of_mem (Set.mem_Ioi.mpr htu), F, htu, ↓reduceIte]; ring
        · by_cases hru : r < u
          · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hru),
              Set.indicator_of_notMem (fun h => htu (Set.mem_Ioi.mp h)), F, htu, ↓reduceIte]
          · simp only [Set.indicator_of_notMem (fun h => hru (Set.mem_Ioi.mp h)),
              Set.indicator_of_notMem (fun h => htu (Set.mem_Ioi.mp h))]
      rw [hinner, hstep1 t ht_pos, mul_zero]
    -- RHS of `hswap` is `(π / 2) * ∫ u in Ioi r, u * g u`
    have hrhs : (∫ u in Set.Ioi r, ∫ t in Set.Ioi r, F (t, u)) =
        (Real.pi / 2) * ∫ u in Set.Ioi r, u * g u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hru : r < u := Set.mem_Ioi.mp hu
      have hinner : (∫ t in Set.Ioi r, F (t, u)) =
          (u * g u) * ∫ t in Set.Ioo r u, t / (Real.sqrt (t ^ 2 - r ^ 2) * Real.sqrt (u ^ 2 - t ^ 2)) := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        by_cases hrt : r < t
        · by_cases htu : t < u
          · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hrt),
              Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hrt, htu⟩), F, htu, ↓reduceIte]; ring
          · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hrt),
              Set.indicator_of_notMem (fun h : t ∈ Set.Ioo r u => htu h.2), F, htu, ↓reduceIte]
        · simp only [Set.indicator_of_notMem (fun h : t ∈ Set.Ioi r => hrt (Set.mem_Ioi.mp h)),
            Set.indicator_of_notMem (fun h : t ∈ Set.Ioo r u => hrt h.1)]
      rw [hinner, abel_kernel_integral hr hru]; ring
    have hmul0 : (Real.pi / 2) * ∫ u in Set.Ioi r, u * g u = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  -- Step 3: Interval integrals vanish, so antitone `f` = continuous `h` everywhere on `(0, ∞)`
  have hinterval_zero : ∀ a b : ℝ, 0 < a → a < b → ∫ u in Set.Ioc a b, u * g u = 0 := by
    intro a b ha hab
    have hsplit : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h; by_cases hle : u ≤ b
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨h, _⟩ | h); exact h; exact lt_trans hab h
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h1.2 h2)
    have hint_a : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioi a) volume := by
      refine (hdiff_u_int a ha).mono' ?_ ?_
      · exact (measurable_id.aemeasurable.mul
          (hg_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi ha.le) le_rfl))).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_trans ha (Set.mem_Ioi.mp hu))]
    have h0a := hstep2 a ha
    have h0b := hstep2 b (lt_trans ha hab)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hint_a.mono_set (by rw [hsplit]; exact Set.subset_union_left))
      (hint_a.mono_set (by rw [hsplit]; exact Set.subset_union_right)), h0b, add_zero] at h0a
    exact h0a
  intro r₀ hr₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `f r₀ < h r₀`: integrate on `(r₀, r₀ + η]`
    set δ : ℝ := (h r₀ - f r₀) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hcont := hh_cont.continuousAt (Ioi_mem_nhds hr₀)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    have hint_ab : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioc r₀ (r₀ + η / 2)) volume := by
      have hint_r : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioi r₀) volume := by
        refine (hdiff_u_int r₀ hr₀).mono' ?_ ?_
        · exact (measurable_id.aemeasurable.mul
            (hg_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hr₀.le) le_rfl))).aestronglyMeasurable
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_trans hr₀ (Set.mem_Ioi.mp hu))]
      exact hint_r.mono_set (fun _ h => h.1)
    have hle : ∫ u in Set.Ioc r₀ (r₀ + η / 2), u * g u ≤
        ∫ _ in Set.Ioc r₀ (r₀ + η / 2), (-(r₀ * δ)) := by
      refine setIntegral_mono_on hint_ab (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (fun u hu => ?_)
      have hfu : f u ≤ f r₀ := hf_anti hr₀ (lt_trans hr₀ hu.1) hu.1.le
      have hhu : h r₀ - δ < h u := by
        have hdist : dist u r₀ < η := by
          rw [Real.dist_eq, abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
        have := hη hdist; rw [Real.dist_eq, abs_lt] at this; linarith
      have hgu : g u ≤ -δ := by dsimp [g, δ] at *; linarith
      nlinarith [hu.1]
    rw [hinterval_zero r₀ (r₀ + η / 2) hr₀ (by linarith), setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hle
    have hprod_pos : 0 < r₀ * δ := mul_pos hr₀ hδ
    nlinarith
  · -- `h r₀ < f r₀`: integrate on `(r₀ - η', r₀]`
    set δ : ℝ := (f r₀ - h r₀) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hcont := hh_cont.continuousAt (Ioi_mem_nhds hr₀)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    set η' : ℝ := min (r₀ / 2) (η / 2)
    have hη'_pos : 0 < η' := lt_min (by linarith) (by linarith)
    have ha_pos : 0 < r₀ - η' := by linarith [min_le_left (r₀ / 2) (η / 2)]
    have hint_ab : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioc (r₀ - η') r₀) volume := by
      have hint_a : IntegrableOn (fun u : ℝ => u * g u) (Set.Ioi (r₀ - η')) volume := by
        refine (hdiff_u_int (r₀ - η') ha_pos).mono' ?_ ?_
        · exact (measurable_id.aemeasurable.mul
            (hg_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi ha_pos.le) le_rfl))).aestronglyMeasurable
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_trans ha_pos (Set.mem_Ioi.mp hu))]
      exact hint_a.mono_set (fun _ h => h.1)
    have hge : ∫ _ in Set.Ioc (r₀ - η') r₀, ((r₀ - η') * δ) ≤
        ∫ u in Set.Ioc (r₀ - η') r₀, u * g u := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_ab
        measurableSet_Ioc (fun u hu => ?_)
      have hu_pos : 0 < u := lt_trans ha_pos hu.1
      have hfu : f r₀ ≤ f u := hf_anti hu_pos hr₀ hu.2
      have hhu : h u < h r₀ + δ := by
        have hdist : dist u r₀ < η := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
          linarith [hu.1, min_le_right (r₀ / 2) (η / 2)]
        have := hη hdist; rw [Real.dist_eq, abs_lt] at this; linarith
      have hgu : δ ≤ g u := by dsimp [g, δ] at *; linarith
      nlinarith [hu.1]
    rw [hinterval_zero (r₀ - η') r₀ ha_pos (by linarith), setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at hge
    have hprod_pos : 0 < (r₀ - η') * δ := mul_pos ha_pos hδ
    nlinarith

private lemma step_integral_1d {R : ℕ} (hR : 1 ≤ R) {a : ℤ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a) :
    Integrable (fun y : ℝ => a ⌊y * (R : ℝ)⌋) volume ∧
    (∫ y : ℝ, a ⌊y * (R : ℝ)⌋) = (1 / (R : ℝ)) * ∑' k : ℤ, a k := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  let I : ℤ → Set ℝ := fun k => Set.Ico ((k : ℝ) / (R : ℝ)) (((k : ℝ) + 1) / (R : ℝ))
  have hI_meas : ∀ k : ℤ, MeasurableSet (I k) := fun _ => measurableSet_Ico
  have hI_disj : Pairwise (fun k₁ k₂ => Disjoint (I k₁) (I k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by
      have := lt_of_le_of_lt hy₁.1 hy₂.2
      exact (div_lt_div_iff_of_pos_right hR_pos).mp this
    have h2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by
      have := lt_of_le_of_lt hy₂.1 hy₁.2
      exact (div_lt_div_iff_of_pos_right hR_pos).mp this
    have hk1 : k₁ < k₂ + 1 := by exact_mod_cast h1
    have hk2 : k₂ < k₁ + 1 := by exact_mod_cast h2
    omega
  have hI_union : (⋃ k : ℤ, I k) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌊y * (R : ℝ)⌋, ?_, ?_⟩
    · rw [div_le_iff₀ hR_pos]; exact Int.floor_le _
    · rw [lt_div_iff₀ hR_pos]; exact Int.lt_floor_add_one _
  have hfloor : ∀ k : ℤ, ∀ y ∈ I k, ⌊y * (R : ℝ)⌋ = k := by
    intro k y hy
    rw [Int.floor_eq_iff]
    exact ⟨(div_le_iff₀ hR_pos).mp hy.1, (lt_div_iff₀ hR_pos).mp hy.2⟩
  have hmeas : Measurable (fun y : ℝ => a ⌊y * (R : ℝ)⌋) :=
    (measurable_from_top : Measurable a).comp (measurable_int_floor.comp (measurable_id.mul_const _))
  have hint_piece : ∀ k : ℤ, ∫ y in I k, a ⌊y * (R : ℝ)⌋ = (1 / (R : ℝ)) * a k := by
    intro k
    rw [setIntegral_congr_fun (hI_meas k) (fun y hy => by rw [hfloor k y hy]),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico]
    have hsub : ((k : ℝ) + 1) / (R : ℝ) - (k : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by ring
    rw [hsub, ENNReal.toReal_ofReal (by positivity)]
  have hfin : HasFiniteIntegral (fun y : ℝ => a ⌊y * (R : ℝ)⌋) volume := by
    rw [HasFiniteIntegral, ← setLIntegral_univ, ← hI_union, lintegral_iUnion hI_meas hI_disj]
    have hterm : ∀ k : ℤ, ∫⁻ y in I k, ‖a ⌊y * (R : ℝ)⌋‖ₑ = ENNReal.ofReal ((1 / (R : ℝ)) * a k) := by
      intro k
      have hcongr : ∀ y ∈ I k, ‖a ⌊y * (R : ℝ)⌋‖ₑ = ENNReal.ofReal (a k) := fun y hy => by
        rw [hfloor k y hy, Real.enorm_eq_ofReal (ha_nn k)]
      rw [setLIntegral_congr_fun (hI_meas k) hcongr, setLIntegral_const, Real.volume_Ico]
      have hsub : ((k : ℝ) + 1) / (R : ℝ) - (k : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by ring
      rw [hsub, ← ENNReal.ofReal_mul (ha_nn k), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (ha_nn k))
      (ha_sum.mul_left _)]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun y : ℝ => a ⌊y * (R : ℝ)⌋) volume :=
    ⟨hmeas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← hI_union, integral_iUnion hI_meas hI_disj hint.integrableOn]
  simp_rw [hint_piece]
  rw [tsum_mul_left]

private lemma step_integral_2d {R : ℕ} (hR : 1 ≤ R) {a : Site → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a) :
    Integrable (fun x : ℝ × ℝ => a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)) volume ∧
    (∫ x : ℝ × ℝ, a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)) = (1 / (R : ℝ) ^ 2) * ∑' k : Site, a k := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  let Q : Site → Set (ℝ × ℝ) := fun k =>
    Set.Ico ((k.1 : ℝ) / (R : ℝ)) (((k.1 : ℝ) + 1) / (R : ℝ)) ×ˢ
    Set.Ico ((k.2 : ℝ) / (R : ℝ)) (((k.2 : ℝ) + 1) / (R : ℝ))
  have hQ_meas : ∀ k : Site, MeasurableSet (Q k) := fun _ => measurableSet_Ico.prod measurableSet_Ico
  have hQ_disj : Pairwise (fun k₁ k₂ => Disjoint (Q k₁) (Q k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1a : k₁.1 < k₂.1 + 1 := by exact_mod_cast ((div_lt_div_iff_of_pos_right hR_pos).mp (lt_of_le_of_lt hx₁.1.1 hx₂.1.2))
    have h1b : k₂.1 < k₁.1 + 1 := by exact_mod_cast ((div_lt_div_iff_of_pos_right hR_pos).mp (lt_of_le_of_lt hx₂.1.1 hx₁.1.2))
    have h2a : k₁.2 < k₂.2 + 1 := by exact_mod_cast ((div_lt_div_iff_of_pos_right hR_pos).mp (lt_of_le_of_lt hx₁.2.1 hx₂.2.2))
    have h2b : k₂.2 < k₁.2 + 1 := by exact_mod_cast ((div_lt_div_iff_of_pos_right hR_pos).mp (lt_of_le_of_lt hx₂.2.1 hx₁.2.2))
    exact hne (Prod.ext (by omega) (by omega))
  have hQ_union : (⋃ k : Site, Q k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨(⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ hR_pos]; exact Int.floor_le _
    · rw [lt_div_iff₀ hR_pos]; exact Int.lt_floor_add_one _
    · rw [div_le_iff₀ hR_pos]; exact Int.floor_le _
    · rw [lt_div_iff₀ hR_pos]; exact Int.lt_floor_add_one _
  have hfloor : ∀ k : Site, ∀ x ∈ Q k, (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋) = k := by
    intro k x hx
    exact Prod.ext
      (Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hR_pos).mp hx.1.1, (lt_div_iff₀ hR_pos).mp hx.1.2⟩)
      (Int.floor_eq_iff.mpr ⟨(div_le_iff₀ hR_pos).mp hx.2.1, (lt_div_iff₀ hR_pos).mp hx.2.2⟩)
  have hQ_vol : ∀ k : Site, volume (Q k) = ENNReal.ofReal (1 / (R : ℝ) ^ 2) := by
    intro k
    change (volume.prod volume) (Q k) = _
    rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    have h1 : ((k.1 : ℝ) + 1) / (R : ℝ) - (k.1 : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by ring
    have h2 : ((k.2 : ℝ) + 1) / (R : ℝ) - (k.2 : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by ring
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hmeas : Measurable (fun x : ℝ × ℝ => a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)) :=
    (measurable_of_countable a).comp
      ((measurable_int_floor.comp (measurable_fst.mul_const _)).prodMk
        (measurable_int_floor.comp (measurable_snd.mul_const _)))
  have hint_piece : ∀ k : Site,
      ∫ x in Q k, a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋) = (1 / (R : ℝ) ^ 2) * a k := by
    intro k
    rw [setIntegral_congr_fun (hQ_meas k) (fun x hx => by rw [hfloor k x hx]),
      setIntegral_const, smul_eq_mul, Measure.real_def, hQ_vol k, ENNReal.toReal_ofReal (by positivity)]
  have hfin : HasFiniteIntegral (fun x : ℝ × ℝ => a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)) volume := by
    rw [HasFiniteIntegral, ← setLIntegral_univ, ← hQ_union, lintegral_iUnion hQ_meas hQ_disj]
    have hterm : ∀ k : Site,
        ∫⁻ x in Q k, ‖a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)‖ₑ = ENNReal.ofReal ((1 / (R : ℝ) ^ 2) * a k) := by
      intro k
      have hcongr : ∀ x ∈ Q k, ‖a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)‖ₑ = ENNReal.ofReal (a k) := fun x hx => by
        rw [hfloor k x hx, Real.enorm_eq_ofReal (ha_nn k)]
      rw [setLIntegral_congr_fun (hQ_meas k) hcongr, setLIntegral_const, hQ_vol k,
        ← ENNReal.ofReal_mul (ha_nn k), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (ha_nn k))
      (ha_sum.mul_left _)]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun x : ℝ × ℝ => a (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)) volume :=
    ⟨hmeas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← hQ_union, integral_iUnion hQ_meas hQ_disj hint.integrableOn]
  simp_rw [hint_piece]
  rw [tsum_mul_left]

private lemma integrable_rpow_neg_eighth_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => |t| ^ (-(1 / 8 : ℝ)) * Real.exp (-c * |t|)) volume := by
  have hIoi01 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 8 : ℝ)) * Real.exp (-c * t))
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-(1 / 8 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(1 / 8 : ℝ)) (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
      exact hi
    refine hpow.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun t ht => ?_))
    have ht_pos : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc t ^ (-(1 / 8 : ℝ)) * Real.exp (-c * t) ≤ t ^ (-(1 / 8 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = t ^ (-(1 / 8 : ℝ)) := mul_one _
  have hIci1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 8 : ℝ)) * Real.exp (-c * t))
      (Set.Ici (1 : ℝ)) volume := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ici (1 : ℝ)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact integrableOn_exp_mul_Ioi (by linarith : -c < 0) 1
    refine hexp.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun t ht => ?_))
    have ht1 : 1 ≤ t := Set.mem_Ici.mp ht
    have ht_pos : 0 < t := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : t ^ (-(1 / 8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    calc t ^ (-(1 / 8 : ℝ)) * Real.exp (-c * t) ≤ 1 * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = Real.exp (-c * t) := one_mul _
  have hIoi : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 8 : ℝ)) * Real.exp (-c * |t|))
      (Set.Ioi (0 : ℝ)) volume := by
    have hu : Set.Ioo (0 : ℝ) 1 ∪ Set.Ici (1 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
      exact ⟨fun h => h.elim (fun h => h.1) (fun h => by linarith),
        fun h => if h1 : t < 1 then Or.inl ⟨h, h1⟩ else Or.inr (le_of_not_gt h1)⟩
    have hun := hIoi01.union hIci1
    rw [hu] at hun
    refine hun.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  have hIio : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 8 : ℝ)) * Real.exp (-c * |t|))
      (Set.Iio (0 : ℝ)) volume := by
    have hcomp := hIoi.comp_neg
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext y; simp
    have hIio' : IntegrableOn (fun t : ℝ => |-t| ^ (-(1 / 8 : ℝ)) * Real.exp (-c * |-t|))
        (Set.Iio (0 : ℝ)) volume := by simpa [IntegrableOn, hpre] using hcomp
    exact hIio'.congr_fun (fun t _ => by simp) measurableSet_Iio
  have hunion := hIio.union hIoi
  rw [IntegrableOn, Measure.restrict_congr_set Iio_union_Ioi_ae_univ, Measure.restrict_univ] at hunion
  exact hunion

private lemma integrable_G0_2d_majorant {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Integrable (fun x : ℝ × ℝ =>
      C * (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-c * Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) volume := by
  have hg := integrable_rpow_neg_eighth_exp (c := c / Real.sqrt 2) (by positivity)
  have hprod : Integrable (fun x : ℝ × ℝ =>
      C * (|x.1| ^ (-(1 / 8 : ℝ)) * Real.exp (-(c / Real.sqrt 2) * |x.1|)) *
        (|x.2| ^ (-(1 / 8 : ℝ)) * Real.exp (-(c / Real.sqrt 2) * |x.2|))) volume := by
    have h := (hg.mul_prod hg).const_mul C
    exact h.congr (ae_of_all _ fun x => by dsimp; ring)
  refine hprod.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  have hae : ∀ᵐ x : ℝ × ℝ ∂volume, x.1 ≠ 0 ∧ x.2 ≠ 0 := by
    have h1 : volume ({x : ℝ × ℝ | x.1 = 0} : Set (ℝ × ℝ)) = 0 := by
      have heq : ({x : ℝ × ℝ | x.1 = 0} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ Set.univ := by ext x; simp
      change (volume.prod volume) _ = 0
      rw [heq, Measure.prod_prod, measure_singleton, zero_mul]
    have h2 : volume ({x : ℝ × ℝ | x.2 = 0} : Set (ℝ × ℝ)) = 0 := by
      have heq : ({x : ℝ × ℝ | x.2 = 0} : Set (ℝ × ℝ)) = Set.univ ×ˢ ({0} : Set ℝ) := by ext x; simp
      change (volume.prod volume) _ = 0
      rw [heq, Measure.prod_prod, measure_singleton, mul_zero]
    rw [ae_iff]
    have hsub : {x : ℝ × ℝ | ¬ (x.1 ≠ 0 ∧ x.2 ≠ 0)} ⊆ {x | x.1 = 0} ∪ {x | x.2 = 0} := by
      intro x hx; simp only [Set.mem_setOf_eq, not_and_or, not_not] at hx; exact hx
    exact measure_mono_null hsub (measure_union_null h1 h2)
  filter_upwards [hae] with x ⟨hx1, hx2⟩
  have ha1 : 0 < |x.1| := abs_pos.mpr hx1
  have ha2 : 0 < |x.2| := abs_pos.mpr hx2
  have hr_pos : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx1])
  rw [Real.norm_of_nonneg (by positivity)]
  have hnorm_ge_sum : (|x.1| + |x.2|) / Real.sqrt 2 ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
    have h1 : ((|x.1| + |x.2|) / Real.sqrt 2) ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [sq_abs x.1, sq_abs x.2, sq_nonneg (|x.1| - |x.2|)]
    calc (|x.1| + |x.2|) / Real.sqrt 2
        = Real.sqrt (((|x.1| + |x.2|) / Real.sqrt 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := Real.sqrt_le_sqrt h1
  have hexp : Real.exp (-c * Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ≤
      Real.exp (-(c / Real.sqrt 2) * |x.1|) * Real.exp (-(c / Real.sqrt 2) * |x.2|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : -(c / Real.sqrt 2) * |x.1| + -(c / Real.sqrt 2) * |x.2| =
        -c * ((|x.1| + |x.2|) / Real.sqrt 2) := by ring
    rw [this]; nlinarith
  have hpow : (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) ≤
      |x.1| ^ (-(1 / 8 : ℝ)) * |x.2| ^ (-(1 / 8 : ℝ)) := by
    have hamgm : |x.1| * |x.2| ≤ x.1 ^ 2 + x.2 ^ 2 := by
      nlinarith [sq_abs x.1, sq_abs x.2, sq_nonneg (|x.1| - |x.2|)]
    have h1 : (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) =
        (x.1 ^ 2 + x.2 ^ 2) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1, ← Real.mul_rpow ha1.le ha2.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos ha1 ha2) hamgm (by norm_num)
  calc C * (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-c * Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
      ≤ C * (|x.1| ^ (-(1 / 8 : ℝ)) * |x.2| ^ (-(1 / 8 : ℝ))) *
        (Real.exp (-(c / Real.sqrt 2) * |x.1|) * Real.exp (-(c / Real.sqrt 2) * |x.2|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hexp (by positivity) (by positivity)
    _ = C * (|x.1| ^ (-(1 / 8 : ℝ)) * Real.exp (-(c / Real.sqrt 2) * |x.1|)) *
        (|x.2| ^ (-(1 / 8 : ℝ)) * Real.exp (-(c / Real.sqrt 2) * |x.2|)) := by ring

/-- Part 1 of Proposition 2.1: construct the spectral measure `ρ_0` on `[μ, ∞)` satisfying the
Källén–Lehmann representation `G_0(r) = klTransform ρ_0 r` and the line-Laplace identity. -/
private lemma prop_2_1_spectral_measure (inp : PublishedZeroFieldInputs) :
    ∃ ρ0 : Measure ℝ,
      ρ0 (Set.Iio mu) = 0 ∧
      (∀ r : ℝ, 0 < r →
        Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0 ∧
        inp.G0Radial r = klTransform ρ0 r) ∧
      (∀ t : ℝ, 0 < t →
        Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ0 ∧
        lineLaplace ρ0 t = ∫ y : ℝ, inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) ∧
      (∀ t : ℝ, 0 < t →
        Integrable (fun y : ℝ => inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) volume) := by
  obtain ⟨⟨Cu, cu, hCu_pos, hcu_pos, hlat, hG0_r2, hG0_exp, hG0_all⟩, hG0_anti⟩ :=
    uniform_lattice_and_G0_bounds inp
  -- Measurability of `G0Radial` on `(0, ∞)` (via antitonicity)
  have hG0_meas_ind : Measurable (fun u : ℝ => if 0 < u then inp.G0Radial u else 0) :=
    measurable_antitoneOn_pos hG0_anti
  -- Line integral `k(t) = ∫ y, G0Radial (√(t^2 + y^2))`
  let k : ℝ → ℝ := fun t => ∫ y : ℝ, inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))
  have hG0_line_int : ∀ t : ℝ, 0 < t →
      Integrable (fun y : ℝ => inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) volume := by
    intro t ht
    refine ((integrable_exp_neg_abs hcu_pos).const_mul (Cu * t ^ (-(1 / 4 : ℝ)))).mono' ?_ ?_
    · have hcomp : Measurable (fun y : ℝ =>
          (fun u : ℝ => if 0 < u then inp.G0Radial u else 0) (Real.sqrt (t ^ 2 + y ^ 2))) :=
        hG0_meas_ind.comp (by fun_prop)
      refine hcomp.aestronglyMeasurable.congr (ae_of_all _ fun y => ?_)
      have hpos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      simp [hpos]
    · refine ae_of_all _ (fun y => ?_)
      have hpos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hb := hG0_all (Real.sqrt (t ^ 2 + y ^ 2)) hpos
      rw [Real.norm_of_nonneg hb.1]
      have hge_t : t ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hge_y : |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have h1 : (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ht hge_t (by norm_num)
      have h2 : Real.exp (-cu * Real.sqrt (t ^ 2 + y ^ 2)) ≤ Real.exp (-cu * |y|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))
          ≤ Cu * (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) * Real.exp (-cu * Real.sqrt (t ^ 2 + y ^ 2)) := hb.2
        _ ≤ Cu * t ^ (-(1 / 4 : ℝ)) * Real.exp (-cu * |y|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCu_pos.le) h2 (by positivity) (by positivity)
  -- `k` is continuous on `(0, ∞)`
  have hk_cont : ContinuousOn k (Set.Ioi (0 : ℝ)) := by
    intro t₀ ht₀
    have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
    refine ContinuousAt.continuousWithinAt ?_
    let D : Set ℝ := {r : ℝ | 0 < r ∧ ¬ ContinuousAt inp.G0Radial r}
    have hD_cnt : D.Countable := countable_not_continuousAt_of_antitoneOn hG0_anti
    have hpre_cnt : {y : ℝ | Real.sqrt (t₀ ^ 2 + y ^ 2) ∈ D}.Countable := by
      have hsub : {y : ℝ | Real.sqrt (t₀ ^ 2 + y ^ 2) ∈ D} ⊆
          (fun r : ℝ => Real.sqrt (r ^ 2 - t₀ ^ 2)) '' D ∪
          (fun r : ℝ => -Real.sqrt (r ^ 2 - t₀ ^ 2)) '' D := by
        intro y hy
        have hsq : Real.sqrt (t₀ ^ 2 + y ^ 2) ^ 2 - t₀ ^ 2 = y ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
        by_cases hy0 : 0 ≤ y
        · exact Or.inl ⟨Real.sqrt (t₀ ^ 2 + y ^ 2), hy, by dsimp only; rw [hsq, Real.sqrt_sq hy0]⟩
        · exact Or.inr ⟨Real.sqrt (t₀ ^ 2 + y ^ 2), hy, by dsimp only; rw [hsq, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hy0), neg_neg]⟩
      exact ((hD_cnt.image _).union (hD_cnt.image _)).mono hsub
    have hae_cont : ∀ᵐ y : ℝ ∂volume,
        ContinuousAt (fun t : ℝ => inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) t₀ := by
      have hnull : volume {y : ℝ | Real.sqrt (t₀ ^ 2 + y ^ 2) ∈ D} = 0 := hpre_cnt.measure_zero volume
      rw [ae_iff]
      refine measure_mono_null (fun y hy => ?_) hnull
      show Real.sqrt (t₀ ^ 2 + y ^ 2) ∈ D
      have hpos : 0 < Real.sqrt (t₀ ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      refine ⟨hpos, fun hcg => hy ?_⟩
      have hc2 : ContinuousAt (fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2)) t₀ :=
        (by fun_prop : Continuous (fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2))).continuousAt
      exact ContinuousAt.comp (g := inp.G0Radial) (f := fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2)) hcg hc2
    refine continuousAt_of_dominated (bound := fun y : ℝ => Cu * (t₀ / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-cu * |y|))
      ?_ ?_ ((integrable_exp_neg_abs hcu_pos).const_mul _) hae_cont
    · filter_upwards [Ioi_mem_nhds (by linarith : t₀ / 2 < t₀)] with t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      exact (hG0_line_int t ht_pos).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (by linarith : t₀ / 2 < t₀)] with t ht
      have ht_ge : t₀ / 2 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
      have ht_pos : 0 < t := by linarith
      refine ae_of_all _ (fun y => ?_)
      have hpos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hb := hG0_all (Real.sqrt (t ^ 2 + y ^ 2)) hpos
      rw [Real.norm_of_nonneg hb.1]
      have hge_t : t₀ / 2 ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc t₀ / 2 ≤ t := ht_ge
          _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hge_y : |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have h1 : (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) ≤ (t₀ / 2) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos ht₀_pos) hge_t (by norm_num)
      have h2 : Real.exp (-cu * Real.sqrt (t ^ 2 + y ^ 2)) ≤ Real.exp (-cu * |y|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))
          ≤ Cu * (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-(1 / 4 : ℝ)) * Real.exp (-cu * Real.sqrt (t ^ 2 + y ^ 2)) := hb.2
        _ ≤ Cu * (t₀ / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (-cu * |y|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCu_pos.le) h2 (by positivity) (by positivity)
  -- Completely monotone finite differences for `k` from `inp.row_transfer_cm`
  have hrow_sum_tendsto : ∀ (mR : ℕ → ℕ) (t : ℝ), 0 < t →
      Tendsto (fun R : ℕ => (mR R : ℝ) / (R : ℝ)) atTop (𝓝 t) →
      Tendsto (fun R : ℕ => (R : ℝ) ^ (-(3 / 4 : ℝ)) * ∑' y : ℤ, cov0Lat R ((mR R : ℤ), y))
        atTop (𝓝 (k t)) := by
    intro mR t ht hmR
    have hstep_lim : Tendsto (fun R : ℕ =>
        ∫ y : ℝ, (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋)) atTop (𝓝 (k t)) := by
      have hev_m : ∀ᶠ (R : ℕ) in atTop, t / 2 ≤ (mR R : ℝ) / (R : ℝ) :=
        hmR.eventually (Ici_mem_nhds (by linarith : t / 2 < t))
      let bound : ℝ → ℝ := fun y => Cu * (t / 2) ^ (-(1 / 4 : ℝ)) * Real.exp (cu) * Real.exp (-cu * |y|)
      have hbound_int : Integrable bound volume :=
        (integrable_exp_neg_abs hcu_pos).const_mul _
      have hmeas_R : ∀ᶠ (R : ℕ) in atTop,
          AEStronglyMeasurable (fun y : ℝ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋))
            volume := by
        filter_upwards with R
        have hm : Measurable (fun y : ℝ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋)) :=
          measurable_const.mul ((measurable_from_top : Measurable (fun z : ℤ => cov0Lat R ((mR R : ℤ), z))).comp
            (measurable_int_floor.comp (measurable_id.mul_const _)))
        exact hm.aestronglyMeasurable
      have hdom_R : ∀ᶠ (R : ℕ) in atTop, ∀ᵐ y : ℝ ∂volume,
          ‖(R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋)‖ ≤ bound y := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hev_m] with R hR hm_ge
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        have hm_pos : 0 < (mR R : ℝ) := by
          have := (le_div_iff₀ hR_pos).mp hm_ge; nlinarith
        refine ae_of_all _ (fun y => ?_)
        have hne : ((mR R : ℤ), ⌊y * (R : ℝ)⌋) ≠ (0, 0) := by
          intro h; have h1 := congrArg Prod.fst h; simp only at h1
          have : (mR R : ℝ) = 0 := by exact_mod_cast h1
          linarith
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cov0Lat_nonneg R _))]
        have hb := hlat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋) hR hne
        have hsn_ge_t : t / 2 ≤ siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ) := by
          have h1 : (mR R : ℝ) ≤ siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) := by
            unfold siteNorm
            calc (mR R : ℝ) = Real.sqrt ((mR R : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
              _ ≤ Real.sqrt ((((mR R : ℤ) : ℝ)) ^ 2 + (⌊y * (R : ℝ)⌋ : ℝ) ^ 2) := by
                  apply Real.sqrt_le_sqrt; norm_cast; nlinarith [sq_nonneg (⌊y * (R : ℝ)⌋ : ℝ)]
          calc t / 2 ≤ (mR R : ℝ) / (R : ℝ) := hm_ge
            _ ≤ siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ) := div_le_div_of_nonneg_right h1 hR_pos.le
        have hsn_ge_y : |y| - 1 ≤ siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ) := by
          have h1 : |(⌊y * (R : ℝ)⌋ : ℝ)| ≤ siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) := by
            unfold siteNorm
            calc |(⌊y * (R : ℝ)⌋ : ℝ)| = Real.sqrt ((⌊y * (R : ℝ)⌋ : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((((mR R : ℤ) : ℝ)) ^ 2 + (⌊y * (R : ℝ)⌋ : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
          have hfl : |y * (R : ℝ) - (⌊y * (R : ℝ)⌋ : ℝ)| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [Int.floor_le (y * (R : ℝ))], by linarith [Int.lt_floor_add_one (y * (R : ℝ))]⟩
          have habs : |y| * (R : ℝ) - (R : ℝ) ≤ |(⌊y * (R : ℝ)⌋ : ℝ)| := by
            have htri := abs_sub_abs_le_abs_sub (y * (R : ℝ)) (⌊y * (R : ℝ)⌋ : ℝ)
            rw [abs_mul, abs_of_pos hR_pos] at htri
            have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
            linarith
          have h2 : |y| - 1 ≤ |(⌊y * (R : ℝ)⌋ : ℝ)| / (R : ℝ) := by
            rw [le_div_iff₀ hR_pos]; linarith
          exact le_trans h2 (div_le_div_of_nonneg_right h1 hR_pos.le)
        have hpow_le : ((R : ℝ) / siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋)) ^ (1 / 4 : ℝ) ≤
            (t / 2) ^ (-(1 / 4 : ℝ)) := by
          have hsn_pos : 0 < siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) := by
            have := lt_of_lt_of_le (half_pos ht) hsn_ge_t
            exact (div_pos_iff_of_pos_right hR_pos).mp this
          rw [show (R : ℝ) / siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) =
              (siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ))⁻¹ by rw [inv_div],
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos (half_pos ht) hsn_ge_t (by norm_num)
        have hexp_le : Real.exp (-cu * siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ)) ≤
            Real.exp cu * Real.exp (-cu * |y|) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [show -cu * siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ) =
              -cu * (siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ)) by ring]
          nlinarith
        calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋)
            ≤ Cu * ((R : ℝ) / siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋)) ^ (1 / 4 : ℝ) *
                Real.exp (-cu * siteNorm ((mR R : ℤ), ⌊y * (R : ℝ)⌋) / (R : ℝ)) := hb
          _ ≤ Cu * (t / 2) ^ (-(1 / 4 : ℝ)) * (Real.exp cu * Real.exp (-cu * |y|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hCu_pos.le) hexp_le (by positivity) (by positivity)
          _ = bound y := by dsimp [bound]; ring
      have hpt_lim : ∀ᵐ y : ℝ ∂volume,
          Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), ⌊y * (R : ℝ)⌋))
            atTop (𝓝 (inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)))) := by
        refine ae_of_all _ (fun y => ?_)
        have hy_lim : Tendsto (fun R : ℕ => (⌊y * (R : ℝ)⌋ : ℝ) / (R : ℝ)) atTop (𝓝 y) := by
          have hlow : Tendsto (fun R : ℕ => y - 1 / (R : ℝ)) atTop (𝓝 y) := tendsto_const_sub_inv y
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
            have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
            rw [le_div_iff₀ hR_pos, sub_mul, one_div_mul_cancel hR_pos.ne']
            linarith [Int.lt_floor_add_one (y * (R : ℝ))]
          · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
            have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
            rw [div_le_iff₀ hR_pos]
            exact Int.floor_le (y * (R : ℝ))
        have hx_ne : ((t, y) : ℝ × ℝ) ≠ (0, 0) := fun h => by linarith [congrArg Prod.fst h]
        exact cim_scaling_limit_thm inp (t, y) hx_ne (fun R => ((mR R : ℤ), ⌊y * (R : ℝ)⌋))
          (by simpa using hmR) hy_lim
      exact tendsto_integral_filter_of_dominated_convergence bound hmeas_R hdom_R hbound_int hpt_lim
    refine hstep_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hmR.eventually (Ici_mem_nhds (by linarith : t / 2 < t))] with R hR hm_ge
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hm_pos : 0 < (mR R : ℝ) := by have := (le_div_iff₀ hR_pos).mp hm_ge; nlinarith
    have hsum_R : Summable (fun z : ℤ => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), z)) := by
      have hsum_exp : Summable (fun z : ℤ => Cu * ((R : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (-(cu / (R : ℝ)) * |(z : ℝ)|)) := by
        have hnat : Summable (fun n : ℕ => Real.exp (-(cu / (R : ℝ)) * (n : ℝ))) := by
          have : (fun n : ℕ => Real.exp (-(cu / (R : ℝ)) * (n : ℝ))) =
              fun n : ℕ => (Real.exp (-(cu / (R : ℝ)))) ^ n := by
            ext n; rw [← Real.exp_natCast_mul]; congr 1; ring
          rw [this]
          exact summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith [show 0 < cu / (R : ℝ) by positivity]))
        have hint_z : Summable (fun z : ℤ => Real.exp (-(cu / (R : ℝ)) * |(z : ℝ)|)) := by
          rw [summable_int_iff_summable_nat_and_neg]
          refine ⟨?_, ?_⟩
          · refine hnat.congr (fun n => by simp)
          · refine hnat.congr (fun n => by simp)
        exact hint_z.mul_left (Cu * (R : ℝ) ^ (1 / 4 : ℝ))
      refine Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity) (cov0Lat_nonneg R _))
        (fun z => ?_) hsum_exp
      have hne : ((mR R : ℤ), z) ≠ (0, 0) := by
        intro h; have h1 := congrArg Prod.fst h; simp only at h1
        have : (mR R : ℝ) = 0 := by exact_mod_cast h1
        linarith
      have hsn_ge1 : 1 ≤ siteNorm ((mR R : ℤ), z) := siteNorm_ge_one hne
      have hsn_ge_z : |(z : ℝ)| ≤ siteNorm ((mR R : ℤ), z) := by
        unfold siteNorm
        calc |(z : ℝ)| = Real.sqrt ((z : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt ((((mR R : ℤ) : ℝ)) ^ 2 + (z : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hb := hlat R ((mR R : ℤ), z) hR hne
      have hpow : ((R : ℝ) / siteNorm ((mR R : ℤ), z)) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hR_pos.le (by linarith)]
        exact div_le_self (by positivity) (Real.one_le_rpow hsn_ge1 (by norm_num))
      have hexp : Real.exp (-cu * siteNorm ((mR R : ℤ), z) / (R : ℝ)) ≤
          Real.exp (-(cu / (R : ℝ)) * |(z : ℝ)|) := by
        apply Real.exp_le_exp.mpr
        rw [show -cu * siteNorm ((mR R : ℤ), z) / (R : ℝ) = -(cu / (R : ℝ)) * siteNorm ((mR R : ℤ), z) by ring]
        exact mul_le_mul_of_nonpos_left hsn_ge_z (by linarith [show 0 < cu / (R : ℝ) by positivity])
      calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((mR R : ℤ), z)
          ≤ Cu * ((R : ℝ) / siteNorm ((mR R : ℤ), z)) ^ (1 / 4 : ℝ) *
              Real.exp (-cu * siteNorm ((mR R : ℤ), z) / (R : ℝ)) := hb
        _ ≤ Cu * (R : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(cu / (R : ℝ)) * |(z : ℝ)|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hCu_pos.le) hexp (by positivity) (by positivity)
    have hsi := (step_integral_1d hR (fun z => mul_nonneg (by positivity) (cov0Lat_nonneg R _)) hsum_R).2
    rw [hsi, tsum_mul_left]
    have hpow_eq : (1 / (R : ℝ)) * (R : ℝ) ^ (1 / 4 : ℝ) = (R : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; norm_num
    rw [← mul_assoc, hpow_eq]
  -- Completely monotone condition for `k`
  have hk_cm : ∀ (j : ℕ) (t ε : ℝ), 0 < t → 0 < ε →
      0 ≤ ∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) * k (t + (i : ℝ) * ε) := by
    intro j t ε ht hε
    let nR : ℕ → ℕ := fun R => max 1 (Nat.floor (t * (R : ℝ)))
    let dR : ℕ → ℕ := fun R => max 1 (Nat.floor (ε * (R : ℝ)))
    have hfloor_div : ∀ (x : ℝ), 0 < x →
        Tendsto (fun R : ℕ => ((max 1 (Nat.floor (x * (R : ℝ))) : ℕ) : ℝ) / (R : ℝ)) atTop (𝓝 x) := by
      intro x hx
      have hlow : Tendsto (fun R : ℕ => x - 1 / (R : ℝ)) atTop (𝓝 x) := tendsto_const_sub_inv x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ),
          (Tendsto.const_mul_atTop hx tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)] with R hR hge
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        rw [max_eq_right (Nat.le_floor (by norm_cast; linarith)), le_div_iff₀ hR_pos, sub_mul,
          one_div_mul_cancel hR_pos.ne']
        linarith [Nat.lt_floor_add_one (x * (R : ℝ))]
      · filter_upwards [eventually_ge_atTop (1 : ℕ),
          (Tendsto.const_mul_atTop hx tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)] with R hR hge
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        rw [max_eq_right (Nat.le_floor (by norm_cast; linarith)), div_le_iff₀ hR_pos]
        exact Nat.floor_le (by positivity)
    have hterm_lim : ∀ i : ℕ,
        Tendsto (fun R : ℕ => (R : ℝ) ^ (-(3 / 4 : ℝ)) *
          ∑' y : ℤ, cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y))
          atTop (𝓝 (k (t + (i : ℝ) * ε))) := by
      intro i
      refine hrow_sum_tendsto (fun R => nR R + i * dR R) (t + (i : ℝ) * ε) (by positivity) ?_
      have h := (hfloor_div t ht).add ((hfloor_div ε hε).const_mul (i : ℝ))
      refine h.congr (fun R => ?_)
      dsimp [nR, dR]; push_cast; ring
    have hsum_lim : Tendsto (fun R : ℕ =>
        ∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) *
          ((R : ℝ) ^ (-(3 / 4 : ℝ)) * ∑' y : ℤ, cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y)))
        atTop (𝓝 (∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) * k (t + (i : ℝ) * ε))) :=
      tendsto_finset_sum_aux (fun i _ => (hterm_lim i).const_mul _)
    refine ge_of_tendsto hsum_lim ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hL_term : ∀ i : ℕ,
        Tendsto (fun L : ℕ => ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          (1 - (y.natAbs : ℝ) / (L : ℝ)) * cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y))
          atTop (𝓝 (∑' y : ℤ, cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y))) := by
      intro i
      set m : ℕ := nR R + i * dR R
      have hm_ge1 : 1 ≤ m := by dsimp [m, nR]; omega
      have hsum_cov : Summable (fun y : ℤ => cov0Lat R ((m : ℤ), y)) := by
        have hnat : Summable (fun n : ℕ => Real.exp (-(cu / (R : ℝ)) * (n : ℝ))) := by
          have : (fun n : ℕ => Real.exp (-(cu / (R : ℝ)) * (n : ℝ))) =
              fun n : ℕ => (Real.exp (-(cu / (R : ℝ)))) ^ n := by
            ext n; rw [← Real.exp_natCast_mul]; congr 1; ring
          rw [this]
          exact summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith [show 0 < cu / (R : ℝ) by positivity]))
        have hint_z : Summable (fun y : ℤ => Real.exp (-(cu / (R : ℝ)) * |(y : ℝ)|)) := by
          rw [summable_int_iff_summable_nat_and_neg]
          exact ⟨hnat.congr (fun n => by simp), hnat.congr (fun n => by simp)⟩
        refine Summable.of_nonneg_of_le (fun y => cov0Lat_nonneg R _) (fun y => ?_)
          (hint_z.mul_left Cu)
        have hne : ((m : ℤ), y) ≠ (0, 0) := by
          intro h; have := congrArg Prod.fst h; simp only at this; omega
        have hsn_ge1 : 1 ≤ siteNorm ((m : ℤ), y) := siteNorm_ge_one hne
        have hsn_ge_y : |(y : ℝ)| ≤ siteNorm ((m : ℤ), y) := by
          unfold siteNorm
          calc |(y : ℝ)| = Real.sqrt ((y : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt (((m : ℤ) : ℝ) ^ 2 + (y : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        have hb := hlat R ((m : ℤ), y) hR hne
        have h1 : (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((m : ℤ), y) ≤
            (R : ℝ) ^ (1 / 4 : ℝ) * (Cu * Real.exp (-(cu / (R : ℝ)) * |(y : ℝ)|)) := by
          have hpow : ((R : ℝ) / siteNorm ((m : ℤ), y)) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.div_rpow hR_pos.le (by linarith)]
            exact div_le_self (by positivity) (Real.one_le_rpow hsn_ge1 (by norm_num))
          have hexp : Real.exp (-cu * siteNorm ((m : ℤ), y) / (R : ℝ)) ≤
              Real.exp (-(cu / (R : ℝ)) * |(y : ℝ)|) := by
            apply Real.exp_le_exp.mpr
            rw [show -cu * siteNorm ((m : ℤ), y) / (R : ℝ) = -(cu / (R : ℝ)) * siteNorm ((m : ℤ), y) by ring]
            exact mul_le_mul_of_nonpos_left hsn_ge_y (by linarith [show 0 < cu / (R : ℝ) by positivity])
          calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R ((m : ℤ), y)
              ≤ Cu * ((R : ℝ) / siteNorm ((m : ℤ), y)) ^ (1 / 4 : ℝ) *
                  Real.exp (-cu * siteNorm ((m : ℤ), y) / (R : ℝ)) := hb
            _ ≤ Cu * (R : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(cu / (R : ℝ)) * |(y : ℝ)|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow hCu_pos.le) hexp (by positivity) (by positivity)
            _ = (R : ℝ) ^ (1 / 4 : ℝ) * (Cu * Real.exp (-(cu / (R : ℝ)) * |(y : ℝ)|)) := by ring
        exact le_of_mul_le_mul_left h1 (by positivity)
      exact tendsto_cesaro_int_sum (fun y => cov0Lat_nonneg R _) hsum_cov
    have hL_sum : Tendsto (fun L : ℕ =>
        (R : ℝ) ^ (-(3 / 4 : ℝ)) * ∑ i ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) *
            ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
              (1 - (y.natAbs : ℝ) / (L : ℝ)) * cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y))
        atTop (𝓝 (∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) *
          ((R : ℝ) ^ (-(3 / 4 : ℝ)) * ∑' y : ℤ, cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y)))) := by
      have h := (tendsto_finset_sum_aux (s := Finset.range (j + 1))
        (fun i _ => (hL_term i).const_mul ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)))).const_mul
        ((R : ℝ) ^ (-(3 / 4 : ℝ)))
      rw [Finset.mul_sum] at h
      have hlim_eq : (∑ i ∈ Finset.range (j + 1), (R : ℝ) ^ (-(3 / 4 : ℝ)) *
          ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * ∑' y : ℤ, cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y))) =
          ∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) *
            ((R : ℝ) ^ (-(3 / 4 : ℝ)) * ∑' y : ℤ, cov0Lat R (((nR R + i * dR R : ℕ) : ℤ), y)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rwa [hlim_eq] at h
    refine ge_of_tendsto hL_sum ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact mul_nonneg (by positivity)
      (row_transfer_cm_thm R (nR R) (dR R) j L (le_max_left _ _) hL)
  -- Apply Bernstein's theorem to `k`
  obtain ⟨lam, hlam_neg, hlam_rep⟩ := inp.bernstein_theorem k hk_cont hk_cm
  -- Show `lam (Set.Iio mu) = 0` from exponential decay of `k`
  have hlam_mu : lam (Set.Iio mu) = 0 := by
    have hIco_zero : ∀ α : ℝ, 0 < α → α < mu → lam (Set.Ico (0 : ℝ) α) = 0 := by
      intro α hα hα_lt
      have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
      set a : ℝ := (α + mu) / (2 * mu)
      have ha_pos : 0 < a := by positivity
      have ha_lt1 : a < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; linarith
      set b : ℝ := Real.sqrt (1 - a ^ 2)
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
      have hk_decay : ∀ t : ℝ, 1 ≤ t →
          k t ≤ (Cu * ∫ y : ℝ, Real.exp (-(mu * b) * |y|)) * Real.exp (-(mu * a) * t) := by
        intro t ht
        have hdom : Integrable (fun y : ℝ => Cu * Real.exp (-(mu * b) * |y|) * Real.exp (-(mu * a) * t)) volume :=
          ((integrable_exp_neg_abs (mul_pos hmu_pos hb_pos)).const_mul Cu).mul_const _
        have hle := integral_mono (hG0_line_int t (by linarith)) hdom (fun y => by
          have hr_ge1 : 1 ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
            calc (1 : ℝ) ≤ t := ht
              _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq (by linarith)).symm
              _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          have hcs : a * t + b * |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
            have hsq : (a * t + b * |y|) ^ 2 ≤ t ^ 2 + y ^ 2 := by
              have hab : a ^ 2 + b ^ 2 = 1 := by
                dsimp [b]; rw [Real.sq_sqrt (by nlinarith)]; ring
              nlinarith [sq_abs y, sq_nonneg (b * t - a * |y|)]
            calc a * t + b * |y| = Real.sqrt ((a * t + b * |y|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hsq
          calc inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))
              ≤ Cu * Real.exp (-mu * Real.sqrt (t ^ 2 + y ^ 2)) := hG0_exp _ hr_ge1
            _ ≤ Cu * Real.exp (-mu * (a * t + b * |y|)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCu_pos.le
            _ = Cu * Real.exp (-(mu * b) * |y|) * Real.exp (-(mu * a) * t) := by
                rw [show -mu * (a * t + b * |y|) = -(mu * b) * |y| + -(mu * a) * t by ring,
                  Real.exp_add]; ring)
        calc k t ≤ ∫ y : ℝ, Cu * Real.exp (-(mu * b) * |y|) * Real.exp (-(mu * a) * t) := hle
          _ = (Cu * ∫ y : ℝ, Real.exp (-(mu * b) * |y|)) * Real.exp (-(mu * a) * t) := by
              rw [integral_mul_const, integral_const_mul]
      -- `lam (Ico 0 α) < ⊤` from integrability of `exp(-s)`
      have hfin_Ico : lam (Set.Ico (0 : ℝ) α) < ⊤ := by
        have hint1 := (hlam_rep 1 one_pos).1
        have hle_lint : ENNReal.ofReal (Real.exp (-α)) * lam (Set.Ico (0 : ℝ) α) ≤
            ∫⁻ s, ‖Real.exp (-1 * s)‖ₑ ∂lam := by
          calc ENNReal.ofReal (Real.exp (-α)) * lam (Set.Ico (0 : ℝ) α)
              = ∫⁻ _ in Set.Ico (0 : ℝ) α, ENNReal.ofReal (Real.exp (-α)) ∂lam := by
                  rw [setLIntegral_const]
            _ ≤ ∫⁻ s in Set.Ico (0 : ℝ) α, ‖Real.exp (-1 * s)‖ₑ ∂lam := by
                  refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun s hs => ?_)
                  rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
                  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hs.2]))
            _ ≤ ∫⁻ s, ‖Real.exp (-1 * s)‖ₑ ∂lam := setLIntegral_le_lintegral _ _
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hle_lint
        exact (not_lt_of_ge hle_lint) hint1.2
      -- Compare `lam (Ico 0 α).toReal * exp(-α t) ≤ C_α * exp(-(mu * a) * t)` as `t → ∞`
      have htoReal_zero : (lam (Set.Ico (0 : ℝ) α)).toReal = 0 := by
        by_contra hne
        have hpos_m : 0 < (lam (Set.Ico (0 : ℝ) α)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        set Cα : ℝ := Cu * ∫ y : ℝ, Real.exp (-(mu * b) * |y|)
        have hCα_nn : 0 ≤ Cα := mul_nonneg hCu_pos.le (integral_nonneg fun _ => (Real.exp_pos _).le)
        have hgap_pos : 0 < mu * a - α := by dsimp [a]; field_simp [hmu_pos.ne']; linarith
        have hlow : ∀ t : ℝ, 1 ≤ t →
            (lam (Set.Ico (0 : ℝ) α)).toReal * Real.exp (-α * t) ≤ Cα * Real.exp (-(mu * a) * t) := by
          intro t ht
          have h1 : (lam (Set.Ico (0 : ℝ) α)).toReal * Real.exp (-α * t) ≤
              ∫ s in Set.Ico (0 : ℝ) α, Real.exp (-t * s) ∂lam := by
            have hconst : ∫ _ in Set.Ico (0 : ℝ) α, Real.exp (-α * t) ∂lam =
                (lam (Set.Ico (0 : ℝ) α)).toReal * Real.exp (-α * t) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
            rw [← hconst]
            refine setIntegral_mono_on (integrableOn_const (hs := hfin_Ico.ne))
              (hlam_rep t (by linarith)).1.integrableOn measurableSet_Ico (fun s hs => ?_)
            exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
          have h2 : ∫ s in Set.Ico (0 : ℝ) α, Real.exp (-t * s) ∂lam ≤
              ∫ s, Real.exp (-t * s) ∂lam :=
            setIntegral_le_integral (hlam_rep t (by linarith)).1 (ae_of_all _ fun _ => (Real.exp_pos _).le)
          rw [← (hlam_rep t (by linarith)).2] at h2
          exact le_trans (le_trans h1 h2) (hk_decay t ht)
        set t : ℝ := max 1 ((Real.log ((Cα + 1) / (lam (Set.Ico (0 : ℝ) α)).toReal) + 1) / (mu * a - α))
        have hlt := hlow t (le_max_left _ _)
        have hmul : (lam (Set.Ico (0 : ℝ) α)).toReal * Real.exp ((mu * a - α) * t) ≤ Cα := by
          have hstep := mul_le_mul_of_nonneg_right hlt (Real.exp_pos ((mu * a) * t)).le
          have hl : (lam (Set.Ico (0 : ℝ) α)).toReal * Real.exp (-α * t) * Real.exp (mu * a * t) =
              (lam (Set.Ico (0 : ℝ) α)).toReal * Real.exp ((mu * a - α) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          have hr : Cα * Real.exp (-(mu * a) * t) * Real.exp (mu * a * t) = Cα := by
            rw [mul_assoc, ← Real.exp_add, show -(mu * a) * t + mu * a * t = 0 by ring, Real.exp_zero, mul_one]
          linarith
        have ht_ge : Real.log ((Cα + 1) / (lam (Set.Ico (0 : ℝ) α)).toReal) + 1 ≤ (mu * a - α) * t := by
          have h := le_max_right (1 : ℝ) ((Real.log ((Cα + 1) / (lam (Set.Ico (0 : ℝ) α)).toReal) + 1) / (mu * a - α))
          rwa [div_le_iff₀ hgap_pos, mul_comm] at h
        have hexp_gt : (Cα + 1) / (lam (Set.Ico (0 : ℝ) α)).toReal < Real.exp ((mu * a - α) * t) := by
          calc (Cα + 1) / (lam (Set.Ico (0 : ℝ) α)).toReal
              = Real.exp (Real.log ((Cα + 1) / (lam (Set.Ico (0 : ℝ) α)).toReal)) :=
                (Real.exp_log (div_pos (by linarith) hpos_m)).symm
            _ < Real.exp ((mu * a - α) * t) := Real.exp_lt_exp.mpr (by linarith)
        have := mul_lt_mul_of_pos_left hexp_gt hpos_m
        rw [mul_div_cancel₀ _ hpos_m.ne'] at this
        linarith
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right hfin_Ico.ne
    have hunion : Set.Iio mu = Set.Iio (0 : ℝ) ∪ ⋃ n : ℕ, Set.Ico (0 : ℝ) (mu - 1 / ((n : ℝ) + 2)) := by
      ext s; simp only [Set.mem_Iio, Set.mem_union, Set.mem_iUnion, Set.mem_Ico]
      constructor
      · intro hs
        by_cases h0 : s < 0
        · exact Or.inl h0
        · refine Or.inr ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (mu - s))
          refine ⟨n, not_lt.mp h0, ?_⟩
          have hpos : 0 < mu - s := by linarith
          have h1 : 1 / ((n : ℝ) + 2) < mu - s := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ hpos).mp hn
            nlinarith
          linarith
      · rintro (h | ⟨n, _, h⟩)
        · unfold mu kappa; linarith
        · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
    rw [hunion]
    refine measure_union_null hlam_neg (measure_iUnion_null fun n => ?_)
    have hmu8 : mu = 8 := by unfold mu kappa; norm_num
    refine hIco_zero _ ?_ ?_
    · rw [hmu8]; have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  -- Define `ρ0 := lam.withDensity (fun s => ENNReal.ofReal (2 * s))`
  let ρ0 : Measure ℝ := lam.withDensity (fun s => ENNReal.ofReal (2 * s))
  have hρ0_supp : ρ0 (Set.Iio mu) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr hlam_mu, lintegral_zero_measure]
  have h2s_meas : Measurable (fun s : ℝ => ENNReal.ofReal (2 * s)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)
  have hae_lam_mu : ∀ᵐ s ∂lam, mu ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) hlam_mu
  have hae_ρ0_mu : ∀ᵐ s ∂ρ0, mu ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) hρ0_supp
  -- Integrability of `(1/(2π)) * besselK0 (s * r)` w.r.t. `ρ0` for all `r > 0`
  have hρ0_int : ∀ r : ℝ, 0 < r → Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0 := by
    intro r hr
    rw [integrable_withDensity_iff h2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hlam_half := (hlam_rep (r / 2) (half_pos hr)).1
    set Cr : ℝ := (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) * (4 / r))
    refine (hlam_half.const_mul Cr).mono' ?_ ?_
    · have hK_meas : Measurable (fun s : ℝ => besselK0 (s * r)) := by
        unfold besselK0
        have hsm : StronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-(p.1 * r) * Real.cosh p.2)) :=
          (by fun_prop : Measurable _).stronglyMeasurable
        exact (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [hae_lam_mu] with s hs
      have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
      have hsr_pos : 0 < s * r := mul_pos hs_pos hr
      have hK_nn : 0 ≤ besselK0 (s * r) := (besselK0_pos hsr_pos).le
      rw [ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg (by positivity)]
      have hKb := besselK0_le_sqrt_rpow hsr_pos
      have hs_exp : (2 * s) * s ^ (-(1 / 2 : ℝ)) ≤ (4 / r) * Real.exp ((r / 2) * s) := by
        have h1 : s ≤ (2 / r) * Real.exp ((r / 2) * s) := by
          have := Real.add_one_le_exp ((r / 2) * s)
          have h2 : (r / 2) * s ≤ Real.exp ((r / 2) * s) := by linarith
          calc s = (2 / r) * ((r / 2) * s) := by field_simp [hr.ne']
            _ ≤ (2 / r) * Real.exp ((r / 2) * s) := mul_le_mul_of_nonneg_left h2 (by positivity)
        have h2 : s ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
          (by unfold mu kappa at hs; linarith) (by norm_num)
        calc (2 * s) * s ^ (-(1 / 2 : ℝ)) ≤ (2 * s) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * s := mul_one _
          _ ≤ 2 * ((2 / r) * Real.exp ((r / 2) * s)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (4 / r) * Real.exp ((r / 2) * s) := by ring
      have hexp_eq : Real.exp ((r / 2) * s) * Real.exp (-(s * r)) = Real.exp (-(r / 2) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (1 / (2 * Real.pi)) * besselK0 (s * r) * (2 * s)
          ≤ (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (s * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r))) * (2 * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKb (by positivity)) (by positivity)
        _ = (1 / (2 * Real.pi)) * Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) *
            ((2 * s) * s ^ (-(1 / 2 : ℝ))) * Real.exp (-(s * r)) := by
            rw [Real.mul_rpow hs_pos.le hr.le]; ring
        _ ≤ (1 / (2 * Real.pi)) * Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) *
            ((4 / r) * Real.exp ((r / 2) * s)) * Real.exp (-(s * r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_exp (by positivity)) (by positivity)
        _ = Cr * Real.exp (-(r / 2) * s) := by
            dsimp [Cr]
            calc (1 / (2 * Real.pi)) * Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) *
                  ((4 / r) * Real.exp ((r / 2) * s)) * Real.exp (-(s * r))
                = (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) * (4 / r)) *
                  (Real.exp ((r / 2) * s) * Real.exp (-(s * r))) := by ring
              _ = (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) * (4 / r)) *
                  Real.exp (-(r / 2) * s) := by rw [hexp_eq]
  -- `klTransform ρ0` is continuous on `(0, ∞)`
  have hkl_cont : ContinuousOn (klTransform ρ0) (Set.Ioi (0 : ℝ)) := by
    intro r₀ hr₀
    have hr₀_pos : 0 < r₀ := Set.mem_Ioi.mp hr₀
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated
      (bound := fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * (r₀ / 2))) ?_ ?_
      (hρ0_int (r₀ / 2) (half_pos hr₀_pos)) ?_
    · filter_upwards [Ioi_mem_nhds hr₀_pos] with r hr
      exact (hρ0_int r (Set.mem_Ioi.mp hr)).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (by linarith : r₀ / 2 < r₀)] with r hr
      filter_upwards [hae_ρ0_mu] with s hs
      have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
      have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
      have hKpos : 0 < besselK0 (s * r) := besselK0_pos (mul_pos hs_pos hr_pos)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (besselK0_anti (mul_pos hs_pos (half_pos hr₀_pos)) (by nlinarith [Set.mem_Ioi.mp hr]))
        (by positivity)
    · filter_upwards [hae_ρ0_mu] with s hs
      have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
      exact ((besselK0_continuousOn.continuousAt (Ioi_mem_nhds (mul_pos hs_pos hr₀_pos))).comp
        (continuousAt_const.mul continuousAt_id)).const_mul _
  -- `lineLaplace ρ0 t = k t` for all `t > 0`
  have hlap_eq_k : ∀ t : ℝ, 0 < t →
      Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ0 ∧ lineLaplace ρ0 t = k t := by
    intro t ht
    have hint_lap : Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ0 := by
      rw [integrable_withDensity_iff h2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine (hlam_rep t ht).1.congr ?_
      filter_upwards [hae_lam_mu] with s hs
      have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
      rw [ENNReal.toReal_ofReal (by positivity)]
      field_simp [hs_pos.ne']
    refine ⟨hint_lap, ?_⟩
    unfold lineLaplace
    rw [integral_withDensity_eq_integral_toReal_smul h2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      (hlam_rep t ht).2]
    refine integral_congr_ae ?_
    filter_upwards [hae_lam_mu] with s hs
    have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hs_pos.ne']
  -- Line integral of `klTransform ρ0` equals `lineLaplace ρ0 t = k t` via Fubini + `besselK0_line_integral`
  have hkl_line : ∀ t : ℝ, 0 < t →
      Integrable (fun y : ℝ => klTransform ρ0 (Real.sqrt (t ^ 2 + y ^ 2))) volume ∧
      (∫ y : ℝ, klTransform ρ0 (Real.sqrt (t ^ 2 + y ^ 2))) = k t := by
    intro t ht
    have hρ0_Iic : ∀ R : ℝ, ρ0 (Set.Iic R) < ⊤ := by
      intro R
      by_cases hR : R < mu
      · have hsub : Set.Iic R ⊆ Set.Iio mu := fun _ h => lt_of_le_of_lt h hR
        rw [measure_mono_null hsub hρ0_supp]; exact ENNReal.zero_lt_top
      · push_neg at hR
        have hR_pos : 0 < R := by unfold mu kappa at hR; linarith
        have hint1 := hρ0_int 1 one_pos
        have hKR_pos : 0 < besselK0 R := besselK0_pos hR_pos
        have hpos_K : 0 < (1 / (2 * Real.pi)) * besselK0 R := by positivity
        have hle_lint : ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 R) * ρ0 (Set.Icc mu R) ≤
            ∫⁻ s, ‖(1 / (2 * Real.pi)) * besselK0 (s * 1)‖ₑ ∂ρ0 := by
          calc ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 R) * ρ0 (Set.Icc mu R)
              = ∫⁻ _ in Set.Icc mu R, ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 R) ∂ρ0 := by
                  rw [setLIntegral_const]
            _ ≤ ∫⁻ s in Set.Icc mu R, ‖(1 / (2 * Real.pi)) * besselK0 (s * 1)‖ₑ ∂ρ0 := by
                  refine setLIntegral_mono_ae ?_ (ae_of_all _ fun s hs => ?_)
                  · have hK_meas : Measurable (fun s : ℝ => besselK0 (s * 1)) := by
                      unfold besselK0
                      exact (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
                        Real.exp (-(p.1 * 1) * Real.cosh p.2))).stronglyMeasurable).integral_prod_right'
                        (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
                    exact (measurable_const.mul hK_meas).enorm.aemeasurable
                  · have hs_pos : 0 < s := by unfold mu kappa at hs; linarith [hs.1]
                    have hKs_pos : 0 < besselK0 s := besselK0_pos hs_pos
                    rw [mul_one, Real.enorm_eq_ofReal (by positivity)]
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (besselK0_anti hs_pos hs.2) (by positivity))
            _ ≤ ∫⁻ s, ‖(1 / (2 * Real.pi)) * besselK0 (s * 1)‖ₑ ∂ρ0 := setLIntegral_le_lintegral _ _
        have hfin_Icc : ρ0 (Set.Icc mu R) < ⊤ := by
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_K).ne'] at hle_lint
          exact (not_lt_of_ge hle_lint) hint1.2
        have hun : Set.Iic R = Set.Iio mu ∪ Set.Icc mu R := by
          ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
          exact ⟨fun h => if hlt : s < mu then Or.inl hlt else Or.inr ⟨le_of_not_gt hlt, h⟩,
            fun h => h.elim (fun h1 => le_trans h1.le hR) (fun h2 => h2.2)⟩
        rw [hun]
        exact lt_of_le_of_lt (measure_union_le _ _) (by rw [hρ0_supp, zero_add]; exact hfin_Icc)
    have : SigmaFinite ρ0 := ⟨⟨{
      set := fun n => Set.Iic (n : ℝ)
      set_mem := fun _ => trivial
      finite := fun n => hρ0_Iic (n : ℝ)
      spanning := Set.iUnion_eq_univ_iff.mpr (fun x => by
        obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩)
    }⟩⟩
    let Φ : ℝ × ℝ → ℝ := fun p => (1 / (2 * Real.pi)) * besselK0 (p.2 * Real.sqrt (t ^ 2 + p.1 ^ 2))
    have hΦ_meas : AEStronglyMeasurable Φ (volume.prod ρ0) := by
      have hK_meas : Measurable (fun p : ℝ × ℝ => besselK0 (p.2 * Real.sqrt (t ^ 2 + p.1 ^ 2))) := by
        unfold besselK0
        have hsm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
            Real.exp (-(q.1.2 * Real.sqrt (t ^ 2 + q.1.1 ^ 2)) * Real.cosh q.2)) :=
          (by fun_prop : Measurable _).stronglyMeasurable
        exact (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
      exact (measurable_const.mul hK_meas).aestronglyMeasurable
    have hΦ_int : Integrable Φ (volume.prod ρ0) := by
      rw [integrable_prod_iff' hΦ_meas]
      constructor
      · filter_upwards [hae_ρ0_mu] with s hs
        have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
        exact (besselK0_line_integrable hs_pos ht).const_mul (1 / (2 * Real.pi))
      · refine (hlap_eq_k t ht).1.congr ?_
        filter_upwards [hae_ρ0_mu] with s hs
        have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
        have h1 : ∀ y : ℝ, ‖Φ (y, s)‖ = (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) := fun y => by
          have hKp : 0 < besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) :=
            besselK0_pos (mul_pos hs_pos (Real.sqrt_pos.mpr (by positivity)))
          exact Real.norm_of_nonneg (by positivity)
        simp_rw [h1]
        rw [integral_const_mul, besselK0_line_integral hs_pos ht]
        field_simp [Real.pi_pos.ne', hs_pos.ne']
    have hint_y : Integrable (fun y : ℝ => klTransform ρ0 (Real.sqrt (t ^ 2 + y ^ 2))) volume :=
      hΦ_int.integral_prod_left
    refine ⟨hint_y, ?_⟩
    change (∫ y : ℝ, ∫ s : ℝ, Φ (y, s) ∂ρ0) = k t
    rw [integral_integral_swap (f := fun y s => Φ (y, s)) hΦ_int, ← (hlap_eq_k t ht).2]
    unfold lineLaplace
    refine integral_congr_ae ?_
    filter_upwards [hae_ρ0_mu] with s hs
    have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
    dsimp [Φ]
    rw [integral_const_mul, besselK0_line_integral hs_pos ht]
    field_simp [Real.pi_pos.ne', hs_pos.ne']
  -- Integrability of `u * |G0Radial u - klTransform ρ0 u|` on `Ioi r` for `r > 0`
  have hdiff_u_int : ∀ r : ℝ, 0 < r →
      IntegrableOn (fun u : ℝ => u * |inp.G0Radial u - klTransform ρ0 u|) (Set.Ioi r) volume := by
    intro r hr
    have hkl_decay : ∀ u : ℝ, r ≤ u →
        0 ≤ klTransform ρ0 u ∧
        klTransform ρ0 u ≤ klTransform ρ0 (r / 2) * Real.exp (-mu * (u - r / 2)) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hr hu
      constructor
      · unfold klTransform
        refine integral_nonneg_of_ae ?_
        filter_upwards [hae_ρ0_mu] with s hs
        have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
        exact mul_nonneg (by positivity) (besselK0_pos (mul_pos hs_pos hu_pos)).le
      · unfold klTransform
        rw [← integral_mul_const]
        refine integral_mono_ae (hρ0_int u hu_pos) ((hρ0_int (r / 2) (half_pos hr)).mul_const _) ?_
        filter_upwards [hae_ρ0_mu] with s hs
        have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
        have hratio : 1 ≤ u / (r / 2) := (one_le_div (half_pos hr)).mpr (by linarith)
        have hK := besselK0_mul_le_exp_mul (mul_pos hs_pos (half_pos hr)) hratio
        have harg1 : s * (r / 2) * (u / (r / 2)) = s * u := by field_simp [hr.ne']
        have harg2 : -(s * (r / 2)) * (u / (r / 2) - 1) = -s * (u - r / 2) := by field_simp [hr.ne']
        rw [harg1, harg2] at hK
        have hexp : Real.exp (-s * (u - r / 2)) ≤ Real.exp (-mu * (u - r / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc (1 / (2 * Real.pi)) * besselK0 (s * u)
            ≤ (1 / (2 * Real.pi)) * (Real.exp (-s * (u - r / 2)) * besselK0 (s * (r / 2))) :=
              mul_le_mul_of_nonneg_left hK (by positivity)
          _ ≤ (1 / (2 * Real.pi)) * (Real.exp (-mu * (u - r / 2)) * besselK0 (s * (r / 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (besselK0_pos (mul_pos hs_pos (half_pos hr))).le) (by positivity)
          _ = (1 / (2 * Real.pi)) * besselK0 (s * (r / 2)) * Real.exp (-mu * (u - r / 2)) := by ring
    set c0 : ℝ := min cu mu
    have hc0_pos : 0 < c0 := lt_min hcu_pos (by unfold mu kappa; norm_num)
    have hint_uexp : IntegrableOn (fun u : ℝ => u * Real.exp (-c0 * u)) (Set.Ioi r) volume := by
      have hexp := integrableOn_exp_mul_Ioi (by linarith : -(c0 / 2) < 0) r
      refine (hexp.const_mul (2 / c0)).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
      have hu_pos : 0 < u := lt_trans hr (Set.mem_Ioi.mp hu)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (c0 / 2) * u ≤ Real.exp ((c0 / 2) * u) := by linarith [Real.add_one_le_exp ((c0 / 2) * u)]
      have h2 : u ≤ (2 / c0) * Real.exp ((c0 / 2) * u) := by
        calc u = (2 / c0) * ((c0 / 2) * u) := by field_simp [hc0_pos.ne']
          _ ≤ (2 / c0) * Real.exp ((c0 / 2) * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      calc u * Real.exp (-c0 * u) ≤ (2 / c0) * Real.exp ((c0 / 2) * u) * Real.exp (-c0 * u) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2 / c0) * Real.exp (-(c0 / 2) * u) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    set M : ℝ := Cu * r ^ (-(1 / 4 : ℝ)) + klTransform ρ0 (r / 2) * Real.exp (mu * (r / 2))
    refine (hint_uexp.const_mul M).mono' ?_ ?_
    · have h1 : AEMeasurable (fun u : ℝ => inp.G0Radial u) (volume.restrict (Set.Ioi r)) :=
        hG0_meas_ind.aemeasurable.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
          (ae_of_all _ fun u hu => by simp [lt_trans hr (Set.mem_Ioi.mp hu)]))
      have h2 : AEMeasurable (klTransform ρ0) (volume.restrict (Set.Ioi r)) :=
        (hkl_cont.mono (Set.Ioi_subset_Ioi hr.le)).aemeasurable measurableSet_Ioi
      exact (measurable_id.aemeasurable.mul
        (continuous_abs.measurable.comp_aemeasurable (h1.sub h2))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun u hu => ?_))
      have hu_gt : r < u := Set.mem_Ioi.mp hu
      have hu_pos : 0 < u := lt_trans hr hu_gt
      rw [Real.norm_of_nonneg (by positivity)]
      have hG := hG0_all u hu_pos
      have hK := hkl_decay u hu_gt.le
      have habs : |inp.G0Radial u - klTransform ρ0 u| ≤ inp.G0Radial u + klTransform ρ0 u := by
        rw [abs_le]; constructor <;> linarith [hG.1, hK.1]
      have hG_le : inp.G0Radial u ≤ Cu * r ^ (-(1 / 4 : ℝ)) * Real.exp (-c0 * u) := by
        calc inp.G0Radial u ≤ Cu * u ^ (-(1 / 4 : ℝ)) * Real.exp (-cu * u) := hG.2
          _ ≤ Cu * r ^ (-(1 / 4 : ℝ)) * Real.exp (-c0 * u) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hu_gt.le (by norm_num)) hCu_pos.le)
                (Real.exp_le_exp.mpr (by nlinarith [min_le_left cu mu])) (by positivity) (by positivity)
      have hK_nn_half : 0 ≤ klTransform ρ0 (r / 2) := by
        unfold klTransform
        refine integral_nonneg_of_ae (hae_ρ0_mu.mono fun s hs => ?_)
        have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
        exact mul_nonneg (by positivity) (besselK0_pos (mul_pos hs_pos (half_pos hr))).le
      have hK_le : klTransform ρ0 u ≤ klTransform ρ0 (r / 2) * Real.exp (mu * (r / 2)) * Real.exp (-c0 * u) := by
        calc klTransform ρ0 u ≤ klTransform ρ0 (r / 2) * Real.exp (-mu * (u - r / 2)) := hK.2
          _ = klTransform ρ0 (r / 2) * Real.exp (mu * (r / 2)) * Real.exp (-mu * u) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ klTransform ρ0 (r / 2) * Real.exp (mu * (r / 2)) * Real.exp (-c0 * u) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [min_le_right cu mu])) (by positivity)
      calc u * |inp.G0Radial u - klTransform ρ0 u|
          ≤ u * (inp.G0Radial u + klTransform ρ0 u) := mul_le_mul_of_nonneg_left habs hu_pos.le
        _ ≤ u * (M * Real.exp (-c0 * u)) := by
            refine mul_le_mul_of_nonneg_left ?_ hu_pos.le
            dsimp [M]; linarith
        _ = M * (u * Real.exp (-c0 * u)) := by ring
  -- Apply Abel inversion to obtain `G0Radial r = klTransform ρ0 r` for all `r > 0`!
  have hG0_eq_kl : ∀ r : ℝ, 0 < r → inp.G0Radial r = klTransform ρ0 r :=
    abel_inversion_eq hG0_anti hkl_cont hG0_line_int (fun t ht => (hkl_line t ht).1)
      hdiff_u_int (fun t ht => ((hkl_line t ht).2).symm)
  exact ⟨ρ0, hρ0_supp, fun r hr => ⟨hρ0_int r hr, hG0_eq_kl r hr⟩, hlap_eq_k, hG0_line_int⟩

/-- Part 2 of Proposition 2.1: two-wall measure properties + exact match on `[μ, 2μ)` via
Stieltjes inversion. -/
private lemma prop_2_1_density_Ico (inp : PublishedZeroFieldInputs) (ρ0 : Measure ℝ)
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hlap_eq_k : ∀ t : ℝ, 0 < t →
      Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ0 ∧
      lineLaplace ρ0 t = ∫ y : ℝ, inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)))
    (hG0_line_int : ∀ t : ℝ, 0 < t →
      Integrable (fun y : ℝ => inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) volume) :
    rho0TwoWallMeasure (Set.Iio mu) = 0 ∧
    Measurable (fun s : ℝ => ENNReal.ofReal (rho0Density s)) ∧
    (∀ r : ℝ, 0 < r →
      Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) rho0TwoWallMeasure ∧
      M0 ^ 2 * twoWallE kappa r = klTransform rho0TwoWallMeasure r) ∧
    ρ0.restrict (Set.Ico mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Ico mu (2 * mu)) := by
  have hrho'_supp : rho0TwoWallMeasure (Set.Iio mu) = 0 := by
    unfold rho0TwoWallMeasure
    rw [withDensity_apply _ measurableSet_Iio]
    have hzero : ∫⁻ s in Set.Iio mu, (0 : ENNReal) = 0 := lintegral_zero
    rw [← hzero]
    refine setLIntegral_congr_fun measurableSet_Iio (fun s hs => ?_)
    unfold rho0Density
    rw [if_neg (not_le.mpr (Set.mem_Iio.mp hs)), ENNReal.ofReal_zero]
  have hrho'_meas : Measurable (fun s : ℝ => ENNReal.ofReal (rho0Density s)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold rho0Density
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  have hrho'_kl : ∀ r : ℝ, 0 < r →
      Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) rho0TwoWallMeasure ∧
      M0 ^ 2 * twoWallE kappa r = klTransform rho0TwoWallMeasure r := by
    intro r hr
    have hK_meas : Measurable (fun s : ℝ => besselK0 (s * r)) := by
      unfold besselK0
      exact (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 * r) * Real.cosh p.2))).stronglyMeasurable).integral_prod_right'
        (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
    have hint_vol : IntegrableOn (fun s : ℝ =>
        ((1 / (2 * Real.pi)) * besselK0 (s * r)) * rho0Density s) (Set.Ici mu) volume := by
      have hexp : IntegrableOn (fun s : ℝ => Real.exp (-r * s)) (Set.Ici mu) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        exact integrableOn_exp_mul_Ioi (by linarith : -r < 0) mu
      set Cr : ℝ := (2 * M0 ^ 2 / Real.pi) * (1 / (2 * Real.pi)) * Real.sqrt Real.pi * (mu * r) ^ (-(1 / 2 : ℝ))
      refine (hexp.const_mul Cr).mono' (by unfold rho0Density; exact ((measurable_const.mul hK_meas).mul (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun s hs => ?_))
      have hsmu : mu ≤ s := Set.mem_Ici.mp hs
      have hs_pos : 0 < s := by unfold mu kappa at hsmu; linarith
      have hsr_pos : 0 < s * r := mul_pos hs_pos hr
      have hK_pos : 0 < besselK0 (s * r) := besselK0_pos hsr_pos
      have hrho_nn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hsmu]; positivity
      rw [Real.norm_of_nonneg (by positivity)]
      have hrho_le : rho0Density s ≤ 2 * M0 ^ 2 / Real.pi := by
        unfold rho0Density; rw [if_pos hsmu]
        have h1 : Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2 ≤ 1 := by
          have hsq : Real.sqrt (s ^ 2 - mu ^ 2) ≤ s := by
            calc Real.sqrt (s ^ 2 - mu ^ 2) ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = s := Real.sqrt_sq hs_pos.le
          rw [div_le_one (by positivity)]; unfold mu kappa at hsmu; nlinarith
        calc (2 * M0 ^ 2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2)
            ≤ (2 * M0 ^ 2 / Real.pi) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * M0 ^ 2 / Real.pi := mul_one _
      have hKb := besselK0_le_sqrt_rpow hsr_pos
      have hrpow : (s * r) ^ (-(1 / 2 : ℝ)) ≤ (mu * r) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by unfold mu kappa; positivity) (by nlinarith) (by norm_num)
      have hK_step : besselK0 (s * r) ≤ Real.sqrt Real.pi * (mu * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r)) :=
        le_trans hKb (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg _)) (by positivity))
      calc ((1 / (2 * Real.pi)) * besselK0 (s * r)) * rho0Density s
          ≤ ((1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (mu * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r)))) *
              (2 * M0 ^ 2 / Real.pi) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK_step (by positivity)) hrho_le hrho_nn (by positivity)
        _ = Cr * Real.exp (-r * s) := by dsimp [Cr]; rw [show -(s * r) = -r * s by ring]; ring
    have hint_rho' : Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) rho0TwoWallMeasure := by
      unfold rho0TwoWallMeasure
      rw [integrable_withDensity_iff hrho'_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq_ind : (fun s : ℝ => ((1 / (2 * Real.pi)) * besselK0 (s * r)) * (ENNReal.ofReal (rho0Density s)).toReal) =
          Set.indicator (Set.Ici mu) (fun s : ℝ => ((1 / (2 * Real.pi)) * besselK0 (s * r)) * rho0Density s) := by
        ext s; by_cases hs : mu ≤ s
        · have hnn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hs]; positivity
          simp [Set.indicator_of_mem (Set.mem_Ici.mpr hs), ENNReal.toReal_ofReal hnn]
        · simp [Set.indicator_of_notMem (show s ∉ Set.Ici mu from hs), rho0Density, hs]
      rw [heq_ind]
      exact (integrable_indicator_iff measurableSet_Ici).mpr hint_vol
    refine ⟨hint_rho', ?_⟩
    have hκ_pos : 0 < kappa := by unfold kappa; norm_num
    have h25 := (lem_2_5 hκ_pos).1 r hr
    have h2k : 2 * kappa = mu := rfl
    rw [h2k] at h25
    rw [h25, ← integral_const_mul]
    unfold klTransform rho0TwoWallMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hrho'_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have heq_ind : (fun s : ℝ => (ENNReal.ofReal (rho0Density s)).toReal • ((1 / (2 * Real.pi)) * besselK0 (s * r))) =
        Set.indicator (Set.Ici mu) (fun s : ℝ => M0 ^ 2 * ((1 / (2 * Real.pi)) * besselK0 (s * r) *
          ((2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2)))) := by
      ext s; by_cases hs : mu ≤ s
      · have hnn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hs]; positivity
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), smul_eq_mul, ENNReal.toReal_ofReal hnn]
        unfold rho0Density; rw [if_pos hs]; ring
      · simp [Set.indicator_of_notMem (show s ∉ Set.Ici mu from hs), rho0Density, hs]
    rw [heq_ind, integral_indicator measurableSet_Ici]
  have hrho'_lap : ∀ t : ℝ, 1 ≤ t →
      Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) rho0TwoWallMeasure ∧
      lineLaplace rho0TwoWallMeasure t = ∫ y : ℝ, M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2)) := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hint_vol : IntegrableOn (fun s : ℝ => (Real.exp (-t * s) / (2 * s)) * rho0Density s) (Set.Ici mu) volume := by
      have hexp : IntegrableOn (fun s : ℝ => Real.exp (-t * s)) (Set.Ici mu) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        exact integrableOn_exp_mul_Ioi (by linarith : -t < 0) mu
      refine (hexp.const_mul (2 * M0 ^ 2 / Real.pi)).mono'
        (by unfold rho0Density; exact ((by fun_prop : Measurable _).mul (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun s hs => ?_))
      have hsmu : mu ≤ s := Set.mem_Ici.mp hs
      have hs_pos : 0 < s := by unfold mu kappa at hsmu; linarith
      have hrho_nn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hsmu]; positivity
      rw [Real.norm_of_nonneg (by positivity)]
      have hrho_le : rho0Density s ≤ 2 * M0 ^ 2 / Real.pi := by
        unfold rho0Density; rw [if_pos hsmu]
        have h1 : Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2 ≤ 1 := by
          have hsq : Real.sqrt (s ^ 2 - mu ^ 2) ≤ s :=
            le_trans (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_sq hs_pos.le).le
          rw [div_le_one (by positivity)]; unfold mu kappa at hsmu; nlinarith
        calc (2 * M0 ^ 2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2)
            ≤ (2 * M0 ^ 2 / Real.pi) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * M0 ^ 2 / Real.pi := mul_one _
      have h2s : 1 ≤ 2 * s := by unfold mu kappa at hsmu; linarith
      have hdiv : Real.exp (-t * s) / (2 * s) ≤ Real.exp (-t * s) :=
        div_le_self (Real.exp_pos _).le h2s
      calc (Real.exp (-t * s) / (2 * s)) * rho0Density s
          ≤ Real.exp (-t * s) * (2 * M0 ^ 2 / Real.pi) := mul_le_mul hdiv hrho_le hrho_nn (by positivity)
        _ = (2 * M0 ^ 2 / Real.pi) * Real.exp (-t * s) := mul_comm _ _
    have hint_lap : Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) rho0TwoWallMeasure := by
      unfold rho0TwoWallMeasure
      rw [integrable_withDensity_iff hrho'_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq_ind : (fun s : ℝ => (Real.exp (-t * s) / (2 * s)) * (ENNReal.ofReal (rho0Density s)).toReal) =
          Set.indicator (Set.Ici mu) (fun s : ℝ => (Real.exp (-t * s) / (2 * s)) * rho0Density s) := by
        ext s; by_cases hs : mu ≤ s
        · have hnn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hs]; positivity
          simp [Set.indicator_of_mem (Set.mem_Ici.mpr hs), ENNReal.toReal_ofReal hnn]
        · simp [Set.indicator_of_notMem (show s ∉ Set.Ici mu from hs), rho0Density, hs]
      rw [heq_ind]; exact (integrable_indicator_iff measurableSet_Ici).mpr hint_vol
    refine ⟨hint_lap, ?_⟩
    have : SigmaFinite rho0TwoWallMeasure := ⟨⟨{
      set := fun n => Set.Iic (n : ℝ)
      set_mem := fun _ => trivial
      finite := fun n => by
        unfold rho0TwoWallMeasure
        rw [withDensity_apply _ measurableSet_Iic]
        have hle : ∫⁻ s in Set.Iic (n : ℝ), ENNReal.ofReal (rho0Density s) ≤
            ∫⁻ s in Set.Icc mu (max mu (n : ℝ)), ENNReal.ofReal (2 * M0 ^ 2 / Real.pi) := by
          have hsub : Set.Iic (n : ℝ) ∩ Set.Ici mu ⊆ Set.Icc mu (max mu (n : ℝ)) :=
            fun s ⟨h1, h2⟩ => ⟨h2, le_trans h1 (le_max_right _ _)⟩
          calc ∫⁻ s in Set.Iic (n : ℝ), ENNReal.ofReal (rho0Density s)
              = ∫⁻ s in Set.Iic (n : ℝ) ∩ Set.Ici mu, ENNReal.ofReal (rho0Density s) := by
                  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator (measurableSet_Iic.inter measurableSet_Ici)]
                  refine lintegral_congr (fun s => ?_)
                  by_cases h1 : s ≤ (n : ℝ)
                  · by_cases h2 : mu ≤ s
                    · simp [Set.indicator_of_mem (Set.mem_Iic.mpr h1),
                        Set.indicator_of_mem (Set.mem_inter (Set.mem_Iic.mpr h1) (Set.mem_Ici.mpr h2))]
                    · simp [Set.indicator_of_mem (Set.mem_Iic.mpr h1),
                        Set.indicator_of_notMem (fun h : s ∈ Set.Iic (n : ℝ) ∩ Set.Ici mu => h2 (Set.mem_Ici.mp h.2)),
                        rho0Density, h2]
                  · simp [Set.indicator_of_notMem (show s ∉ Set.Iic (n : ℝ) from h1),
                      Set.indicator_of_notMem (fun h : s ∈ Set.Iic (n : ℝ) ∩ Set.Ici mu => h1 (Set.mem_Iic.mp h.1))]
            _ ≤ ∫⁻ s in Set.Icc mu (max mu (n : ℝ)), ENNReal.ofReal (rho0Density s) :=
                  lintegral_mono_set hsub
            _ ≤ ∫⁻ _ in Set.Icc mu (max mu (n : ℝ)), ENNReal.ofReal (2 * M0 ^ 2 / Real.pi) := by
                  refine setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun s hs => ?_)
                  have hsmu : mu ≤ s := hs.1
                  have hs_pos : 0 < s := by unfold mu kappa at hsmu; linarith
                  apply ENNReal.ofReal_le_ofReal
                  unfold rho0Density; rw [if_pos hsmu]
                  have h1 : Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2 ≤ 1 := by
                    have hsq : Real.sqrt (s ^ 2 - mu ^ 2) ≤ s :=
                      le_trans (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_sq hs_pos.le).le
                    rw [div_le_one (by positivity)]; unfold mu kappa at hsmu; nlinarith
                  calc (2 * M0 ^ 2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2)
                      ≤ (2 * M0 ^ 2 / Real.pi) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = 2 * M0 ^ 2 / Real.pi := mul_one _
        refine lt_of_le_of_lt hle ?_
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
      spanning := Set.iUnion_eq_univ_iff.mpr (fun x => by
        obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩)
    }⟩⟩
    let Φ : ℝ × ℝ → ℝ := fun p => (1 / (2 * Real.pi)) * besselK0 (p.2 * Real.sqrt (t ^ 2 + p.1 ^ 2))
    have hΦ_meas : AEStronglyMeasurable Φ (volume.prod rho0TwoWallMeasure) := by
      have hK_meas : Measurable (fun p : ℝ × ℝ => besselK0 (p.2 * Real.sqrt (t ^ 2 + p.1 ^ 2))) := by
        unfold besselK0
        exact (((by fun_prop : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          Real.exp (-(q.1.2 * Real.sqrt (t ^ 2 + q.1.1 ^ 2)) * Real.cosh q.2))).stronglyMeasurable).integral_prod_right'
          (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
      exact (measurable_const.mul hK_meas).aestronglyMeasurable
    have hae_rho' : ∀ᵐ s ∂rho0TwoWallMeasure, mu ≤ s := by
      rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) hrho'_supp
    have hΦ_int : Integrable Φ (volume.prod rho0TwoWallMeasure) := by
      rw [integrable_prod_iff' hΦ_meas]
      constructor
      · filter_upwards [hae_rho'] with s hs
        exact (besselK0_line_integrable (by unfold mu kappa at hs; linarith) ht_pos).const_mul _
      · refine hint_lap.congr ?_
        filter_upwards [hae_rho'] with s hs
        have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
        have h1 : ∀ y : ℝ, ‖Φ (y, s)‖ = (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) := fun y => by
          have hKp : 0 < besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) :=
            besselK0_pos (mul_pos hs_pos (Real.sqrt_pos.mpr (by positivity)))
          exact Real.norm_of_nonneg (by positivity)
        simp_rw [h1]
        rw [integral_const_mul, besselK0_line_integral hs_pos ht_pos]
        field_simp [Real.pi_pos.ne', hs_pos.ne']
    have hswap := integral_integral_swap (f := fun y s => Φ (y, s)) hΦ_int
    have hrhs_eq : (∫ y : ℝ, M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2))) =
        ∫ y : ℝ, ∫ s : ℝ, Φ (y, s) ∂rho0TwoWallMeasure := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      exact (hrho'_kl (Real.sqrt (t ^ 2 + y ^ 2)) (Real.sqrt_pos.mpr (by positivity))).2
    rw [hrhs_eq, hswap]
    unfold lineLaplace
    refine integral_congr_ae ?_
    filter_upwards [hae_rho'] with s hs
    have hs_pos : 0 < s := by unfold mu kappa at hs; linarith
    dsimp [Φ]
    rw [integral_const_mul, besselK0_line_integral hs_pos ht_pos]
    field_simp [Real.pi_pos.ne', hs_pos.ne']
  -- Stieltjes inversion gives `ρ0.restrict (Ico mu (2*mu)) = rho0TwoWallMeasure.restrict (Ico mu (2*mu))`
  have hIco_eq : ρ0.restrict (Set.Ico mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Ico mu (2 * mu)) := by
    obtain ⟨hdiff_all, Cdiff, hCdiff_pos, hdiff_decay⟩ := zero_two_wall_diff inp
    refine stieltjes_inversion_thm ρ0 rho0TwoWallMeasure hρ0_supp hrho'_supp
      (fun t ht => ⟨(hlap_eq_k t (by linarith)).1, (hrho'_lap t ht).1⟩) ?_
    -- Bound `|lineLaplace ρ0 t - lineLaplace rho0TwoWallMeasure t| ≤ C' * exp(-2 * mu * t)` for `t ≥ 1`
    have hint_inv : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      exact h1
    refine ⟨Cdiff * ∫ y : ℝ, (1 + y ^ 2)⁻¹, fun t ht => ?_⟩
    have ht_pos : 0 < t := by linarith
    have h1 : (∫ s, Real.exp (-t * s) / (2 * s) ∂ρ0) =
        ∫ y : ℝ, inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) := (hlap_eq_k t ht_pos).2
    have h2 : (∫ s, Real.exp (-t * s) / (2 * s) ∂rho0TwoWallMeasure) =
        ∫ y : ℝ, M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2)) := (hrho'_lap t ht).2
    rw [h1, h2]
    have hint_E : Integrable (fun y : ℝ => M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2))) volume := by
      refine (hG0_line_int t ht_pos).mono' ?_ ?_
      · have hE_meas : Measurable (fun r : ℝ => if 0 < r then M0 ^ 2 * twoWallE kappa r else 0) := by
          have hanti_E : AntitoneOn (fun r : ℝ => M0 ^ 2 * twoWallE kappa r) (Set.Ioi (0 : ℝ)) := by
            intro r₁ hr₁ r₂ hr₂ hle
            have hκ_pos : 0 < kappa := by unfold kappa; norm_num
            exact mul_le_mul_of_nonneg_left
              (twoWallE_anti_prod hκ_pos (Set.mem_Ioi.mp hr₁) (mul_le_mul_of_nonneg_left hle hκ_pos.le))
              (sq_nonneg M0)
          exact measurable_antitoneOn_pos hanti_E
        refine (hE_meas.comp (by fun_prop : Measurable (fun y : ℝ => Real.sqrt (t ^ 2 + y ^ 2)))).aestronglyMeasurable.congr
          (ae_of_all _ fun y => ?_)
        have hpos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
        simp [hpos]
      · refine ae_of_all _ (fun y => ?_)
        have hr_pos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hnn : 0 ≤ M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2)) :=
          mul_nonneg (sq_nonneg M0) twoWallE_nonneg
        rw [Real.norm_of_nonneg hnn]
        linarith [(hdiff_all _ hr_pos).1]
    have hsub_eq : (∫ y : ℝ, inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) -
        (∫ y : ℝ, M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2))) =
        ∫ y : ℝ, (inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) - M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2))) :=
      (integral_sub (hG0_line_int t ht_pos) hint_E).symm
    rw [hsub_eq, abs_of_nonneg (integral_nonneg fun y => (hdiff_all _ (Real.sqrt_pos.mpr (by positivity))).1)]
    have hdom_int : Integrable (fun y : ℝ => Cdiff * (1 + y ^ 2)⁻¹ * Real.exp (-2 * mu * t)) volume :=
      (hint_inv.const_mul Cdiff).mul_const _
    have hle := integral_mono ((hG0_line_int t ht_pos).sub hint_E) hdom_int (fun y => by
      have hr_ge1 : 1 ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc (1 : ℝ) ≤ t := ht
          _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hr_ge_t : t ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hr4_le : (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-4 : ℝ) ≤ (1 + y ^ 2)⁻¹ := by
        have hsq : (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-4 : ℝ) = ((t ^ 2 + y ^ 2) ^ 2)⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          have h1 : (1 / 2 : ℝ) * (-4 : ℝ) = -(2 : ℝ) := by norm_num
          rw [h1, Real.rpow_neg (by positivity), Real.rpow_two]
        rw [hsq]
        have hle1 : 1 + y ^ 2 ≤ (t ^ 2 + y ^ 2) ^ 2 := by
          have ht2 : 1 ≤ t ^ 2 := by nlinarith
          nlinarith [sq_nonneg y, sq_nonneg (t ^ 2 + y ^ 2 - 1)]
        exact inv_anti₀ (by positivity) hle1
      have hexp_le : Real.exp (-2 * mu * Real.sqrt (t ^ 2 + y ^ 2)) ≤ Real.exp (-2 * mu * t) :=
        Real.exp_le_exp.mpr (by unfold mu kappa; nlinarith)
      calc inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) - M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2))
          ≤ Cdiff * (Real.sqrt (t ^ 2 + y ^ 2)) ^ (-4 : ℝ) * Real.exp (-2 * mu * Real.sqrt (t ^ 2 + y ^ 2)) :=
            hdiff_decay _ hr_ge1
        _ ≤ Cdiff * (1 + y ^ 2)⁻¹ * Real.exp (-2 * mu * t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr4_le hCdiff_pos.le) hexp_le (by positivity) (by positivity))
    calc ∫ y : ℝ, (inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) - M0 ^ 2 * twoWallE kappa (Real.sqrt (t ^ 2 + y ^ 2)))
        ≤ ∫ y : ℝ, Cdiff * (1 + y ^ 2)⁻¹ * Real.exp (-2 * mu * t) := hle
      _ = Cdiff * (∫ y : ℝ, (1 + y ^ 2)⁻¹) * Real.exp (-2 * mu * t) := by
          rw [integral_mul_const, integral_const_mul]
  exact ⟨hrho'_supp, hrho'_meas, hrho'_kl, hIco_eq⟩

/-- Part 3 of Proposition 2.1: rule out an atom at `2 * mu` and upgrade `[μ, 2μ)` to `[μ, 2μ]`. -/
private lemma prop_2_1_no_atom_2mu (inp : PublishedZeroFieldInputs) (ρ0 : Measure ℝ)
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hρ0_int : ∀ r : ℝ, 0 < r → Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0)
    (hG0_eq_kl : ∀ r : ℝ, 0 < r → inp.G0Radial r = klTransform ρ0 r)
    (hrho'_supp : rho0TwoWallMeasure (Set.Iio mu) = 0)
    (hrho'_meas : Measurable (fun s : ℝ => ENNReal.ofReal (rho0Density s)))
    (hrho'_kl : ∀ r : ℝ, 0 < r →
      Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) rho0TwoWallMeasure ∧
      M0 ^ 2 * twoWallE kappa r = klTransform rho0TwoWallMeasure r)
    (hIco_eq : ρ0.restrict (Set.Ico mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Ico mu (2 * mu))) :
    ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu)) := by
  -- Rule out an atom at `2 * mu`
  have hno_atom : ρ0 {2 * mu} = 0 := by
    obtain ⟨_, Cdiff, hCdiff_pos, hdiff_decay⟩ := zero_two_wall_diff inp
    have h2mu_pos : 0 < 2 * mu := by unfold mu kappa; norm_num
    -- `ρ0 {2 * mu} < ⊤`
    have hfin_atom : ρ0 {2 * mu} < ⊤ := by
      have hint1 := hρ0_int 1 one_pos
      have hK2m : 0 < besselK0 (2 * mu) := besselK0_pos h2mu_pos
      have hpos_K : 0 < (1 / (2 * Real.pi)) * besselK0 (2 * mu) := by positivity
      have hle_lint : ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (2 * mu)) * ρ0 {2 * mu} ≤
          ∫⁻ s, ‖(1 / (2 * Real.pi)) * besselK0 (s * 1)‖ₑ ∂ρ0 := by
        calc ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (2 * mu)) * ρ0 {2 * mu}
            = ∫⁻ _ in {2 * mu}, ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (2 * mu)) ∂ρ0 := by
                rw [setLIntegral_const]
          _ = ∫⁻ s in {2 * mu}, ‖(1 / (2 * Real.pi)) * besselK0 (s * 1)‖ₑ ∂ρ0 := by
                refine setLIntegral_congr_fun (measurableSet_singleton _) (fun s hs => ?_)
                rw [Set.mem_singleton_iff.mp hs, mul_one, Real.enorm_eq_ofReal hpos_K.le]
          _ ≤ ∫⁻ s, ‖(1 / (2 * Real.pi)) * besselK0 (s * 1)‖ₑ ∂ρ0 := setLIntegral_le_lintegral _ _
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_K).ne'] at hle_lint
      exact (not_lt_of_ge hle_lint) hint1.2
    -- Show `(ρ0 {2 * mu}).toReal = 0` by multiplying the `Ici (2 * mu)` inequality by `r^(1/2) * exp(2 * mu * r)`
    have htoReal_zero : (ρ0 {2 * mu}).toReal = 0 := by
      have hmain_bnd : ∀ r : ℝ, 1 ≤ r →
          (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (2 * mu * r)) *
            (ρ0 {2 * mu}).toReal ≤
          Cdiff * r ^ (-(7 / 2 : ℝ)) +
          ∫ s in Set.Ioi (2 * mu),
            (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)) *
              rho0Density s := by
        intro r hr
        have hr_pos : 0 < r := by linarith
        -- Split `klTransform ρ0 r` and `klTransform rho0TwoWallMeasure r` at `Iio mu`, `Ico mu (2*mu)`, `Ici (2*mu)`
        have hsplit_set : (Set.univ : Set ℝ) = Set.Iio mu ∪ Set.Ico mu (2 * mu) ∪ Set.Ici (2 * mu) := by
          ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici, true_iff]
          by_cases h1 : s < mu
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : s < 2 * mu
            · exact Or.inl (Or.inr ⟨le_of_not_gt h1, h2⟩)
            · exact Or.inr (le_of_not_gt h2)
        have hsplit_int : ∀ (ν : Measure ℝ), ν (Set.Iio mu) = 0 →
            Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r)) ν →
            klTransform ν r =
              (∫ s in Set.Ico mu (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ν) +
              (∫ s in Set.Ici (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ν) := by
          intro ν hν0 hint_ν
          unfold klTransform
          rw [← setIntegral_univ, hsplit_set,
            setIntegral_union (Set.disjoint_left.mpr fun s (h1 : s ∈ Set.Iio mu ∪ Set.Ico mu (2 * mu))
              (h2 : s ∈ Set.Ici (2 * mu)) => h1.elim
              (fun h => by unfold mu kappa at *; linarith [Set.mem_Iio.mp h, Set.mem_Ici.mp h2])
              (fun h => not_lt.mpr (Set.mem_Ici.mp h2) h.2)) measurableSet_Ici
              hint_ν.integrableOn hint_ν.integrableOn,
            setIntegral_union (Set.disjoint_left.mpr fun s (h1 : s ∈ Set.Iio mu) (h2 : s ∈ Set.Ico mu (2 * mu)) =>
              not_lt.mpr h2.1 h1) measurableSet_Ico
              hint_ν.integrableOn hint_ν.integrableOn,
            Measure.restrict_eq_zero.mpr hν0, integral_zero_measure, zero_add]
        have h1 := hsplit_int ρ0 hρ0_supp (hρ0_int r hr_pos)
        have h2 := hsplit_int rho0TwoWallMeasure hrho'_supp (hrho'_kl r hr_pos).1
        have hIco_int_eq : (∫ s in Set.Ico mu (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ρ0) =
            (∫ s in Set.Ico mu (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂rho0TwoWallMeasure) := by
          simp only [hIco_eq]
        have hdiff_r := hdiff_decay r hr
        rw [hG0_eq_kl r hr_pos, (hrho'_kl r hr_pos).2, h1, h2, hIco_int_eq] at hdiff_r
        have hIci_le : (∫ s in Set.Ici (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ρ0) ≤
            Cdiff * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) +
            ∫ s in Set.Ici (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂rho0TwoWallMeasure := by
          linarith
        -- Lower bound LHS by the `{2 * mu}` atom
        have hatom_le : (1 / (2 * Real.pi)) * besselK0 (2 * mu * r) * (ρ0 {2 * mu}).toReal ≤
            ∫ s in Set.Ici (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ρ0 := by
          have hsub : ({2 * mu} : Set ℝ) ⊆ Set.Ici (2 * mu) := Set.singleton_subset_iff.mpr le_rfl
          have hconst : (1 / (2 * Real.pi)) * besselK0 (2 * mu * r) * (ρ0 {2 * mu}).toReal =
              ∫ s in ({2 * mu} : Set ℝ), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ρ0 := by
            rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm]
          rw [hconst]
          exact setIntegral_mono_set (hρ0_int r hr_pos).integrableOn
            ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun s hs =>
              mul_nonneg (by positivity) (besselK0_pos (mul_pos (lt_of_lt_of_le h2mu_pos hs) hr_pos)).le))
            (Eventually.of_forall hsub)
        -- Rewrite `rho0TwoWallMeasure` integral on `Ici (2*mu)` as Lebesgue integral on `Ioi (2*mu)`
        have hrho'_Ioi : (∫ s in Set.Ici (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂rho0TwoWallMeasure) =
            ∫ s in Set.Ioi (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) * rho0Density s := by
          unfold rho0TwoWallMeasure
          rw [restrict_withDensity measurableSet_Ici,
            integral_withDensity_eq_integral_toReal_smul hrho'_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
            Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
          refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
          have hsmu : mu ≤ s := by unfold mu kappa at *; linarith [Set.mem_Ioi.mp hs]
          have hnn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hsmu]; positivity
          rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, mul_comm]
        have hcomb : (1 / (2 * Real.pi)) * besselK0 (2 * mu * r) * (ρ0 {2 * mu}).toReal ≤
            Cdiff * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r) +
            ∫ s in Set.Ioi (2 * mu), (1 / (2 * Real.pi)) * besselK0 (s * r) * rho0Density s :=
          le_trans hatom_le (hrho'_Ioi ▸ hIci_le)
        -- Multiply both sides by `r^(1/2) * exp(2 * mu * r)`
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r))
        rw [mul_add, ← integral_const_mul] at hmul
        have hterm1 : r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) *
            (Cdiff * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r)) = Cdiff * r ^ (-(7 / 2 : ℝ)) := by
          have hexp : Real.exp (2 * mu * r) * Real.exp (-2 * mu * r) = 1 := by rw [← Real.exp_add]; simp
          have hpow : r ^ (1 / 2 : ℝ) * r ^ (-4 : ℝ) = r ^ (-(7 / 2 : ℝ)) := by
            rw [← Real.rpow_add hr_pos]; norm_num
          calc r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * (Cdiff * r ^ (-4 : ℝ) * Real.exp (-2 * mu * r))
              = Cdiff * (r ^ (1 / 2 : ℝ) * r ^ (-4 : ℝ)) * (Real.exp (2 * mu * r) * Real.exp (-2 * mu * r)) := by ring
            _ = Cdiff * r ^ (-(7 / 2 : ℝ)) := by rw [hpow, hexp, mul_one]
        have hterm2 : (∫ s in Set.Ioi (2 * mu), r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) *
            ((1 / (2 * Real.pi)) * besselK0 (s * r) * rho0Density s)) =
            ∫ s in Set.Ioi (2 * mu),
              (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)) *
                rho0Density s := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun _ _ => by ring)
        rw [hterm1, hterm2] at hmul
        linarith
      -- RHS → 0 as `r → ∞` while `r^(1/2) * exp(2*mu*r) * besselK0(2*mu*r) ≥ c0 > 0`
      have hrhs_tendsto : Tendsto (fun r : ℝ =>
          Cdiff * r ^ (-(7 / 2 : ℝ)) +
          ∫ s in Set.Ioi (2 * mu),
            (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)) *
              rho0Density s) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun r : ℝ => Cdiff * r ^ (-(7 / 2 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 2)).const_mul Cdiff
        have h2 : Tendsto (fun r : ℝ => ∫ s in Set.Ioi (2 * mu),
            (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)) *
              rho0Density s) atTop (𝓝 (0 : ℝ)) := by
          let bound : ℝ → ℝ := fun s =>
            (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (2 * mu) ^ (-(1 / 2 : ℝ))) *
              (2 * M0 ^ 2 / Real.pi) * Real.exp (-(s - 2 * mu))
          have hbound_int : IntegrableOn bound (Set.Ioi (2 * mu)) volume := by
            have hexp : IntegrableOn (fun s : ℝ => Real.exp (2 * mu) * Real.exp (-1 * s)) (Set.Ioi (2 * mu)) volume :=
              (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (2 * mu)).const_mul _
            refine (hexp.const_mul ((1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (2 * mu) ^ (-(1 / 2 : ℝ))) *
              (2 * M0 ^ 2 / Real.pi))).congr (ae_of_all _ fun s => ?_)
            dsimp [bound]; rw [← Real.exp_add]; congr 2; ring
          have hlim_zero : (∫ _ in Set.Ioi (2 * mu), (0 : ℝ)) = 0 := integral_zero _ _
          rw [← hlim_zero]
          refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
            have hK_meas : Measurable (fun s : ℝ => besselK0 (s * r)) := by
              unfold besselK0
              exact (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
                Real.exp (-(p.1 * r) * Real.cosh p.2))).stronglyMeasurable).integral_prod_right'
                (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
            have hrho_m : Measurable rho0Density := by
              unfold rho0Density; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
            exact (by fun_prop : Measurable _).aestronglyMeasurable
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
            refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun s hs => ?_))
            have hs_gt : 2 * mu < s := Set.mem_Ioi.mp hs
            have hs_pos : 0 < s := lt_trans h2mu_pos hs_gt
            have hr_pos : 0 < r := by linarith
            have hsmu : mu ≤ s := by unfold mu kappa at *; linarith
            have hrho_nn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hsmu]; positivity
            have hKpos : 0 < besselK0 (s * r) := besselK0_pos (mul_pos hs_pos hr_pos)
            rw [Real.norm_of_nonneg (by positivity)]
            have hKb := besselK0_le_sqrt_rpow (mul_pos hs_pos hr_pos)
            have hK_step : r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r) ≤
                Real.sqrt Real.pi * (2 * mu) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s - 2 * mu)) := by
              have hpow_cancel : r ^ (1 / 2 : ℝ) * (s * r) ^ (-(1 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
                rw [Real.mul_rpow hs_pos.le hr_pos.le, mul_comm (s ^ _), ← mul_assoc,
                  ← Real.rpow_add hr_pos]; simp
              have hs_pow : s ^ (-(1 / 2 : ℝ)) ≤ (2 * mu) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos h2mu_pos hs_gt.le (by norm_num)
              have hexp_le : Real.exp (2 * mu * r) * Real.exp (-(s * r)) ≤ Real.exp (-(s - 2 * mu)) := by
                rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
              calc r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)
                  ≤ r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) *
                      (Real.sqrt Real.pi * (s * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r))) :=
                    mul_le_mul_of_nonneg_left hKb (by positivity)
                _ = Real.sqrt Real.pi * (r ^ (1 / 2 : ℝ) * (s * r) ^ (-(1 / 2 : ℝ))) *
                      (Real.exp (2 * mu * r) * Real.exp (-(s * r))) := by ring
                _ = Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ)) *
                      (Real.exp (2 * mu * r) * Real.exp (-(s * r))) := by rw [hpow_cancel]
                _ ≤ Real.sqrt Real.pi * (2 * mu) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s - 2 * mu)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hs_pow (by positivity)) hexp_le (by positivity) (by positivity)
            have hrho_le : rho0Density s ≤ 2 * M0 ^ 2 / Real.pi := by
              unfold rho0Density; rw [if_pos hsmu]
              have h1 : Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2 ≤ 1 := by
                have hsq : Real.sqrt (s ^ 2 - mu ^ 2) ≤ s :=
                  le_trans (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_sq hs_pos.le).le
                rw [div_le_one (by positivity)]; unfold mu kappa at hsmu; nlinarith
              calc (2 * M0 ^ 2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2)
                  ≤ (2 * M0 ^ 2 / Real.pi) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 2 * M0 ^ 2 / Real.pi := mul_one _
            calc (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)) * rho0Density s
                ≤ (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * (2 * mu) ^ (-(1 / 2 : ℝ)) *
                    Real.exp (-(s - 2 * mu))) * (2 * M0 ^ 2 / Real.pi) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hK_step (by positivity)) hrho_le hrho_nn (by positivity)
              _ = bound s := by dsimp [bound]; ring
          · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun s hs => ?_))
            have hs_gt : 2 * mu < s := Set.mem_Ioi.mp hs
            have hs_pos : 0 < s := lt_trans h2mu_pos hs_gt
            have hsmu : mu ≤ s := by unfold mu kappa at *; linarith
            have hrho_nn : 0 ≤ rho0Density s := by unfold rho0Density; rw [if_pos hsmu]; positivity
            have hup : Tendsto (fun r : ℝ =>
                (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-(s - 2 * mu) * r)) * rho0Density s) atTop (𝓝 (0 : ℝ)) := by
              have hexp0 : Tendsto (fun r : ℝ => Real.exp (-(s - 2 * mu) * r)) atTop (𝓝 (0 : ℝ)) :=
                Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
              simpa using ((hexp0.const_mul (Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ)))).const_mul
                (1 / (2 * Real.pi))).mul_const (rho0Density s)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
              have hKpos : 0 < besselK0 (s * r) := besselK0_pos (mul_pos hs_pos (by linarith))
              exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hrho_nn
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
              have hr_pos : 0 < r := by linarith
              have hKb := besselK0_le_sqrt_rpow (mul_pos hs_pos hr_pos)
              have hpow_cancel : r ^ (1 / 2 : ℝ) * (s * r) ^ (-(1 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
                rw [Real.mul_rpow hs_pos.le hr_pos.le, mul_comm (s ^ _), ← mul_assoc,
                  ← Real.rpow_add hr_pos]; simp
              have hexp_eq : Real.exp (2 * mu * r) * Real.exp (-(s * r)) = Real.exp (-(s - 2 * mu) * r) := by
                rw [← Real.exp_add]; congr 1; ring
              have hstep : r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r) ≤
                  Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ)) * Real.exp (-(s - 2 * mu) * r) := by
                calc r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)
                    ≤ r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) *
                        (Real.sqrt Real.pi * (s * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r))) :=
                      mul_le_mul_of_nonneg_left hKb (by positivity)
                  _ = Real.sqrt Real.pi * (r ^ (1 / 2 : ℝ) * (s * r) ^ (-(1 / 2 : ℝ))) *
                        (Real.exp (2 * mu * r) * Real.exp (-(s * r))) := by ring
                  _ = Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ)) * Real.exp (-(s - 2 * mu) * r) := by
                      rw [hpow_cancel, hexp_eq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity)) hrho_nn
        simpa using h1.add h2
      -- Lower bound on LHS via `besselK0_ge_sqrt_exp`
      set cK : ℝ := Real.exp (-1)
      have hcK_pos : 0 < cK := Real.exp_pos (-1)
      have hlow_const : ∀ r : ℝ, 1 ≤ r →
          (1 / (2 * Real.pi)) * (cK * (2 * mu) ^ (-(1 / 2 : ℝ))) * (ρ0 {2 * mu}).toReal ≤
          Cdiff * r ^ (-(7 / 2 : ℝ)) +
          ∫ s in Set.Ioi (2 * mu),
            (1 / (2 * Real.pi)) * (r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (s * r)) *
              rho0Density s := by
        intro r hr
        have hr_pos : 0 < r := by linarith
        have h2mr_ge1 : 1 ≤ 2 * mu * r := by unfold mu kappa; nlinarith
        have hKg : cK * (2 * mu * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * mu * r)) ≤ besselK0 (2 * mu * r) :=
          besselK0_ge_sqrt_exp h2mr_ge1
        have hstep : cK * (2 * mu) ^ (-(1 / 2 : ℝ)) ≤
            r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (2 * mu * r) := by
          have hpow : r ^ (1 / 2 : ℝ) * (2 * mu * r) ^ (-(1 / 2 : ℝ)) = (2 * mu) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow h2mu_pos.le hr_pos.le, mul_comm ((2 * mu) ^ _), ← mul_assoc,
              ← Real.rpow_add hr_pos]; simp
          have hexp : Real.exp (2 * mu * r) * Real.exp (-(2 * mu * r)) = 1 := by rw [← Real.exp_add]; simp
          calc cK * (2 * mu) ^ (-(1 / 2 : ℝ))
              = cK * (r ^ (1 / 2 : ℝ) * (2 * mu * r) ^ (-(1 / 2 : ℝ))) *
                  (Real.exp (2 * mu * r) * Real.exp (-(2 * mu * r))) := by rw [hpow, hexp, mul_one]
            _ = r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) *
                  (cK * (2 * mu * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * mu * r))) := by ring
            _ ≤ r ^ (1 / 2 : ℝ) * Real.exp (2 * mu * r) * besselK0 (2 * mu * r) :=
                mul_le_mul_of_nonneg_left hKg (by positivity)
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity))
          ENNReal.toReal_nonneg) (hmain_bnd r hr)
      have hle0 : (1 / (2 * Real.pi)) * (cK * (2 * mu) ^ (-(1 / 2 : ℝ))) * (ρ0 {2 * mu}).toReal ≤ 0 :=
        ge_of_tendsto hrhs_tendsto ((eventually_ge_atTop (1 : ℝ)).mono hlow_const)
      have hcoeff_pos : 0 < (1 / (2 * Real.pi)) * (cK * (2 * mu) ^ (-(1 / 2 : ℝ))) := by positivity
      nlinarith [ENNReal.toReal_nonneg (a := ρ0 {2 * mu})]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right hfin_atom.ne
  -- Upgrade `Ico mu (2*mu)` to `Icc mu (2*mu)`
  have hIcc_eq : ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu)) := by
    have hsplit : Set.Icc mu (2 * mu) = Set.Ico mu (2 * mu) ∪ {2 * mu} := by
      ext s; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩; rcases lt_or_eq_of_le h2 with hlt | rfl
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr rfl
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, h2.le⟩
        · exact ⟨by unfold mu kappa; norm_num, le_rfl⟩
    have hdisj : Disjoint (Set.Ico mu (2 * mu)) {2 * mu} :=
      Set.disjoint_singleton_right.mpr (fun h => lt_irrefl _ h.2)
    have hrho'_atom : rho0TwoWallMeasure {2 * mu} = 0 := by
      unfold rho0TwoWallMeasure
      rw [withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (measure_singleton _), lintegral_zero_measure]
    rw [hsplit, Measure.restrict_union hdisj (measurableSet_singleton _),
      Measure.restrict_union hdisj (measurableSet_singleton _),
      hIco_eq, Measure.restrict_eq_zero.mpr hno_atom, Measure.restrict_eq_zero.mpr hrho'_atom]
  exact hIcc_eq

/-- **Proposition 2.1 (`zero:pair`):** Magnetization limit `R^{1/8} m_{R,0} → M_0`, Källén–Lehmann
measure `ρ_0` on `[μ, ∞)` with exact density `rho0Density` on `[μ, 2μ]`, uniform lattice bound
(2.1), and continuum decay `G_0(r) ≤ C e^{-μ r}` for `r ≥ 1` (and `G_0(r) ≤ C r^{-2} e^{-μ r}`). -/
theorem prop_2_1 (inp : PublishedZeroFieldInputs) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) atTop (𝓝 M0) ∧
    (∃ ρ0 : Measure ℝ,
      ρ0 (Set.Iio mu) = 0 ∧
      (∀ r : ℝ, 0 < r →
        Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0 ∧
        inp.G0Radial r = klTransform ρ0 r) ∧
      ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (R : ℕ) (y : Site), 1 ≤ R → y ≠ (0, 0) →
        (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y ≤
          C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ))) ∧
      (∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ C * r ^ (-2 : ℝ) * Real.exp (-mu * r)) ∧
      (∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ C * Real.exp (-mu * r))) := by
  obtain ⟨⟨Cu, cu, hCu_pos, hcu_pos, hlat, hG0_r2, hG0_exp, _⟩, _⟩ :=
    uniform_lattice_and_G0_bounds inp
  obtain ⟨ρ0, hρ0_supp, hρ0_kl, hlap_eq_k, hG0_line_int⟩ := prop_2_1_spectral_measure inp
  obtain ⟨hrho'_supp, hrho'_meas, hrho'_kl, hIco_eq⟩ :=
    prop_2_1_density_Ico inp ρ0 hρ0_supp hlap_eq_k hG0_line_int
  have hIcc_eq := prop_2_1_no_atom_2mu inp ρ0 hρ0_supp
    (fun r hr => (hρ0_kl r hr).1) (fun r hr => (hρ0_kl r hr).2)
    hrho'_supp hrho'_meas hrho'_kl hIco_eq
  exact ⟨tendsto_m0Lat_scaled inp, ⟨ρ0, hρ0_supp, hρ0_kl, hIcc_eq⟩,
    ⟨Cu, cu, hCu_pos, hcu_pos, hlat, hG0_r2, hG0_exp⟩⟩

/-- Zero-field lattice susceptibility Riemann-sum convergence:
`R^{-7/4} ∑_{y ∈ ℤ²} Cov_{R,0}(σ_0, σ_y) → ∫_{ℝ²} G_0(|x|) dx` as `R → ∞`. -/
theorem tendsto_susceptibility_sum (inp : PublishedZeroFieldInputs) :
    Integrable (fun x : ℝ × ℝ => inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) ∧
    Tendsto (fun R : ℕ =>
      (R : ℝ) ^ (-(7 / 4 : ℝ)) * ∑' y : Site, cov0Lat R y) atTop
      (𝓝 (∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))) := by
  obtain ⟨⟨Cu, cu, hCu_pos, hcu_pos, hlat, _, _, hG0_all⟩, hG0_anti⟩ :=
    uniform_lattice_and_G0_bounds inp
  have hG0_meas_ind : Measurable (fun r : ℝ => if 0 < r then inp.G0Radial r else 0) :=
    measurable_antitoneOn_pos hG0_anti
  have hae_nz : ∀ᵐ x : ℝ × ℝ ∂volume, x ≠ (0, 0) := by
    rw [ae_iff]
    have heq : {x : ℝ × ℝ | ¬ x ≠ (0, 0)} = ({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
      ext ⟨a, b⟩; simp [Prod.ext_iff]
    rw [heq]
    change (volume.prod volume) ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) = 0
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hG0_int2d : Integrable (fun x : ℝ × ℝ => inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) volume := by
    refine (integrable_G0_2d_majorant hCu_pos hcu_pos).mono' ?_ ?_
    · refine (hG0_meas_ind.comp (by fun_prop : Measurable (fun x : ℝ × ℝ => Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))).aestronglyMeasurable.congr ?_
      filter_upwards [hae_nz] with x hx
      have hpos : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
        apply Real.sqrt_pos.mpr
        by_contra hle; push_neg at hle
        have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
        have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
        exact hx (Prod.ext h1 h2)
      simp [hpos]
    · filter_upwards [hae_nz] with x hx
      have hpos : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
        apply Real.sqrt_pos.mpr
        by_contra hle; push_neg at hle
        exact hx (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
      have hb := hG0_all _ hpos
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
  refine ⟨hG0_int2d, ?_⟩
  let fR : ℕ → ℝ × ℝ → ℝ := fun R x =>
    if (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋) = (0, 0) then 0
    else (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)
  set Cdom : ℝ := Cu * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (cu * Real.sqrt 2)
  have hCdom_pos : 0 < Cdom := by positivity
  let bound : ℝ × ℝ → ℝ := fun x =>
    Cdom * (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) *
      Real.exp (-cu * Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
  have hbound_int : Integrable bound volume := integrable_G0_2d_majorant hCdom_pos hcu_pos
  have hfR_lim : Tendsto (fun R : ℕ => ∫ x : ℝ × ℝ, fR R x) atTop
      (𝓝 (∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards with R
        let aR : Site → ℝ := fun k => if k = (0, 0) then 0 else (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R k
        have hm : Measurable (fun x : ℝ × ℝ => aR (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)) :=
          (measurable_of_countable aR).comp
            ((measurable_int_floor.comp (measurable_fst.mul_const _)).prodMk
              (measurable_int_floor.comp (measurable_snd.mul_const _)))
        exact hm.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
        filter_upwards [hae_nz] with x hx
        have hnx_pos : 0 < Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
          apply Real.sqrt_pos.mpr
          by_contra hle; push_neg at hle
          exact hx (Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]) (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]))
        dsimp [fR]
        split_ifs with hk0
        · simp only [abs_zero]; dsimp [bound]; positivity
        · rw [abs_of_nonneg (mul_nonneg (by positivity) (cov0Lat_nonneg R _))]
          set k : Site := (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋)
          have hsn_ge1 : 1 ≤ siteNorm k := siteNorm_ge_one hk0
          have hsn_pos : 0 < siteNorm k := by linarith
          -- Triangle inequality: `|x| ≤ siteNorm k / R + √2 / R`
          have htri : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ siteNorm k / (R : ℝ) + Real.sqrt 2 / (R : ℝ) := by
            have hd1 : |x.1 - (k.1 : ℝ) / (R : ℝ)| ≤ 1 / (R : ℝ) := by
              rw [abs_le]; constructor
              · have := Int.floor_le (x.1 * (R : ℝ))
                have h1 : (k.1 : ℝ) / (R : ℝ) ≤ x.1 := (div_le_iff₀ hR_pos).mpr this
                linarith [show (0 : ℝ) < 1 / (R : ℝ) by positivity]
              · have := Int.lt_floor_add_one (x.1 * (R : ℝ))
                have h1 : x.1 < (k.1 : ℝ) / (R : ℝ) + 1 / (R : ℝ) := by
                  rw [← add_div, lt_div_iff₀ hR_pos]; linarith
                linarith
            have hd2 : |x.2 - (k.2 : ℝ) / (R : ℝ)| ≤ 1 / (R : ℝ) := by
              rw [abs_le]; constructor
              · have := Int.floor_le (x.2 * (R : ℝ))
                have h1 : (k.2 : ℝ) / (R : ℝ) ≤ x.2 := (div_le_iff₀ hR_pos).mpr this
                linarith [show (0 : ℝ) < 1 / (R : ℝ) by positivity]
              · have := Int.lt_floor_add_one (x.2 * (R : ℝ))
                have h1 : x.2 < (k.2 : ℝ) / (R : ℝ) + 1 / (R : ℝ) := by
                  rw [← add_div, lt_div_iff₀ hR_pos]; linarith
                linarith
            have hdiff_sq : (x.1 - (k.1 : ℝ) / (R : ℝ)) ^ 2 + (x.2 - (k.2 : ℝ) / (R : ℝ)) ^ 2 ≤
                (Real.sqrt 2 / (R : ℝ)) ^ 2 := by
              have h1 : (x.1 - (k.1 : ℝ) / (R : ℝ)) ^ 2 ≤ (1 / (R : ℝ)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
              have h2 : (x.2 - (k.2 : ℝ) / (R : ℝ)) ^ 2 ≤ (1 / (R : ℝ)) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
              rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              have : (1 / (R : ℝ)) ^ 2 + (1 / (R : ℝ)) ^ 2 = 2 / (R : ℝ) ^ 2 := by ring
              linarith
            have hk_sq : ((k.1 : ℝ) / (R : ℝ)) ^ 2 + ((k.2 : ℝ) / (R : ℝ)) ^ 2 = (siteNorm k / (R : ℝ)) ^ 2 := by
              unfold siteNorm; rw [div_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]; ring
            -- Euclidean triangle inequality via Cauchy-Schwarz
            set a1 := (k.1 : ℝ) / (R : ℝ); set a2 := (k.2 : ℝ) / (R : ℝ)
            set b1 := x.1 - a1; set b2 := x.2 - a2
            have hcs : a1 * b1 + a2 * b2 ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
              have hsq : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
                nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
              calc a1 * b1 + a2 * b2 ≤ |a1 * b1 + a2 * b2| := le_abs_self _
                _ = Real.sqrt ((a1 * b1 + a2 * b2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ Real.sqrt ((a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) := Real.sqrt_le_sqrt hsq
                _ = Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) := Real.sqrt_mul (by positivity) _
            have hna : Real.sqrt (a1 ^ 2 + a2 ^ 2) = siteNorm k / (R : ℝ) := by
              rw [hk_sq, Real.sqrt_sq (by positivity)]
            have hnb : Real.sqrt (b1 ^ 2 + b2 ^ 2) ≤ Real.sqrt 2 / (R : ℝ) := by
              calc Real.sqrt (b1 ^ 2 + b2 ^ 2) ≤ Real.sqrt ((Real.sqrt 2 / (R : ℝ)) ^ 2) := Real.sqrt_le_sqrt hdiff_sq
                _ = Real.sqrt 2 / (R : ℝ) := Real.sqrt_sq (by positivity)
            have hsq_sum : x.1 ^ 2 + x.2 ^ 2 ≤ (siteNorm k / (R : ℝ) + Real.sqrt 2 / (R : ℝ)) ^ 2 := by
              have hdecomp : x.1 ^ 2 + x.2 ^ 2 = (a1 ^ 2 + a2 ^ 2) + (b1 ^ 2 + b2 ^ 2) + 2 * (a1 * b1 + a2 * b2) := by
                dsimp [a1, a2, b1, b2]; ring
              rw [hdecomp, hk_sq]
              have hbb : b1 ^ 2 + b2 ^ 2 ≤ (Real.sqrt 2 / (R : ℝ)) ^ 2 := hdiff_sq
              have hcs' : a1 * b1 + a2 * b2 ≤ (siteNorm k / (R : ℝ)) * (Real.sqrt 2 / (R : ℝ)) := by
                rw [hna] at hcs
                exact le_trans hcs (mul_le_mul_of_nonneg_left hnb (by positivity))
              nlinarith
            calc Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
                ≤ Real.sqrt ((siteNorm k / (R : ℝ) + Real.sqrt 2 / (R : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_sum
              _ = siteNorm k / (R : ℝ) + Real.sqrt 2 / (R : ℝ) := Real.sqrt_sq (by positivity)
          -- Deduce `siteNorm k / R ≥ |x| / 3` and `siteNorm k / R ≥ |x| - √2`
          have hsn_ge_third : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) / 3 ≤ siteNorm k / (R : ℝ) := by
            have h1R : 1 / (R : ℝ) ≤ siteNorm k / (R : ℝ) := div_le_div_of_nonneg_right hsn_ge1 hR_pos.le
            have hsqrt2_lt2 : Real.sqrt 2 ≤ 2 := by
              calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
                _ = 2 := Real.sqrt_sq (by norm_num)
            by_cases hsmall : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) ≤ 3 / (R : ℝ)
            · have hdiv3 : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) / 3 ≤ 1 / (R : ℝ) := by
                rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
                have : 1 / (R : ℝ) * 3 = 3 / (R : ℝ) := by ring
                linarith
              linarith
            · push_neg at hsmall
              have h1 : Real.sqrt 2 / (R : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt (x.1 ^ 2 + x.2 ^ 2) := by
                have ha : Real.sqrt 2 / (R : ℝ) ≤ 2 / (R : ℝ) := div_le_div_of_nonneg_right hsqrt2_lt2 hR_pos.le
                have hb : (2 : ℝ) / (R : ℝ) = (2 / 3 : ℝ) * (3 / (R : ℝ)) := by ring
                linarith
              linarith
          have hsn_ge_sub : Real.sqrt (x.1 ^ 2 + x.2 ^ 2) - Real.sqrt 2 ≤ siteNorm k / (R : ℝ) := by
            have h1 : Real.sqrt 2 / (R : ℝ) ≤ Real.sqrt 2 :=
              div_le_self (Real.sqrt_nonneg 2) (by exact_mod_cast hR)
            linarith
          have hb := hlat R k hR hk0
          have hpow : ((R : ℝ) / siteNorm k) ^ (1 / 4 : ℝ) ≤
              (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) := by
            rw [show (R : ℝ) / siteNorm k = (siteNorm k / (R : ℝ))⁻¹ by rw [inv_div],
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            calc (siteNorm k / (R : ℝ)) ^ (-(1 / 4 : ℝ))
                ≤ (Real.sqrt (x.1 ^ 2 + x.2 ^ 2) / 3) ^ (-(1 / 4 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hsn_ge_third (by norm_num)
              _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ)) := by
                  rw [Real.div_rpow hnx_pos.le (by norm_num : (0 : ℝ) ≤ 3),
                    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
          have hexp : Real.exp (-cu * siteNorm k / (R : ℝ)) ≤
              Real.exp (cu * Real.sqrt 2) * Real.exp (-cu * Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            rw [show -cu * siteNorm k / (R : ℝ) = -cu * (siteNorm k / (R : ℝ)) by ring]
            nlinarith
          calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R k
              ≤ Cu * ((R : ℝ) / siteNorm k) ^ (1 / 4 : ℝ) * Real.exp (-cu * siteNorm k / (R : ℝ)) := hb
            _ ≤ Cu * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ (-(1 / 4 : ℝ))) *
                (Real.exp (cu * Real.sqrt 2) * Real.exp (-cu * Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow hCu_pos.le) hexp (by positivity) (by positivity)
            _ = bound x := by dsimp [bound, Cdom]; ring
      · filter_upwards [hae_nz] with x hx
        have hfl_lim : ∀ c : ℝ, Tendsto (fun R : ℕ => (⌊c * (R : ℝ)⌋ : ℝ) / (R : ℝ)) atTop (𝓝 c) := by
          intro c
          have hlow : Tendsto (fun R : ℕ => c - 1 / (R : ℝ)) atTop (𝓝 c) := tendsto_const_sub_inv c
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
            have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
            rw [le_div_iff₀ hR_pos, sub_mul, one_div_mul_cancel hR_pos.ne']
            linarith [Int.lt_floor_add_one (c * (R : ℝ))]
          · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
            have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
            rw [div_le_iff₀ hR_pos]; exact Int.floor_le (c * (R : ℝ))
        have hcim := cim_scaling_limit_thm inp x hx (fun R => (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋))
          (hfl_lim x.1) (hfl_lim x.2)
        -- Eventually `(⌊x.1 * R⌋, ⌊x.2 * R⌋) ≠ (0, 0)` since `x ≠ (0, 0)`
        have hev_nz : ∀ᶠ (R : ℕ) in atTop, (⌊x.1 * (R : ℝ)⌋, ⌊x.2 * (R : ℝ)⌋) ≠ (0, 0) := by
          by_cases hx1 : x.1 ≠ 0
          · have h1 := (hfl_lim x.1).eventually (isOpen_ne.mem_nhds hx1)
            filter_upwards [h1] with R hR hEq
            have := congrArg Prod.fst hEq; simp only at this
            rw [this, Int.cast_zero, zero_div] at hR; exact hR rfl
          · push_neg at hx1
            have hx2 : x.2 ≠ 0 := fun h => hx (Prod.ext hx1 h)
            have h2 := (hfl_lim x.2).eventually (isOpen_ne.mem_nhds hx2)
            filter_upwards [h2] with R hR hEq
            have := congrArg Prod.snd hEq; simp only at this
            rw [this, Int.cast_zero, zero_div] at hR; exact hR rfl
        exact hcim.congr' (hev_nz.mono fun R hR => by dsimp [fR]; rw [if_neg hR])
  -- Add back the `y = (0, 0)` term, which is `≤ R^(-7/4) → 0`
  have hzero_lim : Tendsto (fun R : ℕ => (R : ℝ) ^ (-(7 / 4 : ℝ)) * cov0Lat R (0, 0)) atTop (𝓝 (0 : ℝ)) := by
    have hup : Tendsto (fun R : ℕ => (R : ℝ) ^ (-(7 / 4 : ℝ))) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 4)).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      exact mul_nonneg (by positivity) (cov0Lat_nonneg R (0, 0))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hle1 : cov0Lat R (0, 0) ≤ 1 := by
        rw [cov0Lat_def, twoPt0Lat_zero R]; linarith [sq_nonneg (m0Lat R)]
      calc (R : ℝ) ^ (-(7 / 4 : ℝ)) * cov0Lat R (0, 0)
          ≤ (R : ℝ) ^ (-(7 / 4 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (R : ℝ) ^ (-(7 / 4 : ℝ)) := mul_one _
  have hcomb := hzero_lim.add hfR_lim
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  -- Show `Summable (fun y : Site => cov0Lat R y)`
  have hsum_cov : Summable (fun y : Site => cov0Lat R y) := by
    have hnat : Summable (fun n : ℕ => Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * (n : ℝ))) := by
      have : (fun n : ℕ => Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * (n : ℝ))) =
          fun n : ℕ => (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))))) ^ n := by
        ext n; rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [this]
      exact summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [show 0 < cu / (Real.sqrt 2 * (R : ℝ)) by positivity]))
    have hint_z : Summable (fun z : ℤ => Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(z : ℝ)|)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat.congr (fun n => by simp), hnat.congr (fun n => by simp)⟩
    have hprod : Summable (fun y : Site =>
        (Cu + 1) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
          Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|))) :=
      (hint_z.mul_of_nonneg hint_z (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
    refine Summable.of_nonneg_of_le (fun y => cov0Lat_nonneg R y) (fun y => ?_) hprod
    by_cases hy : y = (0, 0)
    · subst hy
      have hle1 : cov0Lat R (0, 0) ≤ 1 := by
        rw [cov0Lat_def, twoPt0Lat_zero R]; linarith [sq_nonneg (m0Lat R)]
      simp; linarith
    · have hsn_ge1 : 1 ≤ siteNorm y := siteNorm_ge_one hy
      have hsn_ge : (|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2 ≤ siteNorm y := by
        unfold siteNorm
        have h1 : ((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) ^ 2 ≤ (y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [sq_abs (y.1 : ℝ), sq_abs (y.2 : ℝ), sq_nonneg (|(y.1 : ℝ)| - |(y.2 : ℝ)|)]
        calc (|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2
            = Real.sqrt (((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      have hb := hlat R y hR hy
      have hpow : ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hR_pos.le (by linarith)]
        exact div_le_self (by positivity) (Real.one_le_rpow hsn_ge1 (by norm_num))
      have hexp : Real.exp (-cu * siteNorm y / (R : ℝ)) ≤
          Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
            Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hrhs : -(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)| +
            -(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)| =
            -(cu / (R : ℝ)) * ((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) := by ring
        rw [hrhs, show -cu * siteNorm y / (R : ℝ) = -(cu / (R : ℝ)) * siteNorm y by ring]
        exact mul_le_mul_of_nonpos_left hsn_ge (by linarith [show 0 < cu / (R : ℝ) by positivity])
      have h1 : (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y ≤
          (R : ℝ) ^ (1 / 4 : ℝ) * ((Cu + 1) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
            Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|))) := by
        calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y
            ≤ Cu * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-cu * siteNorm y / (R : ℝ)) := hb
          _ ≤ Cu * (R : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
                Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow hCu_pos.le) hexp (by positivity) (by positivity)
          _ ≤ (R : ℝ) ^ (1 / 4 : ℝ) * ((Cu + 1) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
                Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|))) := by
              have : 0 ≤ (R : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
                  Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|)) := by positivity
              nlinarith
      exact le_of_mul_le_mul_left h1 (by positivity)
  let aR : Site → ℝ := fun k => if k = (0, 0) then 0 else (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R k
  have haR_nn : ∀ k, 0 ≤ aR k := fun k => by
    dsimp [aR]; split_ifs; exact le_rfl; exact mul_nonneg (by positivity) (cov0Lat_nonneg R k)
  have haR_sum : Summable aR :=
    Summable.of_nonneg_of_le haR_nn (fun k => by
      dsimp [aR]; split_ifs
      · exact mul_nonneg (by positivity) (cov0Lat_nonneg R _)
      · exact le_rfl) (hsum_cov.mul_left ((R : ℝ) ^ (1 / 4 : ℝ)))
  have hsi := (step_integral_2d hR haR_nn haR_sum).2
  have hfR_eq : (∫ x : ℝ × ℝ, fR R x) = (1 / (R : ℝ) ^ 2) * ∑' k : Site, aR k := hsi
  have hsplit_tsum : (∑' k : Site, (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R k) =
      (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (0, 0) + ∑' k : Site, aR k := by
    have hdecomp : (fun k : Site => (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R k) =
        fun k : Site => (if k = (0, 0) then (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (0, 0) else 0) + aR k := by
      ext k; dsimp [aR]; split_ifs with hk; subst hk; ring; ring
    rw [hdecomp, Summable.tsum_add (summable_of_ne_finset_zero (s := {(0, 0)}) (fun k hk => by
      rw [Finset.mem_singleton] at hk; exact if_neg hk)) haR_sum]
    congr 1
    rw [tsum_eq_single ((0, 0) : Site) (fun k hk => if_neg hk), if_pos rfl]
  have hpow_eq : (1 / (R : ℝ) ^ 2) * (R : ℝ) ^ (1 / 4 : ℝ) = (R : ℝ) ^ (-(7 / 4 : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_neg hR_pos.le, ← Real.rpow_add hR_pos]
    norm_num
  rw [hfR_eq]
  calc (R : ℝ) ^ (-(7 / 4 : ℝ)) * cov0Lat R (0, 0) + (1 / (R : ℝ) ^ 2) * ∑' k : Site, aR k
      = (1 / (R : ℝ) ^ 2) * ((R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R (0, 0) + ∑' k : Site, aR k) := by
          rw [mul_add, ← mul_assoc, hpow_eq]
    _ = (1 / (R : ℝ) ^ 2) * (∑' k : Site, (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R k) := by rw [← hsplit_tsum]
    _ = (1 / (R : ℝ) ^ 2) * ((R : ℝ) ^ (1 / 4 : ℝ) * ∑' k : Site, cov0Lat R k) := by rw [tsum_mul_left]
    _ = (R : ℝ) ^ (-(7 / 4 : ℝ)) * ∑' k : Site, cov0Lat R k := by rw [← mul_assoc, hpow_eq]

/-- Summability of `cov0Lat R` on `ℤ²` for every `R ≥ 1` (from the exponential lattice bound
of Proposition 2.1). -/
theorem summable_cov0Lat (inp : PublishedZeroFieldInputs) (R : ℕ) (hR : 1 ≤ R) :
    Summable (cov0Lat R) := by
  obtain ⟨_, _, Cu, cu, hCu, hcu, hlat, _, _⟩ := prop_2_1 inp
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hnat : Summable (fun n : ℕ => Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * (n : ℝ))) := by
    have : (fun n : ℕ => Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * (n : ℝ))) =
        fun n : ℕ => (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))))) ^ n := by
      ext n; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [show 0 < cu / (Real.sqrt 2 * (R : ℝ)) by positivity]))
  have hint_z : Summable (fun z : ℤ => Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(z : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr (fun n => by simp), hnat.congr (fun n => by simp)⟩
  have hprod : Summable (fun y : Site =>
      (Cu + 1) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
        Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|))) :=
    (hint_z.mul_of_nonneg hint_z (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
  refine Summable.of_nonneg_of_le (fun y => cov0Lat_nonneg R y) (fun y => ?_) hprod
  by_cases hy : y = (0, 0)
  · subst hy
    have hle1 : cov0Lat R (0, 0) ≤ 1 := by
      rw [cov0Lat_def, twoPt0Lat_zero R]; linarith [sq_nonneg (m0Lat R)]
    simp; linarith
  · have hsn_ge1 : 1 ≤ siteNorm y := siteNorm_ge_one hy
    have hsn_ge : (|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2 ≤ siteNorm y := by
      unfold siteNorm
      have h1 : ((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) ^ 2 ≤ (y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [sq_abs (y.1 : ℝ), sq_abs (y.2 : ℝ), sq_nonneg (|(y.1 : ℝ)| - |(y.2 : ℝ)|)]
      calc (|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2
          = Real.sqrt (((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    have hb := hlat R y hR hy
    have hpow : ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow hR_pos.le (by linarith)]
      exact div_le_self (by positivity) (Real.one_le_rpow hsn_ge1 (by norm_num))
    have hexp : Real.exp (-cu * siteNorm y / (R : ℝ)) ≤
        Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
          Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul : cu / (Real.sqrt 2 * (R : ℝ)) * |(y.1 : ℝ)| +
          cu / (Real.sqrt 2 * (R : ℝ)) * |(y.2 : ℝ)| =
          cu * ((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) / (R : ℝ) := by ring
      have hle : cu * ((|(y.1 : ℝ)| + |(y.2 : ℝ)|) / Real.sqrt 2) / (R : ℝ) ≤
          cu * siteNorm y / (R : ℝ) := by
        gcongr
      have hneg1 : -cu * siteNorm y / (R : ℝ) = -(cu * siteNorm y / (R : ℝ)) := by ring
      have hneg2 : -(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)| +
          -(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)| =
          -(cu / (Real.sqrt 2 * (R : ℝ)) * |(y.1 : ℝ)| +
            cu / (Real.sqrt 2 * (R : ℝ)) * |(y.2 : ℝ)|) := by ring
      linarith
    have hR4_pos : (0 : ℝ) < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR_pos _
    have hmul_le : (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y ≤
        (R : ℝ) ^ (1 / 4 : ℝ) * ((Cu + 1) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
          Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|))) := by
      calc (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y
          ≤ Cu * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-cu * siteNorm y / (R : ℝ)) := hb
        _ ≤ Cu * (R : ℝ) ^ (1 / 4 : ℝ) *
              (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
                Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|)) := by
            have h1 := mul_le_mul_of_nonneg_left hpow hCu.le
            exact mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
        _ ≤ (R : ℝ) ^ (1 / 4 : ℝ) * ((Cu + 1) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
              Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|))) := by
            have he : 0 ≤ (R : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.1 : ℝ)|) *
              Real.exp (-(cu / (Real.sqrt 2 * (R : ℝ))) * |(y.2 : ℝ)|)) := by positivity
            linarith
    exact le_of_mul_le_mul_left hmul_le hR4_pos

/-- **Proposition 2.2 (`zero:jump`, No jump at zero field):**
For all `u ≥ 0`, `G_0` is integrable on `ℝ²` and
`0 ≤ M_u - M_0 ≤ u * ∫_{ℝ²} G_0(|x|) dx`. -/
theorem prop_2_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x : ℝ × ℝ => inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) ∧
    0 ≤ inp.Mu u - M0 ∧
    inp.Mu u - M0 ≤ u * (∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) := by
  obtain ⟨hG0_int2d, hsum_tendsto⟩ := tendsto_susceptibility_sum inp.toPublishedZeroFieldInputs
  have hm0_lim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) atTop (𝓝 M0) :=
    tendsto_m0Lat_scaled inp.toPublishedZeroFieldInputs
  have hmu_lim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u) atTop (𝓝 (inp.Mu u)) := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [inp.Mu_zero]
      exact hm0_lim.congr (fun R => by rw [mLat_zero R])
    · exact inp.mag_scaling_limit u hu_pos
  have hdiff_lim : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * (mLat R u - mLat R 0)) atTop
      (𝓝 (inp.Mu u - M0)) := by
    have h := hmu_lim.sub hm0_lim
    refine h.congr (fun R => ?_)
    rw [mLat_zero R]; ring
  have hMu_ge : 0 ≤ inp.Mu u - M0 := by
    refine ge_of_tendsto hdiff_lim ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
    exact mul_nonneg (by positivity) (ghs_mag_deriv_bound_thm R hu (summable_cov0Lat inp.toPublishedZeroFieldInputs R hR)).1
  have hMu_le : inp.Mu u - M0 ≤ u * ∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) := by
    refine le_of_tendsto_of_tendsto hdiff_lim (hsum_tendsto.const_mul u) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hb := (ghs_mag_deriv_bound_thm R hu (summable_cov0Lat inp.toPublishedZeroFieldInputs R hR)).2
    have hpow : (R : ℝ) ^ (1 / 8 : ℝ) * fieldScale R u = u * (R : ℝ) ^ (-(7 / 4 : ℝ)) := by
      unfold fieldScale
      rw [div_eq_mul_inv u, ← Real.rpow_neg hR_pos.le]
      calc (R : ℝ) ^ (1 / 8 : ℝ) * (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))
          = u * ((R : ℝ) ^ (1 / 8 : ℝ) * (R : ℝ) ^ (-(15 / 8 : ℝ))) := by ring
        _ = u * (R : ℝ) ^ (-(7 / 4 : ℝ)) := by rw [← Real.rpow_add hR_pos]; norm_num
    calc (R : ℝ) ^ (1 / 8 : ℝ) * (mLat R u - mLat R 0)
        ≤ (R : ℝ) ^ (1 / 8 : ℝ) * (fieldScale R u * ∑' y : Site, cov0Lat R y) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = u * ((R : ℝ) ^ (-(7 / 4 : ℝ)) * ∑' y : Site, cov0Lat R y) := by
          rw [← mul_assoc, hpow, mul_assoc]
  exact ⟨hG0_int2d, hMu_ge, hMu_le⟩

end IsingWeakFieldParticles
