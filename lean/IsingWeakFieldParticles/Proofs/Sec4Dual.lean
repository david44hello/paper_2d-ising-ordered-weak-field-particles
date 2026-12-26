-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import IsingWeakFieldParticles.Proofs.Sec3Bridges
public import IsingWeakFieldParticles.Proofs.Sec4Schur
public import IsingWeakFieldParticles.Proofs.Sec4DualLimit

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-! # The disordered pair, compact convergence and uniform tails -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles

/-! ### Disordered pair estimates -/

lemma aLimit_bounds {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) :
    (∃ C : ℝ, 0 < C ∧ ∀ T y : ℝ, 2 ≤ T →
      0 ≤ inp.aLimit T y ∧
      inp.aLimit T y ≤ C * T ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * Real.sqrt (T ^ 2 + y ^ 2))) ∧
    (∀ b : ℝ, 1 ≤ b → ∃ Cb : ℝ, 0 < Cb ∧ ∀ T y : ℝ, 2 ≤ T → |y| ≤ b * T →
      Real.exp (-Cb * T) ≤ inp.aLimit T y) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  have haZ_pos : 0 < inp.aZ := by rw [inp.aZ_eq]; positivity
  have hae_kp : ∀ᵐ s ∂inp.aTildeRho, inp.aKappaPrime ≤ s := by
    rw [ae_iff]
    exact measure_mono_null (fun s hs => by simpa using hs) inp.aTildeRho_supp
  -- Integrability of `besselK0 (s * r)` w.r.t. `aTildeRho` for `r ≥ 2`
  have hK_dom : ∀ r : ℝ, 2 ≤ r → ∀ᵐ s ∂inp.aTildeRho,
      0 ≤ (1 / (2 * Real.pi)) * besselK0 (s * r) ∧
      (1 / (2 * Real.pi)) * besselK0 (s * r) ≤
        (Real.sqrt Real.pi / (2 * Real.pi)) * max ((3 * kappa) * Real.exp (3 * kappa)) 3 *
          r ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) * (Real.exp (-s) / s) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    filter_upwards [hae_kp] with s hs
    have hs_gt_κ : kappa < s := lt_of_lt_of_le inp.aKappaPrime_gt hs
    have hs_pos : 0 < s := lt_trans hκ_pos hs_gt_κ
    have hsr_pos : 0 < s * r := mul_pos hs_pos hr_pos
    have hK_pos : 0 < besselK0 (s * r) := besselK0_pos hsr_pos
    refine ⟨by positivity, ?_⟩
    have hKb := besselK0_le_sqrt_exp hsr_pos
    have hsq : Real.sqrt (Real.pi / (s * r)) = Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow (s * r),
        ← Real.rpow_neg hsr_pos.le, Real.mul_rpow hs_pos.le hr_pos.le]
      ring
    rw [hsq] at hKb
    set K0 : ℝ := max ((3 * kappa) * Real.exp (3 * kappa)) 3
    have htail : s ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r)) ≤
        K0 * Real.exp (-kappa * r) * (Real.exp (-s) / s) := by
      by_cases hs3 : s ≤ 3 * kappa
      · have hs_rpow_le1 : s ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by unfold kappa at hs_gt_κ; linarith) (by norm_num)
        have hexp_le : Real.exp (-(s * r)) ≤ Real.exp (-kappa * r) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h1 : 1 ≤ (3 * kappa) * Real.exp (3 * kappa) * (Real.exp (-s) / s) := by
          have hdiv : 1 ≤ (3 * kappa) / s := (one_le_div hs_pos).mpr hs3
          have he : 1 ≤ Real.exp (3 * kappa) * Real.exp (-s) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ ((3 * kappa) / s) * (Real.exp (3 * kappa) * Real.exp (-s)) :=
                mul_le_mul hdiv he zero_le_one (by positivity)
            _ = (3 * kappa) * Real.exp (3 * kappa) * (Real.exp (-s) / s) := by ring
        have hK0_ge : (3 * kappa) * Real.exp (3 * kappa) ≤ K0 := le_max_left _ _
        calc s ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r))
            ≤ 1 * Real.exp (-kappa * r) := mul_le_mul hs_rpow_le1 hexp_le (by positivity) zero_le_one
          _ = Real.exp (-kappa * r) * 1 := by ring
          _ ≤ Real.exp (-kappa * r) * ((3 * kappa) * Real.exp (3 * kappa) * (Real.exp (-s) / s)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ Real.exp (-kappa * r) * (K0 * (Real.exp (-s) / s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK0_ge (by positivity)) (by positivity)
          _ = K0 * Real.exp (-kappa * r) * (Real.exp (-s) / s) := by ring
      · push Not at hs3
        -- `s > 3 * kappa` and `r ≥ 2`: `(s - kappa) * r ≥ (4/3) * s = s + s/3`
        have hexp_split : Real.exp (-(s * r)) ≤ Real.exp (-kappa * r) * Real.exp (-s) * Real.exp (-s / 3) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        have hs_half : s ^ (1 / 2 : ℝ) * Real.exp (-s / 3) ≤ 3 := by
          have h1 : s / 3 ≤ Real.exp (s / 3) := by linarith [Real.add_one_le_exp (s / 3)]
          have h2 : s ^ (1 / 2 : ℝ) ≤ s := by
            have hs1 : 1 ≤ s := by unfold kappa at hs3; linarith
            calc s ^ (1 / 2 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
              _ = s := Real.rpow_one s
          have h3 : s ^ (1 / 2 : ℝ) ≤ 3 * Real.exp (s / 3) := by linarith
          have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-s / 3)).le
          rw [mul_assoc, ← Real.exp_add, show s / 3 + -s / 3 = 0 by ring, Real.exp_zero, mul_one] at h4
          exact h4
        have hs_pow : s ^ (-(1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) / s := by
          have h1 : s ^ (1 / 2 : ℝ) / s = s ^ (1 / 2 : ℝ) * s ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one, ← div_eq_mul_inv]
          rw [h1, ← Real.rpow_add hs_pos]; norm_num
        have hK0_ge : 3 ≤ K0 := le_max_right _ _
        calc s ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r))
            ≤ (s ^ (1 / 2 : ℝ) / s) * (Real.exp (-kappa * r) * Real.exp (-s) * Real.exp (-s / 3)) := by
              rw [hs_pow]; exact mul_le_mul_of_nonneg_left hexp_split (by positivity)
          _ = (s ^ (1 / 2 : ℝ) * Real.exp (-s / 3)) * Real.exp (-kappa * r) * (Real.exp (-s) / s) := by ring
          _ ≤ 3 * Real.exp (-kappa * r) * (Real.exp (-s) / s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_half (by positivity)) (by positivity)
          _ ≤ K0 * Real.exp (-kappa * r) * (Real.exp (-s) / s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK0_ge (by positivity)) (by positivity)
    calc (1 / (2 * Real.pi)) * besselK0 (s * r)
        ≤ (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) * (s ^ (-(1 / 2 : ℝ)) * Real.exp (-(s * r)))) := by
          have := mul_le_mul_of_nonneg_left hKb (by positivity : 0 ≤ 1 / (2 * Real.pi))
          linarith
      _ ≤ (1 / (2 * Real.pi)) * (Real.sqrt Real.pi * r ^ (-(1 / 2 : ℝ)) *
            (K0 * Real.exp (-kappa * r) * (Real.exp (-s) / s))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity)
      _ = (Real.sqrt Real.pi / (2 * Real.pi)) * K0 * r ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) *
            (Real.exp (-s) / s) := by ring
  constructor
  · set K0 : ℝ := max ((3 * kappa) * Real.exp (3 * kappa)) 3
    set I_tilde : ℝ := ∫ s, Real.exp (-s) / s ∂inp.aTildeRho
    have hI_nn : 0 ≤ I_tilde := integral_nonneg_of_ae (hae_kp.mono fun s hs => by
      have : 0 < s := lt_trans hκ_pos (lt_of_lt_of_le inp.aKappaPrime_gt hs)
      positivity)
    set C : ℝ := (inp.aZ / (2 * Real.pi)) * Real.sqrt (Real.pi / kappa) +
      (Real.sqrt Real.pi / (2 * Real.pi)) * K0 * I_tilde + 1
    refine ⟨C, by positivity, ?_⟩
    intro T y hT
    set r : ℝ := Real.sqrt (T ^ 2 + y ^ 2)
    have hr_ge_T : T ≤ r := by
      dsimp [r]; calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (T ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hr_ge2 : 2 ≤ r := le_trans hT hr_ge_T
    have hr_pos : 0 < r := by linarith
    have hT_pos : 0 < T := by linarith
    have hK_int : Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) inp.aTildeRho := by
      have hK_meas : Measurable (fun s : ℝ => besselK0 (s * r)) := by
        unfold besselK0
        exact (((by fun_prop : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-(p.1 * r) * Real.cosh p.2))).stronglyMeasurable).integral_prod_right'
          (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable
      refine (inp.aTildeRho_fin.const_mul
        ((Real.sqrt Real.pi / (2 * Real.pi)) * K0 * r ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r))).mono'
        (measurable_const.mul hK_meas).aestronglyMeasurable ?_
      filter_upwards [hK_dom r hr_ge2] with s hs
      rw [Real.norm_of_nonneg hs.1]
      exact hs.2
    have hterm1_nn : 0 ≤ (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * r) :=
      mul_nonneg (by positivity) (besselK0_pos (mul_pos hκ_pos hr_pos)).le
    have hterm2_nn : 0 ≤ ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂inp.aTildeRho :=
      integral_nonneg_of_ae ((hK_dom r hr_ge2).mono fun _ h => h.1)
    refine ⟨by unfold PublishedTrialInputs.aLimit aLimitFromSpectral; linarith, ?_⟩
    have hr_pow_le : r ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hT_pos hr_ge_T (by norm_num)
    have hterm1_le : (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * r) ≤
        ((inp.aZ / (2 * Real.pi)) * Real.sqrt (Real.pi / kappa)) * T ^ (-(1 / 2 : ℝ)) *
          Real.exp (-kappa * r) := by
      have hKb := besselK0_le_sqrt_exp (mul_pos hκ_pos hr_pos)
      have hsq : Real.sqrt (Real.pi / (kappa * r)) = Real.sqrt (Real.pi / kappa) * r ^ (-(1 / 2 : ℝ)) := by
        rw [div_mul_eq_div_div, Real.sqrt_div (by positivity), div_eq_mul_inv,
          Real.sqrt_eq_rpow r, ← Real.rpow_neg hr_pos.le]
      rw [hsq] at hKb
      calc (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * r)
          ≤ (inp.aZ / (2 * Real.pi)) * (Real.sqrt (Real.pi / kappa) * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(kappa * r))) :=
            mul_le_mul_of_nonneg_left hKb (by positivity)
        _ ≤ (inp.aZ / (2 * Real.pi)) * (Real.sqrt (Real.pi / kappa) * T ^ (-(1 / 2 : ℝ)) * Real.exp (-(kappa * r))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_pow_le (Real.sqrt_nonneg _)) (by positivity)) (by positivity)
        _ = ((inp.aZ / (2 * Real.pi)) * Real.sqrt (Real.pi / kappa)) * T ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) := by
            rw [neg_mul]; ring
    have hterm2_le : ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂inp.aTildeRho ≤
        ((Real.sqrt Real.pi / (2 * Real.pi)) * K0 * I_tilde) * T ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) := by
      have hmono := integral_mono_ae hK_int
        (inp.aTildeRho_fin.const_mul ((Real.sqrt Real.pi / (2 * Real.pi)) * K0 * r ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r)))
        ((hK_dom r hr_ge2).mono fun _ h => h.2)
      have hmono' : ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂inp.aTildeRho ≤
          (Real.sqrt Real.pi / (2 * Real.pi)) * K0 * r ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) * I_tilde :=
        hmono.trans_eq (integral_const_mul _ _)
      calc ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂inp.aTildeRho
          ≤ (Real.sqrt Real.pi / (2 * Real.pi)) * K0 * r ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) * I_tilde := hmono'
        _ ≤ (Real.sqrt Real.pi / (2 * Real.pi)) * K0 * T ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) * I_tilde :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_pow_le (by positivity)) (by positivity)) hI_nn
        _ = ((Real.sqrt Real.pi / (2 * Real.pi)) * K0 * I_tilde) * T ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) := by ring
    unfold PublishedTrialInputs.aLimit aLimitFromSpectral
    have hpos_rhs : 0 ≤ T ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * r) := by positivity
    dsimp [C, r] at *
    nlinarith
  · -- Lower bound `exp(-Cb * T) ≤ aLimit T y` for `T ≥ 2, |y| ≤ b * T`
    intro b hb
    set c0 : ℝ := (inp.aZ / (2 * Real.pi)) * Real.exp (-1)
    have hc0_pos : 0 < c0 := by positivity
    set Cb : ℝ := 2 * kappa * Real.sqrt (1 + b ^ 2) + |Real.log c0| + 1
    refine ⟨Cb, by positivity, ?_⟩
    intro T y hT hy
    set r : ℝ := Real.sqrt (T ^ 2 + y ^ 2)
    have hT_pos : 0 < T := by linarith
    have hr_ge2 : 2 ≤ r := by
      dsimp [r]; calc (2 : ℝ) ≤ T := hT
        _ = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT_pos.le).symm
        _ ≤ Real.sqrt (T ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hr_le : r ≤ T * Real.sqrt (1 + b ^ 2) := by
      dsimp [r]
      have hy2 : y ^ 2 ≤ (b * T) ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      have hsq : T ^ 2 + y ^ 2 ≤ (T * Real.sqrt (1 + b ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      calc Real.sqrt (T ^ 2 + y ^ 2) ≤ Real.sqrt ((T * Real.sqrt (1 + b ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = T * Real.sqrt (1 + b ^ 2) := Real.sqrt_sq (by positivity)
    have hkr_ge1 : 1 ≤ kappa * r := by unfold kappa; nlinarith
    have hK_low := besselK0_ge_sqrt_exp hkr_ge1
    have hpow_ge : Real.exp (-(kappa * r)) ≤ (kappa * r) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (kappa * r) ^ (1 / 2 : ℝ) ≤ kappa * r := by
        calc (kappa * r) ^ (1 / 2 : ℝ) ≤ (kappa * r) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hkr_ge1 (by norm_num)
          _ = kappa * r := Real.rpow_one _
      have h2 : (kappa * r) ^ (1 / 2 : ℝ) ≤ Real.exp (kappa * r) := by
        linarith [Real.add_one_le_exp (kappa * r)]
      rw [Real.exp_neg, Real.rpow_neg (by linarith)]
      exact inv_anti₀ (by positivity) h2
    have hterm2_nn : 0 ≤ ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂inp.aTildeRho :=
      integral_nonneg_of_ae ((hK_dom r hr_ge2).mono fun _ h => h.1)
    have ha_ge : c0 * Real.exp (-2 * kappa * r) ≤ inp.aLimit T y := by
      unfold PublishedTrialInputs.aLimit aLimitFromSpectral
      have h1 : c0 * Real.exp (-2 * kappa * r) ≤ (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * r) := by
        calc c0 * Real.exp (-2 * kappa * r)
            = (inp.aZ / (2 * Real.pi)) * (Real.exp (-1) * Real.exp (-(kappa * r)) * Real.exp (-(kappa * r))) := by
                dsimp [c0]
                have hexp2 : Real.exp (-(kappa * r)) * Real.exp (-(kappa * r)) = Real.exp (-2 * kappa * r) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [mul_assoc (Real.exp (-1)), hexp2]; ring
          _ ≤ (inp.aZ / (2 * Real.pi)) * (Real.exp (-1) * (kappa * r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(kappa * r))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity)
          _ ≤ (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * r) :=
                mul_le_mul_of_nonneg_left hK_low (by positivity)
      linarith
    have hc0_eq : c0 = Real.exp (Real.log c0) := (Real.exp_log hc0_pos).symm
    calc Real.exp (-Cb * T)
        ≤ Real.exp (Real.log c0 + -2 * kappa * r) := by
          apply Real.exp_le_exp.mpr
          have hlog : -|Real.log c0| ≤ Real.log c0 := neg_abs_le _
          dsimp [Cb]
          nlinarith [abs_nonneg (Real.log c0)]
      _ = c0 * Real.exp (-2 * kappa * r) := by rw [Real.exp_add, ← hc0_eq]
      _ ≤ inp.aLimit T y := ha_ge


/-- Strip specialization of `inp.aLat_tendsto_aLimit` for `T ≥ 2` and `|y| ≤ M`. -/
lemma aLat_tendsto_aLimit_strip {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) (T M : ℝ) (hT : 2 ≤ T) (hM : 0 < M) :
    ∀ᶠ (R : ℕ) in atTop, ∀ y x a : ℝ, |y| ≤ M →
      (1 / 2 : ℝ) * inp.aLimit T y ≤ dualSample inp.dualPair R T y x a ∧
      dualSample inp.dualPair R T y x a ≤ 2 * inp.aLimit T y := by
  obtain ⟨C, _, hlower⟩ := (aLimit_bounds inp).2 (max 1 M) (le_max_left _ _)
  have hcomp := inp.aLat_tendsto_aLimit (T + M) (Real.exp (-C * T) / 2)
    (by linarith) (by positivity)
  filter_upwards [hcomp] with R hR y x a hy
  have hlo : (1 / 2 : ℝ) ≤ Real.sqrt (T ^ 2 + y ^ 2) := by
    have : T ≤ Real.sqrt (T ^ 2 + y ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ T)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
    linarith
  have hhi : Real.sqrt (T ^ 2 + y ^ 2) ≤ T + M := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ T + M)]
    apply Real.sqrt_le_sqrt
    have hy2 : y ^ 2 ≤ M ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    nlinarith
  have hy' : |y| ≤ max 1 M * T :=
    hy.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
  have hlow := hlower T y hT hy'
  have hdiff := abs_le.mp (hR T y x a hlo hhi)
  unfold PublishedTrialInputs.aLimit at hlow ⊢
  constructor <;> linarith [Real.exp_pos (-C * T)]

/-- Exponential decay for large R outside the disk of radius one half.
Use the exact-coupling PartFour lattice bound beyond radius four, and
the compact limit with the actual integer shifts on the inner annulus. -/
lemma aLat_decay_thm {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ (R : ℕ) in atTop, ∀ (t y x a : ℝ),
      (1 / 2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2) →
      0 ≤ dualSample inp.dualPair R t y x a ∧ dualSample inp.dualPair R t y x a ≤ C * Real.exp (-c * Real.sqrt (t ^ 2 + y ^ 2)) := by
  have hfar' := Disordered.far inp.dis_decay
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have haZ_pos : 0 < inp.aZ := by rw [inp.aZ_eq]; unfold M0; positivity
  have hae : ∀ᵐ s ∂inp.aTildeRho, inp.aKappaPrime ≤ s := by
    rw [ae_iff]; exact measure_mono_null (fun s hs => by simpa using hs) inp.aTildeRho_supp
  have hsqrt_half : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) = 1 / 2 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]
  have hM_pos : 0 < inp.aLimit (1 / 2) 0 + 1 := by
    have h1 : 0 ≤ inp.aLimit (1 / 2) 0 := by
      unfold PublishedTrialInputs.aLimit aLimitFromSpectral
      have hK1 : 0 ≤ (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2)) :=
        mul_nonneg (by positivity) (besselK0_pos (by rw [hsqrt_half]; positivity)).le
      have hK2 : 0 ≤ ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt ((1 / 2 : ℝ) ^ 2 + 0 ^ 2)) ∂inp.aTildeRho := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hae] with s hs
        have hs_pos : 0 < s := lt_of_lt_of_le (lt_trans hκ_pos inp.aKappaPrime_gt) hs
        exact mul_nonneg (by positivity) (besselK0_pos (by rw [hsqrt_half]; positivity)).le
      linarith
    linarith
  have hcomp : ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ (t y x a : ℝ),
      (1 / 2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2) → Real.sqrt (t ^ 2 + y ^ 2) ≤ 4 →
      dualSample inp.dualPair R t y x a ≤ M := by
    refine ⟨inp.aLimit (1 / 2) 0 + 1, hM_pos, ?_⟩
    filter_upwards [inp.aLat_tendsto_aLimit 4 1 (by norm_num) one_pos] with R hR t y x a hlo hhi
    have hle := (abs_le.mp (hR t y x a hlo hhi)).2
    have ha_le : aLimitFromSpectral inp.aZ inp.aTildeRho t y ≤ inp.aLimit (1 / 2) 0 := by
      unfold PublishedTrialInputs.aLimit aLimitFromSpectral
      rw [hsqrt_half]
      have h1 : (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * Real.sqrt (t ^ 2 + y ^ 2)) ≤
          (inp.aZ / (2 * Real.pi)) * besselK0 (kappa * (1 / 2)) :=
        mul_le_mul_of_nonneg_left
          (besselK0_anti (by positivity) (mul_le_mul_of_nonneg_left hlo hκ_pos.le)) (by positivity)
      have h2 : (∫ s, (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) ∂inp.aTildeRho) ≤
          ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * (1 / 2)) ∂inp.aTildeRho := by
        refine integral_mono_ae (inp.aTildeRho_bessel _ (by linarith))
          (inp.aTildeRho_bessel _ (by norm_num)) ?_
        filter_upwards [hae] with s hs
        have hs_pos : 0 < s := lt_of_lt_of_le (lt_trans hκ_pos inp.aKappaPrime_gt) hs
        exact mul_le_mul_of_nonneg_left
          (besselK0_anti (by positivity) (mul_le_mul_of_nonneg_left hlo hs_pos.le)) (by positivity)
      linarith
    linarith
  exact aLat_decay_of_dual_bound (dualSample inp.dualPair) inp.aLat_nonneg hfar' hcomp

end IsingWeakFieldParticles
