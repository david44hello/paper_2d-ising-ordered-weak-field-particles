-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.Sec4MinMaxCore

import all IsingWeakFieldParticles.Proofs.Sec4MinMaxCore
import IsingWeakFieldParticles.Proofs.Sec3Breakup
import IsingWeakFieldParticles.Proofs.Sec4TrialField
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real InnerProductSpace ContDiff FourierTransform

namespace IsingWeakFieldParticles

set_option maxHeartbeats 800000 in
theorem thm_4_1_part_i {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥)
    (n : ℕ) (ε : ℝ) (hn : 1 ≤ n) (hε : 0 < ε) :
    ∃ u0 : ℝ, 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
      (n : ℕ∞) ≤ particleCountWithMult (inp.specU u)
        (Set.Ioo 0 (mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ))) ∧
      (n = 1 → mu ≤ massGap (inp.specU u) ∧
        massGap (inp.specU u) ≤ mu + (airyLevel 1 + ε) * u ^ (2 / 3 : ℝ)) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  have haZ_pos : 0 < inp.aZ := by rw [inp.aZ_eq]; positivity
  set αZ : ℝ := (inp.aZ / (2 * kappa)) ^ 2
  have hαZ_pos : 0 < αZ := by positivity
  -- Obtain Airy Rayleigh-Ritz smooth compactly supported basis `χ` on `[a0, b0] ⊂ (0, ∞)`
  obtain ⟨χ, a0, b0, ha0_pos, hab0, hχ_reg, hχ_rr⟩ := inp.airy_rayleigh_ritz n ε hn hε
  have hb0_pos : 0 < b0 := lt_trans ha0_pos hab0
  -- Bound `‖deriv g‖²` and `‖iteratedDeriv 2 g‖²` uniformly over `c : Fin n → ℂ`
  have hχ_cs : ∀ i : Fin n, HasCompactSupport (fun r => (χ i r : ℂ)) := fun i => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a0) (b := b0)) ?_
    intro r hr
    by_contra hnot
    exact hr (by simp [(hχ_reg i).2 r hnot])
  have hχ_cd : ∀ i : Fin n, ContDiff ℝ ∞ (fun r => (χ i r : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (hχ_reg i).1
  set Cd1 : ℝ := (n : ℝ) * (∑ i : Fin n, ∫ r : ℝ, ‖deriv (fun x => (χ i x : ℂ)) r‖ ^ 2) + 1
  set Cd2 : ℝ := (n : ℝ) * (∑ i : Fin n, ∫ r : ℝ, ‖iteratedDeriv 2 (fun x => (χ i x : ℂ)) r‖ ^ 2) + 1
  have hCd1_pos : 0 < Cd1 := by
    have : 0 ≤ ∑ i : Fin n, ∫ r : ℝ, ‖deriv (fun x => (χ i x : ℂ)) r‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    dsimp [Cd1]; positivity
  have hCd2_pos : 0 < Cd2 := by
    have : 0 ≤ ∑ i : Fin n, ∫ r : ℝ, ‖iteratedDeriv 2 (fun x => (χ i x : ℂ)) r‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    dsimp [Cd2]; positivity
  have hfin_cs : ∀ (k : ℕ) (c : Fin n → ℂ),
      ∫ r : ℝ, ‖iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r‖ ^ 2 ≤
        ((n : ℝ) * ∑ i : Fin n, ∫ r : ℝ, ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2) *
          (∑ i : Fin n, ‖c i‖ ^ 2) := by
    intro k c
    have hderiv_sum : ∀ r : ℝ,
        iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r =
          ∑ i : Fin n, c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r := by
      induction k with
      | zero => intro r; simp [iteratedDeriv_zero]
      | succ k ih =>
        intro r
        rw [iteratedDeriv_succ]
        have hfun : iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) =
            fun x => ∑ i : Fin n, c i * iteratedDeriv k (fun y => (χ i y : ℂ)) x := funext ih
        rw [hfun, deriv_fun_sum (fun i _ =>
          ((contDiff_infty_iteratedDeriv (hχ_cd i) k).differentiable (by simp) r).const_mul (c i))]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [deriv_const_mul _ ((contDiff_infty_iteratedDeriv (hχ_cd i) k).differentiable (by simp) r),
          ← iteratedDeriv_succ]
    have hpt : ∀ r : ℝ, ‖iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r‖ ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ‖c i‖ ^ 2 * ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2 := by
      intro r
      rw [hderiv_sum r]
      have h1 : ‖∑ i : Fin n, c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ≤
          ∑ i : Fin n, ‖c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ := norm_sum_le _ _
      have h2 : (∑ i : Fin n, ‖c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, ‖c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ => (1 : ℝ)) (fun i => ‖c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖)
        simpa [Finset.card_univ, Fintype.card_fin] using hcs
      calc ‖∑ i : Fin n, c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2
          ≤ (∑ i : Fin n, ‖c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (n : ℝ) * ∑ i : Fin n, ‖c i * iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2 := h2
        _ = (n : ℝ) * ∑ i : Fin n, ‖c i‖ ^ 2 * ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2 := by
            congr 1; refine Finset.sum_congr rfl (fun i _ => by rw [norm_mul, mul_pow])
    have hint_l : Integrable (fun r : ℝ => ‖iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r‖ ^ 2) volume := by
      have hcd : ContDiff ℝ ∞ (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) :=
        ContDiff.sum (fun i _ => contDiff_const.mul (hχ_cd i))
      have hcs : HasCompactSupport (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a0) (b := b0)) ?_
        intro r hr
        by_contra hnot
        exact hr (Finset.sum_eq_zero fun i _ => by rw [(hχ_reg i).2 r hnot, Complex.ofReal_zero, mul_zero])
      have hcont : Continuous (fun r : ℝ => ‖iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r‖ ^ 2) :=
        ((contDiff_infty_iteratedDeriv hcd k).continuous.norm).pow 2
      have hcs2 : HasCompactSupport (fun r : ℝ => ‖iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r‖ ^ 2) :=
        (hasCompactSupport_iteratedDeriv hcs k).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
      exact hcont.integrable_of_hasCompactSupport hcs2
    have hint_i : ∀ i : Fin n, Integrable (fun r : ℝ => ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2) volume := fun i => by
      have hcont : Continuous (fun r : ℝ => ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2) :=
        ((contDiff_infty_iteratedDeriv (hχ_cd i) k).continuous.norm).pow 2
      have hcs2 : HasCompactSupport (fun r : ℝ => ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2) :=
        (hasCompactSupport_iteratedDeriv (hχ_cs i) k).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
      exact hcont.integrable_of_hasCompactSupport hcs2
    have hint_r : Integrable (fun r : ℝ =>
        (n : ℝ) * ∑ i : Fin n, ‖c i‖ ^ 2 * ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2) volume :=
      (integrable_finset_sum_real Finset.univ
        (fun i r => ‖c i‖ ^ 2 * ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2)
        (fun i _ => (hint_i i).const_mul _)).const_mul _
    calc ∫ r : ℝ, ‖iteratedDeriv k (fun x => ∑ i : Fin n, c i * (χ i x : ℂ)) r‖ ^ 2
        ≤ ∫ r : ℝ, (n : ℝ) * ∑ i : Fin n, ‖c i‖ ^ 2 * ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2 :=
          integral_mono hint_l hint_r hpt
      _ = (n : ℝ) * ∑ i : Fin n, ‖c i‖ ^ 2 * ∫ r : ℝ, ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2 := by
          rw [integral_const_mul, integral_finset_sum_real Finset.univ
            (fun i r => ‖c i‖ ^ 2 * ‖iteratedDeriv k (fun x => (χ i x : ℂ)) r‖ ^ 2)
            (fun i _ => (hint_i i).const_mul _)]
          congr 1; refine Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
      _ ≤ (n : ℝ) * ∑ i : Fin n, ‖c i‖ ^ 2 *
            (∑ j : Fin n, ∫ r : ℝ, ‖iteratedDeriv k (fun x => (χ j x : ℂ)) r‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact Finset.single_le_sum
            (f := fun j : Fin n => ∫ r : ℝ, ‖iteratedDeriv k (fun x => (χ j x : ℂ)) r‖ ^ 2)
            (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
      _ = ((n : ℝ) * ∑ j : Fin n, ∫ r : ℝ, ‖iteratedDeriv k (fun x => (χ j x : ℂ)) r‖ ^ 2) *
            (∑ i : Fin n, ‖c i‖ ^ 2) := by
          rw [← Finset.sum_mul]; ring
  -- Obtain `lem_4_4` and `aHat` bounds
  obtain ⟨C44, c044, hC44_pos, hc044_pos, h44⟩ := lem_4_4 inp
  obtain ⟨hcGap_pos, C_hat, C_tail, hC_hat_pos, hC_tail_pos, haHat⟩ := aHat_decomp_bounds inp
  set cGap : ℝ := inp.aKappaPrime - kappa
  -- Choose `C1` so `cGap * C1 ≥ 1` and `3 * kappa * C1 ≥ 1`
  set C1 : ℝ := max (1 / cGap) (1 / (3 * kappa)) + 1
  have hC1_pos : 0 < C1 := by positivity
  have hC1_gap : 1 ≤ cGap * C1 := by
    have : 1 / cGap ≤ C1 := le_trans (le_max_left _ _) (by linarith)
    exact (div_le_iff₀ hcGap_pos).mp this |> fun h => by linarith
  have hC1_3k : 1 ≤ 3 * kappa * C1 := by
    have : 1 / (3 * kappa) ≤ C1 := le_trans (le_max_right _ _) (by linarith)
    exact (div_le_iff₀ (by positivity)).mp this |> fun h => by linarith
  -- Choose `t(u) = max 1 (ceil(C1 * log(1/u) / 2))`, `T(u) = 2 * t(u)`
  let tOf : ℝ → ℕ := fun u => max 1 (Nat.ceil (C1 * Real.log (1 / u) / 2))
  -- Asymptotic helper: for any `α > 0`, `u^α * (log(1/u))^k → 0` as `u → 0⁺`
  have hlog_pow_tendsto : ∀ (α : ℝ) (k : ℕ), 0 < α →
      Tendsto (fun u : ℝ => u ^ α * (Real.log (1 / u)) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro α k hα
    have hinv_top : Tendsto (fun u : ℝ => (1 / u : ℝ)) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun u : ℝ => Real.log (1 / u)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    have hmain : Tendsto (fun y : ℝ => y ^ k / Real.exp (α * y)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have hcomp := h.comp (Tendsto.const_mul_atTop hα tendsto_id)
      have heq : (fun y : ℝ => y ^ k / Real.exp (α * y)) =
          fun y : ℝ => (α ^ k)⁻¹ * ((α * y) ^ k * Real.exp (-(α * y))) := by
        ext y; rw [mul_pow, Real.exp_neg]; field_simp [hα.ne']
      rw [heq]
      simpa using hcomp.const_mul (α ^ k)⁻¹
    refine (hmain.comp hlog_top).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with u ⟨hu0, hu1⟩
    dsimp only [Function.comp_def]
    rw [mul_comm α, Real.exp_mul, Real.exp_log (one_div_pos.mpr hu0), one_div, Real.inv_rpow hu0.le,
      div_inv_eq_mul, mul_comm]
  -- Bound `T(u) + 1 ≤ C1 * log(1/u) + 4` for `0 < u < 1`
  have hT_bounds : ∀ u : ℝ, 0 < u → u ≤ Real.exp (-2 / C1) →
      C1 * Real.log (1 / u) ≤ (2 * tOf u : ℝ) ∧ (2 * tOf u : ℝ) ≤ C1 * Real.log (1 / u) + 3 := by
    intro u hu0 hu_le
    have hlog_ge : 2 ≤ C1 * Real.log (1 / u) := by
      have h1 : Real.exp (2 / C1) ≤ 1 / u := by
        rw [le_div_iff₀ hu0]
        have := mul_le_mul_of_nonneg_left hu_le (Real.exp_pos (2 / C1)).le
        rwa [← Real.exp_add, show 2 / C1 + -2 / C1 = 0 by ring, Real.exp_zero] at this
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      rwa [div_le_iff₀ hC1_pos, mul_comm] at h2
    have hceil_ge1 : 1 ≤ Nat.ceil (C1 * Real.log (1 / u) / 2) :=
      Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have ht_eq : tOf u = Nat.ceil (C1 * Real.log (1 / u) / 2) := max_eq_right hceil_ge1
    rw [ht_eq]
    have hle := Nat.le_ceil (C1 * Real.log (1 / u) / 2)
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ C1 * Real.log (1 / u) / 2)
    constructor <;> linarith
  -- Define `L := |airyLevel n + ε|` and verify all error terms are `o(u^{2/3})` as `u → 0⁺`
  set L : ℝ := |airyLevel n + ε| + 1
  have hL_pos : 0 < L := by positivity
  -- Collect every error coefficient (all independent of `u` and `c`!)
  set K_exp : ℝ := Real.exp (2 * kappa)
  have hK_exp_pos : 0 < K_exp := Real.exp_pos _
  -- Assemble the `Eventually` condition on `u ∈ 𝓝[>] 0`
  have hev_u : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ),
      u ≤ Real.exp (-2 / C1) ∧
      u ≤ 1 ∧
      1 ≤ a0 * u ^ (-(1 / 3 : ℝ)) ∧
      C44 * ((2 * tOf u + 1 : ℕ) : ℝ) ≤ a0 * u ^ (-(1 / 3 : ℝ)) ∧
      u * ((2 * tOf u + 1 : ℕ) : ℝ) ^ 2 ≤ c044 ∧
      u * ((2 * tOf u + 1 : ℕ) : ℝ) * (b0 * u ^ (-(1 / 3 : ℝ))) ≤ c044 ∧
      mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ) > 0 ∧
      mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ) < 2 * mu ∧
      L * u ^ (2 / 3 : ℝ) ≤ 1 ∧
      -- Combined total error `< αZ * (ε / 4) * u ^ (2 / 3)`
      (let T : ℝ := (2 * tOf u : ℝ)
       let E_err_44 : ℝ := (1 + Real.exp 1) * K_exp * C44 *
         ((u * (T + 1) ^ 2 + u ^ 2 * (T + 1) ^ 2 * (b0 * u ^ (-(1 / 3 : ℝ))) ^ 2) + u)
       let E_err_tail : ℝ := (1 + Real.exp 1) * K_exp * C_tail * u
       let E_err_p4 : ℝ := (1 + Real.exp 1) * K_exp * αZ *
         (1 / kappa ^ 4 + 5 * (T + 1) / (4 * kappa ^ 3) + (T + 1) ^ 2 / (2 * kappa ^ 2)) *
         (Cd2 * u ^ (4 / 3 : ℝ))
       let E_err_w : ℝ := (1 + Real.exp 1) * K_exp * (2 * M0 * (T + 1) * b0 * u ^ (2 / 3 : ℝ)) *
         (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + (T + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))
       let E_err_cross : ℝ := αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
         L * u ^ (4 / 3 : ℝ) * ((T / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * T * b0))
       E_err_44 + E_err_tail + E_err_p4 + E_err_w + E_err_cross < αZ * (ε / 4) * u ^ (2 / 3 : ℝ)) := by
    -- Helper: `(T(u) + 1)^k * u^α → 0` for any `α > 0`, `k : ℕ`
    have hT_pow_tendsto : ∀ (α : ℝ) (k : ℕ), 0 < α →
        Tendsto (fun u : ℝ => u ^ α * ((2 * tOf u : ℝ) + 1) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro α k hα
      have hup : Tendsto (fun u : ℝ => u ^ α * (C1 * Real.log (1 / u) + 4) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hdom : Tendsto (fun u : ℝ => (2 : ℝ) ^ k * ((C1 ^ k) * (u ^ α * (Real.log (1 / u)) ^ k) +
            (4 : ℝ) ^ k * u ^ α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h1 := (hlog_pow_tendsto α k hα).const_mul (C1 ^ k)
          have h2 : Tendsto (fun u : ℝ => u ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa using hlog_pow_tendsto α 0 hα
          simpa using (h1.add (h2.const_mul ((4 : ℝ) ^ k))).const_mul ((2 : ℝ) ^ k)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-2 / C1))] with u ⟨hu0, hu1⟩
          have hlog0 : 0 ≤ Real.log (1 / u) := Real.log_nonneg (by
            rw [one_le_div hu0]
            exact le_trans hu1.le (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hC1_pos.le)))
          positivity
        · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-2 / C1))] with u ⟨hu0, hu1⟩
          have hlog0 : 0 ≤ Real.log (1 / u) := Real.log_nonneg (by
            rw [one_le_div hu0]
            exact le_trans hu1.le (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hC1_pos.le)))
          have hadd : (C1 * Real.log (1 / u) + 4) ^ k ≤ (2 : ℝ) ^ k * ((C1 * Real.log (1 / u)) ^ k + 4 ^ k) := by
            have hm : C1 * Real.log (1 / u) + 4 ≤ 2 * max (C1 * Real.log (1 / u)) 4 := by
              have := le_max_left (C1 * Real.log (1 / u)) 4
              have := le_max_right (C1 * Real.log (1 / u)) 4; linarith
            calc (C1 * Real.log (1 / u) + 4) ^ k
                ≤ (2 * max (C1 * Real.log (1 / u)) 4) ^ k := pow_le_pow_left₀ (by positivity) hm k
              _ = 2 ^ k * (max (C1 * Real.log (1 / u)) 4) ^ k := mul_pow _ _ k
              _ ≤ 2 ^ k * ((C1 * Real.log (1 / u)) ^ k + 4 ^ k) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rcases le_total (C1 * Real.log (1 / u)) 4 with hle | hle
                  · rw [max_eq_right hle]; linarith [pow_nonneg (by positivity : 0 ≤ C1 * Real.log (1 / u)) k]
                  · rw [max_eq_left hle]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
          calc u ^ α * (C1 * Real.log (1 / u) + 4) ^ k
              ≤ u ^ α * ((2 : ℝ) ^ k * ((C1 * Real.log (1 / u)) ^ k + 4 ^ k)) :=
                mul_le_mul_of_nonneg_left hadd (Real.rpow_nonneg hu0.le _)
            _ = (2 : ℝ) ^ k * (C1 ^ k * (u ^ α * Real.log (1 / u) ^ k) + 4 ^ k * u ^ α) := by
                rw [mul_pow]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (by positivity)
      · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-2 / C1))] with u ⟨hu0, hu1⟩
        have hb := (hT_bounds u hu0 hu1.le).2
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (Real.rpow_nonneg hu0.le _)
    have hu_rpow_0 : ∀ α : ℝ, 0 < α → Tendsto (fun u : ℝ => u ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun α hα => by
      simpa using hlog_pow_tendsto α 0 hα
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ Real.exp (-2 / C1) :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT (Real.exp_pos (-2 / C1))) fun _ h => h.2.le
    have h2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ 1 :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT one_pos) fun _ h => h.2.le
    have h3 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 1 ≤ a0 * u ^ (-(1 / 3 : ℝ)) := by
      filter_upwards [(hu_rpow_0 (1 / 3) (by norm_num)).eventually (Iio_mem_nhds ha0_pos), self_mem_nhdsWithin] with u hu hu0
      have hpos : 0 < u ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (Set.mem_Ioi.mp hu0) _
      rw [Real.rpow_neg (Set.mem_Ioi.mp hu0).le, ← div_eq_mul_inv, one_le_div hpos]
      exact hu.le
    have h4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), C44 * ((2 * tOf u + 1 : ℕ) : ℝ) ≤ a0 * u ^ (-(1 / 3 : ℝ)) := by
      filter_upwards [(hT_pow_tendsto (1 / 3) 1 (by norm_num)).eventually
        (Iio_mem_nhds (div_pos ha0_pos hC44_pos)), self_mem_nhdsWithin] with u hu hu0
      have hpos : 0 < u ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (Set.mem_Ioi.mp hu0) _
      have hu' : C44 * (u ^ (1 / 3 : ℝ) * ((2 * tOf u : ℝ) + 1)) < a0 := by
        have := (lt_div_iff₀ hC44_pos).mp (by simpa using hu); linarith
      rw [Real.rpow_neg (Set.mem_Ioi.mp hu0).le, ← div_eq_mul_inv, le_div_iff₀ hpos]
      push_cast; linarith
    have h5 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * ((2 * tOf u + 1 : ℕ) : ℝ) ^ 2 ≤ c044 := by
      filter_upwards [(hT_pow_tendsto 1 2 one_pos).eventually (Iio_mem_nhds hc044_pos)] with u hu
      have : u ^ (1 : ℝ) = u := Real.rpow_one u
      push_cast; rw [this] at hu; linarith
    have h6 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * ((2 * tOf u + 1 : ℕ) : ℝ) * (b0 * u ^ (-(1 / 3 : ℝ))) ≤ c044 := by
      filter_upwards [(hT_pow_tendsto (2 / 3) 1 (by norm_num)).eventually
        (Iio_mem_nhds (div_pos hc044_pos (by linarith : 0 < b0))), self_mem_nhdsWithin] with u hu hu0
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu0
      have hpow : u * u ^ (-(1 / 3 : ℝ)) = u ^ (2 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu_pos]; norm_num
      have hu' : b0 * (u ^ (2 / 3 : ℝ) * ((2 * tOf u : ℝ) + 1)) < c044 := by
        have := (lt_div_iff₀ (by linarith : 0 < b0)).mp (by simpa using hu); linarith
      push_cast
      have : u * ((2 * (tOf u : ℝ) + 1)) * (b0 * u ^ (-(1 / 3 : ℝ))) =
          b0 * ((u * u ^ (-(1 / 3 : ℝ))) * (2 * (tOf u : ℝ) + 1)) := by ring
      rw [this, hpow]; linarith
    have h7 : ∀ᶠ u in 𝓝[>] (0 : ℝ), mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ) > 0 := by
      filter_upwards [(hu_rpow_0 (2 / 3) (by norm_num)).eventually
        (Iio_mem_nhds (div_pos (half_pos hmu_pos) hL_pos)), self_mem_nhdsWithin] with u hu hu0
      have hu_nn : 0 ≤ u ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Set.mem_Ioi.mp hu0).le _
      have habs : |(airyLevel n + ε) * u ^ (2 / 3 : ℝ)| ≤ L * u ^ (2 / 3 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hu_nn]; exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hu_nn
      have hlt : L * u ^ (2 / 3 : ℝ) < mu / 2 := by
        have := (lt_div_iff₀ hL_pos).mp hu; linarith
      linarith [(abs_le.mp habs).1]
    have h8 : ∀ᶠ u in 𝓝[>] (0 : ℝ), mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ) < 2 * mu := by
      filter_upwards [(hu_rpow_0 (2 / 3) (by norm_num)).eventually
        (Iio_mem_nhds (div_pos (half_pos hmu_pos) hL_pos)), self_mem_nhdsWithin] with u hu hu0
      have hu_nn : 0 ≤ u ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Set.mem_Ioi.mp hu0).le _
      have habs : |(airyLevel n + ε) * u ^ (2 / 3 : ℝ)| ≤ L * u ^ (2 / 3 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hu_nn]; exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hu_nn
      have hlt : L * u ^ (2 / 3 : ℝ) < mu / 2 := by
        have := (lt_div_iff₀ hL_pos).mp hu; linarith
      linarith [(abs_le.mp habs).2]
    have h9 : ∀ᶠ u in 𝓝[>] (0 : ℝ), L * u ^ (2 / 3 : ℝ) ≤ 1 := by
      filter_upwards [(hu_rpow_0 (2 / 3) (by norm_num)).eventually (Iio_mem_nhds (inv_pos.mpr hL_pos))] with u hu
      have := (lt_inv_comm₀ (by positivity) hL_pos)
      have h1 : u ^ (2 / 3 : ℝ) * L < 1 := by rwa [← lt_div_iff₀ hL_pos, one_div]
      linarith
    -- Divide the combined error by `u^(2/3)` and show it tends to `0` as `u → 0⁺`!
    have h10 : ∀ᶠ u in 𝓝[>] (0 : ℝ),
        (let T : ℝ := (2 * tOf u : ℝ)
         let E_err_44 : ℝ := (1 + Real.exp 1) * K_exp * C44 *
           ((u * (T + 1) ^ 2 + u ^ 2 * (T + 1) ^ 2 * (b0 * u ^ (-(1 / 3 : ℝ))) ^ 2) + u)
         let E_err_tail : ℝ := (1 + Real.exp 1) * K_exp * C_tail * u
         let E_err_p4 : ℝ := (1 + Real.exp 1) * K_exp * αZ *
           (1 / kappa ^ 4 + 5 * (T + 1) / (4 * kappa ^ 3) + (T + 1) ^ 2 / (2 * kappa ^ 2)) *
           (Cd2 * u ^ (4 / 3 : ℝ))
         let E_err_w : ℝ := (1 + Real.exp 1) * K_exp * (2 * M0 * (T + 1) * b0 * u ^ (2 / 3 : ℝ)) *
           (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + (T + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))
         let E_err_cross : ℝ := αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
           L * u ^ (4 / 3 : ℝ) * ((T / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * T * b0))
         E_err_44 + E_err_tail + E_err_p4 + E_err_w + E_err_cross < αZ * (ε / 4) * u ^ (2 / 3 : ℝ)) := by
      have hlim_ratio : Tendsto (fun u : ℝ =>
          let T : ℝ := (2 * tOf u : ℝ)
          (1 + Real.exp 1) * K_exp * C44 *
            (u ^ (1 / 3 : ℝ) * (T + 1) ^ 2 + b0 ^ 2 * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2) + u ^ (1 / 3 : ℝ)) +
          (1 + Real.exp 1) * K_exp * C_tail * u ^ (1 / 3 : ℝ) +
          (1 + Real.exp 1) * K_exp * αZ * Cd2 *
            ((1 / kappa ^ 4) * u ^ (2 / 3 : ℝ) + (5 / (4 * kappa ^ 3)) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
              (1 / (2 * kappa ^ 2)) * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2)) +
          (1 + Real.exp 1) * K_exp * (2 * M0 * b0 * Real.sqrt 2) *
            (C_tail * (u ^ (1 : ℝ) * (T + 1)) +
              αZ * Real.sqrt Cd2 * ((1 / kappa ^ 2) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
                (1 / kappa) * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2))) +
          αZ * (L ^ 2 * u ^ (2 / 3 : ℝ) +
            L * ((Cd1 / kappa + 2 * M0 * b0) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
              (Cd1 / kappa ^ 2) * u ^ (2 / 3 : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have ht1 := hT_pow_tendsto (1 / 3) 2 (by norm_num)
        have ht2 := hT_pow_tendsto (2 / 3) 2 (by norm_num)
        have ht3 := hT_pow_tendsto (2 / 3) 1 (by norm_num)
        have ht4 := hT_pow_tendsto 1 1 one_pos
        have hr1 := hu_rpow_0 (1 / 3) (by norm_num)
        have hr2 := hu_rpow_0 (2 / 3) (by norm_num)
        simp only [pow_one] at ht3 ht4
        have ha := ((ht1.add (ht2.const_mul (b0 ^ 2))).add hr1).const_mul ((1 + Real.exp 1) * K_exp * C44)
        have hb := hr1.const_mul ((1 + Real.exp 1) * K_exp * C_tail)
        have hc := (((hr2.const_mul (1 / kappa ^ 4)).add (ht3.const_mul (5 / (4 * kappa ^ 3)))).add
          (ht2.const_mul (1 / (2 * kappa ^ 2)))).const_mul ((1 + Real.exp 1) * K_exp * αZ * Cd2)
        have hd := ((ht4.const_mul C_tail).add (((ht3.const_mul (1 / kappa ^ 2)).add
          (ht2.const_mul (1 / kappa))).const_mul (αZ * Real.sqrt Cd2))).const_mul
          ((1 + Real.exp 1) * K_exp * (2 * M0 * b0 * Real.sqrt 2))
        have he := ((hr2.const_mul (L ^ 2)).add (((ht3.const_mul (Cd1 / kappa + 2 * M0 * b0)).add
          (hr2.const_mul (Cd1 / kappa ^ 2))).const_mul L)).const_mul αZ
        simpa using (((ha.add hb).add hc).add hd).add he
      filter_upwards [hlim_ratio.eventually (Iio_mem_nhds (show 0 < αZ * (ε / 4) by positivity)),
        self_mem_nhdsWithin] with u hu hu0
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu0
      have hu23_pos : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu_pos _
      set T : ℝ := (2 * tOf u : ℝ)
      have hT_nn : 0 ≤ T := by positivity
      have hpow1 : u = u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      have hpow2 : u ^ 2 * (u ^ (-(1 / 3 : ℝ))) ^ 2 = u ^ (2 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_natCast (u ^ (-(1 / 3 : ℝ))) 2,
          ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; norm_num
      have hpow3 : u ^ (4 / 3 : ℝ) = u ^ (2 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hu_pos]; norm_num
      have hle_ratio :
          ((1 + Real.exp 1) * K_exp * C44 *
            ((u * (T + 1) ^ 2 + u ^ 2 * (T + 1) ^ 2 * (b0 * u ^ (-(1 / 3 : ℝ))) ^ 2) + u) +
          (1 + Real.exp 1) * K_exp * C_tail * u +
          (1 + Real.exp 1) * K_exp * αZ *
            (1 / kappa ^ 4 + 5 * (T + 1) / (4 * kappa ^ 3) + (T + 1) ^ 2 / (2 * kappa ^ 2)) *
            (Cd2 * u ^ (4 / 3 : ℝ)) +
          (1 + Real.exp 1) * K_exp * (2 * M0 * (T + 1) * b0 * u ^ (2 / 3 : ℝ)) *
            (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + (T + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) +
          αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
            L * u ^ (4 / 3 : ℝ) * ((T / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * T * b0))) ≤
          ((1 + Real.exp 1) * K_exp * C44 *
            (u ^ (1 / 3 : ℝ) * (T + 1) ^ 2 + b0 ^ 2 * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2) + u ^ (1 / 3 : ℝ)) +
          (1 + Real.exp 1) * K_exp * C_tail * u ^ (1 / 3 : ℝ) +
          (1 + Real.exp 1) * K_exp * αZ * Cd2 *
            ((1 / kappa ^ 4) * u ^ (2 / 3 : ℝ) + (5 / (4 * kappa ^ 3)) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
              (1 / (2 * kappa ^ 2)) * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2)) +
          (1 + Real.exp 1) * K_exp * (2 * M0 * b0 * Real.sqrt 2) *
            (C_tail * (u ^ (1 : ℝ) * (T + 1)) +
              αZ * Real.sqrt Cd2 * ((1 / kappa ^ 2) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
                (1 / kappa) * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2))) +
          αZ * (L ^ 2 * u ^ (2 / 3 : ℝ) +
            L * ((Cd1 / kappa + 2 * M0 * b0) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
              (Cd1 / kappa ^ 2) * u ^ (2 / 3 : ℝ)))) * u ^ (2 / 3 : ℝ) := by
        have hstep_b : u ^ 2 * (T + 1) ^ 2 * (b0 * u ^ (-(1 / 3 : ℝ))) ^ 2 =
            b0 ^ 2 * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2) * u ^ (2 / 3 : ℝ) := by
          rw [mul_pow, show u ^ 2 * (T + 1) ^ 2 * (b0 ^ 2 * (u ^ (-(1 / 3 : ℝ))) ^ 2) =
            b0 ^ 2 * (T + 1) ^ 2 * (u ^ 2 * (u ^ (-(1 / 3 : ℝ))) ^ 2) by ring, hpow2]; ring
        have hstep_T : T ≤ T + 1 := by linarith
        have hstep_u1 : u ^ (1 : ℝ) = u := Real.rpow_one u
        rw [hstep_b, hstep_u1]
        have hcr : αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
            L * u ^ (4 / 3 : ℝ) * ((T / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * T * b0)) ≤
            αZ * (L ^ 2 * u ^ (2 / 3 : ℝ) +
              L * ((Cd1 / kappa + 2 * M0 * b0) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
                (Cd1 / kappa ^ 2) * u ^ (2 / 3 : ℝ))) * u ^ (2 / 3 : ℝ) := by
          rw [hpow3]
          have hb0_pos : 0 < b0 := lt_trans ha0_pos hab0
          have hcoeff_nn : 0 ≤ Cd1 / kappa + 2 * M0 * b0 := by positivity
          have : (T / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * T * b0 ≤
              (Cd1 / kappa + 2 * M0 * b0) * (T + 1) + Cd1 / kappa ^ 2 := by
            have : (T / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * T * b0 =
                (Cd1 / kappa + 2 * M0 * b0) * T + Cd1 / kappa ^ 2 := by ring
            rw [this]; nlinarith only [hcoeff_nn, hstep_T]
          have hmul1 := mul_le_mul_of_nonneg_left this
            (mul_nonneg hL_pos.le (mul_nonneg hu23_pos.le hu23_pos.le))
          nlinarith only [hmul1, hαZ_pos]
        have hterm1 : (1 + Real.exp 1) * K_exp * C44 *
            ((u * (T + 1) ^ 2 + b0 ^ 2 * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2) * u ^ (2 / 3 : ℝ)) + u) =
            (1 + Real.exp 1) * K_exp * C44 *
              (u ^ (1 / 3 : ℝ) * (T + 1) ^ 2 + b0 ^ 2 * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2) + u ^ (1 / 3 : ℝ)) *
              u ^ (2 / 3 : ℝ) := by
          linear_combination (1 + Real.exp 1) * K_exp * C44 * ((T + 1) ^ 2 + 1) * hpow1
        have hterm2 : (1 + Real.exp 1) * K_exp * C_tail * u =
            (1 + Real.exp 1) * K_exp * C_tail * u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) := by
          linear_combination (1 + Real.exp 1) * K_exp * C_tail * hpow1
        have hterm3 : (1 + Real.exp 1) * K_exp * αZ *
            (1 / kappa ^ 4 + 5 * (T + 1) / (4 * kappa ^ 3) + (T + 1) ^ 2 / (2 * kappa ^ 2)) *
            (Cd2 * u ^ (4 / 3 : ℝ)) =
            (1 + Real.exp 1) * K_exp * αZ * Cd2 *
              ((1 / kappa ^ 4) * u ^ (2 / 3 : ℝ) + (5 / (4 * kappa ^ 3)) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
                (1 / (2 * kappa ^ 2)) * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2)) * u ^ (2 / 3 : ℝ) := by
          rw [hpow3]; ring
        have hterm4 : (1 + Real.exp 1) * K_exp * (2 * M0 * (T + 1) * b0 * u ^ (2 / 3 : ℝ)) *
            (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + (T + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) =
            (1 + Real.exp 1) * K_exp * (2 * M0 * b0 * Real.sqrt 2) *
              (C_tail * (u * (T + 1)) +
                αZ * Real.sqrt Cd2 * ((1 / kappa ^ 2) * (u ^ (2 / 3 : ℝ) * (T + 1)) +
                  (1 / kappa) * (u ^ (2 / 3 : ℝ) * (T + 1) ^ 2))) * u ^ (2 / 3 : ℝ) := by
          ring
        rw [hterm1, hterm2, hterm3, hterm4]
        linarith
      exact lt_of_le_of_lt hle_ratio (mul_lt_mul_of_pos_right hu hu23_pos)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with u a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  -- Extract `u0 > 0` from `hev_u`
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_u
  obtain ⟨u1, hu1_pos, hu1⟩ := hev_u
  refine ⟨u1 / 2, half_pos hu1_pos, ?_⟩
  intro u hu0 hu_le
  have hmem := hu1 (show dist u 0 < u1 by rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; linarith)
    (Set.mem_Ioi.mpr hu0)
  obtain ⟨hu_exp, hu_le1, hr0_ge1, hr0_C44, huT2_c0, huTr1_c0, hE_pos, hE_lt2mu, hLu_le1, herr_lt⟩ := hmem
  set t : ℕ := tOf u
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  set T : ℕ := 2 * t
  have hT_ge2 : 2 ≤ T := by omega
  have hT_ge_log : C1 * Real.log (1 / u) ≤ (T : ℝ) := by
    have := (hT_bounds u hu0 hu_exp).1; exact_mod_cast this
  have hexp_gap_u : Real.exp (-cGap * (T : ℝ)) ≤ u := by
    have h1 : Real.log (1 / u) ≤ cGap * (T : ℝ) := by
      have hlog0 : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu0).mpr hu_le1)
      calc Real.log (1 / u) = 1 * Real.log (1 / u) := (one_mul _).symm
        _ ≤ (cGap * C1) * Real.log (1 / u) := mul_le_mul_of_nonneg_right hC1_gap hlog0
        _ = cGap * (C1 * Real.log (1 / u)) := by ring
        _ ≤ cGap * (T : ℝ) := mul_le_mul_of_nonneg_left hT_ge_log hcGap_pos.le
    have h2 : Real.exp (-cGap * (T : ℝ)) ≤ Real.exp (-Real.log (1 / u)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hu0), one_div, inv_inv] at h2
    exact h2
  have hexp_3k_u : Real.exp (-3 * kappa * (T : ℝ)) ≤ u := by
    have h1 : Real.log (1 / u) ≤ 3 * kappa * (T : ℝ) := by
      have hlog0 : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu0).mpr hu_le1)
      calc Real.log (1 / u) = 1 * Real.log (1 / u) := (one_mul _).symm
        _ ≤ (3 * kappa * C1) * Real.log (1 / u) := mul_le_mul_of_nonneg_right hC1_3k hlog0
        _ = 3 * kappa * (C1 * Real.log (1 / u)) := by ring
        _ ≤ 3 * kappa * (T : ℝ) := mul_le_mul_of_nonneg_left hT_ge_log (by positivity)
    have h2 : Real.exp (-3 * kappa * (T : ℝ)) ≤ Real.exp (-Real.log (1 / u)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hu0), one_div, inv_inv] at h2
    exact h2
  set E : ℝ := mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ)
  set r0 : ℝ := a0 * u ^ (-(1 / 3 : ℝ))
  set r1 : ℝ := b0 * u ^ (-(1 / 3 : ℝ))
  have hr0_le_r1 : r0 ≤ r1 := mul_le_mul_of_nonneg_right hab0.le (Real.rpow_nonneg hu0.le _)
  have hu13_pos : 0 < u ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hu16_pos : 0 < u ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hu23_pos : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu0 _
  -- Define rescaled basis `basis_u i r = u^{1/6} χ_i(u^{1/3} r)`
  let basis : Fin n → (ℝ → ℂ) := fun i r =>
    ((u ^ (1 / 6 : ℝ) : ℝ) : ℂ) * (χ i (u ^ (1 / 3 : ℝ) * r) : ℂ)
  have hbasis_supp : ∀ i r, r ∉ Set.Icc r0 r1 → basis i r = 0 := by
    intro i r hr
    have hnot : u ^ (1 / 3 : ℝ) * r ∉ Set.Icc a0 b0 := by
      intro hmem
      apply hr
      have hinv : u ^ (1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hu0, show (1 / 3 : ℝ) + -(1 / 3 : ℝ) = 0 by ring, Real.rpow_zero]
      constructor
      · dsimp [r0]
        calc a0 * u ^ (-(1 / 3 : ℝ)) ≤ (u ^ (1 / 3 : ℝ) * r) * u ^ (-(1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hmem.1 (Real.rpow_nonneg hu0.le _)
          _ = r * (u ^ (1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ))) := by ring
          _ = r := by rw [hinv, mul_one]
      · dsimp [r1]
        calc r = r * (u ^ (1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ))) := by rw [hinv, mul_one]
          _ = (u ^ (1 / 3 : ℝ) * r) * u ^ (-(1 / 3 : ℝ)) := by ring
          _ ≤ b0 * u ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hmem.2 (Real.rpow_nonneg hu0.le _)
    dsimp only [basis]
    rw [(hχ_reg i).2 _ hnot, Complex.ofReal_zero, mul_zero]
  have hbasis_cd : ∀ i, ContDiff ℝ ∞ (basis i) := fun i =>
    contDiff_const.mul ((hχ_cd i).comp (contDiff_const.mul contDiff_id))
  -- Main spectral count via `lem_4_5 (i)`
  have hcount : (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo 0 E) := by
    refine (lem_4_5 inp hu0 (le_trans hr0_ge1 hr0_le_r1) hE_pos ht_ge1 basis
      (fun i => ⟨(hbasis_cd i).continuous, fun r hr =>
        hbasis_supp i r (fun h => hr ⟨le_trans hr0_ge1 h.1, h.2⟩)⟩)).1 ?_
    intro c hc_ne
    let g : ℝ → ℂ := fun ϱ => ∑ i : Fin n, c i * (χ i ϱ : ℂ)
    let f : ℝ → ℂ := fun r => ∑ i : Fin n, c i * basis i r
    have hf_eq_g : ∀ r : ℝ, f r = ((u ^ (1 / 6 : ℝ) : ℝ) : ℂ) * g (u ^ (1 / 3 : ℝ) * r) := fun r => by
      dsimp [f, g, basis]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    have hf_cd : ContDiff ℝ ∞ f := ContDiff.sum (fun i _ => contDiff_const.mul (hbasis_cd i))
    have hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0 := fun r hr => by
      dsimp [f]; exact Finset.sum_eq_zero (fun i _ => by rw [hbasis_supp i r hr, mul_zero])
    have hf_cs : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
        by_contra hnot; exact hr (hf_supp r hnot))
    set S2 : ℝ := ∑ i : Fin n, ‖c i‖ ^ 2
    have hS2_pos : 0 < S2 := by
      have : ∃ i : Fin n, c i ≠ 0 := by
        by_contra hall; push Not at hall; exact hc_ne (funext hall)
      obtain ⟨i, hi⟩ := this
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ i))
    -- Rescaling identities for `f` vs `g`
    have hf_norm_sq : ∫ r : ℝ, ‖f r‖ ^ 2 = S2 := by
      have h1 : ∀ r : ℝ, ‖f r‖ ^ 2 = u ^ (1 / 3 : ℝ) * ‖g (u ^ (1 / 3 : ℝ) * r)‖ ^ 2 := fun r => by
        rw [hf_eq_g r, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu16_pos.le, mul_pow,
          ← Real.rpow_natCast (u ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hu0.le]
        norm_num
      simp_rw [h1]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun ϱ => ‖g ϱ‖ ^ 2) (u ^ (1 / 3 : ℝ)),
        smul_eq_mul, abs_of_pos (inv_pos.mpr hu13_pos), ← mul_assoc, mul_inv_cancel₀ hu13_pos.ne', one_mul]
      exact (hχ_rr c).1
    have hf_weight : ∫ r : ℝ, r * ‖f r‖ ^ 2 = u ^ (-(1 / 3 : ℝ)) * ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2 := by
      have h1 : ∀ r : ℝ, r * ‖f r‖ ^ 2 = (u ^ (1 / 3 : ℝ) * r) * ‖g (u ^ (1 / 3 : ℝ) * r)‖ ^ 2 := fun r => by
        rw [hf_eq_g r, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu16_pos.le, mul_pow,
          ← Real.rpow_natCast (u ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hu0.le]
        have : (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 := by norm_num
        rw [this]; ring
      simp_rw [h1]
      rw [Measure.integral_comp_mul_left (fun ϱ => ϱ * ‖g ϱ‖ ^ 2) (u ^ (1 / 3 : ℝ)),
        smul_eq_mul, abs_of_pos (inv_pos.mpr hu13_pos), ← Real.rpow_neg hu0.le]
    have hg_cd : ContDiff ℝ ∞ g := ContDiff.sum (fun i _ => contDiff_const.mul (hχ_cd i))
    have hf_deriv_eq : ∀ r : ℝ, deriv f r =
        ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv g (u ^ (1 / 3 : ℝ) * r) := fun r => by
      have hfun : f = fun x => ((u ^ (1 / 6 : ℝ) : ℝ) : ℂ) * g (u ^ (1 / 3 : ℝ) * x) := funext hf_eq_g
      have hcomp : HasDerivAt (fun x => g (u ^ (1 / 3 : ℝ) * x))
          ((u ^ (1 / 3 : ℝ) : ℝ) • deriv g (u ^ (1 / 3 : ℝ) * r)) r := by
        have h1 := (hg_cd.differentiable (by simp) (u ^ (1 / 3 : ℝ) * r)).hasDerivAt
        have h2 : HasDerivAt (fun x : ℝ => u ^ (1 / 3 : ℝ) * x) (u ^ (1 / 3 : ℝ)) r := by
          simpa using (hasDerivAt_id r).const_mul (u ^ (1 / 3 : ℝ))
        exact h1.scomp r h2
      have htot : HasDerivAt f (((u ^ (1 / 6 : ℝ) : ℝ) : ℂ) *
          ((u ^ (1 / 3 : ℝ) : ℝ) • deriv g (u ^ (1 / 3 : ℝ) * r))) r := by
        rw [hfun]; exact hcomp.const_mul ((u ^ (1 / 6 : ℝ) : ℝ) : ℂ)
      rw [htot.deriv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hu0]
      norm_num
    have hf_deriv_sq : ∫ r : ℝ, ‖deriv f r‖ ^ 2 = u ^ (2 / 3 : ℝ) * ∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2 := by
      have h1 : ∀ r : ℝ, ‖deriv f r‖ ^ 2 = u * ‖deriv g (u ^ (1 / 3 : ℝ) * r)‖ ^ 2 := fun r => by
        rw [hf_deriv_eq r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
          mul_pow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu0.le]
        norm_num
      simp_rw [h1]
      rw [integral_const_mul, Measure.integral_comp_mul_left (fun ϱ => ‖deriv g ϱ‖ ^ 2) (u ^ (1 / 3 : ℝ)),
        smul_eq_mul, abs_of_pos (inv_pos.mpr hu13_pos), ← mul_assoc]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]; norm_num
    have hf_d2_eq : ∀ r : ℝ, iteratedDeriv 2 f r =
        ((u ^ (5 / 6 : ℝ) : ℝ) : ℂ) * iteratedDeriv 2 g (u ^ (1 / 3 : ℝ) * r) := fun r => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfun : deriv f = fun x => ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv g (u ^ (1 / 3 : ℝ) * x) :=
        funext hf_deriv_eq
      have hdg_cd : ContDiff ℝ ∞ (deriv g) := by
        simpa [iteratedDeriv_one] using contDiff_infty_iteratedDeriv hg_cd 1
      have hcomp : HasDerivAt (fun x => deriv g (u ^ (1 / 3 : ℝ) * x))
          ((u ^ (1 / 3 : ℝ) : ℝ) • deriv (deriv g) (u ^ (1 / 3 : ℝ) * r)) r := by
        have h1 := (hdg_cd.differentiable (by simp) (u ^ (1 / 3 : ℝ) * r)).hasDerivAt
        have h2 : HasDerivAt (fun x : ℝ => u ^ (1 / 3 : ℝ) * x) (u ^ (1 / 3 : ℝ)) r := by
          simpa using (hasDerivAt_id r).const_mul (u ^ (1 / 3 : ℝ))
        exact h1.scomp r h2
      have htot : HasDerivAt (deriv f) (((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((u ^ (1 / 3 : ℝ) : ℝ) • deriv (deriv g) (u ^ (1 / 3 : ℝ) * r))) r := by
        rw [hfun]; exact hcomp.const_mul ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      rw [htot.deriv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hu0,
        iteratedDeriv_succ, iteratedDeriv_one]
      norm_num
    have hf_d2_sq : ∫ r : ℝ, ‖iteratedDeriv 2 f r‖ ^ 2 =
        u ^ (4 / 3 : ℝ) * ∫ ϱ : ℝ, ‖iteratedDeriv 2 g ϱ‖ ^ 2 := by
      have h1 : ∀ r : ℝ, ‖iteratedDeriv 2 f r‖ ^ 2 =
          u ^ (5 / 3 : ℝ) * ‖iteratedDeriv 2 g (u ^ (1 / 3 : ℝ) * r)‖ ^ 2 := fun r => by
        rw [hf_d2_eq r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
          mul_pow, ← Real.rpow_natCast (u ^ (5 / 6 : ℝ)) 2, ← Real.rpow_mul hu0.le]
        norm_num
      simp_rw [h1]
      rw [integral_const_mul,
        Measure.integral_comp_mul_left (fun ϱ => ‖iteratedDeriv 2 g ϱ‖ ^ 2) (u ^ (1 / 3 : ℝ)),
        smul_eq_mul, abs_of_pos (inv_pos.mpr hu13_pos), ← mul_assoc]
      congr 1
      rw [← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]; norm_num
    have hg_d1_le : ∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2 ≤ Cd1 * S2 := by
      have h := hfin_cs 1 c
      simp only [iteratedDeriv_one] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (by dsimp [Cd1]; linarith) hS2_pos.le)
    have hg_d2_le : ∫ ϱ : ℝ, ‖iteratedDeriv 2 g ϱ‖ ^ 2 ≤ Cd2 * S2 := by
      have h := hfin_cs 2 c
      exact le_trans h (mul_le_mul_of_nonneg_right (by dsimp [Cd2]; linarith) hS2_pos.le)
    have hf_d2_le : ∫ r : ℝ, ‖iteratedDeriv 2 f r‖ ^ 2 ≤ Cd2 * u ^ (4 / 3 : ℝ) * S2 := by
      rw [hf_d2_sq]
      calc u ^ (4 / 3 : ℝ) * ∫ ϱ : ℝ, ‖iteratedDeriv 2 g ϱ‖ ^ 2
          ≤ u ^ (4 / 3 : ℝ) * (Cd2 * S2) := mul_le_mul_of_nonneg_left hg_d2_le (Real.rpow_nonneg hu0.le _)
        _ = Cd2 * u ^ (4 / 3 : ℝ) * S2 := by ring
    have hg_wt_le : ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2 ≤ b0 * S2 := by
      have hsupp_g : ∀ ϱ, ϱ ∉ Set.Icc a0 b0 → g ϱ = 0 := fun ϱ hϱ => by
        dsimp [g]; exact Finset.sum_eq_zero (fun i _ => by rw [(hχ_reg i).2 ϱ hϱ, Complex.ofReal_zero, mul_zero])
      have hg_cs : HasCompactSupport g :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ϱ hϱ => by
          by_contra hnot; exact hϱ (hsupp_g ϱ hnot))
      have hint1 : Integrable (fun ϱ : ℝ => ϱ * ‖g ϱ‖ ^ 2) volume := by
        have hcont : Continuous (fun ϱ : ℝ => ϱ * ‖g ϱ‖ ^ 2) := continuous_id.mul ((hg_cd.continuous.norm).pow 2)
        have hcs1 : HasCompactSupport (fun ϱ : ℝ => ϱ * ‖g ϱ‖ ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ϱ hϱ => by
            by_contra hnot; exact hϱ (by dsimp only; rw [hsupp_g ϱ hnot, norm_zero, zero_pow two_ne_zero, mul_zero]))
        exact hcont.integrable_of_hasCompactSupport hcs1
      have hint2 : Integrable (fun ϱ : ℝ => b0 * ‖g ϱ‖ ^ 2) volume := by
        have hcont : Continuous (fun ϱ : ℝ => b0 * ‖g ϱ‖ ^ 2) := continuous_const.mul ((hg_cd.continuous.norm).pow 2)
        have hcs2 : HasCompactSupport (fun ϱ : ℝ => b0 * ‖g ϱ‖ ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun ϱ hϱ => by
            by_contra hnot; exact hϱ (by dsimp only; rw [hsupp_g ϱ hnot, norm_zero, zero_pow two_ne_zero, mul_zero]))
        exact hcont.integrable_of_hasCompactSupport hcs2
      calc ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2 ≤ ∫ ϱ : ℝ, b0 * ‖g ϱ‖ ^ 2 := by
            refine integral_mono hint1 hint2 (fun ϱ => ?_)
            by_cases hmem : ϱ ∈ Set.Icc a0 b0
            · exact mul_le_mul_of_nonneg_right hmem.2 (sq_nonneg _)
            · rw [hsupp_g ϱ hmem, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        _ = b0 * S2 := by rw [integral_const_mul, (hχ_rr c).1]
    have hg_wt_nn : 0 ≤ ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2 := by
      refine integral_nonneg (fun ϱ => ?_)
      by_cases hmem : ϱ ∈ Set.Icc a0 b0
      · exact mul_nonneg (le_trans ha0_pos.le hmem.1) (sq_nonneg _)
      · have : g ϱ = 0 := by
          dsimp [g]; exact Finset.sum_eq_zero (fun i _ => by rw [(hχ_reg i).2 ϱ hmem, Complex.ofReal_zero, mul_zero])
        rw [this, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact le_rfl
    -- Helper: expand `Re G_{Tk}(f, f)` for `Tk ∈ {T, T + 1}`
    have hG_expand : ∀ (Tk : ℕ), T ≤ Tk → Tk ≤ T + 1 →
        |(inp.trialForm u Tk f f).re -
          αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2) +
              2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)))| ≤
        Real.exp (-2 * kappa * (T : ℝ)) *
          (C44 * ((u * ((T : ℝ) + 1) ^ 2 + u ^ 2 * ((T : ℝ) + 1) ^ 2 * r1 ^ 2) + u) +
           C_tail * u +
           αZ * (1 / kappa ^ 4 + 5 * ((T : ℝ) + 1) / (4 * kappa ^ 3) + ((T : ℝ) + 1) ^ 2 / (2 * kappa ^ 2)) *
             (Cd2 * u ^ (4 / 3 : ℝ)) +
           (2 * M0 * ((T : ℝ) + 1) * b0 * u ^ (2 / 3 : ℝ)) *
             (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))) *
          S2 := by
      intro Tk hTk_lo hTk_hi
      have hTk_ge2 : 2 ≤ Tk := le_trans hT_ge2 hTk_lo
      have hTk_r_ge2 : (2 : ℝ) ≤ (Tk : ℝ) := by exact_mod_cast hTk_ge2
      have hTk_le : (Tk : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hTk_hi
      have hT_le_Tk : (T : ℝ) ≤ (Tk : ℝ) := by exact_mod_cast hTk_lo
      have hexp_Tk_le : Real.exp (-2 * kappa * (Tk : ℝ)) ≤ Real.exp (-2 * kappa * (T : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hT_le_Tk])
      have hexp_5k : Real.exp (-5 * kappa * (Tk : ℝ)) ≤ u * Real.exp (-2 * kappa * (T : ℝ)) := by
        calc Real.exp (-5 * kappa * (Tk : ℝ))
            ≤ Real.exp (-5 * kappa * (T : ℝ)) := Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hT_le_Tk])
          _ = Real.exp (-3 * kappa * (T : ℝ)) * Real.exp (-2 * kappa * (T : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ u * Real.exp (-2 * kappa * (T : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp_3k_u (Real.exp_pos _).le
      -- (1) Apply `lem_4_4`
      have h44_Tk := h44 Tk u r0 r1 f f hTk_ge2 hu0
        (le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hTk_hi : (Tk : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ)) hC44_pos.le) hr0_C44)
        hr0_le_r1
        (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Tk)
          (by exact_mod_cast hTk_hi : (Tk : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ)) 2) hu0.le) huT2_c0)
        (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hTk_hi : (Tk : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ)) hu0.le) (by dsimp [r1]; positivity)) huTr1_c0)
        hf_cd.continuous hf_supp hf_cd.continuous hf_supp
      rw [hf_norm_sq, mul_assoc _ (Real.sqrt S2) (Real.sqrt S2), Real.mul_self_sqrt hS2_pos.le] at h44_Tk
      have h44_re : |(inp.trialForm u Tk f f).re -
          ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re)| ≤
          Real.exp (-2 * kappa * (T : ℝ)) *
            (C44 * ((u * ((T : ℝ) + 1) ^ 2 + u ^ 2 * ((T : ℝ) + 1) ^ 2 * r1 ^ 2) + u)) * S2 := by
        have hre_le : |(inp.trialForm u Tk f f - (inp.opAT Tk f f - ((u * M0 * (Tk : ℝ) : ℝ) : ℂ) * inp.opATWeight Tk f f)).re| ≤
            ‖inp.trialForm u Tk f f - (inp.opAT Tk f f - ((u * M0 * (Tk : ℝ) : ℝ) : ℂ) * inp.opATWeight Tk f f)‖ :=
          Complex.abs_re_le_norm _
        have hre_eq : (inp.trialForm u Tk f f - (inp.opAT Tk f f - ((u * M0 * (Tk : ℝ) : ℝ) : ℂ) * inp.opATWeight Tk f f)).re =
            (inp.trialForm u Tk f f).re - ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re) := by
          simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [← hre_eq]
        refine le_trans (le_trans hre_le h44_Tk) ?_
        have hTk2 : (Tk : ℝ) ^ 2 ≤ ((T : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Tk) hTk_le 2
        have hbr : (u * (Tk : ℝ) ^ 2 + u ^ 2 * (Tk : ℝ) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (Tk : ℝ)) +
            Real.exp (-5 * kappa * (Tk : ℝ)) ≤
            Real.exp (-2 * kappa * (T : ℝ)) * ((u * ((T : ℝ) + 1) ^ 2 + u ^ 2 * ((T : ℝ) + 1) ^ 2 * r1 ^ 2) + u) := by
          have h1 : (u * (Tk : ℝ) ^ 2 + u ^ 2 * (Tk : ℝ) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (Tk : ℝ)) ≤
              (u * ((T : ℝ) + 1) ^ 2 + u ^ 2 * ((T : ℝ) + 1) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (T : ℝ)) :=
            mul_le_mul (by
              have ha := mul_le_mul_of_nonneg_left hTk2 hu0.le
              have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTk2 (sq_nonneg u)) (sq_nonneg r1)
              linarith only [ha, hb]) hexp_Tk_le (Real.exp_pos _).le (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hC44_pos.le) hS2_pos.le
        linarith
      -- (2) Expand `(inp.opAT Tk f f).re`
      have hAT_err : |(inp.opAT Tk f f).re -
          αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2)))| ≤
          Real.exp (-2 * kappa * (T : ℝ)) *
            (C_tail * u + αZ * (1 / kappa ^ 4 + 5 * ((T : ℝ) + 1) / (4 * kappa ^ 3) +
              ((T : ℝ) + 1) ^ 2 / (2 * kappa ^ 2)) * (Cd2 * u ^ (4 / 3 : ℝ))) * S2 := by
        rw [opAT_re_eq inp hTk_ge2 hf_cd hf_cs]
        have hpl0 := plancherel_norm_sq hf_cd hf_cs
        have hpl1 := plancherel_deriv_sq hf_cd hf_cs
        have hpl2 := plancherel_iteratedDeriv_two_sq hf_cd hf_cs
        have hint0 := integrable_pHat_norm_sq hf_cd hf_cs
        have hmain_int : (1 / (2 * Real.pi)) *
            (∫ p : ℝ, (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)) * ‖pHat f p‖ ^ 2) =
            αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2))) := by
          have heq : (fun p : ℝ => (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)) * ‖pHat f p‖ ^ 2) =
              fun p : ℝ => (αZ * Real.exp (-2 * kappa * (Tk : ℝ))) *
                (‖pHat f p‖ ^ 2 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * (p ^ 2 * ‖pHat f p‖ ^ 2)) := by
            ext p; ring
          rw [heq, integral_const_mul, integral_sub hint0 (hpl1.1.const_mul _), integral_const_mul]
          rw [show (1 / (2 * Real.pi)) * (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * _) =
              αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
                ((1 / (2 * Real.pi)) * (∫ p : ℝ, ‖pHat f p‖ ^ 2) -
                  (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * ((1 / (2 * Real.pi)) * (∫ p : ℝ, p ^ 2 * ‖pHat f p‖ ^ 2))) by ring]
          rw [hpl0, hf_norm_sq, hpl1.2, hf_deriv_sq]; ring
        rw [← hmain_int, ← mul_sub]
        have hint_aHat : Integrable (fun p : ℝ => inp.aHat (Tk : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2) volume := by
          refine (hint0.const_mul ((C_hat * Real.exp (-kappa * (Tk : ℝ))) ^ 2)).mono'
            (((aHat_continuous inp hTk_r_ge2).pow 2).measurable.aestronglyMeasurable.mul
              hint0.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
          have hb := haHat (Tk : ℝ) p hTk_r_ge2
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2.1 2) (sq_nonneg _)
        have hint_poly : Integrable (fun p : ℝ => (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)) * ‖pHat f p‖ ^ 2) volume := by
          have heq : (fun p : ℝ => (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)) * ‖pHat f p‖ ^ 2) =
              fun p : ℝ => (αZ * Real.exp (-2 * kappa * (Tk : ℝ))) * ‖pHat f p‖ ^ 2 -
                (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (1 / kappa ^ 2 + (Tk : ℝ) / kappa)) * (p ^ 2 * ‖pHat f p‖ ^ 2) := by
            ext p; ring
          rw [heq]; exact (hint0.const_mul _).sub (hpl1.1.const_mul _)
        rw [← integral_sub hint_aHat hint_poly, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
        set K4 : ℝ := 1 / kappa ^ 4 + 5 * ((T : ℝ) + 1) / (4 * kappa ^ 3) + ((T : ℝ) + 1) ^ 2 / (2 * kappa ^ 2)
        have hpt_diff : ∀ p : ℝ,
            |inp.aHat (Tk : ℝ) p ^ 2 - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)| ≤
            Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u + αZ * K4 * p ^ 4) := by
          intro p
          have hb := haHat (Tk : ℝ) p hTk_r_ge2
          have hmain_eq : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) =
              αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
                ((kappa ^ 2 / (kappa ^ 2 + p ^ 2)) * Real.exp (-2 * (Tk : ℝ) * (omegaDisp kappa p - kappa))) := by
            dsimp [αZ]
            have hsq : omegaDisp kappa p ^ 2 = kappa ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
            have hexp : Real.exp (-2 * kappa * (Tk : ℝ)) * Real.exp (-2 * (Tk : ℝ) * (omegaDisp kappa p - kappa)) =
                Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) := by rw [← Real.exp_add]; congr 1; ring
            have h1 : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 =
                (inp.aZ / (2 * kappa)) ^ 2 * (kappa ^ 2 / (kappa ^ 2 + p ^ 2)) := by
              rw [div_pow, div_pow, mul_pow, mul_pow, hsq]
              field_simp [hκ_pos.ne', (show kappa ^ 2 + p ^ 2 ≠ 0 by positivity)]
            rw [h1, ← hexp]; ring
          have htail_abs : |inp.aHat (Tk : ℝ) p ^ 2 -
              (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p)| ≤
              Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u) := by
            rw [abs_of_nonneg hb.2.2.1]
            have hexp_gap_Tk : Real.exp (-cGap * (Tk : ℝ)) ≤ u :=
              le_trans (Real.exp_le_exp.mpr (by nlinarith only [hcGap_pos, hT_le_Tk])) hexp_gap_u
            calc _ ≤ C_tail * Real.exp (-cGap * (Tk : ℝ)) * Real.exp (-2 * kappa * (Tk : ℝ)) := hb.2.2.2
              _ ≤ C_tail * u * Real.exp (-2 * kappa * (T : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_gap_Tk hC_tail_pos.le) hexp_Tk_le (Real.exp_pos _).le (by positivity)
              _ = Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u) := by ring
          have hpoly := (omega_disp_poly_approx (Nat.cast_nonneg Tk) p).2
          have hK4_ge : 1 / kappa ^ 4 + 5 * (Tk : ℝ) / (4 * kappa ^ 3) + (Tk : ℝ) ^ 2 / (2 * kappa ^ 2) ≤ K4 := by
            dsimp [K4]
            have hTk2 : (Tk : ℝ) ^ 2 ≤ ((T : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Tk) hTk_le 2
            have h1 : 5 * (Tk : ℝ) / (4 * kappa ^ 3) ≤ 5 * ((T : ℝ) + 1) / (4 * kappa ^ 3) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have h2 : (Tk : ℝ) ^ 2 / (2 * kappa ^ 2) ≤ ((T : ℝ) + 1) ^ 2 / (2 * kappa ^ 2) :=
              div_le_div_of_nonneg_right hTk2 (by positivity)
            linarith
          have hpoly_abs : |(inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) -
              αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)| ≤
              Real.exp (-2 * kappa * (T : ℝ)) * (αZ * K4 * p ^ 4) := by
            rw [hmain_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
            calc αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * _
                ≤ αZ * Real.exp (-2 * kappa * (T : ℝ)) * (K4 * p ^ 4) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_Tk_le hαZ_pos.le)
                    (le_trans hpoly (mul_le_mul_of_nonneg_right hK4_ge (by positivity))) (abs_nonneg _) (by positivity)
              _ = Real.exp (-2 * kappa * (T : ℝ)) * (αZ * K4 * p ^ 4) := by ring
          calc |inp.aHat (Tk : ℝ) p ^ 2 - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
                (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)|
              ≤ |inp.aHat (Tk : ℝ) p ^ 2 - (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p)| +
                |(inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) -
                  αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)| := abs_sub_le _ _ _
            _ ≤ Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u) +
                Real.exp (-2 * kappa * (T : ℝ)) * (αZ * K4 * p ^ 4) := add_le_add htail_abs hpoly_abs
            _ = Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u + αZ * K4 * p ^ 4) := by ring
        have hdom_int : Integrable (fun p : ℝ =>
            Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u * ‖pHat f p‖ ^ 2 +
              αZ * K4 * (p ^ 4 * ‖pHat f p‖ ^ 2))) volume :=
          ((hint0.const_mul _).add (hpl2.1.const_mul _)).const_mul _
        have hint_le : |∫ p : ℝ, (inp.aHat (Tk : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 -
            (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (1 - (1 / kappa ^ 2 + (Tk : ℝ) / kappa) * p ^ 2)) * ‖pHat f p‖ ^ 2)| ≤
            ∫ p : ℝ, Real.exp (-2 * kappa * (T : ℝ)) *
              (C_tail * u * ‖pHat f p‖ ^ 2 + αZ * K4 * (p ^ 4 * ‖pHat f p‖ ^ 2)) := by
          refine le_trans (abs_integral_le_integral_abs) ?_
          refine integral_mono (hint_aHat.sub hint_poly).abs hdom_int (fun p => ?_)
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖pHat f p‖)]
          calc _ ≤ (Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u + αZ * K4 * p ^ 4)) * ‖pHat f p‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hpt_diff p) (sq_nonneg _)
            _ = Real.exp (-2 * kappa * (T : ℝ)) *
                (C_tail * u * ‖pHat f p‖ ^ 2 + αZ * K4 * (p ^ 4 * ‖pHat f p‖ ^ 2)) := by ring
        calc (1 / (2 * Real.pi)) * |∫ p : ℝ, _|
            ≤ (1 / (2 * Real.pi)) * ∫ p : ℝ, Real.exp (-2 * kappa * (T : ℝ)) *
                (C_tail * u * ‖pHat f p‖ ^ 2 + αZ * K4 * (p ^ 4 * ‖pHat f p‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = Real.exp (-2 * kappa * (T : ℝ)) *
                (C_tail * u * ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat f p‖ ^ 2) +
                 αZ * K4 * ((1 / (2 * Real.pi)) * ∫ p : ℝ, p ^ 4 * ‖pHat f p‖ ^ 2)) := by
              rw [integral_const_mul, integral_add (hint0.const_mul _) (hpl2.1.const_mul _),
                integral_const_mul, integral_const_mul]; ring
          _ = Real.exp (-2 * kappa * (T : ℝ)) *
                (C_tail * u * S2 + αZ * K4 * (∫ r : ℝ, ‖iteratedDeriv 2 f r‖ ^ 2)) := by
              rw [hpl0, hf_norm_sq, hpl2.2]
          _ ≤ Real.exp (-2 * kappa * (T : ℝ)) *
                (C_tail * u + αZ * K4 * (Cd2 * u ^ (4 / 3 : ℝ))) * S2 := by
              have h1 := mul_le_mul_of_nonneg_left hf_d2_le (by positivity : 0 ≤ αZ * K4)
              have h2 := mul_le_mul_of_nonneg_left (show C_tail * u * S2 + αZ * K4 * (∫ r : ℝ, ‖iteratedDeriv 2 f r‖ ^ 2) ≤
                (C_tail * u + αZ * K4 * (Cd2 * u ^ (4 / 3 : ℝ))) * S2 by linarith) (Real.exp_pos (-2 * kappa * (T : ℝ))).le
              linarith
      -- (3) Expand `u * M0 * Tk * (inp.opATWeight Tk f f).re`
      have hWT_err : |u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re -
          αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (u ^ (2 / 3 : ℝ) * (2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)))| ≤
          Real.exp (-2 * kappa * (T : ℝ)) *
            ((2 * M0 * ((T : ℝ) + 1) * b0 * u ^ (2 / 3 : ℝ)) *
              (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))) *
            S2 := by
        rw [opATWeight_re_eq inp hTk_ge2 hf_cd hf_cs]
        let rf : ℝ → ℂ := fun r => (r : ℂ) * f r
        have hrf_cd : ContDiff ℝ ∞ rf := Complex.ofRealCLM.contDiff.mul hf_cd
        have hrf_cs : HasCompactSupport rf := hf_cs.mul_left
        have hrf_norm : ∫ r : ℝ, ‖rf r‖ ^ 2 ≤ r1 ^ 2 * S2 := by
          have hint1 : Integrable (fun r : ℝ => ‖rf r‖ ^ 2) volume := by
            have hcont : Continuous (fun r : ℝ => ‖rf r‖ ^ 2) := (hrf_cd.continuous.norm).pow 2
            have hcs1 : HasCompactSupport (fun r : ℝ => ‖rf r‖ ^ 2) :=
              HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
                by_contra hnot; exact hr (by dsimp only [rf]; rw [hf_supp r hnot, mul_zero, norm_zero, zero_pow two_ne_zero]))
            exact hcont.integrable_of_hasCompactSupport hcs1
          have hint2 : Integrable (fun r : ℝ => r1 ^ 2 * ‖f r‖ ^ 2) volume := by
            have hcont : Continuous (fun r : ℝ => r1 ^ 2 * ‖f r‖ ^ 2) :=
              continuous_const.mul ((hf_cd.continuous.norm).pow 2)
            have hcs2 : HasCompactSupport (fun r : ℝ => r1 ^ 2 * ‖f r‖ ^ 2) :=
              HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
                by_contra hnot; exact hr (by dsimp only; rw [hf_supp r hnot, norm_zero, zero_pow two_ne_zero, mul_zero]))
            exact hcont.integrable_of_hasCompactSupport hcs2
          calc ∫ r : ℝ, ‖rf r‖ ^ 2 ≤ ∫ r : ℝ, r1 ^ 2 * ‖f r‖ ^ 2 := by
                refine integral_mono hint1 hint2 (fun r => ?_)
                by_cases hmem : r ∈ Set.Icc r0 r1
                · dsimp [rf]
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hmem.1, hr0_ge1]), mul_pow]
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hmem.1, hr0_ge1]) hmem.2 2) (sq_nonneg _)
                · dsimp [rf]; rw [hf_supp r hmem, mul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
            _ = r1 ^ 2 * S2 := by rw [integral_const_mul, hf_norm_sq]
        have hpl_rf := plancherel_norm_sq hrf_cd hrf_cs
        have hpl_w := plancherel_weight_re hf_cd hf_cs
        have hmain_w : αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (u ^ (2 / 3 : ℝ) * (2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2))) =
            u * M0 * (Tk : ℝ) * ((1 / (2 * Real.pi)) *
              ∫ p : ℝ, (αZ * Real.exp (-2 * kappa * (Tk : ℝ))) *
                (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)) := by
          rw [integral_const_mul, show u * M0 * (Tk : ℝ) * ((1 / (2 * Real.pi)) *
              (αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * _)) =
              u * M0 * (Tk : ℝ) * (αZ * Real.exp (-2 * kappa * (Tk : ℝ))) *
                ((1 / (2 * Real.pi)) * ∫ p : ℝ, 2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re) by ring,
            hpl_w, hf_weight]
          have hpow : u * u ^ (-(1 / 3 : ℝ)) = u ^ (2 / 3 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one u]
            rw [← Real.rpow_add hu0]; norm_num
          calc αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (u ^ (2 / 3 : ℝ) * (2 * M0 * (Tk : ℝ) * ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2))
              = αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * ((u * u ^ (-(1 / 3 : ℝ))) * (2 * M0 * (Tk : ℝ) * ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)) := by rw [hpow]
            _ = u * M0 * (Tk : ℝ) * (αZ * Real.exp (-2 * kappa * (Tk : ℝ))) * (2 * (u ^ (-(1 / 3 : ℝ)) * ∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)) := by ring
        rw [hmain_w, ← mul_sub, ← mul_sub]
        have hint_rf0 := integrable_pHat_norm_sq hrf_cd hrf_cs
        have hint_f0 := integrable_pHat_norm_sq hf_cd hf_cs
        have hpl2 := plancherel_iteratedDeriv_two_sq hf_cd hf_cs
        have hcont_rf : Continuous (pHat rf) := by
          have : pHat rf = fun p => 𝓕 (hrf_cs.toSchwartzMap hrf_cd) (p / (2 * Real.pi)) :=
            funext (fun p => pHat_eq_fourier rf p)
          rw [this]; exact (𝓕 (hrf_cs.toSchwartzMap hrf_cd)).continuous.comp (by fun_prop)
        have hcont_f : Continuous (pHat f) := by
          have : pHat f = fun p => 𝓕 (hf_cs.toSchwartzMap hf_cd) (p / (2 * Real.pi)) :=
            funext (fun p => pHat_eq_fourier f p)
          rw [this]; exact (𝓕 (hf_cs.toSchwartzMap hf_cd)).continuous.comp (by fun_prop)
        set D_fn : ℝ → ℝ := fun p => inp.aHat (Tk : ℝ) p ^ 2 - αZ * Real.exp (-2 * kappa * (Tk : ℝ))
        have hD_bnd : ∀ p : ℝ, |D_fn p| ≤ Real.exp (-2 * kappa * (T : ℝ)) *
            (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * p ^ 2) := by
          intro p
          have hb := haHat (Tk : ℝ) p hTk_r_ge2
          have hmain_eq : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) =
              αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
                ((kappa ^ 2 / (kappa ^ 2 + p ^ 2)) * Real.exp (-2 * (Tk : ℝ) * (omegaDisp kappa p - kappa))) := by
            dsimp [αZ]
            have hsq : omegaDisp kappa p ^ 2 = kappa ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
            have hexp : Real.exp (-2 * kappa * (Tk : ℝ)) * Real.exp (-2 * (Tk : ℝ) * (omegaDisp kappa p - kappa)) =
                Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) := by rw [← Real.exp_add]; congr 1; ring
            have h1 : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 =
                (inp.aZ / (2 * kappa)) ^ 2 * (kappa ^ 2 / (kappa ^ 2 + p ^ 2)) := by
              rw [div_pow, div_pow, mul_pow, mul_pow, hsq]
              field_simp [hκ_pos.ne', (show kappa ^ 2 + p ^ 2 ≠ 0 by positivity)]
            rw [h1, ← hexp]; ring
          have htail_abs : |inp.aHat (Tk : ℝ) p ^ 2 -
              (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p)| ≤
              Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u) := by
            rw [abs_of_nonneg hb.2.2.1]
            have hexp_gap_Tk : Real.exp (-cGap * (Tk : ℝ)) ≤ u :=
              le_trans (Real.exp_le_exp.mpr (by nlinarith only [hcGap_pos, hT_le_Tk])) hexp_gap_u
            calc _ ≤ C_tail * Real.exp (-cGap * (Tk : ℝ)) * Real.exp (-2 * kappa * (Tk : ℝ)) := hb.2.2.2
              _ ≤ C_tail * u * Real.exp (-2 * kappa * (T : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_gap_Tk hC_tail_pos.le) hexp_Tk_le (Real.exp_pos _).le (by positivity)
              _ = Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u) := by ring
          have h1m := (omega_disp_poly_approx (Nat.cast_nonneg Tk) p).1
          have hmain_abs : |(inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) -
              αZ * Real.exp (-2 * kappa * (Tk : ℝ))| ≤
              Real.exp (-2 * kappa * (T : ℝ)) * (αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * p ^ 2) := by
            set fac : ℝ := (kappa ^ 2 / (kappa ^ 2 + p ^ 2)) * Real.exp (-2 * (Tk : ℝ) * (omegaDisp kappa p - kappa))
            rw [hmain_eq, show αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * fac - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) =
                -(αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (1 - fac)) by ring,
              abs_neg, abs_mul, abs_of_pos (by positivity)]
            have hK2 : 1 / kappa ^ 2 + (Tk : ℝ) / kappa ≤ 1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa := by
              have : (Tk : ℝ) / kappa ≤ ((T : ℝ) + 1) / kappa := div_le_div_of_nonneg_right hTk_le hκ_pos.le
              linarith
            calc αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * |1 - fac|
                ≤ αZ * Real.exp (-2 * kappa * (T : ℝ)) * ((1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * p ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hexp_Tk_le hαZ_pos.le)
                    (le_trans h1m (mul_le_mul_of_nonneg_right hK2 (sq_nonneg p))) (abs_nonneg _) (by positivity)
              _ = Real.exp (-2 * kappa * (T : ℝ)) * (αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * p ^ 2) := by ring
          dsimp [D_fn]
          calc _ ≤ |inp.aHat (Tk : ℝ) p ^ 2 - (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p)| +
                |(inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * (Tk : ℝ) * omegaDisp kappa p) -
                  αZ * Real.exp (-2 * kappa * (Tk : ℝ))| := abs_sub_le _ _ _
            _ ≤ Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u) +
                Real.exp (-2 * kappa * (T : ℝ)) * (αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * p ^ 2) :=
              add_le_add htail_abs hmain_abs
            _ = Real.exp (-2 * kappa * (T : ℝ)) *
                (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * p ^ 2) := by ring
        have hint_prod : Integrable (fun p : ℝ => 2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re) volume := by
          refine (hint_rf0.add hint_f0).mono'
            (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
          have h1 : |(starRingEnd ℂ (pHat rf p) * pHat f p).re| ≤ ‖pHat rf p‖ * ‖pHat f p‖ := by
            calc |(starRingEnd ℂ (pHat rf p) * pHat f p).re| ≤ ‖starRingEnd ℂ (pHat rf p) * pHat f p‖ := Complex.abs_re_le_norm _
              _ = ‖pHat rf p‖ * ‖pHat f p‖ := by rw [norm_mul, Complex.norm_conj]
          dsimp only [Pi.add_apply]
          nlinarith only [h1, sq_nonneg (‖pHat rf p‖ - ‖pHat f p‖)]
        have hint_aHat_w : Integrable (fun p : ℝ => inp.aHat (Tk : ℝ) p ^ 2 *
            (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)) volume := by
          refine (hint_prod.norm.const_mul ((C_hat * Real.exp (-kappa * (Tk : ℝ))) ^ 2)).mono'
            (((aHat_continuous inp hTk_r_ge2).pow 2).measurable.aestronglyMeasurable.mul
              hint_prod.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
          have hb := haHat (Tk : ℝ) p hTk_r_ge2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2.1 2) (abs_nonneg _)
        rw [← integral_sub hint_aHat_w (hint_prod.const_mul _)]
        have hD_sq_int : Integrable (fun p : ℝ => (D_fn p * ‖pHat f p‖) ^ 2) volume := by
          set A0 : ℝ := Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u)
          set A2 : ℝ := Real.exp (-2 * kappa * (T : ℝ)) * (αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa))
          refine ((hint_f0.const_mul (2 * A0 ^ 2)).add (hpl2.1.const_mul (2 * A2 ^ 2))).mono'
            (((((aHat_continuous inp hTk_r_ge2).pow 2).sub continuous_const).mul hcont_f.norm).pow 2).aestronglyMeasurable
            (ae_of_all _ fun p => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          have h1 : D_fn p ^ 2 ≤ (A0 + A2 * p ^ 2) ^ 2 := by
            rw [← sq_abs (D_fn p)]
            exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp [A0, A2]; linarith [hD_bnd p]) 2
          have h2 : (A0 + A2 * p ^ 2) ^ 2 ≤ 2 * A0 ^ 2 + 2 * A2 ^ 2 * p ^ 4 := by
            nlinarith only [sq_nonneg (A0 - A2 * p ^ 2)]
          calc D_fn p ^ 2 * ‖pHat f p‖ ^ 2 ≤ (2 * A0 ^ 2 + 2 * A2 ^ 2 * p ^ 4) * ‖pHat f p‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (le_trans h1 h2) (sq_nonneg _)
            _ = 2 * A0 ^ 2 * ‖pHat f p‖ ^ 2 + 2 * A2 ^ 2 * (p ^ 4 * ‖pHat f p‖ ^ 2) := by ring
        have hcs_uv_int : Integrable (fun p : ℝ => |‖pHat rf p‖ * (D_fn p * ‖pHat f p‖)|) volume := by
          refine ((hint_rf0.add hD_sq_int).const_mul (1 / 2 : ℝ)).mono'
            ((hcont_rf.norm.mul ((((aHat_continuous inp hTk_r_ge2).pow 2).sub continuous_const).mul hcont_f.norm)).abs).aestronglyMeasurable
            (ae_of_all _ fun p => ?_)
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (norm_nonneg _)]
          dsimp only [Pi.add_apply]
          nlinarith only [sq_nonneg (‖pHat rf p‖ - |D_fn p * ‖pHat f p‖|), sq_abs (D_fn p * ‖pHat f p‖)]
        have hcs := real_cauchy_schwarz_integral hint_rf0 hD_sq_int hcs_uv_int
        have hD_L2 : Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2) ≤
            Real.exp (-2 * kappa * (T : ℝ)) *
              (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) *
              Real.sqrt S2 := by
          set A0 : ℝ := Real.exp (-2 * kappa * (T : ℝ)) * (C_tail * u)
          set A2 : ℝ := Real.exp (-2 * kappa * (T : ℝ)) * (αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa))
          have hint_bound : (1 / (2 * Real.pi)) * ∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2 ≤
              (2 * A0 ^ 2 + 2 * A2 ^ 2 * (Cd2 * u ^ (4 / 3 : ℝ))) * S2 := by
            have h1 : ∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2 ≤
                ∫ p : ℝ, (2 * A0 ^ 2 * ‖pHat f p‖ ^ 2 + 2 * A2 ^ 2 * (p ^ 4 * ‖pHat f p‖ ^ 2)) := by
              refine integral_mono hD_sq_int ((hint_f0.const_mul _).add (hpl2.1.const_mul _)) (fun p => ?_)
              rw [mul_pow]
              have ha : D_fn p ^ 2 ≤ (A0 + A2 * p ^ 2) ^ 2 := by
                rw [← sq_abs (D_fn p)]
                exact pow_le_pow_left₀ (abs_nonneg _) (by dsimp [A0, A2]; linarith [hD_bnd p]) 2
              have hb : (A0 + A2 * p ^ 2) ^ 2 ≤ 2 * A0 ^ 2 + 2 * A2 ^ 2 * p ^ 4 := by
                nlinarith only [sq_nonneg (A0 - A2 * p ^ 2)]
              calc D_fn p ^ 2 * ‖pHat f p‖ ^ 2 ≤ (2 * A0 ^ 2 + 2 * A2 ^ 2 * p ^ 4) * ‖pHat f p‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right (le_trans ha hb) (sq_nonneg _)
                _ = 2 * A0 ^ 2 * ‖pHat f p‖ ^ 2 + 2 * A2 ^ 2 * (p ^ 4 * ‖pHat f p‖ ^ 2) := by ring
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * Real.pi))
            rw [integral_add (hint_f0.const_mul _) (hpl2.1.const_mul _),
              integral_const_mul, integral_const_mul, mul_add,
              show (1 / (2 * Real.pi)) * (2 * A0 ^ 2 * ∫ p : ℝ, ‖pHat f p‖ ^ 2) =
                2 * A0 ^ 2 * ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat f p‖ ^ 2) by ring,
              show (1 / (2 * Real.pi)) * (2 * A2 ^ 2 * ∫ p : ℝ, p ^ 4 * ‖pHat f p‖ ^ 2) =
                2 * A2 ^ 2 * ((1 / (2 * Real.pi)) * ∫ p : ℝ, p ^ 4 * ‖pHat f p‖ ^ 2) by ring,
              plancherel_norm_sq hf_cd hf_cs, hf_norm_sq, hpl2.2] at h2
            linarith only [h2, mul_le_mul_of_nonneg_left hf_d2_le (by positivity : 0 ≤ 2 * A2 ^ 2)]
          have hsq_rhs : (2 * A0 ^ 2 + 2 * A2 ^ 2 * (Cd2 * u ^ (4 / 3 : ℝ))) * S2 ≤
              (Real.sqrt 2 * (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) * Real.sqrt S2) ^ 2 := by
            have h1 : (Real.sqrt 2 * (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) * Real.sqrt S2) ^ 2 =
                2 * (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) ^ 2 * S2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hS2_pos.le]
            have h2 : (A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) ^ 2 = A2 ^ 2 * (Cd2 * u ^ (4 / 3 : ℝ)) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hCd2_pos.le,
                ← Real.rpow_natCast (u ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hu0.le]
              have : (2 / 3 : ℝ) * (2 : ℕ) = 4 / 3 := by norm_num
              rw [this]; ring
            rw [h1]
            have hA0_nn : 0 ≤ A0 := by dsimp [A0]; positivity
            have hA2_nn : 0 ≤ A2 := by dsimp [A2]; positivity
            have h3 : A0 ^ 2 + A2 ^ 2 * (Cd2 * u ^ (4 / 3 : ℝ)) ≤
                (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) ^ 2 := by
              rw [← h2]; nlinarith only [mul_nonneg hA0_nn (by positivity : 0 ≤ A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))]
            nlinarith only [h3, hS2_pos]
          have hrhs_eq : Real.sqrt 2 * (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) * Real.sqrt S2 =
              Real.exp (-2 * kappa * (T : ℝ)) *
                (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) *
                Real.sqrt S2 := by dsimp [A0, A2]; ring
          calc Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2)
              ≤ Real.sqrt ((Real.sqrt 2 * (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) * Real.sqrt S2) ^ 2) :=
                Real.sqrt_le_sqrt (le_trans hint_bound hsq_rhs)
            _ = Real.sqrt 2 * (A0 + A2 * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)) * Real.sqrt S2 :=
                Real.sqrt_sq (by dsimp [A0, A2]; positivity)
            _ = _ := hrhs_eq
        have hint_abs_le : (1 / (2 * Real.pi)) *
            |∫ p : ℝ, (inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re) -
              αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re))| ≤
            2 * (r1 * Real.sqrt S2) *
              (Real.exp (-2 * kappa * (T : ℝ)) *
                (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) *
                Real.sqrt S2) := by
          have hstep1 : |∫ p : ℝ, (inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re) -
              αZ * Real.exp (-2 * kappa * (Tk : ℝ)) * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re))| ≤
              2 * ∫ p : ℝ, |‖pHat rf p‖ * (D_fn p * ‖pHat f p‖)| := by
            rw [← integral_const_mul]
            refine le_trans abs_integral_le_integral_abs ?_
            refine integral_mono (hint_aHat_w.sub (hint_prod.const_mul _)).abs (hcs_uv_int.const_mul 2) (fun p => ?_)
            have h2a : |(2 : ℝ)| = 2 := abs_of_pos two_pos
            rw [← sub_mul, abs_mul, abs_mul (2 : ℝ), h2a,
              abs_mul ‖pHat rf p‖, abs_of_nonneg (norm_nonneg (pHat rf p)),
              abs_mul (D_fn p), abs_of_nonneg (norm_nonneg (pHat f p))]
            have hre : |(starRingEnd ℂ (pHat rf p) * pHat f p).re| ≤ ‖pHat rf p‖ * ‖pHat f p‖ := by
              calc _ ≤ ‖starRingEnd ℂ (pHat rf p) * pHat f p‖ := Complex.abs_re_le_norm _
                _ = ‖pHat rf p‖ * ‖pHat f p‖ := by rw [norm_mul, Complex.norm_conj]
            calc |D_fn p| * (2 * |(starRingEnd ℂ (pHat rf p) * pHat f p).re|)
                ≤ |D_fn p| * (2 * (‖pHat rf p‖ * ‖pHat f p‖)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre two_pos.le) (abs_nonneg _)
              _ = 2 * (‖pHat rf p‖ * (|D_fn p| * ‖pHat f p‖)) := by ring
          have hrf_sqrt : Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat rf p‖ ^ 2) ≤ r1 * Real.sqrt S2 := by
            rw [hpl_rf]
            calc Real.sqrt (∫ r : ℝ, ‖rf r‖ ^ 2) ≤ Real.sqrt (r1 ^ 2 * S2) := Real.sqrt_le_sqrt hrf_norm
              _ = r1 * Real.sqrt S2 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by dsimp [r1]; positivity)]
          have h2pi_sqrt : (1 / (2 * Real.pi)) * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
              Real.sqrt (∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2)) =
              Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
              Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            have hsq : Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (1 / (2 * Real.pi)) = 1 / (2 * Real.pi) :=
              Real.mul_self_sqrt (by positivity)
            calc (1 / (2 * Real.pi)) * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
                  Real.sqrt (∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2))
                = (Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (1 / (2 * Real.pi))) *
                  (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
                   Real.sqrt (∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2)) := by rw [hsq]
              _ = _ := by ring
          calc (1 / (2 * Real.pi)) * |∫ p : ℝ, _|
              ≤ (1 / (2 * Real.pi)) * (2 * ∫ p : ℝ, |‖pHat rf p‖ * (D_fn p * ‖pHat f p‖)|) :=
                mul_le_mul_of_nonneg_left hstep1 (by positivity)
            _ ≤ (1 / (2 * Real.pi)) * (2 * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
                  Real.sqrt (∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs two_pos.le) (by positivity)
            _ = 2 * ((1 / (2 * Real.pi)) * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
                  Real.sqrt (∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2))) := by ring
            _ = 2 * (Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
                  Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, (D_fn p * ‖pHat f p‖) ^ 2)) := by rw [h2pi_sqrt]
            _ ≤ 2 * ((r1 * Real.sqrt S2) *
                  (Real.exp (-2 * kappa * (T : ℝ)) *
                    (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) *
                    Real.sqrt S2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hrf_sqrt hD_L2 (Real.sqrt_nonneg _) (by dsimp [r1]; positivity)) two_pos.le
            _ = 2 * (r1 * Real.sqrt S2) *
                  (Real.exp (-2 * kappa * (T : ℝ)) *
                    (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) *
                    Real.sqrt S2) := by ring
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u * M0 * (Tk : ℝ)),
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
        have hpow_ur1 : u * r1 = b0 * u ^ (2 / 3 : ℝ) := by
          dsimp [r1]
          have : u * u ^ (-(1 / 3 : ℝ)) = u ^ (2 / 3 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one u]
            rw [← Real.rpow_add hu0]; norm_num
          calc u * (b0 * u ^ (-(1 / 3 : ℝ))) = b0 * (u * u ^ (-(1 / 3 : ℝ))) := by ring
            _ = b0 * u ^ (2 / 3 : ℝ) := by rw [this]
        have hS2_sq : Real.sqrt S2 * Real.sqrt S2 = S2 := Real.mul_self_sqrt hS2_pos.le
        calc u * M0 * (Tk : ℝ) * ((1 / (2 * Real.pi)) * |∫ p : ℝ, _|)
            ≤ u * M0 * ((T : ℝ) + 1) * (2 * (r1 * Real.sqrt S2) *
                (Real.exp (-2 * kappa * (T : ℝ)) *
                  (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) *
                  Real.sqrt S2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hTk_le (by positivity)) hint_abs_le (by positivity) (by positivity)
          _ = Real.exp (-2 * kappa * (T : ℝ)) *
                ((2 * M0 * ((T : ℝ) + 1) * (u * r1)) *
                  (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))) *
                (Real.sqrt S2 * Real.sqrt S2) := by ring
          _ = Real.exp (-2 * kappa * (T : ℝ)) *
                ((2 * M0 * ((T : ℝ) + 1) * b0 * u ^ (2 / 3 : ℝ)) *
                  (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))) *
                S2 := by rw [hpow_ur1, hS2_sq]; ring
      -- Combine (1), (2), (3) by triangle inequality
      have hsub_id : (inp.trialForm u Tk f f).re -
          αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2) +
              2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2))) =
          ((inp.trialForm u Tk f f).re - ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re)) +
          ((inp.opAT Tk f f).re - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2)))) -
          (u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (u ^ (2 / 3 : ℝ) * (2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)))) := by ring
      rw [hsub_id]
      have htri :
          |((inp.trialForm u Tk f f).re - ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re)) +
            ((inp.opAT Tk f f).re - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2)))) -
            (u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
              (u ^ (2 / 3 : ℝ) * (2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2))))| ≤
          |(inp.trialForm u Tk f f).re - ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re)| +
          |(inp.opAT Tk f f).re - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (S2 - u ^ (2 / 3 : ℝ) * (((Tk : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2)))| +
          |u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re - αZ * Real.exp (-2 * kappa * (Tk : ℝ)) *
            (u ^ (2 / 3 : ℝ) * (2 * M0 * (Tk : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)))| :=
        le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, h44_re, hAT_err, hWT_err]
    -- Apply `hG_expand` at `T` and `T + 1`, multiply the `T` term by `e^{-E} = e^{-2κ} * e^{-(λ_n + ε) u^{2/3}}`!
    have hGT := hG_expand T le_rfl (Nat.le_succ T)
    have hGT1 := hG_expand (T + 1) (Nat.le_succ T) le_rfl
    set xE : ℝ := (airyLevel n + ε) * u ^ (2 / 3 : ℝ)
    have hxE_abs : |xE| ≤ L * u ^ (2 / 3 : ℝ) := by
      dsimp [xE, L]; rw [abs_mul, abs_of_pos hu23_pos]
      exact mul_le_mul_of_nonneg_right (by linarith) hu23_pos.le
    have hxE_le1 : |xE| ≤ 1 := le_trans hxE_abs hLu_le1
    have hexp_E_eq : Real.exp (-E) = Real.exp (-2 * kappa) * Real.exp (-xE) := by
      dsimp [E, xE]; unfold mu; rw [← Real.exp_add]; congr 1; ring
    have hexp_xE_le : Real.exp (-xE) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hxE_le1).1])
    have hexp_xE_taylor : |Real.exp (-xE) - (1 - xE)| ≤ L ^ 2 * u ^ (4 / 3 : ℝ) := by
      have h1 : |Real.exp (-xE) - (1 - xE)| ≤ xE ^ 2 := by
        have hpos_x : ∀ y : ℝ, |y| ≤ 1 → |Real.exp y - (1 + y)| ≤ y ^ 2 := fun y hy => by
          have hlo : 0 ≤ Real.exp y - (1 + y) := by linarith [Real.add_one_le_exp y]
          rw [abs_of_nonneg hlo]
          -- The linear approximation underestimates the exponential.
          -- On the unit interval in absolute value, the Taylor remainder
          -- is bounded by the square of the argument.
          by_cases hy0 : 0 ≤ y
          · -- The second-order estimate bounds the remainder by 3y²/4.
            have hb := Real.exp_bound (x := y) (n := 2) hy (by norm_num)
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
              Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at hb
            have hnum : (|y| ^ 2 * ((2 : ℕ).succ / ((Nat.factorial 2 : ℝ) * (2 : ℕ)))) = (3 / 4 : ℝ) * y ^ 2 := by
              rw [sq_abs]; norm_num; ring
            rw [hnum] at hb
            linarith [(abs_le.mp hb).2]
          · have hb := Real.exp_bound (x := y) (n := 2) hy (by norm_num)
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
              Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at hb
            have hnum : (|y| ^ 2 * ((2 : ℕ).succ / ((Nat.factorial 2 : ℝ) * (2 : ℕ)))) = (3 / 4 : ℝ) * y ^ 2 := by
              rw [sq_abs]; norm_num; ring
            rw [hnum] at hb
            linarith [(abs_le.mp hb).2]
        simpa [sub_eq_add_neg, neg_sq] using hpos_x (-xE) (by simpa using hxE_le1)
      have hsq : xE ^ 2 ≤ L ^ 2 * u ^ (4 / 3 : ℝ) := by
        rw [← sq_abs xE]
        calc |xE| ^ 2 ≤ (L * u ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxE_abs 2
          _ = L ^ 2 * u ^ (4 / 3 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast (u ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hu0.le]; norm_num
      exact le_trans h1 hsq
    -- Now combine the main terms and errors, factoring out `Real.exp (-2 * kappa * (T + 1))`!
    set E_T : ℝ := Real.exp (-2 * kappa * ((T : ℝ) + 1))
    have hE_T_pos : 0 < E_T := Real.exp_pos _
    have hE_T_eq : Real.exp (-2 * kappa * (T : ℝ)) = K_exp * E_T := by
      dsimp [K_exp, E_T]; rw [← Real.exp_add]; congr 1; ring
    have hE_T_mul : Real.exp (-2 * kappa) * Real.exp (-2 * kappa * (T : ℝ)) = E_T := by
      dsimp [E_T]; rw [← Real.exp_add]; congr 1; ring
    set Q_g : ℝ := (1 / kappa) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2) + 2 * M0 * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)
    have hQ_g_le : Q_g ≤ (airyLevel n + ε / 2) * S2 := (hχ_rr c).2
    set B_T : ℝ := ((T : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2) +
      2 * M0 * (T : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2)
    have hB_T_nn : 0 ≤ B_T := by
      have : 0 ≤ ∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
      dsimp [B_T]; positivity
    have hB_T_le : B_T ≤ (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0) * S2 := by
      dsimp [B_T]
      have h1 := mul_le_mul_of_nonneg_left hg_d1_le (by positivity : 0 ≤ (T : ℝ) / kappa + 1 / kappa ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hg_wt_le (by positivity : 0 ≤ 2 * M0 * (T : ℝ))
      linarith
    have hB_T1 : (((T + 1 : ℕ) : ℝ) / kappa + 1 / kappa ^ 2) * (∫ ϱ : ℝ, ‖deriv g ϱ‖ ^ 2) +
        2 * M0 * ((T + 1 : ℕ) : ℝ) * (∫ ϱ : ℝ, ϱ * ‖g ϱ‖ ^ 2) = B_T + Q_g := by
      push_cast; dsimp [B_T, Q_g]; ring
    have hmain_diff :
        αZ * E_T * (S2 - u ^ (2 / 3 : ℝ) * (B_T + Q_g)) -
        Real.exp (-E) * (αZ * Real.exp (-2 * kappa * (T : ℝ)) * (S2 - u ^ (2 / 3 : ℝ) * B_T)) =
        αZ * E_T * (u ^ (2 / 3 : ℝ) * ((airyLevel n + ε) * S2 - Q_g) -
          (Real.exp (-xE) - (1 - xE)) * S2 +
          (Real.exp (-xE) - 1) * (u ^ (2 / 3 : ℝ) * B_T)) := by
      rw [hexp_E_eq]
      have hmul_e : Real.exp (-2 * kappa) * Real.exp (-xE) * (αZ * Real.exp (-2 * kappa * (T : ℝ)) * (S2 - u ^ (2 / 3 : ℝ) * B_T)) =
          αZ * E_T * (Real.exp (-xE) * (S2 - u ^ (2 / 3 : ℝ) * B_T)) := by
        rw [← hE_T_mul]; ring
      rw [hmul_e]; dsimp [xE]; ring
    have hexp_m1 : |Real.exp (-xE) - 1| ≤ L * u ^ (2 / 3 : ℝ) + L ^ 2 * u ^ (4 / 3 : ℝ) := by
      calc |Real.exp (-xE) - 1| = |(Real.exp (-xE) - (1 - xE)) - xE| := by ring_nf
        _ ≤ |Real.exp (-xE) - (1 - xE)| + |xE| := abs_sub _ _
        _ ≤ L ^ 2 * u ^ (4 / 3 : ℝ) + L * u ^ (2 / 3 : ℝ) := add_le_add hexp_xE_taylor hxE_abs
        _ = L * u ^ (2 / 3 : ℝ) + L ^ 2 * u ^ (4 / 3 : ℝ) := add_comm _ _
    -- The cross term needs only a lower bound. Since B_T is nonnegative,
    -- multiplying exp(-xE) - 1 ≥ -xE by the scaled form preserves that bound.
    have hcross_lo : -(L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0) * S2) ≤
        (Real.exp (-xE) - 1) * (u ^ (2 / 3 : ℝ) * B_T) := by
      have h1 : -(L * u ^ (2 / 3 : ℝ)) ≤ Real.exp (-xE) - 1 := by
        have ha : -xE ≤ Real.exp (-xE) - 1 := by linarith [Real.add_one_le_exp (-xE)]
        have hb : -(L * u ^ (2 / 3 : ℝ)) ≤ -xE := by linarith [(abs_le.mp hxE_abs).2]
        linarith
      have h2 : u ^ (2 / 3 : ℝ) * B_T ≤
          u ^ (2 / 3 : ℝ) * ((((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0) * S2) :=
        mul_le_mul_of_nonneg_left hB_T_le hu23_pos.le
      have h3 : -(L * u ^ (2 / 3 : ℝ)) * (u ^ (2 / 3 : ℝ) *
            ((((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0) * S2)) ≤
          -(L * u ^ (2 / 3 : ℝ)) * (u ^ (2 / 3 : ℝ) * B_T) :=
        mul_le_mul_of_nonpos_left h2 (by linarith [mul_pos hL_pos hu23_pos])
      have h4 : -(L * u ^ (2 / 3 : ℝ)) * (u ^ (2 / 3 : ℝ) * B_T) ≤
          (Real.exp (-xE) - 1) * (u ^ (2 / 3 : ℝ) * B_T) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hu23_pos.le hB_T_nn)
      have hpow : u ^ (2 / 3 : ℝ) * u ^ (2 / 3 : ℝ) = u ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num
      have hlhs : -(L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0) * S2) =
          -(L * u ^ (2 / 3 : ℝ)) * (u ^ (2 / 3 : ℝ) *
            ((((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0) * S2)) := by
        rw [← hpow]; ring
      linarith
    -- Put everything together!
    set Err_single : ℝ :=
      C44 * ((u * ((T : ℝ) + 1) ^ 2 + u ^ 2 * ((T : ℝ) + 1) ^ 2 * r1 ^ 2) + u) +
      C_tail * u +
      αZ * (1 / kappa ^ 4 + 5 * ((T : ℝ) + 1) / (4 * kappa ^ 3) + ((T : ℝ) + 1) ^ 2 / (2 * kappa ^ 2)) *
        (Cd2 * u ^ (4 / 3 : ℝ)) +
      (2 * M0 * ((T : ℝ) + 1) * b0 * u ^ (2 / 3 : ℝ)) *
        (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + ((T : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ)))
    have hGT1_lo : αZ * E_T * (S2 - u ^ (2 / 3 : ℝ) * (B_T + Q_g)) -
        K_exp * E_T * Err_single * S2 ≤ (inp.trialForm u (T + 1) f f).re := by
      have h := (abs_le.mp hGT1).1
      rw [hB_T1, show ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 by push_cast; rfl, hE_T_eq] at h
      dsimp [E_T, Err_single] at h ⊢; linarith
    have hGT_hi : Real.exp (-E) * (inp.trialForm u T f f).re ≤
        Real.exp (-E) * (αZ * Real.exp (-2 * kappa * (T : ℝ)) * (S2 - u ^ (2 / 3 : ℝ) * B_T)) +
        Real.exp 1 * K_exp * E_T * Err_single * S2 := by
      have h := (abs_le.mp hGT).2
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-E)).le
      have herr_nn : 0 ≤ Err_single := by dsimp [Err_single, r1]; positivity
      have hfac : Real.exp (-E) * (Real.exp (-2 * kappa * (T : ℝ)) * Err_single * S2) ≤
          Real.exp 1 * K_exp * E_T * Err_single * S2 := by
        rw [hexp_E_eq, show Real.exp (-2 * kappa) * Real.exp (-xE) * (Real.exp (-2 * kappa * (T : ℝ)) * Err_single * S2) =
            Real.exp (-xE) * ((Real.exp (-2 * kappa) * Real.exp (-2 * kappa * (T : ℝ))) * Err_single * S2) by ring,
          hE_T_mul]
        have hK1 : 1 ≤ K_exp := by dsimp [K_exp]; exact Real.one_le_exp (by positivity)
        have h1 : Real.exp (-xE) ≤ Real.exp 1 * K_exp :=
          le_trans hexp_xE_le (by linarith [mul_le_mul_of_nonneg_left hK1 (Real.exp_pos (1 : ℝ)).le])
        calc Real.exp (-xE) * (E_T * Err_single * S2)
            ≤ (Real.exp 1 * K_exp) * (E_T * Err_single * S2) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hE_T_pos.le herr_nn) hS2_pos.le)
          _ = Real.exp 1 * K_exp * E_T * Err_single * S2 := by ring
      have hmul' : Real.exp (-E) * (inp.trialForm u T f f).re -
          Real.exp (-E) * (αZ * Real.exp (-2 * kappa * (T : ℝ)) * (S2 - u ^ (2 / 3 : ℝ) * B_T)) ≤
          Real.exp (-E) * (Real.exp (-2 * kappa * (T : ℝ)) * Err_single * S2) := by
        simpa [mul_sub] using hmul
      linarith
    have hmain_lo : αZ * E_T * (u ^ (2 / 3 : ℝ) * (ε / 2) * S2 -
        (L ^ 2 * u ^ (4 / 3 : ℝ) +
          L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0)) * S2) ≤
        αZ * E_T * (S2 - u ^ (2 / 3 : ℝ) * (B_T + Q_g)) -
        Real.exp (-E) * (αZ * Real.exp (-2 * kappa * (T : ℝ)) * (S2 - u ^ (2 / 3 : ℝ) * B_T)) := by
      rw [hmain_diff]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (ε / 2) * S2 ≤ (airyLevel n + ε) * S2 - Q_g := by linarith
      have h2 : u ^ (2 / 3 : ℝ) * (ε / 2) * S2 ≤ u ^ (2 / 3 : ℝ) * ((airyLevel n + ε) * S2 - Q_g) := by
        have := mul_le_mul_of_nonneg_left h1 hu23_pos.le; linarith
      have h3 : (Real.exp (-xE) - (1 - xE)) * S2 ≤ L ^ 2 * u ^ (4 / 3 : ℝ) * S2 :=
        mul_le_mul_of_nonneg_right (abs_le.mp hexp_xE_taylor).2 hS2_pos.le
      linarith
    have htotal_err_eq : (1 + Real.exp 1) * K_exp * Err_single +
        αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
          L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0)) <
        αZ * (ε / 4) * u ^ (2 / 3 : ℝ) := by
      have hT_cast : (T : ℝ) = (2 * (tOf u : ℝ)) := by dsimp [T, t]; push_cast; ring
      have heq : (1 + Real.exp 1) * K_exp * Err_single +
          αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
            L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0)) =
          ((1 + Real.exp 1) * K_exp * C44 *
            ((u * (2 * (tOf u : ℝ) + 1) ^ 2 + u ^ 2 * (2 * (tOf u : ℝ) + 1) ^ 2 * (b0 * u ^ (-(1 / 3 : ℝ))) ^ 2) + u) +
          (1 + Real.exp 1) * K_exp * C_tail * u +
          (1 + Real.exp 1) * K_exp * αZ *
            (1 / kappa ^ 4 + 5 * (2 * (tOf u : ℝ) + 1) / (4 * kappa ^ 3) + (2 * (tOf u : ℝ) + 1) ^ 2 / (2 * kappa ^ 2)) *
            (Cd2 * u ^ (4 / 3 : ℝ)) +
          (1 + Real.exp 1) * K_exp * (2 * M0 * (2 * (tOf u : ℝ) + 1) * b0 * u ^ (2 / 3 : ℝ)) *
            (Real.sqrt 2 * (C_tail * u + αZ * (1 / kappa ^ 2 + (2 * (tOf u : ℝ) + 1) / kappa) * Real.sqrt Cd2 * u ^ (2 / 3 : ℝ))) +
          αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
            L * u ^ (4 / 3 : ℝ) * ((2 * (tOf u : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (2 * (tOf u : ℝ)) * b0))) := by
        dsimp only [Err_single, r1]
        rw [hT_cast]
        ring
      rw [heq]
      exact herr_lt
    have hfinal : 0 < E_T * (αZ * (ε / 4) * u ^ (2 / 3 : ℝ)) * S2 := by positivity
    have hcomb : E_T * (αZ * (ε / 2) * u ^ (2 / 3 : ℝ) -
        ((1 + Real.exp 1) * K_exp * Err_single +
          αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
            L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0)))) * S2 ≤
        (inp.trialForm u (T + 1) f f).re - Real.exp (-E) * (inp.trialForm u T f f).re := by
      linarith
    have hstrict_pos : 0 < E_T * (αZ * (ε / 2) * u ^ (2 / 3 : ℝ) -
        ((1 + Real.exp 1) * K_exp * Err_single +
          αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
            L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0)))) * S2 := by
      have : αZ * (ε / 4) * u ^ (2 / 3 : ℝ) < αZ * (ε / 2) * u ^ (2 / 3 : ℝ) -
          ((1 + Real.exp 1) * K_exp * Err_single +
            αZ * (L ^ 2 * u ^ (4 / 3 : ℝ) +
              L * u ^ (4 / 3 : ℝ) * (((T : ℝ) / kappa + 1 / kappa ^ 2) * Cd1 + 2 * M0 * (T : ℝ) * b0))) := by
        have : 0 < αZ * (ε / 4) * u ^ (2 / 3 : ℝ) := by positivity
        linarith
      have h1 := mul_lt_mul_of_pos_left this hE_T_pos
      have h2 := mul_lt_mul_of_pos_right h1 hS2_pos
      linarith
    dsimp [T] at hcomb hstrict_pos
    linarith
  refine ⟨hcount, ?_⟩
  intro hn1
  subst hn1
  have hpf := inp.partFour_thm1_1 u hu0
  have h33 := lem_3_3 inp.toPublishedBreakupInputs hu0
  have hgap_ge : mu ≤ massGap (inp.specU u) := by
    unfold massGap
    exact le_csInf ⟨_, hpf.1⟩ (fun s hs => h33.2 hs)
  refine ⟨hgap_ge, ?_⟩
  -- Deduce `massGap (inp.specU u) ≤ E` from `1 ≤ particleCountWithMult (inp.specU u) (Ioo 0 E)`
  obtain ⟨F, hF_mem, _, hF_sum⟩ := hpf.2.2 E (by linarith)
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hF_sum
    have hproj_zero : (inp.specU u).proj (Set.Ioo 0 E) = 0 := by
      have hsub : Set.Ioo (0 : ℝ) E ⊆ Set.Icc (0 : ℝ) E := fun _ h => ⟨h.1.le, h.2.le⟩
      rw [← Set.inter_eq_left.mpr hsub, (inp.specU u).proj_inter _ _ measurableSet_Ioo measurableSet_Icc,
        hF_sum, ContinuousLinearMap.comp_zero]
    have hdim0 : particleCountWithMult (inp.specU u) (Set.Ioo 0 E) = 0 := by
      unfold particleCountWithMult subspaceDim
      rw [hproj_zero]
      refine le_antisymm (sSup_le ?_) zero_le
      rintro k ⟨m, rfl, φ, hφ⟩
      cases m with
      | zero => exact le_rfl
      | succ m =>
        exfalso
        let v1 : Fin (m + 1) → ℂ := Pi.single 0 1
        have hv1_ne : v1 ≠ 0 := by
          intro h; have := congrFun h 0; simp [v1] at this
        have hval0 : (φ v1).1 = 0 := by
          obtain ⟨w, hw⟩ := (φ v1).2
          simpa using hw.symm
        have hφ0 : φ v1 = φ 0 := by
          apply Subtype.ext
          rw [map_zero]; exact hval0
        exact hv1_ne (hφ hφ0)
    rw [hdim0] at hcount
    exact absurd hcount (by simp)
  obtain ⟨s, hsF⟩ := hF_ne
  have hs_spec := (hF_mem s hsF).2.1
  have hs_leE : s ≤ E := (hF_mem s hsF).1.2
  have hbdd : BddBelow (massSpec (inp.specU u)) := ⟨mu, fun x hx => h33.2 hx⟩
  exact le_trans (csInf_le hbdd hs_spec) hs_leE


end IsingWeakFieldParticles
