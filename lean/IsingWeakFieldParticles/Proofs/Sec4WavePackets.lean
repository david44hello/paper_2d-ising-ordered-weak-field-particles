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

private lemma wavePacket_contDiff (a0 p0 ℓ shift : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun r : ℝ =>
      (a0 : ℂ) * Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) * (χ (r / ℓ - shift) : ℂ)) := by
  have hlin : ContDiff ℝ ∞ (fun r : ℝ => Complex.I * (p0 : ℂ) * (r : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ ∞ (fun r : ℝ => Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ))) :=
    (Complex.contDiff_exp.restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)).comp hlin
  have harg : ContDiff ℝ ∞ (fun r : ℝ => r / ℓ - shift) :=
    (contDiff_id.div_const ℓ).sub contDiff_const
  have hchi : ContDiff ℝ ∞ (fun r : ℝ => (χ (r / ℓ - shift) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp harg)
  exact (contDiff_const.mul hexp).mul hchi

private lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ -x)]),
      abs_of_nonpos (by linarith)]
    have h1 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [h1]
    have h2 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
    have h3 : 0 ≤ 1 - Real.exp (-(y - x)) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -(y - x) ≤ 0)]
    have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith only [h2, h3, h4, Real.exp_pos (-x)]
  · rw [abs_sub_comm, abs_sub_comm x y]
    rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ -y)]),
      abs_of_nonpos (by linarith)]
    have h1 : Real.exp (-y) - Real.exp (-x) = Real.exp (-y) * (1 - Real.exp (-(x - y))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [h1]
    have h2 : 1 - Real.exp (-(x - y)) ≤ x - y := by linarith [Real.add_one_le_exp (-(x - y))]
    have h3 : 0 ≤ 1 - Real.exp (-(x - y)) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -(x - y) ≤ 0)]
    have h4 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith only [h2, h3, h4, Real.exp_pos (-y)]

set_option maxHeartbeats 1600000 in
theorem thm_4_1_part_ii {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥)
    (a b : ℝ) (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu) :
    ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
      ((Nat.ceil (c / u) : ℕ) : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo a b) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  have haZ_pos : 0 < inp.aZ := by rw [inp.aZ_eq]; positivity
  -- Shrink to `E = (a + b) / 2 ∈ (μ, 2μ)` and choose `p0 > 0` with `2 * ω(p0) = E`
  set E : ℝ := (a + b) / 2
  have hE_gt_mu : mu < E := by dsimp [E]; linarith
  have hE_lt_2mu : E < 2 * mu := by dsimp [E]; linarith
  have hE_pos : 0 < E := lt_trans hmu_pos hE_gt_mu
  have hE2_gt_k : kappa < E / 2 := by unfold mu at hE_gt_mu; linarith
  have hE2_lt_2k : E / 2 < 2 * kappa := by unfold mu at hE_lt_2mu; linarith
  set p0 : ℝ := Real.sqrt ((E / 2) ^ 2 - kappa ^ 2)
  have hp0_pos : 0 < p0 := Real.sqrt_pos.mpr (by nlinarith)
  have h2om_p0 : 2 * omegaDisp kappa p0 = E := by
    unfold omegaDisp; dsimp [p0]
    rw [Real.sq_sqrt (by nlinarith), add_sub_cancel, Real.sqrt_sq (by linarith)]
    ring
  -- Choose `ε > 0` so `{s | |e^{-s} - e^{-E}| ≤ 2 ε} ⊆ (a, b)`
  have hexp_b_lt : Real.exp (-b) < Real.exp (-E) := Real.exp_lt_exp.mpr (by dsimp [E]; linarith)
  have hexp_E_lt : Real.exp (-E) < Real.exp (-a) := Real.exp_lt_exp.mpr (by dsimp [E]; linarith)
  set ε : ℝ := min (Real.exp (-E) - Real.exp (-b)) (Real.exp (-a) - Real.exp (-E)) / 4
  have hε_pos : 0 < ε := by positivity
  have hε_sub : {s : ℝ | |Real.exp (-s) - Real.exp (-E)| ≤ 2 * ε} ⊆ Set.Ioo a b := by
    intro s hs
    have habs := abs_le.mp (Set.mem_ofPred_eq.mp hs)
    have hε1 : 2 * ε < Real.exp (-E) - Real.exp (-b) := by
      have := min_le_left (Real.exp (-E) - Real.exp (-b)) (Real.exp (-a) - Real.exp (-E))
      dsimp [ε]; linarith
    have hε2 : 2 * ε < Real.exp (-a) - Real.exp (-E) := by
      have := min_le_right (Real.exp (-E) - Real.exp (-b)) (Real.exp (-a) - Real.exp (-E))
      dsimp [ε]; linarith
    have hlt_a : Real.exp (-s) < Real.exp (-a) := by linarith
    have hgt_b : Real.exp (-b) < Real.exp (-s) := by linarith
    exact ⟨by linarith [Real.exp_lt_exp.mp hlt_a], by linarith [Real.exp_lt_exp.mp hgt_b]⟩
  -- Smooth unit bump `χ` supported in `[1/4, 3/4]`
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_norm⟩ := exists_unit_bump
  have hχ_cs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
      by_contra hnot; exact hr (hχ_supp r hnot))
  set Dχ : ℝ := ∫ r : ℝ, (deriv χ r) ^ 2
  have hDχ_nn : 0 ≤ Dχ := integral_nonneg fun _ => sq_nonneg _
  -- Collect `lem_4_4`, global `aHat`, and local `aHat` bounds
  obtain ⟨C44, c044, hC44_pos, hc044_pos, h44⟩ := lem_4_4 inp
  obtain ⟨_, C_hat, _, hC_hat_pos, _, haHat_glob⟩ := aHat_decomp_bounds inp
  obtain ⟨c_loc, C_loc, hc_loc_pos, hC_loc_pos, haHat_loc⟩ := aHat_sq_local_bound inp hp0_pos
  -- Lower bound constant `c_low` on `|p - p0| ≤ 1`: `(Z / (2 ω(p)))^2 ≥ (Z / (2 ω(p0 + 1)))^2`
  set Wmax : ℝ := omegaDisp kappa (p0 + 1)
  have hWmax_pos : 0 < Wmax := lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le)
  set c_sym_lo : ℝ := (inp.aZ / (2 * Wmax)) ^ 2
  have hc_sym_lo_pos : 0 < c_sym_lo := by positivity
  set c_sym_hi : ℝ := (inp.aZ / (2 * kappa)) ^ 2
  have hc_sym_hi_pos : 0 < c_sym_hi := by positivity
  set c_low : ℝ := (1 / 4 : ℝ) * c_sym_lo
  have hc_low_pos : 0 < c_low := by positivity
  set c_budget : ℝ := ε ^ 2 * c_low / 16
  have hc_budget_pos : 0 < c_budget := by positivity
  -- Step 1: Choose even `T = 2 * t ≥ 2` large enough so:
  -- (a) `c_sym_hi * (1 + 2 e^{-E} + e^{-2E}) * C_loc * e^{-c_loc T} < c_budget`
  -- (b) `(1 + 2 e^{-E} + e^{-2E}) * C44 * e^{-(5κ - E) T} < c_budget`
  -- (c) `e^{-5κ T} * C44 < c_low / 8 * e^{-T E}` (so `G_T ≥ (c_low / 2) e^{-T E}`)
  set M_lin : ℝ := 1 + 2 * Real.exp (-E) + Real.exp (-2 * E)
  have hM_lin_pos : 0 < M_lin := by positivity
  have h5k_gt_E : 0 < 5 * kappa - E := by unfold mu at hE_lt_2mu; linarith
  have hT_exists : ∃ t : ℕ, 1 ≤ t ∧
      let T : ℝ := (2 * t : ℝ)
      (2 * c_sym_hi * M_lin * C_loc * Real.exp (-c_loc * T) < c_budget) ∧
      (M_lin * C44 * Real.exp (-(5 * kappa - E) * T) < c_budget) ∧
      (C44 * Real.exp (-(5 * kappa - E) * T) < c_low / 8) := by
    have h1 : Tendsto (fun t : ℕ => 2 * c_sym_hi * M_lin * C_loc * Real.exp (-c_loc * (2 * t : ℝ))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℕ => Real.exp (-c_loc * (2 * t : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg (by linarith : -(2 * c_loc) < 0)
          tendsto_natCast_atTop_atTop).congr fun t => by ring)
      simpa using hexp.const_mul (2 * c_sym_hi * M_lin * C_loc)
    have h2 : Tendsto (fun t : ℕ => M_lin * C44 * Real.exp (-(5 * kappa - E) * (2 * t : ℝ))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℕ => Real.exp (-(5 * kappa - E) * (2 * t : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg (by linarith : -(2 * (5 * kappa - E)) < 0)
          tendsto_natCast_atTop_atTop).congr fun t => by ring)
      simpa using hexp.const_mul (M_lin * C44)
    have h3 : Tendsto (fun t : ℕ => C44 * Real.exp (-(5 * kappa - E) * (2 * t : ℝ))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℕ => Real.exp (-(5 * kappa - E) * (2 * t : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((Tendsto.const_mul_atTop_of_neg (by linarith : -(2 * (5 * kappa - E)) < 0)
          tendsto_natCast_atTop_atTop).congr fun t => by ring)
      simpa using hexp.const_mul C44
    have hev := (eventually_ge_atTop (1 : ℕ)).and
      ((h1.eventually (Iio_mem_nhds hc_budget_pos)).and
        ((h2.eventually (Iio_mem_nhds hc_budget_pos)).and
          (h3.eventually (Iio_mem_nhds (by positivity : 0 < c_low / 8)))))
    obtain ⟨t, ht1, ha1, ha2, ha3⟩ := hev.exists
    exact ⟨t, ht1, ha1, ha2, ha3⟩
  obtain ⟨t, ht_ge1, hT_loc, hT_5k, hT_5k_lo⟩ := hT_exists
  set T : ℕ := 2 * t
  have hT_ge2 : 2 ≤ T := by omega
  set Tr : ℝ := (T : ℝ)
  have hTr_eq : Tr = (2 * t : ℝ) := by dsimp [Tr, T]; push_cast; ring
  have hTr_ge2 : 2 ≤ Tr := by dsimp [Tr]; exact_mod_cast hT_ge2
  -- Step 2: Choose `ς ∈ (0, min 1 (1 / (4 * Tr)))` small enough (opaque via `obtain` for fast elaboration)
  have hς_exists : ∃ ς : ℝ, 0 < ς ∧ ς ≤ 1 ∧ ς ≤ 1 / (4 * Tr) ∧ 2 * c_sym_hi * (2 * ς) ^ 2 < c_budget := by
    refine ⟨min (min 1 (1 / (4 * Tr))) (Real.sqrt (c_budget / (16 * c_sym_hi))), by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _), le_trans (min_le_left _ _) (min_le_right _ _), ?_⟩
    set s0 : ℝ := min (min 1 (1 / (4 * Tr))) (Real.sqrt (c_budget / (16 * c_sym_hi)))
    have hs0_pos : 0 < s0 := by positivity
    have h1 : s0 ≤ Real.sqrt (c_budget / (16 * c_sym_hi)) := min_le_right _ _
    have h2 : s0 ^ 2 ≤ c_budget / (16 * c_sym_hi) := by
      calc s0 ^ 2 ≤ Real.sqrt (c_budget / (16 * c_sym_hi)) ^ 2 := pow_le_pow_left₀ hs0_pos.le h1 2
        _ = c_budget / (16 * c_sym_hi) := Real.sq_sqrt (by positivity)
    have h3 : 2 * c_sym_hi * (2 * s0) ^ 2 = 8 * c_sym_hi * s0 ^ 2 := by ring
    rw [h3]
    have h4 : 8 * c_sym_hi * s0 ^ 2 ≤ 8 * c_sym_hi * (c_budget / (16 * c_sym_hi)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : 8 * c_sym_hi * (c_budget / (16 * c_sym_hi)) = c_budget / 2 := by field_simp [hc_sym_hi_pos.ne']; ring
    linarith
  obtain ⟨ς, hς_pos, hς_le1, hς_le_T, hς_sq⟩ := hς_exists
  -- Step 3: Choose `ℓ ≥ 1` large enough (opaque via `obtain`)
  set M_hi : ℝ := M_lin * C_hat ^ 2 * Real.exp (-2 * kappa * Tr)
  have hM_hi_pos : 0 < M_hi := by positivity
  have hℓ_exists : ∃ ℓ : ℝ, 1 ≤ ℓ ∧ 0 < ℓ ∧ Dχ / (ℓ * ς) ^ 2 ≤ 1 / 2 ∧
      M_hi * (Dχ / (ℓ * ς) ^ 2) < c_budget * Real.exp (-Tr * E) := by
    let ℓ0 : ℝ := max 1 (max (Real.sqrt (2 * Dχ) / ς + 1)
      (Real.sqrt (2 * M_hi * Dχ / (c_budget * Real.exp (-Tr * E))) / ς + 1))
    have hℓ0_ge1 : 1 ≤ ℓ0 := le_max_left _ _
    have hℓ0_pos : 0 < ℓ0 := by linarith
    refine ⟨ℓ0, hℓ0_ge1, hℓ0_pos, ?_, ?_⟩
    · have h1 : Real.sqrt (2 * Dχ) / ς < ℓ0 :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 : Real.sqrt (2 * Dχ) < ℓ0 * ς := (div_lt_iff₀ hς_pos).mp h1
      have h3 : 2 * Dχ < (ℓ0 * ς) ^ 2 := by
        have := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have h1 : Real.sqrt (2 * M_hi * Dχ / (c_budget * Real.exp (-Tr * E))) / ς < ℓ0 :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : Real.sqrt (2 * M_hi * Dχ / (c_budget * Real.exp (-Tr * E))) < ℓ0 * ς :=
        (div_lt_iff₀ hς_pos).mp h1
      have h3 : 2 * M_hi * Dχ / (c_budget * Real.exp (-Tr * E)) < (ℓ0 * ς) ^ 2 := by
        have := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at this
      have h4 : 2 * M_hi * Dχ < (ℓ0 * ς) ^ 2 * (c_budget * Real.exp (-Tr * E)) :=
        (div_lt_iff₀ (by positivity : 0 < c_budget * Real.exp (-Tr * E))).mp h3
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [show 0 < c_budget * Real.exp (-Tr * E) * (ℓ0 * ς) ^ 2 by positivity]
  obtain ⟨ℓ, hℓ_ge1, hℓ_pos, hℓ_half, hℓ_hi⟩ := hℓ_exists
  -- Step 4: Choose `k0 : ℕ` large enough (opaque via `obtain`)
  have hk0_exists : ∃ k0 : ℕ, 1 ≤ k0 ∧ 1 ≤ (k0 : ℝ) * ℓ ∧ C44 * (Tr + 2) ≤ (k0 : ℝ) * ℓ := by
    let k0_val : ℕ := max 1 (Nat.ceil (C44 * (Tr + 2) / ℓ))
    have hk0_ge1 : 1 ≤ k0_val := le_max_left _ _
    refine ⟨k0_val, hk0_ge1, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (k0_val : ℝ) := by exact_mod_cast hk0_ge1
      nlinarith
    · have h1 : C44 * (Tr + 2) / ℓ ≤ (k0_val : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 (Nat.ceil (C44 * (Tr + 2) / ℓ)))
      exact (div_le_iff₀ hℓ_pos).mp h1
  obtain ⟨k0, hk0_ge1, hr0_ge1, hr0_C44⟩ := hk0_exists
  -- Step 5: Choose `θ > 0` small enough (opaque via `obtain`)
  set K_wt : ℝ := 4 * M0 * (Tr + 2) * C_hat ^ 2 * Real.exp (-2 * kappa * Tr)
  set K_r1 : ℝ := 4 * C44 * (Tr + 2) ^ 2 * Real.exp (-2 * kappa * Tr)
  have hK_wt_pos : 0 < K_wt := by positivity
  have hK_r1_pos : 0 < K_r1 := by positivity
  have hθ_exists : ∃ θ : ℝ, 0 < θ ∧ (Tr + 2) * (2 * θ) ≤ c044 ∧
      M_lin * (K_wt * θ) < c_budget * Real.exp (-Tr * E) ∧
      M_lin * (K_r1 * θ ^ 2) < c_budget * Real.exp (-Tr * E) ∧
      K_wt * θ < (c_low / 8) * Real.exp (-Tr * E) ∧
      K_r1 * θ ^ 2 < (c_low / 8) * Real.exp (-Tr * E) := by
    let θ0 : ℝ := min (min (c044 / (2 * (Tr + 2)))
      (c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_wt + 1)))
      (min (Real.sqrt (c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_r1 + 1)))
        (min (c_low * Real.exp (-Tr * E) / (16 * K_wt + 1))
          (Real.sqrt (c_low * Real.exp (-Tr * E) / (16 * K_r1 + 1)))))
    have hθ0_pos : 0 < θ0 := by positivity
    refine ⟨θ0, hθ0_pos, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : θ0 ≤ c044 / (2 * (Tr + 2)) := le_trans (min_le_left _ _) (min_le_left _ _)
      have := (le_div_iff₀ (by positivity : 0 < 2 * (Tr + 2))).mp h1
      linarith
    · have h1 : θ0 ≤ c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_wt + 1) :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 : θ0 * (2 * M_lin * K_wt + 1) ≤ c_budget * Real.exp (-Tr * E) :=
        (le_div_iff₀ (by positivity)).mp h1
      nlinarith [mul_pos hM_lin_pos hK_wt_pos]
    · have h1 : θ0 ≤ Real.sqrt (c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_r1 + 1)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : θ0 ^ 2 ≤ c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_r1 + 1) := by
        calc θ0 ^ 2 ≤ _ ^ 2 := pow_le_pow_left₀ hθ0_pos.le h1 2
          _ = _ := Real.sq_sqrt (by positivity)
      have h3 : θ0 ^ 2 * (2 * M_lin * K_r1 + 1) ≤ c_budget * Real.exp (-Tr * E) :=
        (le_div_iff₀ (by positivity)).mp h2
      nlinarith [mul_pos hM_lin_pos hK_r1_pos, sq_pos_of_pos hθ0_pos]
    · have h1 : θ0 ≤ c_low * Real.exp (-Tr * E) / (16 * K_wt + 1) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : θ0 * (16 * K_wt + 1) ≤ c_low * Real.exp (-Tr * E) := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    · have h1 : θ0 ≤ Real.sqrt (c_low * Real.exp (-Tr * E) / (16 * K_r1 + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : θ0 ^ 2 ≤ c_low * Real.exp (-Tr * E) / (16 * K_r1 + 1) := by
        calc θ0 ^ 2 ≤ _ ^ 2 := pow_le_pow_left₀ hθ0_pos.le h1 2
          _ = _ := Real.sq_sqrt (by positivity)
      have h3 : θ0 ^ 2 * (16 * K_r1 + 1) ≤ c_low * Real.exp (-Tr * E) := (le_div_iff₀ (by positivity)).mp h2
      nlinarith [sq_pos_of_pos hθ0_pos]
  obtain ⟨θ, hθ_pos, hθ_c0, hθ_wt, hθ_r1, hθ_wt_lo, hθ_r1_lo⟩ := hθ_exists
  -- Step 6: Set `c := θ / (2 * ℓ)` and choose `u0 > 0` (opaque via `obtain`)
  set c : ℝ := θ / (2 * ℓ)
  have hc_pos : 0 < c := by positivity
  set K_u : ℝ := C44 * (Tr + 2) ^ 2 * Real.exp (-2 * kappa * Tr)
  have hK_u_pos : 0 < K_u := by positivity
  have hu0_exists : ∃ u0 : ℝ, 0 < u0 ∧
      u0 ≤ θ / (((k0 : ℝ) + 2) * ℓ) ∧
      u0 ≤ c044 / (Tr + 2) ^ 2 ∧
      u0 ≤ c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_u + 1) ∧
      u0 ≤ c_low * Real.exp (-Tr * E) / (16 * K_u + 1) := by
    let u0_val : ℝ := min (min (θ / (((k0 : ℝ) + 2) * ℓ)) (c044 / (Tr + 2) ^ 2))
      (min (c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_u + 1))
        (c_low * Real.exp (-Tr * E) / (16 * K_u + 1)))
    exact ⟨u0_val, by positivity,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  obtain ⟨u0, hu0_pos, hu0_k0, hu0_c0, hu0_bud, hu0_lo⟩ := hu0_exists
  refine ⟨c, u0, hc_pos, hu0_pos, ?_⟩
  intro u hu_pos hu_le
  set m : ℕ := Nat.ceil (c / u)
  set r0 : ℝ := (k0 : ℝ) * ℓ
  set r1 : ℝ := ((k0 + m : ℕ) : ℝ) * ℓ
  have hr0_le_r1 : r0 ≤ r1 := by
    dsimp [r0, r1]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right k0 m) hℓ_pos.le
  have hr1_le_2theta : r1 ≤ 2 * θ / u := by
    have hm_lt : (m : ℝ) < c / u + 1 := Nat.ceil_lt_add_one (by positivity)
    have hu_k0 : u ≤ θ / (((k0 : ℝ) + 2) * ℓ) := le_trans hu_le hu0_k0
    have hk0_bnd : ((k0 : ℝ) + 2) * ℓ * u ≤ θ := by
      have := (le_div_iff₀ (by positivity : 0 < ((k0 : ℝ) + 2) * ℓ)).mp hu_k0
      linarith
    have hmul : r1 * u ≤ 2 * θ := by
      dsimp [r1]
      push_cast
      have h1 : ((k0 : ℝ) + (m : ℝ)) * ℓ ≤ ((k0 : ℝ) + (c / u + 1)) * ℓ :=
        mul_le_mul_of_nonneg_right (by linarith) hℓ_pos.le
      have h2 : (c / u) * ℓ * u = θ / 2 := by dsimp [c]; field_simp [hu_pos.ne', hℓ_pos.ne']
      have h3 : ((k0 : ℝ) + (c / u + 1)) * ℓ * u = ((k0 : ℝ) + 1) * ℓ * u + (c / u) * ℓ * u := by ring
      have h4 := mul_le_mul_of_nonneg_right h1 hu_pos.le
      have h5 : ((k0 : ℝ) + 1) * ℓ * u + ℓ * u = ((k0 : ℝ) + 2) * ℓ * u := by ring
      linarith [mul_pos hℓ_pos hu_pos]
    exact (le_div_iff₀ hu_pos).mpr hmul
  have huT2_le : u * (Tr + 2) ^ 2 ≤ c044 := by
    have h1 : u ≤ c044 / (Tr + 2) ^ 2 := le_trans hu_le hu0_c0
    exact (le_div_iff₀ (by positivity)).mp h1
  have huTr1_le : u * (Tr + 2) * r1 ≤ c044 := by
    have h1 : u * r1 ≤ 2 * θ := by
      have := (le_div_iff₀ hu_pos).mp hr1_le_2theta; linarith
    calc u * (Tr + 2) * r1 = (Tr + 2) * (u * r1) := by ring
      _ ≤ (Tr + 2) * (2 * θ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ c044 := hθ_c0
  have hu_err_bud : M_lin * (K_u * u) < c_budget * Real.exp (-Tr * E) := by
    have h1 : u ≤ c_budget * Real.exp (-Tr * E) / (2 * M_lin * K_u + 1) := le_trans hu_le hu0_bud
    have h2 : u * (2 * M_lin * K_u + 1) ≤ c_budget * Real.exp (-Tr * E) := (le_div_iff₀ (by positivity)).mp h1
    have h3 : 2 * (M_lin * (K_u * u)) + u = u * (2 * M_lin * K_u + 1) := by ring
    have h4 : 0 < M_lin * (K_u * u) := mul_pos hM_lin_pos (mul_pos hK_u_pos hu_pos)
    linarith
  have hu_err_lo : K_u * u < (c_low / 8) * Real.exp (-Tr * E) := by
    have h1 : u ≤ c_low * Real.exp (-Tr * E) / (16 * K_u + 1) := le_trans hu_le hu0_lo
    have h2 : u * (16 * K_u + 1) ≤ c_low * Real.exp (-Tr * E) := (le_div_iff₀ (by positivity)).mp h1
    have h3 : 16 * (K_u * u) + u = u * (16 * K_u + 1) := by ring
    have h4 : 0 < K_u * u := mul_pos hK_u_pos hu_pos
    linarith
  -- Define the `m` disjoint wave packets `basis k r = ℓ^{-1/2} e^{i p0 r} χ(r/ℓ - (k0 + k))`
  let basis : Fin m → (ℝ → ℂ) := fun k r =>
    ((ℓ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) *
      (χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) : ℂ)
  have hbasis_cd : ∀ k : Fin m, ContDiff ℝ ∞ (basis k) := fun k =>
    wavePacket_contDiff (ℓ ^ (-(1 / 2 : ℝ))) p0 ℓ ((k0 + k.1 : ℕ) : ℝ) hχ_cd
  have hbasis_supp_k : ∀ (k : Fin m) (r : ℝ),
      r ∉ Set.Icc (((k0 + k.1 : ℕ) : ℝ) * ℓ + ℓ / 4) (((k0 + k.1 : ℕ) : ℝ) * ℓ + 3 * ℓ / 4) →
      basis k r = 0 := by
    intro k r hr
    have hnot : r / ℓ - ((k0 + k.1 : ℕ) : ℝ) ∉ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) := by
      intro hmem; apply hr
      have h1 : ((k0 + k.1 : ℕ) : ℝ) + 1 / 4 ≤ r / ℓ := by linarith [hmem.1]
      have h2 : r / ℓ ≤ ((k0 + k.1 : ℕ) : ℝ) + 3 / 4 := by linarith [hmem.2]
      have h1' := (le_div_iff₀ hℓ_pos).mp h1
      have h2' := (div_le_iff₀ hℓ_pos).mp h2
      exact ⟨by linarith, by linarith⟩
    dsimp only [basis]
    rw [hχ_supp _ hnot, Complex.ofReal_zero, mul_zero]
  have hbasis_supp : ∀ (k : Fin m) (r : ℝ), r ∉ Set.Icc r0 r1 → basis k r = 0 := by
    intro k r hr
    refine hbasis_supp_k k r (fun hmem => hr ⟨?_, ?_⟩)
    · dsimp [r0]
      have hk_ge : (k0 : ℝ) ≤ ((k0 + k.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k0 k.1
      nlinarith only [hk_ge, hmem.1, hℓ_pos]
    · dsimp [r1]
      have hk_le : ((k0 + k.1 : ℕ) : ℝ) + 1 ≤ ((k0 + m : ℕ) : ℝ) := by exact_mod_cast (show k0 + k.1 + 1 ≤ k0 + m by omega)
      nlinarith only [hk_le, hmem.2, hℓ_pos]
  -- Disjointness of packet supports: at any `r`, at most one `k` has `basis k r ≠ 0`
  have hbasis_disj : ∀ (k₁ k₂ : Fin m) (r : ℝ), k₁ ≠ k₂ → basis k₁ r ≠ 0 → basis k₂ r = 0 := by
    intro k₁ k₂ r hne h1
    by_contra h2
    have hm1 : r ∈ Set.Icc (((k0 + k₁.1 : ℕ) : ℝ) * ℓ + ℓ / 4) (((k0 + k₁.1 : ℕ) : ℝ) * ℓ + 3 * ℓ / 4) := by
      by_contra hn; exact h1 (hbasis_supp_k k₁ r hn)
    have hm2 : r ∈ Set.Icc (((k0 + k₂.1 : ℕ) : ℝ) * ℓ + ℓ / 4) (((k0 + k₂.1 : ℕ) : ℝ) * ℓ + 3 * ℓ / 4) := by
      by_contra hn; exact h2 (hbasis_supp_k k₂ r hn)
    have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have : ((k0 + k₁.1 : ℕ) : ℝ) + 1 ≤ ((k0 + k₂.1 : ℕ) : ℝ) := by exact_mod_cast (show k0 + k₁.1 + 1 ≤ k0 + k₂.1 by omega)
      nlinarith only [this, hm1.2, hm2.1, hℓ_pos]
    · have : ((k0 + k₂.1 : ℕ) : ℝ) + 1 ≤ ((k0 + k₁.1 : ℕ) : ℝ) := by exact_mod_cast (show k0 + k₂.1 + 1 ≤ k0 + k₁.1 by omega)
      nlinarith only [this, hm2.2, hm1.1, hℓ_pos]
  -- Apply `lem_4_5 (ii)` and upgrade `{s | |e^{-s} - e^{-E}| ≤ 2 ε}` to `Ioo a b`!
  have hA_meas : MeasurableSet {s : ℝ | |Real.exp (-s) - Real.exp (-E)| ≤ 2 * ε} :=
    isClosed_le (by fun_prop : Continuous fun s : ℝ => |Real.exp (-s) - Real.exp (-E)|) continuous_const
      |>.measurableSet
  refine le_trans ?_ (particleCountWithMult_mono (inp.specU u) hA_meas measurableSet_Ioo hε_sub)
  refine (lem_4_5 inp hu_pos (le_trans hr0_ge1 hr0_le_r1) hE_pos ht_ge1 basis
    (fun k => ⟨(hbasis_cd k).continuous, fun r hr =>
      hbasis_supp k r (fun h => hr ⟨le_trans hr0_ge1 h.1, h.2⟩)⟩)).2 ε hε_pos ?_
  intro c hc_ne
  let f : ℝ → ℂ := fun r => ∑ k : Fin m, c k * basis k r
  have hf_cd : ContDiff ℝ ∞ f := ContDiff.sum (fun k _ => contDiff_const.mul (hbasis_cd k))
  have hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0 := fun r hr =>
    Finset.sum_eq_zero (fun k _ => by rw [hbasis_supp k r hr, mul_zero])
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
      by_contra hnot; exact hr (hf_supp r hnot))
  set S2 : ℝ := ∑ k : Fin m, ‖c k‖ ^ 2
  have hS2_pos : 0 < S2 := by
    have : ∃ k : Fin m, c k ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    obtain ⟨k, hk⟩ := this
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk))
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ k))
  -- Pointwise norm-squared splits as sum over `k` by disjointness
  have hnorm_split : ∀ r : ℝ, ‖f r‖ ^ 2 = ∑ k : Fin m, ‖c k‖ ^ 2 * ‖basis k r‖ ^ 2 := by
    intro r
    by_cases hex : ∃ k : Fin m, basis k r ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex
      have h1 : f r = c k₀ * basis k₀ r := by
        dsimp [f]; rw [Finset.sum_eq_single k₀ (fun k _ hne => by rw [hbasis_disj k₀ k r hne.symm hk₀, mul_zero])
          (fun h => absurd (Finset.mem_univ k₀) h)]
      have h2 : (∑ k : Fin m, ‖c k‖ ^ 2 * ‖basis k r‖ ^ 2) = ‖c k₀‖ ^ 2 * ‖basis k₀ r‖ ^ 2 := by
        rw [Finset.sum_eq_single k₀ (fun k _ hne => by rw [hbasis_disj k₀ k r hne.symm hk₀, norm_zero, zero_pow two_ne_zero, mul_zero])
          (fun h => absurd (Finset.mem_univ k₀) h)]
      rw [h1, h2, norm_mul, mul_pow]
    · push Not at hex
      have h1 : f r = 0 := Finset.sum_eq_zero (fun k _ => by rw [hex k, mul_zero])
      rw [h1, norm_zero, zero_pow two_ne_zero]
      symm; exact Finset.sum_eq_zero (fun k _ => by rw [hex k, norm_zero, zero_pow two_ne_zero, mul_zero])
  have hf_norm_sq : ∫ r : ℝ, ‖f r‖ ^ 2 = S2 := by
    have hint_k : ∀ k : Fin m, Integrable (fun r : ℝ => ‖c k‖ ^ 2 * ‖basis k r‖ ^ 2) volume := fun k => by
      have hcont : Continuous (fun r : ℝ => ‖c k‖ ^ 2 * ‖basis k r‖ ^ 2) :=
        continuous_const.mul (((hbasis_cd k).continuous.norm).pow 2)
      have hcs_k : HasCompactSupport (fun r : ℝ => ‖c k‖ ^ 2 * ‖basis k r‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
          by_contra hnot; exact hr (by dsimp only; rw [hbasis_supp k r hnot, norm_zero, zero_pow two_ne_zero, mul_zero]))
      exact hcont.integrable_of_hasCompactSupport hcs_k
    simp_rw [hnorm_split]
    rw [integral_finset_sum_real Finset.univ (fun k r => ‖c k‖ ^ 2 * ‖basis k r‖ ^ 2) (fun k _ => hint_k k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul]
    have hbk_norm : ∫ r : ℝ, ‖basis k r‖ ^ 2 = 1 := by
      have hpt : ∀ r : ℝ, ‖basis k r‖ ^ 2 = ℓ⁻¹ * (χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))) ^ 2 := fun r => by
        dsimp [basis]
        have hexp_n : ‖Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ))‖ = 1 := by
          rw [show Complex.I * (p0 : ℂ) * (r : ℂ) = ((p0 * r : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I (p0 * r)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hℓ_pos.le _),
          hexp_n, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          ← Real.rpow_natCast (ℓ ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hℓ_pos.le]
        have : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
        rw [this, Real.rpow_neg_one]
      simp_rw [hpt]
      rw [integral_const_mul]
      have hcv : ∫ r : ℝ, (χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))) ^ 2 = ℓ * ∫ y : ℝ, (χ y) ^ 2 := by
        have h1 : (fun r : ℝ => (χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))) ^ 2) =
            fun r : ℝ => (fun x : ℝ => (χ (x - ((k0 + k.1 : ℕ) : ℝ))) ^ 2) (ℓ⁻¹ * r) := by
          ext r; rw [div_eq_inv_mul]
        rw [h1, Measure.integral_comp_mul_left (fun x : ℝ => (χ (x - ((k0 + k.1 : ℕ) : ℝ))) ^ 2) ℓ⁻¹,
          smul_eq_mul, inv_inv, abs_of_pos hℓ_pos,
          integral_sub_right_eq_self (fun y : ℝ => (χ y) ^ 2)]
      rw [hcv, hχ_norm, mul_one, inv_mul_cancel₀ hℓ_pos.ne']
    rw [hbk_norm, mul_one]
  -- Derivative shift identity: `∫ ‖deriv f - i p0 f‖^2 = (Dχ / ℓ^2) * S2`
  have hf_shift_sq : ∫ r : ℝ, ‖deriv f r - Complex.I * (p0 : ℂ) * f r‖ ^ 2 = (Dχ / ℓ ^ 2) * S2 := by
    have hbk_shift : ∀ (k : Fin m) (r : ℝ),
        deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r =
          ((ℓ ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) *
            ((deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro k r
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (p0 : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) * (Complex.I * (p0 : ℂ))) r := by
        have hlin : HasDerivAt (fun x : ℝ => Complex.I * (p0 : ℂ) * (x : ℂ)) (Complex.I * (p0 : ℂ)) r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * (p0 : ℂ))
        exact hlin.cexp
      have h2 : HasDerivAt (fun x : ℝ => (χ (x / ℓ - ((k0 + k.1 : ℕ) : ℝ)) : ℂ))
          (((deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) * ℓ⁻¹ : ℝ) : ℂ)) r := by
        have ha : HasDerivAt (fun x : ℝ => x / ℓ - ((k0 + k.1 : ℕ) : ℝ)) ℓ⁻¹ r := by
          have := ((hasDerivAt_id r).div_const ℓ).sub_const (((k0 + k.1 : ℕ) : ℝ))
          simpa [one_div] using this
        have hb := (hχ_cd.differentiable (by simp) _).hasDerivAt.comp r ha
        have hc := Complex.ofRealCLM.hasDerivAt.scomp r hb
        simpa [Function.comp_def, Complex.real_smul, mul_comm] using hc
      have hprod := (h1.const_mul ((ℓ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).mul h2
      have hprod_d : deriv (basis k) r =
          ((ℓ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) * (Complex.I * (p0 : ℂ))) *
            (χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) : ℂ) +
          ((ℓ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) *
            ((deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) * ℓ⁻¹ : ℝ) : ℂ) := hprod.deriv
      rw [hprod_d]
      have hpow : ℓ ^ (-(1 / 2 : ℝ)) * ℓ⁻¹ = ℓ ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hℓ_pos]; norm_num
      dsimp [basis]
      have hcast : ((deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) * ℓ⁻¹ : ℝ) : ℂ) =
          ((deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) : ℝ) : ℂ) * (ℓ⁻¹ : ℂ) := by push_cast; rfl
      rw [hcast]
      have hpow_c : ((ℓ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (ℓ⁻¹ : ℂ) = ((ℓ ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow]
      linear_combination (Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ)) *
        ((deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) : ℝ) : ℂ)) * hpow_c
    have hshift_sum : ∀ r : ℝ, deriv f r - Complex.I * (p0 : ℂ) * f r =
        ∑ k : Fin m, c k * (deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r) := fun r => by
      dsimp [f]
      rw [deriv_fun_sum (fun k _ => ((hbasis_cd k).differentiable (by simp) r).const_mul (c k)),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hdk : deriv (fun x => c k * basis k x) r = c k * deriv (basis k) r :=
        deriv_const_mul (c k) ((hbasis_cd k).differentiable (by simp) r)
      rw [hdk]; ring
    have hshift_supp_k : ∀ (k : Fin m) (r : ℝ),
        r ∉ Set.Icc (((k0 + k.1 : ℕ) : ℝ) * ℓ + ℓ / 4) (((k0 + k.1 : ℕ) : ℝ) * ℓ + 3 * ℓ / 4) →
        deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r = 0 := by
      intro k r hr
      rw [hbk_shift k r]
      have hnot : r / ℓ - ((k0 + k.1 : ℕ) : ℝ) ∉ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) := by
        intro hmem; apply hr
        have h1' := (le_div_iff₀ hℓ_pos).mp (by linarith [hmem.1] : ((k0 + k.1 : ℕ) : ℝ) + 1 / 4 ≤ r / ℓ)
        have h2' := (div_le_iff₀ hℓ_pos).mp (by linarith [hmem.2] : r / ℓ ≤ ((k0 + k.1 : ℕ) : ℝ) + 3 / 4)
        exact ⟨by linarith, by linarith⟩
      have hd0 : deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) = 0 := by
        have hopen : (Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ))ᶜ ∈ 𝓝 (r / ℓ - ((k0 + k.1 : ℕ) : ℝ)) :=
          isClosed_Icc.isOpen_compl.mem_nhds hnot
        have hev : χ =ᶠ[𝓝 (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))] 0 :=
          Filter.eventually_of_mem hopen (fun x hx => hχ_supp x hx)
        rw [hev.deriv_eq]; exact deriv_const _ (0 : ℝ)
      rw [hd0, Complex.ofReal_zero, mul_zero]
    have hshift_disj : ∀ (k₁ k₂ : Fin m) (r : ℝ), k₁ ≠ k₂ →
        deriv (basis k₁) r - Complex.I * (p0 : ℂ) * basis k₁ r ≠ 0 →
        deriv (basis k₂) r - Complex.I * (p0 : ℂ) * basis k₂ r = 0 := by
      intro k₁ k₂ r hne h1
      by_contra h2
      have hm1 : r ∈ Set.Icc (((k0 + k₁.1 : ℕ) : ℝ) * ℓ + ℓ / 4) (((k0 + k₁.1 : ℕ) : ℝ) * ℓ + 3 * ℓ / 4) := by
        by_contra hn; exact h1 (hshift_supp_k k₁ r hn)
      have hm2 : r ∈ Set.Icc (((k0 + k₂.1 : ℕ) : ℝ) * ℓ + ℓ / 4) (((k0 + k₂.1 : ℕ) : ℝ) * ℓ + 3 * ℓ / 4) := by
        by_contra hn; exact h2 (hshift_supp_k k₂ r hn)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : ((k0 + k₁.1 : ℕ) : ℝ) + 1 ≤ ((k0 + k₂.1 : ℕ) : ℝ) := by exact_mod_cast (show k0 + k₁.1 + 1 ≤ k0 + k₂.1 by omega)
        nlinarith only [this, hm1.2, hm2.1, hℓ_pos]
      · have : ((k0 + k₂.1 : ℕ) : ℝ) + 1 ≤ ((k0 + k₁.1 : ℕ) : ℝ) := by exact_mod_cast (show k0 + k₂.1 + 1 ≤ k0 + k₁.1 by omega)
        nlinarith only [this, hm2.2, hm1.1, hℓ_pos]
    have hpt_split : ∀ r : ℝ, ‖deriv f r - Complex.I * (p0 : ℂ) * f r‖ ^ 2 =
        ∑ k : Fin m, ‖c k‖ ^ 2 * ‖deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r‖ ^ 2 := by
      intro r
      rw [hshift_sum r]
      by_cases hex : ∃ k : Fin m, deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r ≠ 0
      · obtain ⟨k₀, hk₀⟩ := hex
        rw [Finset.sum_eq_single k₀ (fun k _ hne => by rw [hshift_disj k₀ k r hne.symm hk₀, mul_zero])
            (fun h => absurd (Finset.mem_univ k₀) h),
          Finset.sum_eq_single k₀ (fun k _ hne => by rw [hshift_disj k₀ k r hne.symm hk₀, norm_zero, zero_pow two_ne_zero, mul_zero])
            (fun h => absurd (Finset.mem_univ k₀) h), norm_mul, mul_pow]
      · push Not at hex
        rw [Finset.sum_eq_zero (fun k _ => by rw [hex k, mul_zero]), norm_zero, zero_pow two_ne_zero]
        symm; exact Finset.sum_eq_zero (fun k _ => by rw [hex k, norm_zero, zero_pow two_ne_zero, mul_zero])
    have hint_sk : ∀ k : Fin m, Integrable (fun r : ℝ =>
        ‖c k‖ ^ 2 * ‖deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r‖ ^ 2) volume := fun k => by
      have hdk : ContDiff ℝ ∞ (deriv (basis k)) := by
        simpa [iteratedDeriv_one] using contDiff_infty_iteratedDeriv (hbasis_cd k) 1
      have hcd : ContDiff ℝ ∞ (fun r => deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r) :=
        hdk.sub (contDiff_const.mul (hbasis_cd k))
      have hcont : Continuous (fun r : ℝ =>
          ‖c k‖ ^ 2 * ‖deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r‖ ^ 2) :=
        continuous_const.mul ((hcd.continuous.norm).pow 2)
      have hcs_sk : HasCompactSupport (fun r : ℝ =>
          ‖c k‖ ^ 2 * ‖deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
          by_contra hnot; exact hr (by dsimp only; rw [hshift_supp_k k r hnot, norm_zero, zero_pow two_ne_zero, mul_zero]))
      exact hcont.integrable_of_hasCompactSupport hcs_sk
    simp_rw [hpt_split]
    rw [integral_finset_sum_real Finset.univ
      (fun k r => ‖c k‖ ^ 2 * ‖deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r‖ ^ 2)
      (fun k _ => hint_sk k), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, mul_comm (Dχ / ℓ ^ 2)]
    congr 1
    have hpt_k : ∀ r : ℝ, ‖deriv (basis k) r - Complex.I * (p0 : ℂ) * basis k r‖ ^ 2 =
        ℓ ^ (-3 : ℝ) * (deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))) ^ 2 := fun r => by
      rw [hbk_shift k r]
      have hexp_n : ‖Complex.exp (Complex.I * (p0 : ℂ) * (r : ℂ))‖ = 1 := by
        rw [show Complex.I * (p0 : ℂ) * (r : ℂ) = ((p0 * r : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (p0 * r)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hℓ_pos.le _),
        hexp_n, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Real.rpow_natCast (ℓ ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hℓ_pos.le]
      norm_num
    simp_rw [hpt_k]
    rw [integral_const_mul]
    have hcv : ∫ r : ℝ, (deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))) ^ 2 = ℓ * Dχ := by
      have h1 : (fun r : ℝ => (deriv χ (r / ℓ - ((k0 + k.1 : ℕ) : ℝ))) ^ 2) =
          fun r : ℝ => (fun x : ℝ => (deriv χ (x - ((k0 + k.1 : ℕ) : ℝ))) ^ 2) (ℓ⁻¹ * r) := by
        ext r; rw [div_eq_inv_mul]
      rw [h1, Measure.integral_comp_mul_left (fun x : ℝ => (deriv χ (x - ((k0 + k.1 : ℕ) : ℝ))) ^ 2) ℓ⁻¹,
        smul_eq_mul, inv_inv, abs_of_pos hℓ_pos,
        integral_sub_right_eq_self (fun y : ℝ => (deriv χ y) ^ 2)]
    rw [hcv, ← mul_assoc]
    have hpow : ℓ ^ (-3 : ℝ) * ℓ = 1 / ℓ ^ 2 := by
      conv_lhs => arg 2; rw [← Real.rpow_one ℓ]
      rw [← Real.rpow_add hℓ_pos, show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hℓ_pos.le,
        Real.rpow_two, one_div]
    rw [hpow, one_div_mul_eq_div]
  -- Chebyshev high-momentum tail bound on `S_out := {p | ς ≤ |p - p0|}`
  let S_in : Set ℝ := Set.Icc (p0 - ς) (p0 + ς)
  let S_out : Set ℝ := S_inᶜ
  have hS_in_meas : MeasurableSet S_in := measurableSet_Icc
  have hS_out_meas : MeasurableSet S_out := hS_in_meas.compl
  have hint_f0 := integrable_pHat_norm_sq hf_cd hf_cs
  have hpl0 := plancherel_norm_sq hf_cd hf_cs
  have hpl_sh := plancherel_deriv_shift_sq p0 hf_cd hf_cs
  have htail_mass : (1 / (2 * Real.pi)) * (∫ p in S_out, ‖pHat f p‖ ^ 2) ≤ (Dχ / (ℓ * ς) ^ 2) * S2 := by
    have h1 : ς ^ 2 * (∫ p in S_out, ‖pHat f p‖ ^ 2) ≤ ∫ p : ℝ, (p - p0) ^ 2 * ‖pHat f p‖ ^ 2 := by
      rw [← integral_const_mul]
      calc ∫ p in S_out, ς ^ 2 * ‖pHat f p‖ ^ 2
          ≤ ∫ p in S_out, (p - p0) ^ 2 * ‖pHat f p‖ ^ 2 := by
            refine setIntegral_mono_on (hint_f0.const_mul _).integrableOn hpl_sh.1.integrableOn hS_out_meas (fun p hp => ?_)
            have hgt : ς < |p - p0| := by
              by_contra hle; push Not at hle; rw [abs_le] at hle
              exact hp ⟨by linarith, by linarith⟩
            have hsq : ς ^ 2 ≤ (p - p0) ^ 2 := by
              rw [← sq_abs (p - p0)]; exact pow_le_pow_left₀ hς_pos.le hgt.le 2
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ ≤ ∫ p : ℝ, (p - p0) ^ 2 * ‖pHat f p‖ ^ 2 :=
            setIntegral_le_integral hpl_sh.1 (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (2 * Real.pi))
    rw [hpl_sh.2, hf_shift_sq] at h2
    have h3 : ς ^ 2 * ((1 / (2 * Real.pi)) * ∫ p in S_out, ‖pHat f p‖ ^ 2) ≤ (Dχ / ℓ ^ 2) * S2 := by linarith
    have h4 := (le_div_iff₀ (sq_pos_of_pos hς_pos)).mpr (by linarith : ((1 / (2 * Real.pi)) * ∫ p in S_out, ‖pHat f p‖ ^ 2) * ς ^ 2 ≤ (Dχ / ℓ ^ 2) * S2)
    calc (1 / (2 * Real.pi)) * ∫ p in S_out, ‖pHat f p‖ ^ 2
        ≤ (Dχ / ℓ ^ 2) * S2 / ς ^ 2 := h4
      _ = (Dχ / (ℓ * ς) ^ 2) * S2 := by field_simp [hℓ_pos.ne', hς_pos.ne']
  have hin_mass : (1 / 2 : ℝ) * S2 ≤ (1 / (2 * Real.pi)) * (∫ p in S_in, ‖pHat f p‖ ^ 2) := by
    have hsplit : ∫ p : ℝ, ‖pHat f p‖ ^ 2 =
        (∫ p in S_in, ‖pHat f p‖ ^ 2) + (∫ p in S_out, ‖pHat f p‖ ^ 2) := by
      rw [← setIntegral_union disjoint_compl_right hS_out_meas hint_f0.integrableOn hint_f0.integrableOn,
        Set.union_compl_self, setIntegral_univ]
    have h1 : S2 = (1 / (2 * Real.pi)) * (∫ p in S_in, ‖pHat f p‖ ^ 2) +
        (1 / (2 * Real.pi)) * (∫ p in S_out, ‖pHat f p‖ ^ 2) := by
      rw [← mul_add, ← hsplit, hpl0, hf_norm_sq]
    have h2 : (1 / (2 * Real.pi)) * (∫ p in S_out, ‖pHat f p‖ ^ 2) ≤ (1 / 2 : ℝ) * S2 :=
      le_trans htail_mass (mul_le_mul_of_nonneg_right hℓ_half hS2_pos.le)
    linarith
  -- Step A: Lower bound `(inp.opAT T f f).re ≥ c_low * e^{-Tr E} * S2`
  have hAT_lower : c_low * Real.exp (-Tr * E) * S2 ≤ (inp.opAT T f f).re := by
    rw [opAT_re_eq inp hT_ge2 hf_cd hf_cs]
    have hint_aT : Integrable (fun p : ℝ => inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2) volume := by
      refine (hint_f0.const_mul ((C_hat * Real.exp (-kappa * Tr)) ^ 2)).mono'
        (((aHat_continuous inp hTr_ge2).pow 2).measurable.aestronglyMeasurable.mul
          hint_f0.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
      have hb := haHat_glob Tr p hTr_ge2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2.1 2) (sq_nonneg _)
    have hstep1 : ∫ p in S_in, inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2 ≤
        ∫ p : ℝ, inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2 :=
      setIntegral_le_integral hint_aT (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hstep2 : (1 / 2 : ℝ) * c_sym_lo * Real.exp (-Tr * E) * (∫ p in S_in, ‖pHat f p‖ ^ 2) ≤
        ∫ p in S_in, inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_f0.const_mul _).integrableOn hint_aT.integrableOn hS_in_meas (fun p hp => ?_)
      have hp_abs : |p - p0| ≤ ς := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      have hloc := (haHat_loc Tr p hTr_ge2 (le_trans hp_abs hς_le1)).1
      have hp_le : |p| ≤ p0 + 1 := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
      have hom_le : omegaDisp kappa p ≤ Wmax := by
        unfold omegaDisp Wmax; apply Real.sqrt_le_sqrt
        have : p ^ 2 ≤ (p0 + 1) ^ 2 := by rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg p) hp_le 2
        linarith
      have hsym_ge : c_sym_lo ≤ (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 := by
        dsimp [c_sym_lo]
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div_of_nonneg_left haZ_pos.le
          (mul_pos two_pos (lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le))) (by linarith)
      have hom_lip : omegaDisp kappa p - omegaDisp kappa p0 ≤ |p - p0| := by
        have hpos_sum : 0 < omegaDisp kappa p + omegaDisp kappa p0 :=
          add_pos (lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le))
            (lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le))
        have hdiff : omegaDisp kappa p - omegaDisp kappa p0 =
            (p - p0) * (p + p0) / (omegaDisp kappa p + omegaDisp kappa p0) := by
          rw [eq_div_iff hpos_sum.ne']
          unfold omegaDisp
          have hsq1 : Real.sqrt (kappa ^ 2 + p ^ 2) ^ 2 = kappa ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
          have hsq2 : Real.sqrt (kappa ^ 2 + p0 ^ 2) ^ 2 = kappa ^ 2 + p0 ^ 2 := Real.sq_sqrt (by positivity)
          nlinarith only [hsq1, hsq2]
        rw [hdiff]
        have hnum_le : |(p - p0) * (p + p0)| ≤ |p - p0| * (omegaDisp kappa p + omegaDisp kappa p0) := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 : |p| ≤ omegaDisp kappa p := by
            unfold omegaDisp; calc |p| = Real.sqrt (p ^ 2) := (Real.sqrt_sq_eq_abs p).symm
              _ ≤ Real.sqrt (kappa ^ 2 + p ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg kappa])
          have h2 : |p0| ≤ omegaDisp kappa p0 := by
            unfold omegaDisp; calc |p0| = Real.sqrt (p0 ^ 2) := (Real.sqrt_sq_eq_abs p0).symm
              _ ≤ Real.sqrt (kappa ^ 2 + p0 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg kappa])
          exact le_trans (abs_add_le p p0) (add_le_add h1 h2)
        have hdiv : |(p - p0) * (p + p0) / (omegaDisp kappa p + omegaDisp kappa p0)| ≤ |p - p0| := by
          rw [abs_div, abs_of_pos hpos_sum, div_le_iff₀ hpos_sum]; exact hnum_le
        exact le_trans (le_abs_self _) hdiv
      have hexp_ge : (1 / 2 : ℝ) * Real.exp (-Tr * E) ≤ Real.exp (-2 * Tr * omegaDisp kappa p) := by
        have h1 : -2 * Tr * omegaDisp kappa p = -Tr * E - 2 * Tr * (omegaDisp kappa p - omegaDisp kappa p0) := by
          rw [← h2om_p0]; ring
        rw [h1, sub_eq_add_neg, Real.exp_add]
        have h2 : 2 * Tr * (omegaDisp kappa p - omegaDisp kappa p0) ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left (le_trans hom_lip (le_trans hp_abs hς_le_T)) (by positivity : 0 ≤ 2 * Tr)
          have h3 : 2 * Tr * (1 / (4 * Tr)) = 1 / 2 := by field_simp [(show 0 < Tr by linarith).ne']; ring
          linarith
        have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(2 * Tr * (omegaDisp kappa p - omegaDisp kappa p0))) := by
          have := Real.add_one_le_exp (-(2 * Tr * (omegaDisp kappa p - omegaDisp kappa p0)))
          linarith
        have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-Tr * E)).le
        linarith
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hloc) (sq_nonneg _)
      calc (1 / 2 : ℝ) * c_sym_lo * Real.exp (-Tr * E)
          = c_sym_lo * ((1 / 2 : ℝ) * Real.exp (-Tr * E)) := by ring
        _ ≤ (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * Tr * omegaDisp kappa p) :=
            mul_le_mul hsym_ge hexp_ge (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hstep2 hstep1) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hmul2 : (1 / 2 : ℝ) * c_sym_lo * Real.exp (-Tr * E) * ((1 / 2 : ℝ) * S2) ≤
        (1 / 2 : ℝ) * c_sym_lo * Real.exp (-Tr * E) * ((1 / (2 * Real.pi)) * ∫ p in S_in, ‖pHat f p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hin_mass (by positivity)
    dsimp [c_low, Tr] at hmul hmul2 ⊢
    linarith
  -- Step B: Upper bound `(inp.opAT (T+2) f f).re - 2 e^{-E} (inp.opAT (T+1) f f).re + e^{-2E} (inp.opAT T f f).re`
  have hAT_comb_le :
      (inp.opAT (T + 2) f f).re - 2 * Real.exp (-E) * (inp.opAT (T + 1) f f).re +
        Real.exp (-2 * E) * (inp.opAT T f f).re < 3 * c_budget * Real.exp (-Tr * E) * S2 := by
    rw [opAT_re_eq inp (by omega : 2 ≤ T + 2) hf_cd hf_cs,
      opAT_re_eq inp (by omega : 2 ≤ T + 1) hf_cd hf_cs,
      opAT_re_eq inp hT_ge2 hf_cd hf_cs]
    have hint_a : ∀ (k : ℕ), 2 ≤ k → Integrable (fun p : ℝ => inp.aHat (k : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2) volume := fun k hk => by
      have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      refine (hint_f0.const_mul ((C_hat * Real.exp (-kappa * (k : ℝ))) ^ 2)).mono'
        (((aHat_continuous inp hkr).pow 2).measurable.aestronglyMeasurable.mul
          hint_f0.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
      have hb := haHat_glob (k : ℝ) p hkr
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2.1 2) (sq_nonneg _)
    let sym : ℝ → ℝ := fun p =>
      inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 -
        2 * Real.exp (-E) * inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 +
        Real.exp (-2 * E) * inp.aHat Tr p ^ 2
    have hsym_int : Integrable (fun p : ℝ => sym p * ‖pHat f p‖ ^ 2) volume := by
      have heq : (fun p : ℝ => sym p * ‖pHat f p‖ ^ 2) = fun p : ℝ =>
          inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 -
          2 * Real.exp (-E) * (inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2) +
          Real.exp (-2 * E) * (inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2) := by ext p; dsimp [sym]; ring
      rw [heq]
      exact ((hint_a (T + 2) (by omega)).sub ((hint_a (T + 1) (by omega)).const_mul _)).add
        ((hint_a T hT_ge2).const_mul _)
    have hlhs_eq : (1 / (2 * Real.pi)) * (∫ p : ℝ, inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2) -
        2 * Real.exp (-E) * ((1 / (2 * Real.pi)) * (∫ p : ℝ, inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2)) +
        Real.exp (-2 * E) * ((1 / (2 * Real.pi)) * (∫ p : ℝ, inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2)) =
        (1 / (2 * Real.pi)) * (∫ p in S_in, sym p * ‖pHat f p‖ ^ 2) +
        (1 / (2 * Real.pi)) * (∫ p in S_out, sym p * ‖pHat f p‖ ^ 2) := by
      have h1 : (∫ p : ℝ, sym p * ‖pHat f p‖ ^ 2) =
          (∫ p : ℝ, inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2) -
          2 * Real.exp (-E) * (∫ p : ℝ, inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2) +
          Real.exp (-2 * E) * (∫ p : ℝ, inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2) := by
        have heq : (fun p : ℝ => sym p * ‖pHat f p‖ ^ 2) = fun p : ℝ =>
            (inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 -
              2 * Real.exp (-E) * (inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2)) +
            Real.exp (-2 * E) * (inp.aHat Tr p ^ 2 * ‖pHat f p‖ ^ 2) := by ext p; dsimp [sym]; ring
        have h_sub : Integrable (fun p : ℝ =>
            inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 -
            2 * Real.exp (-E) * (inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2)) volume :=
          (hint_a (T + 2) (by omega)).sub ((hint_a (T + 1) (by omega)).const_mul _)
        rw [heq, integral_add h_sub ((hint_a T hT_ge2).const_mul _),
          integral_sub (hint_a (T + 2) (by omega)) ((hint_a (T + 1) (by omega)).const_mul _),
          integral_const_mul, integral_const_mul]
      have h2 : (∫ p : ℝ, sym p * ‖pHat f p‖ ^ 2) =
          (∫ p in S_in, sym p * ‖pHat f p‖ ^ 2) + (∫ p in S_out, sym p * ‖pHat f p‖ ^ 2) := by
        rw [← setIntegral_union disjoint_compl_right hS_out_meas hsym_int.integrableOn hsym_int.integrableOn,
          Set.union_compl_self, setIntegral_univ]
      rw [← mul_add, ← h2, h1]; ring
    rw [hlhs_eq]
    -- Bound on `S_in`: `sym p ≤ (2 * c_sym_hi * (2 ς)^2 + 2 * c_sym_hi * M_lin * C_loc * e^{-c_loc Tr}) * e^{-Tr E} < 2 * c_budget * e^{-Tr E}`
    have hSin_le : (1 / (2 * Real.pi)) * (∫ p in S_in, sym p * ‖pHat f p‖ ^ 2) <
        2 * c_budget * Real.exp (-Tr * E) * S2 := by
      set B_in : ℝ := (2 * c_sym_hi * (2 * ς) ^ 2 + 2 * c_sym_hi * M_lin * C_loc * Real.exp (-c_loc * Tr)) *
        Real.exp (-Tr * E)
      have hB_in_lt : B_in < 2 * c_budget * Real.exp (-Tr * E) := by
        dsimp [B_in]
        have hsum : 2 * c_sym_hi * (2 * ς) ^ 2 + 2 * c_sym_hi * M_lin * C_loc * Real.exp (-c_loc * Tr) <
            2 * c_budget := by rw [hTr_eq]; linarith [hς_sq, hT_loc]
        exact mul_lt_mul_of_pos_right hsum (Real.exp_pos _)
      have hpt_in : ∀ p ∈ S_in, sym p ≤ B_in := by
        intro p hp
        have hp_abs : |p - p0| ≤ ς := abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
        have hloc0 := haHat_loc Tr p hTr_ge2 (le_trans hp_abs hς_le1)
        have hloc1 := haHat_loc ((T + 1 : ℕ) : ℝ) p (by exact_mod_cast (by omega : 2 ≤ T + 1)) (le_trans hp_abs hς_le1)
        have hloc2 := haHat_loc ((T + 2 : ℕ) : ℝ) p (by exact_mod_cast (by omega : 2 ≤ T + 2)) (le_trans hp_abs hς_le1)
        set m0 : ℝ := (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * Tr * omegaDisp kappa p)
        have hm0_nn : 0 ≤ m0 := by positivity
        have hm1 : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * ((T + 1 : ℕ) : ℝ) * omegaDisp kappa p) =
            m0 * Real.exp (-2 * omegaDisp kappa p) := by
          dsimp [m0, Tr]; push_cast
          rw [mul_assoc ((inp.aZ / (2 * omegaDisp kappa p)) ^ 2), ← Real.exp_add]; congr 2; ring
        have hm2 : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * ((T + 2 : ℕ) : ℝ) * omegaDisp kappa p) =
            m0 * Real.exp (-4 * omegaDisp kappa p) := by
          dsimp [m0, Tr]; push_cast
          rw [mul_assoc ((inp.aZ / (2 * omegaDisp kappa p)) ^ 2), ← Real.exp_add]; congr 2; ring
        have hloc2' : inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 ≤
            (1 + C_loc * Real.exp (-c_loc * Tr)) * (m0 * Real.exp (-4 * omegaDisp kappa p)) := by
          rw [← hm2]
          refine le_trans hloc2.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : Real.exp (-c_loc * ((T + 2 : ℕ) : ℝ)) ≤ Real.exp (-c_loc * Tr) :=
            Real.exp_le_exp.mpr (by dsimp [Tr]; push_cast; linarith [hc_loc_pos])
          nlinarith only [this, hC_loc_pos]
        have hloc1' : m0 * Real.exp (-2 * omegaDisp kappa p) ≤ inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 := by
          rw [← hm1]; exact hloc1.1
        have hexp4 : Real.exp (-4 * omegaDisp kappa p) = Real.exp (-2 * omegaDisp kappa p) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp2E : Real.exp (-2 * E) = Real.exp (-E) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hmain_sq : m0 * Real.exp (-4 * omegaDisp kappa p) - 2 * Real.exp (-E) * (m0 * Real.exp (-2 * omegaDisp kappa p)) +
            Real.exp (-2 * E) * m0 = m0 * (Real.exp (-2 * omegaDisp kappa p) - Real.exp (-E)) ^ 2 := by
          rw [hexp4, hexp2E]; ring
        have hsym_step : sym p ≤ m0 * (Real.exp (-2 * omegaDisp kappa p) - Real.exp (-E)) ^ 2 +
            m0 * M_lin * C_loc * Real.exp (-c_loc * Tr) := by
          dsimp [sym]
          have hom_p_pos : 0 < omegaDisp kappa p := lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le)
          have h1 : Real.exp (-4 * omegaDisp kappa p) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith only [hom_p_pos])
          have h2 : Real.exp (-4 * omegaDisp kappa p) + Real.exp (-2 * E) ≤ M_lin := by
            dsimp [M_lin]; linarith [Real.exp_pos (-E)]
          have ha2 : C_loc * Real.exp (-c_loc * Tr) * (m0 * Real.exp (-4 * omegaDisp kappa p)) +
              Real.exp (-2 * E) * (C_loc * Real.exp (-c_loc * Tr) * m0) ≤
              m0 * M_lin * C_loc * Real.exp (-c_loc * Tr) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m0 * (C_loc * Real.exp (-c_loc * Tr)))
            linarith
          have h0' : Real.exp (-2 * E) * inp.aHat Tr p ^ 2 ≤
              Real.exp (-2 * E) * ((1 + C_loc * Real.exp (-c_loc * Tr)) * m0) :=
            mul_le_mul_of_nonneg_left hloc0.2 (Real.exp_pos (-2 * E)).le
          have h0'' : Real.exp (-2 * E) * inp.aHat Tr p ^ 2 ≤
              Real.exp (-2 * E) * m0 + Real.exp (-2 * E) * (C_loc * Real.exp (-c_loc * Tr) * m0) := by
            have : Real.exp (-2 * E) * ((1 + C_loc * Real.exp (-c_loc * Tr)) * m0) =
                Real.exp (-2 * E) * m0 + Real.exp (-2 * E) * (C_loc * Real.exp (-c_loc * Tr) * m0) := by ring
            linarith only [h0', this]
          have h2'' : inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 ≤
              m0 * Real.exp (-4 * omegaDisp kappa p) +
                C_loc * Real.exp (-c_loc * Tr) * (m0 * Real.exp (-4 * omegaDisp kappa p)) := by
            have : (1 + C_loc * Real.exp (-c_loc * Tr)) * (m0 * Real.exp (-4 * omegaDisp kappa p)) =
                m0 * Real.exp (-4 * omegaDisp kappa p) +
                  C_loc * Real.exp (-c_loc * Tr) * (m0 * Real.exp (-4 * omegaDisp kappa p)) := by ring
            linarith only [hloc2', this]
          have h1' : 2 * Real.exp (-E) * (m0 * Real.exp (-2 * omegaDisp kappa p)) ≤
              2 * Real.exp (-E) * inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 :=
            mul_le_mul_of_nonneg_left hloc1' (by positivity)
          linarith only [h2'', h0'', h1', hmain_sq, ha2]
        -- Bound `m0 ≤ 2 * c_sym_hi * e^{-Tr E}` and `|e^{-2 ω(p)} - e^{-E}| ≤ 2 ς`
        have hom_lip_abs : |omegaDisp kappa p - omegaDisp kappa p0| ≤ |p - p0| := by
          have hpos_sum : 0 < omegaDisp kappa p + omegaDisp kappa p0 :=
            add_pos (lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le))
              (lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le))
          have hdiff : omegaDisp kappa p - omegaDisp kappa p0 =
              (p - p0) * (p + p0) / (omegaDisp kappa p + omegaDisp kappa p0) := by
            rw [eq_div_iff hpos_sum.ne']
            unfold omegaDisp
            have hsq1 : Real.sqrt (kappa ^ 2 + p ^ 2) ^ 2 = kappa ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
            have hsq2 : Real.sqrt (kappa ^ 2 + p0 ^ 2) ^ 2 = kappa ^ 2 + p0 ^ 2 := Real.sq_sqrt (by positivity)
            nlinarith only [hsq1, hsq2]
          rw [hdiff, abs_div, abs_of_pos hpos_sum, div_le_iff₀ hpos_sum, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 : |p| ≤ omegaDisp kappa p := by
            unfold omegaDisp; calc |p| = Real.sqrt (p ^ 2) := (Real.sqrt_sq_eq_abs p).symm
              _ ≤ Real.sqrt (kappa ^ 2 + p ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg kappa])
          have h2 : |p0| ≤ omegaDisp kappa p0 := by
            unfold omegaDisp; calc |p0| = Real.sqrt (p0 ^ 2) := (Real.sqrt_sq_eq_abs p0).symm
              _ ≤ Real.sqrt (kappa ^ 2 + p0 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg kappa])
          exact le_trans (abs_add_le p p0) (add_le_add h1 h2)
        have hm0_le : m0 ≤ 2 * c_sym_hi * Real.exp (-Tr * E) := by
          have hsym_hi : (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 ≤ c_sym_hi := by
            dsimp [c_sym_hi]
            have hom_p_pos : 0 < omegaDisp kappa p := lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le)
            apply pow_le_pow_left₀ (div_nonneg haZ_pos.le (mul_nonneg two_pos.le hom_p_pos.le))
            exact div_le_div_of_nonneg_left haZ_pos.le (by positivity)
              (by linarith [omegaDisp_ge_self hκ_pos.le (p := p)])
          have hexp_hi : Real.exp (-2 * Tr * omegaDisp kappa p) ≤ 2 * Real.exp (-Tr * E) := by
            have h1 : -2 * Tr * omegaDisp kappa p = -Tr * E + 2 * Tr * (omegaDisp kappa p0 - omegaDisp kappa p) := by
              rw [← h2om_p0]; ring
            rw [h1, Real.exp_add]
            have h2 : 2 * Tr * (omegaDisp kappa p0 - omegaDisp kappa p) ≤ 1 / 2 := by
              have hle_diff : omegaDisp kappa p0 - omegaDisp kappa p ≤ ς := by
                have := (abs_le.mp (le_trans hom_lip_abs hp_abs)).1; linarith
              have := mul_le_mul_of_nonneg_left (le_trans hle_diff hς_le_T) (by positivity : 0 ≤ 2 * Tr)
              have h3 : 2 * Tr * (1 / (4 * Tr)) = 1 / 2 := by field_simp [(show 0 < Tr by linarith).ne']; ring
              linarith
            have h3 : Real.exp (2 * Tr * (omegaDisp kappa p0 - omegaDisp kappa p)) ≤ 2 := by
              have hinv : Real.exp (-(1 / 2 : ℝ)) ≥ 1 / 2 := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
              have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
                nlinarith only [hmul, hinv, Real.exp_pos (1 / 2 : ℝ)]
              exact le_trans (Real.exp_le_exp.mpr h2) he12
            have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-Tr * E)).le
            linarith
          calc m0 ≤ c_sym_hi * (2 * Real.exp (-Tr * E)) := mul_le_mul hsym_hi hexp_hi (Real.exp_pos _).le hc_sym_hi_pos.le
            _ = 2 * c_sym_hi * Real.exp (-Tr * E) := by ring
        have hexp_diff_sq : (Real.exp (-2 * omegaDisp kappa p) - Real.exp (-E)) ^ 2 ≤ (2 * ς) ^ 2 := by
          have habs : |Real.exp (-2 * omegaDisp kappa p) - Real.exp (-E)| ≤ 2 * ς := by
            rw [show -2 * omegaDisp kappa p = -(2 * omegaDisp kappa p) by ring]
            have h2om_nn : 0 ≤ 2 * omegaDisp kappa p :=
              mul_nonneg two_pos.le (le_trans hκ_pos.le (omegaDisp_ge_self hκ_pos.le))
            calc |Real.exp (-(2 * omegaDisp kappa p)) - Real.exp (-E)|
                ≤ |2 * omegaDisp kappa p - E| := abs_exp_neg_sub_le h2om_nn hE_pos.le
              _ = 2 * |omegaDisp kappa p - omegaDisp kappa p0| := by
                  rw [← h2om_p0, ← mul_sub, abs_mul, abs_of_pos two_pos]
              _ ≤ 2 * ς := mul_le_mul_of_nonneg_left (le_trans hom_lip_abs hp_abs) two_pos.le
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc sym p ≤ m0 * (Real.exp (-2 * omegaDisp kappa p) - Real.exp (-E)) ^ 2 +
              m0 * M_lin * C_loc * Real.exp (-c_loc * Tr) := hsym_step
          _ ≤ (2 * c_sym_hi * Real.exp (-Tr * E)) * (2 * ς) ^ 2 +
              (2 * c_sym_hi * Real.exp (-Tr * E)) * M_lin * C_loc * Real.exp (-c_loc * Tr) := by
                refine add_le_add (mul_le_mul hm0_le hexp_diff_sq (sq_nonneg _) (by positivity))
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hm0_le hM_lin_pos.le) hC_loc_pos.le) (Real.exp_pos _).le)
          _ = B_in := by dsimp [B_in]; ring
      have hint_in : ∫ p in S_in, sym p * ‖pHat f p‖ ^ 2 ≤ B_in * ∫ p : ℝ, ‖pHat f p‖ ^ 2 := by
        calc ∫ p in S_in, sym p * ‖pHat f p‖ ^ 2
            ≤ ∫ p in S_in, B_in * ‖pHat f p‖ ^ 2 :=
              setIntegral_mono_on hsym_int.integrableOn (hint_f0.const_mul B_in).integrableOn hS_in_meas
                (fun p hp => mul_le_mul_of_nonneg_right (hpt_in p hp) (sq_nonneg _))
          _ = B_in * ∫ p in S_in, ‖pHat f p‖ ^ 2 := integral_const_mul _ _
          _ ≤ B_in * ∫ p : ℝ, ‖pHat f p‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_f0 (ae_of_all _ fun _ => sq_nonneg _))
                (by dsimp [B_in]; positivity)
      calc (1 / (2 * Real.pi)) * (∫ p in S_in, sym p * ‖pHat f p‖ ^ 2)
          ≤ (1 / (2 * Real.pi)) * (B_in * ∫ p : ℝ, ‖pHat f p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hint_in (by positivity)
        _ = B_in * ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat f p‖ ^ 2) := by ring
        _ = B_in * S2 := by rw [hpl0, hf_norm_sq]
        _ < 2 * c_budget * Real.exp (-Tr * E) * S2 := mul_lt_mul_of_pos_right hB_in_lt hS2_pos
    -- Bound on `S_out`: `sym p ≤ M_hi`, so `(1/(2π)) ∫_{S_out} sym * ‖f̂‖^2 ≤ M_hi * (Dχ / (ℓ ς)^2) * S2 < c_budget * e^{-Tr E} * S2`
    have hSout_le : (1 / (2 * Real.pi)) * (∫ p in S_out, sym p * ‖pHat f p‖ ^ 2) <
        c_budget * Real.exp (-Tr * E) * S2 := by
      have hpt_out : ∀ p : ℝ, sym p ≤ M_hi := fun p => by
        have h0 := haHat_glob Tr p hTr_ge2
        have h1 := haHat_glob ((T + 1 : ℕ) : ℝ) p (by exact_mod_cast (by omega : 2 ≤ T + 1))
        have h2 := haHat_glob ((T + 2 : ℕ) : ℝ) p (by exact_mod_cast (by omega : 2 ≤ T + 2))
        have h0sq : inp.aHat Tr p ^ 2 ≤ C_hat ^ 2 * Real.exp (-2 * kappa * Tr) := by
          have h := pow_le_pow_left₀ h0.1 h0.2.1 2
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
            show -kappa * Tr + -kappa * Tr = -2 * kappa * Tr by ring] at h
          exact h
        have h2sq : inp.aHat ((T + 2 : ℕ) : ℝ) p ^ 2 ≤ C_hat ^ 2 * Real.exp (-2 * kappa * Tr) := by
          have h := pow_le_pow_left₀ h2.1 h2.2.1 2
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add] at h
          refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg C_hat))
          dsimp [Tr]; push_cast; linarith only [hκ_pos]
        dsimp [sym, M_hi, M_lin]
        have h1nn : 0 ≤ 2 * Real.exp (-E) * inp.aHat ((T + 1 : ℕ) : ℝ) p ^ 2 := by positivity
        have h0mul := mul_le_mul_of_nonneg_left h0sq (Real.exp_pos (-2 * E)).le
        have hmid_nn : 0 ≤ 2 * Real.exp (-E) * (C_hat ^ 2 * Real.exp (-2 * kappa * Tr)) := by positivity
        linarith only [h0mul, h2sq, h1nn, hmid_nn]
      have hint_out : ∫ p in S_out, sym p * ‖pHat f p‖ ^ 2 ≤ M_hi * ∫ p in S_out, ‖pHat f p‖ ^ 2 := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hsym_int.integrableOn (hint_f0.const_mul M_hi).integrableOn hS_out_meas
          (fun p _ => mul_le_mul_of_nonneg_right (hpt_out p) (sq_nonneg _))
      calc (1 / (2 * Real.pi)) * (∫ p in S_out, sym p * ‖pHat f p‖ ^ 2)
          ≤ M_hi * ((1 / (2 * Real.pi)) * ∫ p in S_out, ‖pHat f p‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_left hint_out (by positivity : 0 ≤ 1 / (2 * Real.pi)); linarith
        _ ≤ M_hi * ((Dχ / (ℓ * ς) ^ 2) * S2) := mul_le_mul_of_nonneg_left htail_mass hM_hi_pos.le
        _ = (M_hi * (Dχ / (ℓ * ς) ^ 2)) * S2 := by ring
        _ < c_budget * Real.exp (-Tr * E) * S2 := mul_lt_mul_of_pos_right hℓ_hi hS2_pos
    linarith
  -- Step C: Bound `|(inp.trialForm u Tk f f).re - (inp.opAT Tk f f).re|` for `Tk ∈ {T, T + 1, T + 2}`
  have hG_diff_A : ∀ (Tk : ℕ), T ≤ Tk → Tk ≤ T + 2 →
      |(inp.trialForm u Tk f f).re - (inp.opAT Tk f f).re| ≤
      (K_u * u + K_r1 * θ ^ 2 + C44 * Real.exp (-5 * kappa * Tr) + K_wt * θ) * S2 := by
    intro Tk hTk_lo hTk_hi
    have hTk_ge2 : 2 ≤ Tk := le_trans hT_ge2 hTk_lo
    have hTk_r_ge2 : (2 : ℝ) ≤ (Tk : ℝ) := by exact_mod_cast hTk_ge2
    have hTk_le : (Tk : ℝ) ≤ Tr + 2 := by dsimp [Tr]; exact_mod_cast hTk_hi
    have hTr_le_Tk : Tr ≤ (Tk : ℝ) := by dsimp [Tr]; exact_mod_cast hTk_lo
    -- (1) `lem_4_4` bound
    have h44_Tk := h44 Tk u r0 r1 f f hTk_ge2 hu_pos
      (le_trans (mul_le_mul_of_nonneg_left hTk_le hC44_pos.le) hr0_C44) hr0_le_r1
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Tk) hTk_le 2) hu_pos.le) huT2_le)
      (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTk_le hu_pos.le) (by linarith [hr0_ge1, hr0_le_r1])) huTr1_le)
      hf_cd.continuous hf_supp hf_cd.continuous hf_supp
    rw [hf_norm_sq, mul_assoc _ (Real.sqrt S2) (Real.sqrt S2), Real.mul_self_sqrt hS2_pos.le] at h44_Tk
    have h44_re : |(inp.trialForm u Tk f f).re -
        ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re)| ≤
        (K_u * u + K_r1 * θ ^ 2 + C44 * Real.exp (-5 * kappa * Tr)) * S2 := by
      have hre_le := Complex.abs_re_le_norm
        (inp.trialForm u Tk f f - (inp.opAT Tk f f - ((u * M0 * (Tk : ℝ) : ℝ) : ℂ) * inp.opATWeight Tk f f))
      have hre_eq : (inp.trialForm u Tk f f - (inp.opAT Tk f f - ((u * M0 * (Tk : ℝ) : ℝ) : ℂ) * inp.opATWeight Tk f f)).re =
          (inp.trialForm u Tk f f).re - ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re) := by
        simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [← hre_eq]
      refine le_trans (le_trans hre_le h44_Tk) ?_
      have hTk2 : (Tk : ℝ) ^ 2 ≤ (Tr + 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Tk) hTk_le 2
      have hur1 : u * r1 ≤ 2 * θ := by have := (le_div_iff₀ hu_pos).mp hr1_le_2theta; linarith
      have hu2r12 : u ^ 2 * r1 ^ 2 ≤ 4 * θ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hur1 2; linarith
      have hexp2 : Real.exp (-2 * kappa * (Tk : ℝ)) ≤ Real.exp (-2 * kappa * Tr) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hTr_le_Tk])
      have hexp5 : Real.exp (-5 * kappa * (Tk : ℝ)) ≤ Real.exp (-5 * kappa * Tr) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hTr_le_Tk])
      have h1 : C44 * ((u * (Tk : ℝ) ^ 2 + u ^ 2 * (Tk : ℝ) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (Tk : ℝ)) +
          Real.exp (-5 * kappa * (Tk : ℝ))) ≤ K_u * u + K_r1 * θ ^ 2 + C44 * Real.exp (-5 * kappa * Tr) := by
        have ha : u * (Tk : ℝ) ^ 2 + u ^ 2 * (Tk : ℝ) ^ 2 * r1 ^ 2 ≤ (Tr + 2) ^ 2 * u + 4 * (Tr + 2) ^ 2 * θ ^ 2 := by
          have : u ^ 2 * (Tk : ℝ) ^ 2 * r1 ^ 2 = (Tk : ℝ) ^ 2 * (u ^ 2 * r1 ^ 2) := by ring
          rw [this]
          have hm1 := mul_le_mul_of_nonneg_left hTk2 hu_pos.le
          have hm2 := mul_le_mul hTk2 hu2r12 (by positivity) (by positivity)
          linarith
        have hb := mul_le_mul ha hexp2 (Real.exp_pos _).le (by positivity)
        have hc := mul_le_mul_of_nonneg_left (add_le_add hb hexp5) hC44_pos.le
        dsimp only [K_u, K_r1]
        linarith
      exact mul_le_mul_of_nonneg_right h1 hS2_pos.le
    -- (2) `u * M0 * Tk * |(inp.opATWeight Tk f f).re| ≤ K_wt * θ * S2`
    have hwt_re : |u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re| ≤ K_wt * θ * S2 := by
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
                have hr_nn : 0 ≤ r := by linarith only [hmem.1, hr0_ge1]
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn, mul_pow]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_nn hmem.2 2) (sq_nonneg _)
              · dsimp [rf]; rw [hf_supp r hmem, mul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
          _ = r1 ^ 2 * S2 := by rw [integral_const_mul, hf_norm_sq]
      have hint_rf0 := integrable_pHat_norm_sq hrf_cd hrf_cs
      have hcont_rf : Continuous (pHat rf) := by
        have : pHat rf = fun p => 𝓕 (hrf_cs.toSchwartzMap hrf_cd) (p / (2 * Real.pi)) :=
          funext (fun p => pHat_eq_fourier rf p)
        rw [this]; exact (𝓕 (hrf_cs.toSchwartzMap hrf_cd)).continuous.comp (continuous_id.div_const _)
      have hcont_f : Continuous (pHat f) := by
        have : pHat f = fun p => 𝓕 (hf_cs.toSchwartzMap hf_cd) (p / (2 * Real.pi)) :=
          funext (fun p => pHat_eq_fourier f p)
        rw [this]; exact (𝓕 (hf_cs.toSchwartzMap hf_cd)).continuous.comp (continuous_id.div_const _)
      have hcs_int : Integrable (fun p : ℝ => |‖pHat rf p‖ * ‖pHat f p‖|) volume := by
        refine ((hint_rf0.add hint_f0).const_mul (1 / 2 : ℝ)).mono'
          (hcont_rf.norm.mul hcont_f.norm).abs.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        dsimp only [Pi.add_apply]
        nlinarith only [sq_nonneg (‖pHat rf p‖ - ‖pHat f p‖)]
      have hcs := real_cauchy_schwarz_integral hint_rf0 hint_f0 hcs_int
      have hprod_int : Integrable (fun p : ℝ => inp.aHat (Tk : ℝ) p ^ 2 *
          (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)) volume := by
        have hcont_w : Continuous (fun p : ℝ => 2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re) :=
          continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hcont_rf).mul hcont_f))
        refine (hcs_int.const_mul (2 * (C_hat * Real.exp (-kappa * (Tk : ℝ))) ^ 2)).mono'
          (((aHat_continuous inp hTk_r_ge2).pow 2).measurable.aestronglyMeasurable.mul
            hcont_w.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
        have hb := haHat_glob (Tk : ℝ) p hTk_r_ge2
        have h2a : |(2 : ℝ)| = 2 := abs_of_pos two_pos
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul (2 : ℝ), h2a,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hre : |(starRingEnd ℂ (pHat rf p) * pHat f p).re| ≤ ‖pHat rf p‖ * ‖pHat f p‖ := by
          calc _ ≤ ‖starRingEnd ℂ (pHat rf p) * pHat f p‖ := Complex.abs_re_le_norm _
            _ = ‖pHat rf p‖ * ‖pHat f p‖ := by rw [norm_mul, Complex.norm_conj]
        have hsq := pow_le_pow_left₀ hb.1 hb.2.1 2
        calc inp.aHat (Tk : ℝ) p ^ 2 * (2 * |(starRingEnd ℂ (pHat rf p) * pHat f p).re|)
            ≤ (C_hat * Real.exp (-kappa * (Tk : ℝ))) ^ 2 * (2 * (‖pHat rf p‖ * ‖pHat f p‖)) :=
              mul_le_mul hsq (mul_le_mul_of_nonneg_left hre two_pos.le) (by positivity) (sq_nonneg _)
          _ = 2 * (C_hat * Real.exp (-kappa * (Tk : ℝ))) ^ 2 * (‖pHat rf p‖ * ‖pHat f p‖) := by ring
      have hint_abs : |∫ p : ℝ, inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)| ≤
          2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr) *
            (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) * Real.sqrt (∫ p : ℝ, ‖pHat f p‖ ^ 2)) := by
        refine le_trans abs_integral_le_integral_abs ?_
        have hle1 : ∫ p : ℝ, |inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)| ≤
            ∫ p : ℝ, (2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr)) * |‖pHat rf p‖ * ‖pHat f p‖| := by
          refine integral_mono hprod_int.abs (hcs_int.const_mul _) (fun p => ?_)
          have hb := haHat_glob (Tk : ℝ) p hTk_r_ge2
          have hsq : inp.aHat (Tk : ℝ) p ^ 2 ≤ C_hat ^ 2 * Real.exp (-2 * kappa * Tr) := by
            have := pow_le_pow_left₀ hb.1 hb.2.1 2
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add] at this
            refine le_trans this (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hκ_pos, hTr_le_Tk])) (sq_nonneg C_hat))
          have hre : |(starRingEnd ℂ (pHat rf p) * pHat f p).re| ≤ ‖pHat rf p‖ * ‖pHat f p‖ := by
            calc _ ≤ ‖starRingEnd ℂ (pHat rf p) * pHat f p‖ := Complex.abs_re_le_norm _
              _ = ‖pHat rf p‖ * ‖pHat f p‖ := by rw [norm_mul, Complex.norm_conj]
          have h2a : |(2 : ℝ)| = 2 := abs_of_pos two_pos
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul (2 : ℝ), h2a,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          calc inp.aHat (Tk : ℝ) p ^ 2 * (2 * |(starRingEnd ℂ (pHat rf p) * pHat f p).re|)
              ≤ (C_hat ^ 2 * Real.exp (-2 * kappa * Tr)) * (2 * (‖pHat rf p‖ * ‖pHat f p‖)) :=
                mul_le_mul hsq (mul_le_mul_of_nonneg_left hre two_pos.le) (by positivity) (by positivity)
            _ = 2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr) * (‖pHat rf p‖ * ‖pHat f p‖) := by ring
        rw [integral_const_mul] at hle1
        exact le_trans hle1 (mul_le_mul_of_nonneg_left hcs (by positivity))
      have h2pi_cs : (1 / (2 * Real.pi)) * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) * Real.sqrt (∫ p : ℝ, ‖pHat f p‖ ^ 2)) ≤
          r1 * S2 := by
        have hsq : Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (1 / (2 * Real.pi)) = 1 / (2 * Real.pi) :=
          Real.mul_self_sqrt (by positivity)
        have hl : (1 / (2 * Real.pi)) * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) * Real.sqrt (∫ p : ℝ, ‖pHat f p‖ ^ 2)) =
            Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat rf p‖ ^ 2) *
            Real.sqrt ((1 / (2 * Real.pi)) * ∫ p : ℝ, ‖pHat f p‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          calc (1 / (2 * Real.pi)) * _ = (Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (1 / (2 * Real.pi))) * _ := by rw [hsq]
            _ = _ := by ring
        rw [hl, plancherel_norm_sq hrf_cd hrf_cs, hpl0, hf_norm_sq]
        have hr1_nn : 0 ≤ r1 := by linarith [hr0_ge1, hr0_le_r1]
        have h1 : Real.sqrt (∫ r : ℝ, ‖rf r‖ ^ 2) ≤ r1 * Real.sqrt S2 := by
          calc Real.sqrt (∫ r : ℝ, ‖rf r‖ ^ 2) ≤ Real.sqrt (r1 ^ 2 * S2) := Real.sqrt_le_sqrt hrf_norm
            _ = r1 * Real.sqrt S2 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr1_nn]
        calc Real.sqrt (∫ r : ℝ, ‖rf r‖ ^ 2) * Real.sqrt S2
            ≤ (r1 * Real.sqrt S2) * Real.sqrt S2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = r1 * (Real.sqrt S2 * Real.sqrt S2) := by ring
          _ = r1 * S2 := by rw [Real.mul_self_sqrt hS2_pos.le]
      have hur1 : u * r1 ≤ 2 * θ := by have := (le_div_iff₀ hu_pos).mp hr1_le_2theta; linarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u * M0 * (Tk : ℝ)),
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      calc u * M0 * (Tk : ℝ) * ((1 / (2 * Real.pi)) * |∫ p : ℝ, inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)|)
          ≤ u * M0 * (Tr + 2) * (2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr) * (r1 * S2)) := by
            have h1 := mul_le_mul_of_nonneg_left hint_abs (by positivity : 0 ≤ 1 / (2 * Real.pi))
            have h2 : (1 / (2 * Real.pi)) * |∫ p : ℝ, inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)| ≤
                2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr) * (r1 * S2) := by
              calc (1 / (2 * Real.pi)) * |∫ p : ℝ, inp.aHat (Tk : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat rf p) * pHat f p).re)|
                  ≤ 2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr) *
                    ((1 / (2 * Real.pi)) * (Real.sqrt (∫ p : ℝ, ‖pHat rf p‖ ^ 2) * Real.sqrt (∫ p : ℝ, ‖pHat f p‖ ^ 2))) := by linarith only [h1]
                _ ≤ 2 * C_hat ^ 2 * Real.exp (-2 * kappa * Tr) * (r1 * S2) :=
                    mul_le_mul_of_nonneg_left h2pi_cs (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hTk_le (by positivity)) h2 (by positivity) (by positivity)
        _ = (2 * M0 * (Tr + 2) * C_hat ^ 2 * Real.exp (-2 * kappa * Tr)) * (u * r1) * S2 := by ring
        _ ≤ (2 * M0 * (Tr + 2) * C_hat ^ 2 * Real.exp (-2 * kappa * Tr)) * (2 * θ) * S2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hur1 (by positivity)) hS2_pos.le
        _ = K_wt * θ * S2 := by dsimp [K_wt]; ring
    have hid : (inp.trialForm u Tk f f).re - (inp.opAT Tk f f).re =
        ((inp.trialForm u Tk f f).re - ((inp.opAT Tk f f).re - u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re)) -
        (u * M0 * (Tk : ℝ) * (inp.opATWeight Tk f f).re) := by ring
    rw [hid]
    exact le_trans (abs_sub _ _) (by linarith)
  -- Step D: Conclude `G_{T+2} - 2 e^{-E} G_{T+1} + e^{-2E} G_T < ε^2 G_T`!
  set Err_G : ℝ := K_u * u + K_r1 * θ ^ 2 + C44 * Real.exp (-5 * kappa * Tr) + K_wt * θ
  have hErr_G_lo : Err_G < (c_low / 2) * Real.exp (-Tr * E) := by
    have hexp5 : Real.exp (-5 * kappa * Tr) = Real.exp (-(5 * kappa - E) * Tr) * Real.exp (-Tr * E) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5k_eq : C44 * Real.exp (-5 * kappa * Tr) = (C44 * Real.exp (-(5 * kappa - E) * Tr)) * Real.exp (-Tr * E) := by
      rw [hexp5]; ring
    have h5k_lt : C44 * Real.exp (-5 * kappa * Tr) < (c_low / 8) * Real.exp (-Tr * E) := by
      rw [h5k_eq, hTr_eq]
      exact mul_lt_mul_of_pos_right hT_5k_lo (Real.exp_pos _)
    dsimp [Err_G]; linarith only [hu_err_lo, hθ_r1_lo, h5k_lt, hθ_wt_lo]
  have hErr_G_bud : M_lin * Err_G < 4 * c_budget * Real.exp (-Tr * E) := by
    have hexp5 : Real.exp (-5 * kappa * Tr) = Real.exp (-(5 * kappa - E) * Tr) * Real.exp (-Tr * E) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5k_eq : M_lin * (C44 * Real.exp (-5 * kappa * Tr)) =
        (M_lin * C44 * Real.exp (-(5 * kappa - E) * Tr)) * Real.exp (-Tr * E) := by
      rw [hexp5]; ring
    have h5k_lt : M_lin * (C44 * Real.exp (-5 * kappa * Tr)) < c_budget * Real.exp (-Tr * E) := by
      rw [h5k_eq, hTr_eq]
      exact mul_lt_mul_of_pos_right hT_5k (Real.exp_pos _)
    dsimp [Err_G]
    linarith only [hθ_wt, hθ_r1, hu_err_bud, h5k_lt]
  have hG0 := hG_diff_A T le_rfl (by omega)
  have hG1 := hG_diff_A (T + 1) (by omega) (by omega)
  have hG2 := hG_diff_A (T + 2) (by omega) le_rfl
  have hGT_lower : (c_low / 2) * Real.exp (-Tr * E) * S2 < (inp.trialForm u T f f).re := by
    have h1 := (abs_le.mp hG0).1
    have h2 := mul_lt_mul_of_pos_right hErr_G_lo hS2_pos
    dsimp [Err_G] at h2; linarith
  have hG_comb_upper :
      (inp.trialForm u (T + 2) f f).re - 2 * Real.exp (-E) * (inp.trialForm u (T + 1) f f).re +
        Real.exp (-2 * E) * (inp.trialForm u T f f).re <
      7 * c_budget * Real.exp (-Tr * E) * S2 := by
    have h0' := (abs_le.mp hG0).2
    have h1' := (abs_le.mp hG1).1
    have h2' := (abs_le.mp hG2).2
    have hdiff_le : ((inp.trialForm u (T + 2) f f).re - 2 * Real.exp (-E) * (inp.trialForm u (T + 1) f f).re +
        Real.exp (-2 * E) * (inp.trialForm u T f f).re) -
        ((inp.opAT (T + 2) f f).re - 2 * Real.exp (-E) * (inp.opAT (T + 1) f f).re +
          Real.exp (-2 * E) * (inp.opAT T f f).re) ≤ M_lin * Err_G * S2 := by
      have ha := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 * Real.exp (-E))
      have hb := mul_le_mul_of_nonneg_left h0' (Real.exp_pos (-2 * E)).le
      dsimp [M_lin, Err_G] at *; linarith
    have hbud := mul_lt_mul_of_pos_right hErr_G_bud hS2_pos
    linarith
  have hrhs_ge : 8 * c_budget * Real.exp (-Tr * E) * S2 = ε ^ 2 * ((c_low / 2) * Real.exp (-Tr * E) * S2) := by
    dsimp [c_budget]; ring
  have hrhs_lt : 8 * c_budget * Real.exp (-Tr * E) * S2 < ε ^ 2 * (inp.trialForm u T f f).re := by
    rw [hrhs_ge]
    exact mul_lt_mul_of_pos_left hGT_lower (sq_pos_of_pos hε_pos)
  have hc_bud_pos' : 0 < c_budget * Real.exp (-Tr * E) * S2 := by positivity
  dsimp [T] at hG_comb_upper hrhs_lt ⊢
  linarith


end IsingWeakFieldParticles
