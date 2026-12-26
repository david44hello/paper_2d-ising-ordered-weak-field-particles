-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import IsingWeakFieldParticles.Proofs.Sec3Bridges
public import IsingWeakFieldParticles.Proofs.Sec4Schur
public import IsingWeakFieldParticles.Proofs.Sec4Columns
public import IsingWeakFieldParticles.Proofs.Sec4Cells
public import IsingWeakFieldParticles.Proofs.Sec4RowData

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.3. From the uniform trapezoid estimate to the matrix estimate

We use Proposition 4.2 with b = 6. The proof bounds both Schur integrals in
three regions and applies the lattice-to-continuum estimate of Sec4Schur.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles

private lemma integral_le_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) (hg : Integrable g μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hle
  · rw [integral_undef hf]
    exact integral_nonneg (fun x => le_trans (hf_nn x) (hle x))

private lemma integral_exp_neg_abs_le {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, Real.exp (-c * |y|) ≤ 2 / c := by
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [ae_eq_univ]
    have hcpl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = {0} := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        Set.mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
    rw [hcpl]; exact measure_singleton 0
  have hint := integrable_exp_neg_abs hc
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hIio : ∫ y in Set.Iio (0 : ℝ), Real.exp (-c * |y|) = ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * |y|) := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun y : ℝ => Real.exp (-c * |y|))
    simp only [neg_zero, abs_neg] at hneg
    exact hneg.symm
  rw [hIio, ← two_mul]
  have hIoi : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * |y|) = 1 / c := by
    have hcongr : Set.EqOn (fun y : ℝ => Real.exp (-c * |y|)) (fun y : ℝ => Real.exp (-c * y)) (Set.Ioi (0 : ℝ)) :=
      fun y hy => by dsimp only; rw [abs_of_pos (Set.mem_Ioi.mp hy)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_exp_mul_Ioi (by linarith : -c < 0) 0]
    simp [div_eq_mul_inv]
  rw [hIoi]
  exact le_of_eq (by ring)

/-- The uniform trapezoid estimate needed at a fixed displacement factor. -/
def TrapezoidEstimate (b : ℝ) : Prop :=
    ∃ C c0 : ℝ, 0 < C ∧ 0 < c0 ∧
      ∀ (T r₁ u : ℝ),
        2 ≤ T → 1 ≤ r₁ →
        0 < u → u ≤ 1 → u * T ^ 2 ≤ c0 →
        ∀ᶠ (R : ℕ) in atTop, ∀ (r r' a : ℝ),
          1 ≤ r → r ≤ r₁ → 1 ≤ r' → r' ≤ r₁ →
          |a - (r' - r) / 2| ≤ b * T → |a + (r' - r) / 2| ≤ b * T →
          u * trapezoidArea T r r' ≤ 1 →
          |qTrapezoid R u T r r' a -
            (1 - 2 * u * M0 * trapezoidArea T r r') * qTrapezoid R 0 T r r' a| ≤
            C * (u * T ^ 2 + u ^ 2 * trapezoidArea T r r' ^ 2) * qTrapezoid R 0 T r r' a

set_option maxHeartbeats 2200000 in
/-- Deduction of the matrix bound from the uniform field estimate and trial-state inputs. -/
theorem matrix_of_trapezoid {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) (hfield : TrapezoidEstimate 6) :
    ∃ C c0 : ℝ, 0 < C ∧ 0 < c0 ∧
      ∀ (T : ℕ) (u r0 r1 : ℝ) (f g : ℝ → ℂ),
        2 ≤ T → 0 < u → C * (T : ℝ) ≤ r0 → r0 ≤ r1 →
        u * (T : ℝ) ^ 2 ≤ c0 → u * (T : ℝ) * r1 ≤ c0 →
        Continuous f → (∀ r, r ∉ Set.Icc r0 r1 → f r = 0) →
        Continuous g → (∀ r, r ∉ Set.Icc r0 r1 → g r = 0) →
        ‖inp.trialForm u T f g -
          (inp.opAT T f g - ((u * M0 * (T : ℝ) : ℝ) : ℂ) * inp.opATWeight T f g)‖ ≤
          C * ((u * (T : ℝ) ^ 2 + u ^ 2 * (T : ℝ) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (T : ℝ)) +
            Real.exp (-5 * kappa * (T : ℝ))) *
          Real.sqrt (∫ r : ℝ, ‖f r‖ ^ 2) * Real.sqrt (∫ r : ℝ, ‖g r‖ ^ 2) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  obtain ⟨C42, c42, hC42_pos, hc42_pos, h42⟩ := hfield
  obtain ⟨Clim, hClim_pos, haLim⟩ := (aLimit_bounds inp).1
  obtain ⟨Ca, ca, hCa_pos, hca_pos, haLat_dec_ev⟩ := aLat_decay_thm inp
  obtain ⟨ν, Ccol, hν, hCcol_pos, hcol_far⟩ := Columns.column_decay inp inp.dual_row_four
  let Ccol' : ℝ := 12
  have hCcol'_ge1 : 1 ≤ Ccol' := by norm_num [Ccol']
  set c0 : ℝ := min (1 / 2 : ℝ) c42
  have hc0_pos : 0 < c0 := lt_min (by norm_num) hc42_pos
  set Ccut : ℝ := max Ccol' 14
  have hCcut_ge1 : 1 ≤ Ccut := le_trans hCcol'_ge1 (le_max_left _ _)
  have hCcut_geCcol' : Ccol' ≤ Ccut := le_max_left _ _
  set γ : ℝ := min (ν / 2) ca
  have hγ_pos : 0 < γ := lt_min (half_pos hν) hca_pos
  set M_fac : ℝ := 1 + 2 * M0
  have hM_fac_pos : 0 < M_fac := by positivity
  -- Constant bounds for the 4 factorized Schur terms
  set K_near : ℝ := C42 * (4 * Clim ^ 2) * (8 * Real.pi / kappa)
  set K_int_a : ℝ := (1 + M_fac) * (4 * Clim ^ 2) * ((12 / kappa) * (24 / kappa))
  set K_small : ℝ := (C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca) * (2 / ca))
  set K_far : ℝ := (Ccol + M_fac * Ca ^ 2) * (4 / γ) * (2 / (γ * Ccut))
  set C_r0 : ℝ := max 1 (max (5 * kappa / ca) (5 * kappa / (γ * Ccut)))
  set C : ℝ := max C_r0 (max K_near (K_int_a + K_small + K_far) + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, c0, hC_pos, hc0_pos, ?_⟩
  intro T u r0 r1 f g hT hu0 hr0_ge hr01 huT2 huTr1 hf_cont hf_supp hg_cont hg_supp
  set Tr : ℝ := (T : ℝ)
  have hTr_ge2 : 2 ≤ Tr := by dsimp [Tr]; exact_mod_cast hT
  have hTr_pos : 0 < Tr := by linarith
  have hr0_ge1 : 1 ≤ r0 := by
    have h1 : C_r0 ≤ C := le_max_left _ _
    have h2 : 1 ≤ C_r0 := le_max_left _ _
    nlinarith
  have hr1_ge1 : 1 ≤ r1 := le_trans hr0_ge1 hr01
  have hu_le1 : u ≤ 1 := by
    have hc0_half : c0 ≤ 1 / 2 := min_le_left _ _
    have : u * Tr ^ 2 ≤ 1 / 2 := le_trans huT2 hc0_half
    nlinarith
  have huT2_42 : u * Tr ^ 2 ≤ c42 := le_trans huT2 (min_le_right _ _)
  set B : ℝ := C * ((u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * Tr) +
    Real.exp (-5 * kappa * Tr))
  have hB_nn : 0 ≤ B := by positivity
  have hZ : 0 < inp.aZ := by rw [inp.aZ_eq]; positivity
  refine trialForm_schur_limit_thm inp.aZ inp.aKappaPrime inp.aTildeRho hZ
    inp.aKappaPrime_gt inp.aTildeRho_supp inp.aTildeRho_fin (dualSample inp.dualPair)
    (fun R t _ _ _ hy hx ha => measurable_dualSample inp.dualPair R t hy hx ha)
    (aLat_decay_thm inp) inp.aLat_tendsto_aLimit
    (fun R t s s' a hR ht hs hs' =>
      (inp.lebowitz_four_bound R t s s' a hR (by linarith only [ht]) hs hs').2)
    inp.kadanoff_ceva_single hν ⟨Ccol, Ccol', hCcol_pos, hCcol'_ge1, hcol_far⟩
    inp.trialForm (TrialCells.integral_limit inp inp.trial_common)
    T u r0 r1 B f g hT hu0 hr0_ge1 hr01 hB_nn
    hf_cont hf_supp hg_cont hg_supp ?_
  -- Uniformly large `R`: both `prop_4_2_uniform` (at `b = 6`) and `aLat_tendsto_aLimit` on `M_int` hold!
  set M_int : ℝ := max (6 * Tr) ((Ccut + 1) * (2 * r1))
  have hM_int_pos : 0 < M_int := by positivity
  have hR_42 := h42 Tr r1 u hTr_ge2 hr1_ge1 hu0 hu_le1 huT2_42
  have hR_aLat := aLat_tendsto_aLimit_strip inp Tr M_int hTr_ge2 hM_int_pos
  filter_upwards [eventually_ge_atTop (1 : ℕ), hR_42, hR_aLat, haLat_dec_ev, hcol_far] with R hR h42_R haLat_R haLat_dec_R hcol_R
  -- Symmetric kernel bound: for any `r, r' ∈ [r0, r1]` and any `a : ℝ`, bound `|ΔK_R(r, r', a)|`
  let ΔK : ℝ → ℝ → ℝ → ℝ := fun r r' a =>
    |(qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r') -
      dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
        (1 - 2 * u * M0 * trapezoidArea Tr r r')|
  have hsymm_bound : ∀ r r' : ℝ, r ∈ Set.Icc r0 r1 → r' ∈ Set.Icc r0 r1 →
      ∀ a : ℝ,
        ΔK r r' a ≤
          (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
            Real.exp (-2 * kappa * Tr)) *
            (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) +
          ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) *
            (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|)) +
          ((C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))) *
            (Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a) +
          ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
            Real.exp (-(γ / 2) * |a|) := by
    intro r r' hr_mem hr'_mem a
    have hr1_lo : 1 ≤ r := le_trans hr0_ge1 hr_mem.1
    have hr'1_lo : 1 ≤ r' := le_trans hr0_ge1 hr'_mem.1
    have huS_le1 : u * trapezoidArea Tr r r' ≤ 1 := by
      unfold trapezoidArea
      have h1 : (Tr / 2) * (r + r') ≤ Tr * r1 := by nlinarith [hr_mem.2, hr'_mem.2]
      have h2 : u * ((Tr / 2) * (r + r')) ≤ u * (Tr * r1) := mul_le_mul_of_nonneg_left h1 hu0.le
      have hc0_half : c0 ≤ 1 / 2 := min_le_left _ _
      have h3 : u * Tr * r1 ≤ 1 / 2 := le_trans huTr1 hc0_half
      linarith
    have hfac_abs : |1 - 2 * u * M0 * trapezoidArea Tr r r'| ≤ M_fac := by
      have hS_nn : 0 ≤ trapezoidArea Tr r r' := by unfold trapezoidArea; positivity
      have huM0S_nn : 0 ≤ u * M0 * trapezoidArea Tr r r' := by positivity
      rw [abs_le]; dsimp [M_fac]; constructor <;> nlinarith
    have huS2 : u ^ 2 * trapezoidArea Tr r r' ^ 2 ≤ u ^ 2 * Tr ^ 2 * r1 ^ 2 := by
      have h1 : trapezoidArea Tr r r' ≤ Tr * r1 := by unfold trapezoidArea; nlinarith [hr_mem.2, hr'_mem.2]
      have h2 : trapezoidArea Tr r r' ^ 2 ≤ (Tr * r1) ^ 2 :=
        pow_le_pow_left₀ (by unfold trapezoidArea; positivity) h1 2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg u)
      linarith [show u ^ 2 * (Tr * r1) ^ 2 = u ^ 2 * Tr ^ 2 * r1 ^ 2 by ring]
    have hT_rpow : Tr ^ (-(1 / 2 : ℝ)) * Tr ^ (-(1 / 2 : ℝ)) = Tr ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hTr_pos]; norm_num
    -- Common bound on `a12 * a34 + a14 * a23 + dSingle * dSingle ≤ 3 * Ca^2 * exp(-ca * (r + r'))`
    have hsmall_terms :
        dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 +
        dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a +
        dSingle R u r * dSingle R u r' ≤ 3 * Ca ^ 2 * Real.exp (-ca * (r + r')) := by
      have ha12 := haLat_dec_R 0 r (-r / 2) 0 (by rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]; linarith)
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)] at ha12
      have ha34 := haLat_dec_R 0 r' (-r' / 2) 0 (by rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]; linarith)
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)] at ha34
      have h1234 : dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 ≤ Ca ^ 2 * Real.exp (-ca * (r + r')) := by
        calc dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0
            ≤ (Ca * Real.exp (-ca * r)) * (Ca * Real.exp (-ca * r')) :=
              mul_le_mul ha12.2 ha34.2 ha34.1 (by positivity)
          _ = Ca ^ 2 * Real.exp (-ca * (r + r')) := by
              rw [show (Ca * Real.exp (-ca * r)) * (Ca * Real.exp (-ca * r')) =
                Ca ^ 2 * (Real.exp (-ca * r) * Real.exp (-ca * r')) by ring, ← Real.exp_add]; congr 2; ring
      have ha14 := haLat_dec_R Tr (a + (r' + r) / 2) (-r / 2) a
        (le_trans (by linarith : (1 / 2 : ℝ) ≤ Tr) (by calc Tr = Real.sqrt (Tr ^ 2) := (Real.sqrt_sq hTr_pos.le).symm
          _ ≤ Real.sqrt (Tr ^ 2 + (a + (r' + r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
      have ha23 := haLat_dec_R Tr (a - (r' + r) / 2) (r / 2) a
        (le_trans (by linarith : (1 / 2 : ℝ) ≤ Tr) (by calc Tr = Real.sqrt (Tr ^ 2) := (Real.sqrt_sq hTr_pos.le).symm
          _ ≤ Real.sqrt (Tr ^ 2 + (a - (r' + r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
      have h1423 : dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a ≤
          Ca ^ 2 * Real.exp (-ca * (r + r')) := by
        have hsum_ge : r + r' ≤ Real.sqrt (Tr ^ 2 + (a + (r' + r) / 2) ^ 2) +
            Real.sqrt (Tr ^ 2 + (a - (r' + r) / 2) ^ 2) := by
          have h1 : |a + (r' + r) / 2| ≤ Real.sqrt (Tr ^ 2 + (a + (r' + r) / 2) ^ 2) := by
            calc |a + (r' + r) / 2| = Real.sqrt ((a + (r' + r) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt (Tr ^ 2 + (a + (r' + r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          have h2 : |a - (r' + r) / 2| ≤ Real.sqrt (Tr ^ 2 + (a - (r' + r) / 2) ^ 2) := by
            calc |a - (r' + r) / 2| = Real.sqrt ((a - (r' + r) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt (Tr ^ 2 + (a - (r' + r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          have htri : r + r' ≤ |a + (r' + r) / 2| + |a - (r' + r) / 2| := by
            have h1' := le_abs_self (a + (r' + r) / 2)
            have h2' := neg_le_abs (a - (r' + r) / 2)
            linarith
          linarith
        calc dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a
            ≤ (Ca * Real.exp (-ca * Real.sqrt (Tr ^ 2 + (a + (r' + r) / 2) ^ 2))) *
              (Ca * Real.exp (-ca * Real.sqrt (Tr ^ 2 + (a - (r' + r) / 2) ^ 2))) :=
              mul_le_mul ha14.2 ha23.2 ha23.1 (by positivity)
          _ = Ca ^ 2 * Real.exp (-ca * (Real.sqrt (Tr ^ 2 + (a + (r' + r) / 2) ^ 2) +
                Real.sqrt (Tr ^ 2 + (a - (r' + r) / 2) ^ 2))) := by
              rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]; congr 2; ring
          _ ≤ Ca ^ 2 * Real.exp (-ca * (r + r')) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                have := mul_le_mul_of_nonneg_left hsum_ge hca_pos.le; linarith)) (sq_nonneg Ca)
      have hd1 := dSingle_le_aLat_thm inp R u r hR hu0.le hr1_lo
      have hd2 := dSingle_le_aLat_thm inp R u r' hR hu0.le hr'1_lo
      have hd12 : dSingle R u r * dSingle R u r' ≤ Ca ^ 2 * Real.exp (-ca * (r + r')) :=
        le_trans (mul_le_mul hd1.2 hd2.2 hd2.1 (le_trans hd1.1 hd1.2)) h1234
      linarith
    have hT1_nn : 0 ≤ (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
        Real.exp (-2 * kappa * Tr)) *
        (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) := by positivity
    have hT2_nn : 0 ≤ ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) *
        (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|)) := by positivity
    have hT3_nn : 0 ≤ ((C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))) *
        (Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a) := by
      refine mul_nonneg (by positivity) ?_
      by_cases ha : a ∈ Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))
      · rw [Set.indicator_of_mem ha]; exact zero_le_one
      · rw [Set.indicator_of_notMem ha]
    have hT4_nn : 0 ≤ ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
        Real.exp (-(γ / 2) * |a|) := by positivity
    -- Case split on `|a| ≥ Ccut * (r + r')` vs `<`
    by_cases hfar : Ccut * (r + r') ≤ |a|
    · -- Regime 3: Far (`|a| ≥ Ccut * (r + r')`)
      have hcol := hcol_R u Tr r r' a hu0.le hr1_lo hr'1_lo
        (le_trans (mul_le_mul_of_nonneg_right hCcut_geCcol' (by linarith)) hfar)
      have ha13 := haLat_dec_R Tr (a - (r' - r) / 2) (-r / 2) a
        (le_trans (by linarith : (1 / 2 : ℝ) ≤ Tr) (by calc Tr = Real.sqrt (Tr ^ 2) := (Real.sqrt_sq hTr_pos.le).symm
          _ ≤ Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
      have ha24 := haLat_dec_R Tr (a + (r' - r) / 2) (r / 2) a
        (le_trans (by linarith : (1 / 2 : ℝ) ≤ Tr) (by calc Tr = Real.sqrt (Tr ^ 2) := (Real.sqrt_sq hTr_pos.le).symm
          _ ≤ Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))
      have ha1324 : |dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
          (1 - 2 * u * M0 * trapezoidArea Tr r r')| ≤ M_fac * Ca ^ 2 * Real.exp (-γ * |a|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha13.1, abs_of_nonneg ha24.1]
        have hsum_ge : |a| ≤ Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) +
            Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := by
          have h1 : |a - (r' - r) / 2| ≤ Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) := by
            calc |a - (r' - r) / 2| = Real.sqrt ((a - (r' - r) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          have h2 : |a + (r' - r) / 2| ≤ Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := by
            calc |a + (r' - r) / 2| = Real.sqrt ((a + (r' - r) / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          have htri : 2 * |a| ≤ |a - (r' - r) / 2| + |a + (r' - r) / 2| := by
            have := abs_add_le (a - (r' - r) / 2) (a + (r' - r) / 2)
            rw [show a - (r' - r) / 2 + (a + (r' - r) / 2) = 2 * a by ring, abs_mul, abs_of_pos two_pos] at this
            exact this
          linarith [abs_nonneg a]
        have hprod : dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a ≤
            Ca ^ 2 * Real.exp (-γ * |a|) := by
          calc dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a
              ≤ (Ca * Real.exp (-ca * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2))) *
                (Ca * Real.exp (-ca * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2))) :=
                mul_le_mul ha13.2 ha24.2 ha24.1 (by positivity)
            _ = Ca ^ 2 * Real.exp (-ca * (Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) +
                  Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2))) := by
                rw [mul_mul_mul_comm, ← sq, ← Real.exp_add]; congr 2; ring
            _ ≤ Ca ^ 2 * Real.exp (-γ * |a|) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                  have h1 : γ * |a| ≤ ca * |a| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg a)
                  have h2 : ca * |a| ≤ ca * (Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) +
                    Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2)) := mul_le_mul_of_nonneg_left hsum_ge hca_pos.le
                  linarith))
                  (sq_nonneg Ca)
        calc dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
              |1 - 2 * u * M0 * trapezoidArea Tr r r'|
            ≤ (Ca ^ 2 * Real.exp (-γ * |a|)) * M_fac :=
              mul_le_mul hprod hfac_abs (abs_nonneg _) (by positivity)
          _ = M_fac * Ca ^ 2 * Real.exp (-γ * |a|) := by ring
      have hcol' : |qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r'| ≤
          Ccol * Real.exp (-γ * |a|) := by
        calc |qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r'|
            ≤ Ccol * Real.exp (-ν * |a| / 2) := hcol
          _ ≤ Ccol * Real.exp (-γ * |a|) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCcol_pos.le
              have := mul_le_mul_of_nonneg_right (min_le_left (ν / 2) ca) (abs_nonneg a)
              linarith
      have htri : ΔK r r' a ≤ (Ccol + M_fac * Ca ^ 2) * Real.exp (-γ * |a|) := by
        dsimp [ΔK]
        have := abs_sub (qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r')
          (dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
            (1 - 2 * u * M0 * trapezoidArea Tr r r'))
        linarith
      have hsplit_exp : Real.exp (-γ * |a|) ≤
          Real.exp (-(γ / 2) * Ccut * (r + r')) * Real.exp (-(γ / 2) * |a|) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ γ / 2)
        linarith
      have h4_le : ΔK r r' a ≤ ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
          Real.exp (-(γ / 2) * |a|) := by
        calc ΔK r r' a ≤ (Ccol + M_fac * Ca ^ 2) * Real.exp (-γ * |a|) := htri
          _ ≤ (Ccol + M_fac * Ca ^ 2) * (Real.exp (-(γ / 2) * Ccut * (r + r')) * Real.exp (-(γ / 2) * |a|)) :=
              mul_le_mul_of_nonneg_left hsplit_exp (by positivity)
          _ = _ := by ring
      linarith
    · -- `|a| < Ccut * (r + r')`: indicator equals `1`, and `|a ± (r'-r)/2| ≤ M_int`
      push Not at hfar
      have ha_mem_Ioo : a ∈ Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r')) := abs_lt.mp hfar
      have hind1 : Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a = 1 :=
        Set.indicator_of_mem ha_mem_Ioo _
      have hrr'_le : r + r' ≤ 2 * r1 := by linarith [hr_mem.2, hr'_mem.2]
      have hCcut_sum : (Ccut + 1) * (r + r') ≤ M_int :=
        le_trans (mul_le_mul_of_nonneg_left hrr'_le (by positivity)) (le_max_right _ _)
      have hy1_le_M : |a - (r' - r) / 2| ≤ M_int := by
        have h1 : |(r' - r) / 2| ≤ (r + r') / 2 := by rw [abs_le]; constructor <;> linarith
        have h2 : |a - (r' - r) / 2| ≤ |a| + |(r' - r) / 2| := abs_sub _ _
        linarith
      have hy2_le_M : |a + (r' - r) / 2| ≤ M_int := by
        have h1 : |(r' - r) / 2| ≤ (r + r') / 2 := by rw [abs_le]; constructor <;> linarith
        have h2 : |a + (r' - r) / 2| ≤ |a| + |(r' - r) / 2| := abs_add_le _ _
        linarith
      have ha13_lim : dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a ≤ 2 * inp.aLimit Tr (a - (r' - r) / 2) :=
        (haLat_R _ (-r / 2) a hy1_le_M).2
      have ha24_lim : dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a ≤ 2 * inp.aLimit Tr (a + (r' - r) / 2) :=
        (haLat_R _ (r / 2) a hy2_le_M).2
      have ha13_nn : 0 ≤ dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a :=
        (haLat_dec_R Tr (a - (r' - r) / 2) (-r / 2) a (by
          calc (1 / 2 : ℝ) ≤ Tr := by linarith
            _ = Real.sqrt (Tr ^ 2) := (Real.sqrt_sq hTr_pos.le).symm
            _ ≤ Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))).1
      have ha24_nn : 0 ≤ dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a :=
        (haLat_dec_R Tr (a + (r' - r) / 2) (r / 2) a (by
          calc (1 / 2 : ℝ) ≤ Tr := by linarith
            _ = Real.sqrt (Tr ^ 2) := (Real.sqrt_sq hTr_pos.le).symm
            _ ≤ Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))).1
      have hleb := inp.lebowitz_four_bound R Tr r r' a hR (by linarith only [hTr_ge2]) hr1_lo hr'1_lo
      have hd_nn : 0 ≤ dSingle R u r * dSingle R u r' :=
        mul_nonneg (dSingle_le_aLat_thm inp R u r hR hu0.le hr1_lo).1 (dSingle_le_aLat_thm inp R u r' hR hu0.le hr'1_lo).1
      by_cases hnear : |a - (r' - r) / 2| ≤ 6 * Tr ∧ |a + (r' - r) / 2| ≤ 6 * Tr
      · -- Regime 1: Near (`|a ± (r'-r)/2| ≤ 6 T`)
        have h42_pt := h42_R r r' a hr1_lo hr_mem.2 hr'1_lo hr'_mem.2 hnear.1 hnear.2 huS_le1
        have hq0_le : qTrapezoid R 0 Tr r r' a ≤
            dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a +
            (dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 +
              dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a) := by linarith [hleb.2]
        have hΔK_tri : ΔK r r' a ≤
            C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) *
              (dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a) +
            (C42 + M_fac + 2) * (3 * Ca ^ 2 * Real.exp (-ca * (r + r'))) := by
          have h1 : ΔK r r' a ≤
              |qTrapezoid R u Tr r r' a - (1 - 2 * u * M0 * trapezoidArea Tr r r') * qTrapezoid R 0 Tr r r' a| +
              |1 - 2 * u * M0 * trapezoidArea Tr r r'| *
                |qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a| +
              |dSingle R u r * dSingle R u r'| := by
            dsimp [ΔK]
            have hdecomp : (qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r') -
                dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
                  (1 - 2 * u * M0 * trapezoidArea Tr r r') =
                (qTrapezoid R u Tr r r' a - (1 - 2 * u * M0 * trapezoidArea Tr r r') * qTrapezoid R 0 Tr r r' a) +
                (1 - 2 * u * M0 * trapezoidArea Tr r r') *
                  (qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a) -
                dSingle R u r * dSingle R u r' := by ring
            rw [hdecomp]
            have ht1 := abs_sub
              ((qTrapezoid R u Tr r r' a - (1 - 2 * u * M0 * trapezoidArea Tr r r') * qTrapezoid R 0 Tr r r' a) +
                (1 - 2 * u * M0 * trapezoidArea Tr r r') *
                  (qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a))
              (dSingle R u r * dSingle R u r')
            have ht2 := abs_add_le
              (qTrapezoid R u Tr r r' a - (1 - 2 * u * M0 * trapezoidArea Tr r r') * qTrapezoid R 0 Tr r r' a)
              ((1 - 2 * u * M0 * trapezoidArea Tr r r') *
                (qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a))
            rw [abs_mul] at ht2
            linarith
          have hq0_nn : 0 ≤ qTrapezoid R 0 Tr r r' a := by
            have := mul_nonneg ha13_nn ha24_nn; linarith [hleb.1]
          have h2 : |qTrapezoid R u Tr r r' a - (1 - 2 * u * M0 * trapezoidArea Tr r r') * qTrapezoid R 0 Tr r r' a| ≤
              C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * qTrapezoid R 0 Tr r r' a := by
            calc _ ≤ C42 * (u * Tr ^ 2 + u ^ 2 * trapezoidArea Tr r r' ^ 2) * qTrapezoid R 0 Tr r r' a := h42_pt
              _ ≤ C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * qTrapezoid R 0 Tr r r' a :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC42_pos.le) hq0_nn
          have h3 : u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2 ≤ 1 := by
            have h3a : u * Tr ^ 2 ≤ 1 / 2 := le_trans huT2 (min_le_left _ _)
            have h3b : u * Tr * r1 ≤ 1 / 2 := le_trans huTr1 (min_le_left _ _)
            have h3c : u ^ 2 * Tr ^ 2 * r1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              rw [show u ^ 2 * Tr ^ 2 * r1 ^ 2 = (u * Tr * r1) ^ 2 by ring]
              exact pow_le_pow_left₀ (by positivity) h3b 2
            linarith
          have h4 : |qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a| ≤
              dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 + dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a := by
            rw [abs_of_nonneg hleb.1]; exact hleb.2
          have h5 : |dSingle R u r * dSingle R u r'| = dSingle R u r * dSingle R u r' := abs_of_nonneg hd_nn
          have h6 : 0 ≤ dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 +
              dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a := by linarith [hleb.1, hleb.2]
          have h7 : C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) *
              (dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 + dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a) ≤
              C42 * (3 * Ca ^ 2 * Real.exp (-ca * (r + r'))) := by
            have h7a : dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 +
                dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a ≤
                3 * Ca ^ 2 * Real.exp (-ca * (r + r')) := by linarith
            have h7b : C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) ≤ C42 := by
              simpa [mul_one] using mul_le_mul_of_nonneg_left h3 hC42_pos.le
            exact mul_le_mul h7b h7a h6 hC42_pos.le
          have h8 : |1 - 2 * u * M0 * trapezoidArea Tr r r'| *
              |qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a| ≤
              M_fac * (3 * Ca ^ 2 * Real.exp (-ca * (r + r'))) := by
            have h8a : |qTrapezoid R 0 Tr r r' a - dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a| ≤
                3 * Ca ^ 2 * Real.exp (-ca * (r + r')) := by linarith
            exact mul_le_mul hfac_abs h8a (abs_nonneg _) hM_fac_pos.le
          have h9 : dSingle R u r * dSingle R u r' ≤ 2 * (3 * Ca ^ 2 * Real.exp (-ca * (r + r'))) := by linarith
          have h2' : C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * qTrapezoid R 0 Tr r r' a ≤
              C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) *
                (dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a) +
              C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) *
                (dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 +
                  dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a) := by
            have := mul_le_mul_of_nonneg_left hq0_le (by positivity : 0 ≤ C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2))
            linarith
          linarith
        -- Gaussian bound on `a13 * a24` for `|y₁|, |y₂| ≤ 6 T`
        have hgauss : ∀ y : ℝ, |y| ≤ 6 * Tr →
            Tr + y ^ 2 / (8 * Tr) ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
          intro y hy
          have hy2 : y ^ 2 ≤ 36 * Tr ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg y) hy 2
            rw [sq_abs] at this; linarith
          have hsq : (Tr + y ^ 2 / (8 * Tr)) ^ 2 ≤ Tr ^ 2 + y ^ 2 := by
            have h1 : (Tr + y ^ 2 / (8 * Tr)) ^ 2 = Tr ^ 2 + y ^ 2 / 4 + y ^ 4 / (64 * Tr ^ 2) := by
              field_simp [hTr_pos.ne']; ring
            rw [h1]
            have h2 : y ^ 4 / (64 * Tr ^ 2) ≤ (36 / 64 : ℝ) * y ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_left hy2 (sq_nonneg y)
              linarith [show y ^ 2 * y ^ 2 = y ^ 4 by ring]
            linarith [sq_nonneg y]
          calc Tr + y ^ 2 / (8 * Tr) = Real.sqrt ((Tr + y ^ 2 / (8 * Tr)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hsq
        have ha1324_g : dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a ≤
            (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) * Real.exp (-2 * kappa * Tr) *
              (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) := by
          have h1 := le_trans ha13_lim (mul_le_mul_of_nonneg_left (haLim Tr (a - (r' - r) / 2) hTr_ge2).2 (by norm_num))
          have h2 := le_trans ha24_lim (mul_le_mul_of_nonneg_left (haLim Tr (a + (r' - r) / 2) hTr_ge2).2 (by norm_num))
          have hg1 := hgauss (a - (r' - r) / 2) hnear.1
          have hg2 := hgauss (a + (r' - r) / 2) hnear.2
          have hexp_g : Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2)) *
              Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2)) ≤
              Real.exp (-2 * kappa * Tr) *
                (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hpar' : -kappa * (Tr + (a - (r' - r) / 2) ^ 2 / (8 * Tr)) +
                -kappa * (Tr + (a + (r' - r) / 2) ^ 2 / (8 * Tr)) =
                -2 * kappa * Tr + (-(kappa / (16 * Tr)) * (r' - r) ^ 2 + -(kappa / (4 * Tr)) * a ^ 2) := by
              field_simp [hTr_pos.ne']; ring
            have hle1 := mul_le_mul_of_nonneg_left hg1 hκ_pos.le
            have hle2 := mul_le_mul_of_nonneg_left hg2 hκ_pos.le
            linarith
          calc dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a
              ≤ (2 * (Clim * Tr ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2)))) *
                (2 * (Clim * Tr ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2)))) :=
                mul_le_mul h1 h2 ha24_nn (by positivity)
            _ = (4 * Clim ^ 2) * (Tr ^ (-(1 / 2 : ℝ)) * Tr ^ (-(1 / 2 : ℝ))) *
                (Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2)) *
                  Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2))) := by ring
            _ ≤ (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) * (Real.exp (-2 * kappa * Tr) *
                  (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2))) := by
                rw [hT_rpow]; exact mul_le_mul_of_nonneg_left hexp_g (by positivity)
            _ = _ := by ring
        have hstep1 := mul_le_mul_of_nonneg_left ha1324_g
          (by positivity : 0 ≤ C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2))
        rw [hind1, mul_one]
        linarith
      · -- Regime 2: Intermediate (`|a| < Ccut * (r + r')` and `max |y₁| |y₂| > 6 T`)
        have hgt6 : 6 * Tr < |a - (r' - r) / 2| ∨ 6 * Tr < |a + (r' - r) / 2| := by
          by_contra h; push Not at h; exact hnear h
        have h5T : ∀ y : ℝ, 6 * Tr < |y| → 5 * Tr + |y| / 6 ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
          intro y hy
          have hsq : (5 * Tr + |y| / 6) ^ 2 ≤ Tr ^ 2 + y ^ 2 := by
            have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
            have hA : 36 * Tr ^ 2 ≤ |y| ^ 2 := by
              have := pow_le_pow_left₀ (by positivity : 0 ≤ 6 * Tr) hy.le 2
              linarith
            have hB : 6 * Tr * |y| ≤ |y| ^ 2 := by
              have := mul_le_mul_of_nonneg_right hy.le (abs_nonneg y)
              linarith
            have hsq_exp : (5 * Tr + |y| / 6) ^ 2 = 25 * Tr ^ 2 + (5 / 3 : ℝ) * (Tr * |y|) + |y| ^ 2 / 36 := by ring
            have hA' : 25 * Tr ^ 2 ≤ (25 / 36 : ℝ) * |y| ^ 2 := by linarith
            have hB' : (5 / 3 : ℝ) * (Tr * |y|) ≤ (10 / 36 : ℝ) * |y| ^ 2 := by linarith
            have hTr2 : 0 ≤ Tr ^ 2 := sq_nonneg Tr
            linarith
          calc 5 * Tr + |y| / 6 = Real.sqrt ((5 * Tr + |y| / 6) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := Real.sqrt_le_sqrt hsq
        have hsum_5T : 5 * Tr + (|a - (r' - r) / 2| + |a + (r' - r) / 2|) / 6 ≤
            Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) + Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := by
          have hy_ge : ∀ y : ℝ, |y| / 6 ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := fun y => by
            calc |y| / 6 ≤ |y| := by linarith [abs_nonneg y]
              _ = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
              _ ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          rcases hgt6 with h1 | h2
          · linarith [h5T _ h1, hy_ge (a + (r' - r) / 2)]
          · linarith [h5T _ h2, hy_ge (a - (r' - r) / 2)]
        have htri_da : |a| + |r' - r| / 2 ≤ |a - (r' - r) / 2| + |a + (r' - r) / 2| := by
          have h1 : 2 * |a| ≤ |a - (r' - r) / 2| + |a + (r' - r) / 2| := by
            have := abs_add_le (a - (r' - r) / 2) (a + (r' - r) / 2)
            rw [show a - (r' - r) / 2 + (a + (r' - r) / 2) = 2 * a by ring, abs_mul, abs_of_pos two_pos] at this
            exact this
          have h2 : |r' - r| ≤ |a - (r' - r) / 2| + |a + (r' - r) / 2| := by
            have := abs_sub (a + (r' - r) / 2) (a - (r' - r) / 2)
            rw [show a + (r' - r) / 2 - (a - (r' - r) / 2) = r' - r by ring] at this
            linarith
          linarith
        have hT_rpow1 : Tr ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have ha1324_int : dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a ≤
            (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) *
              (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|)) := by
          have h1 := le_trans ha13_lim (mul_le_mul_of_nonneg_left (haLim Tr (a - (r' - r) / 2) hTr_ge2).2 (by norm_num))
          have h2 := le_trans ha24_lim (mul_le_mul_of_nonneg_left (haLim Tr (a + (r' - r) / 2) hTr_ge2).2 (by norm_num))
          have hexp_le : Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2)) *
              Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2)) ≤
              Real.exp (-5 * kappa * Tr) *
                (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hcomb : 5 * Tr + |a| / 6 + |r' - r| / 12 ≤
                Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2) + Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hcomb hκ_pos.le
            linarith
          calc dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a
              ≤ (2 * (Clim * Tr ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2)))) *
                (2 * (Clim * Tr ^ (-(1 / 2 : ℝ)) * Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2)))) :=
                mul_le_mul h1 h2 ha24_nn (by positivity)
            _ = (4 * Clim ^ 2) * (Tr ^ (-(1 / 2 : ℝ)) * Tr ^ (-(1 / 2 : ℝ))) *
                (Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a - (r' - r) / 2) ^ 2)) *
                  Real.exp (-kappa * Real.sqrt (Tr ^ 2 + (a + (r' - r) / 2) ^ 2))) := by ring
            _ ≤ (4 * Clim ^ 2) * 1 * (Real.exp (-5 * kappa * Tr) *
                  (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|))) := by
                rw [hT_rpow]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hT_rpow1 (by positivity)) hexp_le (by positivity) (by positivity)
            _ = _ := by ring
        have hqu_le := qTrapezoid_le_zero_thm R hu0.le Tr r r' a
        have hq0_le : qTrapezoid R 0 Tr r r' a ≤
            dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a +
            (dualSample inp.dualPair R 0 r (-r / 2) 0 * dualSample inp.dualPair R 0 r' (-r' / 2) 0 +
              dualSample inp.dualPair R Tr (a + (r' + r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a - (r' + r) / 2) (r / 2) a) := by linarith [hleb.2]
        have hΔK_int : ΔK r r' a ≤
            (1 + M_fac) * (dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a) +
            (3 * Ca ^ 2 * Real.exp (-ca * (r + r'))) := by
          dsimp [ΔK]
          have h1 := abs_sub (qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r')
            (dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
              (1 - 2 * u * M0 * trapezoidArea Tr r r'))
          have h2 := abs_sub (qTrapezoid R u Tr r r' a) (dSingle R u r * dSingle R u r')
          rw [abs_of_nonneg hqu_le.1, abs_of_nonneg hd_nn] at h2
          rw [abs_mul, abs_of_nonneg (mul_nonneg ha13_nn ha24_nn)] at h1
          have h3 : dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a *
              |1 - 2 * u * M0 * trapezoidArea Tr r r'| ≤
              M_fac * (dualSample inp.dualPair R Tr (a - (r' - r) / 2) (-r / 2) a * dualSample inp.dualPair R Tr (a + (r' - r) / 2) (r / 2) a) := by
            have := mul_le_mul_of_nonneg_left hfac_abs (mul_nonneg ha13_nn ha24_nn); linarith
          linarith [hqu_le.2]
        rw [hind1, mul_one]
        have hstep2 := mul_le_mul_of_nonneg_left ha1324_int (by positivity : 0 ≤ 1 + M_fac)
        have hstep3 : 3 * Ca ^ 2 * Real.exp (-ca * (r + r')) ≤
            (C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r')) := by
          have h1 : (1 : ℝ) ≤ C42 + M_fac + 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * Ca ^ 2 * Real.exp (-ca * (r + r')))
          linarith
        linarith
  -- Integrate the symmetric bound over `a : ℝ` and then over `r' ∈ Icc r0 r1` (works identically in both slots!)
  have hschur_one : ∀ (r : ℝ), r ∈ Set.Icc r0 r1 →
      (∫ r' in Set.Icc r0 r1, ∫ a : ℝ, ΔK r r' a) ≤ B ∧
      (∫ r' in Set.Icc r0 r1, ∫ a : ℝ, ΔK r' r a) ≤ B := by
    -- Helper: bound the inner `a`-integral for any `r, r' ∈ Icc r0 r1`
    have hinner : ∀ (r r' : ℝ), r ∈ Set.Icc r0 r1 → r' ∈ Set.Icc r0 r1 →
        (∫ a : ℝ, ΔK r r' a) ≤
          (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
            Real.exp (-2 * kappa * Tr) * Real.sqrt (Real.pi / (kappa / (4 * Tr)))) *
            Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) +
          ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)) *
            Real.exp (-(kappa / 12) * |r' - r|) +
          ((C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))) *
            Real.exp (-(ca / 2) * (r + r')) +
          ((Ccol + M_fac * Ca ^ 2) * (4 / γ)) * Real.exp (-(γ / 2) * Ccut * (r + r')) := by
      intro r r' hr_mem hr'_mem
      have h1_int : Integrable (fun a : ℝ => Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      have h2_int : Integrable (fun a : ℝ => Real.exp (-(kappa / 6) * |a|)) volume :=
        integrable_exp_neg_abs (by positivity)
      have h3_int : Integrable (Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ : ℝ => (1 : ℝ))) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
      have h4_int : Integrable (fun a : ℝ => Real.exp (-(γ / 2) * |a|)) volume :=
        integrable_exp_neg_abs (by positivity)
      set k1 := C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
        Real.exp (-2 * kappa * Tr) * Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)
      set k2 := (1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * Real.exp (-(kappa / 12) * |r' - r|)
      set k3 := (C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))
      set k4 := (Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))
      have hmaj_int : Integrable (fun a : ℝ =>
          k1 * Real.exp (-(kappa / (4 * Tr)) * a ^ 2) +
          k2 * Real.exp (-(kappa / 6) * |a|) +
          k3 * Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a +
          k4 * Real.exp (-(γ / 2) * |a|)) volume :=
        (((h1_int.const_mul k1).add (h2_int.const_mul k2)).add (h3_int.const_mul k3)).add (h4_int.const_mul k4)
      have hle := integral_le_of_nonneg_le (fun _ => abs_nonneg _)
        (fun a => hsymm_bound r r' hr_mem hr'_mem a) (by
          refine hmaj_int.congr (ae_of_all _ fun a => by dsimp [k1, k2, k3, k4]; ring))
      -- Evaluate the 4 pieces of the majorant integral
      have hi1 : ∫ a : ℝ, Real.exp (-(kappa / (4 * Tr)) * a ^ 2) = Real.sqrt (Real.pi / (kappa / (4 * Tr))) :=
        integral_gaussian (kappa / (4 * Tr))
      have hi2 : ∫ a : ℝ, Real.exp (-(kappa / 6) * |a|) ≤ 12 / kappa := by
        have := integral_exp_neg_abs_le (c := kappa / 6) (by positivity)
        have : 2 / (kappa / 6) = 12 / kappa := by field_simp [hκ_pos.ne']; ring
        linarith
      have hi3 : ∫ a : ℝ, Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ : ℝ => (1 : ℝ)) a =
          2 * Ccut * (r + r') := by
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Real.volume_Ioo]
        have hsub : Ccut * (r + r') - -(Ccut * (r + r')) = 2 * Ccut * (r + r') := by ring
        have hnn : 0 ≤ 2 * Ccut * (r + r') := by
          have hrp : 0 ≤ r + r' := by linarith [hr_mem.1, hr'_mem.1, hr0_ge1]
          have hCc : 0 ≤ Ccut := by linarith [hCcut_ge1]
          positivity
        rw [hsub, ENNReal.toReal_ofReal hnn]
      have hi4 : ∫ a : ℝ, Real.exp (-(γ / 2) * |a|) ≤ 4 / γ := by
        have := integral_exp_neg_abs_le (c := γ / 2) (by positivity)
        have : 2 / (γ / 2) = 4 / γ := by field_simp [hγ_pos.ne']; ring
        linarith
      have hrp_exp : (r + r') * Real.exp (-ca * (r + r')) ≤ (2 / ca) * Real.exp (-(ca / 2) * (r + r')) := by
        have hrp_nn : 0 ≤ r + r' := by linarith [hr_mem.1, hr'_mem.1, hr0_ge1]
        have h1 : (ca / 2) * (r + r') ≤ Real.exp ((ca / 2) * (r + r')) := by
          linarith [Real.add_one_le_exp ((ca / 2) * (r + r'))]
        have h2 : r + r' ≤ (2 / ca) * Real.exp ((ca / 2) * (r + r')) := by
          calc r + r' = (2 / ca) * ((ca / 2) * (r + r')) := by field_simp [hca_pos.ne']
            _ ≤ (2 / ca) * Real.exp ((ca / 2) * (r + r')) := mul_le_mul_of_nonneg_left h1 (by positivity)
        calc (r + r') * Real.exp (-ca * (r + r'))
            ≤ (2 / ca) * Real.exp ((ca / 2) * (r + r')) * Real.exp (-ca * (r + r')) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (2 / ca) * Real.exp (-(ca / 2) * (r + r')) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      -- Expand integral of the 4-term sum
      have hexp_sum :
          (∫ a : ℝ,
            (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
              Real.exp (-2 * kappa * Tr)) *
              (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) +
            ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) *
              (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|)) +
            ((C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))) *
              (Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a) +
            ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
              Real.exp (-(γ / 2) * |a|)) =
          ((C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
            Real.exp (-2 * kappa * Tr)) * Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)) *
            (∫ a : ℝ, Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) +
          (((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) * Real.exp (-(kappa / 12) * |r' - r|)) *
            (∫ a : ℝ, Real.exp (-(kappa / 6) * |a|)) +
          ((C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))) *
            (∫ a : ℝ, Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a) +
          ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
            (∫ a : ℝ, Real.exp (-(γ / 2) * |a|)) := by
        have hrew : (fun a : ℝ =>
            (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
              Real.exp (-2 * kappa * Tr)) *
              (Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) * Real.exp (-(kappa / (4 * Tr)) * a ^ 2)) +
            ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) *
              (Real.exp (-(kappa / 12) * |r' - r|) * Real.exp (-(kappa / 6) * |a|)) +
            ((C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))) *
              (Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a) +
            ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
              Real.exp (-(γ / 2) * |a|)) =
            fun a : ℝ =>
              k1 * Real.exp (-(kappa / (4 * Tr)) * a ^ 2) +
              k2 * Real.exp (-(kappa / 6) * |a|) +
              k3 * Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a +
              k4 * Real.exp (-(γ / 2) * |a|) := by ext a; dsimp [k1, k2, k3, k4]; ring
        rw [hrew,
          integral_add (f := fun a => k1 * Real.exp (-(kappa / (4 * Tr)) * a ^ 2) +
              k2 * Real.exp (-(kappa / 6) * |a|) +
              k3 * Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a)
            (g := fun a => k4 * Real.exp (-(γ / 2) * |a|))
            (((h1_int.const_mul k1).add (h2_int.const_mul k2)).add (h3_int.const_mul k3)) (h4_int.const_mul k4),
          integral_add (f := fun a => k1 * Real.exp (-(kappa / (4 * Tr)) * a ^ 2) +
              k2 * Real.exp (-(kappa / 6) * |a|))
            (g := fun a => k3 * Set.indicator (Set.Ioo (-(Ccut * (r + r'))) (Ccut * (r + r'))) (fun _ => (1 : ℝ)) a)
            ((h1_int.const_mul k1).add (h2_int.const_mul k2)) (h3_int.const_mul k3),
          integral_add (f := fun a => k1 * Real.exp (-(kappa / (4 * Tr)) * a ^ 2))
            (g := fun a => k2 * Real.exp (-(kappa / 6) * |a|))
            (h1_int.const_mul k1) (h2_int.const_mul k2),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hexp_sum, hi1, hi3] at hle
      have hterm2_le : (((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) * Real.exp (-(kappa / 12) * |r' - r|)) *
          (∫ a : ℝ, Real.exp (-(kappa / 6) * |a|)) ≤
          ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)) * Real.exp (-(kappa / 12) * |r' - r|) := by
        have := mul_le_mul_of_nonneg_left hi2 (by positivity : 0 ≤ ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr)) * Real.exp (-(kappa / 12) * |r' - r|))
        linarith
      have hterm3_le : ((C42 + M_fac + 2) * (3 * Ca ^ 2) * Real.exp (-ca * (r + r'))) * (2 * Ccut * (r + r')) ≤
          ((C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))) * Real.exp (-(ca / 2) * (r + r')) := by
        have := mul_le_mul_of_nonneg_left hrp_exp (by positivity : 0 ≤ (C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut))
        linarith
      have hterm4_le : ((Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r'))) *
          (∫ a : ℝ, Real.exp (-(γ / 2) * |a|)) ≤
          ((Ccol + M_fac * Ca ^ 2) * (4 / γ)) * Real.exp (-(γ / 2) * Ccut * (r + r')) := by
        have := mul_le_mul_of_nonneg_left hi4 (by positivity : 0 ≤ (Ccol + M_fac * Ca ^ 2) * Real.exp (-(γ / 2) * Ccut * (r + r')))
        linarith
      linarith
    -- Now integrate the 4-term majorant over `r' ∈ Icc r0 r1` (same for both `(r, r')` and `(r', r)`)
    have houter : ∀ (r : ℝ), r ∈ Set.Icc r0 r1 →
        (∫ r' in Set.Icc r0 r1,
          ((C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
            Real.exp (-2 * kappa * Tr) * Real.sqrt (Real.pi / (kappa / (4 * Tr)))) *
            Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) +
          ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)) *
            Real.exp (-(kappa / 12) * |r' - r|) +
          ((C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))) *
            Real.exp (-(ca / 2) * (r + r')) +
          ((Ccol + M_fac * Ca ^ 2) * (4 / γ)) * Real.exp (-(γ / 2) * Ccut * (r + r')))) ≤ B := by
      intro r hr_mem
      have hi1_int : Integrable (fun r' : ℝ => Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right r
      have hi2_int : Integrable (fun r' : ℝ => Real.exp (-(kappa / 12) * |r' - r|)) volume :=
        (integrable_exp_neg_abs (by positivity)).comp_sub_right r
      have hi3_int : IntegrableOn (fun r' : ℝ => Real.exp (-(ca / 2) * (r + r'))) (Set.Ici r0) volume := by
        have h : IntegrableOn (fun r' : ℝ => Real.exp (-(ca / 2) * r) * Real.exp (-(ca / 2) * r')) (Set.Ici r0) volume := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
          exact (integrableOn_exp_mul_Ioi (by linarith : -(ca / 2) < 0) r0).const_mul _
        exact h.congr_fun (fun r' _ => by dsimp only; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ici
      have hi4_int : IntegrableOn (fun r' : ℝ => Real.exp (-(γ / 2) * Ccut * (r + r'))) (Set.Ici r0) volume := by
        have h : IntegrableOn (fun r' : ℝ => Real.exp (-(γ / 2) * Ccut * r) * Real.exp (-(γ / 2) * Ccut * r')) (Set.Ici r0) volume := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
          exact (integrableOn_exp_mul_Ioi (by nlinarith : -(γ / 2) * Ccut < 0) r0).const_mul _
        exact h.congr_fun (fun r' _ => by dsimp only; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ici
      have hsub_Ici : Set.Icc r0 r1 ⊆ Set.Ici r0 := fun _ h => h.1
      set c1 := C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
        Real.exp (-2 * kappa * Tr) * Real.sqrt (Real.pi / (kappa / (4 * Tr)))
      set c2 := (1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)
      set c3 := (C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))
      set c4 := (Ccol + M_fac * Ca ^ 2) * (4 / γ)
      have hsplit_int :
          (∫ r' in Set.Icc r0 r1,
            c1 * Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) +
            c2 * Real.exp (-(kappa / 12) * |r' - r|) +
            c3 * Real.exp (-(ca / 2) * (r + r')) +
            c4 * Real.exp (-(γ / 2) * Ccut * (r + r'))) =
          c1 * (∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)) +
          c2 * (∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / 12) * |r' - r|)) +
          c3 * (∫ r' in Set.Icc r0 r1, Real.exp (-(ca / 2) * (r + r'))) +
          c4 * (∫ r' in Set.Icc r0 r1, Real.exp (-(γ / 2) * Ccut * (r + r'))) := by
        rw [integral_add (f := fun r' => c1 * Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) +
              c2 * Real.exp (-(kappa / 12) * |r' - r|) + c3 * Real.exp (-(ca / 2) * (r + r')))
            (g := fun r' => c4 * Real.exp (-(γ / 2) * Ccut * (r + r')))
            (((hi1_int.integrableOn.const_mul c1).add (hi2_int.integrableOn.const_mul c2)).add
              ((hi3_int.mono_set hsub_Ici).const_mul c3)) ((hi4_int.mono_set hsub_Ici).const_mul c4),
          integral_add (f := fun r' => c1 * Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) +
              c2 * Real.exp (-(kappa / 12) * |r' - r|))
            (g := fun r' => c3 * Real.exp (-(ca / 2) * (r + r')))
            ((hi1_int.integrableOn.const_mul c1).add (hi2_int.integrableOn.const_mul c2))
            ((hi3_int.mono_set hsub_Ici).const_mul c3),
          integral_add (f := fun r' => c1 * Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2))
            (g := fun r' => c2 * Real.exp (-(kappa / 12) * |r' - r|))
            (hi1_int.integrableOn.const_mul c1) (hi2_int.integrableOn.const_mul c2),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hsplit_int]
      -- Bound each of the 4 integrals over `Icc r0 r1`
      have ho1 : ∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) ≤
          Real.sqrt (Real.pi / (kappa / (16 * Tr))) := by
        calc ∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)
            ≤ ∫ r' : ℝ, Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) :=
              setIntegral_le_integral hi1_int (ae_of_all _ fun _ => (Real.exp_pos _).le)
          _ = ∫ r' : ℝ, Real.exp (-(kappa / (16 * Tr)) * r' ^ 2) :=
              integral_sub_right_eq_self (fun x => Real.exp (-(kappa / (16 * Tr)) * x ^ 2)) r
          _ = Real.sqrt (Real.pi / (kappa / (16 * Tr))) := integral_gaussian _
      have ho2 : ∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / 12) * |r' - r|) ≤ 24 / kappa := by
        calc ∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / 12) * |r' - r|)
            ≤ ∫ r' : ℝ, Real.exp (-(kappa / 12) * |r' - r|) :=
              setIntegral_le_integral hi2_int (ae_of_all _ fun _ => (Real.exp_pos _).le)
          _ = ∫ r' : ℝ, Real.exp (-(kappa / 12) * |r'|) :=
              integral_sub_right_eq_self (fun x => Real.exp (-(kappa / 12) * |x|)) r
          _ ≤ 2 / (kappa / 12) := integral_exp_neg_abs_le (by positivity)
          _ = 24 / kappa := by field_simp [hκ_pos.ne']; ring
      have ho3 : ∫ r' in Set.Icc r0 r1, Real.exp (-(ca / 2) * (r + r')) ≤ (2 / ca) * Real.exp (-5 * kappa * Tr) := by
        calc ∫ r' in Set.Icc r0 r1, Real.exp (-(ca / 2) * (r + r'))
            ≤ ∫ r' in Set.Ioi r0, Real.exp (-(ca / 2) * (r + r')) := by
              have h1 : ∫ r' in Set.Icc r0 r1, Real.exp (-(ca / 2) * (r + r')) ≤
                  ∫ r' in Set.Ici r0, Real.exp (-(ca / 2) * (r + r')) :=
                setIntegral_mono_set hi3_int (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall hsub_Ici)
              rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at h1
          _ = Real.exp (-(ca / 2) * r) * ∫ r' in Set.Ioi r0, Real.exp (-(ca / 2) * r') := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi (fun r' _ => by rw [← Real.exp_add]; congr 1; ring)
          _ = Real.exp (-(ca / 2) * r) * (Real.exp (-(ca / 2) * r0) / (ca / 2)) := by
              rw [integral_exp_mul_Ioi (by linarith : -(ca / 2) < 0) r0]; ring
          _ = (2 / ca) * Real.exp (-(ca / 2) * (r + r0)) := by
              have hmul_eq : Real.exp (-(ca / 2) * r) * (Real.exp (-(ca / 2) * r0) / (ca / 2)) =
                  (2 / ca) * (Real.exp (-(ca / 2) * r) * Real.exp (-(ca / 2) * r0)) := by
                field_simp [hca_pos.ne']
              rw [hmul_eq, ← Real.exp_add]; congr 2; ring
          _ ≤ (2 / ca) * Real.exp (-5 * kappa * Tr) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hC1 : 5 * kappa / ca ≤ C :=
                le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
              have hC2 : 5 * kappa ≤ ca * C := (div_le_iff₀ hca_pos).mp hC1 |> fun h => by linarith
              nlinarith [hr_mem.1]
      have ho4 : ∫ r' in Set.Icc r0 r1, Real.exp (-(γ / 2) * Ccut * (r + r')) ≤
          (2 / (γ * Ccut)) * Real.exp (-5 * kappa * Tr) := by
        calc ∫ r' in Set.Icc r0 r1, Real.exp (-(γ / 2) * Ccut * (r + r'))
            ≤ ∫ r' in Set.Ioi r0, Real.exp (-(γ / 2) * Ccut * (r + r')) := by
              have h1 : ∫ r' in Set.Icc r0 r1, Real.exp (-(γ / 2) * Ccut * (r + r')) ≤
                  ∫ r' in Set.Ici r0, Real.exp (-(γ / 2) * Ccut * (r + r')) :=
                setIntegral_mono_set hi4_int (ae_of_all _ fun _ => (Real.exp_pos _).le) (Eventually.of_forall hsub_Ici)
              rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at h1
          _ = Real.exp (-(γ / 2) * Ccut * r) * ∫ r' in Set.Ioi r0, Real.exp (-(γ / 2) * Ccut * r') := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi (fun r' _ => by rw [← Real.exp_add]; congr 1; ring)
          _ = Real.exp (-(γ / 2) * Ccut * r) * (Real.exp (-(γ / 2) * Ccut * r0) / ((γ / 2) * Ccut)) := by
              rw [integral_exp_mul_Ioi (by nlinarith : -(γ / 2) * Ccut < 0) r0]; ring
          _ = (2 / (γ * Ccut)) * Real.exp (-(γ / 2) * Ccut * (r + r0)) := by
              have hmul_eq : Real.exp (-(γ / 2) * Ccut * r) * (Real.exp (-(γ / 2) * Ccut * r0) / ((γ / 2) * Ccut)) =
                  (2 / (γ * Ccut)) * (Real.exp (-(γ / 2) * Ccut * r) * Real.exp (-(γ / 2) * Ccut * r0)) := by
                field_simp [hγ_pos.ne', (show 0 < Ccut by linarith).ne']
              rw [hmul_eq, ← Real.exp_add]; congr 2; ring
          _ ≤ (2 / (γ * Ccut)) * Real.exp (-5 * kappa * Tr) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hC1 : 5 * kappa / (γ * Ccut) ≤ C :=
                le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
              have hC2 : 5 * kappa ≤ (γ * Ccut) * C :=
                (div_le_iff₀ (mul_pos hγ_pos (by linarith))).mp hC1 |> fun h => by linarith
              nlinarith [hr_mem.1]
      -- Simplify Gaussian product `Tr^(-1) * √(π/(κ/(4T))) * √(π/(κ/(16T))) = 8 π / κ`
      have hgauss_prod : Tr ^ (-1 : ℝ) * Real.sqrt (Real.pi / (kappa / (4 * Tr))) *
          Real.sqrt (Real.pi / (kappa / (16 * Tr))) = 8 * Real.pi / kappa := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
        have harg : Real.pi / (kappa / (4 * Tr)) * (Real.pi / (kappa / (16 * Tr))) =
            (8 * Real.pi * Tr / kappa) ^ 2 := by field_simp [hκ_pos.ne', hTr_pos.ne']; ring
        rw [harg, Real.sqrt_sq (by positivity), Real.rpow_neg_one]
        field_simp [hκ_pos.ne', hTr_pos.ne']
      have hterm1 : (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
          Real.exp (-2 * kappa * Tr) * Real.sqrt (Real.pi / (kappa / (4 * Tr)))) *
          (∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)) ≤
          K_near * ((u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * Tr)) := by
        calc _ ≤ (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
              Real.exp (-2 * kappa * Tr) * Real.sqrt (Real.pi / (kappa / (4 * Tr)))) *
              Real.sqrt (Real.pi / (kappa / (16 * Tr))) :=
              mul_le_mul_of_nonneg_left ho1 (by positivity)
          _ = C42 * (4 * Clim ^ 2) * (Tr ^ (-1 : ℝ) * Real.sqrt (Real.pi / (kappa / (4 * Tr))) *
              Real.sqrt (Real.pi / (kappa / (16 * Tr)))) *
              ((u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * Tr)) := by ring
          _ = K_near * ((u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * Tr)) := by
              rw [hgauss_prod]
      have hterm2 : ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)) *
          (∫ r' in Set.Icc r0 r1, Real.exp (-(kappa / 12) * |r' - r|)) ≤
          K_int_a * Real.exp (-5 * kappa * Tr) := by
        calc _ ≤ ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)) * (24 / kappa) :=
              mul_le_mul_of_nonneg_left ho2 (by positivity)
          _ = K_int_a * Real.exp (-5 * kappa * Tr) := by dsimp [K_int_a]; ring
      have hterm3 : ((C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))) *
          (∫ r' in Set.Icc r0 r1, Real.exp (-(ca / 2) * (r + r'))) ≤
          K_small * Real.exp (-5 * kappa * Tr) := by
        calc _ ≤ ((C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))) * ((2 / ca) * Real.exp (-5 * kappa * Tr)) :=
              mul_le_mul_of_nonneg_left ho3 (by positivity)
          _ = K_small * Real.exp (-5 * kappa * Tr) := by dsimp [K_small]; ring
      have hterm4 : ((Ccol + M_fac * Ca ^ 2) * (4 / γ)) *
          (∫ r' in Set.Icc r0 r1, Real.exp (-(γ / 2) * Ccut * (r + r'))) ≤
          K_far * Real.exp (-5 * kappa * Tr) := by
        calc _ ≤ ((Ccol + M_fac * Ca ^ 2) * (4 / γ)) * ((2 / (γ * Ccut)) * Real.exp (-5 * kappa * Tr)) :=
              mul_le_mul_of_nonneg_left ho4 (by positivity)
          _ = K_far * Real.exp (-5 * kappa * Tr) := by dsimp [K_far]; ring
      have hC_near : K_near ≤ C := by
        dsimp [C]; linarith [le_max_right C_r0 (max K_near (K_int_a + K_small + K_far) + 1),
          le_max_left K_near (K_int_a + K_small + K_far)]
      have hC_5k : K_int_a + K_small + K_far ≤ C := by
        dsimp [C]; linarith [le_max_right C_r0 (max K_near (K_int_a + K_small + K_far) + 1),
          le_max_right K_near (K_int_a + K_small + K_far)]
      dsimp [B, c1, c2, c3, c4]
      have hB1 : K_near * ((u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * Tr)) ≤
          C * ((u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * Tr)) :=
        mul_le_mul_of_nonneg_right hC_near (by positivity)
      have hB2 : (K_int_a + K_small + K_far) * Real.exp (-5 * kappa * Tr) ≤ C * Real.exp (-5 * kappa * Tr) :=
        mul_le_mul_of_nonneg_right hC_5k (Real.exp_pos _).le
      linarith
    intro r hr_mem
    have hmaj_int_r : IntegrableOn (fun r' : ℝ =>
        (C42 * (u * Tr ^ 2 + u ^ 2 * Tr ^ 2 * r1 ^ 2) * (4 * Clim ^ 2) * Tr ^ (-1 : ℝ) *
          Real.exp (-2 * kappa * Tr) * Real.sqrt (Real.pi / (kappa / (4 * Tr)))) *
          Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2) +
        ((1 + M_fac) * (4 * Clim ^ 2) * Real.exp (-5 * kappa * Tr) * (12 / kappa)) *
          Real.exp (-(kappa / 12) * |r' - r|) +
        ((C42 + M_fac + 2) * (3 * Ca ^ 2) * (2 * Ccut * (2 / ca))) *
          Real.exp (-(ca / 2) * (r + r')) +
        ((Ccol + M_fac * Ca ^ 2) * (4 / γ)) * Real.exp (-(γ / 2) * Ccut * (r + r'))) (Set.Icc r0 r1) volume := by
      have hsub : Set.Icc r0 r1 ⊆ Set.Ici r0 := fun _ h => h.1
      have h1 : IntegrableOn (fun r' : ℝ => Real.exp (-(kappa / (16 * Tr)) * (r' - r) ^ 2)) (Set.Icc r0 r1) volume :=
        ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right r).integrableOn
      have h2 : IntegrableOn (fun r' : ℝ => Real.exp (-(kappa / 12) * |r' - r|)) (Set.Icc r0 r1) volume :=
        ((integrable_exp_neg_abs (by positivity)).comp_sub_right r).integrableOn
      have h3 : IntegrableOn (fun r' : ℝ => Real.exp (-(ca / 2) * (r + r'))) (Set.Icc r0 r1) volume := by
        have h : IntegrableOn (fun r' : ℝ => Real.exp (-(ca / 2) * r) * Real.exp (-(ca / 2) * r')) (Set.Ici r0) volume := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
          exact (integrableOn_exp_mul_Ioi (by linarith : -(ca / 2) < 0) r0).const_mul _
        exact (h.congr_fun (fun r' _ => by rw [← Real.exp_add]; congr 1; ring) measurableSet_Ici).mono_set hsub
      have h4 : IntegrableOn (fun r' : ℝ => Real.exp (-(γ / 2) * Ccut * (r + r'))) (Set.Icc r0 r1) volume := by
        have h : IntegrableOn (fun r' : ℝ => Real.exp (-(γ / 2) * Ccut * r) * Real.exp (-(γ / 2) * Ccut * r')) (Set.Ici r0) volume := by
          rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
          exact (integrableOn_exp_mul_Ioi (by nlinarith : -(γ / 2) * Ccut < 0) r0).const_mul _
        exact (h.congr_fun (fun r' _ => by rw [← Real.exp_add]; congr 1; ring) measurableSet_Ici).mono_set hsub
      exact (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)
    constructor
    · refine le_trans ?_ (houter r hr_mem)
      by_cases hint : IntegrableOn (fun r' : ℝ => ∫ a : ℝ, ΔK r r' a) (Set.Icc r0 r1) volume
      · exact setIntegral_mono_on hint hmaj_int_r measurableSet_Icc (fun r' hr' => hinner r r' hr_mem hr')
      · rw [integral_undef hint]
        exact setIntegral_nonneg measurableSet_Icc (fun r' hr' =>
          le_trans (integral_nonneg fun _ => abs_nonneg _) (hinner r r' hr_mem hr'))
    · refine le_trans ?_ (houter r hr_mem)
      by_cases hint : IntegrableOn (fun r' : ℝ => ∫ a : ℝ, ΔK r' r a) (Set.Icc r0 r1) volume
      · refine setIntegral_mono_on hint hmaj_int_r measurableSet_Icc (fun r' hr' => ?_)
        have h := hinner r' r hr' hr_mem
        have heq1 : (r - r') ^ 2 = (r' - r) ^ 2 := by ring
        have heq2 : |r - r'| = |r' - r| := abs_sub_comm r r'
        have heq3 : r' + r = r + r' := add_comm r' r
        rwa [heq1, heq2, heq3] at h
      · rw [integral_undef hint]
        exact setIntegral_nonneg measurableSet_Icc (fun r' hr' =>
          le_trans (integral_nonneg fun _ => abs_nonneg _) (hinner r r' hr_mem hr'))
  exact ⟨fun r hr => (hschur_one r hr).1, fun r' hr' => (hschur_one r' hr').2⟩

end IsingWeakFieldParticles
