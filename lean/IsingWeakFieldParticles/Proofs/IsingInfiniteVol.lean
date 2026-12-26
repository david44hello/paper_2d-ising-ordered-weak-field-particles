-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.Sec4FiniteBox
public import FoundationA.Diagonal
public import FoundationA.RowLimit
public import FoundationA.State
public import FoundationA.Perturbation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Infinite-Volume Planar Ising Bridge (FoundationA + Finite-Box Flipped-Bond Limits)

The infinite-volume estimates follow from the lattice inequalities in `FoundationA`
and the identities in `Sec4FiniteBox`.
- Basic plus-state identities (`m0Lat_nonneg`, `twoPt0Lat_zero`, `cov0Lat_def`, `cov0Lat_nonneg`,
  `mLat_zero`, `covLat_zero`, `covLat_trans`).
- `diag_reflection_bound_thm` (from `FoundationA.Diagonal.diag_reflection_bound`).
- `row_transfer_cm_thm` (from `FoundationA.RowLimit.row_transfer_cm`).
- `ghs_cov_antitone_thm` & `griffiths_twoPt_mono_thm` (from `FoundationA.State`).
- `ghs_mag_deriv_bound_thm` (from `FoundationA.State.ghs_mag_deriv_bound`).
- `cim_griffiths_squeeze_thm` (from `FoundationA.State.griffiths_twoPt_mono`).
- Concrete trapezoid discretization `discArea_tendsto_thm`, `xLaw_prob_thm`, `integral_xLaw_eq`,
  `spin_flip_identity_thm`, `qTrapezoid_le_zero_thm` & `qLines_pos_thm`,
  `meanX_upper_ginibre_thm`, `coshMoment_bound_thm`, and `dSingle_le_aLat_thm`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Finset
open scoped Real ENNReal BigOperators

namespace IsingWeakFieldParticles

/-! ### Part 1: Positivity of Scaling Parameters and Basic Planar Ising Identities -/

lemma betaC_pos : 0 < betaC := by
  unfold betaC
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hlog : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos h1
  positivity

lemma betaScale_pos (R : ℕ) : 0 < betaScale R := by
  unfold betaScale
  have h0 : 0 ≤ (1 : ℝ) / (R : ℝ) := by positivity
  linarith [betaC_pos]

lemma betaScale_nonneg (R : ℕ) : 0 ≤ betaScale R := (betaScale_pos R).le

lemma fieldScale_zero (R : ℕ) : fieldScale R 0 = 0 := by
  unfold fieldScale; simp

lemma fieldScale_nonneg (R : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ fieldScale R u := by
  unfold fieldScale; positivity

lemma fieldScale_mono (R : ℕ) {u v : ℝ} (huv : u ≤ v) : fieldScale R u ≤ fieldScale R v := by
  unfold fieldScale
  exact div_le_div_of_nonneg_right huv (by positivity)

lemma state_const_one {S : Type*} [DecidableEq S] (J : S → S → ℝ) (b : LatticeGibbs.Boundary)
    (h : S → ℝ) : LatticeGibbs.state J b h (fun _ => (1 : ℝ)) = 1 := by
  simp only [LatticeGibbs.state, LatticeGibbs.boxMean, LatticeGibbs.gibbsMean_const]
  exact tendsto_const_nhds.limUnder_eq

lemma mLat_nonneg (R : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ mLat R u := by
  unfold mLat
  have hmon : LatticeGibbs.monomial ({(0, 0)} : Finset Site) = LatticeGibbs.coord (0, 0) := by
    funext σ; simp [LatticeGibbs.monomial]
  rw [← hmon]
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  exact (hJ.localConvergence (fun _ => fieldScale_nonneg R hu) .plus).gks1 hJ
    (fun _ => fieldScale_nonneg R hu) {(0, 0)}

theorem m0Lat_nonneg (R : ℕ) : 0 ≤ m0Lat R :=
  mLat_nonneg R le_rfl

theorem twoPt0Lat_zero (R : ℕ) : twoPt0Lat R (0, 0) = 1 := by
  unfold twoPt0Lat
  have h1 : (fun σ : Site → Bool =>
      LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord (0, 0) σ) = fun _ => (1 : ℝ) := by
    funext σ; exact LatticeGibbs.spin_mul_self (σ (0, 0))
  rw [h1]
  exact state_const_one _ _ _

lemma state_coord_eq_mLat (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (y : Site) :
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (LatticeGibbs.coord y) = mLat R u := by
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have htr := LatticeGibbs.state_translate hJ (fieldScale_nonneg R hu) .plus
    (LatticeGibbs.Planar.J_translate (betaScale R)) y (LatticeGibbs.coord_local (0, 0))
  have heq : (fun σ : Site → Bool => LatticeGibbs.coord (0, 0) (fun x => σ (y + x))) =
      LatticeGibbs.coord y := by
    funext σ
    change LatticeGibbs.spin (σ (y + (0 : Site))) = LatticeGibbs.spin (σ y)
    rw [add_zero]
  rw [heq] at htr
  exact htr

theorem mLat_zero (R : ℕ) : mLat R 0 = m0Lat R := rfl

theorem covLat_zero (R : ℕ) (y : Site) : covLat R 0 (0, 0) y = cov0Lat R y := rfl

theorem covLat_eq_twoPt_sub_sq (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (x y : Site) :
    covLat R u x y =
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (fun σ => LatticeGibbs.coord x σ * LatticeGibbs.coord y σ) - mLat R u ^ 2 := by
  unfold covLat LatticeGibbs.Planar.C LatticeGibbs.cov
  rw [state_coord_eq_mLat R hu x, state_coord_eq_mLat R hu y, sq]

theorem cov0Lat_def (R : ℕ) (y : Site) : cov0Lat R y = twoPt0Lat R y - m0Lat R ^ 2 := by
  have h := covLat_eq_twoPt_sub_sq R le_rfl (0, 0) y
  simpa [cov0Lat, m0Lat, twoPt0Lat, fieldScale_zero] using h

theorem cov0Lat_nonneg (R : ℕ) (y : Site) : 0 ≤ cov0Lat R y := by
  unfold cov0Lat covLat LatticeGibbs.Planar.C
  rw [fieldScale_zero]
  exact LatticeGibbs.cov_nonneg (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
    (fun _ => le_rfl) .plus (0, 0) y

theorem covLat_trans (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (x y : Site) :
    covLat R u x y = covLat R u (0, 0) (y.1 - x.1, y.2 - x.2) := by
  unfold covLat
  exact LatticeGibbs.Planar.C_shift (betaScale_nonneg R) (fieldScale_nonneg R hu) .plus x y

/-! ### Part 2. Reflection, monotonicity and the Griffiths comparison -/

/-- Diagonal reflection Cauchy–Schwarz directly from
`FoundationA.Diagonal.diag_reflection_bound`. -/
theorem diag_reflection_bound_thm (R : ℕ) (y : Site) :
    let N := (y.1.natAbs + y.2.natAbs) / 2
    1 ≤ N →
      cov0Lat R y ^ 2 ≤
        cov0Lat R (N, N) * cov0Lat R (y.1.natAbs + y.2.natAbs - N, y.1.natAbs + y.2.natAbs - N) := by
  intro N hN
  have h := LatticeGibbs.Planar.diag_reflection_bound (betaScale_nonneg R) le_rfl .plus y hN
  have hN_le : N ≤ y.1.natAbs + y.2.natAbs := Nat.div_le_self _ 2
  have hsub : ((y.1.natAbs + y.2.natAbs - N : ℕ) : ℤ) =
      (y.1.natAbs : ℤ) + (y.2.natAbs : ℤ) - (N : ℤ) := by omega
  change LatticeGibbs.Planar.C (betaScale R) 0 .plus (0, 0) y ^ 2 ≤
    LatticeGibbs.Planar.C (betaScale R) 0 .plus (0, 0) ((N : ℤ), (N : ℤ)) *
      LatticeGibbs.Planar.C (betaScale R) 0 .plus (0, 0)
        (((y.1.natAbs + y.2.natAbs - N : ℕ) : ℤ), ((y.1.natAbs + y.2.natAbs - N : ℕ) : ℤ)) at h
  rw [hsub] at h
  simpa only [cov0Lat, covLat, fieldScale_zero] using h

/-- Complete monotonicity of row-averaged covariances directly from
`FoundationA.RowLimit.row_transfer_cm`. -/
theorem row_transfer_cm_thm (R n d j L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    0 ≤ ∑ i ∈ Finset.range (j + 1),
      ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) *
        ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ),
          (1 - (y.natAbs : ℝ) / (L : ℝ)) * cov0Lat R ((n + i * d : ℕ), y) := by
  have h := LatticeGibbs.Planar.row_transfer_cm (betaScale_nonneg R) le_rfl .plus n d j L hn hL
  have h0 : (0 : LatticeGibbs.Planar.Site) = ((0 : ℤ), (0 : ℤ)) := rfl
  simp only [h0] at h
  simpa only [cov0Lat, covLat, fieldScale_zero] using h

/-- Infinite-volume plus-state covariance decreases with field `u ≥ 0`,
directly from `FoundationA.State.ghs_cov_antitone`. -/
theorem ghs_cov_antitone_thm (R : ℕ) (x y : Site) {u : ℝ} (hu : 0 ≤ u) :
    covLat R u x y ≤ covLat R 0 x y := by
  unfold covLat LatticeGibbs.Planar.C
  rw [fieldScale_zero]
  exact LatticeGibbs.ghs_cov_antitone (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
    (fun _ => le_rfl) (fun _ => fieldScale_nonneg R hu) .plus x y

/-- Infinite-volume two-point expectation increases with field
`u ≥ 0`, directly from `FoundationA.State.griffiths_twoPt_mono`. -/
theorem griffiths_twoPt_mono_thm (R : ℕ) (x y : Site) {u : ℝ} (hu : 0 ≤ u) :
    covLat R 0 x y + mLat R 0 ^ 2 ≤ covLat R u x y + mLat R u ^ 2 := by
  rw [covLat_eq_twoPt_sub_sq R le_rfl x y, covLat_eq_twoPt_sub_sq R hu x y,
    sub_add_cancel, sub_add_cancel, fieldScale_zero]
  exact LatticeGibbs.griffiths_twoPt_mono
    (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
    (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
    (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => fieldScale_nonneg R hu) .plus x y

/-- Infinite-volume magnetization increment bound directly from
`FoundationA.State.ghs_mag_deriv_bound`. -/
theorem ghs_mag_deriv_bound_thm (R : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hs : Summable (cov0Lat R)) :
    0 ≤ mLat R u - mLat R 0 ∧
    mLat R u - mLat R 0 ≤ fieldScale R u * (∑' y : Site, cov0Lat R y) := by
  have hs' : Summable (fun y : Site =>
      LatticeGibbs.cov (LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0))
        (LatticeGibbs.coord (0, 0)) (LatticeGibbs.coord y)) := by
    have heq : (fun y : Site =>
        LatticeGibbs.cov (LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0))
          (LatticeGibbs.coord (0, 0)) (LatticeGibbs.coord y)) = cov0Lat R := by
      funext y; unfold cov0Lat covLat LatticeGibbs.Planar.C; rw [fieldScale_zero]
    rw [heq]; exact hs
  have h := LatticeGibbs.ghs_mag_deriv_bound (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
    (fun _ => (le_rfl : (0 : ℝ) ≤ 0)) (0, 0) (fieldScale_nonneg R hu) hs'
  have hf1 : (fun _ : Site => (0 : ℝ) + fieldScale R u) = fun _ => fieldScale R u := by
    funext _; exact zero_add _
  have hm0 : LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0)
      (LatticeGibbs.coord (0, 0)) = mLat R 0 := by
    unfold mLat; rw [fieldScale_zero]
  have hcov : (fun y : Site =>
      LatticeGibbs.cov (LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0))
        (LatticeGibbs.coord (0, 0)) (LatticeGibbs.coord y)) = cov0Lat R := by
    funext y; unfold cov0Lat covLat LatticeGibbs.Planar.C; rw [fieldScale_zero]
  rw [hf1, hm0, hcov] at h
  exact h

/-- Monotonicity squeeze of `twoPt0Lat` between
`betaCIM R (-2 + ε)` and `betaCIM R (-2 - ε)` from `FoundationA.State.griffiths_twoPt_mono`. -/
theorem cim_griffiths_squeeze_thm (inp : PublishedZeroFieldInputs) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y : Site,
      LatticeGibbs.state (LatticeGibbs.Planar.J (inp.betaCIM R (-2 + ε))) .plus (fun _ => 0)
        (fun σ => LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord y σ) ≤ twoPt0Lat R y ∧
      twoPt0Lat R y ≤
      LatticeGibbs.state (LatticeGibbs.Planar.J (inp.betaCIM R (-2 - ε))) .plus (fun _ => 0)
        (fun σ => LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord y σ) := by
  have h1 := (inp.betaCIM_asymp (-2 + ε)).eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 4))
  have h2 := (inp.betaCIM_asymp (-2 - ε)).eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 4))
  filter_upwards [eventually_ge_atTop (1 : ℕ), h1, h2] with R hR hb1 hb2 y
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hdist1 : |(R : ℝ) * (inp.betaCIM R (-2 + ε) - (betaC - (-2 + ε) / (2 * (R : ℝ))))| < ε / 4 := by
    simpa [Real.dist_eq] using hb1
  have hdist2 : |(R : ℝ) * (inp.betaCIM R (-2 - ε) - (betaC - (-2 - ε) / (2 * (R : ℝ))))| < ε / 4 := by
    simpa [Real.dist_eq] using hb2
  have hle1 : inp.betaCIM R (-2 + ε) ≤ betaScale R := by
    have hup := (abs_lt.mp hdist1).2
    have hmul : (R : ℝ) * inp.betaCIM R (-2 + ε) ≤ (R : ℝ) * betaScale R := by
      unfold betaScale
      have hdiv1 : (R : ℝ) * ((-2 + ε) / (2 * (R : ℝ))) = (-2 + ε) / 2 := by field_simp [hRpos.ne']
      have hdiv2 : (R : ℝ) * (1 / (R : ℝ)) = 1 := by field_simp [hRpos.ne']
      nlinarith
    exact le_of_mul_le_mul_left hmul hRpos
  have hle2 : betaScale R ≤ inp.betaCIM R (-2 - ε) := by
    have hlo := (abs_lt.mp hdist2).1
    have hmul : (R : ℝ) * betaScale R ≤ (R : ℝ) * inp.betaCIM R (-2 - ε) := by
      unfold betaScale
      have hdiv1 : (R : ℝ) * ((-2 - ε) / (2 * (R : ℝ))) = (-2 - ε) / 2 := by field_simp [hRpos.ne']
      have hdiv2 : (R : ℝ) * (1 / (R : ℝ)) = 1 := by field_simp [hRpos.ne']
      nlinarith
    exact le_of_mul_le_mul_left hmul hRpos
  have hJ_mono : ∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ → ∀ x z : Site,
      LatticeGibbs.Planar.J β₁ x z ≤ LatticeGibbs.Planar.J β₂ x z := fun hβ x z => by
    unfold LatticeGibbs.Planar.J; split_ifs <;> [exact hβ; exact le_rfl]
  constructor
  · exact LatticeGibbs.griffiths_twoPt_mono
      (LatticeGibbs.Planar.ferro (inp.betaCIM_nonneg R (-2 + ε) hR))
      (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
      (hJ_mono hle1) (fun _ => le_rfl) (fun _ => le_rfl) .plus (0, 0) y
  · exact LatticeGibbs.griffiths_twoPt_mono
      (LatticeGibbs.Planar.ferro (betaScale_nonneg R))
      (LatticeGibbs.Planar.ferro (inp.betaCIM_nonneg R (-2 - ε) hR))
      (hJ_mono hle2) (fun _ => le_rfl) (fun _ => le_rfl) .plus (0, 0) y

/-! ### Part 3: Concrete Discrete Trapezoid Area and Coboundary Geometry -/

/-- The number of bonds in the upper cut is independent of the translation. -/
lemma bondsJ_card_eq (R : ℕ) (T r a : ℝ) : (bondsJ R T r a).card = (bondsI R r).card := by
  simp only [bondsI, bondsJ, Finset.card_map, Int.card_Ico, add_sub_add_left_eq_sub]

/-- Exact discretization bound `|A_R - |S|| ≤ 4 (r₁ + T) / R` for the concrete trapezoid. -/
theorem discArea_tendsto_thm (T r₁ : ℝ) (hT : 2 ≤ T) (hr₁ : 1 ≤ r₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (r r' a : ℝ),
      1 ≤ R → 1 ≤ r → r ≤ r₁ → 1 ≤ r' → r' ≤ r₁ →
      |discArea R T r r' a - trapezoidArea T r r'| ≤ C * (r₁ + T) / (R : ℝ) := by
  refine ⟨4, by norm_num, fun R r r' a hR hr hrr₁ hr' hr'r₁ => ?_⟩
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set N : ℕ := trapSteps R T
  have hTR_ge2 : (2 : ℝ) ≤ T * (R : ℝ) := by nlinarith
  have hN_eq : N = ⌊T * (R : ℝ)⌋₊ := by
    dsimp [N, trapSteps]
    exact max_eq_right (Nat.le_floor hTR_ge2)
  have hN_ge2 : 2 ≤ N := by dsimp [N, trapSteps]; exact le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_le : (N : ℝ) ≤ T * (R : ℝ) := by rw [hN_eq]; exact Nat.floor_le (by positivity)
  have hN_gt : T * (R : ℝ) - 1 < (N : ℝ) := by
    rw [hN_eq]; linarith [Nat.lt_floor_add_one (T * (R : ℝ))]
  -- Cardinality of `trapezoidSites` as sum of row lengths
  have hcard_eq : ((trapezoidSites R T r r' a).card : ℝ) =
      ∑ k ∈ Finset.Icc (0 : ℕ) N, ((trapRowHi R T r r' a k : ℝ) - (trapRowLo R T r r' a k : ℝ)) := by
    unfold trapezoidSites
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (0 : ℕ) N : Set ℕ) (fun k =>
        (Finset.Ico (trapRowLo R T r r' a k) (trapRowHi R T r r' a k)).map
          ⟨fun y => ((k : ℤ), y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨y₁, _, rfl⟩ := hp1
      obtain ⟨y₂, _, h2⟩ := hp2
      have hfst : ((k₂ : ℤ) : ℤ) = (k₁ : ℤ) := congrArg Prod.fst h2
      exact hne (Int.ofNat.inj hfst).symm
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.card_map, Int.card_Ico]
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hθ_nn : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
    have hθ_le1 : (k : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hk_le
    have hlo_le_hi : trapRowLo R T r r' a k ≤ trapRowHi R T r r' a k := by
      unfold trapRowHi
      exact le_add_of_nonneg_right (Int.floor_nonneg.mpr
        (mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le1) (by linarith))
          (mul_nonneg hθ_nn (by linarith))) hRpos.le))
    have htoNat : ((trapRowHi R T r r' a k - trapRowLo R T r r' a k).toNat : ℤ) =
        trapRowHi R T r r' a k - trapRowLo R T r r' a k :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hlo_le_hi)
    have hcast : ((trapRowHi R T r r' a k - trapRowLo R T r r' a k).toNat : ℝ) =
        ((trapRowHi R T r r' a k - trapRowLo R T r r' a k : ℤ) : ℝ) := by exact_mod_cast htoNat
    rw [hcast, Int.cast_sub]
  -- Exact sum of ideal widths `((1 - k/N) r + (k/N) r') * R = R * ((N + 1) / 2) * (r + r')`
  have hsum_k : (∑ k ∈ Finset.Icc (0 : ℕ) N, ((k : ℝ) / (N : ℝ))) = ((N : ℝ) + 1) / 2 := by
    have h1 : (∑ k ∈ Finset.Icc (0 : ℕ) N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have hnat : Finset.Icc (0 : ℕ) N = Finset.range (N + 1) := by ext k; simp
      rw [hnat]
      have hsum_nat := Finset.sum_range_id (N + 1)
      have hcast : (∑ k ∈ Finset.range (N + 1), (k : ℝ)) = ((∑ k ∈ Finset.range (N + 1), k : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
      rw [hcast, hsum_nat]
      have hdvd : 2 ∣ (N + 1) * N := by
        rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨(N + 1) * m, by rw [hm]; ring⟩
        · exact ⟨(m + 1) * N, by rw [hm]; ring⟩
      have h2 : (((N + 1) * N / 2 : ℕ) : ℝ) * 2 = (((N + 1) * N : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      simp only [Nat.add_sub_cancel] at *
      push_cast at h2 ⊢
      linarith
    rw [← Finset.sum_div, h1]
    field_simp [hN_pos.ne']
  have hsum_ideal :
      (∑ k ∈ Finset.Icc (0 : ℕ) N,
        ((1 - (k : ℝ) / (N : ℝ)) * r + (k : ℝ) / (N : ℝ) * r') * (R : ℝ)) =
      (R : ℝ) * (((N : ℝ) + 1) / 2) * (r + r') := by
    rw [← Finset.sum_mul]
    have h1 : (∑ k ∈ Finset.Icc (0 : ℕ) N, ((1 - (k : ℝ) / (N : ℝ)) * r + (k : ℝ) / (N : ℝ) * r')) =
        (((N : ℝ) + 1) / 2) * (r + r') := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
        mul_one, hsum_k]
      push_cast; ring
    rw [h1]; ring
  have hrow_err : ∀ k ∈ Finset.Icc (0 : ℕ) N,
      |((trapRowHi R T r r' a k : ℝ) - (trapRowLo R T r r' a k : ℝ)) -
        ((1 - (k : ℝ) / (N : ℝ)) * r + (k : ℝ) / (N : ℝ) * r') * (R : ℝ)| ≤ 1 := by
    intro k _
    let w := ((1 - (k : ℝ) / (N : ℝ)) * r + (k : ℝ) / (N : ℝ) * r') * (R : ℝ)
    unfold trapRowHi
    rw [Int.cast_add, add_sub_cancel_left]
    change |(⌊w⌋ : ℝ) - w| ≤ 1
    rw [abs_le]
    constructor <;> linarith [Int.floor_le w, Int.lt_floor_add_one w]
  have hcard_err : |((trapezoidSites R T r r' a).card : ℝ) -
      (R : ℝ) * (((N : ℝ) + 1) / 2) * (r + r')| ≤ (N : ℝ) + 1 := by
    rw [hcard_eq, ← hsum_ideal, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc (0 : ℕ) N,
            (((trapRowHi R T r r' a k : ℝ) - (trapRowLo R T r r' a k : ℝ)) -
              ((1 - (k : ℝ) / (N : ℝ)) * r + (k : ℝ) / (N : ℝ) * r') * (R : ℝ))|
        ≤ ∑ k ∈ Finset.Icc (0 : ℕ) N,
            |((trapRowHi R T r r' a k : ℝ) - (trapRowLo R T r r' a k : ℝ)) -
              ((1 - (k : ℝ) / (N : ℝ)) * r + (k : ℝ) / (N : ℝ) * r') * (R : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc (0 : ℕ) N, (1 : ℝ) := Finset.sum_le_sum hrow_err
      _ = (N : ℝ) + 1 := by rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one]; push_cast; ring
  have hstep_err : |(R : ℝ) * (((N : ℝ) + 1) / 2) * (r + r') -
      (R : ℝ) ^ 2 * trapezoidArea T r r'| ≤ (R : ℝ) * r₁ := by
    unfold trapezoidArea
    have hfac : (R : ℝ) * (((N : ℝ) + 1) / 2) * (r + r') - (R : ℝ) ^ 2 * ((T / 2) * (r + r')) =
        (R : ℝ) * ((r + r') / 2) * (((N : ℝ) + 1) - T * (R : ℝ)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_pos hRpos, abs_of_pos (by linarith : 0 < (r + r') / 2)]
    have h1 : |((N : ℝ) + 1) - T * (R : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : (r + r') / 2 ≤ r₁ := by linarith
    calc (R : ℝ) * ((r + r') / 2) * |((N : ℝ) + 1) - T * (R : ℝ)|
        ≤ (R : ℝ) * r₁ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hRpos.le) h1 (abs_nonneg _) (by positivity)
      _ = (R : ℝ) * r₁ := mul_one _
  have htot : |((trapezoidSites R T r r' a).card : ℝ) - (R : ℝ) ^ 2 * trapezoidArea T r r'| ≤
      4 * (r₁ + T) * (R : ℝ) := by
    have htri := abs_sub_le ((trapezoidSites R T r r' a).card : ℝ)
      ((R : ℝ) * (((N : ℝ) + 1) / 2) * (r + r')) ((R : ℝ) ^ 2 * trapezoidArea T r r')
    have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith
  unfold discArea
  have hdiv : ((trapezoidSites R T r r' a).card : ℝ) / (R : ℝ) ^ 2 - trapezoidArea T r r' =
      (((trapezoidSites R T r r' a).card : ℝ) - (R : ℝ) ^ 2 * trapezoidArea T r r') / (R : ℝ) ^ 2 := by
    field_simp [hRpos.ne']
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hRpos)]
  calc |((trapezoidSites R T r r' a).card : ℝ) - (R : ℝ) ^ 2 * trapezoidArea T r r'| / (R : ℝ) ^ 2
      ≤ (4 * (r₁ + T) * (R : ℝ)) / (R : ℝ) ^ 2 := div_le_div_of_nonneg_right htot (sq_nonneg _)
    _ = 4 * (r₁ + T) / (R : ℝ) := by field_simp [hRpos.ne']

/-! ### Part 4: Oriented Nearest-Neighbor Bond Sets and Finite-Box / `FoundationA` Equivalence -/

lemma WellOrientedBonds.union {γ₁ γ₂ : Finset (Site × Site)}
    (h1 : WellOrientedBonds γ₁) (h2 : WellOrientedBonds γ₂) : WellOrientedBonds (γ₁ ∪ γ₂) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact h1 e he
  · exact h2 e he

lemma WellOrientedBonds.sdiff {γ₁ γ₂ : Finset (Site × Site)}
    (h1 : WellOrientedBonds γ₁) : WellOrientedBonds (γ₁ \ γ₂) :=
  fun e he => h1 e (Finset.mem_sdiff.mp he).1

lemma WellOrientedBonds.not_symm {γ : Finset (Site × Site)} (hγ : WellOrientedBonds γ)
    {x y : Site} (hxy : (x, y) ∈ γ) : (y, x) ∉ γ := by
  intro hyx
  have h1 := (hγ (x, y) hxy).2
  have h2 := (hγ (y, x) hyx).2
  dsimp only at h1 h2
  omega

lemma wellOriented_bondsI (R : ℕ) (r : ℝ) : WellOrientedBonds (bondsI R r) := by
  intro e he
  simp only [bondsI, Finset.mem_map] at he
  obtain ⟨y, _, rfl⟩ := he
  change (|(-1 : ℤ) - 0| + |y - y| = 1) ∧ ((-1 : ℤ) < 0 ∨ ((-1 : ℤ) = 0 ∧ y < y))
  exact ⟨by norm_num, Or.inl (by omega)⟩

lemma wellOriented_bondsJ (R : ℕ) (T r' a : ℝ) : WellOrientedBonds (bondsJ R T r' a) := by
  intro e he
  simp only [bondsJ, Finset.mem_map] at he
  obtain ⟨y, _, rfl⟩ := he
  set N : ℤ := (trapSteps R T : ℤ)
  change (|N - (N + 1)| + |y - y| = 1) ∧ (N < N + 1 ∨ (N = N + 1 ∧ y < y))
  refine ⟨?_, Or.inl (by omega)⟩
  have h1 : N - (N + 1) = -1 := by omega
  rw [h1, sub_self]; norm_num

lemma wellOriented_coboundary (S : Finset Site) : WellOrientedBonds (coboundaryBonds S) := by
  intro e he
  simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton] at he
  obtain ⟨x, _, hcase, _⟩ := he
  rcases hcase with rfl | rfl | rfl | rfl
  · refine ⟨?_, Or.inl (by dsimp; omega)⟩
    dsimp only; rw [show x.1 - 1 - x.1 = -1 by omega, sub_self]; norm_num
  · refine ⟨?_, Or.inl (by dsimp; omega)⟩
    dsimp only; rw [show x.1 - (x.1 + 1) = -1 by omega, sub_self]; norm_num
  · refine ⟨?_, Or.inr ⟨rfl, by dsimp; omega⟩⟩
    dsimp only; rw [sub_self, show x.2 - 1 - x.2 = -1 by omega]; norm_num
  · refine ⟨?_, Or.inr ⟨rfl, by dsimp; omega⟩⟩
    dsimp only; rw [sub_self, show x.2 - (x.2 + 1) = -1 by omega]; norm_num

lemma wellOriented_bondsL (R : ℕ) (T r r' a : ℝ) : WellOrientedBonds (bondsL R T r r' a) :=
  (wellOriented_coboundary _).sdiff

lemma mem_coboundary_iff (S : Finset Site) (x y : Site)
    (hnn : |x.1 - y.1| + |x.2 - y.2| = 1) :
    ((x, y) ∈ coboundaryBonds S ∨ (y, x) ∈ coboundaryBonds S) ↔ ((x ∈ S) ≠ (y ∈ S)) := by
  constructor
  · rintro (h | h) <;>
    · simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter] at h
      obtain ⟨_, _, _, hne⟩ := h
      exact hne ∘ Eq.symm |> fun _ => by tauto
  · intro hne
    have hdir : (y = (x.1 + 1, x.2)) ∨ (y = (x.1 - 1, x.2)) ∨
        (y = (x.1, x.2 + 1)) ∨ (y = (x.1, x.2 - 1)) := by
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      simp only [Prod.mk.injEq] at *
      have h1 : |x1 - y1| = 1 ∧ |x2 - y2| = 0 ∨ |x1 - y1| = 0 ∧ |x2 - y2| = 1 := by
        have ha : 0 ≤ |x1 - y1| := abs_nonneg _
        have hb : 0 ≤ |x2 - y2| := abs_nonneg _
        omega
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hy2 : y2 = x2 := by
          have := abs_eq_zero.mp hb; omega
        rcases eq_or_eq_neg_of_abs_eq ha with h | h
        · right; left; exact ⟨by omega, hy2⟩
        · left; exact ⟨by omega, hy2⟩
      · have hy1 : y1 = x1 := by
          have := abs_eq_zero.mp ha; omega
        rcases eq_or_eq_neg_of_abs_eq hb with h | h
        · right; right; right; exact ⟨hy1, by omega⟩
        · right; right; left; exact ⟨hy1, by omega⟩
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun hy => hne (by simp [hx, hy])
      rcases hdir with rfl | rfl | rfl | rfl
      · left; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨x, hx, Or.inr (Or.inl rfl), hne⟩
      · right; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨x, hx, Or.inl rfl, fun he => hne he.symm⟩
      · left; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨x, hx, Or.inr (Or.inr (Or.inr rfl)), hne⟩
      · right; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨x, hx, Or.inr (Or.inr (Or.inl rfl)), fun he => hne he.symm⟩
    · have hy : y ∈ S := by
        by_contra hny; exact hne (by simp [hx, hny])
      rcases hdir with rfl | rfl | rfl | rfl
      · left; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨(x.1 + 1, x.2), hy, Or.inl ?_, hne⟩
        ext <;> simp
      · right; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨(x.1 - 1, x.2), hy, Or.inr (Or.inl ?_), fun he => hne he.symm⟩
        ext <;> simp
      · left; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨(x.1, x.2 + 1), hy, Or.inr (Or.inr (Or.inl ?_)), hne⟩
        ext <;> simp
      · right; simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨(x.1, x.2 - 1), hy, Or.inr (Or.inr (Or.inr ?_)), fun he => hne he.symm⟩
        ext <;> simp

lemma bondsI_union_bondsJ_subset_coboundary (R : ℕ) (T r r' a : ℝ) :
    bondsI R r ∪ bondsJ R T r' a ⊆ coboundaryBonds (trapezoidSites R T r r' a) := by
  intro e he
  have hN_pos : (trapSteps R T : ℝ) ≠ 0 := by
    have : 2 ≤ trapSteps R T := le_max_left _ _
    exact_mod_cast (show trapSteps R T ≠ 0 by omega)
  have hmem_S : ∀ x : Site, x ∈ trapezoidSites R T r r' a →
      0 ≤ x.1 ∧ x.1 ≤ (trapSteps R T : ℤ) := by
    intro x hx
    simp only [trapezoidSites, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map] at hx
    obtain ⟨k, ⟨_, hk⟩, y, _, rfl⟩ := hx
    exact ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hk⟩
  rcases Finset.mem_union.mp he with he | he
  · simp only [bondsI, Finset.mem_map, Finset.mem_Ico] at he
    obtain ⟨y, hy, rfl⟩ := he
    change (((-1 : ℤ), y), ((0 : ℤ), y)) ∈ coboundaryBonds (trapezoidSites R T r r' a)
    have h0_mem : ((0 : ℤ), y) ∈ trapezoidSites R T r r' a := by
      simp only [trapezoidSites, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
      refine ⟨0, ⟨le_rfl, Nat.zero_le _⟩, y, ?_, rfl⟩
      simpa [trapRowHi, trapRowLo, cutHi] using hy
    have hm1_nmem : ((-1 : ℤ), y) ∉ trapezoidSites R T r r' a := fun h => by
      have := (hmem_S _ h).1; omega
    simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨((0 : ℤ), y), h0_mem, Or.inl (by ext <;> simp), by simp [hm1_nmem, h0_mem]⟩
  · simp only [bondsJ, Finset.mem_map, Finset.mem_Ico] at he
    obtain ⟨y, hy, rfl⟩ := he
    change (((trapSteps R T : ℤ), y), ((trapSteps R T : ℤ) + 1, y)) ∈
      coboundaryBonds (trapezoidSites R T r r' a)
    have hN_mem : ((trapSteps R T : ℤ), y) ∈ trapezoidSites R T r r' a := by
      simp only [trapezoidSites, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
      refine ⟨trapSteps R T, ⟨Nat.zero_le _, le_rfl⟩, y, ?_, rfl⟩
      simpa [trapRowHi, trapRowLo, cutHi, div_self hN_pos, add_assoc] using hy
    have hNp1_nmem : ((trapSteps R T : ℤ) + 1, y) ∉ trapezoidSites R T r r' a := fun h => by
      have := (hmem_S _ h).2; omega
    simp only [coboundaryBonds, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨((trapSteps R T : ℤ), y), hN_mem, Or.inr (Or.inl rfl), by simp [hN_mem, hNp1_nmem]⟩

/-- Flipped planar coupling `J_γ`: negates `Planar.J β` on the undirected edges of `γ`. -/
def flippedJ (β : ℝ) (γ : Finset (Site × Site)) (x y : Site) : ℝ :=
  if (x, y) ∈ γ ∨ (y, x) ∈ γ then -LatticeGibbs.Planar.J β x y else LatticeGibbs.Planar.J β x y

lemma abs_flippedJ_le (β : ℝ) (hβ : 0 ≤ β) (γ : Finset (Site × Site)) (x y : Site) :
    |flippedJ β γ x y| ≤ LatticeGibbs.Planar.J β x y := by
  have hJnn : 0 ≤ LatticeGibbs.Planar.J β x y := (LatticeGibbs.Planar.ferro hβ).nonneg x y
  unfold flippedJ
  split_ifs
  · rw [abs_neg, abs_of_nonneg hJnn]
  · rw [abs_of_nonneg hJnn]

lemma flippedJ_spin_flip_general (β : ℝ) (S : Finset Site) (γ₁ : Finset (Site × Site))
    (hsub : γ₁ ⊆ coboundaryBonds S) (x y : Site) :
    flippedJ β γ₁ x y *
      (if x ∈ S then (-1 : ℝ) else 1) *
      (if y ∈ S then (-1 : ℝ) else 1) =
    flippedJ β (coboundaryBonds S \ γ₁) x y := by
  by_cases hnn : |x.1 - y.1| + |x.2 - y.2| = 1
  · by_cases hcross : (x ∈ S) ≠ (y ∈ S)
    · have hsign : (if x ∈ S then (-1 : ℝ) else 1) * (if y ∈ S then (-1 : ℝ) else 1) = -1 := by
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp_all
      have hcb : (x, y) ∈ coboundaryBonds S ∨ (y, x) ∈ coboundaryBonds S :=
        (mem_coboundary_iff S x y hnn).mpr hcross
      have horient := wellOriented_coboundary S
      have hexcl : ¬ ((x, y) ∈ coboundaryBonds S ∧ (y, x) ∈ coboundaryBonds S) := fun ⟨h1, h2⟩ =>
        horient.not_symm h1 h2
      have hiff : ((x, y) ∈ coboundaryBonds S \ γ₁ ∨ (y, x) ∈ coboundaryBonds S \ γ₁) ↔
          ¬ ((x, y) ∈ γ₁ ∨ (y, x) ∈ γ₁) := by
        rcases hcb with hxy | hyx
        · have hyxn : (y, x) ∉ coboundaryBonds S := fun h => hexcl ⟨hxy, h⟩
          have hyxn1 : (y, x) ∉ γ₁ := fun h => hyxn (hsub h)
          have hyxn2 : (y, x) ∉ coboundaryBonds S \ γ₁ := fun h => hyxn (Finset.mem_sdiff.mp h).1
          simp only [Finset.mem_sdiff, hxy, true_and, hyxn1, hyxn2, or_false]
        · have hxyn : (x, y) ∉ coboundaryBonds S := fun h => hexcl ⟨h, hyx⟩
          have hxyn1 : (x, y) ∉ γ₁ := fun h => hxyn (hsub h)
          have hxyn2 : (x, y) ∉ coboundaryBonds S \ γ₁ := fun h => hxyn (Finset.mem_sdiff.mp h).1
          simp only [Finset.mem_sdiff, hyx, true_and, hxyn1, hxyn2, false_or]
      rw [mul_assoc, hsign]
      unfold flippedJ
      by_cases h1 : (x, y) ∈ γ₁ ∨ (y, x) ∈ γ₁
      · have h2 : ¬ ((x, y) ∈ coboundaryBonds S \ γ₁ ∨ (y, x) ∈ coboundaryBonds S \ γ₁) := by
          rwa [hiff, not_not]
        rw [ite_eq_left h1, ite_eq_right h2]; ring
      · have h2 : (x, y) ∈ coboundaryBonds S \ γ₁ ∨ (y, x) ∈ coboundaryBonds S \ γ₁ := hiff.mpr h1
        rw [ite_eq_right h1, ite_eq_left h2]; ring
    · have hsame : (x ∈ S) ↔ (y ∈ S) := by tauto
      have hsign : (if x ∈ S then (-1 : ℝ) else 1) * (if y ∈ S then (-1 : ℝ) else 1) = 1 := by
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp_all
      have hncb : ¬ ((x, y) ∈ coboundaryBonds S ∨ (y, x) ∈ coboundaryBonds S) := by
        rw [mem_coboundary_iff S x y hnn]; exact hcross
      have hn1 : ¬ ((x, y) ∈ γ₁ ∨ (y, x) ∈ γ₁) := by
        rintro (h | h); exact hncb (Or.inl (hsub h)); exact hncb (Or.inr (hsub h))
      have hn2 : ¬ ((x, y) ∈ coboundaryBonds S \ γ₁ ∨ (y, x) ∈ coboundaryBonds S \ γ₁) := by
        rintro (h | h)
        · exact hncb (Or.inl (Finset.mem_sdiff.mp h).1)
        · exact hncb (Or.inr (Finset.mem_sdiff.mp h).1)
      rw [mul_assoc, hsign, mul_one]
      unfold flippedJ; rw [ite_eq_right hn1, ite_eq_right hn2]
  · have hJ0 : LatticeGibbs.Planar.J β x y = 0 := by
      unfold LatticeGibbs.Planar.J; rw [ite_eq_right hnn]
    unfold flippedJ; simp [hJ0]

lemma flippedJ_spin_flip_trapezoid (R : ℕ) (T r r' a : ℝ) (x y : Site) :
    flippedJ (betaScale R) (bondsI R r ∪ bondsJ R T r' a) x y *
      (if x ∈ trapezoidSites R T r r' a then (-1 : ℝ) else 1) *
      (if y ∈ trapezoidSites R T r r' a then (-1 : ℝ) else 1) =
    flippedJ (betaScale R) (bondsL R T r r' a) x y :=
  flippedJ_spin_flip_general (betaScale R) (trapezoidSites R T r r' a)
    (bondsI R r ∪ bondsJ R T r' a) (bondsI_union_bondsJ_subset_coboundary R T r r' a) x y

/-! ### Part 5: Connecting `generalIsingExpect` / `Sec4FiniteBox` with `FoundationA.boxMean` -/

lemma generalIsingWeight_eq_weight (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ)
    (σ : Λ → Bool) :
    generalIsingWeight Λ J h σ =
      LatticeGibbs.weight (fun x y : Λ => J x.1 y.1) (fun x : Λ => h x.1) σ := by
  unfold generalIsingWeight LatticeGibbs.weight LatticeGibbs.interaction
  simp only [Nat.cast_ofNat]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change J x.1 y.1 * spinVal (σ x) * spinVal (σ y) = J x.1 y.1 * (spinVal (σ x) * spinVal (σ y))
  ring

lemma generalIsingZ_eq_partitionFn (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ) :
    generalIsingZ Λ J h =
      LatticeGibbs.partitionFn (fun x y : Λ => J x.1 y.1) (fun x : Λ => h x.1) := by
  unfold generalIsingZ LatticeGibbs.partitionFn
  exact Finset.sum_congr rfl fun σ _ => generalIsingWeight_eq_weight Λ J h σ

lemma generalIsingExpect_eq_gibbsMean (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ)
    (F : (Λ → Bool) → ℝ) :
    generalIsingExpect Λ J h F =
      LatticeGibbs.gibbsMean (fun x y : Λ => J x.1 y.1) (fun x : Λ => h x.1) F := by
  unfold generalIsingExpect LatticeGibbs.gibbsMean
  rw [generalIsingZ_eq_partitionFn]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [generalIsingWeight_eq_weight]

/-- Griffiths I on finite boxes in `generalIsingExpect` form, directly from `FoundationA.Griffiths`. -/
lemma generalIsingExpect_griffiths1 (Λ : Finset Site) (J' : Site → Site → ℝ) (h' : Site → ℝ)
    (hJ' : ∀ x y, 0 ≤ J' x y) (hh' : ∀ x, 0 ≤ h' x) (A : Finset Λ) :
    0 ≤ generalIsingExpect Λ J' h' (finSpinProd Λ A) := by
  rw [generalIsingExpect_eq_gibbsMean]
  let e : Λ → ℕ := fun x => if x ∈ A then 1 else 0
  have hprod : finSpinProd Λ A = LatticeGibbs.spinProd e := by
    funext σ
    unfold finSpinProd LatticeGibbs.spinProd
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => x ∈ A)]
    have h1 : ∏ x ∈ Finset.univ.filter (fun x => x ∈ A), LatticeGibbs.spin (σ x) ^ e x =
        ∏ x ∈ A, spinVal (σ x) := by
      have hf : Finset.univ.filter (fun x : Λ => x ∈ A) = A := by ext x; simp
      rw [hf]
      exact Finset.prod_congr rfl fun x hx => by simp [e, hx, LatticeGibbs.spin, spinVal]
    have h2 : ∏ x ∈ Finset.univ.filter (fun x => x ∉ A), LatticeGibbs.spin (σ x) ^ e x = 1 :=
      Finset.prod_eq_one fun x hx => by
        have hnx : x ∉ A := (Finset.mem_filter.mp hx).2
        simp [e, hnx]
    rw [h1, h2, mul_one]
  rw [hprod]
  exact LatticeGibbs.gibbsMean_spinProd_nonneg (fun x y : Λ => J' x.1 y.1)
    (fun x y => hJ' x.1 y.1) (fun x : Λ => h' x.1) (fun x => hh' x.1) e

/-- Griffiths II field monotonicity on finite boxes in `generalIsingExpect` form, directly from
`FoundationA.Griffiths`. -/
lemma generalIsingExpect_griffiths2_mag (Λ : Finset Site) (J : Site → Site → ℝ)
    (hJ : ∀ x y, 0 ≤ J x y) (h₁ h₂ : Site → ℝ)
    (hh₁ : ∀ x, 0 ≤ h₁ x) (hle : ∀ x, h₁ x ≤ h₂ x) (x : Λ) :
    generalIsingExpect Λ J h₁ (finSpinProd Λ {x}) ≤
      generalIsingExpect Λ J h₂ (finSpinProd Λ {x}) := by
  rw [generalIsingExpect_eq_gibbsMean, generalIsingExpect_eq_gibbsMean]
  have hprod : finSpinProd Λ {x} = LatticeGibbs.spinProd (Pi.single x 1) := by
    funext σ
    rw [LatticeGibbs.spinProd_single]
    simp [finSpinProd, spinVal, LatticeGibbs.spin]
  rw [hprod]
  exact LatticeGibbs.gibbsMean_spinProd_mono (fun u v : Λ => J u.1 v.1) (fun u v : Λ => J u.1 v.1)
    (fun u v => hJ u.1 v.1) (fun _ _ => le_rfl)
    (fun u : Λ => h₁ u.1) (fun u : Λ => h₂ u.1)
    (fun u => hh₁ u.1) (fun u => hle u.1) (Pi.single x 1)

/-- Finite support (all endpoints) of a bond set `γ`. -/
def bondEndpoints (γ : Finset (Site × Site)) : Finset Site :=
  γ.biUnion fun e => {e.1, e.2}

/-- Localness of `disorderObs R γ`. -/
lemma local_disorderObs (R : ℕ) (γ : Finset (Site × Site)) :
    LatticeGibbs.Local (disorderObs R γ) := by
  unfold disorderObs
  refine LatticeGibbs.Local.finprod γ _ fun e _ => ?_
  have hprod := (LatticeGibbs.coord_local e.1).prod (LatticeGibbs.coord_local e.2)
  simpa only [mul_assoc] using hprod.comp_real (fun t => Real.exp (-2 * betaScale R * t))

/-- Localness of `trapSumInd S m`. -/
lemma local_trapSumInd (S : Finset Site) (m : ℤ) :
    LatticeGibbs.Local (trapSumInd S m) := by
  refine ⟨S, fun σ τ h => ?_⟩
  unfold trapSumInd trapSumInt
  have hsum : (∑ x ∈ S, if σ x then (1 : ℤ) else -1) = ∑ x ∈ S, if τ x then (1 : ℤ) else -1 :=
    Finset.sum_congr rfl fun x hx => by rw [h x hx]
  rw [hsum]

/-- Localness of `trapMagObs R T r r' a`. -/
lemma local_trapMagObs (R : ℕ) (T r r' a : ℝ) :
    LatticeGibbs.Local (trapMagObs R T r r' a) := by
  unfold trapMagObs
  have hsum : LatticeGibbs.Local (fun σ => ∑ x ∈ trapezoidSites R T r r' a, LatticeGibbs.coord x σ) :=
    LatticeGibbs.Local.finsum _ _ fun x _ => LatticeGibbs.coord_local x
  exact hsum.comp_real (fun t => (R : ℝ) ^ (-(15 / 8 : ℝ)) * t)

/-- Plus boundary field extended to all of `Site` for `boxField`. -/
def plusBoxFieldExt (β u : ℝ) (Λ : Finset Site) (x : Site) : ℝ :=
  u + ((∑' y, LatticeGibbs.Planar.J β x y) - ∑ y ∈ Λ, LatticeGibbs.Planar.J β x y)

lemma plusBoxFieldExt_eq (β u : ℝ) (Λ : Finset Site) (x : Λ) :
    plusBoxFieldExt β u Λ x.1 =
      LatticeGibbs.boxField (LatticeGibbs.Planar.J β) .plus (fun _ => u) Λ x := rfl

lemma plusBoxFieldExt_nonneg {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (Λ : Finset Site) (x : Site) :
    0 ≤ plusBoxFieldExt β u Λ x := by
  unfold plusBoxFieldExt
  have hJ := LatticeGibbs.Planar.ferro hβ
  exact add_nonneg hu (sub_nonneg.mpr ((hJ.summable x).sum_le_tsum Λ (fun y _ => hJ.nonneg x y)))

/-- Key finite-box reweighting identity: if `Λ` contains all endpoints of a well-oriented bond set
`γ`, then `generalIsingWeight Λ (flippedJ β γ) g σ = generalIsingWeight Λ (J β) g σ * disorderObs R γ (extend Λ σ)`. -/
lemma generalIsingWeight_flippedJ_eq (R : ℕ) (γ : Finset (Site × Site))
    (hγ : WellOrientedBonds γ) (Λ : Finset Site) (hΛ : bondEndpoints γ ⊆ Λ)
    (g : Site → ℝ) (σ : Λ → Bool) :
    generalIsingWeight Λ (flippedJ (betaScale R) γ) g σ =
      generalIsingWeight Λ (LatticeGibbs.Planar.J (betaScale R)) g σ *
        disorderObs R γ (LatticeGibbs.extend Λ σ) := by
  unfold generalIsingWeight disorderObs
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hdiff :
      (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ,
        (flippedJ (betaScale R) γ x.1 y.1 - LatticeGibbs.Planar.J (betaScale R) x.1 y.1) *
          spinVal (σ x) * spinVal (σ y)) =
      ∑ e ∈ γ, -2 * betaScale R *
        LatticeGibbs.coord e.1 (LatticeGibbs.extend Λ σ) *
        LatticeGibbs.coord e.2 (LatticeGibbs.extend Λ σ) := by
    have hpt : ∀ (x y : Λ),
        (flippedJ (betaScale R) γ x.1 y.1 - LatticeGibbs.Planar.J (betaScale R) x.1 y.1) *
          spinVal (σ x) * spinVal (σ y) =
        (if (x.1, y.1) ∈ γ then -2 * betaScale R * spinVal (σ x) * spinVal (σ y) else 0) +
        (if (y.1, x.1) ∈ γ then -2 * betaScale R * spinVal (σ x) * spinVal (σ y) else 0) := by
      intro x y
      unfold flippedJ
      by_cases h1 : (x.1, y.1) ∈ γ
      · have h2 : (y.1, x.1) ∉ γ := hγ.not_symm h1
        have hnn : |x.1.1 - y.1.1| + |x.1.2 - y.1.2| = 1 := (hγ (x.1, y.1) h1).1
        have hJ : LatticeGibbs.Planar.J (betaScale R) x.1 y.1 = betaScale R := by
          unfold LatticeGibbs.Planar.J; rw [if_pos hnn]
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, hJ]; ring
      · by_cases h2 : (y.1, x.1) ∈ γ
        · have hnn : |y.1.1 - x.1.1| + |y.1.2 - x.1.2| = 1 := (hγ (y.1, x.1) h2).1
          have hnn' : |x.1.1 - y.1.1| + |x.1.2 - y.1.2| = 1 := by
            rw [abs_sub_comm x.1.1 y.1.1, abs_sub_comm x.1.2 y.1.2]; exact hnn
          have hJ : LatticeGibbs.Planar.J (betaScale R) x.1 y.1 = betaScale R := by
            unfold LatticeGibbs.Planar.J; rw [if_pos hnn']
          rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, hJ]; ring
        · rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsum1 :
        (∑ x : Λ, ∑ y : Λ, if (x.1, y.1) ∈ γ then -2 * betaScale R * spinVal (σ x) * spinVal (σ y) else 0) =
        ∑ e ∈ γ, -2 * betaScale R *
          LatticeGibbs.coord e.1 (LatticeGibbs.extend Λ σ) *
          LatticeGibbs.coord e.2 (LatticeGibbs.extend Λ σ) := by
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (p : Λ × Λ) _ => (p.1.1, p.2.1)) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
      · intro e he
        have he1 : e.1 ∈ Λ := hΛ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
        have he2 : e.2 ∈ Λ := hΛ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
        exact ⟨(⟨e.1, he1⟩, ⟨e.2, he2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      · intro p _
        simp only [LatticeGibbs.coord, LatticeGibbs.extend, dite_eq_left p.1.2, dite_eq_left p.2.2,
          LatticeGibbs.spin, spinVal]
    have hsum2 :
        (∑ x : Λ, ∑ y : Λ, if (y.1, x.1) ∈ γ then -2 * betaScale R * spinVal (σ x) * spinVal (σ y) else 0) =
        ∑ e ∈ γ, -2 * betaScale R *
          LatticeGibbs.coord e.1 (LatticeGibbs.extend Λ σ) *
          LatticeGibbs.coord e.2 (LatticeGibbs.extend Λ σ) := by
      rw [Finset.sum_comm]
      have : ∀ y x : Λ,
          (if (y.1, x.1) ∈ γ then -2 * betaScale R * spinVal (σ x) * spinVal (σ y) else 0) =
          (if (y.1, x.1) ∈ γ then -2 * betaScale R * spinVal (σ y) * spinVal (σ x) else 0) :=
        fun y x => by split_ifs <;> ring
      simp_rw [this]
      exact hsum1
    rw [hsum1, hsum2]; ring
  have hsub_eq :
      (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, flippedJ (betaScale R) γ x.1 y.1 * spinVal (σ x) * spinVal (σ y)) -
      (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, LatticeGibbs.Planar.J (betaScale R) x.1 y.1 * spinVal (σ x) * spinVal (σ y)) =
      (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ,
        (flippedJ (betaScale R) γ x.1 y.1 - LatticeGibbs.Planar.J (betaScale R) x.1 y.1) *
          spinVal (σ x) * spinVal (σ y)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  linarith

lemma boxMean_disorderObs_eq (R : ℕ) (u : ℝ) (γ : Finset (Site × Site))
    (hγ : WellOrientedBonds γ) (Λ : Finset Site) (hΛ : bondEndpoints γ ⊆ Λ) :
    LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u) Λ
      (disorderObs R γ) =
    generalIsingZ Λ (flippedJ (betaScale R) γ) (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) /
      generalIsingZ Λ (LatticeGibbs.Planar.J (betaScale R))
        (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) := by
  change LatticeGibbs.gibbsMean (fun x y : Λ => LatticeGibbs.Planar.J (betaScale R) x.1 y.1)
    (fun x : Λ => plusBoxFieldExt (betaScale R) (fieldScale R u) Λ x.1)
    (fun σ => disorderObs R γ (LatticeGibbs.extend Λ σ)) = _
  rw [← generalIsingExpect_eq_gibbsMean]
  unfold generalIsingExpect generalIsingZ
  congr 1
  exact Finset.sum_congr rfl fun σ _ =>
    (generalIsingWeight_flippedJ_eq R γ hγ Λ hΛ _ σ).symm

lemma boxMean_disorderObs_mul_div_eq (R : ℕ) (u : ℝ) (γ : Finset (Site × Site))
    (hγ : WellOrientedBonds γ) (Λ : Finset Site) (hΛ : bondEndpoints γ ⊆ Λ)
    (F : (Site → Bool) → ℝ) :
    LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u) Λ
      (fun σ => disorderObs R γ σ * F σ) /
    LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u) Λ
      (disorderObs R γ) =
    generalIsingExpect Λ (flippedJ (betaScale R) γ)
      (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) (fun σ => F (LatticeGibbs.extend Λ σ)) := by
  have hZb_pos : 0 < generalIsingZ Λ (LatticeGibbs.Planar.J (betaScale R))
      (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) := generalIsingZ_pos_box _ _ _
  have hnum : LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
      (fun _ => fieldScale R u) Λ (fun σ => disorderObs R γ σ * F σ) =
      (∑ σ : Λ → Bool,
        generalIsingWeight Λ (flippedJ (betaScale R) γ)
          (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) σ * F (LatticeGibbs.extend Λ σ)) /
      generalIsingZ Λ (LatticeGibbs.Planar.J (betaScale R))
        (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) := by
    change LatticeGibbs.gibbsMean (fun x y : Λ => LatticeGibbs.Planar.J (betaScale R) x.1 y.1)
      (fun x : Λ => plusBoxFieldExt (betaScale R) (fieldScale R u) Λ x.1)
      (fun σ => disorderObs R γ (LatticeGibbs.extend Λ σ) * F (LatticeGibbs.extend Λ σ)) = _
    rw [← generalIsingExpect_eq_gibbsMean]
    unfold generalIsingExpect
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [generalIsingWeight_flippedJ_eq R γ hγ Λ hΛ _ σ]; ring
  rw [hnum, boxMean_disorderObs_eq R u γ hγ Λ hΛ]
  unfold generalIsingExpect
  rw [div_div_div_cancel_right₀ hZb_pos.ne']

/-! ### Part 6: Infinite-Volume Flipped-Bond Positivity, Monotonicity, and `xLaw` -/

/-- Infinite-volume lower bound and positivity for any well-oriented flipped-bond observable `D_γ`. -/
theorem state_disorderObs_pos (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (γ : Finset (Site × Site))
    (hγ : WellOrientedBonds γ) :
    0 < LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R γ) := by
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have ht := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
    (local_disorderObs R γ)
  set M : ℝ := 2 * betaScale R * (γ.card : ℝ)
  have hle : Real.exp (-M) ≤
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (disorderObs R γ) := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop (bondEndpoints γ)] with Λ hΛ
    rw [boxMean_disorderObs_eq R u γ hγ Λ hΛ]
    refine finBox_flipped_ratio_pos_lower Λ (LatticeGibbs.Planar.J (betaScale R))
      (flippedJ (betaScale R) γ) _ M ?_
    have hpt : ∀ x y : Λ,
        |LatticeGibbs.Planar.J (betaScale R) x.1 y.1 - flippedJ (betaScale R) γ x.1 y.1| =
        (if (x.1, y.1) ∈ γ then 2 * betaScale R else 0) +
        (if (y.1, x.1) ∈ γ then 2 * betaScale R else 0) := by
      intro x y
      unfold flippedJ
      by_cases h1 : (x.1, y.1) ∈ γ
      · have h2 : (y.1, x.1) ∉ γ := hγ.not_symm h1
        have hJeq : LatticeGibbs.Planar.J (betaScale R) x.1 y.1 = betaScale R := by
          unfold LatticeGibbs.Planar.J; rw [if_pos (hγ _ h1).1]
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, hJeq, sub_neg_eq_add,
          abs_of_pos (by linarith [betaScale_pos R])]; ring
      · by_cases h2 : (y.1, x.1) ∈ γ
        · have hnn' : |x.1.1 - y.1.1| + |x.1.2 - y.1.2| = 1 := by
            rw [abs_sub_comm x.1.1, abs_sub_comm x.1.2]; exact (hγ _ h2).1
          have hJeq : LatticeGibbs.Planar.J (betaScale R) x.1 y.1 = betaScale R := by
            unfold LatticeGibbs.Planar.J; rw [if_pos hnn']
          rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, hJeq, sub_neg_eq_add,
            abs_of_pos (by linarith [betaScale_pos R])]; ring
        · rw [if_neg (by tauto), if_neg h1, if_neg h2, sub_self, abs_zero, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hs1 : (∑ x : Λ, ∑ y : Λ, if (x.1, y.1) ∈ γ then 2 * betaScale R else 0) =
        2 * betaScale R * (γ.card : ℝ) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun p : Λ × Λ => (p.1.1, p.2.1) ∈ γ)).card = γ.card := by
        refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_filter.mp hp).2
        · intro p₁ _ p₂ _ h
          exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
        · intro e he
          exact ⟨(⟨e.1, hΛ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩,
            ⟨e.2, hΛ (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      rw [hcard]; ring
    have hs2 : (∑ x : Λ, ∑ y : Λ, if (y.1, x.1) ∈ γ then 2 * betaScale R else 0) =
        2 * betaScale R * (γ.card : ℝ) := by
      rw [Finset.sum_comm]; exact hs1
    rw [hs1, hs2]; dsimp [M]; linarith
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Infinite-volume field monotonicity for any well-oriented flipped-bond observable `D_γ`. -/
theorem state_disorderObs_le_zero (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (γ : Finset (Site × Site))
    (hγ : WellOrientedBonds γ) :
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R γ) ≤
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0)
      (disorderObs R γ) := by
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have ht_u := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
    (local_disorderObs R γ)
  have ht_0 := LatticeGibbs.tendsto_boxMean hJ (fun _ => (le_rfl : (0 : ℝ) ≤ 0)) .plus
    (local_disorderObs R γ)
  refine le_of_tendsto_of_tendsto ht_u ht_0 ?_
  filter_upwards [eventually_ge_atTop (bondEndpoints γ)] with Λ hΛ
  rw [boxMean_disorderObs_eq R u γ hγ Λ hΛ]
  have h0_eq : LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0) Λ
      (disorderObs R γ) =
      generalIsingZ Λ (flippedJ (betaScale R) γ) (plusBoxFieldExt (betaScale R) 0 Λ) /
      generalIsingZ Λ (LatticeGibbs.Planar.J (betaScale R)) (plusBoxFieldExt (betaScale R) 0 Λ) := by
    simpa only [fieldScale_zero] using boxMean_disorderObs_eq R 0 γ hγ Λ hΛ
  rw [h0_eq]
  have hanti := finBox_flipped_ratio_antitone Λ (LatticeGibbs.Planar.J (betaScale R))
    (flippedJ (betaScale R) γ)
    (fun x => (∑' y, LatticeGibbs.Planar.J (betaScale R) x y) -
      ∑ y ∈ Λ, LatticeGibbs.Planar.J (betaScale R) x y)
    (fun _ => 1)
    (fun x y => (LatticeGibbs.Planar.ferro (betaScale_nonneg R)).nonneg x y)
    (abs_flippedJ_le (betaScale R) (betaScale_nonneg R) γ)
    (fun x => sub_nonneg.mpr ((hJ.summable x).sum_le_tsum Λ (fun y _ => hJ.nonneg x y)))
    (fun _ => zero_le_one)
    (generalIsingExpect_griffiths1 Λ)
    (a := 0) (b := fieldScale R u) le_rfl (fieldScale_nonneg R hu)
  have hf_eq : ∀ s : ℝ,
      (fun x => ((∑' y, LatticeGibbs.Planar.J (betaScale R) x y) -
        ∑ y ∈ Λ, LatticeGibbs.Planar.J (betaScale R) x y) + s * 1) =
      plusBoxFieldExt (betaScale R) s Λ := by
    intro s; funext x; unfold plusBoxFieldExt; ring
  simpa only [hf_eq] using hanti (fieldScale_nonneg R hu)

/-- `0 ≤ Q_u(I, J) ≤ Q_0(I, J)` for `u ≥ 0`. -/
theorem qTrapezoid_le_zero_thm (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (T r r' a : ℝ) :
    0 ≤ qTrapezoid R u T r r' a ∧ qTrapezoid R u T r r' a ≤ qTrapezoid R 0 T r r' a := by
  have hγ := (wellOriented_bondsI R r).union (wellOriented_bondsJ R T r' a)
  unfold qTrapezoid
  have hpos := state_disorderObs_pos R hu _ hγ
  have hle := state_disorderObs_le_zero R hu _ hγ
  rw [fieldScale_zero]
  exact ⟨mul_nonneg (by positivity) hpos.le, mul_le_mul_of_nonneg_left hle (by positivity)⟩

/-- `0 < q(v) ≤ q(0)` for `R ≥ 1`, `v ≥ 0`. -/
theorem qLines_pos_thm (R : ℕ) (hR : 1 ≤ R) {v : ℝ} (hv : 0 ≤ v) (T r r' a : ℝ) :
    0 < qLines R v T r r' a ∧ qLines R v T r r' a ≤ qLines R 0 T r r' a := by
  have hγ := wellOriented_bondsL R T r r' a
  unfold qLines
  have hRpos : (0 : ℝ) < (R : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hR) _
  have hpos := state_disorderObs_pos R hv _ hγ
  have hle := state_disorderObs_le_zero R hv _ hγ
  rw [fieldScale_zero]
  exact ⟨mul_pos hRpos hpos, mul_le_mul_of_nonneg_left hle hRpos.le⟩

/-- `0 ≤ D_1(R, u, r) ≤ a_R(0, r)` from field monotonicity + cited
`KadanoffCeva` duality `D_1(R, 0, r) = a_R(0, r)`! -/
theorem dSingle_le_aLat_thm {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) (R : ℕ) (u r : ℝ)
    (hR : 1 ≤ R) (hu : 0 ≤ u) (hr : 1 ≤ r) :
    0 ≤ dSingle R u r ∧ dSingle R u r ≤ dualSample inp.dualPair R 0 r (-r / 2) 0 := by
  have hγ := wellOriented_bondsI R r
  have hpos : 0 ≤ dSingle R u r := by
    unfold dSingle
    exact mul_nonneg (by positivity) (state_disorderObs_pos R hu _ hγ).le
  have hle : dSingle R u r ≤ dSingle R 0 r := by
    unfold dSingle
    rw [fieldScale_zero]
    exact mul_le_mul_of_nonneg_left (state_disorderObs_le_zero R hu _ hγ) (by positivity)
  exact ⟨hpos, hle.trans_eq (inp.kadanoff_ceva_single R r hR hr)⟩

/-! ### Part 7: Concrete `xLaw` Integration, Spin-Flip Identity, Ginibre Mean, and Cosh Bound -/

private lemma trapSumInt_mem_Icc (S : Finset Site) (σ : Site → Bool) :
    trapSumInt S σ ∈ Finset.Icc (-(S.card : ℤ)) (S.card : ℤ) := by
  rw [Finset.mem_Icc]
  unfold trapSumInt
  constructor
  · calc -(S.card : ℤ) = ∑ _x ∈ S, (-1 : ℤ) := by simp
      _ ≤ ∑ x ∈ S, (if σ x then (1 : ℤ) else -1) :=
        Finset.sum_le_sum fun x _ => by cases σ x <;> norm_num
  · calc ∑ x ∈ S, (if σ x then (1 : ℤ) else -1)
        ≤ ∑ _x ∈ S, (1 : ℤ) := Finset.sum_le_sum fun x _ => by cases σ x <;> norm_num
      _ = (S.card : ℤ) := by simp

private lemma trapMagObs_eq_cast_trapSumInt (R : ℕ) (T r r' a : ℝ) (σ : Site → Bool) :
    trapMagObs R T r r' a σ =
      (R : ℝ) ^ (-(15 / 8 : ℝ)) * (trapSumInt (trapezoidSites R T r r' a) σ : ℝ) := by
  unfold trapMagObs trapSumInt
  congr 1
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold LatticeGibbs.coord LatticeGibbs.spin
  cases σ x <;> norm_num

private lemma xLawWeight_nonneg (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (T r r' a : ℝ) (m : ℤ) :
    0 ≤ xLawWeight R u T r r' a m := by
  unfold xLawWeight
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hden := state_disorderObs_pos R hu _ (wellOriented_bondsL R T r r' a)
  have hnum : 0 ≤ LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
      (fun _ => fieldScale R u)
      (fun σ => disorderObs R (bondsL R T r r' a) σ *
        trapSumInd (trapezoidSites R T r r' a) m σ) := by
    have hloc := (local_disorderObs R (bondsL R T r r' a)).prod
      (local_trapSumInd (trapezoidSites R T r r' a) m)
    refine ge_of_tendsto (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus hloc) ?_
    refine Eventually.of_forall fun Λ => ?_
    unfold LatticeGibbs.boxMean LatticeGibbs.gibbsMean
    refine div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (LatticeGibbs.weight_pos _ _ _).le ?_)
      (LatticeGibbs.partitionFn_pos _ _).le
    refine mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
    unfold trapSumInd; split_ifs <;> norm_num
  exact div_nonneg hnum hden.le

/-- Exact integration formula for `xLaw`: for EVERY function `φ : ℝ → ℝ`,
`∫ x, φ x ∂(xLaw R u T r r' a) = state (D_ℓ * (φ ∘ X)) / state D_ℓ`! -/
theorem integral_xLaw_eq (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (T r r' a : ℝ) (φ : ℝ → ℝ) :
    (∫ x, φ x ∂(xLaw R u T r r' a)) =
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (fun σ => disorderObs R (bondsL R T r r' a) σ * φ (trapMagObs R T r r' a σ)) /
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (disorderObs R (bondsL R T r r' a)) := by
  set S := trapezoidSites R T r r' a
  set I := Finset.Icc (-(S.card : ℤ)) (S.card : ℤ)
  have hint_term : ∀ m : ℤ,
      Integrable φ (ENNReal.ofReal (xLawWeight R u T r r' a m) •
        Measure.dirac ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) := fun m =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hsum_int : ∀ F : Finset ℤ,
      Integrable φ (∑ m ∈ F, ENNReal.ofReal (xLawWeight R u T r r' a m) •
        Measure.dirac ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) ∧
      (∫ x, φ x ∂(∑ m ∈ F, ENNReal.ofReal (xLawWeight R u T r r' a m) •
        Measure.dirac ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ)))) =
      ∑ m ∈ F, xLawWeight R u T r r' a m * φ ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert m F hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm]
      refine ⟨(hint_term m).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hint_term m) ih.1, ih.2,
        integral_smul_measure, integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (xLawWeight_nonneg R hu T r r' a m)]
  have hlhs : (∫ x, φ x ∂(xLaw R u T r r' a)) =
      ∑ m ∈ I, xLawWeight R u T r r' a m * φ ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ)) :=
    (hsum_int I).2
  rw [hlhs]
  unfold xLawWeight
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hloc_tot : LatticeGibbs.Local (fun σ =>
      disorderObs R (bondsL R T r r' a) σ * φ (trapMagObs R T r r' a σ)) :=
    (local_disorderObs R _).prod ((local_trapMagObs R T r r' a).comp_real φ)
  have hsum_pt : ∀ σ : Site → Bool,
      (∑ m ∈ I, disorderObs R (bondsL R T r r' a) σ * trapSumInd S m σ *
        φ ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) =
      disorderObs R (bondsL R T r r' a) σ * φ (trapMagObs R T r r' a σ) := by
    intro σ
    rw [trapMagObs_eq_cast_trapSumInt]
    rw [Finset.sum_eq_single (trapSumInt S σ)]
    · simp only [trapSumInd, if_true, mul_one]; rfl
    · intro m _ hm; simp [trapSumInd, hm.symm]
    · intro h; exact absurd (trapSumInt_mem_Icc S σ) h
  have ht1 : Tendsto (fun Λ => ∑ m ∈ I,
      LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u) Λ
        (fun σ => disorderObs R (bondsL R T r r' a) σ * trapSumInd S m σ) *
        φ ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) atTop
      (𝓝 (∑ m ∈ I, LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R u)
        (fun σ => disorderObs R (bondsL R T r r' a) σ * trapSumInd S m σ) *
        φ ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ)))) :=
    tendsto_finsetSum I fun m _ =>
      (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
        ((local_disorderObs R _).prod (local_trapSumInd S m))).mul_const _
  have ht2 := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus hloc_tot
  refine tendsto_nhds_unique ht1 (ht2.congr fun Λ => ?_)
  unfold LatticeGibbs.boxMean LatticeGibbs.gibbsMean
  have hnum_eq :
      (∑ m ∈ I,
        ((∑ σ : Λ → Bool,
          LatticeGibbs.weight (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
            (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
              (fun _ => fieldScale R u) Λ) σ *
          (disorderObs R (bondsL R T r r' a) (LatticeGibbs.extend Λ σ) *
            trapSumInd S m (LatticeGibbs.extend Λ σ))) /
          LatticeGibbs.partitionFn (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
            (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
              (fun _ => fieldScale R u) Λ)) *
        φ ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) =
      (∑ σ : Λ → Bool,
        LatticeGibbs.weight (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
          (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R u) Λ) σ *
        (disorderObs R (bondsL R T r r' a) (LatticeGibbs.extend Λ σ) *
          φ (trapMagObs R T r r' a (LatticeGibbs.extend Λ σ)))) /
      LatticeGibbs.partitionFn (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
        (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
          (fun _ => fieldScale R u) Λ) := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hsum_pt (LatticeGibbs.extend Λ σ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  exact hnum_eq.symm

/-- Concrete `xLaw` is a probability measure! -/
theorem xLaw_prob_thm (R : ℕ) {u : ℝ} (hu : 0 ≤ u) (T r r' a : ℝ) :
    IsProbabilityMeasure (xLaw R u T r r' a) := by
  refine ⟨?_⟩
  have h1 := integral_xLaw_eq R hu T r r' a (fun _ => (1 : ℝ))
  have hden := state_disorderObs_pos R hu _ (wellOriented_bondsL R T r r' a)
  simp only [mul_one, div_self hden.ne', integral_const, smul_eq_mul, mul_one,
    Measure.real_def] at h1
  have hfin : (xLaw R u T r r' a) Set.univ ≠ ⊤ := by
    have haux : ∀ F : Finset ℤ,
        (∑ m ∈ F, ENNReal.ofReal (xLawWeight R u T r r' a m) •
          Measure.dirac ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) Set.univ ≠ ⊤ := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert m F hm ih =>
        rw [Finset.sum_insert hm, Measure.add_apply]
        refine ENNReal.add_ne_top.mpr ⟨?_, ih⟩
        rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
        simp [ENNReal.ofReal_ne_top]
    exact haux _
  rw [← ENNReal.toReal_one] at h1
  exact (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.one_ne_top).mp h1

/-- Every function on `ℝ` is integrable w.r.t. the finite-support measure `xLaw`! -/
theorem xLaw_integrable_any (R : ℕ) (u T r r' a : ℝ) (φ : ℝ → ℝ) :
    Integrable φ (xLaw R u T r r' a) := by
  have haux : ∀ F : Finset ℤ,
      Integrable φ (∑ m ∈ F, ENNReal.ofReal (xLawWeight R u T r r' a m) •
        Measure.dirac ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert m F hm ih =>
      rw [Finset.sum_insert hm]
      exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
  exact haux _

/-- Exact infinite-volume spin-flip identity (equation (4.5))
proved by passing `Sec4FiniteBox.finBox_spin_flip_identity` to `Λ ↑ ℤ²` via `tendsto_boxMean`! -/
theorem spin_flip_identity_thm (R : ℕ) (hR : 1 ≤ R) {u : ℝ} (hu : 0 ≤ u) (T r r' a : ℝ) :
    qTrapezoid R u T r r' a =
      qLines R u T r r' a * (∫ x, Real.exp (-2 * u * x) ∂(xLaw R u T r r' a)) ∧
    qTrapezoid R 0 T r r' a = qLines R 0 T r r' a := by
  have hcore : ∀ v : ℝ, 0 ≤ v →
      qTrapezoid R v T r r' a =
        qLines R v T r r' a * (∫ x, Real.exp (-2 * v * x) ∂(xLaw R v T r r' a)) := by
    intro v hv
    rw [integral_xLaw_eq R hv T r r' a (fun x => Real.exp (-2 * v * x))]
    unfold qTrapezoid qLines
    have hden := state_disorderObs_pos R hv _ (wellOriented_bondsL R T r r' a)
    rw [mul_assoc, mul_div_cancel₀ _ hden.ne']
    congr 1
    have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
    have hγ1 := (wellOriented_bondsI R r).union (wellOriented_bondsJ R T r' a)
    have hγ2 := wellOriented_bondsL R T r r' a
    have ht1 := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv) .plus
      (local_disorderObs R (bondsI R r ∪ bondsJ R T r' a))
    have ht2 := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv) .plus
      ((local_disorderObs R (bondsL R T r r' a)).prod
        ((local_trapMagObs R T r r' a).comp_real (fun x => Real.exp (-2 * v * x))))
    set S := trapezoidSites R T r r' a
    -- Enlarged box `Λ₀` containing `S`, all 1-neighbors of `S`, and all bond endpoints
    let nbrs : Finset Site := S.biUnion fun x =>
      {x, (x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}
    let Λ₀ : Finset Site := nbrs ∪ bondEndpoints (bondsI R r ∪ bondsJ R T r' a) ∪
      bondEndpoints (bondsL R T r r' a)
    refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
    filter_upwards [eventually_ge_atTop Λ₀] with Λ hΛ
    have hΛ1 : bondEndpoints (bondsI R r ∪ bondsJ R T r' a) ⊆ Λ :=
      Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hΛ
    have hΛ2 : bondEndpoints (bondsL R T r r' a) ⊆ Λ :=
      Finset.Subset.trans Finset.subset_union_right hΛ
    have hnbrs : nbrs ⊆ Λ :=
      Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hΛ
    have hbdry_zero : ∀ x ∈ S,
        ((∑' y, LatticeGibbs.Planar.J (betaScale R) x y) -
          ∑ y ∈ Λ, LatticeGibbs.Planar.J (betaScale R) x y) = 0 := by
      intro x hx
      have hsupp : ∀ y : Site, LatticeGibbs.Planar.J (betaScale R) x y ≠ 0 → y ∈ Λ := by
        intro y hy
        unfold LatticeGibbs.Planar.J at hy
        have hnn : |x.1 - y.1| + |x.2 - y.2| = 1 := by
          by_contra hne; exact hy (if_neg hne)
        have hmem_n : y ∈ nbrs := by
          simp only [nbrs, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨x, hx, ?_⟩
          rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
          simp only [Prod.mk.injEq] at *
          have ha : 0 ≤ |x1 - y1| := abs_nonneg _
          have hb : 0 ≤ |x2 - y2| := abs_nonneg _
          have hcase : (|x1 - y1| = 1 ∧ |x2 - y2| = 0) ∨ (|x1 - y1| = 0 ∧ |x2 - y2| = 1) := by omega
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hy2 : y2 = x2 := by have := abs_eq_zero.mp h2; omega
            rcases eq_or_eq_neg_of_abs_eq h1 with h | h
            · right; right; left; exact ⟨by omega, hy2⟩
            · right; left; exact ⟨by omega, hy2⟩
          · have hy1 : y1 = x1 := by have := abs_eq_zero.mp h1; omega
            rcases eq_or_eq_neg_of_abs_eq h2 with h | h
            · right; right; right; right; exact ⟨hy1, by omega⟩
            · right; right; right; left; exact ⟨hy1, by omega⟩
        exact hnbrs hmem_n
      rw [tsum_eq_sum (s := Λ) (fun y hy => by by_contra hne; exact hy (hsupp y hne)), sub_self]
    have hsf := finBox_spin_flip_identity Λ S
      (LatticeGibbs.Planar.J (betaScale R))
      (flippedJ (betaScale R) (bondsI R r ∪ bondsJ R T r' a))
      (flippedJ (betaScale R) (bondsL R T r r' a))
      (fieldScale R v)
      (fun x => (∑' y, LatticeGibbs.Planar.J (betaScale R) x y) -
        ∑ y ∈ Λ, LatticeGibbs.Planar.J (betaScale R) x y)
      hbdry_zero
      (fun x _ y _ => flippedJ_spin_flip_trapezoid R T r r' a x y)
    dsimp only at hsf
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hS_sub : S ⊆ Λ := fun x hx => hnbrs (Finset.mem_biUnion.mpr ⟨x, hx, by simp⟩)
    have hexp_arg : ∀ σ : Λ → Bool,
        -2 * fieldScale R v * (∑ x : Λ, if x.1 ∈ S then spinVal (σ x) else 0) =
        -2 * v * trapMagObs R T r r' a (LatticeGibbs.extend Λ σ) := by
      intro σ
      unfold fieldScale trapMagObs
      have hsum_eq : (∑ x : Λ, if x.1 ∈ S then spinVal (σ x) else 0) =
          ∑ x ∈ S, LatticeGibbs.coord x (LatticeGibbs.extend Λ σ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, hS_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        · intro x _
          simp only [LatticeGibbs.coord, LatticeGibbs.extend, dite_eq_left x.2, LatticeGibbs.spin, spinVal]
      rw [hsum_eq, Real.rpow_neg hRpos.le, div_eq_mul_inv]
      ring
    have hLHS := boxMean_disorderObs_eq R v (bondsI R r ∪ bondsJ R T r' a) hγ1 Λ hΛ1
    have hRHS1 := boxMean_disorderObs_eq R v (bondsL R T r r' a) hγ2 Λ hΛ2
    have hRHS2 := boxMean_disorderObs_mul_div_eq R v (bondsL R T r r' a) hγ2 Λ hΛ2
      (fun σ => Real.exp (-2 * v * trapMagObs R T r r' a σ))
    have hbm_pos : 0 < LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R v) Λ (disorderObs R (bondsL R T r r' a)) := by
      rw [hRHS1]
      exact div_pos (generalIsingZ_pos_box _ _ _) (generalIsingZ_pos_box _ _ _)
    have hsf' :
        generalIsingZ Λ (flippedJ (betaScale R) (bondsI R r ∪ bondsJ R T r' a))
          (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ) /
        generalIsingZ Λ (LatticeGibbs.Planar.J (betaScale R))
          (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ) =
        (generalIsingZ Λ (flippedJ (betaScale R) (bondsL R T r r' a))
          (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ) /
        generalIsingZ Λ (LatticeGibbs.Planar.J (betaScale R))
          (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)) *
        generalIsingExpect Λ (flippedJ (betaScale R) (bondsL R T r r' a))
          (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)
          (fun σ => Real.exp (-2 * fieldScale R v * ∑ x : Λ, if x.1 ∈ S then spinVal (σ x) else 0)) :=
      hsf
    have hcongr : generalIsingExpect Λ (flippedJ (betaScale R) (bondsL R T r r' a))
        (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)
        (fun σ => Real.exp (-2 * fieldScale R v * ∑ x : Λ, if x.1 ∈ S then spinVal (σ x) else 0)) =
        generalIsingExpect Λ (flippedJ (betaScale R) (bondsL R T r r' a))
        (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)
        (fun σ => Real.exp (-2 * v * trapMagObs R T r r' a (LatticeGibbs.extend Λ σ))) := by
      unfold generalIsingExpect
      congr 1; refine Finset.sum_congr rfl fun σ _ => by dsimp only; rw [hexp_arg σ]
    rw [hLHS, hsf', ← hRHS1, hcongr, ← hRHS2, mul_div_cancel₀ _ hbm_pos.ne']
  refine ⟨hcore u hu, ?_⟩
  have h0 := hcore 0 le_rfl
  have hint1 : (∫ x, Real.exp (-2 * 0 * x) ∂(xLaw R 0 T r r' a)) = 1 := by
    have : IsProbabilityMeasure (xLaw R 0 T r r' a) := xLaw_prob_thm R le_rfl T r r' a
    simp
  rw [hint1, mul_one] at h0
  exact h0

/-- Ginibre upper bound on `⟨X(S_R)⟩_u^ℓ` for `R ≥ 1` and `u ≥ 0`. -/
theorem meanX_upper_ginibre_thm (R : ℕ) (hR : 1 ≤ R) {u : ℝ} (hu : 0 ≤ u) (T r r' a : ℝ) :
    (∫ x, x ∂(xLaw R u T r r' a)) ≤ (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u * discArea R T r r' a := by
  rw [integral_xLaw_eq R hu T r r' a (fun x => x)]
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hγ := wellOriented_bondsL R T r r' a
  have hden_pos := state_disorderObs_pos R hu _ hγ
  have ht_lhs := (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
    ((local_disorderObs R (bondsL R T r r' a)).prod (local_trapMagObs R T r r' a))).div
    (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
      (local_disorderObs R (bondsL R T r r' a)))
    hden_pos.ne'
  have ht_rhs := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
    (local_trapMagObs R T r r' a)
  set S := trapezoidSites R T r r' a
  have hle : LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
      (fun _ => fieldScale R u)
      (fun σ => disorderObs R (bondsL R T r r' a) σ * trapMagObs R T r r' a σ) /
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R (bondsL R T r r' a)) ≤
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (trapMagObs R T r r' a) := by
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop (S ∪ bondEndpoints (bondsL R T r r' a))] with Λ hΛ
    have hΛS : S ⊆ Λ := Finset.Subset.trans Finset.subset_union_left hΛ
    have hΛγ : bondEndpoints (bondsL R T r r' a) ⊆ Λ :=
      Finset.Subset.trans Finset.subset_union_right hΛ
    dsimp only [Pi.div_apply]
    rw [boxMean_disorderObs_mul_div_eq R u (bondsL R T r r' a) hγ Λ hΛγ (trapMagObs R T r r' a)]
    have hbm_eq : LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R u) Λ (trapMagObs R T r r' a) =
        generalIsingExpect Λ (LatticeGibbs.Planar.J (betaScale R))
          (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ)
          (fun σ => trapMagObs R T r r' a (LatticeGibbs.extend Λ σ)) := by
      unfold LatticeGibbs.boxMean
      rw [generalIsingExpect_eq_gibbsMean]; rfl
    rw [hbm_eq]
    let w : Site → ℝ := fun x => if x ∈ S then (R : ℝ) ^ (-(15 / 8 : ℝ)) else 0
    have hw_nn : ∀ x, 0 ≤ w x := fun x => by dsimp [w]; split_ifs <;> positivity
    have hobs_eq : ∀ σ : Λ → Bool,
        trapMagObs R T r r' a (LatticeGibbs.extend Λ σ) = ∑ x : Λ, w x.1 * spinVal (σ x) := by
      intro σ
      unfold trapMagObs
      rw [Finset.mul_sum]
      have h1 : (∑ x : Λ, w x.1 * spinVal (σ x)) =
          ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ S), (R : ℝ) ^ (-(15 / 8 : ℝ)) * spinVal (σ x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Λ => x.1 ∈ S)]
        have hzero : (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∉ S), w x.1 * spinVal (σ x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [w, (Finset.mem_filter.mp hx).2]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun x hx => by simp [w, (Finset.mem_filter.mp hx).2]
      rw [h1]
      refine (Finset.sum_bij (fun (x : Λ) _ => x.1) ?_ ?_ ?_ ?_).symm
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, hΛS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro x _
        simp only [LatticeGibbs.coord, LatticeGibbs.extend, dite_eq_left x.2, LatticeGibbs.spin, spinVal]
    simp_rw [hobs_eq]
    exact finBox_meanX_upper_ginibre Λ (LatticeGibbs.Planar.J (betaScale R))
      (flippedJ (betaScale R) (bondsL R T r r' a))
      (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ) w
      (fun x y => hJ.nonneg x y)
      (abs_flippedJ_le (betaScale R) (betaScale_nonneg R) _)
      (plusBoxFieldExt_nonneg (betaScale_nonneg R) (fieldScale_nonneg R hu) Λ)
      hw_nn (generalIsingExpect_griffiths1 Λ)
  -- Evaluate `state (trapMagObs)` by linearity and translation invariance
  have hstate_eq : LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
      (fun _ => fieldScale R u) (trapMagObs R T r r' a) =
      (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u * discArea R T r r' a := by
    have hsum_t : Tendsto (fun Λ =>
        (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
          LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R u) Λ (LatticeGibbs.coord x)) atTop
        (𝓝 ((R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
          LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R u) (LatticeGibbs.coord x))) :=
      (tendsto_finsetSum S fun x _ =>
        LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu) .plus
          (LatticeGibbs.coord_local x)).const_mul _
    have hbm_lin : ∀ Λ : Finset Site,
        LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u) Λ
          (trapMagObs R T r r' a) =
        (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
          LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R u) Λ (LatticeGibbs.coord x) := by
      intro Λ
      unfold LatticeGibbs.boxMean LatticeGibbs.gibbsMean trapMagObs
      rw [← Finset.sum_div, mul_div_assoc', Finset.mul_sum]
      congr 1
      have h1 :
          (∑ σ : Λ → Bool,
            LatticeGibbs.weight (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
              (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
                (fun _ => fieldScale R u) Λ) σ *
            ((R : ℝ) ^ (-(15 / 8 : ℝ)) *
              ∑ x ∈ S, LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) =
          ∑ σ : Λ → Bool, ∑ x ∈ S,
            (R : ℝ) ^ (-(15 / 8 : ℝ)) *
              (LatticeGibbs.weight (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
                (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
                  (fun _ => fieldScale R u) Λ) σ *
                LatticeGibbs.coord x (LatticeGibbs.extend Λ σ)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      dsimp only
      change (∑ σ : Λ → Bool,
            LatticeGibbs.weight (LatticeGibbs.boxJ (LatticeGibbs.Planar.J (betaScale R)) Λ)
              (LatticeGibbs.boxField (LatticeGibbs.Planar.J (betaScale R)) .plus
                (fun _ => fieldScale R u) Λ) σ *
            ((R : ℝ) ^ (-(15 / 8 : ℝ)) *
              ∑ x ∈ S, LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) = _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    have heq := tendsto_nhds_unique (ht_rhs.congr hbm_lin) hsum_t
    rw [heq]
    simp_rw [state_coord_eq_mLat R hu]
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold discArea
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hpow : (R : ℝ) ^ (-(15 / 8 : ℝ)) = (R : ℝ) ^ (1 / 8 : ℝ) / (R : ℝ) ^ 2 := by
      rw [show (-(15 / 8 : ℝ)) = (1 / 8 : ℝ) + (-(2 : ℝ)) by norm_num,
        Real.rpow_add hRpos, Real.rpow_neg hRpos.le, ← div_eq_mul_inv]
      norm_cast
    rw [hpow]; ring
  exact hle.trans_eq hstate_eq

/-- Abstract helper relating `generalIsingExpect` on `{x}` to `LatticeGibbs.boxMean` on `coord x.1`. -/
private lemma generalIsingExpect_singleton_eq_boxMean (β u : ℝ) (Λ : Finset Site) (x : Λ) :
    generalIsingExpect Λ (LatticeGibbs.Planar.J β) (plusBoxFieldExt β u Λ) (finSpinProd Λ {x}) =
      LatticeGibbs.boxMean (LatticeGibbs.Planar.J β) .plus (fun _ => u) Λ (LatticeGibbs.coord x.1) := by
  rw [generalIsingExpect_eq_gibbsMean]
  change LatticeGibbs.gibbsMean (fun a b : Λ => LatticeGibbs.Planar.J β a.1 b.1)
    (fun a : Λ => plusBoxFieldExt β u Λ a.1) (finSpinProd Λ {x}) =
    LatticeGibbs.gibbsMean (fun a b : Λ => LatticeGibbs.Planar.J β a.1 b.1)
    (fun a : Λ => plusBoxFieldExt β u Λ a.1) (fun σ => LatticeGibbs.coord x.1 (LatticeGibbs.extend Λ σ))
  refine congrArg (LatticeGibbs.gibbsMean _ _) ?_
  funext σ
  simp [finSpinProd, LatticeGibbs.coord, LatticeGibbs.extend, dite_eq_left x.2,
    LatticeGibbs.spin, spinVal]

/-- Uniform moment bound `⟨X(S_R)² cosh(2u X(S_R))⟩_u^ℓ ≤ C A_R²`
proved from `Sec4FiniteBox.finBox_coshMoment_bound` + `tendsto_boxMean` + `mag_scaling_limit 9`! -/
theorem coshMoment_bound_thm {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedBreakupInputs 𝔥) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (u T r r' a : ℝ),
      1 ≤ R → 0 ≤ u → u ≤ 1 → 2 ≤ T → 1 ≤ r → 1 ≤ r' →
      (1 / 2 : ℝ) ≤ discArea R T r r' a → u * discArea R T r r' a ≤ (3 / 2 : ℝ) →
      (∫ x, x ^ 2 * Real.cosh (2 * u * x) ∂(xLaw R u T r r' a)) ≤
        C * (discArea R T r r' a) ^ 2 := by
  -- Uniform bound on `R^(1/8) * mLat R 9` for all `R ≥ 1` from `mag_scaling_limit 9`
  obtain ⟨M9, hM9_bound⟩ : ∃ M9 : ℝ, ∀ R : ℕ, 1 ≤ R → (R : ℝ) ^ (1 / 8 : ℝ) * mLat R 9 ≤ M9 := by
    have hlim9 := inp.mag_scaling_limit 9 (by norm_num)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlim9.eventually (Metric.ball_mem_nhds (inp.Mu 9) one_pos))
    let f : ℕ → ℝ := fun k => (k : ℝ) ^ (1 / 8 : ℝ) * mLat k 9
    refine ⟨max (|inp.Mu 9| + 1)
      ((Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ f), fun R hR => ?_⟩
    by_cases hlt : R < N0 + 1
    · exact le_trans (Finset.le_sup' f (Finset.mem_range.mpr hlt)) (le_max_right _ _)
    · have hge : N0 ≤ R := by omega
      have hball := hN0 R hge
      rw [Real.dist_eq] at hball
      have : (R : ℝ) ^ (1 / 8 : ℝ) * mLat R 9 ≤ |inp.Mu 9| + 1 := by
        linarith [(abs_lt.mp hball).2, le_abs_self (inp.Mu 9)]
      exact this.trans (le_max_left _ _)
  refine ⟨2 * Real.exp (4 * M9), by positivity, ?_⟩
  intro R u T r r' a hR hu0 hu1 _ _ _ hA_ge huA
  set A : ℝ := discArea R T r r' a
  set S := trapezoidSites R T r r' a
  have hA_pos : 0 < A := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [integral_xLaw_eq R hu0 T r r' a (fun x => x ^ 2 * Real.cosh (2 * u * x))]
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hγ := wellOriented_bondsL R T r r' a
  have hden_pos := state_disorderObs_pos R hu0 _ hγ
  have hphi_loc : LatticeGibbs.Local (fun σ =>
      trapMagObs R T r r' a σ ^ 2 * Real.cosh (2 * u * trapMagObs R T r r' a σ)) :=
    (local_trapMagObs R T r r' a).comp_real (fun x => x ^ 2 * Real.cosh (2 * u * x))
  have ht_lhs := (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu0) .plus
    ((local_disorderObs R (bondsL R T r r' a)).prod hphi_loc)).div
    (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu0) .plus
      (local_disorderObs R (bondsL R T r r' a)))
    hden_pos.ne'
  have ht_rhs_sum : Tendsto (fun Λ =>
      2 * A ^ 2 * Real.exp ((4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ)) *
        ∑ x ∈ S, LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
          (fun _ => fieldScale R 9) Λ (LatticeGibbs.coord x))) atTop
      (𝓝 (2 * A ^ 2 * Real.exp ((4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ)) *
        ∑ x ∈ S, LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
          (fun _ => fieldScale R 9) (LatticeGibbs.coord x)))) :=
    ((Real.continuous_exp.tendsto _).comp
      ((tendsto_finsetSum S fun x _ =>
        LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R (by norm_num : (0 : ℝ) ≤ 9)) .plus
          (LatticeGibbs.coord_local x)).const_mul ((4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ))))).const_mul _
  have hlim_le :
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (fun σ => disorderObs R (bondsL R T r r' a) σ *
          (trapMagObs R T r r' a σ ^ 2 * Real.cosh (2 * u * trapMagObs R T r r' a σ))) /
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (disorderObs R (bondsL R T r r' a)) ≤
      2 * A ^ 2 * Real.exp ((4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ)) *
        ∑ x ∈ S, LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
          (fun _ => fieldScale R 9) (LatticeGibbs.coord x)) := by
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs_sum ?_
    filter_upwards [eventually_ge_atTop (S ∪ bondEndpoints (bondsL R T r r' a))] with Λ hΛ
    have hΛS : S ⊆ Λ := Finset.Subset.trans Finset.subset_union_left hΛ
    have hΛγ : bondEndpoints (bondsL R T r r' a) ⊆ Λ :=
      Finset.Subset.trans Finset.subset_union_right hΛ
    dsimp only [Pi.div_apply]
    rw [boxMean_disorderObs_mul_div_eq R u (bondsL R T r r' a) hγ Λ hΛγ]
    let w : Site → ℝ := fun x => if x ∈ S then (R : ℝ) ^ (-(15 / 8 : ℝ)) else 0
    have hw_nn : ∀ x, 0 ≤ w x := fun x => by dsimp [w]; split_ifs <;> positivity
    have hdom : ∀ x ∈ Λ,
        plusBoxFieldExt (betaScale R) (fieldScale R u) Λ x + (4 / A) * w x ≤
        plusBoxFieldExt (betaScale R) (fieldScale R 9) Λ x := by
      intro x _
      unfold plusBoxFieldExt fieldScale
      have h4A : 4 / A ≤ 8 := by rw [div_le_iff₀ hA_pos]; linarith
      have hwx : w x ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)) := by
        dsimp [w]; split_ifs; exact le_rfl; positivity
      have hpow_eq : (R : ℝ) ^ (-(15 / 8 : ℝ)) = ((R : ℝ) ^ (15 / 8 : ℝ))⁻¹ :=
        Real.rpow_neg hRpos.le _
      have hmul_le : (4 / A) * w x ≤ 8 / (R : ℝ) ^ (15 / 8 : ℝ) := by
        rw [div_eq_mul_inv (8 : ℝ), ← hpow_eq]
        exact mul_le_mul h4A hwx (hw_nn x) (by norm_num)
      have hu_le : u / (R : ℝ) ^ (15 / 8 : ℝ) ≤ 1 / (R : ℝ) ^ (15 / 8 : ℝ) :=
        div_le_div_of_nonneg_right hu1 (by positivity)
      have h9 : (1 : ℝ) / (R : ℝ) ^ (15 / 8 : ℝ) + 8 / (R : ℝ) ^ (15 / 8 : ℝ) =
          9 / (R : ℝ) ^ (15 / 8 : ℝ) := by ring
      linarith
    have hobs_eq : ∀ σ : Λ → Bool,
        trapMagObs R T r r' a (LatticeGibbs.extend Λ σ) = ∑ x : Λ, w x.1 * spinVal (σ x) := by
      intro σ
      unfold trapMagObs
      rw [Finset.mul_sum]
      have h1 : (∑ x : Λ, w x.1 * spinVal (σ x)) =
          ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ S), (R : ℝ) ^ (-(15 / 8 : ℝ)) * spinVal (σ x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Λ => x.1 ∈ S)]
        have hzero : (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∉ S), w x.1 * spinVal (σ x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [w, (Finset.mem_filter.mp hx).2]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun x hx => by simp [w, (Finset.mem_filter.mp hx).2]
      rw [h1]
      refine (Finset.sum_bij (fun (x : Λ) _ => x.1) ?_ ?_ ?_ ?_).symm
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, hΛS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro x _
        simp only [LatticeGibbs.coord, LatticeGibbs.extend, dite_eq_left x.2, LatticeGibbs.spin, spinVal]
    have hfb := finBox_coshMoment_bound Λ (LatticeGibbs.Planar.J (betaScale R))
      (flippedJ (betaScale R) (bondsL R T r r' a))
      (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ)
      (plusBoxFieldExt (betaScale R) (fieldScale R 9) Λ) w
      hA_pos hu0 huA (fun x y => hJ.nonneg x y)
      (abs_flippedJ_le (betaScale R) (betaScale_nonneg R) _)
      (plusBoxFieldExt_nonneg (betaScale_nonneg R) (fieldScale_nonneg R hu0) Λ)
      hw_nn hdom
      (generalIsingExpect_griffiths1 Λ)
      (generalIsingExpect_griffiths2_mag Λ _ (fun x y => hJ.nonneg x y))
    dsimp only at hfb
    have hlhs_eq : generalIsingExpect Λ (flippedJ (betaScale R) (bondsL R T r r' a))
        (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ)
        (fun σ => trapMagObs R T r r' a (LatticeGibbs.extend Λ σ) ^ 2 *
          Real.cosh (2 * u * trapMagObs R T r r' a (LatticeGibbs.extend Λ σ))) =
        generalIsingExpect Λ (flippedJ (betaScale R) (bondsL R T r r' a))
        (plusBoxFieldExt (betaScale R) (fieldScale R u) Λ)
        (fun σ => (∑ x : Λ, w x.1 * spinVal (σ x)) ^ 2 *
          Real.cosh (2 * u * ∑ x : Λ, w x.1 * spinVal (σ x))) := by
      unfold generalIsingExpect; congr 1
      refine Finset.sum_congr rfl fun σ _ => by dsimp only; rw [hobs_eq σ]
    have hrhs_eq :
        (4 / A) * ∑ x : Λ, w x.1 * generalIsingExpect Λ (LatticeGibbs.Planar.J (betaScale R))
          (plusBoxFieldExt (betaScale R) (fieldScale R 9) Λ) (finSpinProd Λ {x}) =
        (4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
          LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R 9) Λ (LatticeGibbs.coord x) := by
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Λ => x.1 ∈ S)]
      have hzero : (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∉ S),
          w x.1 * generalIsingExpect Λ (LatticeGibbs.Planar.J (betaScale R))
            (plusBoxFieldExt (betaScale R) (fieldScale R 9) Λ) (finSpinProd Λ {x})) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [w, (Finset.mem_filter.mp hx).2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun (x : Λ) _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, hΛS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro x hx
        have hxS : x.1 ∈ S := (Finset.mem_filter.mp hx).2
        simp only [w, ite_eq_left hxS]
        exact congrArg ((R : ℝ) ^ (-(15 / 8 : ℝ)) * ·)
          (generalIsingExpect_singleton_eq_boxMean (betaScale R) (fieldScale R 9) Λ x)
    rw [hlhs_eq, ← hrhs_eq]
    exact hfb
  -- Evaluate the exponent using translation invariance `state (coord x) = mLat R 9`
  have hexp_eval :
      (4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ)) *
        ∑ x ∈ S, LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
          (fun _ => fieldScale R 9) (LatticeGibbs.coord x) =
      4 * ((R : ℝ) ^ (1 / 8 : ℝ) * mLat R 9) := by
    simp_rw [state_coord_eq_mLat R (by norm_num : (0 : ℝ) ≤ 9)]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpow : (R : ℝ) ^ (-(15 / 8 : ℝ)) = (R : ℝ) ^ (1 / 8 : ℝ) / (R : ℝ) ^ 2 := by
      rw [show (-(15 / 8 : ℝ)) = (1 / 8 : ℝ) + (-(2 : ℝ)) by norm_num,
        Real.rpow_add hRpos, Real.rpow_neg hRpos.le, ← div_eq_mul_inv]
      norm_cast
    have hA_eq : A = (S.card : ℝ) / (R : ℝ) ^ 2 := rfl
    rw [hpow]
    have hScard : (S.card : ℝ) = A * (R : ℝ) ^ 2 := by
      rw [hA_eq, div_mul_cancel₀ _ (sq_pos_of_pos hRpos).ne']
    rw [hScard]
    field_simp [hA_pos.ne', hRpos.ne']
  calc _ ≤ 2 * A ^ 2 * Real.exp ((4 / A) * (R : ℝ) ^ (-(15 / 8 : ℝ)) *
            ∑ x ∈ S, LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
              (fun _ => fieldScale R 9) (LatticeGibbs.coord x)) := hlim_le
    _ = 2 * A ^ 2 * Real.exp (4 * ((R : ℝ) ^ (1 / 8 : ℝ) * mLat R 9)) := by rw [hexp_eval]
    _ ≤ 2 * A ^ 2 * Real.exp (4 * M9) := by
        gcongr
        exact hM9_bound R hR
    _ = (2 * Real.exp (4 * M9)) * A ^ 2 := by ring

end IsingWeakFieldParticles
