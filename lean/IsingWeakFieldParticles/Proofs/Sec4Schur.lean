-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Proofs.Sec4Fourier
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.3. Passing the finite-lattice Schur bounds to the continuum

The trial-state input gives pointwise convergence in the translation variable.
The majorants for the lattice correlations and dual products justify the two
limits under the integral. The kernel identities identify the limiting multiplier.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped ComplexConjugate ENNReal

namespace IsingWeakFieldParticles

private lemma measurable_cutLo (R : ℕ) : Measurable (cutLo R) :=
  Int.measurable_ceil.comp ((continuous_id.neg.div_const 2).mul continuous_const).measurable

private lemma measurable_cutHi (R : ℕ) : Measurable (cutHi R) :=
  (measurable_cutLo R).add (Int.measurable_floor.comp (measurable_id.mul_const (R : ℝ)))

private lemma measurable_cutEnd (R : ℕ) : Measurable (cutEnd R) := by
  unfold cutEnd
  exact Measurable.ite measurableSet_Iio
    ((measurable_cutLo R).comp (measurable_const.mul measurable_id))
    ((measurable_cutHi R).comp (measurable_const.mul measurable_id))

/-- At fixed vertical separation the lattice pair factors through a single integer. -/
lemma measurable_dualSample {α : Type*} [MeasurableSpace α]
    (pair : ℕ → ℕ → ℤ → ℝ) (R : ℕ) (T : ℝ)
    {y x a : α → ℝ} (hy : Measurable y) (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun q => dualSample pair R T (y q) (x q) (a q)) := by
  exact (measurable_of_countable (pair R (if T = 0 then 0 else trapSteps R |T| + 1))).comp
    (((Int.measurable_floor.comp (ha.mul_const (R : ℝ))).add
      ((measurable_cutEnd R).comp ((hx.add hy).sub ha))).sub ((measurable_cutEnd R).comp hx))

/-- Measurability of a single interval via its integer endpoints. -/
lemma measurable_dSingle (R : ℕ) (u : ℝ) : Measurable (fun r : ℝ => dSingle R u r) := by
  let enc : ℝ → ℤ × ℤ := fun r => (cutLo R r, cutHi R r)
  let dec : ℤ × ℤ → ℝ := fun p =>
    (R : ℝ) ^ (1 / 4 : ℝ) *
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (disorderObs R ((Finset.Ico p.1 p.2).map
          ⟨fun y => (((-1 : ℤ), y), ((0 : ℤ), y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩))
  have heq : (fun r : ℝ => dSingle R u r) = dec ∘ enc := rfl
  rw [heq]
  refine (measurable_of_countable dec).comp ?_
  exact (measurable_cutLo R).prodMk (measurable_cutHi R)

/-- `qTrapezoid R u T (f x) (g x) (h x)` is measurable for any measurable `f, g, h` (factors through `ℤ⁴`). -/
lemma measurable_qTrapezoid_comp {α : Type*} [MeasurableSpace α] (R : ℕ) (u T : ℝ)
    {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => qTrapezoid R u T (f x) (g x) (h x)) := by
  let enc : α → (ℤ × ℤ) × (ℤ × ℤ) := fun x =>
    ((cutLo R (f x), cutHi R (f x)),
     (⌊h x * (R : ℝ)⌋ + cutLo R (g x), ⌊h x * (R : ℝ)⌋ + cutHi R (g x)))
  let N : ℤ := (trapSteps R T : ℤ)
  let dec : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p =>
    (R : ℝ) ^ (1 / 2 : ℝ) *
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
        (disorderObs R
          ((Finset.Ico p.1.1 p.1.2).map
            ⟨fun y => (((-1 : ℤ), y), ((0 : ℤ), y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩ ∪
           (Finset.Ico p.2.1 p.2.2).map
            ⟨fun y => ((N, y), (N + 1, y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩))
  have heq : (fun x => qTrapezoid R u T (f x) (g x) (h x)) = dec ∘ enc := rfl
  rw [heq]
  refine (measurable_of_countable dec).comp ?_
  have hb := Int.measurable_floor.comp (hh.mul_const (R : ℝ))
  exact (((measurable_cutLo R).comp hf).prodMk ((measurable_cutHi R).comp hf)).prodMk
    ((hb.add ((measurable_cutLo R).comp hg)).prodMk (hb.add ((measurable_cutHi R).comp hg)))

/-- `qTrapezoid R u T r r' a` is jointly measurable in `(r, r', a)`. -/
lemma measurable_qTrapezoid (R : ℕ) (u T : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ => qTrapezoid R u T q.1 q.2.1 q.2.2) :=
  measurable_qTrapezoid_comp R u T measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)

set_option maxHeartbeats 1800000 in
/-- For continuous tests on [r₀,r₁], a uniform bound on both Schur integrals
passes to the trial form at T ≥ 2 and 0 < u ≤ 1, given the pointwise
trial-state limit, column decay and the stated dual pair estimates. -/
theorem trialForm_schur_limit_thm
    (aZ aKappaPrime : ℝ) (aTildeRho : Measure ℝ)
    (haZ : 0 < aZ) (hkp : kappa < aKappaPrime)
    (hsupp : aTildeRho (Set.Iio aKappaPrime) = 0)
    (hfin : Integrable (fun s => Real.exp (-s) / s) aTildeRho)
    (aLat : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (haLat_meas : ∀ (R : ℕ) (t : ℝ) (y x a : ℝ × ℝ × ℝ → ℝ),
      Measurable y → Measurable x → Measurable a →
      Measurable (fun q => aLat R t (y q) (x q) (a q)))
    (haLat_decay : ∃ Ca ca : ℝ, 0 < Ca ∧ 0 < ca ∧ ∀ᶠ (R : ℕ) in atTop, ∀ (t y x a : ℝ),
      (1 / 2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2) →
      0 ≤ aLat R t y x a ∧ aLat R t y x a ≤ Ca * Real.exp (-ca * Real.sqrt (t ^ 2 + y ^ 2)))
    (haLat_lim : ∀ M ε : ℝ, (1 / 2 : ℝ) ≤ M → 0 < ε →
      ∀ᶠ (R : ℕ) in atTop, ∀ (t y x a : ℝ),
        (1 / 2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2) → Real.sqrt (t ^ 2 + y ^ 2) ≤ M →
        |aLat R t y x a - aLimitFromSpectral aZ aTildeRho t y| ≤ ε)
    (hleb : ∀ (R : ℕ) (T r r' a : ℝ), 1 ≤ R → 2 ≤ T → 1 ≤ r → 1 ≤ r' →
      qTrapezoid R 0 T r r' a -
        aLat R T (a - (r' - r) / 2) (-r / 2) a * aLat R T (a + (r' - r) / 2) (r / 2) a ≤
      aLat R 0 r (-r / 2) 0 * aLat R 0 r' (-r' / 2) 0 +
        aLat R T (a + (r' + r) / 2) (-r / 2) a * aLat R T (a - (r' + r) / 2) (r / 2) a)
    (hkc : ∀ (R : ℕ) (r : ℝ), 1 ≤ R → 1 ≤ r → dSingle R 0 r = aLat R 0 r (-r / 2) 0)
    {ν : ℝ} (hν : 0 < ν)
    (hcol_far : ∃ C C' : ℝ, 0 < C ∧ 1 ≤ C' ∧ ∀ᶠ R : ℕ in atTop, ∀ u T r r' a : ℝ,
      0 ≤ u → 1 ≤ r → 1 ≤ r' → C' * (r + r') ≤ |a| →
      |qTrapezoid R u T r r' a - dSingle R u r * dSingle R u r'| ≤
        C * Real.exp (-ν * |a| / 2))
    (trialForm : ℝ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → ℂ)
    (htrial_eq46 : ∀ (u : ℝ) (T : ℕ) (r0 r1 : ℝ) (f g : ℝ → ℂ),
      0 < u → 2 ≤ T → 1 ≤ r0 → r0 ≤ r1 →
      Continuous f → (∀ r, r ∉ Set.Icc r0 r1 → f r = 0) →
      Continuous g → (∀ r, r ∉ Set.Icc r0 r1 → g r = 0) →
      ∃ (R_seq : ℕ → ℕ) (corr : ℝ → ℂ),
        Tendsto R_seq atTop atTop ∧
        trialForm u T f g = ∫ a : ℝ, corr a ∧
        ∀ a : ℝ, Tendsto (fun k =>
          ∫ r in Set.Icc r0 r1, ∫ r' in Set.Icc r0 r1,
            starRingEnd ℂ (f r) * g r' *
              ((qTrapezoid (R_seq k) u (T : ℝ) r r' a -
                dSingle (R_seq k) u r * dSingle (R_seq k) u r' : ℝ) : ℂ))
          atTop (𝓝 (corr a)))
    (T : ℕ) (u r0 r1 B : ℝ) (f g : ℝ → ℂ)
    (hT : 2 ≤ T) (hu0 : 0 < u) (hr0 : 1 ≤ r0) (hr01 : r0 ≤ r1) (hB : 0 ≤ B)
    (hf_cont : Continuous f) (hf_supp : ∀ r, r ∉ Set.Icc r0 r1 → f r = 0)
    (hg_cont : Continuous g) (hg_supp : ∀ r, r ∉ Set.Icc r0 r1 → g r = 0)
    (hschur : ∀ᶠ (R : ℕ) in atTop,
      (∀ r ∈ Set.Icc r0 r1,
        (∫ r' in Set.Icc r0 r1,
          ∫ a : ℝ,
            |(qTrapezoid R u (T : ℝ) r r' a - dSingle R u r * dSingle R u r') -
              aLat R (T : ℝ) (a - (r' - r) / 2) (-r / 2) a * aLat R (T : ℝ) (a + (r' - r) / 2) (r / 2) a *
                (1 - 2 * u * M0 * trapezoidArea (T : ℝ) r r')|) ≤ B) ∧
      (∀ r' ∈ Set.Icc r0 r1,
        (∫ r in Set.Icc r0 r1,
          ∫ a : ℝ,
            |(qTrapezoid R u (T : ℝ) r r' a - dSingle R u r * dSingle R u r') -
              aLat R (T : ℝ) (a - (r' - r) / 2) (-r / 2) a * aLat R (T : ℝ) (a + (r' - r) / 2) (r / 2) a *
                (1 - 2 * u * M0 * trapezoidArea (T : ℝ) r r')|) ≤ B)) :
    ‖trialForm u T f g -
      (opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f g -
        ((u * M0 * (T : ℝ) : ℝ) : ℂ) * opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g)‖ ≤
      B * Real.sqrt (∫ r : ℝ, ‖f r‖ ^ 2) * Real.sqrt (∫ r : ℝ, ‖g r‖ ^ 2) := by
  set Tr : ℝ := (T : ℝ)
  have hTr : 2 ≤ Tr := by dsimp [Tr]; exact_mod_cast hT
  have hM0_pos : 0 < M0 := by unfold M0; positivity
  let μI : Measure ℝ := volume.restrict (Set.Icc r0 r1)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Icc]⟩
  obtain ⟨Ca, ca, hCa_pos, hca_pos, haLat_dec_ev⟩ := haLat_decay
  obtain ⟨Ccol, Ccol', hCcol_pos, hCcol'_ge1, hcol_far_R⟩ := hcol_far
  obtain ⟨R_seq, corr, hR_seq, htrial_int, hcorr_lim⟩ :=
    htrial_eq46 u T r0 r1 f g hu0 hT hr0 hr01 hf_cont hf_supp hg_cont hg_supp
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hf_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r0 r1) hg_cont.continuousOn
  set Mf' : ℝ := max Mf 0
  set Mg' : ℝ := max Mg 0
  have hMf'_nn : 0 ≤ Mf' := le_max_right _ _
  have hMg'_nn : 0 ≤ Mg' := le_max_right _ _
  -- Step 1: Uniform exponential bound on `K_R(r, r', a) = qTrapezoid - dSingle * dSingle`
  let KR : ℕ → ℝ → ℝ → ℝ → ℝ := fun R r r' a =>
    qTrapezoid R u Tr r r' a - dSingle R u r * dSingle R u r'
  let AR : ℕ → ℝ → ℝ → ℝ → ℝ := fun R r r' a =>
    aLat R Tr (a - (r' - r) / 2) (-r / 2) a * aLat R Tr (a + (r' - r) / 2) (r / 2) a *
      (1 - 2 * u * M0 * trapezoidArea Tr r r')
  set MK : ℝ := max Ccol (4 * Ca ^ 2 * Real.exp (ν * Ccol' * r1))
  have hMK_pos : 0 < MK := lt_of_lt_of_le hCcol_pos (le_max_left _ _)
  have hKR_bnd_ev : ∀ᶠ (R : ℕ) in atTop, ∀ r ∈ Set.Icc r0 r1, ∀ r' ∈ Set.Icc r0 r1, ∀ a : ℝ,
      |KR R r r' a| ≤ MK * Real.exp (-(ν / 2) * |a|) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), haLat_dec_ev, hcol_far_R] with R hR hdec hcol r hr r' hr' a
    have hr1 : 1 ≤ r := le_trans hr0 hr.1
    have hr'1 : 1 ≤ r' := le_trans hr0 hr'.1
    by_cases hfar : Ccol' * (r + r') ≤ |a|
    · have h1 := hcol u Tr r r' a hu0.le hr1 hr'1 hfar
      have h2 : Real.exp (-ν * |a| / 2) = Real.exp (-(ν / 2) * |a|) := by congr 1; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · push Not at hfar
      have ha_le : |a| ≤ 2 * Ccol' * r1 := by nlinarith [hr.2, hr'.2]
      have haLat_T : ∀ y x b : ℝ, 0 ≤ aLat R Tr y x b ∧ aLat R Tr y x b ≤ Ca := fun y x b => by
        have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
          have : Tr ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ Tr)]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
          linarith
        have hd := hdec Tr y x b hsqrt
        refine ⟨hd.1, hd.2.trans ?_⟩
        exact mul_le_of_le_one_right hCa_pos.le (Real.exp_le_one_iff.mpr (by
          have := Real.sqrt_nonneg (Tr ^ 2 + y ^ 2); nlinarith))
      have haLat_0 : ∀ y : ℝ, 1 ≤ y → 0 ≤ aLat R 0 y (-y / 2) 0 ∧ aLat R 0 y (-y / 2) 0 ≤ Ca := fun y hy => by
        have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (0 ^ 2 + y ^ 2) := by
          rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]; linarith
        have hd := hdec 0 y (-y / 2) 0 hsqrt
        refine ⟨hd.1, hd.2.trans ?_⟩
        exact mul_le_of_le_one_right hCa_pos.le (Real.exp_le_one_iff.mpr (by
          have := Real.sqrt_nonneg (0 ^ 2 + y ^ 2); nlinarith))
      have hq_nn : 0 ≤ qTrapezoid R u Tr r r' a := (qTrapezoid_le_zero_thm R hu0.le Tr r r' a).1
      have hq_le0 : qTrapezoid R u Tr r r' a ≤ qTrapezoid R 0 Tr r r' a :=
        (qTrapezoid_le_zero_thm R hu0.le Tr r r' a).2
      have hq0_le : qTrapezoid R 0 Tr r r' a ≤ 3 * Ca ^ 2 := by
        have hl := hleb R Tr r r' a hR hTr hr1 hr'1
        have h13 := haLat_T (a - (r' - r) / 2) (-r / 2) a
        have h24 := haLat_T (a + (r' - r) / 2) (r / 2) a
        have h12 := haLat_0 r hr1
        have h34 := haLat_0 r' hr'1
        have h14 := haLat_T (a + (r' + r) / 2) (-r / 2) a
        have h23 := haLat_T (a - (r' + r) / 2) (r / 2) a
        have p1 : aLat R Tr (a - (r' - r) / 2) (-r / 2) a * aLat R Tr (a + (r' - r) / 2) (r / 2) a ≤ Ca ^ 2 := by nlinarith
        have p2 : aLat R 0 r (-r / 2) 0 * aLat R 0 r' (-r' / 2) 0 ≤ Ca ^ 2 := by nlinarith
        have p3 : aLat R Tr (a + (r' + r) / 2) (-r / 2) a * aLat R Tr (a - (r' + r) / 2) (r / 2) a ≤ Ca ^ 2 := by nlinarith
        linarith
      have hd_r : 0 ≤ dSingle R u r ∧ dSingle R u r ≤ Ca := by
        have hγ := wellOriented_bondsI R r
        have h1 : 0 ≤ dSingle R u r := mul_nonneg (by positivity) (state_disorderObs_pos R hu0.le _ hγ).le
        have h2 : dSingle R u r ≤ dSingle R 0 r := by
          unfold dSingle; rw [fieldScale_zero]
          exact mul_le_mul_of_nonneg_left (state_disorderObs_le_zero R hu0.le _ hγ) (by positivity)
        rw [hkc R r hR hr1] at h2
        exact ⟨h1, h2.trans (haLat_0 r hr1).2⟩
      have hd_r' : 0 ≤ dSingle R u r' ∧ dSingle R u r' ≤ Ca := by
        have hγ := wellOriented_bondsI R r'
        have h1 : 0 ≤ dSingle R u r' := mul_nonneg (by positivity) (state_disorderObs_pos R hu0.le _ hγ).le
        have h2 : dSingle R u r' ≤ dSingle R 0 r' := by
          unfold dSingle; rw [fieldScale_zero]
          exact mul_le_mul_of_nonneg_left (state_disorderObs_le_zero R hu0.le _ hγ) (by positivity)
        rw [hkc R r' hR hr'1] at h2
        exact ⟨h1, h2.trans (haLat_0 r' hr'1).2⟩
      have habs_4 : |KR R r r' a| ≤ 4 * Ca ^ 2 := by
        dsimp only [KR]
        rw [abs_le]
        have hprod_d : 0 ≤ dSingle R u r * dSingle R u r' ∧ dSingle R u r * dSingle R u r' ≤ Ca ^ 2 :=
          ⟨mul_nonneg hd_r.1 hd_r'.1, by nlinarith⟩
        constructor <;> linarith
      have hexp_ge : 1 ≤ Real.exp (ν * Ccol' * r1) * Real.exp (-(ν / 2) * |a|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      calc |KR R r r' a| ≤ 4 * Ca ^ 2 := habs_4
        _ ≤ (4 * Ca ^ 2) * (Real.exp (ν * Ccol' * r1) * Real.exp (-(ν / 2) * |a|)) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
        _ = (4 * Ca ^ 2 * Real.exp (ν * Ccol' * r1)) * Real.exp (-(ν / 2) * |a|) := by ring
        _ ≤ MK * Real.exp (-(ν / 2) * |a|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Step 2: Uniform exponential bound on `AR R r r' a`
  set M_wt : ℝ := 1 + 2 * u * M0 * (Tr * r1)
  have hr1_nn : 0 ≤ r1 := by linarith
  have hM_wt_pos : 0 < M_wt := by positivity
  have hAR_bnd_ev : ∀ᶠ (R : ℕ) in atTop, ∀ r ∈ Set.Icc r0 r1, ∀ r' ∈ Set.Icc r0 r1, ∀ a : ℝ,
      |AR R r r' a| ≤ (Ca ^ 2 * M_wt) * Real.exp (-(2 * ca) * |a|) := by
    filter_upwards [haLat_dec_ev] with R hdec r hr r' hr' a
    have hsqrt_ge : ∀ y : ℝ, (1 / 2 : ℝ) ≤ Real.sqrt (Tr ^ 2 + y ^ 2) ∧ |y| ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := fun y => by
      have h1 : Tr ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ Tr)]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
      have h2 : |y| ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq (abs_nonneg y), sq_abs]
          exact Real.sqrt_le_sqrt (by nlinarith)
      exact ⟨by linarith, h2⟩
    have h1 := hdec Tr (a - (r' - r) / 2) (-r / 2) a (hsqrt_ge _).1
    have h2 := hdec Tr (a + (r' - r) / 2) (r / 2) a (hsqrt_ge _).1
    have h1' : aLat R Tr (a - (r' - r) / 2) (-r / 2) a ≤ Ca * Real.exp (-ca * |a - (r' - r) / 2|) :=
      h1.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(hsqrt_ge (a - (r' - r) / 2)).2])) hCa_pos.le)
    have h2' : aLat R Tr (a + (r' - r) / 2) (r / 2) a ≤ Ca * Real.exp (-ca * |a + (r' - r) / 2|) :=
      h2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [(hsqrt_ge (a + (r' - r) / 2)).2])) hCa_pos.le)
    have htri : 2 * |a| ≤ |a - (r' - r) / 2| + |a + (r' - r) / 2| := by
      have h := abs_add_le (a - (r' - r) / 2) (a + (r' - r) / 2)
      rw [show (a - (r' - r) / 2) + (a + (r' - r) / 2) = 2 * a by ring, abs_mul, abs_of_pos two_pos] at h
      exact h
    have hwt : |1 - 2 * u * M0 * trapezoidArea Tr r r'| ≤ M_wt := by
      unfold trapezoidArea
      have hrr_nn : 0 ≤ r + r' := by linarith [hr.1, hr'.1]
      have hS_nn : 0 ≤ (Tr / 2) * (r + r') := by positivity
      have hS_le : (Tr / 2) * (r + r') ≤ Tr * r1 := by nlinarith [hr.2, hr'.2]
      have huM_nn : 0 ≤ 2 * u * M0 := by positivity
      rw [abs_le]; dsimp only [M_wt]
      constructor
      · have : 2 * u * M0 * ((Tr / 2) * (r + r')) ≤ 2 * u * M0 * (Tr * r1) :=
          mul_le_mul_of_nonneg_left hS_le huM_nn
        linarith
      · have h_lhs : 0 ≤ 2 * u * M0 * ((Tr / 2) * (r + r')) := mul_nonneg huM_nn hS_nn
        have h_rhs : 0 ≤ 2 * u * M0 * (Tr * r1) := by positivity
        linarith
    dsimp only [AR]
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
    have hprod : aLat R Tr (a - (r' - r) / 2) (-r / 2) a * aLat R Tr (a + (r' - r) / 2) (r / 2) a ≤
        Ca ^ 2 * Real.exp (-(2 * ca) * |a|) := by
      have hexp_add : Real.exp (-ca * |a - (r' - r) / 2|) * Real.exp (-ca * |a + (r' - r) / 2|) =
          Real.exp (-ca * (|a - (r' - r) / 2| + |a + (r' - r) / 2|)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc aLat R Tr (a - (r' - r) / 2) (-r / 2) a * aLat R Tr (a + (r' - r) / 2) (r / 2) a
          ≤ (Ca * Real.exp (-ca * |a - (r' - r) / 2|)) * (Ca * Real.exp (-ca * |a + (r' - r) / 2|)) :=
            mul_le_mul h1' h2' h2.1 (by positivity)
        _ = Ca ^ 2 * (Real.exp (-ca * |a - (r' - r) / 2|) * Real.exp (-ca * |a + (r' - r) / 2|)) := by ring
        _ = Ca ^ 2 * Real.exp (-ca * (|a - (r' - r) / 2| + |a + (r' - r) / 2|)) := by rw [hexp_add]
        _ ≤ Ca ^ 2 * Real.exp (-(2 * ca) * |a|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
    calc _ ≤ (Ca ^ 2 * Real.exp (-(2 * ca) * |a|)) * M_wt :=
          mul_le_mul hprod hwt (abs_nonneg _) (by positivity)
      _ = (Ca ^ 2 * M_wt) * Real.exp (-(2 * ca) * |a|) := by ring
  -- Step 3: DCT `trialForm u T f g = lim_k G_{T, R_k}(f, g)`
  let Gk : ℕ → ℝ → ℂ := fun k a =>
    ∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI) ∂μI
  have hKR_meas : ∀ R : ℕ, Measurable (fun q : ℝ × (ℝ × ℝ) => KR R q.2.1 q.2.2 q.1) := fun R => by
    have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) => qTrapezoid R u Tr q.2.1 q.2.2 q.1) :=
      measurable_qTrapezoid_comp R u Tr (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd) measurable_fst
    have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) => dSingle R u q.2.1 * dSingle R u q.2.2) :=
      ((measurable_dSingle R u).comp (measurable_fst.comp measurable_snd)).mul
        ((measurable_dSingle R u).comp (measurable_snd.comp measurable_snd))
    exact hm1.sub hm2
  have hGk_meas : ∀ k : ℕ, AEStronglyMeasurable (Gk k) volume := fun k => by
    have hsm1 : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
        starRingEnd ℂ (f q.1.2) * g q.2 * ((KR (R_seq k) q.1.2 q.2 q.1.1 : ℝ) : ℂ)) :=
      (((Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_snd.comp measurable_fst)).mul
        (hg_cont.measurable.comp measurable_snd)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((hKR_meas (R_seq k)).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))) |>.stronglyMeasurable
    exact ((hsm1.integral_prod_right (ν := μI)).integral_prod_right (ν := μI)).aestronglyMeasurable
  have hAR_meas : ∀ R : ℕ, Measurable (fun q : ℝ × (ℝ × ℝ) => AR R q.2.1 q.2.2 q.1) := fun R => by
    have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        aLat R Tr (q.1 - (q.2.2 - q.2.1) / 2) (-q.2.1 / 2) q.1) :=
      haLat_meas R Tr _ _ _ (measurable_fst.sub
        (((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)).div_const 2))
        ((measurable_fst.comp measurable_snd).neg.div_const 2) measurable_fst
    have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        aLat R Tr (q.1 + (q.2.2 - q.2.1) / 2) (q.2.1 / 2) q.1) :=
      haLat_meas R Tr _ _ _ (measurable_fst.add
        (((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)).div_const 2))
        ((measurable_fst.comp measurable_snd).div_const 2) measurable_fst
    have hm3 : Measurable (fun q : ℝ × (ℝ × ℝ) => 1 - 2 * u * M0 * trapezoidArea Tr q.2.1 q.2.2) :=
      measurable_const.sub (measurable_const.mul
        (measurable_const.mul ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
    exact (hm1.mul hm2).mul hm3
  -- Pull `Eventually` along `R_seq`
  have hKR_bnd_k : ∀ᶠ k in atTop, ∀ r ∈ Set.Icc r0 r1, ∀ r' ∈ Set.Icc r0 r1, ∀ a : ℝ,
      |KR (R_seq k) r r' a| ≤ MK * Real.exp (-(ν / 2) * |a|) := hR_seq.eventually hKR_bnd_ev
  have hAR_bnd_k : ∀ᶠ k in atTop, ∀ r ∈ Set.Icc r0 r1, ∀ r' ∈ Set.Icc r0 r1, ∀ a : ℝ,
      |AR (R_seq k) r r' a| ≤ (Ca ^ 2 * M_wt) * Real.exp (-(2 * ca) * |a|) := hR_seq.eventually hAR_bnd_ev
  have hschur_k := hR_seq.eventually hschur
  -- DCT 1: `∫ a, Gk k a → ∫ a, corr a = trialForm u T f g`
  have htrial_lim : Tendsto (fun k => ∫ a : ℝ, Gk k a) atTop (𝓝 (trialForm u T f g)) := by
    rw [htrial_int]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun a => (Mf' * Mg' * (r1 - r0) ^ 2 * MK) * Real.exp (-(ν / 2) * |a|))
      (Eventually.of_forall hGk_meas) ?_
      ((integrable_exp_neg_abs (half_pos hν)).const_mul _)
      (Eventually.of_forall hcorr_lim)
    filter_upwards [hKR_bnd_k] with k hk
    refine Eventually.of_forall fun a => ?_
    dsimp only [Gk]
    calc ‖∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI) ∂μI‖
        ≤ ∫ r : ℝ, ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI‖ ∂μI :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _r : ℝ, (Mf' * Mg' * (r1 - r0) * MK * Real.exp (-(ν / 2) * |a|)) ∂μI := by
          have hinner_bnd : ∀ r ∈ Set.Icc r0 r1,
              ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI‖ ≤
                Mf' * Mg' * (r1 - r0) * MK * Real.exp (-(ν / 2) * |a|) := by
            intro r hr
            calc ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI‖
                ≤ ∫ r' : ℝ, ‖starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ)‖ ∂μI :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _r' : ℝ, (Mf' * Mg' * MK * Real.exp (-(ν / 2) * |a|)) ∂μI := by
                  have hmeas_r' : AEStronglyMeasurable (fun r' => ‖starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ)‖) μI :=
                    ((continuous_const.mul hg_cont).measurable.mul
                      (Complex.continuous_ofReal.measurable.comp
                        ((hKR_meas (R_seq k)).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).norm.aestronglyMeasurable
                  refine integral_mono_ae ?_ (integrable_const _) ?_
                  · refine (integrable_const (Mf' * Mg' * MK * Real.exp (-(ν / 2) * |a|))).mono' hmeas_r' ?_
                    filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
                    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, RCLike.norm_conj,
                      Complex.norm_real, Real.norm_eq_abs]
                    have hf_le := (hMf r hr).trans (le_max_left _ 0)
                    have hg_le := (hMg r' hr').trans (le_max_left _ 0)
                    have h1 := mul_le_mul (mul_le_mul hf_le hg_le (norm_nonneg _) hMf'_nn)
                      (hk r hr r' hr' a) (abs_nonneg _) (by positivity)
                    linarith
                  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
                    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
                    have hf_le := (hMf r hr).trans (le_max_left _ 0)
                    have hg_le := (hMg r' hr').trans (le_max_left _ 0)
                    have h1 := mul_le_mul (mul_le_mul hf_le hg_le (norm_nonneg _) hMf'_nn)
                      (hk r hr r' hr' a) (abs_nonneg _) (by positivity)
                    linarith
              _ = Mf' * Mg' * (r1 - r0) * MK * Real.exp (-(ν / 2) * |a|) := by
                  rw [integral_const, smul_eq_mul, Measure.real_def,
                    show μI Set.univ = volume (Set.Icc r0 r1) from Measure.restrict_apply_univ _]
                  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
          have hmeas_r : AEStronglyMeasurable (fun r => ‖∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI‖) μI := by
            have hsm : StronglyMeasurable (fun q : ℝ × ℝ =>
                starRingEnd ℂ (f q.1) * g q.2 * ((KR (R_seq k) q.1 q.2 a : ℝ) : ℂ)) :=
              (((Complex.continuous_conj.comp hf_cont).measurable.comp measurable_fst).mul
                (hg_cont.measurable.comp measurable_snd)).mul
                (Complex.continuous_ofReal.measurable.comp
                  ((hKR_meas (R_seq k)).comp (measurable_const.prodMk measurable_id))) |>.stronglyMeasurable
            exact (hsm.integral_prod_right (ν := μI)).norm.aestronglyMeasurable
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · refine (integrable_const (Mf' * Mg' * (r1 - r0) * MK * Real.exp (-(ν / 2) * |a|))).mono' hmeas_r ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hinner_bnd r hr
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
            exact hinner_bnd r hr
      _ = (Mf' * Mg' * (r1 - r0) ^ 2 * MK) * Real.exp (-(ν / 2) * |a|) := by
          rw [integral_const, smul_eq_mul, Measure.real_def,
            show μI Set.univ = volume (Set.Icc r0 r1) from Measure.restrict_apply_univ _]
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- Step 4: Convergence of the `AR` triple integral to `opAT - (u * M0 * Tr) * opATWeight`
  let Ak_int : ℕ → ℂ := fun k =>
    ∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((∫ a : ℝ, AR (R_seq k) r r' a : ℝ) : ℂ) ∂μI) ∂μI
  let Alim_op : ℂ :=
    opATFromSymbol (aHatFromSpectral aZ aTildeRho) T f g -
      ((u * M0 * Tr : ℝ) : ℂ) * opATWeightFromSymbol (aHatFromSpectral aZ aTildeRho) T f g
  have hAlim_eq : Alim_op =
      ∫ q : (ℝ × ℝ) × ℝ,
        starRingEnd ℂ (f q.1.1) * g q.1.2 *
          ((aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) *
              (1 - 2 * u * M0 * trapezoidArea Tr q.1.1 q.1.2) : ℝ) : ℂ)
        ∂((μI.prod μI).prod volume) :=
    opAT_sub_weight_eq_prod_integral aZ aKappaPrime aTildeRho haZ hkp hsupp hfin hT hu0 hr0 hr01
      hf_cont hf_supp hg_cont hg_supp
  have hae_Icc_prod : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ Set.Icc r0 r1 ∧ p.2 ∈ Set.Icc r0 r1 :=
    ae_prod_and (ae_restrict_mem measurableSet_Icc) (ae_restrict_mem measurableSet_Icc)
  have hae_q_left : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μI.prod μI).prod volume),
      q.1.1 ∈ Set.Icc r0 r1 ∧ q.1.2 ∈ Set.Icc r0 r1 :=
    Measure.quasiMeasurePreserving_fst.ae hae_Icc_prod
  have hae_q_right : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(volume.prod (μI.prod μI)),
      q.2.1 ∈ Set.Icc r0 r1 ∧ q.2.2 ∈ Set.Icc r0 r1 :=
    Measure.quasiMeasurePreserving_snd.ae hae_Icc_prod
  -- DCT 2: `Ak_int k → Alim_op`
  have hAk_lim : Tendsto Ak_int atTop (𝓝 Alim_op) := by
    rw [hAlim_eq]
    have hAk_prod : ∀ᶠ k in atTop, Ak_int k =
        ∫ q : (ℝ × ℝ) × ℝ,
          starRingEnd ℂ (f q.1.1) * g q.1.2 * ((AR (R_seq k) q.1.1 q.1.2 q.2 : ℝ) : ℂ)
          ∂((μI.prod μI).prod volume) := by
      filter_upwards [hAR_bnd_k] with k hk
      have hint_k : Integrable (fun q : (ℝ × ℝ) × ℝ =>
          starRingEnd ℂ (f q.1.1) * g q.1.2 * ((AR (R_seq k) q.1.1 q.1.2 q.2 : ℝ) : ℂ))
          ((μI.prod μI).prod volume) := by
        have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            starRingEnd ℂ (f q.1.1) * g q.1.2 * ((AR (R_seq k) q.1.1 q.1.2 q.2 : ℝ) : ℂ)) :=
          (((Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_fst.comp measurable_fst)).mul
            (hg_cont.measurable.comp (measurable_snd.comp measurable_fst))).mul
            (Complex.continuous_ofReal.measurable.comp
              ((hAR_meas (R_seq k)).comp (measurable_snd.prodMk measurable_fst)))
        refine ((integrable_const (1 : ℝ)).mul_prod
          ((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul (Mf' * Mg' * (Ca ^ 2 * M_wt)))).mono'
          hm.aestronglyMeasurable ?_
        filter_upwards [hae_q_left] with q hq
        rw [one_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        have hfg := mul_le_mul ((hMf q.1.1 hq.1).trans (le_max_left _ 0))
          ((hMg q.1.2 hq.2).trans (le_max_left _ 0)) (norm_nonneg _) hMf'_nn
        have hall := mul_le_mul hfg (hk q.1.1 hq.1 q.1.2 hq.2 q.2) (abs_nonneg _) (mul_nonneg hMf'_nn hMg'_nn)
        linarith
      rw [integral_prod _ hint_k, integral_prod _ hint_k.integral_prod_left]
      dsimp only [Ak_int]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
      dsimp only
      rw [ofReal_integral_eq, ← integral_const_mul]
    refine (tendsto_integral_filter_of_dominated_convergence
      (bound := fun q : (ℝ × ℝ) × ℝ => (1 : ℝ) * ((Mf' * Mg' * (Ca ^ 2 * M_wt)) * Real.exp (-(2 * ca) * |q.2|)))
      ?_ ?_
      ((integrable_const (1 : ℝ)).mul_prod ((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul _))
      ?_).congr' (hAk_prod.mono fun _ h => h.symm)
    · exact Eventually.of_forall fun k =>
        ((((Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_fst.comp measurable_fst)).mul
          (hg_cont.measurable.comp (measurable_snd.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp
            ((hAR_meas (R_seq k)).comp (measurable_snd.prodMk measurable_fst)))).aestronglyMeasurable
    · filter_upwards [hAR_bnd_k] with k hk
      filter_upwards [hae_q_left] with q hq
      rw [one_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hfg := mul_le_mul ((hMf q.1.1 hq.1).trans (le_max_left _ 0))
        ((hMg q.1.2 hq.2).trans (le_max_left _ 0)) (norm_nonneg _) hMf'_nn
      have hall := mul_le_mul hfg (hk q.1.1 hq.1 q.1.2 hq.2 q.2) (abs_nonneg _) (mul_nonneg hMf'_nn hMg'_nn)
      linarith
    · refine Eventually.of_forall fun q => ?_
      have haLat_pt : ∀ y x b : ℝ, Tendsto (fun k => aLat (R_seq k) Tr y x b) atTop
          (𝓝 (aLimitFromSpectral aZ aTildeRho Tr y)) := fun y x b => by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hsqrt_lo : (1 / 2 : ℝ) ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
          have : Tr ≤ Real.sqrt (Tr ^ 2 + y ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ Tr)]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
          linarith
        set M : ℝ := max (1 / 2 : ℝ) (Real.sqrt (Tr ^ 2 + y ^ 2) + 1)
        have hM_ge : (1 / 2 : ℝ) ≤ M := le_max_left _ _
        have hsqrt_hi : Real.sqrt (Tr ^ 2 + y ^ 2) ≤ M :=
          le_trans (by linarith) (le_max_right _ _)
        have hev := hR_seq.eventually (haLat_lim M (ε / 2) hM_ge (half_pos hε))
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (hN k hk Tr y x b hsqrt_lo hsqrt_hi) (half_lt_self hε)
      have hAR_pt : Tendsto (fun k => AR (R_seq k) q.1.1 q.1.2 q.2) atTop
          (𝓝 (aLimitFromSpectral aZ aTildeRho Tr (q.2 - (q.1.2 - q.1.1) / 2) *
            aLimitFromSpectral aZ aTildeRho Tr (q.2 + (q.1.2 - q.1.1) / 2) *
              (1 - 2 * u * M0 * trapezoidArea Tr q.1.1 q.1.2))) :=
        ((haLat_pt _ (-q.1.1 / 2) q.2).mul (haLat_pt _ (q.1.1 / 2) q.2)).mul tendsto_const_nhds
      exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hAR_pt)
  -- Step 5: Apply Schur test to `(∫ a, Gk k a) - Ak_int k` for large `k`, then pass `k → ∞`!
  have hdiff_lim : Tendsto (fun k => ‖(∫ a : ℝ, Gk k a) - Ak_int k‖) atTop
      (𝓝 ‖trialForm u T f g - Alim_op‖) := (htrial_lim.sub hAk_lim).norm
  refine le_of_tendsto hdiff_lim ?_
  filter_upwards [hKR_bnd_k, hAR_bnd_k, hschur_k] with k hKR_b hAR_b hsch_k
  let Δ : ℝ → ℝ → ℝ → ℝ := fun r r' a => KR (R_seq k) r r' a - AR (R_seq k) r r' a
  let K_int : ℝ → ℝ → ℝ := fun r r' => ∫ a : ℝ, Δ r r' a
  have hKR_prod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      starRingEnd ℂ (f q.2.1) * g q.2.2 * ((KR (R_seq k) q.2.1 q.2.2 q.1 : ℝ) : ℂ))
      (volume.prod (μI.prod μI)) := by
    have hm : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        starRingEnd ℂ (f q.2.1) * g q.2.2 * ((KR (R_seq k) q.2.1 q.2.2 q.1 : ℝ) : ℂ)) :=
      (((Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_fst.comp measurable_snd)).mul
        (hg_cont.measurable.comp (measurable_snd.comp measurable_snd))).mul
        (Complex.continuous_ofReal.measurable.comp (hKR_meas (R_seq k)))
    refine (((integrable_exp_neg_abs (half_pos hν)).const_mul (Mf' * Mg' * MK)).mul_prod
      (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae_q_right] with q hq
    rw [mul_one, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hfg := mul_le_mul ((hMf q.2.1 hq.1).trans (le_max_left _ 0))
      ((hMg q.2.2 hq.2).trans (le_max_left _ 0)) (norm_nonneg _) hMf'_nn
    have hall := mul_le_mul hfg (hKR_b q.2.1 hq.1 q.2.2 hq.2 q.1) (abs_nonneg _) (mul_nonneg hMf'_nn hMg'_nn)
    linarith
  have hGk_swap : (∫ a : ℝ, Gk k a) =
      ∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((∫ a : ℝ, KR (R_seq k) r r' a : ℝ) : ℂ) ∂μI) ∂μI := by
    have hGk_ae : ∀ᵐ a : ℝ ∂volume, Gk k a = ∫ u : ℝ × ℝ,
        starRingEnd ℂ (f u.1) * g u.2 * ((KR (R_seq k) u.1 u.2 a : ℝ) : ℂ) ∂(μI.prod μI) := by
      filter_upwards [((integrable_prod_iff hKR_prod_int.aestronglyMeasurable).mp hKR_prod_int).1] with a ha
      exact (integral_prod _ ha).symm
    rw [integral_congr_ae hGk_ae,
      integral_integral_swap (f := fun (a : ℝ) (u : ℝ × ℝ) =>
        starRingEnd ℂ (f u.1) * g u.2 * ((KR (R_seq k) u.1 u.2 a : ℝ) : ℂ)) hKR_prod_int,
      integral_prod _ hKR_prod_int.integral_prod_right]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun r' => ?_)
    dsimp only
    rw [integral_const_mul, ← ofReal_integral_eq]
  have hAR_prod_int_c : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      starRingEnd ℂ (f q.2.1) * g q.2.2 * ((AR (R_seq k) q.2.1 q.2.2 q.1 : ℝ) : ℂ))
      (volume.prod (μI.prod μI)) := by
    have hm : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        starRingEnd ℂ (f q.2.1) * g q.2.2 * ((AR (R_seq k) q.2.1 q.2.2 q.1 : ℝ) : ℂ)) :=
      (((Complex.continuous_conj.comp hf_cont).measurable.comp (measurable_fst.comp measurable_snd)).mul
        (hg_cont.measurable.comp (measurable_snd.comp measurable_snd))).mul
        (Complex.continuous_ofReal.measurable.comp (hAR_meas (R_seq k)))
    refine (((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul (Mf' * Mg' * (Ca ^ 2 * M_wt))).mul_prod
      (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae_q_right] with q hq
    rw [mul_one, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hfg := mul_le_mul ((hMf q.2.1 hq.1).trans (le_max_left _ 0))
      ((hMg q.2.2 hq.2).trans (le_max_left _ 0)) (norm_nonneg _) hMf'_nn
    have hall := mul_le_mul hfg (hAR_b q.2.1 hq.1 q.2.2 hq.2 q.1) (abs_nonneg _) (mul_nonneg hMf'_nn hMg'_nn)
    linarith
  have hdiff_eq : (∫ a : ℝ, Gk k a) - Ak_int k =
      ∫ r : ℝ, (∫ r' : ℝ, starRingEnd ℂ (f r) * g r' * ((K_int r r' : ℝ) : ℂ) ∂μI) ∂μI := by
    rw [hGk_swap]
    have hK_int_prod : Integrable (fun u : ℝ × ℝ =>
        starRingEnd ℂ (f u.1) * g u.2 * ((∫ a : ℝ, KR (R_seq k) u.1 u.2 a : ℝ) : ℂ)) (μI.prod μI) := by
      refine hKR_prod_int.integral_prod_right.congr (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [integral_const_mul, ← ofReal_integral_eq]
    have hA_int_prod : Integrable (fun u : ℝ × ℝ =>
        starRingEnd ℂ (f u.1) * g u.2 * ((∫ a : ℝ, AR (R_seq k) u.1 u.2 a : ℝ) : ℂ)) (μI.prod μI) := by
      refine hAR_prod_int_c.integral_prod_right.congr (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [integral_const_mul, ← ofReal_integral_eq]
    rw [← integral_prod _ hK_int_prod, show Ak_int k =
        ∫ u : ℝ × ℝ, starRingEnd ℂ (f u.1) * g u.2 * ((∫ a : ℝ, AR (R_seq k) u.1 u.2 a : ℝ) : ℂ) ∂(μI.prod μI) from
        (integral_prod _ hA_int_prod).symm,
      ← integral_sub hK_int_prod hA_int_prod,
      integral_prod (fun u : ℝ × ℝ =>
        starRingEnd ℂ (f u.1) * g u.2 * ((∫ a : ℝ, KR (R_seq k) u.1 u.2 a : ℝ) : ℂ) -
        starRingEnd ℂ (f u.1) * g u.2 * ((∫ a : ℝ, AR (R_seq k) u.1 u.2 a : ℝ) : ℂ))
        (hK_int_prod.sub hA_int_prod)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
    have hKR_a : Integrable (fun a : ℝ => KR (R_seq k) r r' a) volume :=
      ((integrable_exp_neg_abs (half_pos hν)).const_mul MK).mono'
        ((hKR_meas (R_seq k)).comp (measurable_id.prodMk (measurable_const (a := (r, r'))))).aestronglyMeasurable
        (Eventually.of_forall fun a => hKR_b r hr r' hr' a)
    have hAR_a : Integrable (fun a : ℝ => AR (R_seq k) r r' a) volume :=
      ((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul (Ca ^ 2 * M_wt)).mono'
        ((hAR_meas (R_seq k)).comp (measurable_id.prodMk (measurable_const (a := (r, r'))))).aestronglyMeasurable
        (Eventually.of_forall fun a => hAR_b r hr r' hr' a)
    dsimp only [K_int, Δ]
    rw [integral_sub hKR_a hAR_a, Complex.ofReal_sub, mul_sub]
  rw [hdiff_eq]
  -- Apply Part 2's AM-GM Schur test!
  have hK_joint_int : Integrable (Function.uncurry K_int) (μI.prod μI) := by
    have hΔ_int : Integrable (fun q : ℝ × (ℝ × ℝ) => Δ q.2.1 q.2.2 q.1) (volume.prod (μI.prod μI)) := by
      have h1 : Integrable (fun q : ℝ × (ℝ × ℝ) => KR (R_seq k) q.2.1 q.2.2 q.1) (volume.prod (μI.prod μI)) := by
        refine (((integrable_exp_neg_abs (half_pos hν)).const_mul MK).mul_prod (integrable_const (1 : ℝ))).mono'
          (hKR_meas (R_seq k)).aestronglyMeasurable ?_
        filter_upwards [hae_q_right] with q hq
        rw [mul_one, Real.norm_eq_abs]; exact hKR_b q.2.1 hq.1 q.2.2 hq.2 q.1
      have h2 : Integrable (fun q : ℝ × (ℝ × ℝ) => AR (R_seq k) q.2.1 q.2.2 q.1) (volume.prod (μI.prod μI)) := by
        refine (((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul (Ca ^ 2 * M_wt)).mul_prod
          (integrable_const (1 : ℝ))).mono' (hAR_meas (R_seq k)).aestronglyMeasurable ?_
        filter_upwards [hae_q_right] with q hq
        rw [mul_one, Real.norm_eq_abs]; exact hAR_b q.2.1 hq.1 q.2.2 hq.2 q.1
      exact h1.sub h2
    exact hΔ_int.integral_prod_right
  have hrow_k : ∀ r ∈ Set.Icc r0 r1, (∫ r' in Set.Icc r0 r1, |K_int r r'|) ≤ B := by
    intro r hr
    have hmono : (∫ r' : ℝ, |K_int r r'| ∂μI) ≤ ∫ r' : ℝ, (∫ a : ℝ, |Δ r r' a|) ∂μI := by
      have hint_abs : Integrable (fun r' : ℝ => ∫ a : ℝ, |Δ r r' a|) μI := by
        have h1 : Integrable (fun q : ℝ × ℝ => |Δ r q.2 q.1|) (volume.prod μI) := by
          have hm : Measurable (fun q : ℝ × ℝ => |Δ r q.2 q.1|) :=
            (((hKR_meas (R_seq k)).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).sub
              ((hAR_meas (R_seq k)).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).abs
          have hdom := ((integrable_exp_neg_abs (half_pos hν)).const_mul MK).add
            ((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul (Ca ^ 2 * M_wt))
          refine (hdom.mul_prod (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with q hq
          rw [mul_one, Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_sub _ _).trans (add_le_add (hKR_b r hr q.2 hq q.1) (hAR_b r hr q.2 hq q.1))
        exact h1.integral_prod_right
      refine integral_mono_ae ?_ hint_abs ?_
      · refine hint_abs.mono' ?_ (Eventually.of_forall fun r' => ?_)
        · have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Δ r q.1 q.2) :=
            (((hKR_meas (R_seq k)).comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).sub
              ((hAR_meas (R_seq k)).comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))).stronglyMeasurable
          exact (hsm.integral_prod_right' (ν := volume)).measurable.abs.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_integral_le_integral_abs
      · exact Eventually.of_forall fun r' => abs_integral_le_integral_abs
    exact hmono.trans (hsch_k.1 r hr)
  have hcol_k : ∀ r' ∈ Set.Icc r0 r1, (∫ r in Set.Icc r0 r1, |K_int r r'|) ≤ B := by
    intro r' hr'
    have hmono : (∫ r : ℝ, |K_int r r'| ∂μI) ≤ ∫ r : ℝ, (∫ a : ℝ, |Δ r r' a|) ∂μI := by
      have hint_abs : Integrable (fun r : ℝ => ∫ a : ℝ, |Δ r r' a|) μI := by
        have h1 : Integrable (fun q : ℝ × ℝ => |Δ q.2 r' q.1|) (volume.prod μI) := by
          have hm : Measurable (fun q : ℝ × ℝ => |Δ q.2 r' q.1|) :=
            (((hKR_meas (R_seq k)).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).sub
              ((hAR_meas (R_seq k)).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).abs
          have hdom := ((integrable_exp_neg_abs (half_pos hν)).const_mul MK).add
            ((integrable_exp_neg_abs (by positivity : 0 < 2 * ca)).const_mul (Ca ^ 2 * M_wt))
          refine (hdom.mul_prod (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with q hq
          rw [mul_one, Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_sub _ _).trans (add_le_add (hKR_b q.2 hq r' hr' q.1) (hAR_b q.2 hq r' hr' q.1))
        exact h1.integral_prod_right
      refine integral_mono_ae ?_ hint_abs ?_
      · refine hint_abs.mono' ?_ (Eventually.of_forall fun r => ?_)
        · have hsm : StronglyMeasurable (fun q : ℝ × ℝ => Δ q.1 r' q.2) :=
            (((hKR_meas (R_seq k)).comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).sub
              ((hAR_meas (R_seq k)).comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))).stronglyMeasurable
          exact (hsm.integral_prod_right' (ν := volume)).measurable.abs.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_integral_le_integral_abs
      · exact Eventually.of_forall fun r => abs_integral_le_integral_abs
    exact hmono.trans (hsch_k.2 r' hr')
  exact schur_test_Icc hr01 hB hf_cont hf_supp hg_cont hg_supp hK_joint_int hrow_k hcol_k

end IsingWeakFieldParticles
