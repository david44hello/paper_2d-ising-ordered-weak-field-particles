-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scaling, spectral weights and the dual coupling

Griffiths comparison transfers the CIM limits to both temperatures.
Positive-time bump tests recover pointwise bounds from smeared estimates.
The spectral weight of the chosen bump is positive at each positive mass.
At large distances the dual coupling is bounded by the disordered coupling
at twice the length scale.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Real ENNReal ContDiff

namespace IsingWeakFieldParticles

/-! ### Part 1. Continuity of the scaling limit in the mass parameter -/

/-! ### The Griffiths squeeze for both temperature regimes -/

/-- A lattice pair trapped between neighboring CIM couplings has the common
scaling limit at b. Subtract the square of the limiting mean m. -/
theorem pair_limit_of_squeeze (b m : ℝ)
    (m0Lat : ℕ → ℝ) (twoPt0Lat : ℕ → Site → ℝ)
    (twoPtBeta : ℕ → ℝ → Site → ℝ) (G0Full : ℝ → ℝ → ℝ)
    (hM0 : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) atTop (𝓝 m))
    (hG0_cont : ∀ r : ℝ, 0 < r → ContinuousAt (fun m' : ℝ => G0Full m' r) b)
    (hCIM : ∀ (m' : ℝ) (x : ℝ × ℝ), x ≠ (0, 0) → ∀ (xR : ℕ → Site),
      Tendsto (fun R : ℕ => ((xR R).1 : ℝ) / (R : ℝ)) atTop (𝓝 x.1) →
      Tendsto (fun R : ℕ => ((xR R).2 : ℝ) / (R : ℝ)) atTop (𝓝 x.2) →
      Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * twoPtBeta R m' (xR R)) atTop
        (𝓝 (G0Full m' (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)))))
    (hSqueeze : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ y : Site,
      twoPtBeta R (b + ε) y ≤ twoPt0Lat R y ∧ twoPt0Lat R y ≤ twoPtBeta R (b - ε) y)
    (x : ℝ × ℝ) (hx : x ≠ (0, 0)) (xR : ℕ → Site)
    (hx1 : Tendsto (fun R : ℕ => ((xR R).1 : ℝ) / (R : ℝ)) atTop (𝓝 x.1))
    (hx2 : Tendsto (fun R : ℕ => ((xR R).2 : ℝ) / (R : ℝ)) atTop (𝓝 x.2)) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * (twoPt0Lat R (xR R) - m0Lat R ^ 2)) atTop
      (𝓝 (G0Full b (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) - m ^ 2)) := by
  set r : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)
  have hr_pos : 0 < r := by
    apply Real.sqrt_pos.mpr
    by_contra hle
    push Not at hle
    have h1 : x.1 = 0 := by nlinarith
    have h2 : x.2 = 0 := by nlinarith
    exact hx (Prod.ext h1 h2)
  have hfull : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * twoPt0Lat R (xR R)) atTop
      (𝓝 (G0Full b r)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨ε, hε_pos, hε_cont⟩ := Metric.continuousAt_iff.mp (hG0_cont r hr_pos) (δ / 2) (half_pos hδ)
    have hlow_dist : |G0Full (b + ε / 2) r - G0Full b r| < δ / 2 := by
      have h1 : dist (b + ε / 2) (b : ℝ) < ε := by
        rw [Real.dist_eq]; simp only [add_sub_cancel_left]; rw [abs_of_pos (half_pos hε_pos)]; linarith
      simpa [Real.dist_eq] using hε_cont h1
    have hhigh_dist : |G0Full (b - ε / 2) r - G0Full b r| < δ / 2 := by
      have h1 : dist (b - ε / 2) (b : ℝ) < ε := by
        rw [Real.dist_eq, show b - ε / 2 - b = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε_pos)]
        linarith
      simpa [Real.dist_eq] using hε_cont h1
    have hlim_low := Metric.tendsto_atTop.mp (hCIM (b + ε / 2) x hx xR hx1 hx2) (δ / 2) (half_pos hδ)
    have hlim_high := Metric.tendsto_atTop.mp (hCIM (b - ε / 2) x hx xR hx1 hx2) (δ / 2) (half_pos hδ)
    obtain ⟨N1, hN1⟩ := hlim_low
    obtain ⟨N2, hN2⟩ := hlim_high
    obtain ⟨N3, hN3⟩ := eventually_atTop.mp (hSqueeze (ε / 2) (half_pos hε_pos))
    refine ⟨max (max N1 N2) N3, fun R hR => ?_⟩
    have hR1 : N1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    have hR2 : N2 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hR3 : N3 ≤ R := le_trans (le_max_right _ _) hR
    have hsq := hN3 R hR3 (xR R)
    have hRpow_nn : 0 ≤ (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg R) _
    have h1 := hN1 R hR1
    have h2 := hN2 R hR2
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [abs_lt] at h1 h2 hlow_dist hhigh_dist ⊢
    have hlo : (R : ℝ) ^ (1 / 4 : ℝ) * twoPtBeta R (b + ε / 2) (xR R) ≤
        (R : ℝ) ^ (1 / 4 : ℝ) * twoPt0Lat R (xR R) :=
      mul_le_mul_of_nonneg_left hsq.1 hRpow_nn
    have hhi : (R : ℝ) ^ (1 / 4 : ℝ) * twoPt0Lat R (xR R) ≤
        (R : ℝ) ^ (1 / 4 : ℝ) * twoPtBeta R (b - ε / 2) (xR R) :=
      mul_le_mul_of_nonneg_left hsq.2 hRpow_nn
    constructor <;> linarith
  have hm_sq : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) * m0Lat R ^ 2) atTop (𝓝 (m ^ 2)) := by
    have h1 : Tendsto (fun R : ℕ => ((R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) ^ 2) atTop (𝓝 (m ^ 2)) :=
      hM0.pow 2
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hR_nn]
    norm_num
  have hsub := hfull.sub hm_sq
  refine hsub.congr fun R => by ring

/-! ### Part 2. Pointwise bounds from smooth test functions -/

/-- **From smeared to pointwise inequalities in Corollary 3.2.**
If `H : ℝ → ℝ` is continuous on `(0, ∞)` and satisfies the smeared-test inequality
`L * (∫ f) * (∫ g) ≤ ∫∫ f(x) g(y) H(‖x - y‖) dx dy ≤ U * (∫ f) * (∫ g)`
for every pair of nonnegative smooth compactly supported tests `f, g : ℝ × ℝ → ℝ` supported inside
disjoint balls of radius `δ` around `0` and `(r, 0)`, then `L ≤ H r ≤ U`. -/
theorem pair_scaling_bound_of_smeared {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ioi 0))
    {r L U : ℝ} (hr : 0 < r) {w : ℝ} (hw : 0 < w)
    (hsmeared : ∀ (f g : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      HasCompactSupport f → HasCompactSupport g →
      (∀ x y : ℝ × ℝ, f x ≠ 0 → g y ≠ 0 →
        r/2 ≤ y.1 - x.1 ∧ dist (y - x) (r, (0:ℝ)) < w ∧ |Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) - r| < 1 / 100) →
      L * (∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y) ≤
        (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) ∧
      (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) ≤
        U * (∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) :
    L ≤ H r ∧ H r ≤ U := by
  have hcont_r : ContinuousAt H r := hH_cont.continuousAt (isOpen_Ioi.mem_nhds hr)
  have hboth : ∀ ε : ℝ, 0 < ε → L - ε ≤ H r ∧ H r ≤ U + ε := by
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_r ε hε
    set δ : ℝ := min (min (η / 4) (r / 4)) (min (1 / 400 : ℝ) (w/4))
    have hδ_pos : 0 < δ := by
      dsimp [δ]; positivity
    let b : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
    let φ : ℝ × ℝ → ℝ := fun p => b p.1 * b p.2
    let f : ℝ × ℝ → ℝ := φ
    let g : ℝ × ℝ → ℝ := fun p => φ (p.1 - r, p.2)
    have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
    have hf_smooth : ContDiff ℝ ∞ f :=
      (hb_smooth.comp contDiff_fst).mul (hb_smooth.comp contDiff_snd)
    have hg_smooth : ContDiff ℝ ∞ g :=
      (hb_smooth.comp (contDiff_fst.sub contDiff_const)).mul (hb_smooth.comp contDiff_snd)
    have hf_nn : ∀ x, 0 ≤ f x := fun x => mul_nonneg (b.nonneg' x.1) (b.nonneg' x.2)
    have hg_nn : ∀ y, 0 ≤ g y := fun y => mul_nonneg (b.nonneg' (y.1 - r)) (b.nonneg' y.2)
    have hf_supp : ∀ x : ℝ × ℝ, f x ≠ 0 → |x.1| < δ ∧ |x.2| < δ := by
      intro x hx
      have h1 : b x.1 ≠ 0 := left_ne_zero_of_mul hx
      have h2 : b x.2 ≠ 0 := right_ne_zero_of_mul hx
      have hm1 : x.1 ∈ Function.support (b : ℝ → ℝ) := h1
      have hm2 : x.2 ∈ Function.support (b : ℝ → ℝ) := h2
      rw [b.support_eq] at hm1 hm2
      exact ⟨by simpa [Real.dist_eq] using Metric.mem_ball.mp hm1,
             by simpa [Real.dist_eq] using Metric.mem_ball.mp hm2⟩
    have hg_supp : ∀ y : ℝ × ℝ, g y ≠ 0 → |y.1 - r| < δ ∧ |y.2| < δ := by
      intro y hy
      exact hf_supp (y.1 - r, y.2) hy
    have hf_cs : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ)) ?_
      intro x hx
      obtain ⟨h1, h2⟩ := hf_supp x hx
      exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
             ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
    have hg_cs : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (r - δ) (r + δ) ×ˢ Set.Icc (-δ) δ)) ?_
      intro y hy
      obtain ⟨h1, h2⟩ := hg_supp y hy
      exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
             ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
    have hdist_close : ∀ x y : ℝ × ℝ, f x ≠ 0 → g y ≠ 0 →
        |Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) - r| < 4 * δ := by
      intro x y hfx hgy
      obtain ⟨hx1, hx2⟩ := hf_supp x hfx
      obtain ⟨hy1, hy2⟩ := hg_supp y hgy
      set a : ℝ := x.1 - y.1 + r
      set c : ℝ := x.2 - y.2
      have ha : |a| < 2 * δ := by
        have : a = x.1 - (y.1 - r) := by dsimp [a]; ring
        rw [this]
        calc |x.1 - (y.1 - r)| ≤ |x.1| + |y.1 - r| := abs_sub _ _
          _ < δ + δ := add_lt_add hx1 hy1
          _ = 2 * δ := by ring
      have hc : |c| < 2 * δ := by
        calc |x.2 - y.2| ≤ |x.2| + |y.2| := abs_sub _ _
          _ < δ + δ := add_lt_add hx2 hy2
          _ = 2 * δ := by ring
      have h4δ_lt_r : 4 * δ ≤ r := by
        have : δ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hlo : r - 4 * δ < Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
        have h1 : r - 2 * δ < -(x.1 - y.1) := by
          have : -(x.1 - y.1) = r - a := by dsimp [a]; ring
          rw [this]; linarith [(abs_lt.mp ha).2]
        have hpos : 0 < r - 2 * δ := by linarith
        have hsq : (r - 2 * δ) ^ 2 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
          nlinarith [sq_nonneg (x.2 - y.2)]
        have hlt : r - 2 * δ < Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
          rw [← Real.sqrt_sq hpos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        linarith
      have hhi : Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) < r + 4 * δ := by
        have h1 : |x.1 - y.1| < r + 2 * δ := by
          have : x.1 - y.1 = a - r := by dsimp [a]; ring
          rw [this]
          calc |a - r| ≤ |a| + |r| := abs_sub a r
            _ = |a| + r := by rw [abs_of_pos hr]
            _ < 2 * δ + r := by linarith
            _ = r + 2 * δ := by ring
        have hsq : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 < (r + 4 * δ) ^ 2 := by
          have h1sq : (x.1 - y.1) ^ 2 < (r + 2 * δ) ^ 2 := by
            rw [← sq_abs (x.1 - y.1)]
            nlinarith [abs_nonneg (x.1 - y.1)]
          have h2sq : (x.2 - y.2) ^ 2 < (2 * δ) ^ 2 := by
            rw [← sq_abs (x.2 - y.2)]
            nlinarith [abs_nonneg (x.2 - y.2)]
          nlinarith
        have hpos : 0 ≤ r + 4 * δ := by linarith
        rw [← Real.sqrt_sq hpos]
        exact Real.sqrt_lt_sqrt (by positivity) hsq
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsm := hsmeared f g hf_smooth hg_smooth hf_nn hg_nn hf_cs hg_cs fun x y hfx hgy => by
      have h4 : 4 * δ ≤ 1 / 100 := by
        have : δ ≤ 1 / 400 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hcl := hdist_close x y hfx hgy
      have hne : r/2 ≤ y.1 - x.1 := by
        have hδ : δ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [(abs_lt.mp (hf_supp x hfx).1).2,(abs_lt.mp (hg_supp y hgy).1).1]
      refine ⟨hne, ?_, lt_of_lt_of_le hcl h4⟩
      obtain ⟨ha,hb⟩ := hf_supp x hfx
      obtain ⟨hc,hd⟩ := hg_supp y hgy
      have hw' : δ ≤ w/4 := (min_le_right _ _).trans (min_le_right _ _)
      simp only [Prod.dist_eq, Prod.fst_sub, Prod.snd_sub, Real.dist_eq, max_lt_iff, abs_lt]
      rw [abs_lt] at ha hb hc hd
      constructor <;> constructor <;> linarith
    have hb_int_pos : 0 < ∫ t : ℝ, (b t : ℝ) := by
      have hb_int : Integrable (b : ℝ → ℝ) volume :=
        b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hsub : Set.Icc (-(δ / 2)) (δ / 2) ⊆ Metric.closedBall (0 : ℝ) b.rIn := by
        intro t ht
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨ht.1, ht.2⟩
      have h1 : ∫ t in Set.Icc (-(δ / 2)) (δ / 2), (1 : ℝ) ≤ ∫ t in Set.Icc (-(δ / 2)) (δ / 2), (b t : ℝ) := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hb_int.integrableOn measurableSet_Icc fun t ht => ?_
        rw [b.one_of_mem_closedBall (hsub ht)]
      have h2 : ∫ t in Set.Icc (-(δ / 2)) (δ / 2), (b t : ℝ) ≤ ∫ t : ℝ, (b t : ℝ) :=
        setIntegral_le_integral hb_int (ae_of_all _ fun t => b.nonneg' t)
      have h3 : ∫ _t in Set.Icc (-(δ / 2)) (δ / 2), (1 : ℝ) = δ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc]
        rw [ENNReal.toReal_ofReal (by linarith)]; ring
      linarith
    have hf_int_eq : (∫ x : ℝ × ℝ, f x) = (∫ t : ℝ, (b t : ℝ)) * (∫ t : ℝ, (b t : ℝ)) := by
      have hprod : volume = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
      rw [hprod, integral_prod_mul]
    have hg_int_eq : (∫ y : ℝ × ℝ, g y) = (∫ t : ℝ, (b t : ℝ)) * (∫ t : ℝ, (b t : ℝ)) := by
      have hpm := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun t => (b (t - r) : ℝ)) (fun t => (b t : ℝ))
      have hsh : (∫ t : ℝ, (b (t - r) : ℝ)) = ∫ t : ℝ, (b t : ℝ) :=
        integral_sub_right_eq_self (b : ℝ → ℝ) r
      rw [Measure.volume_eq_prod]
      simpa [g, φ, hsh] using hpm
    have hf_pos : 0 < ∫ x : ℝ × ℝ, f x := by rw [hf_int_eq]; exact mul_pos hb_int_pos hb_int_pos
    have hg_pos : 0 < ∫ y : ℝ × ℝ, g y := by rw [hg_int_eq]; exact mul_pos hb_int_pos hb_int_pos
    have hfg_pos : 0 < (∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y) := mul_pos hf_pos hg_pos
    have hf_int : Integrable f volume := hf_smooth.continuous.integrable_of_hasCompactSupport hf_cs
    have hg_int : Integrable g volume := hg_smooth.continuous.integrable_of_hasCompactSupport hg_cs
    have hH_close : ∀ x y : ℝ × ℝ, f x ≠ 0 → g y ≠ 0 →
        H r - ε ≤ H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) ∧
        H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) ≤ H r + ε := by
      intro x y hfx hgy
      have hd : dist (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) r < η := by
        rw [Real.dist_eq]
        have h4η : 4 * δ ≤ η := by
          have : δ ≤ η / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        exact lt_of_lt_of_le (hdist_close x y hfx hgy) h4η
      have habs := hη hd
      rw [Real.dist_eq, abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    have hpt_lo : ∀ x y : ℝ × ℝ,
        f x * g y * (H r - ε) ≤ f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) := by
      intro x y
      by_cases hfx : f x = 0
      · simp [hfx]
      · by_cases hgy : g y = 0
        · simp [hgy]
        · exact mul_le_mul_of_nonneg_left (hH_close x y hfx hgy).1 (mul_nonneg (hf_nn x) (hg_nn y))
    have hpt_hi : ∀ x y : ℝ × ℝ,
        f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) ≤ f x * g y * (H r + ε) := by
      intro x y
      by_cases hfx : f x = 0
      · simp [hfx]
      · by_cases hgy : g y = 0
        · simp [hgy]
        · exact mul_le_mul_of_nonneg_left (hH_close x y hfx hgy).2 (mul_nonneg (hf_nn x) (hg_nn y))
    have hinner_int : ∀ x : ℝ × ℝ,
        Integrable (fun y : ℝ × ℝ => f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) volume := by
      intro x
      by_cases hfx : f x = 0
      · simp [hfx]
      · refine (hg_int.const_mul (f x * (|H r| + ε))).mono' ?_ (ae_of_all _ fun y => ?_)
        · have hcont : ContinuousOn (fun y : ℝ × ℝ =>
              f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) Set.univ := by
            intro y _
            by_cases hgy : g y = 0
            · have hy_supp : y ∉ tsupport g → ContinuousAt (fun y' : ℝ × ℝ =>
                  f x * g y' * H (Real.sqrt ((x.1 - y'.1) ^ 2 + (x.2 - y'.2) ^ 2))) y := by
                intro hns
                have hmem : (tsupport g)ᶜ ∈ 𝓝 y := (isClosed_tsupport g).isOpen_compl.mem_nhds hns
                have hzero : (fun y' : ℝ × ℝ =>
                    f x * g y' * H (Real.sqrt ((x.1 - y'.1) ^ 2 + (x.2 - y'.2) ^ 2))) =ᶠ[𝓝 y] 0 := by
                  filter_upwards [hmem] with z hz
                  simp [image_eq_zero_of_notMem_tsupport hz]
                exact continuousAt_const.congr hzero.symm
              by_cases hts : y ∈ tsupport g
              · -- Even on `tsupport g`, `dist(x, y) ≥ r - 4δ > 0`, so `H` is continuous at `dist(x, y)`
                have hx_s := hf_supp x hfx
                have hy_cl : y ∈ Set.Icc (r - δ) (r + δ) ×ˢ Set.Icc (-δ) δ := by
                  have hsub : Function.support g ⊆ Set.Icc (r - δ) (r + δ) ×ˢ Set.Icc (-δ) δ := by
                    intro z hz; obtain ⟨h1, h2⟩ := hg_supp z hz
                    exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
                           ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
                  exact closure_minimal hsub (isClosed_Icc.prod isClosed_Icc) hts
                have hpos_d : 0 < Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
                  apply Real.sqrt_pos.mpr
                  have h4δ : 4 * δ ≤ r := by
                    have : δ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
                    linarith
                  have h1 : r - 2 * δ < y.1 - x.1 := by
                    linarith [hy_cl.1.1, (abs_lt.mp hx_s.1).2]
                  nlinarith [sq_nonneg (x.2 - y.2)]
                have hcH : ContinuousAt (fun y' : ℝ × ℝ => H (Real.sqrt ((x.1 - y'.1) ^ 2 + (x.2 - y'.2) ^ 2))) y :=
                  ContinuousAt.comp (f := fun y' : ℝ × ℝ => Real.sqrt ((x.1 - y'.1) ^ 2 + (x.2 - y'.2) ^ 2)) (g := H)
                    (hH_cont.continuousAt (isOpen_Ioi.mem_nhds hpos_d)) (by fun_prop : Continuous _).continuousAt
                exact ((continuousAt_const.mul hg_smooth.continuous.continuousAt).mul hcH).continuousWithinAt
              · exact (hy_supp hts).continuousWithinAt
            · have hpos_d : 0 < Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
                have hcl := hdist_close x y hfx hgy
                have h4δ : 4 * δ ≤ r := by
                  have : δ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
                  linarith
                linarith [(abs_lt.mp hcl).1]
              have hcH : ContinuousAt (fun y' : ℝ × ℝ => H (Real.sqrt ((x.1 - y'.1) ^ 2 + (x.2 - y'.2) ^ 2))) y :=
                ContinuousAt.comp (f := fun y' : ℝ × ℝ => Real.sqrt ((x.1 - y'.1) ^ 2 + (x.2 - y'.2) ^ 2)) (g := H)
                  (hH_cont.continuousAt (isOpen_Ioi.mem_nhds hpos_d)) (by fun_prop : Continuous _).continuousAt
              exact ((continuousAt_const.mul hg_smooth.continuous.continuousAt).mul hcH).continuousWithinAt
          exact (continuousOn_univ.mp hcont).aestronglyMeasurable
        · by_cases hgy : g y = 0
          · simp [hgy]
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn x), abs_of_nonneg (hg_nn y)]
            have hH_le : |H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))| ≤ |H r| + ε := by
              obtain ⟨h1, h2⟩ := hH_close x y hfx hgy
              rw [abs_le]
              exact ⟨by linarith [neg_abs_le (H r)], by linarith [le_abs_self (H r)]⟩
            calc f x * g y * |H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))|
                ≤ f x * g y * (|H r| + ε) := mul_le_mul_of_nonneg_left hH_le (mul_nonneg (hf_nn x) (hg_nn y))
              _ = f x * (|H r| + ε) * g y := by ring
    have houter_int : Integrable (fun x : ℝ × ℝ =>
        ∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) volume := by
      have hdom : Integrable (fun x : ℝ × ℝ => f x * (∫ y : ℝ × ℝ, g y) * (|H r| + ε)) volume :=
        (hf_int.mul_const _).mul_const _
      have hf_le1 : ∀ x : ℝ × ℝ, f x ≤ 1 := fun x => by
        dsimp [f, φ]
        calc (b x.1 : ℝ) * (b x.2 : ℝ) ≤ 1 * 1 := mul_le_mul (b.le_one) (b.le_one) (b.nonneg' _) zero_le_one
          _ = 1 := one_mul 1
      have hcont_outer : Continuous (fun x : ℝ × ℝ =>
          ∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) := by
        refine continuous_of_dominated (bound := fun y => g y * (|H r| + ε)) ?_ ?_
          (hg_int.mul_const (|H r| + ε)) ?_
        · exact fun x => (hinner_int x).aestronglyMeasurable
        · intro x; refine ae_of_all _ fun y => ?_
          by_cases hfx : f x = 0
          · simp [hfx]; exact mul_nonneg (hg_nn y) (by positivity)
          · by_cases hgy : g y = 0
            · simp [hgy]
            · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn x), abs_of_nonneg (hg_nn y)]
              have hH_le : |H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))| ≤ |H r| + ε := by
                obtain ⟨h1, h2⟩ := hH_close x y hfx hgy
                rw [abs_le]
                exact ⟨by linarith [neg_abs_le (H r)], by linarith [le_abs_self (H r)]⟩
              calc f x * g y * |H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))|
                  ≤ 1 * g y * (|H r| + ε) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (hf_le1 x) (hg_nn y)) hH_le (abs_nonneg _)
                      (mul_nonneg zero_le_one (hg_nn y))
                _ = g y * (|H r| + ε) := by ring
        · refine ae_of_all _ fun y => ?_
          by_cases hgy : g y = 0
          · simp [hgy]; exact continuous_const
          · refine continuous_iff_continuousAt.mpr fun x => ?_
            by_cases hts : x ∈ tsupport f
            · have hx_cl : x ∈ Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ := by
                have hsub : Function.support f ⊆ Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ := by
                  intro z hz; obtain ⟨h1, h2⟩ := hf_supp z hz
                  exact ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
                         ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩
                exact closure_minimal hsub (isClosed_Icc.prod isClosed_Icc) hts
              have hy_s := hg_supp y hgy
              have hpos_d : 0 < Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
                apply Real.sqrt_pos.mpr
                have h4δ : 4 * δ ≤ r := by
                  have : δ ≤ r / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
                  linarith
                have h1 : r - 2 * δ < y.1 - x.1 := by
                  linarith [hx_cl.1.2, (abs_lt.mp hy_s.1).1]
                nlinarith [sq_nonneg (x.2 - y.2)]
              have hcH : ContinuousAt (fun x' : ℝ × ℝ => H (Real.sqrt ((x'.1 - y.1) ^ 2 + (x'.2 - y.2) ^ 2))) x :=
                ContinuousAt.comp (f := fun x' : ℝ × ℝ => Real.sqrt ((x'.1 - y.1) ^ 2 + (x'.2 - y.2) ^ 2)) (g := H)
                  (hH_cont.continuousAt (isOpen_Ioi.mem_nhds hpos_d)) (by fun_prop : Continuous _).continuousAt
              exact (hf_smooth.continuous.continuousAt.mul continuousAt_const).mul hcH
            · have hmem : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hts
              have hzero : (fun x' : ℝ × ℝ =>
                  f x' * g y * H (Real.sqrt ((x'.1 - y.1) ^ 2 + (x'.2 - y.2) ^ 2))) =ᶠ[𝓝 x] 0 := by
                filter_upwards [hmem] with z hz
                simp [image_eq_zero_of_notMem_tsupport hz]
              exact continuousAt_const.congr hzero.symm
      refine hdom.mono' hcont_outer.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))|
          ≤ ∫ y : ℝ × ℝ, |f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ × ℝ, f x * g y * (|H r| + ε) := by
            refine integral_mono (hinner_int x).abs ((hg_int.const_mul (f x)).mul_const _) fun y => ?_
            by_cases hfx : f x = 0
            · simp [hfx]
            · by_cases hgy : g y = 0
              · simp [hgy]
              · rw [abs_mul, abs_mul, abs_of_nonneg (hf_nn x), abs_of_nonneg (hg_nn y)]
                have hH_le : |H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))| ≤ |H r| + ε := by
                  obtain ⟨h1, h2⟩ := hH_close x y hfx hgy
                  rw [abs_le]
                  exact ⟨by linarith [neg_abs_le (H r)], by linarith [le_abs_self (H r)]⟩
                exact mul_le_mul_of_nonneg_left hH_le (mul_nonneg (hf_nn x) (hg_nn y))
        _ = f x * (∫ y : ℝ × ℝ, g y) * (|H r| + ε) := by
            rw [integral_mul_const, integral_const_mul]
    have houter_lo : (H r - ε) * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) ≤
        ∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) := by
      have heq : (H r - ε) * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) =
          ∫ x : ℝ × ℝ, f x * (∫ y : ℝ × ℝ, g y) * (H r - ε) := by
        rw [integral_mul_const, integral_mul_const]; ring
      rw [heq]
      refine integral_mono ((hf_int.mul_const _).mul_const _) houter_int fun x => ?_
      have heq' : f x * (∫ y : ℝ × ℝ, g y) * (H r - ε) = ∫ y : ℝ × ℝ, f x * g y * (H r - ε) := by
        rw [integral_mul_const, integral_const_mul]
      rw [heq']
      exact integral_mono ((hg_int.const_mul (f x)).mul_const _) (hinner_int x) (hpt_lo x)
    have houter_hi : (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, f x * g y * H (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))) ≤
        (H r + ε) * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) := by
      have heq : (H r + ε) * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) =
          ∫ x : ℝ × ℝ, f x * (∫ y : ℝ × ℝ, g y) * (H r + ε) := by
        rw [integral_mul_const, integral_mul_const]; ring
      rw [heq]
      refine integral_mono houter_int ((hf_int.mul_const _).mul_const _) fun x => ?_
      have heq' : f x * (∫ y : ℝ × ℝ, g y) * (H r + ε) = ∫ y : ℝ × ℝ, f x * g y * (H r + ε) := by
        rw [integral_mul_const, integral_const_mul]
      rw [heq']
      exact integral_mono (hinner_int x) ((hg_int.const_mul (f x)).mul_const _) (hpt_hi x)
    have hL : L * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) ≤
        (H r + ε) * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) := by
      linarith [hsm.1, houter_hi]
    have hU : (H r - ε) * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) ≤
        U * ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y)) := by
      linarith [hsm.2, houter_lo]
    exact ⟨by nlinarith, by nlinarith⟩
  constructor
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(hboth ε hε).1]
  · exact le_of_forall_pos_le_add fun ε hε => (hboth ε hε).2

/-- Continuity on `(0, ∞)` of any Källén–Lehmann transform `klTransform ρ` whose measure is
supported on `(0, ∞)` with integrable `besselK0 (s * r)` for all `r > 0`. -/
theorem continuousOn_klTransform (ρ : Measure ℝ)
    (hneg : ρ (Set.Iio (0 : ℝ)) = 0) (hzero : ρ {0} = 0)
    (hint : ∀ r : ℝ, 0 < r → Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ) :
    ContinuousOn (klTransform ρ) (Set.Ioi (0 : ℝ)) := by
  have hae_pos : ∀ᵐ s ∂ρ, 0 < s := by
    rw [ae_iff]
    have hsub : {s : ℝ | ¬ 0 < s} ⊆ Set.Iio (0 : ℝ) ∪ {0} := fun s hs => by
      rcases lt_trichotomy s 0 with h | rfl | h
      · exact Or.inl h
      · exact Or.inr rfl
      · exact absurd h hs
    exact measure_mono_null hsub (measure_union_null hneg hzero)
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := Set.mem_Ioi.mp hr₀
  have hmem : Set.Ioi (r₀ / 2) ∈ 𝓝 r₀ := isOpen_Ioi.mem_nhds (show r₀ / 2 < r₀ by linarith)
  have hcont_at : ContinuousAt (klTransform ρ) r₀ := by
    refine continuousAt_of_dominated
      (bound := fun s => (1 / (2 * Real.pi)) * besselK0 (s * (r₀ / 2))) ?_ ?_
      (hint (r₀ / 2) (half_pos hr₀_pos)) ?_
    · filter_upwards [hmem] with r hr
      exact (hint r (by linarith [Set.mem_Ioi.mp hr])).aestronglyMeasurable
    · filter_upwards [hmem] with r hr
      filter_upwards [hae_pos] with s hs
      have hr_pos : 0 < r := by linarith [Set.mem_Ioi.mp hr]
      have hpos : 0 < (1 / (2 * Real.pi)) * besselK0 (s * r) :=
        mul_pos (by positivity) (besselK0_pos (mul_pos hs hr_pos))
      rw [Real.norm_of_nonneg hpos.le]
      exact mul_le_mul_of_nonneg_left
        (besselK0_anti (mul_pos hs (half_pos hr₀_pos))
          (mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hr).le hs.le)) (by positivity)
    · filter_upwards [hae_pos] with s hs
      have hmul : ContinuousAt (fun r : ℝ => s * r) r₀ := continuousAt_const.mul continuousAt_id
      have hK : ContinuousAt besselK0 (s * r₀) :=
        besselK0_continuousOn.continuousAt (isOpen_Ioi.mem_nhds (mul_pos hs hr₀_pos))
      exact continuousAt_const.mul (hK.comp hmul)
  exact hcont_at.continuousWithinAt

/-- 2D Riemann sum convergence on `ℤ²` for any continuous compactly supported function `f : ℝ × ℝ → ℝ`. -/
theorem tendsto_riemann_sum_2d {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    Tendsto (fun R : ℕ =>
      (R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)))
      atTop (𝓝 (∫ x : ℝ × ℝ, f x)) := by
  have hf_uc : UniformContinuous f := hf_cs.uniformContinuous_of_continuous hf_cont
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_cs
  obtain ⟨M0, hM0⟩ := hf_cs.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set M : ℝ := max M0 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hsupp_box : ∀ p : ℝ × ℝ, f p ≠ 0 → |p.1| ≤ M ∧ |p.2| ≤ M := by
    intro p hp
    have hmem : p ∈ Metric.closedBall (0 : ℝ × ℝ) M0 := hM0 (subset_tsupport f hp)
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
      dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hmem
    exact ⟨by dsimp [M]; linarith [le_max_left M0 1], by dsimp [M]; linarith [le_max_left M0 1]⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set area_bd : ℝ := (2 * M + 4) ^ 2
  have harea_pos : 0 < area_bd := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / (2 * area_bd)) (by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (2 / δ) 1)
  refine ⟨max N0 1, fun R hR => ?_⟩
  have hR_ge1 : 1 ≤ R := le_trans (le_max_right _ _) hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
  have hR_gt : 2 / δ < (R : ℝ) := by
    have h1 : (N0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hR
    linarith [le_max_left (2 / δ) 1]
  have hinv_lt : 1 / (R : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hR_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hR_gt
    linarith
  set K : ℤ := ⌈M * (R : ℝ)⌉ + 1
  have hK_nn : (0 : ℤ) ≤ K := by
    dsimp [K]
    have : (0 : ℤ) ≤ ⌈M * (R : ℝ)⌉ := Int.ceil_nonneg (by positivity)
    omega
  set box1 : Finset ℤ := Finset.Ico (-K) K
  set box : Finset Site := box1 ×ˢ box1
  have hK_real : (K : ℝ) ≤ M * (R : ℝ) + 2 := by
    dsimp [K]; push_cast; linarith [Int.ceil_lt_add_one (M * (R : ℝ))]
  have hK_ge : M * (R : ℝ) + 1 ≤ (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Int.le_ceil (M * (R : ℝ))]
  -- Outside `box`, `f(x/R) = 0`
  have htsum_eq : (∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) =
      ∑ x ∈ box, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) := by
    refine tsum_eq_sum fun x hx => ?_
    by_contra hne
    have hs := hsupp_box _ hne
    dsimp only at hs
    rw [abs_div, abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos, div_le_iff₀ hR_pos] at hs
    apply hx
    simp only [box, box1, Finset.mem_product, Finset.mem_Ico]
    have h1 : -(K : ℝ) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < (K : ℝ) := by
      have := abs_le.mp hs.1; constructor <;> linarith
    have h2 : -(K : ℝ) ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < (K : ℝ) := by
      have := abs_le.mp hs.2; constructor <;> linarith
    exact ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
           ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩
  -- Cell `Q x = [x.1/R, (x.1+1)/R) × [x.2/R, (x.2+1)/R)`
  let cell : Site → Set (ℝ × ℝ) := fun x =>
    Set.Ico ((x.1 : ℝ) / (R : ℝ)) (((x.1 : ℝ) + 1) / (R : ℝ)) ×ˢ
    Set.Ico ((x.2 : ℝ) / (R : ℝ)) (((x.2 : ℝ) + 1) / (R : ℝ))
  have hcell_meas : ∀ x : Site, MeasurableSet (cell x) := fun x =>
    measurableSet_Ico.prod measurableSet_Ico
  have hcell_disj : Set.PairwiseDisjoint (box : Set Site) cell := by
    intro x _ y _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hpx hpy
    apply hne
    have h1 : x.1 = y.1 := by
      have hx1 := hpx.1; have hy1 := hpy.1
      have hlt1 : (x.1 : ℝ) < (y.1 : ℝ) + 1 := by
        have : (x.1 : ℝ) / (R : ℝ) < ((y.1 : ℝ) + 1) / (R : ℝ) := lt_of_le_of_lt hx1.1 hy1.2
        rwa [div_lt_div_iff_of_pos_right hR_pos] at this
      have hlt2 : (y.1 : ℝ) < (x.1 : ℝ) + 1 := by
        have : (y.1 : ℝ) / (R : ℝ) < ((x.1 : ℝ) + 1) / (R : ℝ) := lt_of_le_of_lt hy1.1 hx1.2
        rwa [div_lt_div_iff_of_pos_right hR_pos] at this
      have ha : x.1 < y.1 + 1 := by exact_mod_cast hlt1
      have hb : y.1 < x.1 + 1 := by exact_mod_cast hlt2
      omega
    have h2 : x.2 = y.2 := by
      have hx2 := hpx.2; have hy2 := hpy.2
      have hlt1 : (x.2 : ℝ) < (y.2 : ℝ) + 1 := by
        have : (x.2 : ℝ) / (R : ℝ) < ((y.2 : ℝ) + 1) / (R : ℝ) := lt_of_le_of_lt hx2.1 hy2.2
        rwa [div_lt_div_iff_of_pos_right hR_pos] at this
      have hlt2 : (y.2 : ℝ) < (x.2 : ℝ) + 1 := by
        have : (y.2 : ℝ) / (R : ℝ) < ((x.2 : ℝ) + 1) / (R : ℝ) := lt_of_le_of_lt hy2.1 hx2.2
        rwa [div_lt_div_iff_of_pos_right hR_pos] at this
      have ha : x.2 < y.2 + 1 := by exact_mod_cast hlt1
      have hb : y.2 < x.2 + 1 := by exact_mod_cast hlt2
      omega
    exact Prod.ext h1 h2
  have hcell_vol : ∀ x : Site, (volume (cell x)).toReal = (R : ℝ) ^ (-2 : ℝ) := by
    intro x
    dsimp [cell]
    have hsub : ∀ z : ℤ, ((z : ℝ) + 1) / (R : ℝ) - (z : ℝ) / (R : ℝ) = (R : ℝ)⁻¹ := fun z => by
      field_simp [hR_pos.ne']; ring
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      hsub, hsub, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← sq,
      Real.rpow_neg hR_pos.le, Real.rpow_two, inv_pow]
  have hunion_eq : (⋃ x ∈ box, cell x) =
      Set.Ico (-(K : ℝ) / (R : ℝ)) ((K : ℝ) / (R : ℝ)) ×ˢ
      Set.Ico (-(K : ℝ) / (R : ℝ)) ((K : ℝ) / (R : ℝ)) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ico, cell, box, box1, Finset.mem_product,
      Finset.mem_Ico]
    constructor
    · rintro ⟨x, ⟨⟨hx1l, hx1h⟩, ⟨hx2l, hx2h⟩⟩, ⟨hp1l, hp1h⟩, ⟨hp2l, hp2h⟩⟩
      have h1l : -(K : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx1l
      have h1h : (x.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (show x.1 + 1 ≤ K by omega)
      have h2l : -(K : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hx2l
      have h2h : (x.2 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (show x.2 + 1 ≤ K by omega)
      exact ⟨⟨le_trans (div_le_div_of_nonneg_right h1l hR_pos.le) hp1l,
              lt_of_lt_of_le hp1h (div_le_div_of_nonneg_right h1h hR_pos.le)⟩,
             ⟨le_trans (div_le_div_of_nonneg_right h2l hR_pos.le) hp2l,
              lt_of_lt_of_le hp2h (div_le_div_of_nonneg_right h2h hR_pos.le)⟩⟩
    · rintro ⟨⟨hp1l, hp1h⟩, ⟨hp2l, hp2h⟩⟩
      refine ⟨(⌊p.1 * (R : ℝ)⌋, ⌊p.2 * (R : ℝ)⌋), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact Int.le_floor.mpr (by push_cast; exact (div_le_iff₀ hR_pos).mp hp1l)
      · exact Int.floor_lt.mpr ((lt_div_iff₀ hR_pos).mp hp1h)
      · exact Int.le_floor.mpr (by push_cast; exact (div_le_iff₀ hR_pos).mp hp2l)
      · exact Int.floor_lt.mpr ((lt_div_iff₀ hR_pos).mp hp2h)
      · exact (div_le_iff₀ hR_pos).mpr (Int.floor_le (p.1 * (R : ℝ)))
      · exact (lt_div_iff₀ hR_pos).mpr (Int.lt_floor_add_one (p.1 * (R : ℝ)))
      · exact (div_le_iff₀ hR_pos).mpr (Int.floor_le (p.2 * (R : ℝ)))
      · exact (lt_div_iff₀ hR_pos).mpr (Int.lt_floor_add_one (p.2 * (R : ℝ)))
  have hint_eq_union : (∫ p : ℝ × ℝ, f p) = ∫ p in ⋃ x ∈ box, cell x, f p := by
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (s := ⋃ x ∈ box, cell x) (t := Set.univ) (f := f)
      MeasurableSet.univ.nullMeasurableSet
      (Set.subset_univ _) (ae_of_all _ fun p hp => by
        by_contra hne
        have hs := hsupp_box p hne
        apply hp.2
        rw [hunion_eq]
        have h1 : -(K : ℝ) / (R : ℝ) ≤ p.1 ∧ p.1 < (K : ℝ) / (R : ℝ) := by
          have := abs_le.mp hs.1
          rw [div_le_iff₀ hR_pos, lt_div_iff₀ hR_pos]; constructor <;> nlinarith
        have h2 : -(K : ℝ) / (R : ℝ) ≤ p.2 ∧ p.2 < (K : ℝ) / (R : ℝ) := by
          have := abs_le.mp hs.2
          rw [div_le_iff₀ hR_pos, lt_div_iff₀ hR_pos]; constructor <;> nlinarith
        exact ⟨h1, h2⟩)
  have hint_split : (∫ p : ℝ × ℝ, f p) = ∑ x ∈ box, ∫ p in cell x, f p := by
    rw [hint_eq_union, integral_biUnion_finset box (fun x _ => hcell_meas x) hcell_disj
      (fun x _ => hf_int.integrableOn)]
  have hsum_as_int :
      (R : ℝ) ^ (-2 : ℝ) * ∑ x ∈ box, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) =
      ∑ x ∈ box, ∫ _p in cell x, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hcell_vol x]
  rw [Real.dist_eq, htsum_eq, hsum_as_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell_err : ∀ x ∈ box,
      |(∫ _p in cell x, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) - ∫ p in cell x, f p| ≤
        (ε / (2 * area_bd)) * (R : ℝ) ^ (-2 : ℝ) := by
    intro x _
    have hc_fin : volume (cell x) < ⊤ := by
      dsimp [cell]
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top
    rw [← integral_sub (integrableOn_const (hs := hc_fin.ne)) hf_int.integrableOn]
    calc |∫ p in cell x, (f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) - f p)|
        ≤ ∫ p in cell x, |f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) - f p| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _p in cell x, (ε / (2 * area_bd)) := by
          refine setIntegral_mono_on ((integrableOn_const (hs := hc_fin.ne)).sub hf_int.integrableOn).abs
            (integrableOn_const (hs := hc_fin.ne)) (hcell_meas x) fun p hp => ?_
          have hdp : dist ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) p < δ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
            have h1 : |((x.1 : ℝ) / (R : ℝ)) - p.1| < 1 / (R : ℝ) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
              have := hp.1.2
              have : ((x.1 : ℝ) + 1) / (R : ℝ) - (x.1 : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by
                field_simp [hR_pos.ne']; ring
              linarith
            have h2 : |((x.2 : ℝ) / (R : ℝ)) - p.2| < 1 / (R : ℝ) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
              have := hp.2.2
              have : ((x.2 : ℝ) + 1) / (R : ℝ) - (x.2 : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by
                field_simp [hR_pos.ne']; ring
              linarith
            exact ⟨by linarith, by linarith⟩
          exact (by simpa [Real.dist_eq] using hδ hdp : |f _ - f p| < ε / (2 * area_bd)).le
      _ = (ε / (2 * area_bd)) * (R : ℝ) ^ (-2 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hcell_vol x, mul_comm]
  have hcard_box : (box.card : ℝ) * (R : ℝ) ^ (-2 : ℝ) ≤ area_bd := by
    have hcard1 : (box1.card : ℝ) = 2 * (K : ℝ) := by
      dsimp [box1]; rw [Int.card_Ico]
      have h1 : ((K - -K).toNat : ℤ) = K - -K := Int.toNat_of_nonneg (by omega)
      have h2 : ((K - -K).toNat : ℝ) = ((K - -K : ℤ) : ℝ) := by exact_mod_cast h1
      rw [h2]; push_cast; ring
    have hcard2 : (box.card : ℝ) = (2 * (K : ℝ)) ^ 2 := by
      dsimp [box]; rw [Finset.card_product, Nat.cast_mul, hcard1, sq]
    rw [hcard2, Real.rpow_neg hR_pos.le, Real.rpow_two, ← div_eq_mul_inv, ← div_pow]
    have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    have hle : 2 * (K : ℝ) / (R : ℝ) ≤ 2 * M + 4 := by
      rw [div_le_iff₀ hR_pos]; nlinarith
    have hnn : 0 ≤ 2 * (K : ℝ) / (R : ℝ) := by
      have : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_nn
      positivity
    dsimp [area_bd]
    nlinarith
  calc |∑ x ∈ box, ((∫ _p in cell x, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) - ∫ p in cell x, f p)|
      ≤ ∑ x ∈ box, |(∫ _p in cell x, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) - ∫ p in cell x, f p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ box, ((ε / (2 * area_bd)) * (R : ℝ) ^ (-2 : ℝ)) := Finset.sum_le_sum hcell_err
    _ = (ε / (2 * area_bd)) * ((box.card : ℝ) * (R : ℝ) ^ (-2 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (ε / (2 * area_bd)) * area_bd :=
        mul_le_mul_of_nonneg_left hcard_box (by positivity)
    _ = ε / 2 := by field_simp [harea_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Part 3. A positive-time test with positive spectral weight -/

/-- Concrete smooth nonnegative compactly supported test function `f(t, y) = b₁(t) b₂(y)`
supported strictly at positive times `t ∈ [1, 2]` and `y ∈ [-1, 1]`. -/
def posTimeBump1 : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
def posTimeBump2 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def posTimeTest : ℝ × ℝ → ℝ := fun q => (posTimeBump1 q.1 : ℝ) * (posTimeBump2 q.2 : ℝ)

lemma posTimeTest_smooth : ContDiff ℝ ∞ posTimeTest :=
  (posTimeBump1.contDiff.comp contDiff_fst).mul (posTimeBump2.contDiff.comp contDiff_snd)

lemma posTimeTest_nonneg (q : ℝ × ℝ) : 0 ≤ posTimeTest q :=
  mul_nonneg (posTimeBump1.nonneg' q.1) (posTimeBump2.nonneg' q.2)

lemma posTimeTest_support_pos : ∀ q : ℝ × ℝ, posTimeTest q ≠ 0 → 0 < q.1 := by
  intro q hq
  have h1 : (posTimeBump1 q.1 : ℝ) ≠ 0 := left_ne_zero_of_mul hq
  have hm : q.1 ∈ Function.support (posTimeBump1 : ℝ → ℝ) := h1
  rw [posTimeBump1.support_eq] at hm
  have hd : |q.1 - 3 / 2| < 1 / 2 := by simpa [Real.dist_eq, posTimeBump1] using Metric.mem_ball.mp hm
  linarith [(abs_lt.mp hd).1]

lemma posTimeTest_hasCompactSupport : HasCompactSupport posTimeTest := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1)) ?_
  intro q hq
  have h1 : q.1 ∈ Function.support (posTimeBump1 : ℝ → ℝ) := left_ne_zero_of_mul hq
  have h2 : q.2 ∈ Function.support (posTimeBump2 : ℝ → ℝ) := right_ne_zero_of_mul hq
  rw [posTimeBump1.support_eq] at h1
  rw [posTimeBump2.support_eq] at h2
  have hd1 : |q.1 - 3 / 2| < 1 / 2 := by simpa [Real.dist_eq, posTimeBump1] using Metric.mem_ball.mp h1
  have hd2 : |q.2| < 1 := by simpa [Real.dist_eq, posTimeBump2] using Metric.mem_ball.mp h2
  exact ⟨⟨by linarith [(abs_lt.mp hd1).1], by linarith [(abs_lt.mp hd1).2]⟩,
         ⟨by linarith [(abs_lt.mp hd2).1], by linarith [(abs_lt.mp hd2).2]⟩⟩

/-- Strict positivity `klWeight posTimeTest s > 0` for every `s > 0` (Proof of Thm 1.1(i), eq. (3.1)). -/
theorem klWeight_posTimeTest_pos {s : ℝ} (hs : 0 < s) : 0 < klWeight posTimeTest s := by
  -- Factor the 2D integral as `A(p) * B(p)` where `A(p) = ∫ b₁(t) e^{-t ω_s(p)} dt` and `B(p) = ∫ b₂(y) e^{i p y} dy`
  let A : ℝ → ℝ := fun p => ∫ t : ℝ, (posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s p)
  let B : ℝ → ℂ := fun p => ∫ y : ℝ, ((posTimeBump2 y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))
  have hb1_int : Integrable (posTimeBump1 : ℝ → ℝ) volume :=
    posTimeBump1.continuous.integrable_of_hasCompactSupport posTimeBump1.hasCompactSupport
  have hb2_int : Integrable (posTimeBump2 : ℝ → ℝ) volume :=
    posTimeBump2.continuous.integrable_of_hasCompactSupport posTimeBump2.hasCompactSupport
  have hfactor : ∀ p : ℝ,
      (∫ q : ℝ × ℝ, (posTimeTest q : ℂ) *
        Complex.exp (-(q.1 : ℂ) * (omegaDisp s p : ℂ) + Complex.I * (p : ℂ) * (q.2 : ℂ))) =
      ((A p : ℝ) : ℂ) * B p := by
    intro p
    have hsplit : ∀ q : ℝ × ℝ,
        (posTimeTest q : ℂ) *
          Complex.exp (-(q.1 : ℂ) * (omegaDisp s p : ℂ) + Complex.I * (p : ℂ) * (q.2 : ℂ)) =
        (((posTimeBump1 q.1 : ℝ) * Real.exp (-q.1 * omegaDisp s p) : ℝ) : ℂ) *
          (((posTimeBump2 q.2 : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (q.2 : ℂ))) := by
      intro q
      dsimp [posTimeTest]
      rw [Complex.exp_add]
      push_cast
      ring
    simp_rw [hsplit]
    have hpm := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun t : ℝ => (((posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s p) : ℝ) : ℂ))
      (fun y : ℝ => ((posTimeBump2 y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)))
    have hA_cast : (∫ t : ℝ, (((posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s p) : ℝ) : ℂ)) =
        ((A p : ℝ) : ℂ) := integral_ofReal
    rw [Measure.volume_eq_prod, hpm, hA_cast]
  -- `B(p)` satisfies integration by parts `|p| * ‖B p‖ ≤ ∫ |deriv b₂|`
  have hB_decay : ∃ M : ℝ, 0 < M ∧ ∀ p : ℝ, ‖B p‖ ≤ M / (1 + |p|) := by
    have hb2_deriv_cont : Continuous (deriv (posTimeBump2 : ℝ → ℝ)) :=
      (posTimeBump2.contDiff (n := 1)).continuous_deriv (by norm_num)
    have hb2_deriv_cs : HasCompactSupport (deriv (posTimeBump2 : ℝ → ℝ)) :=
      posTimeBump2.hasCompactSupport.deriv
    have hb2_deriv_int : Integrable (deriv (posTimeBump2 : ℝ → ℝ)) volume :=
      hb2_deriv_cont.integrable_of_hasCompactSupport hb2_deriv_cs
    set M0 : ℝ := (∫ y : ℝ, (posTimeBump2 y : ℝ)) + (∫ y : ℝ, |deriv (posTimeBump2 : ℝ → ℝ) y|) + 1
    have hM0_pos : 0 < M0 := by
      have h1 : 0 ≤ ∫ y : ℝ, (posTimeBump2 y : ℝ) := integral_nonneg fun y => posTimeBump2.nonneg' y
      have h2 : 0 ≤ ∫ y : ℝ, |deriv (posTimeBump2 : ℝ → ℝ) y| := integral_nonneg fun y => abs_nonneg _
      dsimp [M0]; linarith
    refine ⟨M0, hM0_pos, fun p => ?_⟩
    have hB_le0 : ‖B p‖ ≤ ∫ y : ℝ, (posTimeBump2 y : ℝ) := by
      calc ‖B p‖
          ≤ ∫ y : ℝ, ‖((posTimeBump2 y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y : ℝ, (posTimeBump2 y : ℝ) := by
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (posTimeBump2.nonneg' y),
              Complex.norm_exp]
            simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]
    have hB_le1 : |p| * ‖B p‖ ≤ ∫ y : ℝ, |deriv (posTimeBump2 : ℝ → ℝ) y| := by
      by_cases hp : p = 0
      · subst hp; simp; exact integral_nonneg fun y => abs_nonneg _
      · -- Integration by parts on `[-2, 2]` where `b₂(-2) = b₂(2) = 0`
        have hIb2 : ∀ f : ℝ → ℂ, (∀ y, y ∉ Set.Icc (-2 : ℝ) 2 → f y = 0) →
            ∫ y : ℝ, f y = ∫ y in (-2 : ℝ)..2, f y := by
          intro f hf
          rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
            ← integral_Icc_eq_integral_Ioc]
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hf y hy
        have hsupp2 : ∀ y : ℝ, y ∉ Set.Icc (-2 : ℝ) 2 → (posTimeBump2 y : ℝ) = 0 := by
          intro y hy
          by_contra hne
          have hm : y ∈ Function.support (posTimeBump2 : ℝ → ℝ) := hne
          rw [posTimeBump2.support_eq] at hm
          have hd : |y| < 1 := by simpa [Real.dist_eq, posTimeBump2] using Metric.mem_ball.mp hm
          exact hy ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
        have hsupp2_deriv : ∀ y : ℝ, y ∉ Set.Icc (-2 : ℝ) 2 → deriv (posTimeBump2 : ℝ → ℝ) y = 0 := by
          intro y hy
          by_contra hne
          have hm : y ∈ tsupport (deriv (posTimeBump2 : ℝ → ℝ)) := subset_tsupport _ hne
          have hsub := tsupport_deriv_subset (f := (posTimeBump2 : ℝ → ℝ)) hm
          rw [posTimeBump2.tsupport_eq] at hsub
          have hd : |y| ≤ 1 := by simpa [Real.dist_eq, posTimeBump2] using Metric.mem_closedBall.mp hsub
          exact hy ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
        have hibp : Complex.I * (p : ℂ) * B p =
            -(∫ y : ℝ, ((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) := by
          have hF : ∀ y : ℝ, HasDerivAt
              (fun x : ℝ => ((posTimeBump2 x : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (x : ℂ)))
              (((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)) +
               ((posTimeBump2 y : ℝ) : ℂ) * (Complex.I * (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)))) y := by
            intro y
            have h1 : HasDerivAt (fun x : ℝ => ((posTimeBump2 x : ℝ) : ℂ))
                ((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) y :=
              ((posTimeBump2.contDiff (n := 1)).differentiable (by norm_num) y).hasDerivAt.ofReal_comp
            have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (p : ℂ) * (x : ℂ)))
                (Complex.I * (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) y := by
              have ha : HasDerivAt (fun x : ℝ => Complex.I * (p : ℂ) * (x : ℂ)) (Complex.I * (p : ℂ)) y := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (p : ℂ))
              simpa [mul_comm] using ha.cexp
            exact h1.mul h2
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-2 : ℝ)) (b := 2)
            (fun y _ => hF y)
            ((Continuous.add
              ((Complex.continuous_ofReal.comp hb2_deriv_cont).mul (by fun_prop))
              ((Complex.continuous_ofReal.comp posTimeBump2.continuous).mul (by fun_prop))).intervalIntegrable _ _)
          have hzero_end : ((posTimeBump2 (2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * ((2 : ℝ) : ℂ)) -
              ((posTimeBump2 (-2 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * ((-2 : ℝ) : ℂ)) = 0 := by
            have h2 : (posTimeBump2 (2 : ℝ) : ℝ) = 0 := by
              by_contra hne; have hm : (2 : ℝ) ∈ Function.support (posTimeBump2 : ℝ → ℝ) := hne
              rw [posTimeBump2.support_eq] at hm
              have : |(2 : ℝ)| < 1 := by simpa [Real.dist_eq, posTimeBump2] using Metric.mem_ball.mp hm
              norm_num at this
            have hm2 : (posTimeBump2 (-2 : ℝ) : ℝ) = 0 := by
              by_contra hne; have hm : (-2 : ℝ) ∈ Function.support (posTimeBump2 : ℝ → ℝ) := hne
              rw [posTimeBump2.support_eq] at hm
              have : |(-2 : ℝ)| < 1 := by simpa [Real.dist_eq, posTimeBump2] using Metric.mem_ball.mp hm
              norm_num at this
            simp [h2, hm2]
          rw [hzero_end] at hftc
          have hc1 : Continuous (fun y : ℝ => ((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) :=
            (Complex.continuous_ofReal.comp hb2_deriv_cont).mul (by fun_prop)
          have hc2 : Continuous (fun y : ℝ => ((posTimeBump2 y : ℝ) : ℂ) *
              (Complex.I * (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)))) :=
            (Complex.continuous_ofReal.comp posTimeBump2.continuous).mul (by fun_prop)
          rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-2) 2) (hc2.intervalIntegrable (-2) 2)] at hftc
          have h1eq : (∫ y in (-2 : ℝ)..2, ((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) *
                Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) =
              ∫ y : ℝ, ((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) *
                Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)) :=
            (hIb2 _ fun y hy => by simp [hsupp2_deriv y hy]).symm
          have h2eq : (∫ y in (-2 : ℝ)..2, ((posTimeBump2 y : ℝ) : ℂ) *
                (Complex.I * (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)))) =
              Complex.I * (p : ℂ) * B p := by
            have hpull : (fun y : ℝ => ((posTimeBump2 y : ℝ) : ℂ) *
                (Complex.I * (p : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ)))) =
                fun y : ℝ => (Complex.I * (p : ℂ)) * (((posTimeBump2 y : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))) := by ext y; ring
            rw [hpull, intervalIntegral.integral_const_mul,
              ← hIb2 _ fun y hy => by simp [hsupp2 y hy]]
          rw [h1eq, h2eq] at hftc
          exact eq_neg_of_add_eq_zero_right hftc
        have hnorm_lhs : ‖Complex.I * (p : ℂ) * B p‖ = |p| * ‖B p‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [← hnorm_lhs, hibp, norm_neg]
        calc ‖∫ y : ℝ, ((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))‖
            ≤ ∫ y : ℝ, ‖((deriv (posTimeBump2 : ℝ → ℝ) y : ℝ) : ℂ) * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ y : ℝ, |deriv (posTimeBump2 : ℝ → ℝ) y| := by
              refine integral_congr_ae (ae_of_all _ fun y => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
              simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
                Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one]
    rw [le_div_iff₀ (by positivity : 0 < 1 + |p|)]
    dsimp [M0]
    linarith
  obtain ⟨MB, hMB_pos, hB_bd⟩ := hB_decay
  -- `A(p)` is nonnegative, bounded by `∫ b₁`, and `A(0) > 0`; `B(0) > 0`
  have hA_le : ∀ p : ℝ, 0 ≤ A p ∧ A p ≤ ∫ t : ℝ, (posTimeBump1 t : ℝ) := by
    intro p
    refine ⟨integral_nonneg fun t => mul_nonneg (posTimeBump1.nonneg' t) (Real.exp_pos _).le, ?_⟩
    refine integral_mono ?_ hb1_int fun t => ?_
    · refine hb1_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun t => ?_)
      by_cases ht : (posTimeBump1 t : ℝ) = 0
      · simp [ht]
      · have ht_pos : 0 < t := by
          have hm : t ∈ Function.support (posTimeBump1 : ℝ → ℝ) := ht
          rw [posTimeBump1.support_eq] at hm
          have hd : |t - 3 / 2| < 1 / 2 := by simpa [Real.dist_eq, posTimeBump1] using Metric.mem_ball.mp hm
          linarith [(abs_lt.mp hd).1]
        have hom_nn : 0 ≤ omegaDisp s p := Real.sqrt_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg (posTimeBump1.nonneg' t) (Real.exp_pos _).le)]
        calc (posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s p)
            ≤ (posTimeBump1 t : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (posTimeBump1.nonneg' t)
          _ = (posTimeBump1 t : ℝ) := mul_one _
    · by_cases ht : (posTimeBump1 t : ℝ) = 0
      · simp [ht]
      · have ht_pos : 0 < t := by
          have hm : t ∈ Function.support (posTimeBump1 : ℝ → ℝ) := ht
          rw [posTimeBump1.support_eq] at hm
          have hd : |t - 3 / 2| < 1 / 2 := by simpa [Real.dist_eq, posTimeBump1] using Metric.mem_ball.mp hm
          linarith [(abs_lt.mp hd).1]
        have hom_nn : 0 ≤ omegaDisp s p := Real.sqrt_nonneg _
        calc (posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s p)
            ≤ (posTimeBump1 t : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) (posTimeBump1.nonneg' t)
          _ = (posTimeBump1 t : ℝ) := mul_one _
  have hA0_pos : 0 < A 0 := by
    have hsub : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Metric.closedBall (3 / 2 : ℝ) posTimeBump1.rIn := by
      intro t ht; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [posTimeBump1]; constructor <;> linarith [ht.1, ht.2]
    have h1 : ∫ _t in Set.Icc (5 / 4 : ℝ) (7 / 4), Real.exp (-2 * omegaDisp s 0) ≤
        ∫ t in Set.Icc (5 / 4 : ℝ) (7 / 4), (posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s 0) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc) measurableSet_Icc fun t ht => ?_
      rw [posTimeBump1.one_of_mem_closedBall (hsub ht), one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (Real.sqrt_nonneg _))
    have h2 : ∫ t in Set.Icc (5 / 4 : ℝ) (7 / 4), (posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s 0) ≤ A 0 := by
      refine setIntegral_le_integral ?_ (ae_of_all _ fun t => mul_nonneg (posTimeBump1.nonneg' t) (Real.exp_pos _).le)
      exact ((posTimeBump1.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        (posTimeBump1.hasCompactSupport.mul_right))
    have h3 : (∫ _t in Set.Icc (5 / 4 : ℝ) (7 / 4), Real.exp (-2 * omegaDisp s 0)) =
        (1 / 2 : ℝ) * Real.exp (-2 * omegaDisp s 0) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      ring
    have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-2 * omegaDisp s 0) := by positivity
    linarith
  have hB0_pos : 0 < ‖B 0‖ := by
    have hB0_eq : B 0 = ((∫ y : ℝ, (posTimeBump2 y : ℝ) : ℝ) : ℂ) := by
      dsimp [B]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      exact integral_ofReal
    rw [hB0_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun y => posTimeBump2.nonneg' y)]
    have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Metric.closedBall (0 : ℝ) posTimeBump2.rIn := by
      intro y hy; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; dsimp [posTimeBump2]
      exact ⟨by linarith [hy.1], hy.2⟩
    have h1 : ∫ _y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) ≤ ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (posTimeBump2 y : ℝ) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hb2_int.integrableOn measurableSet_Icc fun y hy => by rw [posTimeBump2.one_of_mem_closedBall (hsub hy)]
    have h2 : ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (posTimeBump2 y : ℝ) ≤ ∫ y : ℝ, (posTimeBump2 y : ℝ) :=
      setIntegral_le_integral hb2_int (ae_of_all _ fun y => posTimeBump2.nonneg' y)
    have h3 : ∫ _y in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  -- Continuity and integrability of the `p`-integrand `g(p)`
  let g : ℝ → ℝ := fun p =>
    (1 / (4 * Real.pi * omegaDisp s p)) * (A p ^ 2 * ‖B p‖ ^ 2)
  have hkl_eq : klWeight posTimeTest s = ∫ p : ℝ, g p := by
    unfold klWeight
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [g]
    rw [hfactor p, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA_le p).1, mul_pow]
  have hA_cont : Continuous A := by
    refine continuous_of_dominated (bound := fun t => (posTimeBump1 t : ℝ))
      (fun p => (by fun_prop : Continuous _).aestronglyMeasurable) (fun p => ae_of_all _ fun t => ?_) hb1_int
      (ae_of_all _ fun t => by unfold omegaDisp; fun_prop)
    by_cases ht : (posTimeBump1 t : ℝ) = 0
    · simp [ht]
    · have ht_pos : 0 < t := by
        have hm : t ∈ Function.support (posTimeBump1 : ℝ → ℝ) := ht
        rw [posTimeBump1.support_eq] at hm
        have hd : |t - 3 / 2| < 1 / 2 := by simpa [Real.dist_eq, posTimeBump1] using Metric.mem_ball.mp hm
        linarith [(abs_lt.mp hd).1]
      rw [Real.norm_of_nonneg (mul_nonneg (posTimeBump1.nonneg' t) (Real.exp_pos _).le)]
      calc (posTimeBump1 t : ℝ) * Real.exp (-t * omegaDisp s p)
          ≤ (posTimeBump1 t : ℝ) * 1 := mul_le_mul_of_nonneg_left
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)))
              (posTimeBump1.nonneg' t)
        _ = (posTimeBump1 t : ℝ) := mul_one _
  have hB_cont : Continuous B := by
    refine continuous_of_dominated (bound := fun y => (posTimeBump2 y : ℝ))
      (fun p => (by fun_prop : Continuous _).aestronglyMeasurable) (fun p => ae_of_all _ fun y => ?_) hb2_int
      (ae_of_all _ fun y => by fun_prop)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (posTimeBump2.nonneg' y), Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one, le_rfl]
  have hg_cont : Continuous g := by
    have hden_ne : ∀ p : ℝ, 4 * Real.pi * omegaDisp s p ≠ 0 := fun p => by
      have : 0 < omegaDisp s p := Real.sqrt_pos.mpr (by positivity)
      positivity
    exact (continuous_const.div (continuous_const.mul (by unfold omegaDisp; fun_prop)) hden_ne).mul
      ((hA_cont.pow 2).mul (hB_cont.norm.pow 2))
  have hg_nn : ∀ p : ℝ, 0 ≤ g p := fun p => by
    have : 0 < omegaDisp s p := Real.sqrt_pos.mpr (by positivity)
    dsimp [g]; positivity
  have hg_int : Integrable g volume := by
    set MA : ℝ := ∫ t : ℝ, (posTimeBump1 t : ℝ)
    have hMA_nn : 0 ≤ MA := integral_nonneg fun t => posTimeBump1.nonneg' t
    set Cg : ℝ := (1 / (4 * Real.pi * s)) * MA ^ 2 * (2 * MB ^ 2)
    refine (integrable_inv_one_add_sq.const_mul Cg).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (hg_nn p)]
    have hom_ge : s ≤ omegaDisp s p := by
      unfold omegaDisp; calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs.le).symm
        _ ≤ Real.sqrt (s ^ 2 + p ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h1 : 1 / (4 * Real.pi * omegaDisp s p) ≤ 1 / (4 * Real.pi * s) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h2 : A p ^ 2 ≤ MA ^ 2 := pow_le_pow_left₀ (hA_le p).1 (hA_le p).2 2
    have h3 : ‖B p‖ ^ 2 ≤ 2 * MB ^ 2 * (1 + p ^ 2)⁻¹ := by
      have hb := hB_bd p
      have hsq : ‖B p‖ ^ 2 ≤ MB ^ 2 / (1 + |p|) ^ 2 := by
        simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hden : 1 + p ^ 2 ≤ 2 * (1 + |p|) ^ 2 := by
        have : p ^ 2 = |p| ^ 2 := (sq_abs p).symm
        nlinarith [abs_nonneg p]
      have hinv : ((1 + |p|) ^ 2)⁻¹ ≤ 2 * (1 + p ^ 2)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : 2 * (1 + p ^ 2)⁻¹ * (1 + |p|) ^ 2 = 2 * (1 + |p|) ^ 2 / (1 + p ^ 2) := by ring
        rw [this, one_le_div (by positivity)]
        exact hden
      calc ‖B p‖ ^ 2 ≤ MB ^ 2 * ((1 + |p|) ^ 2)⁻¹ := by rw [← div_eq_mul_inv]; exact hsq
        _ ≤ MB ^ 2 * (2 * (1 + p ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv (sq_nonneg MB)
        _ = 2 * MB ^ 2 * (1 + p ^ 2)⁻¹ := by ring
    dsimp [g, Cg]
    calc (1 / (4 * Real.pi * omegaDisp s p)) * (A p ^ 2 * ‖B p‖ ^ 2)
        ≤ (1 / (4 * Real.pi * s)) * (MA ^ 2 * (2 * MB ^ 2 * (1 + p ^ 2)⁻¹)) :=
          mul_le_mul h1 (mul_le_mul h2 h3 (sq_nonneg _) (sq_nonneg MA)) (by positivity) (by positivity)
      _ = (1 / (4 * Real.pi * s)) * MA ^ 2 * (2 * MB ^ 2) * (1 + p ^ 2)⁻¹ := by ring
  have hg0_pos : 0 < g 0 := by
    have : 0 < omegaDisp s 0 := Real.sqrt_pos.mpr (by positivity)
    dsimp [g]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 / 2) (half_pos hg0_pos)
  have hge_on : ∀ p ∈ Set.Icc (-(δ / 2)) (δ / 2), g 0 / 2 ≤ g p := by
    intro p hp
    have hd : dist p 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hp.1, hp.2]
    have habs := hδ hd
    rw [Real.dist_eq, abs_lt] at habs
    linarith
  have hlow : (δ) * (g 0 / 2) ≤ ∫ p : ℝ, g p := by
    have h1 : ∫ _p in Set.Icc (-(δ / 2)) (δ / 2), (g 0 / 2) ≤ ∫ p in Set.Icc (-(δ / 2)) (δ / 2), g p :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg_int.integrableOn
        measurableSet_Icc hge_on
    have h2 : ∫ p in Set.Icc (-(δ / 2)) (δ / 2), g p ≤ ∫ p : ℝ, g p :=
      setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
    have h3 : ∫ _p in Set.Icc (-(δ / 2)) (δ / 2), (g 0 / 2) = δ * (g 0 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  rw [hkl_eq]
  have : 0 < δ * (g 0 / 2) := by positivity
  linarith

/-! ### Part 4: Dual Coupling Bound `β*(R) ≤ β_c - 1/(2R)` and `aLat_decay` -/

private lemma sinh_two_betaDual (R : ℕ) :
    Real.sinh (2 * betaDual R) = (Real.sinh (2 * betaScale R))⁻¹ := by
  unfold betaDual
  set y : ℝ := (Real.sinh (2 * betaScale R))⁻¹
  have hsq : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hpos : 0 < y + Real.sqrt (y ^ 2 + 1) := by
    have h1 : |y| < Real.sqrt (y ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    linarith [neg_abs_le y]
  have h2 : 2 * ((1 / 2 : ℝ) * Real.log (y + Real.sqrt (y ^ 2 + 1))) =
      Real.log (y + Real.sqrt (y ^ 2 + 1)) := by ring
  rw [h2, Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hinv : (y + Real.sqrt (y ^ 2 + 1))⁻¹ = Real.sqrt (y ^ 2 + 1) - y := by
    have hprod : (y + Real.sqrt (y ^ 2 + 1)) * (Real.sqrt (y ^ 2 + 1) - y) = 1 := by nlinarith
    exact inv_eq_of_mul_eq_one_right hprod
  rw [hinv]; ring

lemma sinh_two_betaC : Real.sinh (2 * betaC) = 1 := by
  unfold betaC
  have h1 : 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = Real.log (1 + Real.sqrt 2) := by ring
  rw [h1, Real.sinh_eq]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    rw [inv_eq_iff_eq_inv]
    have hprod : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact (inv_eq_of_mul_eq_one_right hprod).symm
  rw [hinv]; ring

lemma cosh_two_betaC : Real.cosh (2 * betaC) = Real.sqrt 2 := by
  have h1 := Real.cosh_sq_sub_sinh_sq (2 * betaC)
  rw [sinh_two_betaC, one_pow] at h1
  have hsq : Real.cosh (2 * betaC) ^ 2 = 2 := by linarith
  have hpos : 0 ≤ Real.cosh (2 * betaC) := (Real.cosh_pos _).le
  rw [← Real.sqrt_sq hpos, hsq]

/-- For all sufficiently large `R`, the Kramers–Wannier dual
coupling `β*(R)` satisfies `β*(R) ≤ β_c - 1 / (2 R)`. -/
theorem betaDual_le_sub_half :
    ∀ᶠ R : ℕ in atTop, betaDual R ≤ betaC - 1 / (2 * (R : ℝ)) := by
  -- For `R ≥ 10` (so `t = 1/R ≤ 1/10`), `sinh(2 β_c - t) * sinh(2 β_c + 2t) > 1`!
  filter_upwards [eventually_ge_atTop (10 : ℕ)] with R hR
  set t : ℝ := 1 / (R : ℝ)
  have hR_ge : (10 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 1 / 10 := by dsimp [t]; rw [div_le_iff₀ (by positivity)]; linarith
  have hsinh_pos : 0 < Real.sinh (2 * betaScale R) := by
    have hpos : 0 < 2 * betaScale R := by
      unfold betaScale betaC
      have hlog : 0 < Real.log (1 + Real.sqrt 2) :=
        Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
      positivity
    rw [← Real.sinh_zero]
    exact Real.sinh_strictMono hpos
  -- Show `sinh(2 β_c - t) * sinh(2 β_c + 2t) ≥ 1`
  have hprod_ge1 : 1 ≤ Real.sinh (2 * (betaC - 1 / (2 * (R : ℝ)))) * Real.sinh (2 * betaScale R) := by
    have harg1 : 2 * (betaC - 1 / (2 * (R : ℝ))) = 2 * betaC - t := by dsimp [t]; ring
    have harg2 : 2 * betaScale R = 2 * betaC + 2 * t := by unfold betaScale; dsimp [t]; ring
    rw [harg1, harg2, Real.sinh_sub, Real.sinh_add, sinh_two_betaC, cosh_two_betaC]
    -- `(cosh t - √2 sinh t) * (cosh(2t) + √2 sinh(2t))`
    have hcosh_t : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hcosh_2t : 1 ≤ Real.cosh (2 * t) := Real.one_le_cosh (2 * t)
    have hsinh_t_le : Real.sinh t ≤ t + t ^ 2 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp t ≤ 1 + t + t ^ 2 := by
        have hlt : |t| ≤ 1 := by rw [abs_of_pos ht_pos]; linarith
        have := Real.exp_bound (x := t) (n := 2) hlt (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at this
        have h3 : t ^ 2 * (3 / (2 * 2)) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        linarith [(abs_le.mp this).2]
      have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      nlinarith [sq_nonneg t]
    have hsinh_2t_ge : 2 * t ≤ Real.sinh (2 * t) := by
      have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Set.Ici (0 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => ?_
        have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh x - 1) x :=
          (Real.hasDerivAt_sinh x).fun_sub (hasDerivAt_id x)
        rw [hd.deriv]
        linarith [Real.one_le_cosh x]
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 2 * t)) (by linarith)
      simp only [Real.sinh_zero, sub_self] at h0
      linarith
    have hsqrt2 : (1.4 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.42 := by
      constructor
      · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      · rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hfac1 : 1 - Real.sqrt 2 * (t + t ^ 2) ≤ 1 * Real.cosh t - Real.sqrt 2 * Real.sinh t := by
      nlinarith
    have hfac2 : 1 + 2 * Real.sqrt 2 * t ≤ 1 * Real.cosh (2 * t) + Real.sqrt 2 * Real.sinh (2 * t) := by
      nlinarith
    have hfac1_nn : 0 ≤ 1 - Real.sqrt 2 * (t + t ^ 2) := by nlinarith
    have hfac2_nn : 0 ≤ 1 + 2 * Real.sqrt 2 * t := by nlinarith
    have hmul := mul_le_mul hfac1 hfac2 hfac2_nn (le_trans hfac1_nn hfac1)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpoly : 1 ≤ (1 - Real.sqrt 2 * (t + t ^ 2)) * (1 + 2 * Real.sqrt 2 * t) := by
      have hexp : (1 - Real.sqrt 2 * (t + t ^ 2)) * (1 + 2 * Real.sqrt 2 * t) =
          1 + t * (Real.sqrt 2 - (4 + Real.sqrt 2) * t - 4 * t ^ 2) := by
        calc (1 - Real.sqrt 2 * (t + t ^ 2)) * (1 + 2 * Real.sqrt 2 * t)
            = 1 + Real.sqrt 2 * t - Real.sqrt 2 * t ^ 2 - 2 * (Real.sqrt 2 ^ 2) * t ^ 2 -
                2 * (Real.sqrt 2 ^ 2) * t ^ 3 := by ring
          _ = 1 + t * (Real.sqrt 2 - (4 + Real.sqrt 2) * t - 4 * t ^ 2) := by rw [hsq2]; ring
      rw [hexp]
      have hbr : 0 ≤ Real.sqrt 2 - (4 + Real.sqrt 2) * t - 4 * t ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Apply `sinh` monotonicity to `2 * betaDual R ≤ 2 * (betaC - 1 / (2 * R))`
  have hsinh_le : Real.sinh (2 * betaDual R) ≤ Real.sinh (2 * (betaC - 1 / (2 * (R : ℝ)))) := by
    rw [sinh_two_betaDual R, inv_le_iff_one_le_mul₀' hsinh_pos]
    linarith
  have h2le : 2 * betaDual R ≤ 2 * (betaC - 1 / (2 * (R : ℝ))) :=
    Real.sinh_strictMono.le_iff_le.mp hsinh_le
  linarith

/-- **Uniform decay for large lattice scales.**
Given `PartFour` Thm 5.1 exponential decay at scale `2R` for `|x| ≥ 4` (transferred via Griffiths
monotonicity and `betaDual_le_sub_half`) together with uniform compact convergence on `1/2 ≤ |x| ≤ 4`
to a bounded limit `aLimit`, `aLat R t y ≤ C * exp(-c * √(t² + y²))` holds uniformly for all
`|x| ≥ 1/2` and all sufficiently large `R`. -/
theorem aLat_decay_of_dual_bound (aLat : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hnonneg : ∀ (R : ℕ) (t y x a : ℝ), 1 ≤ R → 0 ≤ aLat R t y x a)
    (hfar : ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∀ᶠ R : ℕ in atTop, ∀ (t y x a : ℝ),
      4 ≤ Real.sqrt (t ^ 2 + y ^ 2) → aLat R t y x a ≤ C₁ * Real.exp (-c₁ * Real.sqrt (t ^ 2 + y ^ 2)))
    (hcompact : ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℕ in atTop, ∀ (t y x a : ℝ),
      (1 / 2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2) → Real.sqrt (t ^ 2 + y ^ 2) ≤ 4 → aLat R t y x a ≤ M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ (t y x a : ℝ),
      (1 / 2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2) →
      0 ≤ aLat R t y x a ∧ aLat R t y x a ≤ C * Real.exp (-c * Real.sqrt (t ^ 2 + y ^ 2)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hfar_ev⟩ := hfar
  obtain ⟨M, hM, hcomp_ev⟩ := hcompact
  set C : ℝ := max C₁ (M * Real.exp (4 * c₁))
  refine ⟨C, c₁, by positivity, hc₁, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hfar_ev, hcomp_ev] with R hR hfarR hcompR t y x a hr
  refine ⟨hnonneg R t y x a hR, ?_⟩
  by_cases h2 : 4 ≤ Real.sqrt (t ^ 2 + y ^ 2)
  · exact (hfarR t y x a h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push_neg at h2
    have hleM := hcompR t y x a hr h2.le
    have hexp : 1 ≤ Real.exp (4 * c₁) * Real.exp (-c₁ * Real.sqrt (t ^ 2 + y ^ 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc aLat R t y x a ≤ M * 1 := by linarith
      _ ≤ M * (Real.exp (4 * c₁) * Real.exp (-c₁ * Real.sqrt (t ^ 2 + y ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp hM.le
      _ = (M * Real.exp (4 * c₁)) * Real.exp (-c₁ * Real.sqrt (t ^ 2 + y ^ 2)) := by ring
      _ ≤ C * Real.exp (-c₁ * Real.sqrt (t ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end IsingWeakFieldParticles
