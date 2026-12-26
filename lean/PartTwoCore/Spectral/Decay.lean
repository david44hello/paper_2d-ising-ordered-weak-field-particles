-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Extracting a spectral gap from an unbounded grid of heat bounds -/
@[expose] public section
noncomputable section

namespace PartTwoCore.Spectral
open MeasureTheory Filter
open scoped Topology

/-- The heat form for a scalar spectral measure. -/
def heat (σ : Measure ℝ) (t : ℝ) : ℝ := ∫ E, Real.exp (-t * E) ∂σ

theorem heat_nonneg (σ : Measure ℝ) (t : ℝ) : 0 ≤ heat σ t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

variable {σ : Measure ℝ} [IsFiniteMeasure σ]

theorem heat_integrable (hs : ∀ᵐ E ∂σ, 0 ≤ E) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun E => Real.exp (-t * E)) σ := by
  refine (integrable_const (μ := σ) (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hs] with E hE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hE)

theorem heat_antitone (hs : ∀ᵐ E ∂σ, 0 ≤ E) : AntitoneOn (heat σ) (Set.Ici 0) := by
  intro a ha b hb hab
  refine integral_mono_ae (heat_integrable hs hb) (heat_integrable hs ha) ?_
  filter_upwards [hs] with E hE
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) hE)

/-- The mass below a level b gives a lower bound on the heat form. -/
theorem heat_lower (hs : ∀ᵐ E ∂σ, 0 ≤ E) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    σ.real (Set.Iic b) * Real.exp (-t * b) ≤ heat σ t := by
  have hi := heat_integrable hs ht
  calc
    _ = ∫ _ in Set.Iic b, Real.exp (-t * b) ∂σ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ E in Set.Iic b, Real.exp (-t * E) ∂σ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Iic ?_
      exact fun E hE => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr ht))
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} {ν C : ℝ}

/-- The sampling times need only tend to infinity. In particular they may be nT − 1. -/
theorem zero_below (hs : ∀ᵐ E ∂σ, 0 ≤ E) (ht : Tendsto t l atTop)
    (hd : ∀ᶠ n in l, heat σ (t n) ≤ C * Real.exp (-ν * t n))
    {b : ℝ} (hb : b < ν) : σ (Set.Iic b) = 0 := by
  have hlim : Tendsto (fun n => C * Real.exp (-((ν - b) * t n))) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.const_mul_atTop (sub_pos.mpr hb))).const_mul C
  apply (measureReal_eq_zero_iff (measure_ne_top σ (Set.Iic b))).mp
  refine le_antisymm (ge_of_tendsto hlim ?_) measureReal_nonneg
  filter_upwards [hd, ht.eventually (eventually_ge_atTop 0)] with n hn hn0
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(t n) * b))).mp
  rw [mul_assoc, ← Real.exp_add, show -((ν - b) * t n) + -t n * b = -ν * t n by ring]
  exact (heat_lower hs hn0 b).trans hn

/-- No part of the spectral measure is supported strictly below the decay rate. -/
theorem spectral_gap (hs : ∀ᵐ E ∂σ, 0 ≤ E) (ht : Tendsto t l atTop)
    (hd : ∀ᶠ n in l, heat σ (t n) ≤ C * Real.exp (-ν * t n)) :
    σ (Set.Iio ν) = 0 := by
  let b := fun n : ℕ => ν - 1 / ((n : ℝ) + 1)
  have hb : ∀ n, σ (Set.Iic (b n)) = 0 :=
    fun n => zero_below hs ht hd (sub_lt_self _ (by positivity))
  refine measure_mono_null ?_ (measure_iUnion_null hb)
  intro x hx
  have hn := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (sub_pos.mpr (show x < ν from hx)))
  obtain ⟨n,hn⟩ := hn.exists
  exact Set.mem_iUnion.mpr ⟨n, show x ≤ ν - 1 / ((n : ℝ) + 1) by linarith⟩

/-- A single test detects the gap if its spectral measure sees every right neighborhood of m. -/
theorem massGap_ge_of_exp_decay (hs : ∀ᵐ E ∂σ, 0 ≤ E) {m : ℝ}
    (hpos : ∀ δ > 0, 0 < σ (Set.Ico m (m + δ))) (ht : Tendsto t l atTop)
    (hd : ∀ᶠ n in l, heat σ (t n) ≤ C * Real.exp (-ν * t n)) : ν ≤ m := by
  by_contra! h
  have hp := hpos (ν - m) (sub_pos.mpr h)
  rw [add_sub_cancel] at hp
  exact hp.ne' (measure_mono_null (fun _ hx => hx.2) (spectral_gap hs ht hd))

omit [l.NeBot] in
/-- Centering recovers a covariance limit from one mixed moment and two first moments. -/
theorem covariance_limit {u v w : ι → ℝ} {a b c : ℝ}
    (hw : Tendsto w l (𝓝 c)) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => w i - u i * v i) l (𝓝 (c - a*b)) :=
  hw.sub (hu.mul hv)

theorem pass_bound {u v : ι → ℝ} {a b : ℝ} (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto v l (𝓝 b)) (h : ∀ᶠ i in l, u i ≤ v i) : a ≤ b :=
  le_of_tendsto_of_tendsto hu hv h

end PartTwoCore.Spectral
end
