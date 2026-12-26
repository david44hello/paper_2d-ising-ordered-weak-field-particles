-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Section 2.2 Step 5: Stieltjes Inversion for Laplace Transforms on `[μ, ∞)`

Proves `stieltjes_inversion_thm` purely from Mathlib complex analysis (holomorphic continuation
across `(-∞, 2μ)` via `DifferentiableOn.analyticOnNhd` and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`),
the Poisson kernel approximation to the identity on `ℝ`, and compact regularity of finite Borel measures.
No inversion formula is assumed.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology CompactlySupportedContinuousMap
open scoped Real ENNReal NNReal CompactlySupported

namespace IsingWeakFieldParticles

/-! ### Part 1: Auxiliary Elementary and Integral Lemmas -/

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (1 : ℝ), Real.exp (-a * t) = Real.exp (-a) / a := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1)
  have h2 := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
  simpa [neg_mul, div_neg, neg_div] using h2

private lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-a * t)) (Set.Ioi (1 : ℝ)) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : IntegrableOn (fun t : ℝ => (2 / a) * Real.exp (-(a / 2) * t)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha2) 1).const_mul (2 / a)
  refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := by linarith [Set.mem_Ioi.mp ht]
  rw [Real.norm_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
  have hexp : (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
    linarith [Real.add_one_le_exp ((a / 2) * t)]
  have hmul : t * Real.exp (-a * t) = (2 / a) * ((a / 2) * t * Real.exp (-(a / 2) * t)) * Real.exp (-(a / 2) * t) := by
    have : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; field_simp
  have hprod : (a / 2) * t * Real.exp (-(a / 2) * t) ≤ 1 := by
    calc (a / 2) * t * Real.exp (-(a / 2) * t)
        ≤ Real.exp ((a / 2) * t) * Real.exp (-(a / 2) * t) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 := Real.exp_zero
  calc t * Real.exp (-a * t)
      = (2 / a) * ((a / 2) * t * Real.exp (-(a / 2) * t)) * Real.exp (-(a / 2) * t) := hmul
    _ ≤ (2 / a) * 1 * Real.exp (-(a / 2) * t) := by
        gcongr
    _ = (2 / a) * Real.exp (-(a / 2) * t) := by ring

private lemma integral_complex_exp_Ioi {ζ : ℂ} {s : ℝ} (hre : ζ.re < s) :
    ∫ t in Set.Ioi (1 : ℝ), Complex.exp (ζ * (t : ℂ) - ((t - 1 : ℝ) : ℂ) * (s : ℂ)) =
      Complex.exp ζ * ((s : ℂ) - ζ)⁻¹ := by
  set α : ℂ := ζ - (s : ℂ)
  have hα_re : α.re < 0 := by
    simp only [α, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hα_ne : α ≠ 0 := by
    intro h
    have : α.re = 0 := by rw [h]; simp
    linarith
  have heq : (fun t : ℝ => Complex.exp (ζ * (t : ℂ) - ((t - 1 : ℝ) : ℂ) * (s : ℂ))) =
      (fun t : ℝ => Complex.exp (s : ℂ) * Complex.exp (α * (t : ℂ))) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    simp only [α, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq, integral_const_mul]
  have hprim : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α)
      (Complex.exp (α * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ))) (Complex.exp (α * (t : ℂ)) * α) t :=
      h1.cexp
    simpa [mul_div_cancel_right₀ _ hα_ne] using h2.div_const α
  have hlim : Tendsto (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖Complex.exp (α * (x : ℂ)) / α‖) =
        fun x : ℝ => Real.exp (α.re * x) / ‖α‖ := by
      ext x
      rw [norm_div, Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm]
    have h0 : Tendsto (fun x : ℝ => Real.exp (α.re * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hα_re tendsto_id)
    simpa using h0.div_const ‖α‖
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (α * (t : ℂ))) (Set.Ioi (1 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi hα_re 1).mono'
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (α * (t : ℂ))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hprim t) hint hlim
  rw [hftc, zero_sub]
  have hmul : Complex.exp (s : ℂ) * -(Complex.exp (α * (1 : ℂ)) / α) =
      Complex.exp ζ * ((s : ℂ) - ζ)⁻¹ := by
    have hneg : -α = (s : ℂ) - ζ := by simp [α]
    calc Complex.exp (s : ℂ) * -(Complex.exp (α * (1 : ℂ)) / α)
        = (Complex.exp (s : ℂ) * Complex.exp α) / (-α) := by
            rw [mul_one, div_neg, mul_neg, mul_div_assoc]
      _ = Complex.exp ((s : ℂ) + α) * ((s : ℂ) - ζ)⁻¹ := by
            rw [← Complex.exp_add, hneg, div_eq_mul_inv]
      _ = Complex.exp ζ * ((s : ℂ) - ζ)⁻¹ := by
            congr 2; simp [α]
  exact hmul

private lemma im_inv_sub_complex (s x ε : ℝ) :
    (((s : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))⁻¹).im = ε / ((s - x) ^ 2 + ε ^ 2) := by
  have hsub : (s : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I) = ((s - x : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsub, Complex.inv_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, zero_add, add_zero, Complex.normSq_apply, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, sub_zero, neg_neg, neg_mul_neg]
  ring

private lemma integral_inv_one_add_sq_univ :
    ∫ u : ℝ, (1 + u ^ 2)⁻¹ = Real.pi := by
  have hlim_bot : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right (nhdsWithin_le_nhds)
  have hlim_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right (nhdsWithin_le_nhds)
  have hderiv : ∀ x : ℝ, HasDerivAt Real.arctan (1 + x ^ 2)⁻¹ x := fun x => by
    simpa [one_div] using Real.hasDerivAt_arctan x
  have hint : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h := integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top
  linarith

private lemma integral_poisson_kernel (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, ε / ((s - x) ^ 2 + ε ^ 2) = Real.pi := by
  have hsub : ∀ x : ℝ, ε / ((s - x) ^ 2 + ε ^ 2) = ε⁻¹ * (1 + ((x - s) / ε) ^ 2)⁻¹ := by
    intro x
    have hεne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  simp_rw [hsub, integral_const_mul]
  have hchg := Measure.integral_comp_div (fun u : ℝ => (1 + u ^ 2)⁻¹) ε
  have htrans : (∫ x : ℝ, (1 + ((x - s) / ε) ^ 2)⁻¹) = ∫ x : ℝ, (1 + (x / ε) ^ 2)⁻¹ := by
    simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun x : ℝ => (1 + (x / ε) ^ 2)⁻¹) (-s)
  rw [htrans, hchg, smul_eq_mul, abs_of_pos hε, integral_inv_one_add_sq_univ]
  field_simp

private lemma poisson_conv_eq_subst (φ : ℝ → ℝ) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (1 / Real.pi) * (∫ x : ℝ, φ x * (ε / ((s - x) ^ 2 + ε ^ 2))) =
      (1 / Real.pi) * (∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹) := by
  congr 1
  have h1 : ∀ x : ℝ, φ x * (ε / ((s - x) ^ 2 + ε ^ 2)) =
      ε⁻¹ * (φ x * (1 + ((x - s) / ε) ^ 2)⁻¹) := by
    intro x
    have hεne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  simp_rw [h1, integral_const_mul]
  have htrans : (∫ x : ℝ, φ x * (1 + ((x - s) / ε) ^ 2)⁻¹) =
      ∫ y : ℝ, φ (s + y) * (1 + (y / ε) ^ 2)⁻¹ := by
    have := integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ => φ y * (1 + ((y - s) / ε) ^ 2)⁻¹) s
    simpa [add_sub_cancel_left] using this.symm
  rw [htrans]
  have hmul : (∫ y : ℝ, φ (s + y) * (1 + (y / ε) ^ 2)⁻¹) =
      |ε| * ∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹ := by
    have hchg := Measure.integral_comp_mul_left (fun y : ℝ => φ (s + y) * (1 + (y / ε) ^ 2)⁻¹) ε
    have hεne : ε ≠ 0 := hε.ne'
    have hsimp : (fun u : ℝ => φ (s + ε * u) * (1 + (ε * u / ε) ^ 2)⁻¹) =
        fun u : ℝ => φ (s + ε * u) * (1 + u ^ 2)⁻¹ := by
      ext u; rw [mul_div_cancel_left₀ u hεne]
    rw [hsimp, smul_eq_mul] at hchg
    calc ∫ y : ℝ, φ (s + y) * (1 + (y / ε) ^ 2)⁻¹
        = |ε| * (|ε⁻¹| * ∫ y : ℝ, φ (s + y) * (1 + (y / ε) ^ 2)⁻¹) := by
          rw [abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hεne).ne', one_mul]
      _ = |ε| * ∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹ := by rw [← hchg]
  rw [hmul, abs_of_pos hε, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-! ### Part 2: Compact Regularity Uniqueness on Open Intervals `(-∞, b)` -/

private lemma measure_restrict_Iio_eq_of_integral_eq {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {b : ℝ}
    (heq : ∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) → tsupport (φ : ℝ → ℝ) ⊆ Set.Iio b →
      ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂ν₂) :
    ν₁.restrict (Set.Iio b) = ν₂.restrict (Set.Iio b) := by
  have hle : ∀ (μ₁ μ₂ : Measure ℝ), [IsFiniteMeasure μ₁] → [IsFiniteMeasure μ₂] →
      (∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) → tsupport (φ : ℝ → ℝ) ⊆ Set.Iio b →
        ∫ x, φ x ∂μ₁ ≤ ∫ x, φ x ∂μ₂) →
      μ₁.restrict (Set.Iio b) ≤ μ₂.restrict (Set.Iio b) := by
    intro μ₁ μ₂ _ _ hle_int
    have hreg₁ : μ₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₁
    have hreg₂ : μ₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₂
    have hK_le : ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ Set.Iio b → μ₁ K ≤ μ₂ K := by
      intro K hK hKb
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨V, hKV, hV_open, hV_le⟩ :=
        exists_isOpen_le_add K μ₂ (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
      let W : Set ℝ := V ∩ Set.Iio b
      have hW_open : IsOpen W := hV_open.inter isOpen_Iio
      have hKW : K ⊆ W := Set.subset_inter hKV hKb
      obtain ⟨f0, hf1, hf2, hf3, hf4⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK hW_open hKW
      let φ : C_c(ℝ, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
      have hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Set.Iio b :=
        hf3.trans Set.inter_subset_right
      have hφ_W : ∀ x, φ x ≤ W.indicator 1 x := fun x => by
        by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
        · rw [Set.indicator_of_mem (hf3 hx), Pi.one_apply]
          exact (hf4 x).2
        · rw [image_eq_zero_of_notMem_tsupport hx]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
      have hφ_K : ∀ x, K.indicator 1 x ≤ φ x := fun x => by
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          exact (hf1 hx).ge
        · rw [Set.indicator_of_notMem hx]
          exact (hf4 x).1
      have hφ_int₁ : Integrable (φ : ℝ → ℝ) μ₁ :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have hφ_int₂ : Integrable (φ : ℝ → ℝ) μ₂ :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have hreal : μ₁.real K ≤ μ₂.real W := by
        calc μ₁.real K
            = ∫ x, K.indicator 1 x ∂μ₁ := (integral_indicator_one hK.measurableSet).symm
          _ ≤ ∫ x, φ x ∂μ₁ := integral_mono
              ((integrable_const (1 : ℝ)).indicator hK.measurableSet) hφ_int₁ hφ_K
          _ ≤ ∫ x, φ x ∂μ₂ := hle_int φ (fun x => (hf4 x).1) hφ_supp
          _ ≤ ∫ x, W.indicator 1 x ∂μ₂ := integral_mono hφ_int₂
              ((integrable_const (1 : ℝ)).indicator hW_open.measurableSet) hφ_W
          _ = μ₂.real W := integral_indicator_one hW_open.measurableSet
      have hμW : μ₁ K ≤ μ₂ W := by
        rw [← ENNReal.toReal_le_toReal (measure_ne_top μ₁ K) (measure_ne_top μ₂ W)]
        exact hreal
      exact hμW.trans ((measure_mono Set.inter_subset_left).trans hV_le)
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hsi : MeasurableSet (s ∩ Set.Iio b) := hs.inter measurableSet_Iio
    rw [hsi.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ₁ (s ∩ Set.Iio b))]
    refine iSup₂_le fun K hKs => iSup_le fun hK =>
      (hK_le hK (hKs.trans Set.inter_subset_right)).trans (measure_mono hKs)
  exact le_antisymm
    (hle ν₁ ν₂ (fun φ hφ hsupp => (heq φ hφ hsupp).le))
    (hle ν₂ ν₁ (fun φ hφ hsupp => (heq φ hφ hsupp).symm.le))

/-! ### Part 3: Holomorphic Continuation and Stieltjes Inversion Theorem -/

/-- **Stieltjes inversion for Laplace transforms on `[μ, ∞)` (Section 2.2, Step 5):**
If `ρ₁, ρ₂` are nonnegative Borel measures supported on `[μ, ∞)` such that the Laplace
difference `ℓ(t) = ∫ (e^{-t s} / (2s)) dρ₁ - ∫ (e^{-t s} / (2s)) dρ₂` satisfies
`|ℓ(t)| ≤ C e^{-2μ t}` for all `t ≥ 1`, then `ρ₁` and `ρ₂` coincide on `[μ, 2μ)`. -/
theorem stieltjes_inversion_thm (ρ₁ ρ₂ : Measure ℝ)
    (hρ₁_supp : ρ₁ (Set.Iio mu) = 0) (hρ₂_supp : ρ₂ (Set.Iio mu) = 0)
    (hint : ∀ t : ℝ, 1 ≤ t → Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρ₁ ∧
      Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρ₂)
    (hbd : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(∫ s, Real.exp (-t * s) / (2 * s) ∂ρ₁) - (∫ s, Real.exp (-t * s) / (2 * s) ∂ρ₂)| ≤
        C * Real.exp (-2 * mu * t)) :
    ρ₁.restrict (Set.Ico mu (2 * mu)) = ρ₂.restrict (Set.Ico mu (2 * mu)) := by
  have hμ_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
  -- Step 1: Pass to finite Borel measures `ν₁, ν₂` with density `w(s) = e^{-s} / (2s)`
  let w : ℝ → ℝ := fun s => Real.exp (-s) / (2 * s)
  have hw_ae : ∀ (ρ : Measure ℝ), ρ (Set.Iio mu) = 0 → ∀ᵐ s ∂ρ, mu ≤ s := by
    intro ρ hρ
    rw [ae_iff]
    have hset : {s : ℝ | ¬ mu ≤ s} = Set.Iio mu := by ext s; simp [not_le]
    rw [hset]; exact hρ
  have hρ₁_ae : ∀ᵐ s ∂ρ₁, mu ≤ s := hw_ae ρ₁ hρ₁_supp
  have hρ₂_ae : ∀ᵐ s ∂ρ₂, mu ≤ s := hw_ae ρ₂ hρ₂_supp
  have hw_nn₁ : 0 ≤ᵐ[ρ₁] w := hρ₁_ae.mono fun s hs => by
    dsimp [w]; have : 0 < s := lt_of_lt_of_le hμ_pos hs; positivity
  have hw_nn₂ : 0 ≤ᵐ[ρ₂] w := hρ₂_ae.mono fun s hs => by
    dsimp [w]; have : 0 < s := lt_of_lt_of_le hμ_pos hs; positivity
  have hw_int₁ : Integrable w ρ₁ := by
    simpa [w, neg_one_mul] using (hint 1 le_rfl).1
  have hw_int₂ : Integrable w ρ₂ := by
    simpa [w, neg_one_mul] using (hint 1 le_rfl).2
  let ν₁ : Measure ℝ := ρ₁.withDensity (fun s => ENNReal.ofReal (w s))
  let ν₂ : Measure ℝ := ρ₂.withDensity (fun s => ENNReal.ofReal (w s))
  have hν₁_fin : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int₁ hw_nn₁]; exact ENNReal.ofReal_ne_top
  have hν₂_fin : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int₂ hw_nn₂]; exact ENNReal.ofReal_ne_top
  have hν₁_supp : ν₁ (Set.Iio mu) = 0 := withDensity_absolutelyContinuous _ _ hρ₁_supp
  have hν₂_supp : ν₂ (Set.Iio mu) = 0 := withDensity_absolutelyContinuous _ _ hρ₂_supp
  have hν₁_ae : ∀ᵐ s ∂ν₁, mu ≤ s := hw_ae ν₁ hν₁_supp
  have hν₂_ae : ∀ᵐ s ∂ν₂, mu ≤ s := hw_ae ν₂ hν₂_supp
  -- Rewrite Laplace integrals in terms of `ν₁, ν₂`
  have hlap_eq : ∀ (ρ : Measure ℝ) (hρ : ρ (Set.Iio mu) = 0)
      (hw_int : Integrable w ρ) (t : ℝ),
      ∫ s, Real.exp (-t * s) / (2 * s) ∂ρ =
        ∫ s, Real.exp (-(t - 1) * s) ∂(ρ.withDensity (fun s => ENNReal.ofReal (w s))) := by
    intro ρ hρ hw_int t
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_int.aemeasurable.ennreal_ofReal
      (ae_of_all ρ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ((hw_ae ρ hρ).mono fun s hs => ?_)
    dsimp only
    have hs_pos : 0 < s := lt_of_lt_of_le hμ_pos hs
    have hws_nn : 0 ≤ w s := by dsimp [w]; positivity
    rw [ENNReal.toReal_ofReal hws_nn, smul_eq_mul]
    dsimp [w]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; ring
  let ℓ : ℝ → ℝ := fun t =>
    (∫ s, Real.exp (-(t - 1) * s) ∂ν₁) - (∫ s, Real.exp (-(t - 1) * s) ∂ν₂)
  obtain ⟨C0, hC0⟩ := hbd
  set C : ℝ := max C0 0
  have hC_nn : 0 ≤ C := le_max_right C0 0
  have hℓ_bd : ∀ t : ℝ, 1 ≤ t → |ℓ t| ≤ C * Real.exp (-2 * mu * t) := by
    intro t ht
    have h1 := hC0 t ht
    rw [hlap_eq ρ₁ hρ₁_supp hw_int₁ t, hlap_eq ρ₂ hρ₂_supp hw_int₂ t] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C0 0) (Real.exp_pos _).le)
  -- Continuity of `ℓ` on `[1, ∞)`
  have hℓ_cont : ContinuousOn ℓ (Set.Ici (1 : ℝ)) := by
    have hcont_one : ∀ (ν : Measure ℝ), [IsFiniteMeasure ν] → ν (Set.Iio mu) = 0 →
        ContinuousOn (fun t : ℝ => ∫ s, Real.exp (-(t - 1) * s) ∂ν) (Set.Ici (1 : ℝ)) := by
      intro ν _ hν t₀ ht₀
      refine continuousWithinAt_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · refine Eventually.of_forall fun t => (by fun_prop : Continuous fun s : ℝ => Real.exp (-(t - 1) * s)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards [hw_ae ν hν] with s hs
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp ht])
      · filter_upwards with s
        exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t - 1) * s)).continuousWithinAt
    exact (hcont_one ν₁ hν₁_supp).sub (hcont_one ν₂ hν₂_supp)
  have hℓ_meas : AEStronglyMeasurable ℓ (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (hℓ_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  -- Step 2: Holomorphicity of `F₁(ζ) = ∫_{t>1} e^{ζ t} ℓ(t) dt` on `{Re ζ < 2μ}`
  let U1 : Set ℂ := {ζ : ℂ | ζ.re < 2 * mu}
  have hU1_open : IsOpen U1 := isOpen_lt Complex.continuous_re continuous_const
  let F₁ : ℂ → ℂ := fun ζ => ∫ t in Set.Ioi (1 : ℝ), Complex.exp (ζ * (t : ℂ)) * (ℓ t : ℂ)
  have hF₁_diff : DifferentiableOn ℂ F₁ U1 := by
    intro ζ₀ hζ₀
    set δ : ℝ := (2 * mu - ζ₀.re) / 2
    have hδ_pos : 0 < δ := by
      change ζ₀.re < 2 * mu at hζ₀
      dsimp [δ]; linarith
    have hball : Metric.ball ζ₀ δ ∈ 𝓝 ζ₀ := Metric.ball_mem_nhds ζ₀ hδ_pos
    have hre_ball : ∀ z ∈ Metric.ball ζ₀ δ, z.re ≤ 2 * mu - δ := by
      intro z hz
      have hdist : |z.re - ζ₀.re| < δ := by
        calc |z.re - ζ₀.re| = |(z - ζ₀).re| := by simp
          _ ≤ ‖z - ζ₀‖ := Complex.abs_re_le_norm _
          _ = dist z ζ₀ := (dist_eq_norm z ζ₀).symm
          _ < δ := Metric.mem_ball.mp hz
      dsimp [δ] at hdist ⊢
      linarith [(abs_lt.mp hdist).2]
    have hhas : HasDerivAt F₁ (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * Complex.exp (ζ₀ * (t : ℂ)) * (ℓ t : ℂ)) ζ₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball ζ₀ δ)
        (F := fun z t => Complex.exp (z * (t : ℂ)) * (ℓ t : ℂ))
        (F' := fun z t => (t : ℂ) * Complex.exp (z * (t : ℂ)) * (ℓ t : ℂ))
        (bound := fun t => C * t * Real.exp (-δ * t)) hball ?_ ?_ ?_ ?_ ?_ ?_).2
      · refine Eventually.of_forall fun z => ?_
        exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (z * (t : ℂ))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hℓ_meas))
      · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ_pos) 1).const_mul C).mono' ?_ ?_
        · exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp (ζ₀ * (t : ℂ))).aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hℓ_meas))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht1 : 1 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          have hre0 : ζ₀.re ≤ 2 * mu - δ := hre_ball ζ₀ (Metric.mem_ball_self hδ_pos)
          calc Real.exp (ζ₀.re * t) * |ℓ t|
              ≤ Real.exp (ζ₀.re * t) * (C * Real.exp (-2 * mu * t)) :=
                mul_le_mul_of_nonneg_left (hℓ_bd t ht1) (Real.exp_pos _).le
            _ = C * Real.exp ((ζ₀.re - 2 * mu) * t) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            _ ≤ C * Real.exp (-δ * t) := by
                gcongr; nlinarith
      · exact ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.exp (ζ₀ * (t : ℂ))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hℓ_meas))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
        have ht1 : 1 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
        have ht0 : 0 ≤ t := by linarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
          Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hrez : z.re ≤ 2 * mu - δ := hre_ball z hz
        calc t * Real.exp (z.re * t) * |ℓ t|
            ≤ t * Real.exp (z.re * t) * (C * Real.exp (-2 * mu * t)) :=
              mul_le_mul_of_nonneg_left (hℓ_bd t ht1) (mul_nonneg ht0 (Real.exp_pos _).le)
          _ = C * t * (Real.exp (z.re * t) * Real.exp (-2 * mu * t)) := by ring
          _ = C * t * Real.exp ((z.re - 2 * mu) * t) := by
              rw [← Real.exp_add]; congr 2; ring
          _ ≤ C * t * Real.exp (-δ * t) := by
              gcongr; nlinarith
      · simpa [mul_assoc] using (integrableOn_mul_exp_neg_Ioi hδ_pos).const_mul C
      · filter_upwards with t z _
        have h1 : HasDerivAt (fun w : ℂ => w * (t : ℂ)) (t : ℂ) z := by
          simpa using (hasDerivAt_id z).mul_const (t : ℂ)
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w * (t : ℂ)))
            ((t : ℂ) * Complex.exp (z * (t : ℂ))) z := by
          simpa [mul_comm] using h1.cexp
        exact h2.mul_const (ℓ t : ℂ)
    exact hhas.differentiableAt.differentiableWithinAt
  have hF₁_ana : AnalyticOnNhd ℂ F₁ U1 := hF₁_diff.analyticOnNhd hU1_open
  -- Step 3: Holomorphicity of `F₂(ζ) = e^ζ (∫ (s - ζ)⁻¹ dν₁ - ∫ (s - ζ)⁻¹ dν₂)` on `V = {re < 2μ} ∩ ({re < μ} ∪ {im > 0})`
  let V_left : Set ℂ := {ζ : ℂ | ζ.re < mu}
  let V_up : Set ℂ := {ζ : ℂ | ζ.re < 2 * mu ∧ 0 < ζ.im}
  let V : Set ℂ := V_left ∪ V_up
  have hV_left_open : IsOpen V_left := isOpen_lt Complex.continuous_re continuous_const
  have hV_up_open : IsOpen V_up :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hV_open : IsOpen V := hV_left_open.union hV_up_open
  have hV_sub_U1 : V ⊆ U1 := by
    intro ζ hζ
    rcases hζ with h1 | h2
    · change ζ.re < mu at h1; change ζ.re < 2 * mu; linarith
    · exact h2.1
  have hV_preconn : IsPreconnected V := by
    have hc1 : Convex ℝ V_left := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).re < mu
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      change x.re < mu at hx; change y.re < mu at hy
      have h1 : a * x.re ≤ a * mu := mul_le_mul_of_nonneg_left hx.le ha
      have h2 : b * y.re ≤ b * mu := mul_le_mul_of_nonneg_left hy.le hb
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1' : a * x.re < a * mu := mul_lt_mul_of_pos_left hx ha_pos
        have hsum : a * mu + b * mu = mu := by rw [← add_mul, hab, one_mul]
        linarith
    have hc2 : Convex ℝ V_up := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · change (a • x + b • y).re < 2 * mu
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : a * x.re ≤ a * (2 * mu) := mul_le_mul_of_nonneg_left hx.1.le ha
        have h2 : b * y.re ≤ b * (2 * mu) := mul_le_mul_of_nonneg_left hy.1.le hb
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.1]
        · have h1' : a * x.re < a * (2 * mu) := mul_lt_mul_of_pos_left hx.1 ha_pos
          have hsum : a * (2 * mu) + b * (2 * mu) = 2 * mu := by rw [← add_mul, hab, one_mul]
          linarith
      · change 0 < (a • x + b • y).im
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have h1 : 0 ≤ a * x.im := mul_nonneg ha hx.2.le
        have h2 : 0 ≤ b * y.im := mul_nonneg hb hy.2.le
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.2]
        · have h1' : 0 < a * x.im := mul_pos ha_pos hx.2
          linarith
    refine hc1.isPreconnected.union' ⟨Complex.I, ?_, ?_⟩ hc2.isPreconnected
    · change (Complex.I).re < mu; simp [hμ_pos]
    · exact ⟨by change (Complex.I).re < 2 * mu; simp; linarith, by change 0 < (Complex.I).im; simp⟩
  let cauchyInt : Measure ℝ → ℂ → ℂ := fun ν ζ => ∫ s, ((s : ℂ) - ζ)⁻¹ ∂ν
  let F₂ : ℂ → ℂ := fun ζ => Complex.exp ζ * (cauchyInt ν₁ ζ - cauchyInt ν₂ ζ)
  have hcauchy_diff : ∀ (ν : Measure ℝ), [IsFiniteMeasure ν] → ν (Set.Iio mu) = 0 →
      DifferentiableOn ℂ (cauchyInt ν) V := by
    intro ν _ hν ζ₀ hζ₀
    have hgap : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball ζ₀ r, ∀ s : ℝ, mu ≤ s → r ≤ ‖(s : ℂ) - z‖ := by
      rcases hζ₀ with hre | him
      · change ζ₀.re < mu at hre
        refine ⟨(mu - ζ₀.re) / 2, by linarith, fun z hz s hs => ?_⟩
        have hd : |z.re - ζ₀.re| < (mu - ζ₀.re) / 2 := by
          calc |z.re - ζ₀.re| = |(z - ζ₀).re| := by simp
            _ ≤ ‖z - ζ₀‖ := Complex.abs_re_le_norm _
            _ = dist z ζ₀ := (dist_eq_norm z ζ₀).symm
            _ < (mu - ζ₀.re) / 2 := Metric.mem_ball.mp hz
        have hre_ge : (mu - ζ₀.re) / 2 ≤ ((s : ℂ) - z).re := by
          simp only [Complex.sub_re, Complex.ofReal_re]
          linarith [(abs_lt.mp hd).2]
        exact hre_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      · have him0 : 0 < ζ₀.im := him.2
        refine ⟨ζ₀.im / 2, by linarith, fun z hz s _ => ?_⟩
        have hd : |z.im - ζ₀.im| < ζ₀.im / 2 := by
          calc |z.im - ζ₀.im| = |(z - ζ₀).im| := by simp
            _ ≤ ‖z - ζ₀‖ := Complex.abs_im_le_norm _
            _ = dist z ζ₀ := (dist_eq_norm z ζ₀).symm
            _ < ζ₀.im / 2 := Metric.mem_ball.mp hz
        have him_ge : ζ₀.im / 2 ≤ z.im := by linarith [(abs_lt.mp hd).1]
        calc ζ₀.im / 2 ≤ |z.im| := him_ge.trans (le_abs_self _)
          _ = |((s : ℂ) - z).im| := by simp
          _ ≤ ‖(s : ℂ) - z‖ := Complex.abs_im_le_norm _
    obtain ⟨r, hr_pos, hr_bd⟩ := hgap
    have hball : Metric.ball ζ₀ r ∈ 𝓝 ζ₀ := Metric.ball_mem_nhds ζ₀ hr_pos
    have hhas : HasDerivAt (cauchyInt ν) (∫ s, (((s : ℂ) - ζ₀) ^ 2)⁻¹ ∂ν) ζ₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := Metric.ball ζ₀ r)
        (F := fun (z : ℂ) (s : ℝ) => ((s : ℂ) - z)⁻¹)
        (F' := fun (z : ℂ) (s : ℝ) => (((s : ℂ) - z) ^ 2)⁻¹)
        (bound := fun (_ : ℝ) => (r ^ 2)⁻¹) hball ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
      · refine Eventually.of_forall fun z =>
          (by fun_prop : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹).aestronglyMeasurable
      · refine (integrable_const r⁻¹).mono'
          (by fun_prop : Measurable fun s : ℝ => ((s : ℂ) - ζ₀)⁻¹).aestronglyMeasurable ?_
        filter_upwards [hw_ae ν hν] with s hs
        rw [norm_inv]
        exact inv_anti₀ hr_pos (hr_bd ζ₀ (Metric.mem_ball_self hr_pos) s hs)
      · exact (by fun_prop : Measurable fun s : ℝ => (((s : ℂ) - ζ₀) ^ 2)⁻¹).aestronglyMeasurable
      · filter_upwards [hw_ae ν hν] with s hs z hz
        rw [norm_inv, norm_pow]
        have h1 : r ^ 2 ≤ ‖(s : ℂ) - z‖ ^ 2 := by
          gcongr; exact hr_bd z hz s hs
        exact inv_anti₀ (sq_pos_of_pos hr_pos) h1
      · filter_upwards [hw_ae ν hν] with s hs z hz
        have hne : (s : ℂ) - z ≠ 0 := by
          intro h0
          have := hr_bd z hz s hs
          rw [h0, norm_zero] at this
          linarith
        have h1 : HasDerivAt (fun w : ℂ => (s : ℂ) - w) (-1) z := by
          simpa using (hasDerivAt_const z (s : ℂ)).fun_sub (hasDerivAt_id z)
        simpa [neg_div, neg_neg, one_div] using h1.fun_inv hne
    exact hhas.differentiableAt.differentiableWithinAt
  have hF₂_diff : DifferentiableOn ℂ F₂ V :=
    Complex.differentiable_exp.differentiableOn.mul
      ((hcauchy_diff ν₁ hν₁_supp).sub (hcauchy_diff ν₂ hν₂_supp))
  have hF₂_ana : AnalyticOnNhd ℂ F₂ V := hF₂_diff.analyticOnNhd hV_open
  -- Step 4: Agreement `F₁ = F₂` on `V_left = {Re ζ < μ}` via Fubini
  have hagree_left : Set.EqOn F₁ F₂ V_left := by
    intro ζ hζ
    change ζ.re < mu at hζ
    have hδ : 0 < mu - ζ.re := by linarith
    have hFub : ∀ (ν : Measure ℝ), [IsFiniteMeasure ν] → ν (Set.Iio mu) = 0 →
        IntegrableOn (fun t : ℝ => Complex.exp (ζ * (t : ℂ)) * ((∫ s, Real.exp (-(t - 1) * s) ∂ν : ℝ) : ℂ))
          (Set.Ioi (1 : ℝ)) volume ∧
        ∫ t in Set.Ioi (1 : ℝ), Complex.exp (ζ * (t : ℂ)) * ((∫ s, Real.exp (-(t - 1) * s) ∂ν : ℝ) : ℂ) =
          Complex.exp ζ * cauchyInt ν ζ := by
      intro ν _ hν
      have hprod_int : Integrable
          (fun p : ℝ × ℝ => Complex.exp (ζ * (p.1 : ℂ) - ((p.1 - 1 : ℝ) : ℂ) * (p.2 : ℂ)))
          ((volume.restrict (Set.Ioi (1 : ℝ))).prod ν) := by
        have hdom_t : Integrable (fun t : ℝ => Real.exp (ζ.re) * Real.exp (-(mu - ζ.re) * (t - 1)))
            (volume.restrict (Set.Ioi (1 : ℝ))) := by
          have heq : (fun t : ℝ => Real.exp (ζ.re) * Real.exp (-(mu - ζ.re) * (t - 1))) =
              fun t : ℝ => (Real.exp (ζ.re) * Real.exp (mu - ζ.re)) * Real.exp (-(mu - ζ.re) * t) := by
            ext t
            rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          rw [heq]
          exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 1).const_mul _
        have hdom : Integrable
            (fun p : ℝ × ℝ => (Real.exp (ζ.re) * Real.exp (-(mu - ζ.re) * (p.1 - 1))) * (1 : ℝ))
            ((volume.restrict (Set.Ioi (1 : ℝ))).prod ν) :=
          hdom_t.mul_prod (integrable_const (1 : ℝ))
        refine hdom.mono'
          (by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.exp (ζ * (p.1 : ℂ) - ((p.1 - 1 : ℝ) : ℂ) * (p.2 : ℂ))).aestronglyMeasurable ?_
        have hae_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (1 : ℝ))).prod ν),
            1 < p.1 ∧ mu ≤ p.2 := by
          have h1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (1 : ℝ))).prod ν), 1 < p.1 := by
            rw [ae_iff]
            have hset : {p : ℝ × ℝ | ¬ 1 < p.1} = (Set.Ioi (1 : ℝ))ᶜ ×ˢ (Set.univ : Set ℝ) := by
              ext p; simp
            rw [hset, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
              Set.compl_inter_self, measure_empty, zero_mul]
          have h2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (1 : ℝ))).prod ν), mu ≤ p.2 := by
            rw [ae_iff]
            have hset : {p : ℝ × ℝ | ¬ mu ≤ p.2} = (Set.univ : Set ℝ) ×ˢ Set.Iio mu := by
              ext p; simp [not_le]
            rw [hset, Measure.prod_prod, hν, mul_zero]
          exact h1.and h2
        filter_upwards [hae_prod] with ⟨t, s⟩ ⟨ht, hs⟩
        rw [Complex.norm_exp, mul_one, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        nlinarith
      have hpull : EqOn
          (fun t : ℝ => Complex.exp (ζ * (t : ℂ)) * ((∫ s, Real.exp (-(t - 1) * s) ∂ν : ℝ) : ℂ))
          (fun t : ℝ => ∫ s, Complex.exp (ζ * (t : ℂ) - ((t - 1 : ℝ) : ℂ) * (s : ℂ)) ∂ν)
          (Set.Ioi (1 : ℝ)) := by
        intro t ht
        dsimp only
        have ht1 : 1 < t := Set.mem_Ioi.mp ht
        have hcast : ((∫ s, Real.exp (-(t - 1) * s) ∂ν : ℝ) : ℂ) =
            ∫ s, ((Real.exp (-(t - 1) * s) : ℝ) : ℂ) ∂ν :=
          (integral_ofReal (f := fun s : ℝ => Real.exp (-(t - 1) * s)) (μ := ν)).symm
        rw [hcast, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hint_t : IntegrableOn
          (fun t : ℝ => ∫ s, Complex.exp (ζ * (t : ℂ) - ((t - 1 : ℝ) : ℂ) * (s : ℂ)) ∂ν)
          (Set.Ioi (1 : ℝ)) volume := hprod_int.integral_prod_left
      refine ⟨hint_t.congr_fun hpull.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hpull]
      rw [integral_integral_swap hprod_int]
      dsimp [cauchyInt]
      rw [← integral_const_mul]
      refine integral_congr_ae ((hw_ae ν hν).mono fun s hs => ?_)
      exact integral_complex_exp_Ioi (lt_of_lt_of_le hζ hs)
    have hF1_eq : F₁ ζ =
        (∫ t in Set.Ioi (1 : ℝ), Complex.exp (ζ * (t : ℂ)) * ((∫ s, Real.exp (-(t - 1) * s) ∂ν₁ : ℝ) : ℂ)) -
        (∫ t in Set.Ioi (1 : ℝ), Complex.exp (ζ * (t : ℂ)) * ((∫ s, Real.exp (-(t - 1) * s) ∂ν₂ : ℝ) : ℂ)) := by
      dsimp [F₁, ℓ]
      rw [← integral_sub (hFub ν₁ hν₁_supp).1 (hFub ν₂ hν₂_supp).1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      push_cast; ring
    rw [hF1_eq, (hFub ν₁ hν₁_supp).2, (hFub ν₂ hν₂_supp).2]
    dsimp [F₂]; ring
  -- Step 5: Identity theorem on `V` => `F₁ = F₂` on all of `V`
  have hF₁_eq_F₂ : Set.EqOn F₁ F₂ V := by
    have h0_mem : (0 : ℂ) ∈ V := Or.inl (by change (0 : ℂ).re < mu; simpa using hμ_pos)
    have hev : F₁ =ᶠ[𝓝 (0 : ℂ)] F₂ := by
      filter_upwards [hV_left_open.mem_nhds (by change (0 : ℂ).re < mu; simpa using hμ_pos)] with z hz
      exact hagree_left hz
    exact (hF₁_ana.mono hV_sub_U1).eqOn_of_preconnected_of_eventuallyEq hF₂_ana hV_preconn h0_mem hev
  -- Step 6: Poisson kernel limit against every nonnegative `φ ∈ C_c(ℝ, ℝ)` supported in `(-∞, 2μ)`
  have hν_int_eq : ∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) → tsupport (φ : ℝ → ℝ) ⊆ Set.Iio (2 * mu) →
      ∫ s, φ s ∂ν₁ = ∫ s, φ s ∂ν₂ := by
    intro φ hφ_nn hφ_supp
    set Mφ : ℝ := ‖φ.toBoundedContinuousFunction‖
    have hφ_le : ∀ x : ℝ, |φ x| ≤ Mφ := fun x => by
      simpa [Mφ, Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
    -- Define `I(ε) = (1 / π) ∫ φ(x) Im(e^{-(x + iε)} F₂(x + iε)) dx` for `ε > 0`
    let I : ℝ → ℝ := fun ε =>
      (1 / Real.pi) * ∫ x : ℝ, φ x * (Complex.exp (-((x : ℂ) + (ε : ℂ) * Complex.I)) *
        F₂ ((x : ℂ) + (ε : ℂ) * Complex.I)).im
    -- Limit 1: `I(ε) → 0` as `ε → 0⁺`, since `F₂ = F₁` on `tsupport φ × (0, 1]` and `Im(e^{-x} F₁(x)) = 0`
    have hI_zero : Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      let g : ℝ → ℝ → ℝ := fun ε x =>
        φ x * (Complex.exp (-((x : ℂ) + (ε : ℂ) * Complex.I)) *
          F₁ ((x : ℂ) + (ε : ℂ) * Complex.I)).im
      have hI_eq : ∀ ε : ℝ, 0 < ε → I ε = (1 / Real.pi) * ∫ x : ℝ, g ε x := by
        intro ε hε
        dsimp [I]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
        · have hx_lt : x < 2 * mu := hφ_supp hx
          have hmemV : (x : ℂ) + (ε : ℂ) * Complex.I ∈ V :=
            Or.inr ⟨by simp [hx_lt], by simp [hε]⟩
          dsimp [g]
          rw [hF₁_eq_F₂ hmemV]
        · dsimp only [g]
          rw [image_eq_zero_of_notMem_tsupport hx]
          simp
      have hg_cont : ContinuousOn (fun p : ℝ × ℝ =>
          (Complex.exp (-((p.2 : ℂ) + (p.1 : ℂ) * Complex.I)) *
            F₁ ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I)).im)
          (Set.Icc (0 : ℝ) 1 ×ˢ tsupport (φ : ℝ → ℝ)) := by
        have hF₁_cont : ContinuousOn F₁ U1 := hF₁_diff.continuousOn
        have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I) := by
          fun_prop
        have hmaps : Set.MapsTo (fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I)
            (Set.Icc (0 : ℝ) 1 ×ˢ tsupport (φ : ℝ → ℝ)) U1 := by
          intro p hp
          change ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I).re < 2 * mu
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
          exact hφ_supp hp.2
        have hc1 : ContinuousOn (fun p : ℝ × ℝ => F₁ ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I))
            (Set.Icc (0 : ℝ) 1 ×ˢ tsupport (φ : ℝ → ℝ)) :=
          hF₁_cont.comp hmap_cont.continuousOn hmaps
        have hc2 : ContinuousOn (fun p : ℝ × ℝ => Complex.exp (-((p.2 : ℂ) + (p.1 : ℂ) * Complex.I)))
            (Set.Icc (0 : ℝ) 1 ×ˢ tsupport (φ : ℝ → ℝ)) :=
          (by fun_prop : Continuous _).continuousOn
        exact Complex.continuous_im.comp_continuousOn (hc2.mul hc1)
      have hK_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ tsupport (φ : ℝ → ℝ)) :=
        isCompact_Icc.prod φ.hasCompactSupport
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hg_cont
      have hB_nn : 0 ≤ max B 0 := le_max_right B 0
      let K : Set ℝ := tsupport (φ : ℝ → ℝ)
      have hdom_int : Integrable (K.indicator (fun _ : ℝ => Mφ * max B 0)) volume :=
        (integrableOn_const (hs := φ.hasCompactSupport.measure_lt_top.ne)).integrable_indicator
          (isClosed_tsupport _).measurableSet
      have hlim_g : Tendsto (fun ε : ℝ => ∫ x : ℝ, g ε x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ, g 0 x)) := by
        refine tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => Mφ * max B 0)) ?_ ?_ hdom_int ?_
        · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
          have hc : Continuous (g ε) := by
            have hopen_x : ContinuousOn (fun x : ℝ => g ε x) (Set.Iio (2 * mu)) := by
              have hmap : Continuous (fun x : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
              have hmaps : Set.MapsTo (fun x : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (Set.Iio (2 * mu)) U1 := by
                intro x hx; change ((x : ℂ) + (ε : ℂ) * Complex.I).re < 2 * mu; simpa using hx
              exact φ.continuous.continuousOn.mul (Complex.continuous_im.comp_continuousOn
                ((by fun_prop : Continuous _).continuousOn.mul (hF₁_diff.continuousOn.comp hmap.continuousOn hmaps)))
            refine continuous_iff_continuousAt.mpr fun x => ?_
            by_cases hx : x < 2 * mu
            · exact hopen_x.continuousAt (isOpen_Iio.mem_nhds hx)
            · have hx_not : x ∉ tsupport (φ : ℝ → ℝ) := fun h => hx (hφ_supp h)
              have hmem : (tsupport (φ : ℝ → ℝ))ᶜ ∈ 𝓝 x := (isClosed_tsupport _).isOpen_compl.mem_nhds hx_not
              have hzero : g ε =ᶠ[𝓝 x] 0 := by
                filter_upwards [hmem] with y hy
                simp [g, image_eq_zero_of_notMem_tsupport hy]
              exact continuousAt_const.congr hzero.symm
          exact hc.aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
          refine ae_of_all _ fun x => ?_
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
            have h1 := hB (ε, x) ⟨⟨hε.1.le, hε.2.le⟩, hx⟩
            rw [Real.norm_eq_abs] at h1
            exact mul_le_mul (hφ_le x) (h1.trans (le_max_left B 0)) (abs_nonneg _) (norm_nonneg _)
          · rw [Set.indicator_of_notMem hx]
            simp [g, image_eq_zero_of_notMem_tsupport hx]
        · refine ae_of_all _ fun x => ?_
          by_cases hx : x ∈ K
          · have hx_lt : x < 2 * mu := hφ_supp hx
            have hmap : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
            have h0 : (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ∈ U1 := by
              change ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).re < 2 * mu; simpa using hx_lt
            have hF1_at : ContinuousAt (fun ε : ℝ => F₁ ((x : ℂ) + (ε : ℂ) * Complex.I)) 0 :=
              ContinuousAt.comp (f := fun ε : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) (g := F₁)
                (hF₁_diff.continuousOn.continuousAt (hU1_open.mem_nhds h0)) hmap.continuousAt
            have hc_at : ContinuousAt (fun ε : ℝ => g ε x) 0 :=
              continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
                ((by fun_prop : Continuous fun ε : ℝ => Complex.exp (-((x : ℂ) + (ε : ℂ) * Complex.I))).continuousAt.mul hF1_at))
            exact hc_at.tendsto.mono_left nhdsWithin_le_nhds
          · have hzero : ∀ ε, g ε x = 0 := fun ε => by
              simp [g, image_eq_zero_of_notMem_tsupport hx]
            simp_rw [hzero]
            exact tendsto_const_nhds
      have hg0 : ∀ x : ℝ, g 0 x = 0 := by
        intro x
        by_cases hx : x ∈ K
        · have hx_lt : x < 2 * mu := hφ_supp hx
          dsimp [g]
          simp only [Complex.ofReal_zero, zero_mul, add_zero]
          have hF1_im : (F₁ (x : ℂ)).im = 0 := by
            have hreal : ∀ t : ℝ, (Complex.exp ((x : ℂ) * (t : ℂ)) * (ℓ t : ℂ)).im = 0 := by
              intro t
              rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
            have hint_F1 : IntegrableOn (fun t : ℝ => Complex.exp ((x : ℂ) * (t : ℂ)) * (ℓ t : ℂ))
                (Set.Ioi (1 : ℝ)) volume := by
              have hdx : 0 < 2 * mu - x := by linarith
              refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hdx) 1).const_mul C).mono' ?_ ?_
              · exact ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((x : ℂ) * (t : ℂ))).aestronglyMeasurable.mul
                  (Complex.continuous_ofReal.comp_aestronglyMeasurable hℓ_meas))
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                have ht1 : 1 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
                rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
                simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
                calc Real.exp (x * t) * |ℓ t|
                    ≤ Real.exp (x * t) * (C * Real.exp (-2 * mu * t)) :=
                      mul_le_mul_of_nonneg_left (hℓ_bd t ht1) (Real.exp_pos _).le
                  _ = C * Real.exp (-(2 * mu - x) * t) := by
                      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
            have him_int := Complex.imCLM.integral_comp_comm hint_F1
            change Complex.imCLM (∫ t in Set.Ioi (1 : ℝ), Complex.exp ((x : ℂ) * (t : ℂ)) * (ℓ t : ℂ)) = 0
            rw [← him_int]
            simp [hreal]
          have hexp_im : (Complex.exp (-(x : ℂ))).im = 0 := by
            rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_im]
          rw [Complex.mul_im, hF1_im, hexp_im]
          ring
        · simp [g, image_eq_zero_of_notMem_tsupport hx]
      have hlim0 : Tendsto (fun ε : ℝ => (1 / Real.pi) * ∫ x : ℝ, g ε x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : ∫ x : ℝ, g 0 x = 0 := by simp [hg0]
        rw [h0] at hlim_g
        simpa using hlim_g.const_mul (1 / Real.pi)
      refine hlim0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hI_eq ε (Set.mem_Ioi.mp hε)).symm
    -- Limit 2: `I(ε) = ∫ P_ε(φ) dν₁ - ∫ P_ε(φ) dν₂ → ∫ φ dν₁ - ∫ φ dν₂` as `ε → 0⁺`
    let Pφ : ℝ → ℝ → ℝ := fun ε s =>
      (1 / Real.pi) * ∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹
    have hI_poisson : ∀ ε : ℝ, 0 < ε → I ε = (∫ s, Pφ ε s ∂ν₁) - (∫ s, Pφ ε s ∂ν₂) := by
      intro ε hε
      have hcauchy_im : ∀ (ν : Measure ℝ), [IsFiniteMeasure ν] → ∀ x : ℝ,
          (cauchyInt ν ((x : ℂ) + (ε : ℂ) * Complex.I)).im =
            ∫ s, ε / ((s - x) ^ 2 + ε ^ 2) ∂ν := by
        intro ν _ x
        have hint : Integrable (fun s : ℝ => ((s : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))⁻¹) ν := by
          refine (integrable_const ε⁻¹).mono'
            (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun s => ?_)
          rw [norm_inv]
          refine inv_anti₀ hε ?_
          calc ε ≤ |ε| := le_abs_self ε
            _ = |((s : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)).im| := by simp
            _ ≤ ‖(s : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
        have h := Complex.imCLM.integral_comp_comm hint
        change Complex.imCLM (∫ s, ((s : ℂ) - ((x : ℂ) + (ε : ℂ) * Complex.I))⁻¹ ∂ν) = _
        rw [← h]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        exact im_inv_sub_complex s x ε
      have hterm : ∀ (ν : Measure ℝ), [IsFiniteMeasure ν] →
          Integrable (fun x : ℝ => φ x * ∫ s, ε / ((s - x) ^ 2 + ε ^ 2) ∂ν) volume ∧
          (1 / Real.pi) * (∫ x : ℝ, φ x * ∫ s, ε / ((s - x) ^ 2 + ε ^ 2) ∂ν) =
            ∫ s, Pφ ε s ∂ν := by
        intro ν _
        have hφ_int_vol : Integrable (φ : ℝ → ℝ) volume :=
          φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
        have hprod_int : Integrable (fun p : ℝ × ℝ => φ p.1 * (ε / ((p.2 - p.1) ^ 2 + ε ^ 2)))
            (volume.prod ν) := by
          have hdom : Integrable (fun p : ℝ × ℝ => |φ p.1| * (1 / ε)) (volume.prod ν) :=
            hφ_int_vol.abs.mul_prod (integrable_const (1 / ε))
          have hcont_p : Continuous (fun p : ℝ × ℝ => φ p.1 * (ε / ((p.2 - p.1) ^ 2 + ε ^ 2))) :=
            (φ.continuous.comp continuous_fst).mul
              (continuous_const.div (by fun_prop) fun p => (by positivity : 0 < (p.2 - p.1) ^ 2 + ε ^ 2).ne')
          refine hdom.mono' hcont_p.aestronglyMeasurable (ae_of_all _ fun ⟨x, s⟩ => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hden : ε ^ 2 ≤ (s - x) ^ 2 + ε ^ 2 := by nlinarith
          have hnn : 0 ≤ ε / ((s - x) ^ 2 + ε ^ 2) := by positivity
          rw [abs_of_nonneg hnn]
          calc ε / ((s - x) ^ 2 + ε ^ 2) ≤ ε / ε ^ 2 := by gcongr
            _ = 1 / ε := by field_simp
        have hpull : ∀ x : ℝ, φ x * (∫ s, ε / ((s - x) ^ 2 + ε ^ 2) ∂ν) =
            ∫ s, φ x * (ε / ((s - x) ^ 2 + ε ^ 2)) ∂ν := fun x => (integral_const_mul _ _).symm
        simp_rw [hpull]
        refine ⟨hprod_int.integral_prod_left, ?_⟩
        rw [integral_integral_swap hprod_int, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        exact poisson_conv_eq_subst φ s hε
      have hsimp : ∀ x : ℝ,
          φ x * (Complex.exp (-((x : ℂ) + (ε : ℂ) * Complex.I)) *
            F₂ ((x : ℂ) + (ε : ℂ) * Complex.I)).im =
          φ x * (∫ s, ε / ((s - x) ^ 2 + ε ^ 2) ∂ν₁) -
          φ x * (∫ s, ε / ((s - x) ^ 2 + ε ^ 2) ∂ν₂) := by
        intro x
        dsimp [F₂]
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
          Complex.sub_im, hcauchy_im ν₁ x, hcauchy_im ν₂ x, mul_sub]
      dsimp [I]
      simp_rw [hsimp]
      rw [integral_sub (hterm ν₁).1 (hterm ν₂).1, mul_sub, (hterm ν₁).2, (hterm ν₂).2]
    have hinv_cont : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (by fun_prop : Continuous fun u : ℝ => 1 + u ^ 2).inv₀ fun u => (by positivity : 0 < 1 + u ^ 2).ne'
    have hPφ_lim : ∀ s : ℝ, Tendsto (fun ε : ℝ => Pφ ε s) (𝓝[>] (0 : ℝ)) (𝓝 (φ s)) := by
      intro s
      have hdom : Integrable (fun u : ℝ => Mφ * (1 + u ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.const_mul Mφ
      have hlim_u : Tendsto (fun ε : ℝ => ∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ u : ℝ, φ s * (1 + u ^ 2)⁻¹)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun u => Mφ * (1 + u ^ 2)⁻¹) ?_ ?_ hdom ?_
        · exact Eventually.of_forall fun ε =>
            ((φ.continuous.comp (by fun_prop)).mul hinv_cont).aestronglyMeasurable
        · refine Eventually.of_forall fun ε => ae_of_all _ fun u => ?_
          have hpos_u : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_u]
          exact mul_le_mul_of_nonneg_right (hφ_le _) hpos_u
        · refine ae_of_all _ fun u => ?_
          have hc : Continuous (fun ε : ℝ => φ (s + ε * u) * (1 + u ^ 2)⁻¹) :=
            (φ.continuous.comp (by fun_prop)).mul continuous_const
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hval : (1 / Real.pi) * (∫ u : ℝ, φ s * (1 + u ^ 2)⁻¹) = φ s := by
        rw [integral_const_mul, integral_inv_one_add_sq_univ]
        field_simp
      rw [← hval]
      exact hlim_u.const_mul (1 / Real.pi)
    have hPφ_bd : ∀ (ε s : ℝ), |Pφ ε s| ≤ Mφ := by
      intro ε s
      dsimp [Pφ]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
      have h1 : |∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹| ≤ ∫ u : ℝ, Mφ * (1 + u ^ 2)⁻¹ := by
        calc |∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹|
            ≤ ∫ u : ℝ, |φ (s + ε * u) * (1 + u ^ 2)⁻¹| := abs_integral_le_integral_abs
          _ ≤ ∫ u : ℝ, Mφ * (1 + u ^ 2)⁻¹ := by
              refine integral_mono ?_ (integrable_inv_one_add_sq.const_mul Mφ) fun u => ?_
              · refine (integrable_inv_one_add_sq.const_mul Mφ).mono'
                  (((φ.continuous.comp (by fun_prop)).mul hinv_cont).abs).aestronglyMeasurable (ae_of_all _ fun u => ?_)
                have hpos_u : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hpos_u]
                exact mul_le_mul_of_nonneg_right (hφ_le _) hpos_u
              · have hpos_u : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
                rw [abs_mul, abs_of_nonneg hpos_u]
                exact mul_le_mul_of_nonneg_right (hφ_le _) hpos_u
      rw [integral_const_mul, integral_inv_one_add_sq_univ] at h1
      calc (1 / Real.pi) * |∫ u : ℝ, φ (s + ε * u) * (1 + u ^ 2)⁻¹|
          ≤ (1 / Real.pi) * (Mφ * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Mφ := by field_simp
    have hI_meas_lim : ∀ (ν : Measure ℝ), [IsFiniteMeasure ν] →
        Tendsto (fun ε : ℝ => ∫ s, Pφ ε s ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, φ s ∂ν)) := by
      intro ν _
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => Mφ) ?_ ?_ (integrable_const Mφ) ?_
      · refine Eventually.of_forall fun ε => ?_
        have hcont : Continuous (fun s : ℝ => Pφ ε s) := by
          refine continuous_const.mul (continuous_of_dominated (bound := fun u => Mφ * (1 + u ^ 2)⁻¹) ?_ ?_
            (integrable_inv_one_add_sq.const_mul Mφ) ?_)
          · exact fun s => ((φ.continuous.comp (by fun_prop)).mul hinv_cont).aestronglyMeasurable
          · exact fun s => ae_of_all _ fun u => by
              have hpos_u : 0 ≤ (1 + u ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_u]
              exact mul_le_mul_of_nonneg_right (hφ_le _) hpos_u
          · exact ae_of_all _ fun u => (φ.continuous.comp (by fun_prop)).mul continuous_const
        exact hcont.aestronglyMeasurable
      · exact Eventually.of_forall fun ε => ae_of_all _ fun s => by
          rw [Real.norm_eq_abs]; exact hPφ_bd ε s
      · exact ae_of_all _ fun s => hPφ_lim s
    have hI_diff : Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 ((∫ s, φ s ∂ν₁) - (∫ s, φ s ∂ν₂))) := by
      refine ((hI_meas_lim ν₁).sub (hI_meas_lim ν₂)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hI_poisson ε (Set.mem_Ioi.mp hε)).symm
    have hsub0 : (∫ s, φ s ∂ν₁) - (∫ s, φ s ∂ν₂) = 0 := tendsto_nhds_unique hI_diff hI_zero
    linarith
  -- Step 7: Compact regularity on `(-∞, 2μ)` gives `ν₁|_{(-∞, 2μ)} = ν₂|_{(-∞, 2μ)}`
  have hν_eq : ν₁.restrict (Set.Iio (2 * mu)) = ν₂.restrict (Set.Iio (2 * mu)) :=
    measure_restrict_Iio_eq_of_integral_eq hν_int_eq
  -- Step 8: Recover `ρ₁|_{[μ, 2μ)} = ρ₂|_{[μ, 2μ)}` by multiplying back by `w(s)⁻¹ = 2 s e^s`
  have hrecover : ∀ (ρ : Measure ℝ) (hρ : ρ (Set.Iio mu) = 0),
      ρ.restrict (Set.Ico mu (2 * mu)) =
        ((ρ.withDensity (fun s => ENNReal.ofReal (w s))).restrict (Set.Iio (2 * mu))).withDensity
          (fun s => ENNReal.ofReal (2 * s * Real.exp s)) := by
    intro ρ hρ
    have hsub : Set.Ico mu (2 * mu) ⊆ Set.Iio (2 * mu) := fun _ h => h.2
    have h1 : ρ.restrict (Set.Ico mu (2 * mu)) = ρ.restrict (Set.Iio (2 * mu)) := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      have hdiff : A ∩ Set.Iio (2 * mu) = (A ∩ Set.Ico mu (2 * mu)) ∪ (A ∩ Set.Iio mu) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨hs, h2⟩
          by_cases h1 : mu ≤ s
          · exact Or.inl ⟨hs, h1, h2⟩
          · exact Or.inr ⟨hs, lt_of_not_ge h1⟩
        · rintro (⟨hs, _, h2⟩ | ⟨hs, h1⟩)
          · exact ⟨hs, h2⟩
          · exact ⟨hs, lt_trans h1 (by linarith)⟩
      have hdisj : Disjoint (A ∩ Set.Ico mu (2 * mu)) (A ∩ Set.Iio mu) :=
        Set.disjoint_left.mpr fun s h1 h2 => not_lt.mpr h1.2.1 h2.2
      rw [hdiff, measure_union hdisj (hA.inter measurableSet_Iio),
        measure_mono_null Set.inter_subset_right hρ, add_zero]
    rw [h1, restrict_withDensity measurableSet_Iio, ← withDensity_mul]
    · conv_lhs => rw [← withDensity_one (μ := ρ.restrict (Set.Iio (2 * mu)))]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hw_ae ρ hρ)] with s hs
      dsimp only [Pi.mul_apply, Pi.one_apply]
      have hs_pos : 0 < s := lt_of_lt_of_le hμ_pos hs
      have hw_pos : 0 < w s := by dsimp [w]; positivity
      have hinv_pos : 0 < 2 * s * Real.exp s := by positivity
      rw [← ENNReal.ofReal_mul hw_pos.le]
      have hmul1 : w s * (2 * s * Real.exp s) = 1 := by
        dsimp [w]
        have he : Real.exp (-s) * Real.exp s = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc (Real.exp (-s) / (2 * s)) * (2 * s * Real.exp s)
            = Real.exp (-s) * Real.exp s := by field_simp
          _ = 1 := he
      rw [hmul1, ENNReal.ofReal_one]
    · fun_prop
    · fun_prop
  rw [hrecover ρ₁ hρ₁_supp, hrecover ρ₂ hρ₂_supp, hν_eq]

end IsingWeakFieldParticles
