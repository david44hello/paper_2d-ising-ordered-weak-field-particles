-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Recovering a continuous representative of the momentum density -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real FourierTransform
open scoped ContDiff SchwartzMap FourierTransform
namespace IsingWeakFieldParticles.Recovery

lemma flip (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf hg

lemma flipInv (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x * g x) = ∫ x, f x * 𝓕⁻ g x := by
  have he : (-innerₗ ℝ).flip = -(innerₗ ℝ).flip := rfl
  simpa [he] using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := -innerₗ ℝ) continuous_fourierChar
      continuous_inner.neg hf hg

lemma recover_ae {f : ℝ → ℂ} (hf : Integrable f) (hi : Integrable (𝓕⁻ f)) :
    f =ᵐ[volume] 𝓕 (𝓕⁻ f) := by
  have hc : Continuous (𝓕 (𝓕⁻ f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hc.locallyIntegrable ?_
  intro g hg hs
  let h : ℝ → ℂ := fun x => (g x : ℂ)
  have hh : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp hg
  have hhs : HasCompactSupport h := hs.comp_left (show Complex.ofReal 0 = 0 by simp)
  let ψ := hhs.toSchwartzMap hh
  have hfi : Integrable (𝓕 h) := (𝓕 ψ).integrable
  have hhi : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhs
  simp only [Complex.real_smul]
  change (∫ x, h x * f x) = ∫ x, h x * 𝓕 (𝓕⁻ f) x
  rw [← flip h _ hhi hi, ← flipInv _ f hfi hf, hh.continuous.fourierInv_fourier_eq hhi hfi]

theorem recover {f corr : ℝ → ℂ} (hf : Integrable f) (hc : Integrable corr)
    (he : ∀ x, corr (2 * Real.pi * x) = 𝓕⁻ f x) :
    ∃ G : ℝ → ℂ, Continuous G ∧ G 0 = ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ a, corr a) ∧
      f =ᵐ[volume] G := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi : Integrable (𝓕⁻ f) := by
    rw [← funext he]
    exact (integrable_comp_mul_left_iff corr hp.ne').mpr hc
  refine ⟨𝓕 (𝓕⁻ f), VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi, ?_, recover_ae hf hi⟩
  rw [Real.fourier_eq', ← funext he]
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  rw [Measure.integral_comp_mul_left, Complex.real_smul]
  simp [one_div]

end IsingWeakFieldParticles.Recovery
