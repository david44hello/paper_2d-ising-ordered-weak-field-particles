-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec3Bridges

/-! # Field projections onto the mass spectrum -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
open MeasureTheory Set
open scoped Real ENNReal ContDiff
namespace IsingWeakFieldParticles

namespace FieldSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {M : SpectralFamily H} {ρ : Measure ℝ}

def mass (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 - z.2 ^ 2)

lemma mass_shell (s p : ℝ) (hs : 0 ≤ s) : mass (omegaDisp s p,p) = s := by
  simp only [mass,omegaDisp,Real.sq_sqrt (by positivity : 0 ≤ s^2+p^2),
    add_sub_cancel_right,Real.sqrt_sq hs]

lemma weight_meas {f : ℝ × ℝ → ℝ} (hf : Measurable f) : Measurable (packetWeight f) := by
  have h : Measurable (fun z : (ℝ × ℝ) × ℝ × ℝ =>
      (f z.2 : ℂ) * Complex.exp (-(z.2.1:ℂ)*(z.1.1:ℂ) +
        Complex.I*(z.1.2:ℂ)*(z.2.2:ℂ))) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.norm.pow_const 2

lemma projected (F : FieldSpectrum M ρ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (ht : ∀ q, f q ≠ 0 → 0 < q.1)
    (D : Set ℝ) (hD : MeasurableSet D) (hd : D ⊆ Ioi 0) :
    (∫⁻ s in D, ENNReal.ofReal (klWeight f s) ∂ρ) ≤
      ∫⁻ p, M.specMeas (F.wave f p) D := by
  let A := mass ⁻¹' D
  have ha : MeasurableSet A := hD.preimage (by unfold mass; fun_prop)
  have he (p : ℝ) : M.specMeas (F.wave f p) D =
      M.specMeas (F.wave f p) {s | (omegaDisp s p,p) ∈ A} := by
    apply measure_congr
    have hs : ∀ᵐ s ∂(M.specMeas (F.wave f p)), 0 ≤ s := by
      rw [ae_iff]
      simpa only [not_le,Iio_def] using M.specMeas_Iio_zero (F.wave f p)
    filter_upwards [hs] with s hs'
    simp [A,mass_shell s p hs']
  simp_rw [he]
  rw [F.joint f hf hcs ht A ha,← lintegral_indicator ha,
      F.shells _ ((weight_meas hf.continuous.measurable).ennreal_ofReal.indicator ha),
      ← lintegral_indicator hD]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ D
  · rw [indicator_of_mem hs]
    have hm (p : ℝ) : (omegaDisp s p,p) ∈ A := by
      simpa only [A,mem_preimage,mass_shell s p (le_of_lt (hd hs))] using hs
    simp_rw [indicator_of_mem (hm _)]
    unfold klWeight
    have bound (g : ℝ → ℝ) (h : ∀ x, 0 ≤ g x) :
        ENNReal.ofReal (∫ x, g x) ≤ ∫⁻ x, ENNReal.ofReal (g x) := by
      by_cases hi : Integrable g
      · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h)).le
      · simp [integral_undef hi]
    refine (bound _ (fun _ => by unfold omegaDisp; positivity)).trans ?_
    exact lintegral_mono fun p => le_of_eq (ENNReal.ofReal_mul (by unfold omegaDisp; positivity))
  · rw [indicator_of_notMem hs]
    exact bot_le

lemma zero_wave (F : FieldSpectrum M ρ) {D : Set ℝ} (hD : MeasurableSet D)
    (hz : M.proj D = 0) (f : ℝ × ℝ → ℝ) :
    (∫⁻ p, M.specMeas (F.wave f p) D) = 0 := by
  simp [M.specMeas_apply _ _ hD,hz]

theorem support (F : FieldSpectrum M ρ) :
    (∀ D : Set ℝ, MeasurableSet D → D ⊆ Ioi 0 → M.proj D = 0 → ρ D = 0) ∧
    (∀ s : ℝ, 0 < s → 0 < ρ {s} → s ∈ massSpec M ∧ M.proj {s} ≠ 0 ∧ F.visible s) := by
  have hv := F.projected posTimeTest posTimeTest_smooth posTimeTest_hasCompactSupport posTimeTest_support_pos
  constructor
  · intro D hD hD_pos hzero
    have hspec0 := le_bot_iff.mp ((hv D hD hD_pos).trans_eq (F.zero_wave hD hzero _))
    have hmeas : AEMeasurable (fun s : ℝ => ENNReal.ofReal (klWeight posTimeTest s)) (ρ.restrict D) := by
      have hm : Measurable (klWeight posTimeTest) := by
        unfold klWeight
        have hinner : Measurable (fun p : ℝ × ℝ =>
            (1 / (4 * Real.pi * omegaDisp p.1 p.2)) *
              ‖∫ q : ℝ × ℝ, (posTimeTest q : ℂ) *
                Complex.exp (-(q.1 : ℂ) * (omegaDisp p.1 p.2 : ℂ) + Complex.I * (p.2 : ℂ) * (q.2 : ℂ))‖ ^ 2) := by
          have hq : Measurable (fun p : ℝ × ℝ =>
              ∫ q : ℝ × ℝ, (posTimeTest q : ℂ) *
                Complex.exp (-(q.1 : ℂ) * (omegaDisp p.1 p.2 : ℂ) + Complex.I * (p.2 : ℂ) * (q.2 : ℂ))) := by
            have hjoint : Measurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
                (posTimeTest pq.2 : ℂ) *
                  Complex.exp (-(pq.2.1 : ℂ) * (omegaDisp pq.1.1 pq.1.2 : ℂ) +
                    Complex.I * (pq.1.2 : ℂ) * (pq.2.2 : ℂ))) := by
              have hpt : Measurable posTimeTest := posTimeTest_smooth.continuous.measurable
              unfold omegaDisp
              fun_prop
            exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
          have hom : Measurable (fun p : ℝ × ℝ => omegaDisp p.1 p.2) := by unfold omegaDisp; fun_prop
          exact (measurable_const.div (measurable_const.mul hom)).mul (hq.norm.pow_const 2)
        exact (hinner.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
      exact hm.ennreal_ofReal.aemeasurable
    have hae0 := (lintegral_eq_zero_iff' hmeas).mp hspec0
    have hae_pos : ∀ᵐ s ∂(ρ.restrict D), ENNReal.ofReal (klWeight posTimeTest s) ≠ 0 := by
      filter_upwards [ae_restrict_mem hD] with s hs
      exact (ENNReal.ofReal_pos.mpr (klWeight_posTimeTest_pos (hD_pos hs))).ne'
    have hae_false : ∀ᵐ s ∂(ρ.restrict D), False := by
      filter_upwards [hae0, hae_pos] with s h0 hne
      exact hne h0
    rw [ae_iff] at hae_false
    simpa [Measure.restrict_apply_univ] using hae_false
  · intro s hs hρs
    have hsub : ({s} : Set ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.singleton_subset_iff.mpr hs
    have hspec := hv {s} (measurableSet_singleton s) hsub
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac] at hspec
    have hw_pos : 0 < ENNReal.ofReal (klWeight posTimeTest s) :=
      ENNReal.ofReal_pos.mpr (klWeight_posTimeTest_pos hs)
    have hpos := lt_of_lt_of_le (ENNReal.mul_pos hρs.ne' hw_pos.ne') hspec
    have hproj_ne : M.proj {s} ≠ 0 :=
      fun hz => hpos.ne' (F.zero_wave (measurableSet_singleton s) hz _)
    refine ⟨?_,hproj_ne,posTimeTest,posTimeTest_smooth,posTimeTest_hasCompactSupport,
      posTimeTest_support_pos,hpos⟩
    intro ε hε hIoo0
    apply hproj_ne
    have hsub_Ioo : ({s} : Set ℝ) ⊆ Set.Ioo (s - ε) (s + ε) :=
      Set.singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
    rw [← Set.inter_eq_left.mpr hsub_Ioo,
      M.proj_inter _ _ (measurableSet_singleton s) measurableSet_Ioo, hIoo0,
      ContinuousLinearMap.comp_zero]

end FieldSpectrum
end IsingWeakFieldParticles
