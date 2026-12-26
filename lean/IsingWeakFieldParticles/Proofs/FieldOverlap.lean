-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.FieldOverlap
public import IsingWeakFieldParticles.Proofs.Sec3Field

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ContDiff InnerProductSpace ENNReal

namespace IsingWeakFieldParticles

/-- Pull the mass shell back to the joint spectrum. The vacuum term
vanishes there. Projecting the field vector itself gives the witness. -/
theorem vacuumOverlap_of_visible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (inp : PublishedBreakupInputs H)
    {u s : ℝ} (hs : 0 < s) (h : inp.visible u s) : inp.vacuumOverlap u s := by
  obtain ⟨hu, f, hf, hc, ht, hpos⟩ := h
  refine ⟨hu, f, hf, hc, ht, hpos, ?_⟩
  intro K _ _ _ Ω XΩ J _hΩ idem adj vac law
  let A : Set (ℝ × ℝ) := {z | FieldSpectrum.mass z = s}
  have hA : MeasurableSet A :=
    (measurableSet_singleton s).preimage (by unfold FieldSpectrum.mass; fun_prop)
  have hz : (0, 0) ∉ A := by
    simp [A, FieldSpectrum.mass, hs.ne]
  have hp (p : ℝ) : (inp.specU u).specMeas ((inp.fields u hu).wave f p) {s} =
      (inp.specU u).specMeas ((inp.fields u hu).wave f p)
        {r | (omegaDisp r p, p) ∈ A} := by
    apply measure_congr
    have hr : ∀ᵐ r ∂((inp.specU u).specMeas ((inp.fields u hu).wave f p)), 0 ≤ r := by
      rw [ae_iff]
      simpa only [not_le, Iio_def] using
        (inp.specU u).specMeas_Iio_zero ((inp.fields u hu).wave f p)
    filter_upwards [hr] with r hr'
    simp [A, FieldSpectrum.mass_shell r p hr']
  simp_rw [hp] at hpos
  rw [(inp.fields u hu).joint f hf hc ht A hA, ← law f hf hc ht A hA,
    map_sub, map_smul, vac A hA hz, smul_zero, sub_zero] at hpos
  have hne : J A (XΩ f) ≠ 0 := by
    intro e
    simp [e] at hpos
  refine ⟨J A (XΩ f), idem A hA _, ?_, ?_⟩
  · rw [adj A hA, vac A hA hz, inner_zero_right]
  · intro he
    have hinner := adj A hA (J A (XΩ f)) (XΩ f)
    rw [idem A hA, he] at hinner
    exact hne (inner_self_eq_zero.mp hinner.symm)

end IsingWeakFieldParticles
end
