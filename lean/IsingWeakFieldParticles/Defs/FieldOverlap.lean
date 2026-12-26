-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ContDiff InnerProductSpace ENNReal

namespace IsingWeakFieldParticles

/-- Positive projected weight and a vacuum-to-particle matrix element.
For the same positive-time test, in every Hilbert realization (K : Type) with a unit
vacuum, orthogonal projections on measurable energy–momentum sets that annihilate
the vacuum away from the origin, and the stated centered joint
spectral law, some vector in the positive mass subspace has nonzero inner
product with the field applied to the vacuum. Only the action of the
smeared field on the vacuum is needed. The projection family acts in
energy and momentum, before passage to the mass variable. -/
def PublishedBreakupInputs.vacuumOverlap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (inp : PublishedBreakupInputs H)
    (u s : ℝ) : Prop :=
  ∃ (hu : 0 < u) (f : ℝ × ℝ → ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ q, f q ≠ 0 → 0 < q.1) ∧
    0 < (∫⁻ p, (inp.specU u).specMeas ((inp.fields u hu).wave f p) {s}) ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (Ω : K) (XΩ : (ℝ × ℝ → ℝ) → K) (J : Set (ℝ × ℝ) → (K →L[ℂ] K)),
      ‖Ω‖ = 1 →
      (∀ A, MeasurableSet A → ∀ v, J A (J A v) = J A v) →
      (∀ A, MeasurableSet A → ∀ v w, ⟪J A v, w⟫_ℂ = ⟪v, J A w⟫_ℂ) →
      (∀ A, MeasurableSet A → (0, 0) ∉ A → J A Ω = 0) →
      (∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        (∀ q, g q ≠ 0 → 0 < q.1) → ∀ A, MeasurableSet A →
          ENNReal.ofReal (‖J A (XΩ g - ⟪Ω, XΩ g⟫_ℂ • Ω)‖ ^ 2) =
            ∫⁻ z in A, ENNReal.ofReal (packetWeight g z) ∂(inp.fields u hu).bare) →
      ∃ v : K, J {z | Real.sqrt (z.1 ^ 2 - z.2 ^ 2) = s} v = v ∧
        ⟪v, Ω⟫_ℂ = 0 ∧ ⟪v, XΩ f⟫_ℂ ≠ 0

end IsingWeakFieldParticles
end
