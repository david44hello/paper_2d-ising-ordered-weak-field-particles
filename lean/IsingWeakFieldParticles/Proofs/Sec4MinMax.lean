-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.Sec4MinMaxCore
public import IsingWeakFieldParticles.Proofs.Sec4AiryBound
public import IsingWeakFieldParticles.Proofs.Sec4WavePackets

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real InnerProductSpace

namespace IsingWeakFieldParticles

/-- **Theorem 4.1 (`trial:main`):**
(i) For every `n ≥ 1` and `ε > 0`, there is `u_0 > 0` such that for `0 < u ≤ u_0` there are at
least `n` particles (counted with multiplicity) with masses below `μ + (λ_n + ε) u^{2/3}`
(and in particular `μ ≤ m(u) ≤ μ + (λ_1 + ε) u^{2/3}`).
(ii) For `μ ≤ a < b ≤ 2 μ`, there are `c, u_0 > 0` such that for `0 < u ≤ u_0` there are at
least `⌈c / u⌉` particles (counted with multiplicity) with masses in `(a, b)`. -/
theorem thm_4_1 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
      ∃ u0 : ℝ, 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
        (n : ℕ∞) ≤ particleCountWithMult (inp.specU u)
          (Set.Ioo 0 (mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ))) ∧
        (n = 1 → mu ≤ massGap (inp.specU u) ∧
          massGap (inp.specU u) ≤ mu + (airyLevel 1 + ε) * u ^ (2 / 3 : ℝ))) ∧
    (∀ a b : ℝ, mu ≤ a → a < b → b ≤ 2 * mu →
      ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
        ((Nat.ceil (c / u) : ℕ) : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo a b)) :=
  ⟨fun n ε hn hε => thm_4_1_part_i inp n ε hn hε,
   fun a b ha hab hb => thm_4_1_part_ii inp a b ha hab hb⟩

end IsingWeakFieldParticles
