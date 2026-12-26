-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Defs.FieldOverlap
public import IsingWeakFieldParticles.Proofs.FieldOverlap
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField
public import IsingWeakFieldParticles.Proofs.Sec3Breakup
public import IsingWeakFieldParticles.Proofs.Sec3Rate
public import IsingWeakFieldParticles.Proofs.Sec4TrialField
public import IsingWeakFieldParticles.Proofs.Sec4MinMax
public import IsingWeakFieldParticles.Proofs.MainTheorem

/-!
# Paper Statements for "Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit" (v1)

One-to-one public declaration interface covering all 17 numbered results of v1 of the paper
(Main Theorem 1.1 with all 5 parts, Corollaries 1.2 and 3.2, Propositions 2.1, 2.2, 4.2,
Theorems 3.5, 4.1 and Lemmas 2.3, 2.4, 2.5, 3.1, 3.3, 3.4, 4.3, 4.4, 4.5).

The hypotheses bundled in the three input structures are stated in Defs.Basic.
They include spectral reconstruction, the positive-field smeared limit, the
joint spectral representation and the large-distance disordered pair asymptotic.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles.Paper

/-- **Theorem 1.1 (Breakup of the cut, `thm:N1`).**
Given `inp : PublishedTrialInputs 𝔥` on a complex Hilbert fiber space, including
the diagonal expansion, general row and spectral data, positive-field convergence,
duality, dual pair limits and variational inputs, the following conclusions hold.
(i) For every `u > 0`, `m(u) > μ = 8` strictly; on `[0, 2 μ]` the mass spectrum on `ℋ ⊖ ℂΩ`
consists of finitely many eigenvalues of finite multiplicity; `ρ_u` is a finite sum of point
masses on `[0, 2 μ]` with `ρ_u([0, μ]) = 0`; each atom of `ρ_u` in `(μ, 2 μ]` belongs to at
least one stable particle with positive projected field weight. In every Hilbert realization
(K : Type) with a unit vacuum, orthogonal energy–momentum projections that annihilate
the vacuum away from the origin, and the centered joint spectral law,
the field has a nonzero matrix element at that mass.
(ii) `m(u) → μ` as `u → 0⁺`.
(iii) For every `μ ≤ a < b ≤ 2 μ`, the number of distinct atoms of `ρ_u` in `(a, b)` tends to `∞`
and `sup_{s ∈ (a, b)} ρ_u({s}) → 0` as `u → 0⁺`.
(iv) For every `μ ≤ a < b ≤ 2 μ`, there exist `c, u_0 > 0` such that for `0 < u ≤ u_0`,
`ρ_u` has at least `⌈c log(1/u)⌉` distinct atoms in `(a, b)` and there are at least `⌈c / u⌉`
stable particles in `(a, b)` counted with multiplicity.
(v) For every natural `n ≥ 1` and `ε > 0`, eventually as `u → 0⁺`,
`u^{-2/3} (m_n(u) - μ) ≤ z_n (2 M_0)^{2/3} / κ^{1/3} + ε`. -/
theorem theorem_1_1 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    (∀ u : ℝ, 0 < u →
      mu < massGap (inp.specU u) ∧
      HasFinitePointSpectrumOn (inp.specU u) (Set.Icc 0 (2 * mu)) ∧
      IsFiniteAtomicOn (inp.rhoU u) (Set.Icc 0 (2 * mu)) ∧
      inp.rhoU u (Set.Icc 0 mu) = 0 ∧
      (∀ s ∈ Set.Ioc mu (2 * mu), 0 < inp.rhoU u {s} →
        s ∈ massSpec (inp.specU u) ∧ (inp.specU u).proj {s} ≠ 0 ∧ inp.visible u s ∧
        inp.toPublishedBreakupInputs.vacuumOverlap u s)) ∧
    Tendsto (fun u : ℝ => massGap (inp.specU u)) (𝓝[>] (0 : ℝ)) (𝓝 mu) ∧
    (∀ a b : ℝ, mu ≤ a → a < b → b ≤ 2 * mu →
      Tendsto (fun u : ℝ => atomCount (inp.rhoU u) (Set.Ioo a b)) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) ∧
      Tendsto (fun u : ℝ => ⨆ s : Set.Ioo a b, (inp.rhoU u {s.1}).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) ∧
    (∀ a b : ℝ, mu ≤ a → a < b → b ≤ 2 * mu →
      ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
        ((Nat.ceil (c * Real.log (1 / u)) : ℕ) : ℕ∞) ≤ atomCount (inp.rhoU u) (Set.Ioo a b) ∧
        ((Nat.ceil (c / u) : ℕ) : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo a b)) ∧
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ),
      u ^ (-(2 / 3 : ℝ)) * (nthParticleMass (inp.specU u) n - mu) ≤ airyLevel n + ε) := by
  have main := thm_1_1 inp
  refine ⟨?_, main.2⟩
  intro u hu
  obtain ⟨gap, finite, atomic, zero, atoms⟩ := main.1 u hu
  refine ⟨gap, finite, atomic, zero, ?_⟩
  intro s hs ha
  obtain ⟨mem, proj, vis⟩ := atoms s hs ha
  have hpos : 0 < s := lt_trans (show (0 : ℝ) < mu by norm_num [mu, kappa]) hs.1
  exact ⟨mem, proj, vis, vacuumOverlap_of_visible inp.toPublishedBreakupInputs hpos vis⟩

/-- **Corollary 1.2 (`cor:N`).**
Under `inp : PublishedBreakupInputs 𝔥` on a complex Hilbert fiber space `𝔥`, for every `N : ℕ`
there exists `u_N > 0` such that for all `0 < u < u_N`, `ρ_u` has strictly more than `N` distinct
atoms in `(μ, 2 μ)`, each belonging to a stable particle created from the vacuum by the field
with mass strictly below the two-particle threshold `2 m(u)`. The matrix element is nonzero
in every Hilbert realization (K : Type) with a unit vacuum, orthogonal energy–momentum
projections that annihilate it away from the origin, and the centered joint law. -/
theorem corollary_1_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) (N : ℕ) :
    ∃ uN : ℝ, 0 < uN ∧ ∀ u : ℝ, 0 < u → u < uN →
      ((N : ℕ∞) < atomCount (inp.rhoU u) (Set.Ioo mu (2 * mu))) ∧
      (∀ s ∈ atomSet (inp.rhoU u) (Set.Ioo mu (2 * mu)),
        s ∈ massSpec (inp.specU u) ∧ (inp.specU u).proj {s} ≠ 0 ∧ inp.visible u s ∧
        inp.vacuumOverlap u s ∧ s < 2 * massGap (inp.specU u)) := by
  obtain ⟨uN, hN, small⟩ := cor_1_2 inp N
  refine ⟨uN, hN, ?_⟩
  intro u hu hsmall
  obtain ⟨count, atoms⟩ := small u hu hsmall
  refine ⟨count, ?_⟩
  intro s hs
  obtain ⟨mem, proj, vis, below⟩ := atoms s hs
  have hpos : 0 < s := lt_trans (show (0 : ℝ) < mu by norm_num [mu, kappa]) hs.1.1
  exact ⟨mem, proj, vis, vacuumOverlap_of_visible inp hpos vis, below⟩

/-- **Proposition 2.1 (`zero:pair`).** Under `inp : PublishedZeroFieldInputs`, establishes the
magnetization limit `M_0`, the covariance limit for every nonzero scaled displacement, the Källén–Lehmann spectral measure `ρ_0` on `[μ, ∞)` with density
`rho0Density` on `[μ, 2 μ]`, the uniform lattice bound (2.1), and the continuum decay
`G_0(r) ≤ C r^{-2} e^{-μ r}` and `G_0(r) ≤ C e^{-μ r}` for `r ≥ 1`. -/
theorem proposition_2_1 (inp : PublishedZeroFieldInputs) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * m0Lat R) atTop (𝓝 M0) ∧
    (∀ x : ℝ × ℝ, x ≠ (0,0) → ∀ xR : ℕ → Site,
      Tendsto (fun R : ℕ => ((xR R).1 : ℝ) / (R:ℝ)) atTop (𝓝 x.1) →
      Tendsto (fun R : ℕ => ((xR R).2 : ℝ) / (R:ℝ)) atTop (𝓝 x.2) →
      Tendsto (fun R : ℕ => (R:ℝ)^(1/4:ℝ) * cov0Lat R (xR R)) atTop
        (𝓝 (inp.G0Radial (Real.sqrt (x.1^2+x.2^2))))) ∧
    (∃ ρ0 : Measure ℝ,
      ρ0 (Set.Iio mu) = 0 ∧
      (∀ r : ℝ, 0 < r →
        Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0 ∧
        inp.G0Radial r = klTransform ρ0 r) ∧
      ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (R : ℕ) (y : Site), 1 ≤ R → y ≠ (0, 0) →
        (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R y ≤
          C * ((R : ℝ) / siteNorm y) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm y / (R : ℝ))) ∧
      (∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ C * r ^ (-2 : ℝ) * Real.exp (-mu * r)) ∧
      (∀ r : ℝ, 1 ≤ r → inp.G0Radial r ≤ C * Real.exp (-mu * r))) :=
  ⟨(prop_2_1 inp).1,cim_scaling_limit_thm inp,(prop_2_1 inp).2⟩

/-- **Proposition 2.2 (`zero:jump`).** Under `inp : PublishedBreakupInputs 𝔥` and `u ≥ 0`,
`G_0` is integrable on `ℝ²` and `0 ≤ M_u - M_0 ≤ u ∫_{ℝ²} G_0(|x|) dx`. -/
theorem proposition_2_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x : ℝ × ℝ => inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) ∧
    0 ≤ inp.Mu u - M0 ∧
    inp.Mu u - M0 ≤ u * (∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) :=
  prop_2_2 inp hu

/-- **Lemma 2.3 (`zero:diag`).** Given plus-state clustering and the uncentered diagonal
expansion of Witte and Forrester in `inp : PublishedZeroFieldInputs`, for `R ≥ 1`, `N ≥ 1`,
`m_{R,0}^2 = (1 - k_lat^2)^{1/4}` and `γ_N = m_{R,0}^2 ∑_{j≥1} e_j(N)` with
`0 ≤ e_j(N) ≤ e_1(N)^j / j!` and `e_1(N) = e1Diag R N`. -/
theorem lemma_2_3 (inp : PublishedZeroFieldInputs) (R N : ℕ) (hR : 1 ≤ R) (hN : 1 ≤ N) :
    m0Lat R ^ 2 = (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) ∧
    ∃ e : ℕ → ℝ,
      e 0 = 0 ∧
      e 1 = e1Diag R N ∧
      (∀ j : ℕ, 1 ≤ j → 0 ≤ e j ∧ e j ≤ e1Diag R N ^ j / (Nat.factorial j : ℝ)) ∧
      Summable e ∧
      cov0Lat R (N, N) = m0Lat R ^ 2 * ∑' j : ℕ, e j :=
  lem_2_3 inp R N hR hN

/-- **Lemma 2.4 (`zero:scale`).** Unconditional scaling bound and limit for `e_1(N)`:
`κ_R → 4`, `e_1(N) ≤ E(κ_R, (N - 1/2) a_R)` (`R, N ≥ 1`), and `e_1(N_R) → E(4, r)` as
`N_R a_R → r > 0`. -/
theorem lemma_2_4 :
    Tendsto kappaR atTop (𝓝 kappa) ∧
    (∀ R N : ℕ, 1 ≤ R → 1 ≤ N →
      e1Diag R N ≤ twoWallE (kappaR R) (((N : ℝ) - 1 / 2) * aScale R)) ∧
    (∀ (r : ℝ), 0 < r → ∀ (NR : ℕ → ℕ),
      Tendsto (fun R : ℕ => (NR R : ℝ) * aScale R) atTop (𝓝 r) →
      Tendsto (fun R : ℕ => e1Diag R (NR R)) atTop (𝓝 (twoWallE kappa r))) :=
  lem_2_4

/-- **Lemma 2.5 (`zero:twowalls`).** Unconditional Källén–Lehmann representation and decay bound
`E(κv, r) ≤ C r^{-2} e^{-2 κv r}` (`r ≥ 1/2`) for `κv > 0`. -/
theorem lemma_2_5 {κv : ℝ} (hκ : 0 < κv) :
    (∀ r : ℝ, 0 < r →
      twoWallE κv r =
        ∫ s in Set.Ici (2 * κv),
          (1 / (2 * Real.pi)) * besselK0 (s * r) *
            ((2 / Real.pi) * (Real.sqrt (s ^ 2 - (2 * κv) ^ 2) / s ^ 2))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 / 2 ≤ r →
      twoWallE κv r ≤ C * r ^ (-2 : ℝ) * Real.exp (-(2 * κv) * r)) :=
  lem_2_5 hκ

/-- **Lemma 3.1 (`brk:two`).** Unconditional proof from `FoundationA.State` (GHS and Griffiths II
in the infinite-volume planar Ising plus state): for all `R ≥ 1`, `u ≥ 0`,
`0 ≤ Cov_{R,0}(σ_x, σ_y) - Cov_{R,u}(σ_x, σ_y) ≤ m_{R,u}^2 - m_{R,0}^2`. -/
theorem lemma_3_1 (R : ℕ) (hR : 1 ≤ R) (x y : Site) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ covLat R 0 x y - covLat R u x y ∧
    covLat R 0 x y - covLat R u x y ≤ mLat R u ^ 2 - mLat R 0 ^ 2 :=
  lem_3_1 R hR x y hu

/-- **Corollary 3.2 (`brk:close`).** Under `inp : PublishedBreakupInputs 𝔥`, for `u > 0`, `r > 0`,
`0 ≤ G_0(r) - G_u(r) ≤ M_u^2 - M_0^2`, and `sup_{r > 0} |G_u(r) - G_0(r)| → 0` as `u → 0⁺`. -/
theorem corollary_3_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) :
    (∀ u r : ℝ, 0 < u → 0 < r →
      0 ≤ inp.G0Radial r - inp.Gu u r ∧
      inp.G0Radial r - inp.Gu u r ≤ inp.Mu u ^ 2 - M0 ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ∀ r : ℝ, 0 < r →
      |inp.Gu u r - inp.G0Radial r| < ε) :=
  cor_3_2 inp

/-- **Lemma 3.3 (`brk:gap`).** Under `inp : PublishedBreakupInputs 𝔥` and `u > 0`,
the energy and mass spectral projections below μ vanish and the mass spectrum lies in [μ,∞). -/
theorem lemma_3_3 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 < u) :
    (∀ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (d : LocalGap.Reconstruction K betaScale u (inp.Gu u) (inp.specU u)), d.E (Set.Iio mu) = 0) ∧
    (inp.specU u).proj (Set.Iio mu) = 0 ∧ massSpec (inp.specU u) ⊆ Set.Ici mu :=
  ⟨fun K _ _ d => energy_3_3 inp hu K d,lem_3_3 inp hu⟩

/-- **Lemma 3.4 (`brk:vague`).** Under `inp : PublishedBreakupInputs 𝔥` and the zero-field
measure `ρ_0` on `[μ, ∞)` representing `G_0`, `ρ_u → ρ_0` vaguely on `[μ, ∞)` as `u → 0⁺`. -/
theorem lemma_3_4 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {ρ0 : Measure ℝ}
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hρ0_kl : ∀ r : ℝ, 0 < r →
      Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0 ∧
      inp.G0Radial r = klTransform ρ0 r) :
    VaguelyConvergesOn inp.rhoU ρ0 (Set.Ici mu) :=
  lem_3_4 inp hρ0_supp hρ0_kl

/-- **Theorem 3.5 (`rate:main`).** Under `inp : PublishedBreakupInputs 𝔥` and `μ ≤ a < b ≤ 2 μ`,
there exist `c, u_0 > 0` such that for `0 < u ≤ u_0`, `ρ_u` has at least `⌈c log(1/u)⌉` distinct
atoms in `(a, b)`. -/
theorem theorem_3_5 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {a b : ℝ} (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu) :
    ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
      ((Nat.ceil (c * Real.log (1 / u)) : ℕ) : ℕ∞) ≤ atomCount (inp.rhoU u) (Set.Ioo a b) :=
  thm_3_5 inp ha hab hb

/-- **Theorem 4.1 (`trial:main`).** Given `PublishedTrialInputs 𝔥` on a complex Hilbert space, for each
natural n ≥ 1 and ε > 0, at least n particles counted with multiplicity have masses below
μ + (λₙ + ε)u^(2/3) for sufficiently small positive u. For n = 1 the mass gap is
at least μ and at most this threshold. For μ ≤ a < b ≤ 2μ there exist c > 0
and u₀ > 0 giving at least ⌈c/u⌉ particles counted with multiplicity in (a,b) for 0 < u ≤ u₀. -/
theorem theorem_4_1 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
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
  thm_4_1 inp

/-- **Proposition 4.2 (`trial:field`).** Given `PublishedTrialInputs 𝔥` and b ≥ 1,
for T ≥ 2, lengths at least one, both endpoint shifts at most bT in absolute value,
0 < u ≤ 1, uT² ≤ c₀ and u|S| ≤ 1, the error in the first-order trapezoid estimate
is at most C(uT² + u²|S|²) Q₀ uniformly for lengths up to r₁ and all sufficiently large R. -/
theorem proposition_4_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {b : ℝ} (hb : 1 ≤ b) :
    ∃ C c0 : ℝ, 0 < C ∧ 0 < c0 ∧
      ∀ (T r₁ u : ℝ),
        2 ≤ T → 1 ≤ r₁ →
        0 < u → u ≤ 1 → u * T ^ 2 ≤ c0 →
        ∀ᶠ (R : ℕ) in atTop, ∀ (r r' a : ℝ),
          1 ≤ r → r ≤ r₁ → 1 ≤ r' → r' ≤ r₁ →
          |a - (r' - r) / 2| ≤ b * T → |a + (r' - r) / 2| ≤ b * T →
          u * trapezoidArea T r r' ≤ 1 →
          |qTrapezoid R u T r r' a -
            (1 - 2 * u * M0 * trapezoidArea T r r') * qTrapezoid R 0 T r r' a| ≤
            C * (u * T ^ 2 + u ^ 2 * trapezoidArea T r r' ^ 2) * qTrapezoid R 0 T r r' a :=
  prop_4_2_uniform inp hb

/-- **Lemma 4.3 (`trial:influence`).** Given `PublishedTrialInputs 𝔥`, for sufficiently
large R, 0 ≤ v ≤ 1, T ≥ 2, both lengths at least one and d(x) ≥ 2, the spin shift is at
most C exp(−ν d(x)) / q(v) in absolute value. The proof uses reflection, the lattice
covariance estimate, duality and the Gaussian upper bound for dual spin products. -/
theorem lemma_4_3 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
      ∀ᶠ R : ℕ in atTop, ∀ (v T r r' a : ℝ) (x : Site),
        1 ≤ R → 0 ≤ v → v ≤ 1 → 2 ≤ T → 1 ≤ r → 1 ≤ r' → 2 ≤ sideDist R T r r' a x →
        |siteSpinShift R v T r r' a x| ≤
          (C / qLines R v T r r' a) * Real.exp (-ν * sideDist R T r r' a x) :=
  lem_4_3 inp

/-- **Lemma 4.4 (`trial:matrix`).** For T ≥ 2, u > 0, r₀ ≥ CT, r₀ ≤ r₁ and
uT², uTr₁ ≤ c₀, approximate the matrix element of continuous tests supported
in [r₀,r₁]. Given the general row, spectral and dual data in `PublishedTrialInputs`,
the proof constructs the common sequence in (4.6), estimates the covariance of the
side lines and passes the Schur estimates to the limit by dominated convergence. -/
theorem lemma_4_4 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    ∃ C c0 : ℝ, 0 < C ∧ 0 < c0 ∧
      ∀ (T : ℕ) (u r0 r1 : ℝ) (f g : ℝ → ℂ),
        2 ≤ T → 0 < u → C * (T : ℝ) ≤ r0 → r0 ≤ r1 →
        u * (T : ℝ) ^ 2 ≤ c0 → u * (T : ℝ) * r1 ≤ c0 →
        Continuous f → (∀ r, r ∉ Set.Icc r0 r1 → f r = 0) →
        Continuous g → (∀ r, r ∉ Set.Icc r0 r1 → g r = 0) →
        ‖inp.trialForm u T f g -
          (inp.opAT T f g - ((u * M0 * (T : ℝ) : ℝ) : ℂ) * inp.opATWeight T f g)‖ ≤
          C * ((u * (T : ℝ) ^ 2 + u ^ 2 * (T : ℝ) ^ 2 * r1 ^ 2) * Real.exp (-2 * kappa * (T : ℝ)) +
            Real.exp (-5 * kappa * (T : ℝ))) *
          Real.sqrt (∫ r : ℝ, ‖f r‖ ^ 2) * Real.sqrt (∫ r : ℝ, ‖g r‖ ^ 2) :=
  lem_4_4 inp

/-- **Lemma 4.5 (`trial:minmax`).** Under `inp : PublishedTrialInputs 𝔥`, `u > 0`, `r₁ ≥ 1`,
`E > 0`, `t ≥ 1`, and a continuous basis supported in `[1, r₁]`, proves both spectral-subspace
dimension lower bounds (i) and (ii). -/
theorem lemma_4_5 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {u r₁ E : ℝ} (hu : 0 < u) (hr₁ : 1 ≤ r₁) (hE : 0 < E)
    {t n : ℕ} (ht : 1 ≤ t) (basis : Fin n → (ℝ → ℂ))
    (hbasis : ∀ i, Continuous (basis i) ∧ ∀ r, r ∉ Set.Icc (1 : ℝ) r₁ → basis i r = 0) :
    ((∀ c : Fin n → ℂ, c ≠ 0 →
        let f : ℝ → ℂ := fun r => ∑ i, c i * basis i r
        Real.exp (-E) * (inp.trialForm u (2 * t) f f).re < (inp.trialForm u (2 * t + 1) f f).re) →
      (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo 0 E)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ c : Fin n → ℂ, c ≠ 0 →
        let f : ℝ → ℂ := fun r => ∑ i, c i * basis i r
        (inp.trialForm u (2 * t + 2) f f).re -
          2 * Real.exp (-E) * (inp.trialForm u (2 * t + 1) f f).re +
          Real.exp (-2 * E) * (inp.trialForm u (2 * t) f f).re <
          ε ^ 2 * (inp.trialForm u (2 * t) f f).re) →
      (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) {s : ℝ | |Real.exp (-s) - Real.exp (-E)| ≤ 2 * ε}) :=
  lem_4_5 inp hu hr₁ hE ht basis hbasis

end IsingWeakFieldParticles.Paper
