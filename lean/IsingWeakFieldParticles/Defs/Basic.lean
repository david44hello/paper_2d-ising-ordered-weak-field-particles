-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import FoundationA.Planar
public import PartTwoCore.Definitions
public import Mathlib.Analysis.Fourier.FourierTransform
public import FoundationA.Dominators
public import PartTwoCore.Spectral.Decay
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Instances.ENat

/-!
# Core Definitions and Published Inputs for Weak-Field Ordered Planar Ising Particles

This module contains all concrete mathematical definitions and published external input structures
for the formalization of:
*"Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit"* (version 1).

All definitions used by the compared main statements stand in this single module:
1. Near-critical ordered planar Ising scaling parameters (`betaC`, `betaScale`, `fieldScale`,
   `M0`, `kappa`, `mu`, `kLat`, `aScale`, `kappaR`, `qLat`, `e1Diag`, `twoWallE`).
2. Modified Bessel function `besselK0` (via Schläfli's integral), Källén–Lehmann transform
   `klTransform`, zero-field two-wall spectral density `rho0Density`, and line Laplace transform
   `lineLaplace`.
3. Airy function `airyAi` (via its globally convergent power series), its negative zeros
   `airyZero`, the McCoy–Wu Airy levels `airyLevel`, and the half-line Airy quadratic form
   `airyQuadForm`.
4. Hilbert-space spectral family `SpectralFamily`, mass spectrum `massSpec`, mass gap `massGap`,
   subspace dimension `subspaceDim : ℕ∞`, particle multiplicity `particleMultiplicity`,
   multiplicity-counted particle count `particleCountWithMult`, and `n`-th smallest particle mass
   `nthParticleMass`.
5. Concrete finite-volume Ising lattice definitions on `ℤ × ℤ` (`Site`, `spinVal`,
   `generalIsingWeight`, `generalIsingZ`, `generalIsingExpect`, `finSpinProd`, `siteNorm`,
   `trapezoidArea`) used by Ginibre's inequality (4.1) and the lattice-to-continuum inputs.
6. Typed external and lattice-to-continuum interface structures (`PublishedZeroFieldInputs`,
   `PublishedBreakupInputs`, `PublishedTrialInputs`), stating published external theorems together
   with the lattice-to-continuum, transfer-operator, and ultraproduct bridge hypotheses for
   infinite-volume 2D Ising and Euclidean QFT objects not yet formalized in Mathlib, with zero
   custom Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real ContDiff InnerProductSpace

namespace IsingWeakFieldParticles

/-! ### 1. Exact Scaling Constants and Zero-Field Functions -/

/-- Critical inverse temperature of the nearest-neighbor planar Ising model:
`β_c = (1/2) log (1 + √2)`. -/
def betaC : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)

/-- Ordered near-critical coupling at scale `R`: `β_R = β_c + 1/R`. -/
def betaScale (R : ℕ) : ℝ := betaC + 1 / (R : ℝ)

/-- Magnetic field scaling `h_R(u) = u / R^(15/8)`. -/
def fieldScale (R : ℕ) (u : ℝ) : ℝ := u / (R : ℝ) ^ (15 / 8 : ℝ)

/-- Zero-field spontaneous magnetization scaling constant `M_0 = (8 √2)^(1/8)`. -/
def M0 : ℝ := (8 * Real.sqrt 2) ^ (1 / 8 : ℝ)

/-- Zero-field interface mass `κ = 4` in our scaling units. -/
def kappa : ℝ := 4

/-- Lower edge of the zero-field two-wall continuum `μ = 2 κ = 8`. -/
def mu : ℝ := 2 * kappa

/-- Lattice elliptic parameter `k_lat(R) = (sinh (2 β_R))⁻²`. -/
def kLat (R : ℕ) : ℝ := (Real.sinh (2 * betaScale R))⁻¹ ^ 2

/-- Diagonal lattice spacing `a_R = √2 / R`. -/
def aScale (R : ℕ) : ℝ := Real.sqrt 2 / (R : ℝ)

/-- Lattice interface mass `κ_R = (1 / a_R) log (1 / k_lat(R))`. -/
def kappaR (R : ℕ) : ℝ := (1 / aScale R) * Real.log (1 / kLat R)

/-- Branch-cut weight `q(z) = (1 - k_lat z)(k_lat / z - 1)` on `(0, k_lat)`. -/
def qLat (R : ℕ) (z : ℝ) : ℝ := (1 - kLat R * z) * (kLat R / z - 1)

/-- First elementary symmetric trace `e_1(N)` in the Borodin–Okounkov expansion of the
ordered diagonal correlation function (Lemma 2.3). -/
def e1Diag (R N : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) *
    ∫ z in Set.Ioo (0 : ℝ) (kLat R),
      ∫ z' in Set.Ioo (0 : ℝ) (kLat R),
        Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ N / (1 - z * z') ^ 2)

/-- Two-wall scaling integral `E(κ, r)` (equation (2.4)). -/
def twoWallE (κv r : ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2)) *
    ∫ θ₁ in Set.Ioi (0 : ℝ),
      ∫ θ₂ in Set.Ioi (0 : ℝ),
        ((Real.sinh θ₁ ^ 2 + Real.sinh θ₂ ^ 2) / (Real.cosh θ₁ + Real.cosh θ₂) ^ 2) *
          Real.exp (-κv * r * (Real.cosh θ₁ + Real.cosh θ₂))

/-! ### 2. Modified Bessel Function `K_0` and Källén–Lehmann Representation -/

/-- Macdonald's modified Bessel function of the second kind of order `0`, defined via
Schläfli's integral `K_0(x) = ∫_0^∞ exp(-x cosh t) dt`. -/
def besselK0 (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)

/-- Källén–Lehmann two-point representation `G(r) = ∫ (1 / (2π)) K_0(s r) dρ(s)`. -/
def klTransform (ρ : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ρ

/-- Zero-field two-wall spectral density `(2 M_0² / π) √(s² - μ²) / s²` for `s ≥ μ` and `0`
for `s < μ` (equation (1.3)). -/
def rho0Density (s : ℝ) : ℝ :=
  if mu ≤ s then (2 * M0 ^ 2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2) else 0

/-- The nonnegative Borel measure on `[μ, ∞)` with density `rho0Density` everywhere on `[μ, ∞)`. -/
def rho0TwoWallMeasure : Measure ℝ :=
  volume.withDensity (fun s => ENNReal.ofReal (rho0Density s))

/-- Line-integrated pair function / Laplace transform `F(t) = ∫ (e^{-t s} / (2 s)) dρ(s)`. -/
def lineLaplace (ρ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ s, (Real.exp (-t * s) / (2 * s)) ∂ρ

/-- Relativistic dispersion relation `ω_s(p) = √(s² + p²)`. -/
def omegaDisp (s p : ℝ) : ℝ := Real.sqrt (s ^ 2 + p ^ 2)

/-- Vague convergence of Borel measures `ρ_u → ρ_0` on `[μ, ∞)` as `u → 0⁺`: for every
compactly supported continuous function `f : C_c(ℝ, ℝ)` vanishing outside `[μ, ∞)` (or
equivalently restricted to `Set.Ici mu`), `∫ f dρ_u → ∫ f dρ_0`. -/
def VaguelyConvergesOn (ρu : ℝ → Measure ℝ) (ρ0 : Measure ℝ) (S : Set ℝ) : Prop :=
  ∀ f : CompactlySupportedContinuousMap ℝ ℝ,
    Tendsto (fun u : ℝ => ∫ s in S, f s ∂(ρu u)) (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in S, f s ∂ρ0))

/-! ### 3. Airy Function, Airy Zeros, and McCoy–Wu Levels -/

/-- Normalization constant `c_1 = Ai(0) = 1 / (3^(2/3) Γ(2/3))`. -/
def airyC1 : ℝ := 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ))

/-- Normalization constant `c_2 = -Ai'(0) = 1 / (3^(1/3) Γ(1/3))`. -/
def airyC2 : ℝ := 1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ))

/-- Falling/rising triple-step product `∏_{j=0}^{k-1} (3 j + 1)`. -/
def airyProd1 (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((3 * j + 1 : ℕ) : ℝ)

/-- Falling/rising triple-step product `∏_{j=0}^{k-1} (3 j + 2)`. -/
def airyProd2 (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((3 * j + 2 : ℕ) : ℝ)

/-- The Airy function `Ai(x)` defined concretely via its globally convergent Maclaurin series. -/
def airyAi (x : ℝ) : ℝ :=
  airyC1 * (∑' k : ℕ, airyProd1 k * x ^ (3 * k) / (Nat.factorial (3 * k) : ℝ)) -
    airyC2 * (∑' k : ℕ, airyProd2 k * x ^ (3 * k + 1) / (Nat.factorial (3 * k + 1) : ℝ))

/-- The set of positive magnitudes `z > 0` such that `-z` is a zero of `Ai`. -/
def airyZeroSet : Set ℝ := {z : ℝ | 0 < z ∧ airyAi (-z) = 0}

/-- The `n`-th positive magnitude `z_n` (`0 < z_1 < z_2 < ⋯`) of the negative zeros `-z_n` of
`Ai`, with `airyZero 0 = 0`. -/
def airyZero : ℕ → ℝ
  | 0 => 0
  | n + 1 => sInf {z : ℝ | z ∈ airyZeroSet ∧ airyZero n < z}

/-- The `n`-th leading McCoy–Wu Airy mass-shift coefficient
`λ_n = z_n (2 M_0)^(2/3) / κ^(1/3)` (equation (1.4) and Section 4). -/
def airyLevel (n : ℕ) : ℝ :=
  airyZero n * (2 * M0) ^ (2 / 3 : ℝ) / kappa ^ (1 / 3 : ℝ)

/-- The quadratic form `⟨χ, a χ⟩` of the half-line Airy Schrödinger operator
`a = -(1/κ) d²/dϱ² + 2 M_0 ϱ` on `(0, ∞)`. -/
def airyQuadForm (χ : ℝ → ℝ) : ℝ :=
  (1 / kappa) * (∫ ρ in Set.Ioi (0 : ℝ), (deriv χ ρ) ^ 2) +
    2 * M0 * (∫ ρ in Set.Ioi (0 : ℝ), ρ * (χ ρ) ^ 2)

/-! ### 4. Spectral Family, Atoms, Particle Multiplicity, and `n`-th Mass -/

/-- Set of atoms (strictly positive point masses) of a measure `ρ` inside `S`. -/
def atomSet (ρ : Measure ℝ) (S : Set ℝ) : Set ℝ :=
  {s : ℝ | s ∈ S ∧ 0 < ρ {s}}

/-- Number of distinct atoms of `ρ` inside `S`, in `ℕ∞`. -/
def atomCount (ρ : Measure ℝ) (S : Set ℝ) : ℕ∞ :=
  (atomSet ρ S).encard

/-- A measure `ρ` is a finite sum of point masses on `S`. -/
def IsFiniteAtomicOn (ρ : Measure ℝ) (S : Set ℝ) : Prop :=
  ∃ F : Finset ℝ, (∀ s ∈ F, s ∈ S) ∧
    ρ.restrict S = ∑ s ∈ F, ρ {s} • Measure.dirac s

/-- Dimension of a complex subspace `W` in `ℕ∞`, defined via injective linear embeddings of
`Fin n → ℂ`. Avoids universe-polymorphic `Cardinal` issues while agreeing with `finrank` on
finite-dimensional subspaces and equaling `⊤` on infinite-dimensional ones. -/
def subspaceDim {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Submodule ℂ E) : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ ∃ f : (Fin n → ℂ) →ₗ[ℂ] W, Function.Injective f}

/-- Projection-valued spectral measure of the mass operator `M` on the fiber Hilbert space `𝔥`
(where `ℋ ⊖ ℂΩ ≅ L²(ℝ, dP) ⊗ 𝔥` and `H = (M² + P²)^{1/2}`), together with the associated
scalar spectral measures `specMeas w` for each vector `w : 𝔥` and the contraction semigroup
`semigroup P τ = e^{-τ √(M² + P²)}`. -/
structure SpectralFamily (𝔥 : Type*) [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] where
  /-- Orthogonal spectral projection onto the Borel set `A ⊆ ℝ`. -/
  proj : Set ℝ → (𝔥 →L[ℂ] 𝔥)
  /-- Scalar spectral measure `μ_w(A) = ‖E(A) w‖²` for each `w : 𝔥`. -/
  specMeas : 𝔥 → Measure ℝ
  /-- Contraction semigroup `e^{-τ √(M² + P²)}` at fixed momentum `P` and time `τ ≥ 0`. -/
  semigroup : ℝ → ℝ → (𝔥 →L[ℂ] 𝔥)
  /-- `E(∅) = 0`. -/
  proj_empty : proj ∅ = 0
  /-- `M ≥ 0`: `E([0, ∞)) = 1`. -/
  proj_nonneg : proj (Set.Ici (0 : ℝ)) = 1
  /-- Idempotence of spectral projections on measurable sets. -/
  proj_idem : ∀ A : Set ℝ, MeasurableSet A → (proj A).comp (proj A) = proj A
  /-- Multiplicativity `E(A ∩ B) = E(A) E(B)`. -/
  proj_inter : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    proj (A ∩ B) = (proj A).comp (proj B)
  /-- Self-adjointness of spectral projections. -/
  proj_selfAdjoint : ∀ A : Set ℝ, MeasurableSet A → ∀ v w : 𝔥,
    ⟪proj A v, w⟫_ℂ = ⟪v, proj A w⟫_ℂ
  /-- Finite additivity on disjoint measurable sets. -/
  proj_union_disjoint : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B → Disjoint A B →
    proj (A ∪ B) = proj A + proj B
  /-- Countable continuity from below: if `E(A_n) = 0` for all `n`, then `E(⋃ n, A_n) = 0`. -/
  proj_iUnion_eq_zero : ∀ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n)) →
    (∀ n, proj (A n) = 0) → proj (⋃ n, A n) = 0
  /-- `specMeas w` is a finite measure with `specMeas w A = ENNReal.ofReal (‖E(A) w‖²)`. -/
  specMeas_apply : ∀ (w : 𝔥) (A : Set ℝ), MeasurableSet A →
    specMeas w A = ENNReal.ofReal (‖proj A w‖ ^ 2)
  /-- `specMeas w` is supported on `[0, ∞)`. -/
  specMeas_Iio_zero : ∀ w : 𝔥, specMeas w (Set.Iio (0 : ℝ)) = 0
  /-- Spectral functional calculus for `⟨w, e^{-τ H(P)} w⟩`. -/
  semigroup_inner : ∀ (P τ : ℝ), 0 ≤ τ → ∀ w : 𝔥,
    (⟪w, semigroup P τ w⟫_ℂ).re = ∫ s, Real.exp (-τ * omegaDisp s P) ∂(specMeas w)
  /-- Spectral functional calculus for `‖(e^{-H(P)} - c) w‖²`. -/
  semigroup_sub_norm_sq : ∀ (P c : ℝ) (w : 𝔥),
    ‖semigroup P 1 w - (c : ℂ) • w‖ ^ 2 =
      ∫ s, (Real.exp (-omegaDisp s P) - c) ^ 2 ∂(specMeas w)
  /-- Semigroup quadratic form identity `‖(e^{-H(P)} - c) w‖² = ⟨w, e^{-2 H(P)} w⟩ - 2c ⟨w, e^{-H(P)} w⟩ + c² ‖w‖²`. -/
  semigroup_sq_expand : ∀ (P c : ℝ) (w : 𝔥),
    ‖semigroup P 1 w - (c : ℂ) • w‖ ^ 2 =
      (⟪w, semigroup P 2 w⟫_ℂ).re - 2 * c * (⟪w, semigroup P 1 w⟫_ℂ).re + c ^ 2 * ‖w‖ ^ 2

/-- Spectrum of the mass operator `M` on `ℋ ⊖ ℂΩ`: support of the spectral family `E`. -/
def massSpec {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (E : SpectralFamily 𝔥) : Set ℝ :=
  {s : ℝ | ∀ ε : ℝ, 0 < ε → E.proj (Set.Ioo (s - ε) (s + ε)) ≠ 0}

/-- Mass gap `m(u) = inf σ(M|_{ℋ ⊖ ℂΩ})`. -/
def massGap {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (E : SpectralFamily 𝔥) : ℝ :=
  sInf (massSpec E)

/-- Eigenspace of `M` on the fiber space `𝔥` at mass `s`. -/
def eigenspace {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (E : SpectralFamily 𝔥) (s : ℝ) : Submodule ℂ 𝔥 :=
  LinearMap.range (E.proj {s}).toLinearMap

/-- Particle multiplicity at mass `s`: dimension of the fiber eigenspace `ker (M - s)`. -/
def particleMultiplicity {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (s : ℝ) : ℕ∞ :=
  subspaceDim (eigenspace E s)

/-- Total number of particles with masses in `S`, counted with multiplicity, measured by the
dimension of the spectral subspace `range (E(S))`. -/
def particleCountWithMult {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (S : Set ℝ) : ℕ∞ :=
  subspaceDim (LinearMap.range (E.proj S).toLinearMap)

/-- The `n`-th smallest particle mass counted with multiplicity:
`m_n = inf {x | dim (range E([0, x])) ≥ n}`. -/
def nthParticleMass {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (n : ℕ) : ℝ :=
  sInf {x : ℝ | (n : ℕ∞) ≤ particleCountWithMult E (Set.Iic x)}

/-- Spectral discreteness with finite multiplicity on a set `S`: `massSpec E ∩ S` is finite,
every point in `S` has finite multiplicity, and `E(S)` equals the finite sum of the eigenprojections
over `massSpec E ∩ S`. -/
def HasFinitePointSpectrumOn {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (S : Set ℝ) : Prop :=
  ∃ F : Finset ℝ,
    (∀ s ∈ F, s ∈ S ∧ s ∈ massSpec E ∧ E.proj {s} ≠ 0 ∧ particleMultiplicity E s < ⊤) ∧
    (massSpec E ∩ S = (F : Set ℝ)) ∧
    E.proj S = ∑ s ∈ F, E.proj {s}

/-! ### 5. Concrete Finite-Volume Planar Ising Model on `ℤ²` -/

/-- Planar square lattice sites `ℤ × ℤ`. -/
abbrev Site : Type := ℤ × ℤ

/-- Real spin value `±1` associated with a Boolean spin. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Finite-volume Ising expectation on `Λ` with general symmetric couplings `J : Site → Site → ℝ`
and site fields `h : Site → ℝ`, summing over spin configurations `σ : Λ → Bool`. -/
def generalIsingWeight (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ)
    (σ : Λ → Bool) : ℝ :=
  Real.exp (
    (1 / 2 : ℝ) * (∑ x : Λ, ∑ y : Λ, J x.1 y.1 * spinVal (σ x) * spinVal (σ y)) +
    ∑ x : Λ, h x.1 * spinVal (σ x))

/-- Partition function for general finite-volume Ising couplings `(J, h)` on `Λ`. -/
def generalIsingZ (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ) : ℝ :=
  ∑ σ : Λ → Bool, generalIsingWeight Λ J h σ

/-- Expectation of an observable `F : (Λ → Bool) → ℝ` under general finite-volume Ising
couplings `(J, h)` on `Λ`. -/
def generalIsingExpect (Λ : Finset Site) (J : Site → Site → ℝ) (h : Site → ℝ)
    (F : (Λ → Bool) → ℝ) : ℝ :=
  (∑ σ : Λ → Bool, generalIsingWeight Λ J h σ * F σ) / generalIsingZ Λ J h

/-- General spin product `σ_A` on configurations `σ : Λ → Bool`. -/
def finSpinProd (Λ : Finset Site) (A : Finset Λ) (σ : Λ → Bool) : ℝ :=
  ∏ x ∈ A, spinVal (σ x)

/-- Euclidean norm on `ℤ²` embedded in `ℝ²`. -/
def siteNorm (x : Site) : ℝ := Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)

/-- Discrete trapezoid area `|S| = (T / 2) * (r + r')`. -/
def trapezoidArea (T r r' : ℝ) : ℝ := (T / 2) * (r + r')

/-! ### 5(b). Concrete Infinite-Volume Planar Ising Objects (from `FoundationA.Planar`) -/

/-- Infinite-volume plus-state magnetization `m_{R,u} = ⟨σ_0⟩_{R,u}` at `β_R = β_c + 1/R` and
field `h_R(u) = u / R^(15/8)`. -/
def mLat (R : ℕ) (u : ℝ) : ℝ :=
  LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
    (LatticeGibbs.coord (0, 0))

/-- Zero-field infinite-volume plus-state magnetization `m_{R,0}`. -/
def m0Lat (R : ℕ) : ℝ := mLat R 0

/-- Zero-field infinite-volume plus-state two-point expectation `⟨σ_0 σ_y⟩_{R,0}`. -/
def twoPt0Lat (R : ℕ) (y : Site) : ℝ :=
  LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0)
    (fun σ => LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord y σ)

/-- Infinite-volume plus-state covariance `Cov_{R,u}(σ_x, σ_y)`. -/
def covLat (R : ℕ) (u : ℝ) (x y : Site) : ℝ :=
  LatticeGibbs.Planar.C (betaScale R) (fieldScale R u) .plus x y

/-- Zero-field infinite-volume plus-state covariance `Cov_{R,0}(σ_0, σ_y)`. -/
def cov0Lat (R : ℕ) (y : Site) : ℝ :=
  covLat R 0 (0, 0) y

/-- Integer time span `N_T = max 2 ⌊T * R⌋₊` for the discrete trapezoid `S_R`. -/
def trapSteps (R : ℕ) (T : ℝ) : ℕ := max 2 ⌊T * (R : ℝ)⌋₊

/-- Center the interval of length ⌊rR⌋ and translate it by a whole number of sites. -/
def cutLo (R : ℕ) (r : ℝ) : ℤ := ⌈(-r / 2) * (R : ℝ)⌉

def cutHi (R : ℕ) (r : ℝ) : ℤ := cutLo R r + ⌊r * (R : ℝ)⌋

/-- Interpolate the two left endpoints. The top interval is a translate of the
bottom interval of length ⌊r'R⌋, even when aR is not an integer. -/
def trapRowLo (R : ℕ) (T r r' a : ℝ) (k : ℕ) : ℤ :=
  let θ : ℝ := (k : ℝ) / (trapSteps R T : ℝ)
  ⌊(1 - θ) * (cutLo R r : ℝ) + θ * ((⌊a * (R : ℝ)⌋ + cutLo R r' : ℤ) : ℝ)⌋

/-- Rounding the interpolated width costs less than one site per row. -/
def trapRowHi (R : ℕ) (T r r' a : ℝ) (k : ℕ) : ℤ :=
  let θ : ℝ := (k : ℝ) / (trapSteps R T : ℝ)
  trapRowLo R T r r' a k + ⌊((1 - θ) * r + θ * r') * (R : ℝ)⌋

/-- Discrete trapezoid site set `S_R ⊆ ℤ²`: rows `k ∈ [0, N_T]` with `y ∈ [y_L(k), y_R(k))`. -/
def trapezoidSites (R : ℕ) (T r r' a : ℝ) : Finset Site :=
  (Finset.Icc (0 : ℕ) (trapSteps R T)).biUnion fun k =>
    (Finset.Ico (trapRowLo R T r r' a k) (trapRowHi R T r r' a k)).map
      ⟨fun y => ((k : ℤ), y), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Discrete trapezoid area `A_R = #S_R / R²`. -/
def discArea (R : ℕ) (T r r' a : ℝ) : ℝ :=
  ((trapezoidSites R T r r' a).card : ℝ) / (R : ℝ) ^ 2

/-- Bottom horizontal disorder cut, with ⌊rR⌋ bonds for nonnegative r. -/
def bondsI (R : ℕ) (r : ℝ) : Finset (Site × Site) :=
  (Finset.Ico (cutLo R r) (cutHi R r)).map
    ⟨fun y => (((-1 : ℤ), y), ((0 : ℤ), y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩

/-- Top horizontal disorder cut `J_{r',a}`: bonds `((N_T, y), (N_T + 1, y))`. -/
def bondsJ (R : ℕ) (T r' a : ℝ) : Finset (Site × Site) :=
  let N : ℤ := (trapSteps R T : ℤ)
  let b := ⌊a * (R : ℝ)⌋
  (Finset.Ico (b + cutLo R r') (b + cutHi R r')).map
    ⟨fun y => ((N, y), (N + 1, y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩

/-- Oriented coboundary bonds `∂S` (`e.1 < e.2`) crossing between `S` and `Sᶜ`. -/
def coboundaryBonds (S : Finset Site) : Finset (Site × Site) :=
  S.biUnion fun x =>
    ({((x.1 - 1, x.2), x), (x, (x.1 + 1, x.2)), ((x.1, x.2 - 1), x), (x, (x.1, x.2 + 1))} :
      Finset (Site × Site)).filter fun e => (e.1 ∈ S) ≠ (e.2 ∈ S)

/-- Side-line disorder bonds `ℓ = ∂S_R \ (I_r ∪ J_{r',a})`. -/
def bondsL (R : ℕ) (T r r' a : ℝ) : Finset (Site × Site) :=
  coboundaryBonds (trapezoidSites R T r r' a) \ (bondsI R r ∪ bondsJ R T r' a)

/-- Flipped-bond disorder observable `D_γ(σ) = ∏_{e ∈ γ} exp(-2 β_R σ_{e.1} σ_{e.2})`. -/
def disorderObs (R : ℕ) (γ : Finset (Site × Site)) (σ : Site → Bool) : ℝ :=
  ∏ e ∈ γ, Real.exp (-2 * betaScale R * LatticeGibbs.coord e.1 σ * LatticeGibbs.coord e.2 σ)

/-- A bond set `γ` is well-oriented if every `e ∈ γ` is a nearest-neighbor pair oriented with
`e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)`. -/
def WellOrientedBonds (γ : Finset (Site × Site)) : Prop :=
  ∀ e ∈ γ,
    (|e.1.1 - e.2.1| + |e.1.2 - e.2.2| = 1) ∧
    (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2))

namespace Endpoints
abbrev Bonds := Finset (Site × Site)

def link (γ : Bonds) (x y : Site) : Bool := decide ((x,y) ∈ γ)

/-- The plaquette (i,j) straddles rows i and i+1 and columns j-1 and j. -/
def flux (γ : Bonds) (p : Site) : Bool :=
  let i := p.1
  let j := p.2
  (link γ (i,j-1) (i+1,j-1) ^^ link γ (i,j) (i+1,j)) ^^
    (link γ (i,j-1) (i,j) ^^ link γ (i+1,j-1) (i+1,j))

def span (p q : Site) : ℤ := max |p.1-q.1| |p.2-q.2|

/-- Square-lattice symmetries put the longer coordinate first. -/
def two (a : ℕ → ℕ → ℤ → ℝ) (R : ℕ) (p q : Site) : ℝ :=
  a R (span p q).toNat (min |p.1-q.1| |p.2-q.2|)

/-- Kadanoff–Ceva duality followed by the Gaussian upper bound of Newman
(Lebowitz for four sites). We sum over all enumerations of the pairs,
so every pairing is counted more than once. The input applies to any
finite dual chain with the indicated parity boundary at zero field. -/
def Wick (a : ℕ → ℕ → ℤ → ℝ) : Prop := by
  classical
  exact ∀ (R : ℕ), 1 ≤ R → ∀ (γ : Bonds), WellOrientedBonds γ →
    ∀ (m : ℕ) (p : Fin m × Bool → Site), Function.Injective p →
      (∀ q, flux γ q = true ↔ ∃ i, p i = q) →
      (R:ℝ)^((m:ℝ)/4) * LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R))
        .plus (fun _ => 0) (disorderObs R γ) ≤
        ∑ perm : Equiv.Perm (Fin m × Bool), ∏ i : Fin m, two a R (p (perm (i,false))) (p (perm (i,true)))

end Endpoints

/-- Rescaled trapezoid magnetization `X(S_R)(σ) = R^{-15/8} ∑_{x ∈ S_R} σ_x`. -/
def trapMagObs (R : ℕ) (T r r' a : ℝ) (σ : Site → Bool) : ℝ :=
  (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ trapezoidSites R T r r' a, LatticeGibbs.coord x σ

/-- Concrete infinite-volume disorder expectation `Q_u(I_r, J_{r',a}) = R^{1/2} E_{R,u}[D_{I_r} D_{J_{r',a}}]`. -/
def qTrapezoid (R : ℕ) (u T r r' a : ℝ) : ℝ :=
  (R : ℝ) ^ (1 / 2 : ℝ) *
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R (bondsI R r ∪ bondsJ R T r' a))

/-- Concrete infinite-volume side-line disorder expectation `q(v) = R^{1/2} E_{R,v}[D_ℓ]`. -/
def qLines (R : ℕ) (v T r r' a : ℝ) : ℝ :=
  (R : ℝ) ^ (1 / 2 : ℝ) *
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R v)
      (disorderObs R (bondsL R T r r' a))

/-- Concrete infinite-volume single-interval disorder expectation `D_1(u, r) = R^{1/4} E_{R,u}[D_{I_r}]`. -/
def dSingle (R : ℕ) (u r : ℝ) : ℝ :=
  (R : ℝ) ^ (1 / 4 : ℝ) *
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R (bondsI R r))

/-- Integer spin sum `∑_{x ∈ S} σ_x ∈ [-#S, #S]`. -/
def trapSumInt (S : Finset Site) (σ : Site → Bool) : ℤ :=
  ∑ x ∈ S, if σ x then (1 : ℤ) else (-1 : ℤ)

/-- Indicator local observable `1_{∑_{x ∈ S} σ_x = m}`. -/
def trapSumInd (S : Finset Site) (m : ℤ) (σ : Site → Bool) : ℝ :=
  if trapSumInt S σ = m then 1 else 0

/-- Tilted probability weight `⟨1_{∑_{x ∈ S_R} σ_x = m}⟩_u^ℓ`. -/
def xLawWeight (R : ℕ) (u T r r' a : ℝ) (m : ℤ) : ℝ :=
  LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
    (fun σ => disorderObs R (bondsL R T r r' a) σ * trapSumInd (trapezoidSites R T r r' a) m σ) /
  LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
    (disorderObs R (bondsL R T r r' a))

/-- Concrete law of `X(S_R)` under the tilted probability state `⟨·⟩_u^ℓ`, represented as a finite
weighted sum of Dirac measures on `ℝ`. -/
def xLaw (R : ℕ) (u T r r' a : ℝ) : Measure ℝ :=
  let S := trapezoidSites R T r r' a
  ∑ m ∈ Finset.Icc (-(S.card : ℤ)) (S.card : ℤ),
    ENNReal.ofReal (xLawWeight R u T r r' a m) •
      Measure.dirac ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (m : ℝ))

/-- Distance from `t : ℝ` to the closed interval `[lo, hi]` (equals `0` on `[lo, hi]`). -/
def intervalDist (lo hi t : ℝ) : ℝ :=
  max (lo - t) (max (t - hi) 0)

/-- Scaled max-norm distance `d(x)` of lattice site `x = (x₁, x₂)` from the side boxes
`B₁ ∪ B₂ = [0, T] × I₁ ∪ [0, T] × I₂` (Section 4.2 of the paper). -/
def sideDist (R : ℕ) (T r r' a : ℝ) (x : Site) : ℝ :=
  let I1_lo := min (-r / 2) (a - r' / 2)
  let I1_hi := max (-r / 2) (a - r' / 2)
  let I2_lo := min (r / 2) (a + r' / 2)
  let I2_hi := max (r / 2) (a + r' / 2)
  max (intervalDist 0 T ((x.1 : ℝ) / (R : ℝ)))
    (min (intervalDist I1_lo I1_hi ((x.2 : ℝ) / (R : ℝ)))
      (intervalDist I2_lo I2_hi ((x.2 : ℝ) / (R : ℝ))))

/-- Concrete site spin shift `R^{1/8} (⟨σ_x⟩_v^ℓ - m_{R,v})` at lattice site `x : Site`. -/
def siteSpinShift (R : ℕ) (v T r r' a : ℝ) (x : Site) : ℝ :=
  (R : ℝ) ^ (1 / 8 : ℝ) *
    (LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R v)
        (fun σ => disorderObs R (bondsL R T r r' a) σ * LatticeGibbs.coord x σ) /
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R v)
        (disorderObs R (bondsL R T r r' a)) -
      mLat R v)

/-- Spectral weight `w_f(s)` appearing in reflection positivity equation (3.1). -/
def klWeight (f : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ p : ℝ,
    (1 / (4 * Real.pi * omegaDisp s p)) *
      ‖∫ q : ℝ × ℝ, (f q : ℂ) *
        Complex.exp (-(q.1 : ℂ) * (omegaDisp s p : ℂ) + Complex.I * (p : ℂ) * (q.2 : ℂ))‖ ^ 2

/-- Dual inverse temperature `β*(R)` defined concretely by `sinh (2 β*(R)) * sinh (2 β_R) = 1`. -/
def betaDual (R : ℕ) : ℝ :=
  let y := (Real.sinh (2 * betaScale R))⁻¹
  (1 / 2 : ℝ) * Real.log (y + Real.sqrt (y ^ 2 + 1))

/-! ### 6. Typed External and Lattice-to-Continuum Interface Structures -/

namespace FormFactor
variable {p : ℕ}

def vandSq (x : Fin p → ℝ) := ∏ i, ∏ j, if i = j then (1 : ℝ) else |x i - x j|
def cross (x y : Fin p → ℝ) := ∏ i, ∏ j, (1 - x i * y j)
def body (A B : ℝ → ℝ) (x y : Fin p → ℝ) :=
  ((∏ i, A (x i)) * (∏ i, B (y i))) * (vandSq x * vandSq y / cross x y ^ 2)
def single (A B : ℝ → ℝ) (x y : ℝ) := A x * B y / (1 - x * y) ^ 2

def cube (μ : Measure ℝ) (p : ℕ) : Measure (Fin p → ℝ) := Measure.pi (fun _ => μ)

/-- In equation (1.14) use z = k times the even variable and w = k times the odd
variable, where t = k². Each ordered product over unequal indices gives one
squared Vandermonde. The Jacobians and powers of k cancel the factor t^(p(N+p)). -/
def term (R N p : ℕ) : ℝ :=
  if p = 0 then 0 else
    let μ := volume.restrict (Ioo (0 : ℝ) (kLat R))
    let A := fun z => Real.sqrt (qLat R z) * z ^ N
    let B := fun z => (Real.sqrt (qLat R z))⁻¹ * z ^ N
    (1 / Real.pi ^ 2) ^ p / (Nat.factorial p : ℝ) ^ 2 *
      ∫ x, ∫ y, body A B x y ∂cube μ p ∂cube μ p

end FormFactor

/-- Zero-field inputs. The low-temperature expansion is a statement about
uncentered diagonal spin pairs. Positivity, the bound on every term, the
identification of the magnetization and monotonicity are proved in Section 2. -/
structure PublishedZeroFieldInputs where
  /-- Clustering in the plus state: `Cov_{R,0}(σ_0, σ_{(N,N)}) → 0` as `N → ∞`. -/
  cov0Lat_diag_tendsto_zero : ∀ R : ℕ, 1 ≤ R →
    Tendsto (fun N : ℕ => cov0Lat R (N, N)) atTop (𝓝 (0 : ℝ))
  /-- Witte and Forrester, equations (1.12), (1.14), low temperature.
  The reciprocal of their modulus is kLat R. We use z = kLat R times the
  even variable and w = kLat R times the odd variable in each pair.
  The zero term is separated out. No spectral or coefficient bound is assumed. -/
  low_temperature_expansion : ∀ R : ℕ, 1 ≤ R → ∀ N : ℕ, 1 ≤ N →
    twoPt0Lat R (N,N) = (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) * (1 + ∑' j, FormFactor.term R N j)
  /-- **Published (`PartFour` eq. (7.2)):** Short-distance lattice bound
  `⟨σ_0 σ_y⟩_{R,0} ≤ C |y|^{-1/4}` for `0 < |y| ≤ R`. -/
  short_dist_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (y : Site), 1 ≤ R → y ≠ (0, 0) →
    siteNorm y ≤ (R : ℝ) → twoPt0Lat R y ≤ C * (siteNorm y) ^ (-(1 / 4 : ℝ))
  /-- **Published (`CIM` Theorem 1.1 & `PartFour` Section 5):**
  Near-critical square-lattice coupling `β_{CIM}(R, m') = β_c - m' / (2R) + o(1/R)` and limiting
  radial full two-point function `G_{0,full}(m', r)`, continuous in `m'` at `-2`, such that
  `R^{1/4} ⟨σ_0 σ_{x_R}⟩_{β_{CIM}(R, m'), 0} → G_{0,full}(m', |x|)` as `x_R / R → x ≠ 0`. -/
  betaCIM : ℕ → ℝ → ℝ
  betaCIM_nonneg : ∀ (R : ℕ) (m' : ℝ), 1 ≤ R → 0 ≤ betaCIM R m'
  betaCIM_asymp : ∀ m' : ℝ,
    Tendsto (fun R : ℕ => (R : ℝ) * (betaCIM R m' - (betaC - m' / (2 * (R : ℝ))))) atTop (𝓝 0)
  G0Full : ℝ → ℝ → ℝ
  G0Full_cont : ∀ r : ℝ, 0 < r → ContinuousAt (fun m' : ℝ => G0Full m' r) (-2)
  cim_full_limit : ∀ (m' : ℝ) (x : ℝ × ℝ), x ≠ (0, 0) → ∀ (xR : ℕ → Site),
    Tendsto (fun R : ℕ => ((xR R).1 : ℝ) / (R : ℝ)) atTop (𝓝 x.1) →
    Tendsto (fun R : ℕ => ((xR R).2 : ℝ) / (R : ℝ)) atTop (𝓝 x.2) →
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 4 : ℝ) *
      LatticeGibbs.state (LatticeGibbs.Planar.J (betaCIM R m')) .plus (fun _ => 0)
        (fun σ => LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord (xR R) σ)) atTop
      (𝓝 (G0Full m' (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))))
  /-- **Published (Bernstein's theorem on completely monotone functions):**
  If `k : ℝ → ℝ` is continuous on `(0, ∞)` and satisfies
  `∑_{i=0}^j (-1)^i C(j,i) k(t + i ε) ≥ 0` for all `j`, `t > 0`, `ε > 0`, then there exists a
  nonnegative Borel measure `λ` on `[0, ∞)` (`λ (Iio 0) = 0`) with
  `k(t) = ∫ s, exp(-t s) dλ(s)` for all `t > 0`. -/
  bernstein_theorem : ∀ (k : ℝ → ℝ), ContinuousOn k (Set.Ioi 0) →
    (∀ (j : ℕ) (t ε : ℝ), 0 < t → 0 < ε →
      0 ≤ ∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) * k (t + (i : ℝ) * ε)) →
    ∃ lam : Measure ℝ, lam (Set.Iio (0 : ℝ)) = 0 ∧
      ∀ t : ℝ, 0 < t →
        Integrable (fun s => Real.exp (-t * s)) lam ∧
        k t = ∫ s, Real.exp (-t * s) ∂lam

/-- Zero-field scaling-limit pair function `G_0(r) = G_{0,full}(-2, r) - M_0^2`. -/
def PublishedZeroFieldInputs.G0Radial (inp : PublishedZeroFieldInputs) (r : ℝ) : ℝ :=
  inp.G0Full (-2) r - M0 ^ 2

/-! ### Local fields and spectral reconstruction -/
namespace LocalGap
open LatticeGibbs


/-- Nonnegative test functions suffice since a signed smooth test of compact
support at positive times is a difference of two such tests. -/
structure Test where
  n : ℕ
  ψ : Fin n → ℝ × ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ψ i)
  nonneg : ∀ i x, 0 ≤ ψ i x
  compact : ∀ i, HasCompactSupport (ψ i)
  posTime : ∀ i x, ψ i x ≠ 0 → 0 < x.1
  Ψ : (Fin n → ℝ) → ℝ
  bounded : ∃ C : ℝ, ∀ v, |Ψ v| ≤ C
  deriv : Differentiable ℝ Ψ
  L : ℝ
  hL : 0 ≤ L
  partials : ∀ v i, |fderiv ℝ Ψ v (Pi.single i 1)| ≤ L
  support : ℕ → Finset Site
  cover : ∀ R : ℕ, 1 ≤ R → ∀ i (x : Site), ψ i ((x.1 : ℝ)/R, (x.2 : ℝ)/R) ≠ 0 → x ∈ support R

def reflectTime : Equiv.Perm Site := (Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)
def shiftTime (R m : ℕ) : Equiv.Perm Site := Equiv.addLeft (((m * R : ℕ) : ℤ), (0 : ℤ))

def Test.observable (t : Test) (R : ℕ) (p : Equiv.Perm Site) (σ : Site → Bool) :=
  t.Ψ (fun i => ∑ x ∈ t.support R, ((R:ℝ)^(-(15/8:ℝ)) *
    t.ψ i ((x.1:ℝ)/R,(x.2:ℝ)/R)) * coord (p x) σ)

def Test.majorant (t : Test) (x : ℝ × ℝ) := t.L * ∑ i, t.ψ i x

def linearField (g : ℝ × ℝ → ℝ) (S : ℕ → Finset Site)
    (R : ℕ) (p : Equiv.Perm Site) (σ : Site → Bool) :=
  ∑ x ∈ S R, (R : ℝ)^(-(15/8 : ℝ)) *
    g ((x.1 : ℝ)/R,(x.2 : ℝ)/R) * coord (p x) σ

def law (β : ℕ → ℝ) (u : ℝ) (R : ℕ) :=
  state (Planar.J (β R)) .plus (fun _ => fieldScale R u)

def Test.aa (t : Test) (β : ℕ → ℝ) (u : ℝ) (m R : ℕ) :=
  cov (law β u R) (t.observable R reflectTime) (t.observable R (shiftTime R m))
def linearCov (g : ℝ × ℝ → ℝ) (S : ℕ → Finset Site) (β : ℕ → ℝ) (u : ℝ) (m R : ℕ) :=
  cov (law β u R) (linearField g S R reflectTime) (linearField g S R (shiftTime R m))

def distTime (m : ℕ) (x y : ℝ × ℝ) : ℝ :=
  Real.sqrt (((m : ℝ) + x.1 + y.1)^2 + (x.2 - y.2)^2)

def pair (g : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (m : ℕ) :=
  ∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, g x * g y * G (distTime m x y)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Scalar spectral data for the excited space. The packet formula is the
joint spectral calculus applied to 1_{|P|<δ} ⊗ w for H = √(M²+P²). -/
structure Reconstruction (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (β : ℕ → ℝ) (u : ℝ) (G : ℝ → ℝ) (M : SpectralFamily H) where
  v : Test → K
  total : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤
  σ : K → Measure ℝ
  finite : ∀ w, IsFiniteMeasure (σ w)
  positive : ∀ w, σ w (Iio 0) = 0
  E : Set ℝ → K →L[ℂ] K
  spectral : ∀ w D, MeasurableSet D → σ w D = ENNReal.ofReal (‖E D w‖ ^ 2)
  os : ∀ t : Test, ∀ m : ℕ, 1 ≤ m →
    Tendsto (t.aa β u m) atTop (𝓝 (∫ E, Real.exp (-(m:ℝ)*E) ∂σ (v t)))
  linear : ∀ (g : ℝ × ℝ → ℝ) (S : ℕ → Finset Site), ContDiff ℝ ∞ g →
    HasCompactSupport g → (∀ x, 0 ≤ g x) → (∀ x, g x ≠ 0 → 0 < x.1) →
    (∀ R : ℕ, 1 ≤ R → ∀ x : Site, g ((x.1 : ℝ)/R, (x.2 : ℝ)/R) ≠ 0 → x ∈ S R) →
    ∀ m : ℕ, 1 ≤ m → Tendsto (linearCov g S β u m) atTop (𝓝 (pair g G m))
  packet : ∀ (w : H) (δ : ℝ), 0 < δ → ∃ vδ : K, ∀ D : Set ℝ,
    MeasurableSet D → σ vδ D =
      ∫⁻ p in Ioo (-δ) δ, M.specMeas w {s | omegaDisp s p ∈ D}

def HasReconstruction (β : ℕ → ℝ) (u : ℝ) (G : ℝ → ℝ) (M : SpectralFamily H) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K),
    Nonempty (Reconstruction K β u G M)

end LocalGap

/-- Squared Fourier–Laplace transform of a space-time test. -/
def packetWeight (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖∫ q : ℝ × ℝ, (f q : ℂ) *
    Complex.exp (-(q.1 : ℂ) * (z.1 : ℂ) + Complex.I * (z.2 : ℂ) * (q.2 : ℂ))‖ ^ 2

/-- Källén–Lehmann in energy and momentum (the measure parameter is mass,
not mass squared), and the joint spectral theorem in the direct integral
of PartTwo §6.1. The centered smeared field has momentum components
`wave f p`. The bare two-point measure is tested against arbitrary
nonnegative Borel functions. No mass projection is specified here. -/
structure FieldSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : SpectralFamily H) (ρ : Measure ℝ) where
  bare : Measure (ℝ × ℝ)
  shells : ∀ g : ℝ × ℝ → ENNReal, Measurable g →
    (∫⁻ z, g z ∂bare) = ∫⁻ s, ∫⁻ p : ℝ,
      ENNReal.ofReal (1 / (4 * Real.pi * omegaDisp s p)) * g (omegaDisp s p,p) ∂volume ∂ρ
  wave : (ℝ × ℝ → ℝ) → ℝ → H
  joint : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ q, f q ≠ 0 → 0 < q.1) → ∀ A : Set (ℝ × ℝ), MeasurableSet A →
    (∫⁻ p, M.specMeas (wave f p) {s | (omegaDisp s p,p) ∈ A}) =
      ∫⁻ z in A, ENNReal.ofReal (packetWeight f z) ∂bare

/-- A smooth positive-time field test has a nonzero projection onto the mass s.
The integral is the squared norm of the projected vector in the full excited space. -/
def FieldSpectrum.visible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : SpectralFamily H} {ρ : Measure ℝ}
    (F : FieldSpectrum M ρ) (s : ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ q, f q ≠ 0 → 0 < q.1) ∧ 0 < ∫⁻ p, M.specMeas (F.wave f p) {s}

/-- Scaling-limit inputs for Sections 2 and 3. These include moment convergence
and the spectral representation on the excited space. The comparison of local
observables and the transfer of a gap to the mass operator are proved in Sec3LocalGap. -/
structure PublishedBreakupInputs (𝔥 : Type*) [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] extends PublishedZeroFieldInputs where
  /-- Scaling-limit magnetization `M_u = lim R^{1/8} m_{R,u}` for `u > 0` (`PartFour` Thm 8.1;
  the `u = 0` limit `M_0` is proved in `Proofs/Sec2ZeroField.lean`). -/
  Mu : ℝ → ℝ
  Mu_zero : Mu 0 = M0
  mag_scaling_limit : ∀ u : ℝ, 0 < u →
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u) atTop (𝓝 (Mu u))
  /-- Scaling-limit pair function `G_u(r)` (`r > 0`) and Källén–Lehmann spectral measure `ρ_u`
  for `u > 0` (`PartFour` Thm 8.1). -/
  Gu : ℝ → ℝ → ℝ
  rhoU : ℝ → Measure ℝ
  rhoU_zero_mass : ∀ u : ℝ, 0 < u → rhoU u {0} = 0
  rhoU_Iio_zero : ∀ u : ℝ, 0 < u → rhoU u (Set.Iio (0 : ℝ)) = 0
  Gu_kl : ∀ (u r : ℝ), 0 < u → 0 < r →
    Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) (rhoU u) ∧
    Gu u r = klTransform (rhoU u) r
  /-- **Published (`PartFour` Theorem 8.1):** Smeared lattice covariance convergence for disjointly
  supported nonnegative smooth compactly supported tests `f, g : ℝ × ℝ → ℝ`. -/
  smeared_cov_tendsto : ∀ (u : ℝ) (f g : ℝ × ℝ → ℝ), 0 < u →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    HasCompactSupport f → HasCompactSupport g →
    (∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ × ℝ, f x ≠ 0 → g y ≠ 0 → δ ≤ y.1 - x.1) →
    Tendsto (fun R : ℕ =>
      (R : ℝ) ^ (-(15 / 4 : ℝ)) *
        ∑' p : Site × Site,
          f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
            covLat R u p.1 p.2) atTop
      (𝓝 (∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ,
        f x * g y * Gu u (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))))
  /-- Spectral family `E_u` of the mass operator `M` on the fiber space `𝔥` for each `u > 0`. -/
  specU : ℝ → SpectralFamily 𝔥
  /-- **Published (`PartFour` Theorem 1.1):** For every `u > 0`, `m(u) = massGap (specU u)` is an
  eigenvalue of `M` (`massSpec (specU u)` is nonempty and contains `m(u)` with `E({m(u)}) ≠ 0`),
  and on any closed interval `[0, B]` with `B < 2 * m(u)`, `specU u` has finite point spectrum
  with finite multiplicity. -/
  partFour_thm1_1 : ∀ u : ℝ, 0 < u →
    massGap (specU u) ∈ massSpec (specU u) ∧
    (specU u).proj {massGap (specU u)} ≠ 0 ∧
    (∀ B : ℝ, B < 2 * massGap (specU u) → HasFinitePointSpectrumOn (specU u) (Set.Icc 0 B))
  /-- PartFour §3 and Theorem 8.1, PartTwo §6.1. The OS scalar measures give
  the limits of the centered local correlations at integer times, smooth linear
  fields have the stated two-point function, and packets have the direct-integral
  spectral law. The energy and mass spaces are kept separate. -/
  reconstruction : ∀ u, 0 < u → LocalGap.HasReconstruction betaScale u (Gu u) (specU u)
  /-- Joint spectral data for the centered field in the full excited space.
  The mass projections and the nonzero field overlap are derived in Sec3Field. -/
  fields : ∀ u, 0 < u → FieldSpectrum (specU u) (rhoU u)

def PublishedBreakupInputs.visible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (inp : PublishedBreakupInputs H) (u s : ℝ) : Prop :=
  ∃ hu : 0 < u, (inp.fields u hu).visible s

/-- Disordered scaling pair function `a(T, y)` defined concretely via (4.3). -/
def aLimitFromSpectral (aZ : ℝ) (aTildeRho : Measure ℝ) (T y : ℝ) : ℝ :=
  (aZ / (2 * Real.pi)) * besselK0 (kappa * Real.sqrt (T ^ 2 + y ^ 2)) +
    ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (T ^ 2 + y ^ 2)) ∂aTildeRho

/-- Spectral Fourier symbol `â_T(p) = (Z / (2 ω(p))) e^{-T ω(p)} + ∫ e^{-T ω_s(p)} / (2 ω_s(p)) dρ̃(s)`. -/
def aHatFromSpectral (aZ : ℝ) (aTildeRho : Measure ℝ) (T p : ℝ) : ℝ :=
  (aZ / (2 * omegaDisp kappa p)) * Real.exp (-T * omegaDisp kappa p) +
    ∫ s, (Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)) ∂aTildeRho

/-- Fourier-multiplier bilinear form `⟨f, A_T g⟩` defined concretely via Plancherel from a real
Fourier symbol `aHat T p`. -/
def opATFromSymbol (aHat : ℝ → ℝ → ℝ) (T : ℕ) (f g : ℝ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ p : ℝ, (((aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
      starRingEnd ℂ (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r) *
      (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * g r)

/-- Weighted Fourier-multiplier bilinear form `⟨f, (r A_T + A_T r) g⟩` defined concretely via
Plancherel from a real Fourier symbol `aHat T p`. -/
def opATWeightFromSymbol (aHat : ℝ → ℝ → ℝ) (T : ℕ) (f g : ℝ → ℂ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ p : ℝ, (((aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * ((r : ℂ) * f r)) *
        (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * g r) +
       starRingEnd ℂ (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r) *
        (∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * ((r : ℂ) * g r)))

/-- Lattice endpoint at signed half-width x, with the convention of the trial states. -/
def cutEnd (R : ℕ) (x : ℝ) : ℤ :=
  if x < 0 then cutLo R (-2 * x) else cutHi R (2 * x)

/-- Evaluate the dual pair at the actual integer displacement. The lower endpoint is x
and the upper one has coordinate x+y-a before translation by ⌊aR⌋. The two rows of
dual bonds at positive time have separation N_T+1. -/
def dualSample (pair : ℕ → ℕ → ℤ → ℝ) (R : ℕ) (T y x a : ℝ) : ℝ :=
  pair R (if T = 0 then 0 else trapSteps R |T| + 1)
    (⌊a * (R : ℝ)⌋ + cutEnd R (x + y - a) - cutEnd R x)

namespace Columns

def edges (i l h : ℤ) : Finset (Site × Site) :=
  (Finset.Ico l h).map
    ⟨fun y => ((i,y),(i+1,y)),fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩

/-- Kadanoff–Ceva duality and the Lebowitz four-point bound (4.4) for
two disjoint intervals on the same row, at zero field. -/
def RowFour (a : ℕ → ℕ → ℤ → ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ i l h k m : ℤ, l < h → h < k → k < m →
    (R : ℝ)^(1/2 : ℝ) * LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0) (disorderObs R (edges i l h ∪ edges i k m)) ≤
      a R 0 (h-l) * a R 0 (m-k) + a R 0 (k-l) * a R 0 (m-h) + a R 0 (m-l) * a R 0 (k-h)

end Columns

namespace TrialCells
def mesh (R : ℕ) (n : ℤ) : ℝ := (n : ℝ) / R
def kernel (R : ℕ) (u T a r s : ℝ) : ℂ :=
  ((qTrapezoid R u T r s a - dSingle R u r * dSingle R u s : ℝ) : ℂ)

/-- The double Riemann sum on the lattice, with the actual two radii and shift. -/
def latticeTrial (R L : ℕ) (f g : ℝ → ℂ) (u T a : ℝ) : ℂ :=
  (R : ℂ)⁻¹ ^ 2 * ∑ i ∈ Finset.Ico (R : ℤ) (L * (R : ℤ)),
    ∑ j ∈ Finset.Ico (R : ℤ) (L * (R : ℤ)),
      starRingEnd ℂ (f (mesh R i)) * g (mesh R j) *
        kernel R u T a (mesh R i) (mesh R j)

/-- A single subsequence for each finite family of test functions as in (4.6). -/
def CommonLimit (form : ℝ → ℕ → (ℝ → ℂ) → (ℝ → ℂ) → ℂ) : Prop :=
  ∀ (u : ℝ) (T L : ℕ) (r1 : ℝ), 0 < u → 2 ≤ T → 1 ≤ r1 → r1 < (L : ℝ) →
    ∀ (S : Set (ℝ → ℂ)), S.Finite →
      (∀ f ∈ S, Continuous f ∧ ∀ x, x ∉ Icc (1 : ℝ) r1 → f x = 0) →
      ∃ (R : ℕ → ℕ) (corr : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ),
        Tendsto R atTop atTop ∧ ∀ f ∈ S, ∀ g ∈ S,
          form u T f g = (∫ a, corr f g a) ∧ ∀ a,
            Tendsto (fun k => latticeTrial (R k) L f g u T a) atTop (𝓝 (corr f g a))

end TrialCells

namespace Reflection
open LatticeGibbs LatticeGibbs.Planar
def E (β u : ℝ) := state (J β) .plus (fun _ => u)
end Reflection

namespace Rows
open PartTwoCore LatticeGibbs LatticeGibbs.Planar TrialCells
open scoped FourierTransform

/-- A finite observable supported on the two adjacent rows at times -1/R and 0. -/
def Slab (R L : ℕ) (F : (Site → Bool) → ℝ) : Prop :=
  ∀ σ τ : (Site → Bool), (∀ x : Site, (-1 ≤ x.1 ∧ x.1 ≤ 0) → |x.2| ≤ (L:ℤ)*R → σ x = τ x) →
    F σ = F τ

def reflectShift (d : ℕ) (b : ℤ) (x : Site) : Site := ((d:ℤ)-x.1, b+x.2)

def halfSteps (R t : ℕ) := 2 * ((R*t+1)/2)

section
variable {A K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
  (D : OSData A K E) (ult : Ultrafilter ℕ)

def Approx (x : ∀ k, E k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : A, ∀ᶠ k in (ult : Filter ℕ), ‖x k - D.row a k‖ < ε

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The hypotheses apply to general slab observables and local functionals.
The reading is conditioning on the row ceil(Rt/2), followed by identification
with the row at time zero. The heat step has length floor(Rt/2)/R. -/
structure Model (u : ℝ) (M : SpectralFamily H) (ult : Ultrafilter ℕ)
    (A K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (X : ℕ → Type) [∀ k, NormedAddCommGroup (X k)] [∀ k, InnerProductSpace ℂ (X k)] where
  os : OSData A K X
  read : ∀ R : ℕ, ℕ → ((Site → Bool) → ℝ) → X R
  proj : ∀ R : ℕ, ℕ → (X R →L[ℂ] X R)
  heat : ∀ R : ℕ, ℕ → (X R →L[ℂ] X R)
  shift : ∀ R : ℕ, Fin 3 → ℝ → (X R →L[ℂ] X R)
  cont : Fin 3 → ℝ → (K →L[ℂ] K)
  measure : ℕ → Measure (Site → Bool)
  repr : ∀ R, X R →ₗᵢ[ℂ] Lp ℂ 2 (measure R)
  hp : ∀ R m, ‖proj R m‖ ≤ 1
  hh : ∀ R t, ‖heat R t‖ ≤ 1
  hs : ∀ R τ a, ‖shift R τ a‖ ≤ 1
  hc : ∀ τ a, ‖cont τ a‖ ≤ 1
  /-- Reflection and row Markov identity for the square of a conditional mean. -/
  reflect : ∀ R t L : ℕ, 1 ≤ R → 1 ≤ t → ∀ F, Slab R L F →
    ‖read R t F‖^2 = Reflection.E (betaScale R) (fieldScale R u)
      (fun σ => F σ * F (σ ∘ reflectShift (halfSteps R t) 0))
  /-- The analogous centered identity across two primal rows and a lattice shift. -/
  correlate : ∀ R t L : ℕ, 1 ≤ R → 1 ≤ t → ∀ F G, Slab R L F → Slab R L G →
    ∀ τ : Fin 3, ∀ a : ℝ,
    ⟪heat R t (read R t F), shift R τ a (heat R t (read R t G))⟫_ℂ =
      ((cov (Reflection.E (betaScale R) (fieldScale R u))
        F (fun σ => G (σ ∘ reflectShift (R*(2*t+τ.val)) ⌊a*R⌋)) : ℝ) : ℂ)
  /-- PartFour (H2) for positive observables in a fixed slab. Conditional
  expectations on the full and restricted rows differ by the density ratio. -/
  pins : ∀ t L : ℕ, 1 ≤ t → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ m : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ F, Slab R L F → (∀ σ, 0 ≤ F σ) →
      ∀ᵐ σ ∂(measure R), ∃ q : ℝ, 0 < q ∧ |Real.log q| ≤ δ m ∧
        repr R (read R t F) σ = (q : ℂ) * repr R (proj R m (read R t F)) σ
  /-- PartFour (H5)(b) for the compressed vector at positive time. -/
  localize : ∀ t m : ℕ, 1 ≤ t → ∀ z : ∀ R, X R, Ultra.Bdd z →
    Approx os ult (fun R => heat R t (proj R m (z R)))
  /-- PartFour (H4) on the local readings. -/
  convergence : ∀ τ a i j, Tendsto (fun R => ⟪os.row i R, shift R τ a (os.row j R)⟫_ℂ)
    atTop (𝓝 ⟪os.vec i, cont τ a (os.vec j)⟫_ℂ)
  /-- PartTwo §6.1, PartFour §3.2. The spectral representation on the excited
  space (after centering), with physical translation 2πx. -/
  fiber : K → ℝ → H
  spec : ∀ τ : Fin 3, ∀ v w,
    let h : ℝ → ℂ := fun p => ⟪fiber v p, M.semigroup p (τ.val : ℝ) (fiber w p)⟫_ℂ
    Integrable h ∧ ∀ x : ℝ, ⟪v, cont τ (2 * Real.pi * x) w⟫_ℂ = 𝓕⁻ h x

def Available (u : ℝ) (M : SpectralFamily H) (ult : Ultrafilter ℕ) : Prop :=
  ∃ (A K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (X : ℕ → Type) (_ : ∀ k, NormedAddCommGroup (X k)) (_ : ∀ k, InnerProductSpace ℂ (X k)),
    Nonempty (Model u M ult A K X)

/-- Correlation in (4.6) using one fixed nonprincipal ultrafilter, with
a growing cutoff that eventually contains any prescribed test support. -/
def corr (ult : Ultrafilter ℕ) (u : ℝ) (T : ℕ) (f g : ℝ → ℂ) (a : ℝ) :=
  limUnder (ult : Filter ℕ) (fun R => latticeTrial R R f g u T a)

def form (ult : Ultrafilter ℕ) (u : ℝ) (T : ℕ) (f g : ℝ → ℂ) :=
  ∫ a, corr ult u T f g a

end Rows

namespace Disordered

def Bessel (ρ : Measure ℝ) := ∀ r : ℝ, 0 < r →
  Integrable (fun s => 1/(2*Real.pi)*besselK0 (s*r)) ρ

def Leading (ρ : Measure ℝ) := Tendsto
  (fun r => klTransform ρ r / besselK0 (kappa*r)) atTop (𝓝 ((2*M0^2)/(2*Real.pi)))

def pairAtCoupling (β : ℝ) (y : Site) :=
  LatticeGibbs.state (LatticeGibbs.Planar.J β) .plus (fun _ => 0) (fun σ => LatticeGibbs.coord (0,0) σ * LatticeGibbs.coord y σ)

def sample (R n : ℕ) (z : ℤ) :=
  (R:ℝ)^(1/4:ℝ) * pairAtCoupling (betaDual R) (n,z)

/-- The exact disordered scaling parameter of PartFour §5. Truncation
at zero only changes finitely many initial lattice couplings. -/
def coupling (R : ℕ) := max 0 (betaC - 1 / (R:ℝ))

/-- PartFour Theorems 1.1, 5.1 and PartTwo §6.1 for the disordered theory.
The mass, weight and next spectral threshold are not prescribed. -/
def Reconstructed (ρ : Measure ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (M : SpectralFamily K), LocalGap.HasReconstruction coupling 0 (klTransform ρ) M ∧
      Nonempty (FieldSpectrum M ρ) ∧ massGap M ∈ massSpec M ∧
      ∀ B : ℝ, B < 2*massGap M → HasFinitePointSpectrumOn M (Icc 0 B)

/-- Lattice estimate of PartFour Theorem 5.1 at c = −1 and zero field,
in lattice steps, for the exact disordered coupling. -/
def BulkDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ z : Site,
    (R:ℝ) ≤ siteNorm z →
    (R:ℝ)^(1/4:ℝ) * pairAtCoupling (coupling R) z ≤ C * Real.exp (-c * siteNorm z / R)

end Disordered

/-- Section 4 inputs, including the cited row hypotheses for general observables
and duality and correlation inequalities at zero field. -/
structure PublishedTrialInputs (𝔥 : Type*) [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] extends PublishedBreakupInputs 𝔥 where
  /-- Källén–Lehmann measure of the disordered field, PartFour §5.
  The identification with the fixed CIM limit at mass parameter 2 is
  the one in PartFour §5, regime (i) at u = 0. -/
  disMeasure : Measure ℝ
  dis_zero : disMeasure (Iic 0) = 0
  dis_bessel : Disordered.Bessel disMeasure
  dis_model : Disordered.Reconstructed disMeasure
  dis_cim : ∀ r, 0 < r → G0Full 2 r = klTransform disMeasure r
  dis_cont : ∀ r, 0 < r → ContinuousAt (fun m => G0Full m r) 2
  /-- WMTB and Palmer–Tracy, high-temperature scaling asymptotic on the diagonal.
  Only the ratio of pair functions at large distance is an input. -/
  dis_leading : Disordered.Leading disMeasure
  dis_decay : Disordered.BulkDecay
  /-- The fixed nonprincipal ultrafilter for the row construction. -/
  rowFilter : Ultrafilter ℕ
  rowFilter_free : (rowFilter : Filter ℕ) ≤ atTop
  /-- PartFour §3.1 (H1), (H2), (H4), (H5)(b), PartTwo §4.1, §6.1.
  The transfer, conditional-density, approximation and spectral data apply
  to arbitrary slab observables and bounded row sequences. -/
  rows : ∀ u, 0 < u → Rows.Available u (specU u) rowFilter
  /-- Zero-field duality followed by the Gaussian comparison for arbitrary chains. -/
  dual_wick : Endpoints.Wick Disordered.sample
  /-- Kadanoff–Ceva and Lebowitz (4.4) for two horizontal intervals at
  vertical distance at least one. This includes the norm at trial time one. -/
  lebowitz_four_bound : ∀ (R : ℕ) (T r r' a : ℝ), 1 ≤ R → 1 ≤ T → 1 ≤ r → 1 ≤ r' →
    let a13 := dualSample Disordered.sample R T (a - (r' - r) / 2) (-r / 2) a
    let a24 := dualSample Disordered.sample R T (a + (r' - r) / 2) (r / 2) a
    let a12 := dualSample Disordered.sample R 0 r (-r / 2) 0
    let a34 := dualSample Disordered.sample R 0 r' (-r' / 2) 0
    let a14 := dualSample Disordered.sample R T (a + (r' + r) / 2) (-r / 2) a
    let a23 := dualSample Disordered.sample R T (a - (r' + r) / 2) (r / 2) a
    0 ≤ qTrapezoid R 0 T r r' a - a13 * a24 ∧
    qTrapezoid R 0 T r r' a - a13 * a24 ≤ a12 * a34 + a14 * a23
  /-- **Published (`KadanoffCeva` Kramers–Wannier duality at `u = 0`):**
  `D_1(R, 0, r) = a_R(0, r)` for `R ≥ 1`, `r ≥ 1`. -/
  kadanoff_ceva_single : ∀ (R : ℕ) (r : ℝ), 1 ≤ R → 1 ≤ r →
    dSingle R 0 r = dualSample Disordered.sample R 0 r (-r / 2) 0
  /-- The same cited four-point inequality on a single row. -/
  dual_row_four : Columns.RowFour Disordered.sample
  /-- **Published (classical Sturm–Liouville / Rayleigh–Ritz for the half-line Airy operator
  `a = -(1/κ) d²/dϱ² + 2 M_0 ϱ` on `(0, ∞)` with Dirichlet condition at `0`):**
  For every `n ≥ 1` and `ε > 0`, `C_c^∞((0, ∞))` contains an `n`-dimensional subspace spanned by
  smooth compactly supported functions `χ_1, …, χ_n` on `(0, ∞)` (orthonormal in `L²(ℝ)`) such that
  every linear combination `χ = ∑ c_i χ_i` satisfies `airyQuadForm χ ≤ (airyLevel n + ε / 2) ‖χ‖²`. -/
  airy_rayleigh_ritz : ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
    ∃ (χ : Fin n → (ℝ → ℝ)) (a0 b0 : ℝ), 0 < a0 ∧ a0 < b0 ∧
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ ∀ r, r ∉ Set.Icc a0 b0 → χ i r = 0) ∧
      (∀ c : Fin n → ℂ,
        let f : ℝ → ℂ := fun r => ∑ i, c i * (χ i r : ℂ)
        (∫ r : ℝ, ‖f r‖ ^ 2) = ∑ i, ‖c i‖ ^ 2 ∧
        (1 / kappa) * (∫ r : ℝ, ‖deriv f r‖ ^ 2) +
          2 * M0 * (∫ r : ℝ, r * ‖f r‖ ^ 2) ≤
          (airyLevel n + ε / 2) * (∑ i, ‖c i‖ ^ 2))

namespace PublishedTrialInputs

variable {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]

abbrev dualPair (_ : PublishedTrialInputs 𝔥) := Disordered.sample
def aZ (inp : PublishedTrialInputs 𝔥) := (inp.disMeasure {kappa}).toReal
def aTildeRho (inp : PublishedTrialInputs 𝔥) := inp.disMeasure.restrict (Ioi kappa)

/-- Integrated trial correlation defined from the finite lattice, equation (4.6). -/
def trialForm (inp : PublishedTrialInputs 𝔥) := Rows.form inp.rowFilter

/-- Disordered scaling pair function `a(T, y)` defined concretely via (4.3). -/
def aLimit (inp : PublishedTrialInputs 𝔥) (T y : ℝ) : ℝ :=
  aLimitFromSpectral inp.aZ inp.aTildeRho T y

/-- Spectral Fourier symbol `â_T(p)`. -/
def aHat (inp : PublishedTrialInputs 𝔥) (T p : ℝ) : ℝ :=
  aHatFromSpectral inp.aZ inp.aTildeRho T p

/-- Mean `⟨X(S_R)⟩_u^ℓ`. -/
def meanX (_ : PublishedTrialInputs 𝔥) (R : ℕ) (u T r r' a : ℝ) : ℝ :=
  ∫ x, x ∂(xLaw R u T r r' a)

/-- Exponential moment `⟨e^{-2u X(S_R)}⟩_u^ℓ`. -/
def expMomentX (_ : PublishedTrialInputs 𝔥) (R : ℕ) (u T r r' a : ℝ) : ℝ :=
  ∫ x, Real.exp (-2 * u * x) ∂(xLaw R u T r r' a)

/-- Cosh moment `⟨X(S_R)² cosh(2u X(S_R))⟩_u^ℓ`. -/
def coshMomentX (_ : PublishedTrialInputs 𝔥) (R : ℕ) (u T r r' a : ℝ) : ℝ :=
  ∫ x, x ^ 2 * Real.cosh (2 * u * x) ∂(xLaw R u T r r' a)

/-- Fourier-multiplier operator `A_T`. -/
def opAT (inp : PublishedTrialInputs 𝔥) (T : ℕ) (f g : ℝ → ℂ) : ℂ :=
  opATFromSymbol inp.aHat T f g

/-- Weighted Fourier-multiplier operator `r A_T + A_T r`. -/
def opATWeight (inp : PublishedTrialInputs 𝔥) (T : ℕ) (f g : ℝ → ℂ) : ℂ :=
  opATWeightFromSymbol inp.aHat T f g

end PublishedTrialInputs

end IsingWeakFieldParticles
