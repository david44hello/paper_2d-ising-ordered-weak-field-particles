-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import Mathlib

@[expose] public section
namespace LatticeGibbs

/-! ### Finite spins and the infinite-volume plus state -/
def spin (b : Bool) : ℝ := if b then 1 else -1
section Finite
variable {V : Type*} [Fintype V]
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / ((2:ℕ):ℝ)) * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + ∑ u, g u * spin (σ u)
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (interaction J g σ)
variable [DecidableEq V]
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J g σ
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g
end Finite
end LatticeGibbs
noncomputable section
open Filter Topology MeasureTheory
namespace LatticeGibbs
inductive Boundary where
  | free
  | plus
deriving DecidableEq
variable {S : Type*}
def coord (x : S) (σ : S → Bool) : ℝ := spin (σ x)
def cov {Ω : Type*} (E : (Ω → ℝ) → ℝ) (F G : Ω → ℝ) : ℝ :=
  E (fun σ => F σ * G σ) - E F * E G
def boxJ (J : S → S → ℝ) (Λ : Finset S) (x y : Λ) : ℝ := J x y
def boxField (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S) (x : Λ) : ℝ :=
  match b with
  | .free => h x
  | .plus => h x + ((∑' y, J x y) - ∑ y ∈ Λ, J x y)
variable [DecidableEq S]
def extend (Λ : Finset S) (σ : Λ → Bool) (x : S) : Bool :=
  if hx : x ∈ Λ then σ ⟨x, hx⟩ else true
def boxMean (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    (F : (S → Bool) → ℝ) : ℝ :=
  gibbsMean (boxJ J Λ) (boxField J b h Λ) (fun σ => F (extend Λ σ))
def state (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (F : (S → Bool) → ℝ) : ℝ :=
  limUnder atTop (fun Λ => boxMean J b h Λ F)
end LatticeGibbs
namespace LatticeGibbs.Planar

/-! ### Square lattice sites -/
abbrev Site := ℤ × ℤ
def J (β : ℝ) (x y : Site) : ℝ :=
  if |x.1 - y.1| + |x.2 - y.2| = 1 then β else 0
noncomputable def C (β u : ℝ) (b : Boundary) (x y : Site) : ℝ :=
  cov (state (J β) b (fun _ => u)) (coord x) (coord y)
end LatticeGibbs.Planar
namespace PartTwoCore
open MeasureTheory Filter
open scoped InnerProductSpace

/-! ### Dense local readings and their limiting inner products -/
structure OSData (Test H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] where
  vec : Test → H
  row : Test → ∀ k, E k
  total : (Submodule.span ℂ (Set.range vec)).topologicalClosure = ⊤
  gram : ∀ a b, Tendsto (fun k => ⟪row a k, row b k⟫_ℂ) atTop (nhds ⟪vec a, vec b⟫_ℂ)
namespace Ultra
variable {E F G : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)]
  [∀ k, InnerProductSpace ℂ (F k)] [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] {ω : Ultrafilter ℕ}
def Bdd (x : ∀ k, E k) : Prop := ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C
end Ultra
end PartTwoCore
end

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ContDiff InnerProductSpace
namespace IsingWeakFieldParticles

/-! ### Critical coupling and the ordered temperature scale -/
def betaC : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)
def betaScale (R : ℕ) : ℝ := betaC + 1 / (R : ℝ)
def fieldScale (R : ℕ) (u : ℝ) : ℝ := u / (R : ℝ) ^ (15 / 8 : ℝ)
def M0 : ℝ := (8 * Real.sqrt 2) ^ (1 / 8 : ℝ)
def kappa : ℝ := 4
def mu : ℝ := 2 * kappa
def kLat (R : ℕ) : ℝ := (Real.sinh (2 * betaScale R))⁻¹ ^ 2
def qLat (R : ℕ) (z : ℝ) : ℝ := (1 - kLat R * z) * (kLat R / z - 1)

/-! ### Bessel kernel and the spectral measures -/
def besselK0 (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)
def klTransform (ρ : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂ρ
def omegaDisp (s p : ℝ) : ℝ := Real.sqrt (s ^ 2 + p ^ 2)
def airyC1 : ℝ := 1 / ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ))
def airyC2 : ℝ := 1 / ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ))

/-! ### Airy levels for the half-line comparison -/
def airyProd1 (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((3 * j + 1 : ℕ) : ℝ)
def airyProd2 (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((3 * j + 2 : ℕ) : ℝ)
def airyAi (x : ℝ) : ℝ :=
  airyC1 * (∑' k : ℕ, airyProd1 k * x ^ (3 * k) / (Nat.factorial (3 * k) : ℝ)) -
    airyC2 * (∑' k : ℕ, airyProd2 k * x ^ (3 * k + 1) / (Nat.factorial (3 * k + 1) : ℝ))
def airyZeroSet : Set ℝ := {z : ℝ | 0 < z ∧ airyAi (-z) = 0}
def airyZero : ℕ → ℝ
  | 0 => 0
  | n + 1 => sInf {z : ℝ | z ∈ airyZeroSet ∧ airyZero n < z}
def airyLevel (n : ℕ) : ℝ :=
  airyZero n * (2 * M0) ^ (2 / 3 : ℝ) / kappa ^ (1 / 3 : ℝ)

/-! ### Atoms and particle multiplicity in the mass fiber -/
def atomSet (ρ : Measure ℝ) (S : Set ℝ) : Set ℝ :=
  {s : ℝ | s ∈ S ∧ 0 < ρ {s}}
def atomCount (ρ : Measure ℝ) (S : Set ℝ) : ℕ∞ :=
  (atomSet ρ S).encard
def IsFiniteAtomicOn (ρ : Measure ℝ) (S : Set ℝ) : Prop :=
  ∃ F : Finset ℝ, (∀ s ∈ F, s ∈ S) ∧
    ρ.restrict S = ∑ s ∈ F, ρ {s} • Measure.dirac s
def subspaceDim {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Submodule ℂ E) : ℕ∞ :=
  sSup {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ ∃ f : (Fin n → ℂ) →ₗ[ℂ] W, Function.Injective f}

/-! ### Mass projections and the energy semigroup at fixed momentum -/
structure SpectralFamily (𝔥 : Type*) [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] where
  proj : Set ℝ → (𝔥 →L[ℂ] 𝔥)
  specMeas : 𝔥 → Measure ℝ
  semigroup : ℝ → ℝ → (𝔥 →L[ℂ] 𝔥)
  proj_empty : proj ∅ = 0
  proj_nonneg : proj (Set.Ici (0 : ℝ)) = 1
  proj_idem : ∀ A : Set ℝ, MeasurableSet A → (proj A).comp (proj A) = proj A
  proj_inter : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    proj (A ∩ B) = (proj A).comp (proj B)
  proj_selfAdjoint : ∀ A : Set ℝ, MeasurableSet A → ∀ v w : 𝔥,
    ⟪proj A v, w⟫_ℂ = ⟪v, proj A w⟫_ℂ
  proj_union_disjoint : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B → Disjoint A B →
    proj (A ∪ B) = proj A + proj B
  proj_iUnion_eq_zero : ∀ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n)) →
    (∀ n, proj (A n) = 0) → proj (⋃ n, A n) = 0
  specMeas_apply : ∀ (w : 𝔥) (A : Set ℝ), MeasurableSet A →
    specMeas w A = ENNReal.ofReal (‖proj A w‖ ^ 2)
  specMeas_Iio_zero : ∀ w : 𝔥, specMeas w (Set.Iio (0 : ℝ)) = 0
  semigroup_inner : ∀ (P τ : ℝ), 0 ≤ τ → ∀ w : 𝔥,
    (⟪w, semigroup P τ w⟫_ℂ).re = ∫ s, Real.exp (-τ * omegaDisp s P) ∂(specMeas w)
  semigroup_sub_norm_sq : ∀ (P c : ℝ) (w : 𝔥),
    ‖semigroup P 1 w - (c : ℂ) • w‖ ^ 2 =
      ∫ s, (Real.exp (-omegaDisp s P) - c) ^ 2 ∂(specMeas w)
  semigroup_sq_expand : ∀ (P c : ℝ) (w : 𝔥),
    ‖semigroup P 1 w - (c : ℂ) • w‖ ^ 2 =
      (⟪w, semigroup P 2 w⟫_ℂ).re - 2 * c * (⟪w, semigroup P 1 w⟫_ℂ).re + c ^ 2 * ‖w‖ ^ 2
def massSpec {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (E : SpectralFamily 𝔥) : Set ℝ :=
  {s : ℝ | ∀ ε : ℝ, 0 < ε → E.proj (Set.Ioo (s - ε) (s + ε)) ≠ 0}
def massGap {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (E : SpectralFamily 𝔥) : ℝ :=
  sInf (massSpec E)
def eigenspace {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (E : SpectralFamily 𝔥) (s : ℝ) : Submodule ℂ 𝔥 :=
  LinearMap.range (E.proj {s}).toLinearMap
def particleMultiplicity {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (s : ℝ) : ℕ∞ :=
  subspaceDim (eigenspace E s)
def particleCountWithMult {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (S : Set ℝ) : ℕ∞ :=
  subspaceDim (LinearMap.range (E.proj S).toLinearMap)
def nthParticleMass {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (n : ℕ) : ℝ :=
  sInf {x : ℝ | (n : ℕ∞) ≤ particleCountWithMult E (Set.Iic x)}
def HasFinitePointSpectrumOn {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (S : Set ℝ) : Prop :=
  ∃ F : Finset ℝ,
    (∀ s ∈ F, s ∈ S ∧ s ∈ massSpec E ∧ E.proj {s} ≠ 0 ∧ particleMultiplicity E s < ⊤) ∧
    (massSpec E ∩ S = (F : Set ℝ)) ∧
    E.proj S = ∑ s ∈ F, E.proj {s}
abbrev Site : Type := ℤ × ℤ
def siteNorm (x : Site) : ℝ := Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)
def mLat (R : ℕ) (u : ℝ) : ℝ :=
  LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
    (LatticeGibbs.coord (0, 0))
def twoPt0Lat (R : ℕ) (y : Site) : ℝ :=
  LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0)
    (fun σ => LatticeGibbs.coord (0, 0) σ * LatticeGibbs.coord y σ)
def covLat (R : ℕ) (u : ℝ) (x y : Site) : ℝ :=
  LatticeGibbs.Planar.C (betaScale R) (fieldScale R u) .plus x y
def cov0Lat (R : ℕ) (y : Site) : ℝ :=
  covLat R 0 (0, 0) y
def trapSteps (R : ℕ) (T : ℝ) : ℕ := max 2 ⌊T * (R : ℝ)⌋₊

/-! ### Horizontal cuts and the discrete trapezoid -/
def cutLo (R : ℕ) (r : ℝ) : ℤ := ⌈(-r / 2) * (R : ℝ)⌉
def cutHi (R : ℕ) (r : ℝ) : ℤ := cutLo R r + ⌊r * (R : ℝ)⌋
def bondsI (R : ℕ) (r : ℝ) : Finset (Site × Site) :=
  (Finset.Ico (cutLo R r) (cutHi R r)).map
    ⟨fun y => (((-1 : ℤ), y), ((0 : ℤ), y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩
def bondsJ (R : ℕ) (T r' a : ℝ) : Finset (Site × Site) :=
  let N : ℤ := (trapSteps R T : ℤ)
  let b := ⌊a * (R : ℝ)⌋
  (Finset.Ico (b + cutLo R r') (b + cutHi R r')).map
    ⟨fun y => ((N, y), (N + 1, y)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩
def disorderObs (R : ℕ) (γ : Finset (Site × Site)) (σ : Site → Bool) : ℝ :=
  ∏ e ∈ γ, Real.exp (-2 * betaScale R * LatticeGibbs.coord e.1 σ * LatticeGibbs.coord e.2 σ)
def WellOrientedBonds (γ : Finset (Site × Site)) : Prop :=
  ∀ e ∈ γ,
    (|e.1.1 - e.2.1| + |e.1.2 - e.2.2| = 1) ∧
    (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2))

/-! ### Zero-field duality and the bound by pairings -/
namespace Endpoints
abbrev Bonds := Finset (Site × Site)
def link (γ : Bonds) (x y : Site) : Bool := decide ((x,y) ∈ γ)
def flux (γ : Bonds) (p : Site) : Bool :=
  let i := p.1
  let j := p.2
  (link γ (i,j-1) (i+1,j-1) ^^ link γ (i,j) (i+1,j)) ^^
    (link γ (i,j-1) (i,j) ^^ link γ (i+1,j-1) (i+1,j))
def span (p q : Site) : ℤ := max |p.1-q.1| |p.2-q.2|
def two (a : ℕ → ℕ → ℤ → ℝ) (R : ℕ) (p q : Site) : ℝ :=
  a R (span p q).toNat (min |p.1-q.1| |p.2-q.2|)
def Wick (a : ℕ → ℕ → ℤ → ℝ) : Prop := by
  classical
  exact ∀ (R : ℕ), 1 ≤ R → ∀ (γ : Bonds), WellOrientedBonds γ →
    ∀ (m : ℕ) (p : Fin m × Bool → Site), Function.Injective p →
      (∀ q, flux γ q = true ↔ ∃ i, p i = q) →
      (R:ℝ)^((m:ℝ)/4) * LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R))
        .plus (fun _ => 0) (disorderObs R γ) ≤
        ∑ perm : Equiv.Perm (Fin m × Bool), ∏ i : Fin m, two a R (p (perm (i,false))) (p (perm (i,true)))
end Endpoints
def qTrapezoid (R : ℕ) (u T r r' a : ℝ) : ℝ :=
  (R : ℝ) ^ (1 / 2 : ℝ) *
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R (bondsI R r ∪ bondsJ R T r' a))
def dSingle (R : ℕ) (u r : ℝ) : ℝ :=
  (R : ℝ) ^ (1 / 4 : ℝ) *
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R u)
      (disorderObs R (bondsI R r))
def betaDual (R : ℕ) : ℝ :=
  let y := (Real.sinh (2 * betaScale R))⁻¹
  (1 / 2 : ℝ) * Real.log (y + Real.sqrt (y ^ 2 + 1))

/-! ### Diagonal form-factor expansion -/
namespace FormFactor
variable {p : ℕ}
def vandSq (x : Fin p → ℝ) := ∏ i, ∏ j, if i = j then (1 : ℝ) else |x i - x j|
def cross (x y : Fin p → ℝ) := ∏ i, ∏ j, (1 - x i * y j)
def body (A B : ℝ → ℝ) (x y : Fin p → ℝ) :=
  ((∏ i, A (x i)) * (∏ i, B (y i))) * (vandSq x * vandSq y / cross x y ^ 2)
def cube (μ : Measure ℝ) (p : ℕ) : Measure (Fin p → ℝ) := Measure.pi (fun _ => μ)
def term (R N p : ℕ) : ℝ :=
  if p = 0 then 0 else
    let μ := volume.restrict (Ioo (0 : ℝ) (kLat R))
    let A := fun z => Real.sqrt (qLat R z) * z ^ N
    let B := fun z => (Real.sqrt (qLat R z))⁻¹ * z ^ N
    (1 / Real.pi ^ 2) ^ p / (Nat.factorial p : ℝ) ^ 2 *
      ∫ x, ∫ y, body A B x y ∂cube μ p ∂cube μ p
end FormFactor

/-! ### Inputs for the ordered phase at zero magnetic field -/
structure PublishedZeroFieldInputs where
  cov0Lat_diag_tendsto_zero : ∀ R : ℕ, 1 ≤ R →
    Tendsto (fun N : ℕ => cov0Lat R (N, N)) atTop (𝓝 (0 : ℝ))
  low_temperature_expansion : ∀ R : ℕ, 1 ≤ R → ∀ N : ℕ, 1 ≤ N →
    twoPt0Lat R (N,N) = (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) * (1 + ∑' j, FormFactor.term R N j)
  short_dist_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (y : Site), 1 ≤ R → y ≠ (0, 0) →
    siteNorm y ≤ (R : ℝ) → twoPt0Lat R y ≤ C * (siteNorm y) ^ (-(1 / 4 : ℝ))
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
  bernstein_theorem : ∀ (k : ℝ → ℝ), ContinuousOn k (Set.Ioi 0) →
    (∀ (j : ℕ) (t ε : ℝ), 0 < t → 0 < ε →
      0 ≤ ∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) * k (t + (i : ℝ) * ε)) →
    ∃ lam : Measure ℝ, lam (Set.Iio (0 : ℝ)) = 0 ∧
      ∀ t : ℝ, 0 < t →
        Integrable (fun s => Real.exp (-t * s)) lam ∧
        k t = ∫ s, Real.exp (-t * s) ∂lam
/-! ### Approximation of local tests and spectral reconstruction -/
namespace LocalGap
open LatticeGibbs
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
def packetWeight (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖∫ q : ℝ × ℝ, (f q : ℂ) *
    Complex.exp (-(q.1 : ℂ) * (z.1 : ℂ) + Complex.I * (z.2 : ℂ) * (q.2 : ℂ))‖ ^ 2

/-! ### Energy and momentum representation of the centered field -/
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
def FieldSpectrum.visible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : SpectralFamily H} {ρ : Measure ℝ}
    (F : FieldSpectrum M ρ) (s : ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ q, f q ≠ 0 → 0 < q.1) ∧ 0 < ∫⁻ p, M.specMeas (F.wave f p) {s}

/-! ### Additional hypotheses for positive magnetic field -/
structure PublishedBreakupInputs (𝔥 : Type*) [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] extends PublishedZeroFieldInputs where
  Mu : ℝ → ℝ
  Mu_zero : Mu 0 = M0
  mag_scaling_limit : ∀ u : ℝ, 0 < u →
    Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u) atTop (𝓝 (Mu u))
  Gu : ℝ → ℝ → ℝ
  rhoU : ℝ → Measure ℝ
  rhoU_zero_mass : ∀ u : ℝ, 0 < u → rhoU u {0} = 0
  rhoU_Iio_zero : ∀ u : ℝ, 0 < u → rhoU u (Set.Iio (0 : ℝ)) = 0
  Gu_kl : ∀ (u r : ℝ), 0 < u → 0 < r →
    Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) (rhoU u) ∧
    Gu u r = klTransform (rhoU u) r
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
  specU : ℝ → SpectralFamily 𝔥
  partFour_thm1_1 : ∀ u : ℝ, 0 < u →
    massGap (specU u) ∈ massSpec (specU u) ∧
    (specU u).proj {massGap (specU u)} ≠ 0 ∧
    (∀ B : ℝ, B < 2 * massGap (specU u) → HasFinitePointSpectrumOn (specU u) (Set.Icc 0 B))
  reconstruction : ∀ u, 0 < u → LocalGap.HasReconstruction betaScale u (Gu u) (specU u)
  fields : ∀ u, 0 < u → FieldSpectrum (specU u) (rhoU u)
def PublishedBreakupInputs.visible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (inp : PublishedBreakupInputs H) (u s : ℝ) : Prop :=
  ∃ hu : 0 < u, (inp.fields u hu).visible s

def cutEnd (R : ℕ) (x : ℝ) : ℤ :=
  if x < 0 then cutLo R (-2 * x) else cutHi R (2 * x)
def dualSample (pair : ℕ → ℕ → ℤ → ℝ) (R : ℕ) (T y x a : ℝ) : ℝ :=
  pair R (if T = 0 then 0 else trapSteps R |T| + 1)
    (⌊a * (R : ℝ)⌋ + cutEnd R (x + y - a) - cutEnd R x)

/-! ### Dual correlations for horizontal intervals -/
namespace Columns
def edges (i l h : ℤ) : Finset (Site × Site) :=
  (Finset.Ico l h).map
    ⟨fun y => ((i,y),(i+1,y)),fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2⟩
def RowFour (a : ℕ → ℕ → ℤ → ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ i l h k m : ℤ, l < h → h < k → k < m →
    (R : ℝ)^(1/2 : ℝ) * LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => 0) (disorderObs R (edges i l h ∪ edges i k m)) ≤
      a R 0 (h-l) * a R 0 (m-k) + a R 0 (k-l) * a R 0 (m-h) + a R 0 (m-l) * a R 0 (k-h)
end Columns

namespace Reflection
open LatticeGibbs LatticeGibbs.Planar
def E (β u : ℝ) := state (J β) .plus (fun _ => u)
end Reflection

/-! ### Conditional expectations, localization and limiting matrix elements -/
namespace Rows
open PartTwoCore LatticeGibbs LatticeGibbs.Planar
open scoped FourierTransform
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
  reflect : ∀ R t L : ℕ, 1 ≤ R → 1 ≤ t → ∀ F, Slab R L F →
    ‖read R t F‖^2 = Reflection.E (betaScale R) (fieldScale R u)
      (fun σ => F σ * F (σ ∘ reflectShift (halfSteps R t) 0))
  correlate : ∀ R t L : ℕ, 1 ≤ R → 1 ≤ t → ∀ F G, Slab R L F → Slab R L G →
    ∀ τ : Fin 3, ∀ a : ℝ,
    ⟪heat R t (read R t F), shift R τ a (heat R t (read R t G))⟫_ℂ =
      ((cov (Reflection.E (betaScale R) (fieldScale R u))
        F (fun σ => G (σ ∘ reflectShift (R*(2*t+τ.val)) ⌊a*R⌋)) : ℝ) : ℂ)
  pins : ∀ t L : ℕ, 1 ≤ t → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ m : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ F, Slab R L F → (∀ σ, 0 ≤ F σ) →
      ∀ᵐ σ ∂(measure R), ∃ q : ℝ, 0 < q ∧ |Real.log q| ≤ δ m ∧
        repr R (read R t F) σ = (q : ℂ) * repr R (proj R m (read R t F)) σ
  localize : ∀ t m : ℕ, 1 ≤ t → ∀ z : ∀ R, X R, Ultra.Bdd z →
    Approx os ult (fun R => heat R t (proj R m (z R)))
  convergence : ∀ τ a i j, Tendsto (fun R => ⟪os.row i R, shift R τ a (os.row j R)⟫_ℂ)
    atTop (𝓝 ⟪os.vec i, cont τ a (os.vec j)⟫_ℂ)
  fiber : K → ℝ → H
  spec : ∀ τ : Fin 3, ∀ v w,
    let h : ℝ → ℂ := fun p => ⟪fiber v p, M.semigroup p (τ.val : ℝ) (fiber w p)⟫_ℂ
    Integrable h ∧ ∀ x : ℝ, ⟪v, cont τ (2 * Real.pi * x) w⟫_ℂ = 𝓕⁻ h x
def Available (u : ℝ) (M : SpectralFamily H) (ult : Ultrafilter ℕ) : Prop :=
  ∃ (A K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (X : ℕ → Type) (_ : ∀ k, NormedAddCommGroup (X k)) (_ : ∀ k, InnerProductSpace ℂ (X k)),
    Nonempty (Model u M ult A K X)
end Rows

/-! ### Disordered theory and its large-distance asymptotic -/
namespace Disordered
def Bessel (ρ : Measure ℝ) := ∀ r : ℝ, 0 < r →
  Integrable (fun s => 1/(2*Real.pi)*besselK0 (s*r)) ρ
def Leading (ρ : Measure ℝ) := Tendsto
  (fun r => klTransform ρ r / besselK0 (kappa*r)) atTop (𝓝 ((2*M0^2)/(2*Real.pi)))
def pairAtCoupling (β : ℝ) (y : Site) :=
  LatticeGibbs.state (LatticeGibbs.Planar.J β) .plus (fun _ => 0) (fun σ => LatticeGibbs.coord (0,0) σ * LatticeGibbs.coord y σ)
def sample (R n : ℕ) (z : ℤ) :=
  (R:ℝ)^(1/4:ℝ) * pairAtCoupling (betaDual R) (n,z)
def coupling (R : ℕ) := max 0 (betaC - 1 / (R:ℝ))
def Reconstructed (ρ : Measure ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (M : SpectralFamily K), LocalGap.HasReconstruction coupling 0 (klTransform ρ) M ∧
      Nonempty (FieldSpectrum M ρ) ∧ massGap M ∈ massSpec M ∧
      ∀ B : ℝ, B < 2*massGap M → HasFinitePointSpectrumOn M (Icc 0 B)
def BulkDecay : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ z : Site,
    (R:ℝ) ≤ siteNorm z →
    (R:ℝ)^(1/4:ℝ) * pairAtCoupling (coupling R) z ≤ C * Real.exp (-c * siteNorm z / R)
end Disordered

/-! ### Inputs used in addition for the variational argument -/
structure PublishedTrialInputs (𝔥 : Type*) [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] extends PublishedBreakupInputs 𝔥 where
  disMeasure : Measure ℝ
  dis_zero : disMeasure (Iic 0) = 0
  dis_bessel : Disordered.Bessel disMeasure
  dis_model : Disordered.Reconstructed disMeasure
  dis_cim : ∀ r, 0 < r → G0Full 2 r = klTransform disMeasure r
  dis_cont : ∀ r, 0 < r → ContinuousAt (fun m => G0Full m r) 2
  dis_leading : Disordered.Leading disMeasure
  dis_decay : Disordered.BulkDecay
  rowFilter : Ultrafilter ℕ
  rowFilter_free : (rowFilter : Filter ℕ) ≤ atTop
  rows : ∀ u, 0 < u → Rows.Available u (specU u) rowFilter
  dual_wick : Endpoints.Wick Disordered.sample
  lebowitz_four_bound : ∀ (R : ℕ) (T r r' a : ℝ), 1 ≤ R → 1 ≤ T → 1 ≤ r → 1 ≤ r' →
    let a13 := dualSample Disordered.sample R T (a - (r' - r) / 2) (-r / 2) a
    let a24 := dualSample Disordered.sample R T (a + (r' - r) / 2) (r / 2) a
    let a12 := dualSample Disordered.sample R 0 r (-r / 2) 0
    let a34 := dualSample Disordered.sample R 0 r' (-r' / 2) 0
    let a14 := dualSample Disordered.sample R T (a + (r' + r) / 2) (-r / 2) a
    let a23 := dualSample Disordered.sample R T (a - (r' + r) / 2) (r / 2) a
    0 ≤ qTrapezoid R 0 T r r' a - a13 * a24 ∧
    qTrapezoid R 0 T r r' a - a13 * a24 ≤ a12 * a34 + a14 * a23
  kadanoff_ceva_single : ∀ (R : ℕ) (r : ℝ), 1 ≤ R → 1 ≤ r →
    dSingle R 0 r = dualSample Disordered.sample R 0 r (-r / 2) 0
  dual_row_four : Columns.RowFour Disordered.sample
  airy_rayleigh_ritz : ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
    ∃ (χ : Fin n → (ℝ → ℝ)) (a0 b0 : ℝ), 0 < a0 ∧ a0 < b0 ∧
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ ∀ r, r ∉ Set.Icc a0 b0 → χ i r = 0) ∧
      (∀ c : Fin n → ℂ,
        let f : ℝ → ℂ := fun r => ∑ i, c i * (χ i r : ℂ)
        (∫ r : ℝ, ‖f r‖ ^ 2) = ∑ i, ‖c i‖ ^ 2 ∧
        (1 / kappa) * (∫ r : ℝ, ‖deriv f r‖ ^ 2) +
          2 * M0 * (∫ r : ℝ, r * ‖f r‖ ^ 2) ≤
          (airyLevel n + ε / 2) * (∑ i, ‖c i‖ ^ 2))

open scoped ENNReal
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

/-! # Selected results on the ordered planar Ising scaling limit

Theorems 1.1 and 4.1. These are conditional
on the three nested input structures specified above. -/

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
      u ^ (-(2 / 3 : ℝ)) * (nthParticleMass (inp.specU u) n - mu) ≤ airyLevel n + ε) := by sorry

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
        ((Nat.ceil (c / u) : ℕ) : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo a b)) := by sorry

end IsingWeakFieldParticles.Paper
