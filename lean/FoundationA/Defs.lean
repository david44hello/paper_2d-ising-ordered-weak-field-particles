-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Basic

/-! Finite boxes on countable site sets. In a plus box the missing bonds act as positive
fields. Extending configurations by true outside the box also in the free case is only
for evaluating functions on the common configuration space. -/
@[expose] public section
open Filter Topology MeasureTheory
noncomputable section
namespace LatticeGibbs

inductive Boundary where
  | free
  | plus
deriving DecidableEq

variable {S : Type*}

structure Ferro (J : S → S → ℝ) : Prop where
  symm : ∀ x y, J x y = J y x
  nonneg : ∀ x y, 0 ≤ J x y
  summable : ∀ x, Summable (J x)

def coord (x : S) (σ : S → Bool) : ℝ := spin (σ x)

def monomial (A : Finset S) (σ : S → Bool) : ℝ := ∏ x ∈ A, coord x σ

def Local (F : (S → Bool) → ℝ) : Prop :=
  ∃ A : Finset S, ∀ σ τ : S → Bool, (∀ x ∈ A, σ x = τ x) → F σ = F τ

def cov {Ω : Type*} (E : (Ω → ℝ) → ℝ) (F G : Ω → ℝ) : ℝ :=
  E (fun σ => F σ * G σ) - E F * E G

def third {Ω : Type*} (E : (Ω → ℝ) → ℝ) (F G H : Ω → ℝ) : ℝ :=
  E (fun σ => F σ * G σ * H σ) - E (fun σ => F σ * G σ) * E H -
    E (fun σ => F σ * H σ) * E G - E (fun σ => G σ * H σ) * E F + 2 * E F * E G * E H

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

def IsLimit (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (μ : ProbabilityMeasure (S → Bool)) : Prop :=
  ∀ F, Local F → Tendsto (fun Λ => boxMean J b h Λ F) atTop
    (𝓝 (∫ σ, F σ ∂(μ : Measure (S → Bool))))

end LatticeGibbs

namespace TransferGap

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real row transfer on the centered Hilbert space. -/
structure PositiveContraction (T : H →L[ℝ] H) : Prop where
  symmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
  positive : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ
  contract : ∀ x, ‖T x‖ ≤ ‖x‖

def CM (a : ℕ → ℝ) : Prop :=
  ∀ n d j : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1),
    ((-1 : ℝ) ^ i * (Nat.choose j i : ℝ)) * a (n + i * d)

def RowAvg (C : ℕ → ℤ → ℝ) (L n : ℕ) : ℝ :=
  ∑ y ∈ Finset.Ioo (-(L : ℤ)) (L : ℤ), (1 - (y.natAbs : ℝ) / (L : ℝ)) * C n y

end TransferGap
end
