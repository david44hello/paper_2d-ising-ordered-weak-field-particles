-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.RowWindow
public import FoundationA.Reflect
public import FoundationA.BondReflect

/-! Direct proof for the planar Gibbs law. Even displacements reflect through a
layer of sites, odd displacements through bonds. Both pass to the same limit. -/
@[expose] public section
open Filter Topology Finset
namespace LatticeGibbs
variable {S : Type*} [DecidableEq S] {J : S → S → ℝ} {h : S → ℝ}

theorem state_reflection_positive (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    (r : Equiv.Perm S) (p : S → Prop) (hr : Function.Involutive r)
    (hJr : ∀ x y, J (r x) (r y) = J x y) (hhr : ∀ x, h (r x) = h x)
    (hcut : ((∀ x, p x → ¬ p (r x)) ∧ (∀ x y, p x → ¬ p y → r y ≠ y → J x y = 0)) ∨
      ((∀ x, p (r x) ↔ ¬ p x) ∧ (∀ x y, p x → ¬ p y → y ≠ r x → J x y = 0)))
    (F : (S → Bool) → ℝ) (hf : Local F)
    (hp : ∀ σ τ, (∀ x, p x → σ x = τ x) → F σ = F τ) :
    0 ≤ state J b h (fun σ => F σ * F (σ ∘ r)) := by
  classical
  let D (A : Finset S) := A ∪ A.map r.toEmbedding
  have hD : Tendsto D atTop atTop :=
    tendsto_atTop_mono (fun A => show A ⊆ D A from subset_union_left) tendsto_id
  refine ge_of_tendsto ((tendsto_boxMean hJ hh b (hf.prod (hf.relabel r))).comp hD) ?_
  filter_upwards with A
  let Λ := D A
  have hrΛ (z : S) (hz : z ∈ Λ) : r z ∈ Λ := by
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_right _ (mem_map.mpr ⟨z,hz,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      exact mem_union_left _ (by simpa only [Equiv.coe_toEmbedding, hr w] using hw)
  let R : Equiv.Perm Λ := r.subtypeEquiv (p := fun z => z ∈ Λ) (q := fun z => z ∈ Λ)
    (fun z => ⟨hrΛ z, fun hz => by simpa only [hr z] using hrΛ _ hz⟩)
  have hR (z : Λ) : (R z).val = r z := rfl
  have hg (z : Λ) : boxField J b h Λ (R z) = boxField J b h Λ z := by
    have hsum : (∑' v, J (r z) v) = ∑' v, J z v := by
      rw [← r.tsum_eq (J (r z))]
      simp only [hJr]
    have hfin : (∑ v ∈ Λ, J (r z) v) = ∑ v ∈ Λ, J z v := by
      rw [← sum_attach, ← sum_attach Λ (fun v => J z v)]
      change (∑ v : Λ, J (r z) v) = ∑ v : Λ, J z v
      rw [← Equiv.sum_comp R (fun v => J (r z) v)]
      simp only [hR,hJr]
    cases b <;> simp only [boxField, hR, hhr, hsum, hfin]
  let f := fun σ : Λ → Bool => F (extend Λ σ)
  have hdep (σ τ : Λ → Bool) (hst : ∀ x : Λ, p x → σ x = τ x) : f σ = f τ := by
    apply hp
    intro x hx
    unfold extend
    split
    · exact hst _ hx
    · rfl
  have he (σ : Λ → Bool) : extend Λ σ ∘ r = extend Λ (σ ∘ R) := by
    funext x
    by_cases hx : x ∈ Λ
    · simp only [Function.comp_apply, extend, dite_eq_left (hrΛ x hx), dite_eq_left hx]
      rfl
    · have hn : r x ∉ Λ := fun h => hx (by simpa only [hr x] using hrΛ _ h)
      simp [extend, hx, hn]
  change 0 ≤ gibbsMean (boxJ J Λ) (boxField J b h Λ)
    (fun σ => F (extend Λ σ) * F (extend Λ σ ∘ r))
  simp only [he]
  rcases hcut with ⟨hd,hno⟩ | ⟨hd,hno⟩
  · exact reflection_positive (boxJ J Λ) (boxField J b h Λ) R (fun z => p z)
      (fun u v => hJ.symm u v) (fun z => Subtype.ext (hr z.val))
      (fun u v => hJr u v) hg (fun z => hd z)
      (fun u v hu hv hrv => hno _ _ hu hv (fun e => hrv (Subtype.ext e))) f hdep
  · exact bond_reflection_positive (boxJ J Λ) (boxField J b h Λ) R (fun z => p z)
      (fun u v => hJ.symm u v) (fun u v => hJ.nonneg u v) (fun z => Subtype.ext (hr z.val))
      (fun u v => hJr u v) hg (fun z => hd z)
      (fun u v hu hv hrv => hno _ _ hu hv (fun e => hrv (Subtype.ext e))) f hdep

namespace Planar
open TransferGap
variable {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (b : Boundary)
include hβ hu

theorem lag_nonneg (F : Past) (n : ℕ) : 0 ≤ lag β u b F n := by
  let k : ℤ := (n : ℤ) + 1
  let p := fun z : Site => 2*z.1 < k
  have hr (z : Site) : rowRef (n+1) z = (k-z.1,z.2) := by simp [rowRef,k]
  have hj (x y : Site) : J β (rowRef (n+1) x) (rowRef (n+1) y) = J β x y := by
    simp only [hr, J, sub_sub_sub_cancel_left, abs_sub_comm y.1 x.1]
  refine state_reflection_positive (ferro hβ) (fun _ => hu) b (rowRef (n+1)) p
    (fun z => (rowRef (n+1)).left_inv z) hj (fun _ => rfl) ?_ F.f F.loc
    (fun σ τ h => F.dep σ τ fun z hz => h z (by unfold p k; omega))
  by_cases hpar : k % 2 = 0
  · left
    constructor
    · intro x hx; unfold p at *; rw [hr]; dsimp; omega
    · intro x y hx hy hne
      have hne' : k - y.1 ≠ y.1 := fun e => hne (by rw [hr, e])
      unfold p at hx hy
      exact ite_eq_right (by simp only [abs_eq_max_neg]; omega)
  · right
    constructor
    · intro x; unfold p; rw [hr]; dsimp; omega
    · intro x y hx hy hne
      rw [hr] at hne
      unfold p at hx hy
      apply ite_eq_right
      intro he
      simp only [abs_eq_max_neg] at he
      apply hne
      ext <;> dsimp <;> omega

theorem lag_cm (F : Past) : CM (lag β u b F) :=
  cm_of_diff_family (lag β u b) (lag_nonneg hβ hu b) (lag_bounded hβ hu b)
    (fun f d => ⟨f.diff d, lag_diff hβ hu b f d⟩) F

/-- Alternating finite differences of the actual row-averaged covariance.
No transfer representation, spectral theorem or spectral-gap input. -/
theorem row_transfer_cm (n d j L : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    0 ≤ ∑ i ∈ range (j+1), ((-1:ℝ)^i * (Nat.choose j i : ℝ)) *
      ∑ y ∈ Ioo (-(L:ℤ)) (L:ℤ), (1 - (y.natAbs:ℝ) / L) * C β u b 0 ((n+i*d : ℕ),y) := by
  have h := (lag_cm hβ hu b (window (mag β u b) L)).const_mul
    (show 0 ≤ (L:ℝ)⁻¹ by positivity) (n-1) d j
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  dsimp only
  rw [← rowAvg_eq_lag hβ hu b hL, show n-1+i*d+1 = n+i*d by omega]
  rfl

end Planar
end LatticeGibbs
