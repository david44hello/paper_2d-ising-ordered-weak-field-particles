-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Planar
public import FoundationA.Reflect

/-! Reflection in a separating layer of vertices. The exhaustion is symmetrized before
taking the limit. No finite square has to be invariant under translations. -/
@[expose] public section
open Filter Finset Topology
namespace LatticeGibbs
variable {S : Type*} [DecidableEq S] {J : S → S → ℝ} {h : S → ℝ}

theorem state_reflection_cs (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    (r : Equiv.Perm S) (p : S → Prop) (hr : Function.Involutive r)
    (hJr : ∀ x y, J (r x) (r y) = J x y) (hhr : ∀ x, h (r x) = h x)
    (hp : ∀ x, p x → ¬ p (r x))
    (hcut : ∀ x y, p x → ¬ p y → r y ≠ y → J x y = 0)
    {x y : S} (hx : p x) (hy : p y) :
    cov (state J b h) (coord x) (coord (r y)) ^ 2 ≤
    cov (state J b h) (coord x) (coord (r x)) * cov (state J b h) (coord y) (coord (r y)) := by
  classical
  let D (A : Finset S) := A ∪ A.map r.toEmbedding
  have hD : Tendsto D atTop atTop := by
    exact tendsto_atTop_mono (fun A => show A ⊆ D A from subset_union_left) tendsto_id
  have hl (u v : S) : Tendsto (fun A => cov (boxMean J b h (D A)) (coord u) (coord (r v)))
      atTop (𝓝 (cov (state J b h) (coord u) (coord (r v)))) :=
    ((hJ.localConvergence hh b).cov_limit (coord_local _) (coord_local _)).comp hD
  apply le_of_tendsto_of_tendsto ((hl x y).pow 2) ((hl x x).mul (hl y y))
  filter_upwards [hD.eventually (eventually_ge_atTop ({x,y} : Finset S))] with A hA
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
  have hRx : x ∈ Λ := hA (show x ∈ ({x,y} : Finset S) by simp)
  have hRy : y ∈ Λ := hA (show y ∈ ({x,y} : Finset S) by simp)
  have hc := cov_reflection_cs (boxJ J Λ) (boxField J b h Λ) R (fun z => p z)
    (fun u v => hJ.symm u v) (fun z => Subtype.ext (hr z.val)) (fun u v => hJr u v) hg
    (fun z => hp z) (fun u v hu hv hrv => hcut _ _ hu hv (fun e => hrv (Subtype.ext e)))
    (x := ⟨x,hRx⟩) (y := ⟨y,hRy⟩) hx hy
  rw [box_cov J b h hRx (hrΛ _ hRy), box_cov J b h hRx (hrΛ _ hRx),
    box_cov J b h hRy (hrΛ _ hRy)]
  exact hc

namespace Planar
/-- Diagonal comparison for any field and coupling in the ferromagnetic quadrant.
The two diagonal distances are the floor and the ceiling of half the taxicab distance. -/
theorem diag_reflection_bound {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (b : Boundary) (y : Site) :
    let N := (y.1.natAbs + y.2.natAbs) / 2
    let M := y.1.natAbs + y.2.natAbs - N
    1 ≤ N → C β u b 0 y ^ 2 ≤ C β u b 0 (N,N) * C β u b 0 (M,M) := by
  intro N M hn
  let z : Site := (y.1.natAbs,y.2.natAbs)
  let r := face N
  have hx : left N 0 := by
    change (0:ℤ) + 0 < N
    omega
  have hy : left N (r z) := by
    change (N:ℤ) - y.2.natAbs + ((N:ℤ) - y.1.natAbs) < N
    unfold N at *
    omega
  have hc : C β u b 0 (r (r z)) ^ 2 ≤ C β u b 0 (r 0) * C β u b (r z) (r (r z)) :=
    state_reflection_cs (ferro hβ) (fun _ => hu) b r (left N) (involutive N)
      (J_face β N) (fun _ => rfl) (face_disjoint N) (across_zero β N) hx hy
  have hz : r (r z) = z := involutive N _
  have h0 : r 0 = ((N,N) : Site) := by
    change ((N:ℤ)-0, (N:ℤ)-0) = _
    simp
  have hd : z - r z = ((M,M) : Site) := by
    change ((y.1.natAbs : ℤ) - ((N:ℤ) - y.2.natAbs),
      (y.2.natAbs : ℤ) - ((N:ℤ) - y.1.natAbs)) = _
    simp only [Prod.mk.injEq]
    unfold M N
    omega
  rw [hz,h0,C_shift hβ hu b (r z) z,hd] at hc
  rw [C_abs hβ hu b y]
  exact hc

end Planar
end LatticeGibbs
