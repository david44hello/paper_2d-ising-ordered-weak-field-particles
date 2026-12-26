-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.State

/-! Exact covariance under relabelling finite boxes and the resulting symmetries of the
thermodynamic states. A translate of a box need not be the same box. -/
@[expose] public section
open Filter Finset Topology
namespace LatticeGibbs
variable {S : Type*} [DecidableEq S] {J : S → S → ℝ} {h : S → ℝ} {F : (S → Bool) → ℝ}

def boxEquiv (e : Equiv.Perm S) (Λ : Finset S) : Λ ≃ ↥(Λ.map e.toEmbedding) :=
  e.subtypeEquiv (p := fun x => x ∈ Λ) (q := fun x => x ∈ Λ.map e.toEmbedding)
    (by intro x; simp)

omit [DecidableEq S] in
theorem boxField_symm (e : Equiv.Perm S) (hJ : ∀ x y, J (e x) (e y) = J x y)
    (hh : ∀ x, h (e x) = h x) (b : Boundary) (Λ : Finset S) (x : Λ) :
    boxField J b h (Λ.map e.toEmbedding) (boxEquiv e Λ x) = boxField J b h Λ x := by
  have he : (boxEquiv e Λ x).val = e x := rfl
  have hs : (∑' y, J (e x) y) = ∑' y, J x y := by
    rw [← e.tsum_eq (J (e x))]
    simp only [hJ]
  cases b <;> simp only [boxField, he, hh, hs, sum_map, Equiv.coe_toEmbedding, hJ]

theorem boxMean_symm (e : Equiv.Perm S) (hJ : ∀ x y, J (e x) (e y) = J x y)
    (hh : ∀ x, h (e x) = h x) (b : Boundary) (Λ : Finset S) (F : (S → Bool) → ℝ) :
    boxMean J b h (Λ.map e.toEmbedding) (fun σ => F (σ ∘ e)) = boxMean J b h Λ F := by
  let E := boxEquiv e Λ
  let Δ := Λ.map e.toEmbedding
  have he := gibbsMean_relabel E (boxJ J Λ) (boxJ J Δ) (boxField J b h Λ) (boxField J b h Δ)
    (fun u v => (hJ u v).symm) (fun x => (boxField_symm e hJ hh b Λ x).symm)
    (fun σ => F ((extend Δ σ) ∘ e))
  refine he.symm.trans ?_
  unfold boxMean
  congr 1
  funext σ
  apply congrArg F
  funext x
  change extend Δ (fun w => σ (E.symm w)) (e x) = extend Λ σ x
  by_cases hx : x ∈ Λ
  · have ht : e x ∈ Δ := by simp [Δ,hx]
    rw [extend, dite_eq_left ht, extend, dite_eq_left hx]
    exact congrArg σ (E.symm_apply_apply ⟨x,hx⟩)
  · have ht : e x ∉ Δ := by simp [Δ,hx]
    simp [extend, ht, hx]

omit [DecidableEq S] in
theorem map_exhausts (e : Equiv.Perm S) (A : Finset S) :
    ∀ᶠ Λ : Finset S in atTop, A ⊆ Λ.map e.toEmbedding := by
  filter_upwards [eventually_ge_atTop (A.map e.symm.toEmbedding)] with Λ hΛ
  intro x hx
  exact mem_map.mpr ⟨e.symm x, hΛ (mem_map.mpr ⟨x,hx,rfl⟩), e.apply_symm_apply x⟩

omit [DecidableEq S] in
theorem Local.relabel (hf : Local F) (e : Equiv.Perm S) : Local (fun σ => F (σ ∘ e)) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A.map e.toEmbedding, fun σ τ hs => hA _ _ fun x hx => hs _ (mem_map.mpr ⟨x,hx,rfl⟩)⟩

theorem state_symm (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    (e : Equiv.Perm S) (heJ : ∀ x y, J (e x) (e y) = J x y) (heh : ∀ x, h (e x) = h x)
    (hf : Local F) : state J b h (fun σ => F (σ ∘ e)) = state J b h F := by
  have ht := tendsto_boxMean_of_exhaustion hJ hh b (map_exhausts e) (hf.relabel e)
  exact tendsto_nhds_unique (ht.congr fun Λ => boxMean_symm e heJ heh b Λ F)
    (tendsto_boxMean hJ hh b hf)

theorem cov_symm (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    (e : Equiv.Perm S) (heJ : ∀ x y, J (e x) (e y) = J x y) (heh : ∀ x, h (e x) = h x)
    (x y : S) : cov (state J b h) (coord (e x)) (coord (e y)) =
      cov (state J b h) (coord x) (coord y) := by
  have hxy := state_symm hJ hh b e heJ heh ((coord_local x).prod (coord_local y))
  have hx := state_symm hJ hh b e heJ heh (coord_local x)
  have hy := state_symm hJ hh b e heJ heh (coord_local y)
  simp only [coord, Function.comp_apply] at hxy
  change state J b h (coord (e x)) = state J b h (coord x) at hx
  change state J b h (coord (e y)) = state J b h (coord y) at hy
  simp only [cov, coord, hxy, hx, hy]

variable [AddGroup S]

theorem state_translate (hJ : Ferro J) {u : ℝ} (hu : 0 ≤ u) (b : Boundary)
    (hinv : ∀ a x y, J (a+x) (a+y) = J x y) (a : S) (hf : Local F) :
    state J b (fun _ => u) (fun σ => F (fun x => σ (a+x))) = state J b (fun _ => u) F :=
  state_symm hJ (fun _ => hu) b (Equiv.addLeft a) (hinv a) (fun _ => rfl) hf

theorem cov_translate (hJ : Ferro J) {u : ℝ} (hu : 0 ≤ u) (b : Boundary)
    (hinv : ∀ a x y, J (a+x) (a+y) = J x y) (a x y : S) :
    cov (state J b (fun _ => u)) (coord (a+x)) (coord (a+y)) =
      cov (state J b (fun _ => u)) (coord x) (coord y) :=
  cov_symm hJ (fun _ => hu) b (Equiv.addLeft a) (hinv a) (fun _ => rfl) x y

end LatticeGibbs
