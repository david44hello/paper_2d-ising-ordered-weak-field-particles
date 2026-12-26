-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import PartTwoCore.Definitions
public import PartTwoCore.Hilbert.Gram

/-!
# From reflected scalar products to a continuum subspace
The test labels need no linear structure. The map descends through every null relation
among the test vectors and is determined on the whole space by totality.
-/

@[expose] public section

namespace PartTwoCore.OSData
open Filter
open scoped InnerProductSpace

variable {Test H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
  (D : OSData Test H E) {ω : Ultrafilter ℕ}

/-- The diagonal Gram limit bounds every representative, including its finite initial segment. -/
theorem row_bdd (a : Test) : Ultra.Bdd (D.row a) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (D.gram a a)).exists_norm_le
  refine ⟨C + 1, fun k => ?_⟩
  have h : ‖⟪D.row a k, D.row a k⟫_ℂ‖ ≤ C := hC _ ⟨k, rfl⟩
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  nlinarith [sq_nonneg (‖D.row a k‖ - 1)]

/-- Smeared vectors represented by the given tests preserve all their pairings. -/
theorem inner_mk (hω : (ω : Filter ℕ) ≤ atTop) (a b : Test) :
    ⟪Ultra.mk ω (D.row a), Ultra.mk ω (D.row b)⟫_ℂ = ⟪D.vec a, D.vec b⟫_ℂ :=
  tendsto_nhds_unique (Ultra.inner_mk _ _ (D.row_bdd a) (D.row_bdd b))
    ((D.gram a b).mono_left hω)

/-- The row embedding exists for any ultrafilter refining the cofinite filter on ℕ. -/
theorem exists_embedding (hω : (ω : Filter ℕ) ≤ atTop) :
    ∃ I : H →ₗᵢ[ℂ] Ultra E ω, ∀ a, I (D.vec a) = Ultra.mk ω (D.row a) :=
  exists_isometry D.vec (fun a => Ultra.mk ω (D.row a)) D.total (D.inner_mk hω)

/-- Agreement on the positive-time tests determines a bounded map. -/
theorem ext {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A B : H →L[ℂ] Y} (h : ∀ a, A (D.vec a) = B (D.vec a)) : A = B :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 D.total)
    (by rintro _ ⟨a, rfl⟩; exact h a)

/-- A second regularization with vanishing mean-square error represents the same field. -/
theorem map_test (I : H →ₗᵢ[ℂ] Ultra E ω) (hi : ∀ a, I (D.vec a) = Ultra.mk ω (D.row a))
    (a : Test) (v : ∀ k, E k) (hv : Ultra.Bdd v)
    (he : Tendsto (fun k => ‖D.row a k - v k‖) ω (nhds 0)) :
    I (D.vec a) = Ultra.mk ω v :=
  (hi a).trans (Ultra.mk_congr _ _ (D.row_bdd a) hv he)

/-- On a total family, a limit of translated or heat-evolved test representatives
is enough to prove the global intertwining identity. -/
theorem intertwine (I : H →ₗᵢ[ℂ] Ultra E ω) (hi : ∀ a, I (D.vec a) = Ultra.mk ω (D.row a))
    (A : H →L[ℂ] H) (T : ∀ k, E k →L[ℂ] E k) (hT : Ultra.OpBdd T)
    (move : Test → Test) (hm : ∀ a, A (D.vec a) = D.vec (move a))
    (hs : ∀ a, Tendsto (fun k => ‖D.row (move a) k - T k (D.row a k)‖) ω (nhds 0)) :
    I.toContinuousLinearMap.comp A = (Ultra.map ω T).comp I.toContinuousLinearMap := by
  apply D.ext
  intro a
  change I (A (D.vec a)) = Ultra.map ω T (I (D.vec a))
  rw [hm, hi a, Ultra.map_mk T hT _ (D.row_bdd a)]
  exact D.map_test I hi _ _ (hT.apply (D.row_bdd a)) (hs a)

end PartTwoCore.OSData
