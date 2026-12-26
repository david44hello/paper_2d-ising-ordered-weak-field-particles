-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol

/-!
# Diagonal monotonicity from reflection positivity

Reflection across the line x+y=n compares the covariance at distance n+1
to the geometric mean of those at n and n+2. Hence an increase at any
positive n would persist forever, contrary to clustering. The first step is
the elementary bound on a product of two spins.
-/

@[expose] public section

open Filter Topology LatticeGibbs
namespace IsingWeakFieldParticles

lemma twoPt0Lat_le_one (R : ℕ) (y : Site) : twoPt0Lat R y ≤ 1 := by
  have hc := (Planar.ferro (betaScale_nonneg R)).localConvergence
    (h := fun _ => (0 : ℝ)) (fun _ => le_rfl) .plus
  refine le_of_tendsto (hc _ ((coord_local ((0,0) : Site)).prod (coord_local y))) ?_
  filter_upwards with Λ
  apply le_trans (le_abs_self _)
  unfold boxMean
  apply abs_gibbsMean_le
  intro σ
  dsimp only [coord]
  rw [abs_mul]
  have ha (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]
  rw [ha, ha, one_mul]

lemma diag_log_convex (R n : ℕ) (hn : 1 ≤ n) :
    cov0Lat R (↑(n+1), ↑(n+1)) ^ 2 ≤
      cov0Lat R (n,n) * cov0Lat R (↑(n+2), ↑(n+2)) := by
  let z : Site := ((↑(n+1) : ℤ), (↑(n+1) : ℤ))
  let r := Planar.face n
  have hx : Planar.left n 0 := by
    change (0:ℤ) + 0 < n
    omega
  have hy : Planar.left n (r z) := by
    change (n:ℤ) - ↑(n+1) + ((n:ℤ) - ↑(n+1)) < n
    omega
  have hβ := betaScale_nonneg R
  have hu := fieldScale_nonneg R (le_refl (0 : ℝ))
  have h : Planar.C (betaScale R) (fieldScale R 0) .plus 0 (r (r z)) ^ 2 ≤
      Planar.C (betaScale R) (fieldScale R 0) .plus 0 (r 0) *
      Planar.C (betaScale R) (fieldScale R 0) .plus (r z) (r (r z)) :=
    state_reflection_cs (Planar.ferro hβ) (fun _ => hu) .plus r (Planar.left n)
      (Planar.involutive n) (Planar.J_face _ _) (fun _ => rfl)
      (Planar.face_disjoint n) (Planar.across_zero _ _) hx hy
  have hz : r (r z) = z := Planar.involutive n _
  have h0 : r 0 = ((n,n) : Site) := by
    change ((n:ℤ)-0, (n:ℤ)-0) = _
    simp
  have hd : z - r z = ((↑(n+2), ↑(n+2)) : Site) := by
    change ((↑(n+1) : ℤ) - (n - ↑(n+1)), (↑(n+1) : ℤ) - (n - ↑(n+1))) = _
    simp only [Prod.mk.injEq]
    omega
  rw [hz, h0, Planar.C_shift hβ hu .plus (r z) z, hd] at h
  exact h

lemma antitone_of_log_convex_tail (f : ℕ → ℝ) (hnn : ∀ n, 0 ≤ f n)
    (hfirst : f 1 ≤ f 0) (hlim : Tendsto f atTop (𝓝 0))
    (hlog : ∀ n, 1 ≤ n → f (n+1)^2 ≤ f n * f (n+2)) : Antitone f := by
  apply antitone_nat_of_succ_le
  intro n
  by_cases hz : n = 0
  · subst n; exact hfirst
  by_contra! h
  have hx : ∀ k : ℕ, n ≤ k → f n < f (k+1) ∧ f k < f (k+1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨h,h⟩
    | succ k hk ih =>
      have hs : f (k+1) < f (k+2) := by
        by_contra! hbad
        have hle := (hlog k (by omega)).trans (mul_le_mul_of_nonneg_left hbad (hnn k))
        have hpos : 0 < f (k+1) := lt_of_le_of_lt (hnn k) ih.2
        exact (not_lt.mpr hle) (by simpa [sq] using mul_lt_mul_of_pos_right ih.2 hpos)
      exact ⟨ih.1.trans hs,hs⟩
  have hpos : 0 < f (n+1) := (hnn n).trans_lt h
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  have hmono : ∀ k, n + 1 ≤ k → f (n+1) ≤ f k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hx k (by omega)).2.le
  exact (not_lt.mpr (hmono (max m (n+1)) (le_max_right _ _))) (hm _ (le_max_left _ _))

theorem diag_antitone_of_clustering (R : ℕ)
    (hlim : Tendsto (fun n : ℕ => cov0Lat R (n,n)) atTop (𝓝 0)) :
    Antitone (fun n : ℕ => cov0Lat R (n,n)) := by
  refine antitone_of_log_convex_tail _ (fun n => cov0Lat_nonneg _ _) ?_ hlim (diag_log_convex R)
  simp only [Nat.cast_zero, Nat.cast_one, cov0Lat_def, twoPt0Lat_zero]
  exact sub_le_sub_right (twoPt0Lat_le_one R (1,1)) _
end IsingWeakFieldParticles
