-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField
public import FoundationA.Association
public import FoundationA.Field
public import FoundationA.State
public import FoundationA.Planar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4.2. Derivative bounds and lattice shell counting

The proof of `qLines_deriv_split_thm` uses the infinite-volume planar Ising model
from `FoundationA`.
1. Uses concrete `sideDist` (scaled max-norm distance `d(x)` from the two side boxes `B₁ ∪ B₂`)
   and concrete `siteSpinShift` (`R^{1/8} (⟨σ_x⟩_v^ℓ - m_{R,v})`) from `Defs/Basic.lean`.
2. Proves Ginibre's two-sided site bound `-2 R^{1/8} m_{R,v} ≤ siteSpinShift ≤ 0`.
3. Proves a uniform-in-box, uniform-in-`v` summable FKG majorant for
   `|Cov_{Λ, v}(D_ℓ, σ_x)| ≤ M_obs * ∑_{y ∈ U} cov0Lat R (x - y)`.
4. Deduces Lipschitz continuity of `v ↦ log q(v)` on `[0, 1]` and the exact infinite-volume
   fundamental-theorem-of-calculus identity
   `log q(u) - log q(0) = ∫_0^u R^{-2} ∑'_x siteSpinShift(x) dv`.
5. Counts sites close to the side boxes and sums the exponentially weighted
   contributions of the more distant shells. The two estimates give lower bounds
   for `log q(u)` and the flipped expectation of `X(S_R)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real

namespace IsingWeakFieldParticles

/-! ### Part 1: Properties of `intervalDist` and `sideDist` -/

lemma intervalDist_nonneg (lo hi t : ℝ) : 0 ≤ intervalDist lo hi t :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma intervalDist_le_iff {lo hi t D : ℝ} (hD : 0 ≤ D) :
    intervalDist lo hi t ≤ D ↔ lo - D ≤ t ∧ t ≤ hi + D := by
  unfold intervalDist
  simp only [max_le_iff]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, hD⟩

lemma sideDist_nonneg (R : ℕ) (T r r' a : ℝ) (x : Site) : 0 ≤ sideDist R T r r' a x :=
  le_trans (intervalDist_nonneg _ _ _) (le_max_left _ _)

/-! ### Part 2: Ginibre Two-Sided Site Bound `-2 R^{1/8} m_{R,v} ≤ siteSpinShift ≤ 0` -/

theorem siteSpinShift_bounds_thm (R : ℕ) (hR : 1 ≤ R) {v : ℝ} (hv : 0 ≤ v)
    (T r r' a : ℝ) (x : Site) :
    -2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v ≤ siteSpinShift R v T r r' a x ∧
    siteSpinShift R v T r r' a x ≤ 0 := by
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hγ := wellOriented_bondsL R T r r' a
  have hden_pos := state_disorderObs_pos R hv _ hγ
  have ht_lhs := (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv) .plus
    ((local_disorderObs R (bondsL R T r r' a)).prod (LatticeGibbs.coord_local x))).div
    (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv) .plus
      (local_disorderObs R (bondsL R T r r' a)))
    hden_pos.ne'
  have ht_rhs := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv) .plus
    (LatticeGibbs.coord_local x)
  have habs : |LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus
      (fun _ => fieldScale R v)
      (fun σ => disorderObs R (bondsL R T r r' a) σ * LatticeGibbs.coord x σ) /
    LatticeGibbs.state (LatticeGibbs.Planar.J (betaScale R)) .plus (fun _ => fieldScale R v)
      (disorderObs R (bondsL R T r r' a))| ≤ mLat R v := by
    rw [← state_coord_eq_mLat R hv x]
    refine le_of_tendsto_of_tendsto (ht_lhs.abs) ht_rhs ?_
    filter_upwards [eventually_ge_atTop ({x} ∪ bondEndpoints (bondsL R T r r' a))] with Λ hΛ
    have hxΛ : x ∈ Λ := hΛ (Finset.mem_union_left _ (Finset.mem_singleton_self x))
    have hΛγ : bondEndpoints (bondsL R T r r' a) ⊆ Λ :=
      Finset.Subset.trans Finset.subset_union_right hΛ
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [boxMean_disorderObs_mul_div_eq R v (bondsL R T r r' a) hγ Λ hΛγ (LatticeGibbs.coord x)]
    have hbm_eq : LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R v) Λ (LatticeGibbs.coord x) =
        generalIsingExpect Λ (LatticeGibbs.Planar.J (betaScale R))
          (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)
          (finSpinProd Λ ({⟨x, hxΛ⟩} : Finset Λ)) := by
      unfold LatticeGibbs.boxMean
      rw [generalIsingExpect_eq_gibbsMean]
      congr 1; funext σ
      unfold finSpinProd LatticeGibbs.coord LatticeGibbs.extend LatticeGibbs.spin spinVal
      simp only [Finset.prod_singleton, dite_eq_left hxΛ]
    have hcoord_eq : (fun σ : Λ → Bool => LatticeGibbs.coord x (LatticeGibbs.extend Λ σ)) =
        finSpinProd Λ ({⟨x, hxΛ⟩} : Finset Λ) := by
      funext σ
      unfold finSpinProd LatticeGibbs.coord LatticeGibbs.extend LatticeGibbs.spin spinVal
      simp only [Finset.prod_singleton, dite_eq_left hxΛ]
    have hgin := ginibre_flipped_bonds_box Λ (LatticeGibbs.Planar.J (betaScale R))
      (flippedJ (betaScale R) (bondsL R T r r' a))
      (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)
      (fun u w => hJ.nonneg u w)
      (abs_flippedJ_le (betaScale R) (betaScale_nonneg R) _)
      (plusBoxFieldExt_nonneg (betaScale_nonneg R) (fieldScale_nonneg R hv) Λ)
      (generalIsingExpect_griffiths1 Λ)
      ({⟨x, hxΛ⟩} : Finset Λ)
    rw [hbm_eq]
    exact (congrArg (fun F => |generalIsingExpect Λ (flippedJ (betaScale R) (bondsL R T r r' a))
      (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ) F|) hcoord_eq).trans_le hgin
  have hbounds := abs_le.mp habs
  have hRnn : (0 : ℝ) ≤ (R : ℝ) ^ (1 / 8 : ℝ) := by positivity
  unfold siteSpinShift
  constructor
  · rw [show -2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v = (R : ℝ) ^ (1 / 8 : ℝ) * (-2 * mLat R v) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [hbounds.1]) hRnn
  · exact mul_nonpos_of_nonneg_of_nonpos hRnn (by linarith [hbounds.2])

/-! ### Part 3: Uniform-in-Box FKG Oscillation Majorant for `Cov_{Λ, v}(D_γ, σ_x)` -/

lemma disorderObs_pos (R : ℕ) (γ : Finset (Site × Site)) (σ : Site → Bool) :
    0 < disorderObs R γ σ :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

lemma disorderObs_ge_exp_neg (R : ℕ) (γ : Finset (Site × Site)) (σ : Site → Bool) :
    Real.exp (-2 * betaScale R * (γ.card : ℝ)) ≤ disorderObs R γ σ := by
  unfold disorderObs
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  calc -2 * betaScale R * (γ.card : ℝ)
      = ∑ _e ∈ γ, (-2 * betaScale R) := by simp [mul_comm]
    _ ≤ ∑ e ∈ γ, (-2 * betaScale R * LatticeGibbs.coord e.1 σ * LatticeGibbs.coord e.2 σ) := by
      refine Finset.sum_le_sum fun e _ => ?_
      have hβ := betaScale_nonneg R
      have h1 : LatticeGibbs.coord e.1 σ * LatticeGibbs.coord e.2 σ ≤ 1 := by
        unfold LatticeGibbs.coord LatticeGibbs.spin
        cases σ e.1 <;> cases σ e.2 <;> norm_num
      nlinarith

lemma disorderObs_le_exp_pos (R : ℕ) (γ : Finset (Site × Site)) (σ : Site → Bool) :
    disorderObs R γ σ ≤ Real.exp (2 * betaScale R * (γ.card : ℝ)) := by
  unfold disorderObs
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  calc ∑ e ∈ γ, (-2 * betaScale R * LatticeGibbs.coord e.1 σ * LatticeGibbs.coord e.2 σ)
      ≤ ∑ _e ∈ γ, (2 * betaScale R) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hβ := betaScale_nonneg R
        have h1 : -1 ≤ LatticeGibbs.coord e.1 σ * LatticeGibbs.coord e.2 σ := by
          unfold LatticeGibbs.coord LatticeGibbs.spin
          cases σ e.1 <;> cases σ e.2 <;> norm_num
        nlinarith
    _ = 2 * betaScale R * (γ.card : ℝ) := by simp [mul_comm]

private lemma monotone_dom_add_sub_disorderObs (R : ℕ) (γ : Finset (Site × Site)) :
    let M := Real.exp (2 * betaScale R * (γ.card : ℝ))
    let G : (Site → Bool) → ℝ := fun σ => M * ∑ y ∈ bondEndpoints γ, LatticeGibbs.coord y σ
    Monotone (fun σ => G σ + disorderObs R γ σ) ∧ Monotone (fun σ => G σ - disorderObs R γ σ) := by
  intro M G
  have hM : 0 < M := Real.exp_pos _
  have hkey : ∀ σ τ : Site → Bool, σ ≤ τ →
      |disorderObs R γ τ - disorderObs R γ σ| ≤ G τ - G σ := by
    intro σ τ hστ
    by_cases heq : ∀ y ∈ bondEndpoints γ, σ y = τ y
    · have hF : disorderObs R γ σ = disorderObs R γ τ := by
        unfold disorderObs
        refine Finset.prod_congr rfl fun e he => ?_
        have h1 : σ e.1 = τ e.1 := heq e.1 (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
        have h2 : σ e.2 = τ e.2 := heq e.2 (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)
        unfold LatticeGibbs.coord; rw [h1, h2]
      have hG : G σ = G τ := by
        dsimp [G]; congr 1
        exact Finset.sum_congr rfl fun y hy => by unfold LatticeGibbs.coord; rw [heq y hy]
      rw [hF, hG, sub_self, sub_self, abs_zero]
    · push Not at heq
      obtain ⟨y₀, hy₀, hne⟩ := heq
      have hlt : σ y₀ = false ∧ τ y₀ = true := by
        have hle := hστ y₀
        cases hσ : σ y₀ <;> cases hτ : τ y₀
        · exact absurd (hσ.trans hτ.symm) hne
        · exact ⟨rfl, rfl⟩
        · rw [hσ, hτ] at hle; exact absurd (hle rfl) Bool.false_ne_true
        · exact absurd (hσ.trans hτ.symm) hne
      have hGdiff : 2 * M ≤ G τ - G σ := by
        have hsum : (2 : ℝ) ≤ ∑ y ∈ bondEndpoints γ, (LatticeGibbs.coord y τ - LatticeGibbs.coord y σ) := by
          have hterm : ∀ y ∈ bondEndpoints γ, 0 ≤ LatticeGibbs.coord y τ - LatticeGibbs.coord y σ :=
            fun y _ => sub_nonneg.mpr (LatticeGibbs.coord_mono y hστ)
          have hsingle := Finset.single_le_sum hterm hy₀
          have hy0_eq : LatticeGibbs.coord y₀ τ - LatticeGibbs.coord y₀ σ = 2 := by
            simp [LatticeGibbs.coord, LatticeGibbs.spin, hlt.1, hlt.2]; norm_num
          linarith
        have hG_eq : G τ - G σ = M * ∑ y ∈ bondEndpoints γ, (LatticeGibbs.coord y τ - LatticeGibbs.coord y σ) := by
          dsimp [G]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [hG_eq]; nlinarith
      have hFdiff : |disorderObs R γ τ - disorderObs R γ σ| ≤ 2 * M := by
        have h1 := disorderObs_pos R γ τ
        have h2 := disorderObs_le_exp_pos R γ τ
        have h3 := disorderObs_pos R γ σ
        have h4 := disorderObs_le_exp_pos R γ σ
        rw [abs_le]; constructor <;> linarith
      linarith
  constructor
  · intro σ τ hστ
    have h := (abs_le.mp (hkey σ τ hστ)).1
    linarith
  · intro σ τ hστ
    have h := (abs_le.mp (hkey σ τ hστ)).2
    linarith

lemma abs_box_cov_disorderObs_coord_le (R : ℕ) (γ : Finset (Site × Site))
    {v : ℝ} (hv : 0 ≤ v) {Λ : Finset Site} (hΛγ : bondEndpoints γ ⊆ Λ) {x : Site} (hx : x ∈ Λ) :
    |LatticeGibbs.cov
        (LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
          (fun _ => fieldScale R v) Λ)
        (disorderObs R γ) (LatticeGibbs.coord x)| ≤
      Real.exp (2 * betaScale R * (γ.card : ℝ)) * ∑ y ∈ bondEndpoints γ, cov0Lat R (x - y) := by
  set J := LatticeGibbs.Planar.J (betaScale R)
  set h : Site → ℝ := fun _ => fieldScale R v
  set μ := LatticeGibbs.boxMean J .plus h Λ
  set M := Real.exp (2 * betaScale R * (γ.card : ℝ))
  set U := bondEndpoints γ
  set G : (Site → Bool) → ℝ := fun σ => M * ∑ y ∈ U, LatticeGibbs.coord y σ
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hh : ∀ z, 0 ≤ h z := fun _ => fieldScale_nonneg R hv
  obtain ⟨hadd, hsub⟩ := monotone_dom_add_sub_disorderObs R γ
  have hcov_add : 0 ≤ LatticeGibbs.cov μ (fun σ => G σ + disorderObs R γ σ) (LatticeGibbs.coord x) :=
    LatticeGibbs.box_fkg hJ .plus h Λ hadd (LatticeGibbs.coord_mono x)
  have hcov_sub : 0 ≤ LatticeGibbs.cov μ (fun σ => G σ - disorderObs R γ σ) (LatticeGibbs.coord x) :=
    LatticeGibbs.box_fkg hJ .plus h Λ hsub (LatticeGibbs.coord_mono x)
  have hlin_add : LatticeGibbs.cov μ (fun σ => G σ + disorderObs R γ σ) (LatticeGibbs.coord x) =
      LatticeGibbs.cov μ G (LatticeGibbs.coord x) +
      LatticeGibbs.cov μ (disorderObs R γ) (LatticeGibbs.coord x) := by
    unfold LatticeGibbs.cov μ LatticeGibbs.boxMean LatticeGibbs.gibbsMean
    have hs1 : (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
        ((G (LatticeGibbs.extend Λ σ) + disorderObs R γ (LatticeGibbs.extend Λ σ)) *
          LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) =
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          (G (LatticeGibbs.extend Λ σ) * LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) +
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          (disorderObs R γ (LatticeGibbs.extend Λ σ) * LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
    have hs2 : (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
        (G (LatticeGibbs.extend Λ σ) + disorderObs R γ (LatticeGibbs.extend Λ σ))) =
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          G (LatticeGibbs.extend Λ σ)) +
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          disorderObs R γ (LatticeGibbs.extend Λ σ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hs1, hs2, add_div, add_div]; ring
  have hlin_sub : LatticeGibbs.cov μ (fun σ => G σ - disorderObs R γ σ) (LatticeGibbs.coord x) =
      LatticeGibbs.cov μ G (LatticeGibbs.coord x) -
      LatticeGibbs.cov μ (disorderObs R γ) (LatticeGibbs.coord x) := by
    unfold LatticeGibbs.cov μ LatticeGibbs.boxMean LatticeGibbs.gibbsMean
    have hs1 : (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
        ((G (LatticeGibbs.extend Λ σ) - disorderObs R γ (LatticeGibbs.extend Λ σ)) *
          LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) =
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          (G (LatticeGibbs.extend Λ σ) * LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) -
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          (disorderObs R γ (LatticeGibbs.extend Λ σ) * LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
    have hs2 : (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
        (G (LatticeGibbs.extend Λ σ) - disorderObs R γ (LatticeGibbs.extend Λ σ))) =
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          G (LatticeGibbs.extend Λ σ)) -
        (∑ σ : Λ → Bool, LatticeGibbs.weight (LatticeGibbs.boxJ J Λ) (LatticeGibbs.boxField J .plus h Λ) σ *
          disorderObs R γ (LatticeGibbs.extend Λ σ)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hs1, hs2, sub_div, sub_div]; ring
  have habs_G : |LatticeGibbs.cov μ (disorderObs R γ) (LatticeGibbs.coord x)| ≤
      LatticeGibbs.cov μ G (LatticeGibbs.coord x) := by
    rw [abs_le]; constructor <;> linarith
  have hcov_G : LatticeGibbs.cov μ G (LatticeGibbs.coord x) =
      M * ∑ y ∈ U, LatticeGibbs.cov μ (LatticeGibbs.coord y) (LatticeGibbs.coord x) := by
    unfold LatticeGibbs.cov μ LatticeGibbs.boxMean
    have h1 : (fun σ => G (LatticeGibbs.extend Λ σ) * LatticeGibbs.coord x (LatticeGibbs.extend Λ σ)) =
        fun σ => M * ∑ y ∈ U, LatticeGibbs.coord y (LatticeGibbs.extend Λ σ) *
          LatticeGibbs.coord x (LatticeGibbs.extend Λ σ) := by
      funext σ; dsimp [G]; rw [mul_assoc, Finset.sum_mul]
    have h2 : (fun σ => G (LatticeGibbs.extend Λ σ)) =
        fun σ => M * ∑ y ∈ U, LatticeGibbs.coord y (LatticeGibbs.extend Λ σ) := rfl
    change LatticeGibbs.gibbsMean _ _ (fun σ => G (LatticeGibbs.extend Λ σ) * LatticeGibbs.coord x (LatticeGibbs.extend Λ σ)) -
      LatticeGibbs.gibbsMean _ _ (fun σ => G (LatticeGibbs.extend Λ σ)) * _ = _
    rw [h1, h2, LatticeGibbs.gibbsMean_const_mul, LatticeGibbs.gibbsMean_const_mul,
      LatticeGibbs.gibbsMean_sum, LatticeGibbs.gibbsMean_sum]
    rw [Finset.sum_sub_distrib, mul_sub, mul_assoc, Finset.sum_mul]
  refine habs_G.trans ?_
  rw [hcov_G]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (Real.exp_pos _).le
  have h1 : LatticeGibbs.cov μ (LatticeGibbs.coord y) (LatticeGibbs.coord x) ≤
      LatticeGibbs.cov (LatticeGibbs.state J .plus h) (LatticeGibbs.coord y) (LatticeGibbs.coord x) :=
    LatticeGibbs.plus_cov_le_state hJ hh (hΛγ hy) hx
  have h2 : LatticeGibbs.cov (LatticeGibbs.state J .plus h) (LatticeGibbs.coord y) (LatticeGibbs.coord x) ≤
      covLat R 0 y x := by
    change covLat R v y x ≤ covLat R 0 y x
    exact ghs_cov_antitone_thm R y x hv
  have h3 : covLat R 0 y x = cov0Lat R (x - y) := by
    unfold cov0Lat covLat
    rw [LatticeGibbs.Planar.C_shift (betaScale_nonneg R) (fieldScale_nonneg R le_rfl) .plus y x]
    rfl
  linarith

lemma summable_disorderObs_majorant (inp : PublishedZeroFieldInputs) (R : ℕ) (hR : 1 ≤ R)
    (γ : Finset (Site × Site)) :
    Summable (fun x : Site =>
      Real.exp (2 * betaScale R * (γ.card : ℝ)) * ∑ y ∈ bondEndpoints γ, cov0Lat R (x - y)) := by
  have hs0 : Summable (fun z : Site => cov0Lat R z) := summable_cov0Lat inp R hR
  have hsum : ∀ F : Finset Site, Summable (fun x : Site => ∑ y ∈ F, cov0Lat R (x - y)) := by
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have : (fun x : Site => ∑ y ∈ insert a s, cov0Lat R (x - y)) =
          fun x => cov0Lat R (x - a) + ∑ y ∈ s, cov0Lat R (x - y) := by
        funext x; exact Finset.sum_insert ha
      rw [this]
      exact (hs0.comp_injective (Equiv.subRight a).injective).add ih
  exact (hsum (bondEndpoints γ)).mul_left _

/-! ### Part 4: Finite-Box Derivative, Continuity of `log q`, and Infinite-Volume FTC -/

private def boxCube (n : ℕ) : Finset Site :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

private lemma boxCube_cofinal (F : Finset Site) : ∃ N : ℕ, ∀ n ≥ N, F ⊆ boxCube n := by
  classical
  refine ⟨F.sup (fun x => max x.1.natAbs x.2.natAbs), fun n hn x hx => ?_⟩
  have hle : max x.1.natAbs x.2.natAbs ≤ n :=
    le_trans (Finset.le_sup (f := fun z : Site => max z.1.natAbs z.2.natAbs) hx) hn
  have h1 : x.1.natAbs ≤ n := le_trans (le_max_left _ _) hle
  have h2 : x.2.natAbs ≤ n := le_trans (le_max_right _ _) hle
  rw [boxCube, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have h1' : -(n : ℤ) ≤ x.1 ∧ x.1 ≤ (n : ℤ) := abs_le.mp (by
    rw [← Int.natCast_natAbs]; exact_mod_cast h1)
  have h2' : -(n : ℤ) ≤ x.2 ∧ x.2 ≤ (n : ℤ) := abs_le.mp (by
    rw [← Int.natCast_natAbs]; exact_mod_cast h2)
  exact ⟨h1', h2'⟩

private lemma tendsto_boxCube : Tendsto boxCube atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro F
  exact boxCube_cofinal F

private lemma hasDerivAt_boxMean_disorderObs (R : ℕ) (γ : Finset (Site × Site))
    (Λ : Finset Site) (s : ℝ) :
    HasDerivAt
      (fun v => LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R v) Λ (disorderObs R γ))
      ((R : ℝ) ^ (-(15 / 8 : ℝ)) *
        ∑ x ∈ Λ, LatticeGibbs.cov
          (LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R s) Λ)
          (disorderObs R γ) (LatticeGibbs.coord x)) s := by
  set J := LatticeGibbs.Planar.J (betaScale R)
  set c : ℝ := (R : ℝ) ^ (-(15 / 8 : ℝ))
  have hfield : ∀ v : ℝ, LatticeGibbs.boxField J .plus (fun _ => fieldScale R v) Λ =
      fun x : Λ => LatticeGibbs.boxField J .plus (fun _ => 0) Λ x + v * c := by
    intro v; funext x
    have hsc : fieldScale R v = v * c := by
      unfold fieldScale c; rw [Real.rpow_neg (Nat.cast_nonneg R), ← div_eq_mul_inv]
    simp only [LatticeGibbs.boxField, hsc]
    ring
  have hd := LatticeGibbs.hasDerivAt_gibbsMean_field (LatticeGibbs.boxJ J Λ)
    (LatticeGibbs.boxField J .plus (fun _ => 0) Λ) (fun _ => c)
    (fun σ => disorderObs R γ (LatticeGibbs.extend Λ σ)) s
  have hfun : (fun t => LatticeGibbs.gibbsMean (LatticeGibbs.boxJ J Λ)
      (fun v => LatticeGibbs.boxField J .plus (fun _ => 0) Λ v + t * c)
      (fun σ => disorderObs R γ (LatticeGibbs.extend Λ σ))) =
      fun v => LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ (disorderObs R γ) := by
    funext v; unfold LatticeGibbs.boxMean; rw [hfield v]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_attach (s := Λ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold LatticeGibbs.cov LatticeGibbs.boxMean
  rw [hfield s]
  have hcoord : ∀ σ : Λ → Bool, LatticeGibbs.coord x.1 (LatticeGibbs.extend Λ σ) =
      LatticeGibbs.coord x σ := by
    intro σ; simp [LatticeGibbs.coord, LatticeGibbs.extend]
  simp_rw [hcoord]

lemma boxMean_disorderObs_ge_exp_neg (R : ℕ) (γ : Finset (Site × Site)) (v : ℝ) (Λ : Finset Site) :
    Real.exp (-2 * betaScale R * (γ.card : ℝ)) ≤
      LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R v) Λ (disorderObs R γ) := by
  unfold LatticeGibbs.boxMean LatticeGibbs.gibbsMean
  rw [le_div_iff₀ (LatticeGibbs.partitionFn_pos _ _)]
  unfold LatticeGibbs.partitionFn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (disorderObs_ge_exp_neg R γ _) (LatticeGibbs.weight_pos _ _ _).le

lemma continuousOn_log_qLines_thm (inp : PublishedZeroFieldInputs) (R : ℕ) (hR : 1 ≤ R)
    (T r r' a : ℝ) :
    ContinuousOn (fun s => Real.log (qLines R s T r r' a)) (Set.Icc 0 1) := by
  set γ := bondsL R T r r' a
  set J := LatticeGibbs.Planar.J (betaScale R)
  set maj : Site → ℝ := fun x =>
    Real.exp (2 * betaScale R * (γ.card : ℝ)) * ∑ y ∈ bondEndpoints γ, cov0Lat R (x - y)
  have hmaj_nn : ∀ x, 0 ≤ maj x := fun x =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun y _ => cov0Lat_nonneg R _)
  have hmaj_sum : Summable maj := summable_disorderObs_majorant inp R hR γ
  set K : ℝ := (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑' x : Site, maj x
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg hmaj_nn)
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  -- Uniform Lipschitz bound on `[0, ∞)` for `f_inf v = state ... (disorderObs R γ)`
  have hlip : ∀ v₁ v₂ : ℝ, 0 ≤ v₁ → 0 ≤ v₂ →
      |LatticeGibbs.state J .plus (fun _ => fieldScale R v₁) (disorderObs R γ) -
       LatticeGibbs.state J .plus (fun _ => fieldScale R v₂) (disorderObs R γ)| ≤
        K * |v₁ - v₂| := by
    intro v₁ v₂ hv₁ hv₂
    have ht1 := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv₁) .plus
      (local_disorderObs R γ)
    have ht2 := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv₂) .plus
      (local_disorderObs R γ)
    refine le_of_tendsto ((ht1.sub ht2).abs) ?_
    filter_upwards [eventually_ge_atTop (bondEndpoints γ)] with Λ hΛ
    let f : ℝ → ℝ := fun v => LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ (disorderObs R γ)
    have hderiv_bnd : ∀ v ∈ Set.Ici (0 : ℝ),
        ‖(R : ℝ) ^ (-(15 / 8 : ℝ)) *
          ∑ x ∈ Λ, LatticeGibbs.cov
            (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
            (disorderObs R γ) (LatticeGibbs.coord x)‖ ≤ K := by
      intro v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∑ x ∈ Λ, LatticeGibbs.cov _ (disorderObs R γ) (LatticeGibbs.coord x)|
          ≤ ∑ x ∈ Λ, |LatticeGibbs.cov _ (disorderObs R γ) (LatticeGibbs.coord x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ Λ, maj x :=
            Finset.sum_le_sum fun x hx => abs_box_cov_disorderObs_coord_le R γ hv hΛ hx
        _ ≤ ∑' x : Site, maj x := hmaj_sum.sum_le_tsum Λ (fun x _ => hmaj_nn x)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (s := Set.Ici (0 : ℝ)) (C := K)
      (fun v hv => (hasDerivAt_boxMean_disorderObs R γ Λ v).hasDerivWithinAt)
      hderiv_bnd (convex_Ici 0) hv₂ hv₁
    simpa [Real.norm_eq_abs, f] using hmv
  have hcont_f : ContinuousOn (fun v => LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ))
      (Set.Icc 0 1) := by
    intro v hv
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (K + 1), div_pos hε (by linarith), fun w hw hdw => ?_⟩
    rw [Real.dist_eq] at hdw ⊢
    calc |LatticeGibbs.state J .plus (fun _ => fieldScale R w) (disorderObs R γ) -
          LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ)|
        ≤ K * |w - v| := hlip w v hw.1 hv.1
      _ ≤ (K + 1) * |w - v| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hdw (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcont_q : ContinuousOn (fun s => qLines R s T r r' a) (Set.Icc 0 1) :=
    continuousOn_const.mul hcont_f
  exact hcont_q.log fun s hs => (qLines_pos_thm R hR hs.1 T r r' a).1.ne'

private lemma continuous_box_logDeriv (R : ℕ) (γ : Finset (Site × Site)) (Λ : Finset Site) :
    Continuous (fun v =>
      ((R : ℝ) ^ (-(15 / 8 : ℝ)) *
        ∑ x ∈ Λ, LatticeGibbs.cov
          (LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
            (fun _ => fieldScale R v) Λ)
          (disorderObs R γ) (LatticeGibbs.coord x)) /
      LatticeGibbs.boxMean (LatticeGibbs.Planar.J (betaScale R)) .plus
        (fun _ => fieldScale R v) Λ (disorderObs R γ)) := by
  set J := LatticeGibbs.Planar.J (betaScale R)
  have hcont_f : Continuous (fun v =>
      LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ (disorderObs R γ)) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_boxMean_disorderObs R γ Λ v).continuousAt
  have hfield : ∀ v : ℝ, LatticeGibbs.boxField J .plus (fun _ => fieldScale R v) Λ =
      fun y : Λ => LatticeGibbs.boxField J .plus (fun _ => 0) Λ y +
        v * (R : ℝ) ^ (-(15 / 8 : ℝ)) := by
    intro v; funext y
    have hsc : fieldScale R v = v * (R : ℝ) ^ (-(15 / 8 : ℝ)) := by
      unfold fieldScale; rw [Real.rpow_neg (Nat.cast_nonneg R), ← div_eq_mul_inv]
    simp only [LatticeGibbs.boxField, hsc]; ring
  have hcont_term : ∀ x : Site, Continuous (fun v =>
      LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
        (disorderObs R γ) (LatticeGibbs.coord x)) := fun x => by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hd := LatticeGibbs.hasDerivAt_cov_field (LatticeGibbs.boxJ J Λ)
      (LatticeGibbs.boxField J .plus (fun _ => 0) Λ)
      (fun _ => (R : ℝ) ^ (-(15 / 8 : ℝ)))
      (fun σ => disorderObs R γ (LatticeGibbs.extend Λ σ))
      (fun σ => LatticeGibbs.coord x (LatticeGibbs.extend Λ σ)) v
    have hfun : (fun t => LatticeGibbs.cov
        (LatticeGibbs.gibbsMean (LatticeGibbs.boxJ J Λ)
          (fun y => LatticeGibbs.boxField J .plus (fun _ => 0) Λ y +
            t * (R : ℝ) ^ (-(15 / 8 : ℝ))))
        (fun σ => disorderObs R γ (LatticeGibbs.extend Λ σ))
        (fun σ => LatticeGibbs.coord x (LatticeGibbs.extend Λ σ))) =
        fun t => LatticeGibbs.cov
          (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R t) Λ)
          (disorderObs R γ) (LatticeGibbs.coord x) := by
      funext t; unfold LatticeGibbs.cov LatticeGibbs.boxMean; rw [hfield t]
    rw [hfun] at hd
    exact hd.continuousAt
  have hcont_sum : Continuous (fun v =>
      ∑ x ∈ Λ, LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
        (disorderObs R γ) (LatticeGibbs.coord x)) := by
    suffices ∀ F : Finset Site, Continuous (fun v =>
        ∑ x ∈ F, LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
          (disorderObs R γ) (LatticeGibbs.coord x)) from this Λ
    intro F
    classical
    induction F using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have : (fun v => ∑ x ∈ insert a s,
          LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
            (disorderObs R γ) (LatticeGibbs.coord x)) =
          fun v => LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
            (disorderObs R γ) (LatticeGibbs.coord a) +
          ∑ x ∈ s, LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
            (disorderObs R γ) (LatticeGibbs.coord x) := by
        funext v; exact Finset.sum_insert ha
      rw [this]; exact (hcont_term a).add ih
  exact (continuous_const.mul hcont_sum).div hcont_f fun v =>
    (lt_of_lt_of_le (Real.exp_pos _) (boxMean_disorderObs_ge_exp_neg R γ v Λ)).ne'

/-- Infinite-volume FTC for `log qLines` (together with `IntervalIntegrable`):
`log q(u) - log q(0) = ∫_0^u R^{-2} ∑'_x siteSpinShift(x) dv`. -/
lemma log_qLines_sub_eq_integral (inp : PublishedZeroFieldInputs) (R : ℕ) (hR : 1 ≤ R)
    (T r r' a : ℝ) {u : ℝ} (hu0 : 0 < u) :
    IntervalIntegrable
      (fun v => (R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, siteSpinShift R v T r r' a x) volume 0 u ∧
    Real.log (qLines R u T r r' a) - Real.log (qLines R 0 T r r' a) =
      ∫ v in (0 : ℝ)..u, (R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, siteSpinShift R v T r r' a x := by
  set γ := bondsL R T r r' a
  set J := LatticeGibbs.Planar.J (betaScale R)
  have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
  have hγ := wellOriented_bondsL R T r r' a
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  set maj : Site → ℝ := fun x =>
    Real.exp (2 * betaScale R * (γ.card : ℝ)) * ∑ y ∈ bondEndpoints γ, cov0Lat R (x - y)
  have hmaj_nn : ∀ x, 0 ≤ maj x := fun x =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun y _ => cov0Lat_nonneg R _)
  have hmaj_sum : Summable maj := summable_disorderObs_majorant inp R hR γ
  set c_low : ℝ := Real.exp (-2 * betaScale R * (γ.card : ℝ))
  have hc_low_pos : 0 < c_low := Real.exp_pos _
  set K_bnd : ℝ := ((R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑' x : Site, maj x) / c_low
  have hlog_eq : Real.log (qLines R u T r r' a) - Real.log (qLines R 0 T r r' a) =
      Real.log (LatticeGibbs.state J .plus (fun _ => fieldScale R u) (disorderObs R γ)) -
      Real.log (LatticeGibbs.state J .plus (fun _ => fieldScale R 0) (disorderObs R γ)) := by
    unfold qLines
    have hRhalf : (0 : ℝ) < (R : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hRpos _
    rw [Real.log_mul hRhalf.ne' (state_disorderObs_pos R hu0.le _ hγ).ne',
      Real.log_mul hRhalf.ne' (state_disorderObs_pos R le_rfl _ hγ).ne']
    ring
  obtain ⟨N₀, hN₀⟩ := boxCube_cofinal (bondEndpoints γ)
  let f_n : ℕ → ℝ → ℝ := fun n v =>
    LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) (boxCube n) (disorderObs R γ)
  let g_n : ℕ → ℝ → ℝ := fun n v =>
    ((R : ℝ) ^ (-(15 / 8 : ℝ)) *
      ∑ x ∈ boxCube n, LatticeGibbs.cov
        (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) (boxCube n))
        (disorderObs R γ) (LatticeGibbs.coord x)) / f_n n v
  let g_inf : ℝ → ℝ := fun v => (R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, siteSpinShift R v T r r' a x
  have hftc : ∀ n ≥ N₀, Real.log (f_n n u) - Real.log (f_n n 0) = ∫ v in (0 : ℝ)..u, g_n n v := by
    intro n _
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s => Real.log (f_n n s)) (g_n n v) v := by
      intro v _
      have hpos : 0 < f_n n v := lt_of_lt_of_le hc_low_pos (boxMean_disorderObs_ge_exp_neg R γ v (boxCube n))
      exact (hasDerivAt_boxMean_disorderObs R γ (boxCube n) v).log hpos.ne'
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_box_logDeriv R γ (boxCube n)).intervalIntegrable 0 u)).symm
  have hlhs_lim : Tendsto (fun n => Real.log (f_n n u) - Real.log (f_n n 0)) atTop
      (𝓝 (Real.log (LatticeGibbs.state J .plus (fun _ => fieldScale R u) (disorderObs R γ)) -
          Real.log (LatticeGibbs.state J .plus (fun _ => fieldScale R 0) (disorderObs R γ)))) := by
    have h1 := ((LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu0.le) .plus
      (local_disorderObs R γ)).comp tendsto_boxCube).log (state_disorderObs_pos R hu0.le _ hγ).ne'
    have h2 := ((LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R le_rfl) .plus
      (local_disorderObs R γ)).comp tendsto_boxCube).log (state_disorderObs_pos R le_rfl _ hγ).ne'
    exact h1.sub h2
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) u, Tendsto (fun n => g_n n v) atTop (𝓝 (g_inf v)) := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1
    have hden_pos := state_disorderObs_pos R hv0 _ hγ
    have hden_lim : Tendsto (fun n => f_n n v) atTop
        (𝓝 (LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ))) :=
      (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
        (local_disorderObs R γ)).comp tendsto_boxCube
    let F : ℕ → Site → ℝ := fun n x =>
      if x ∈ boxCube n then
        LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) (boxCube n))
          (disorderObs R γ) (LatticeGibbs.coord x)
      else 0
    let Flim : Site → ℝ := fun x =>
      LatticeGibbs.cov (LatticeGibbs.state J .plus (fun _ => fieldScale R v))
        (disorderObs R γ) (LatticeGibbs.coord x)
    have hsum_F : ∀ n, ∑' x : Site, F n x =
        ∑ x ∈ boxCube n, LatticeGibbs.cov
          (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) (boxCube n))
          (disorderObs R γ) (LatticeGibbs.coord x) := fun n => by
      rw [tsum_eq_sum (s := boxCube n)]
      · exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
      · intro x hx; exact ite_eq_right hx
    have hF_lim : ∀ x : Site, Tendsto (fun n => F n x) atTop (𝓝 (Flim x)) := by
      intro x
      have hcov_lim : Tendsto (fun n =>
          LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) (boxCube n))
            (disorderObs R γ) (LatticeGibbs.coord x)) atTop (𝓝 (Flim x)) := by
        have h1 := (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
          ((local_disorderObs R γ).prod (LatticeGibbs.coord_local x))).comp tendsto_boxCube
        have h2 := (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
          (local_disorderObs R γ)).comp tendsto_boxCube
        have h3 := (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
          (LatticeGibbs.coord_local x)).comp tendsto_boxCube
        exact h1.sub (h2.mul h3)
      obtain ⟨Nx, hNx⟩ := boxCube_cofinal {x}
      refine hcov_lim.congr' ?_
      filter_upwards [eventually_ge_atTop Nx] with n hn
      exact (ite_eq_left (hNx n hn (Finset.mem_singleton_self x))).symm
    have hF_bnd : ∀ n ≥ N₀, ∀ x : Site, ‖F n x‖ ≤ maj x := by
      intro n hn x
      dsimp only [F]
      split_ifs with hx
      · rw [Real.norm_eq_abs]
        exact abs_box_cov_disorderObs_coord_le R γ hv0 (hN₀ n hn) hx
      · rw [norm_zero]; exact hmaj_nn x
    have htsum_lim : Tendsto (fun n => ∑' x : Site, F (n + N₀) x) atTop (𝓝 (∑' x : Site, Flim x)) :=
      tendsto_tsum_of_dominated_convergence hmaj_sum (fun x => (hF_lim x).comp (tendsto_add_atTop_nat N₀))
        (Eventually.of_forall fun n x => hF_bnd (n + N₀) (Nat.le_add_left N₀ n) x)
    have htsum_lim' : Tendsto (fun n => ∑ x ∈ boxCube n,
        LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) (boxCube n))
          (disorderObs R γ) (LatticeGibbs.coord x)) atTop (𝓝 (∑' x : Site, Flim x)) := by
      have hshift : Tendsto (fun n => ∑' x : Site, F n x) atTop (𝓝 (∑' x : Site, Flim x)) :=
        (tendsto_add_atTop_iff_nat N₀).mp htsum_lim
      exact hshift.congr hsum_F
    have hg_lim : Tendsto (fun n => g_n n v) atTop
        (𝓝 (((R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑' x : Site, Flim x) /
          LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ))) :=
      (htsum_lim'.const_mul _).div hden_lim hden_pos.ne'
    have hident : ((R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑' x : Site, Flim x) /
        LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ) = g_inf v := by
      have hterm : ∀ x : Site, siteSpinShift R v T r r' a x =
          (R : ℝ) ^ (1 / 8 : ℝ) * (Flim x /
            LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ)) := by
        intro x
        unfold siteSpinShift Flim LatticeGibbs.cov
        rw [state_coord_eq_mLat R hv0 x, sub_div, mul_div_cancel_left₀ _ hden_pos.ne']
      dsimp only [g_inf]
      simp_rw [hterm, tsum_mul_left, tsum_div_const]
      have hpow : (R : ℝ) ^ (-2 : ℝ) * (R : ℝ) ^ (1 / 8 : ℝ) = (R : ℝ) ^ (-(15 / 8 : ℝ)) := by
        rw [← Real.rpow_add hRpos]; norm_num
      rw [← mul_assoc, hpow, mul_div_assoc]
    rwa [hident] at hg_lim
  have hmeas_g : ∀ᶠ n in atTop, AEStronglyMeasurable (g_n n) (volume.restrict (Set.uIoc 0 u)) :=
    Eventually.of_forall fun n => (continuous_box_logDeriv R γ (boxCube n)).aestronglyMeasurable
  have hbnd_g : ∀ᶠ n in atTop, ∀ᵐ v ∂volume, v ∈ Set.uIoc 0 u → ‖g_n n v‖ ≤ K_bnd := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    refine Eventually.of_forall fun v hv => ?_
    rw [Set.uIoc_of_le hu0.le] at hv
    have hv0 : 0 ≤ v := hv.1.le
    dsimp only [g_n, K_bnd]
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)))]
    have hf_ge : c_low ≤ f_n n v := boxMean_disorderObs_ge_exp_neg R γ v (boxCube n)
    have hf_pos : 0 < f_n n v := lt_of_lt_of_le hc_low_pos hf_ge
    rw [abs_of_pos hf_pos]
    refine div_le_div₀ (mul_nonneg (by positivity) (tsum_nonneg hmaj_nn)) ?_ hc_low_pos hf_ge
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ x ∈ boxCube n, LatticeGibbs.cov _ (disorderObs R γ) (LatticeGibbs.coord x)|
        ≤ ∑ x ∈ boxCube n, |LatticeGibbs.cov _ (disorderObs R γ) (LatticeGibbs.coord x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ boxCube n, maj x :=
          Finset.sum_le_sum fun x hx => abs_box_cov_disorderObs_coord_le R γ hv0 (hN₀ n hn) hx
      _ ≤ ∑' x : Site, maj x := hmaj_sum.sum_le_tsum (boxCube n) (fun x _ => hmaj_nn x)
  have hpt_ae : ∀ᵐ v ∂volume, v ∈ Set.uIoc 0 u → Tendsto (fun n => g_n n v) atTop (𝓝 (g_inf v)) :=
    Eventually.of_forall fun v hv => by
      rw [Set.uIoc_of_le hu0.le] at hv
      exact hpt v ⟨hv.1.le, hv.2⟩
  have hmeas_inf : AEStronglyMeasurable g_inf (volume.restrict (Set.Ioc 0 u)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (continuous_box_logDeriv R γ (boxCube n)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
          exact hpt v ⟨hv.1.le, hv.2⟩)
  have hint_inf : IntervalIntegrable g_inf volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0.le]
    refine (integrableOn_const (C := K_bnd) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
      hmeas_inf ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    refine le_of_tendsto (hpt v ⟨hv.1.le, hv.2⟩).norm ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [g_n, K_bnd]
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)))]
    have hf_ge : c_low ≤ f_n n v := boxMean_disorderObs_ge_exp_neg R γ v (boxCube n)
    rw [abs_of_pos (lt_of_lt_of_le hc_low_pos hf_ge)]
    refine div_le_div₀ (mul_nonneg (by positivity) (tsum_nonneg hmaj_nn)) ?_ hc_low_pos hf_ge
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ x ∈ boxCube n, LatticeGibbs.cov _ (disorderObs R γ) (LatticeGibbs.coord x)|
        ≤ ∑ x ∈ boxCube n, |LatticeGibbs.cov _ (disorderObs R γ) (LatticeGibbs.coord x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ boxCube n, maj x :=
          Finset.sum_le_sum fun x hx => abs_box_cov_disorderObs_coord_le R γ hv.1.le (hN₀ n hn) hx
      _ ≤ ∑' x : Site, maj x := hmaj_sum.sum_le_tsum (boxCube n) (fun x _ => hmaj_nn x)
  have hrhs_lim : Tendsto (fun n => ∫ v in (0 : ℝ)..u, g_n n v) atTop
      (𝓝 (∫ v in (0 : ℝ)..u, g_inf v)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K_bnd)
      hmeas_g hbnd_g intervalIntegrable_const hpt_ae
  have hrhs_lim' : Tendsto (fun n => Real.log (f_n n u) - Real.log (f_n n 0)) atTop
      (𝓝 (∫ v in (0 : ℝ)..u, g_inf v)) :=
    hrhs_lim.congr' (by filter_upwards [eventually_ge_atTop N₀] with n hn; exact (hftc n hn).symm)
  rw [hlog_eq]
  exact ⟨hint_inf, tendsto_nhds_unique hlhs_lim hrhs_lim'⟩

/-! ### Part 5. Near and far contributions in two dimensions -/

private lemma card_int_Icc_le (α β : ℝ) :
    ((Finset.Icc ⌈α⌉ ⌊β⌋).card : ℝ) ≤ max (β - α + 2) 0 := by
  by_cases h : ⌈α⌉ ≤ ⌊β⌋
  · rw [Int.card_Icc]
    have h1 : (⌊β⌋ + 1 - ⌈α⌉).toNat = (⌊β⌋ + 1 - ⌈α⌉ : ℤ) := Int.toNat_of_nonneg (by omega)
    have h2 : (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℕ) : ℝ) = ((⌊β⌋ : ℝ) + 1 - (⌈α⌉ : ℝ)) := by
      exact_mod_cast h1
    rw [h2]
    have hα : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
    have hβ : (⌊β⌋ : ℝ) ≤ β := Int.floor_le β
    exact le_trans (by linarith) (le_max_left _ _)
  · have hemp : Finset.Icc ⌈α⌉ ⌊β⌋ = ∅ := Finset.Icc_eq_empty h
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact le_max_right _ _

private lemma card_int_Icc_le_of_le {α β : ℝ} (h : α ≤ β) :
    ((Finset.Icc ⌈α⌉ ⌊β⌋).card : ℝ) ≤ β - α + 2 := by
  have h1 := card_int_Icc_le α β
  rwa [max_eq_left (by linarith)] at h1

private lemma mem_int_Icc_of_bounds {k : ℤ} {α β : ℝ} (h1 : α ≤ (k : ℝ)) (h2 : (k : ℝ) ≤ β) :
    k ∈ Finset.Icc ⌈α⌉ ⌊β⌋ := by
  rw [Finset.mem_Icc]
  exact ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩

/-- Near/far bound on `R^{-2} ∑'_x siteSpinShift(x)` for a fixed `v ∈ [0, 1]`. -/
lemma tsum_siteSpinShift_lower (inp : PublishedZeroFieldInputs)
    {ν C_inf : ℝ} (hν : 0 < ν) (hC_inf : 0 < C_inf)
    {b C' : ℝ} (hb : 1 ≤ b) (hC' : 1 ≤ C')
    (R : ℕ) (hR : 1 ≤ R) {v T r r' a : ℝ}
    (hv0 : 0 ≤ v) (_hv1 : v ≤ 1) (hT : 2 ≤ T)
    (ha1 : |a - (r' - r) / 2| ≤ b * T) (ha2 : |a + (r' - r) / 2| ≤ b * T)
    (hcov : ∀ x : Site, 2 ≤ sideDist R T r r' a x →
      |qLines R v T r r' a * siteSpinShift R v T r r' a x| ≤
        C_inf * Real.exp (-ν * sideDist R T r r' a x)) :
    let C_near : ℝ := 2 * (2 + 2 * C') * (b + 1 + 2 * C')
    let C_far : ℝ := 12 * (b + 5 + 4 * C') * (1 + 2 / ν) / (1 - Real.exp (-(ν / 2)))
    Summable (fun x : Site => siteSpinShift R v T r r' a x) ∧
    (R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, siteSpinShift R v T r r' a x ≥
      -C_near * T ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) -
        C_far * T * (C_inf / qLines R v T r r' a) * Real.exp (-ν * (C' * T)) := by
  intro C_near C_far
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hRge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hqpos : 0 < qLines R v T r r' a := (qLines_pos_thm R hR hv0 T r r' a).1
  have hD_ge2 : 2 ≤ C' * T := by nlinarith
  set D : ℝ := C' * T
  have hD_pos : 0 < D := by linarith
  -- Summability of `siteSpinShift` from the FKG majorant
  have hsum_ss : Summable (fun x : Site => siteSpinShift R v T r r' a x) := by
    set γ := bondsL R T r r' a
    set J := LatticeGibbs.Planar.J (betaScale R)
    have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
    have hden_pos := state_disorderObs_pos R hv0 _ (wellOriented_bondsL R T r r' a)
    have hmaj := summable_disorderObs_majorant inp R hR γ
    refine Summable.of_norm_bounded (g := fun x =>
      ((R : ℝ) ^ (1 / 8 : ℝ) / LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ)) *
        (Real.exp (2 * betaScale R * (γ.card : ℝ)) * ∑ y ∈ bondEndpoints γ, cov0Lat R (x - y)))
      (hmaj.mul_left _) fun x => ?_
    have hss_eq : siteSpinShift R v T r r' a x =
        ((R : ℝ) ^ (1 / 8 : ℝ) / LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ)) *
        LatticeGibbs.cov (LatticeGibbs.state J .plus (fun _ => fieldScale R v))
          (disorderObs R γ) (LatticeGibbs.coord x) := by
      unfold siteSpinShift LatticeGibbs.cov
      rw [state_coord_eq_mLat R hv0 x]
      have hne : LatticeGibbs.state J .plus (fun _ => fieldScale R v) (disorderObs R γ) ≠ 0 := hden_pos.ne'
      field_simp [hne]
      ring
    rw [hss_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcov_lim : Tendsto (fun Λ =>
        LatticeGibbs.cov (LatticeGibbs.boxMean J .plus (fun _ => fieldScale R v) Λ)
          (disorderObs R γ) (LatticeGibbs.coord x)) atTop
        (𝓝 (LatticeGibbs.cov (LatticeGibbs.state J .plus (fun _ => fieldScale R v))
          (disorderObs R γ) (LatticeGibbs.coord x))) :=
      (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
        ((local_disorderObs R γ).prod (LatticeGibbs.coord_local x))).sub
        ((LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
          (local_disorderObs R γ)).mul
         (LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hv0) .plus
          (LatticeGibbs.coord_local x)))
    refine le_of_tendsto hcov_lim.abs ?_
    filter_upwards [eventually_ge_atTop ({x} ∪ bondEndpoints γ)] with Λ hΛ
    exact abs_box_cov_disorderObs_coord_le R γ hv0
      (Finset.Subset.trans Finset.subset_union_right hΛ)
      (hΛ (Finset.mem_union_left _ (Finset.mem_singleton_self x)))
  -- Intervals `I1, I2` and their lengths `≤ b * T`
  set I1_lo := min (-r / 2) (a - r' / 2)
  set I1_hi := max (-r / 2) (a - r' / 2)
  set I2_lo := min (r / 2) (a + r' / 2)
  set I2_hi := max (r / 2) (a + r' / 2)
  have hI1_len : I1_hi - I1_lo ≤ b * T := by
    have : I1_hi - I1_lo = |a - r' / 2 - (-r / 2)| := by
      dsimp [I1_hi, I1_lo]; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [this, show a - r' / 2 - (-r / 2) = a - (r' - r) / 2 by ring]; exact ha1
  have hI2_len : I2_hi - I2_lo ≤ b * T := by
    have : I2_hi - I2_lo = |a + r' / 2 - r / 2| := by
      dsimp [I2_hi, I2_lo]; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [this, show a + r' / 2 - r / 2 = a + (r' - r) / 2 by ring]; exact ha2
  have hI1_le : I1_lo ≤ I1_hi := min_le_max
  have hI2_le : I2_lo ≤ I2_hi := min_le_max
  -- Explicit finite covering of the near set `{x : sideDist x ≤ D}`
  let nearBox1 : Finset Site :=
    Finset.Icc ⌈-D * (R : ℝ)⌉ ⌊(T + D) * (R : ℝ)⌋ ×ˢ
    Finset.Icc ⌈(I1_lo - D) * (R : ℝ)⌉ ⌊(I1_hi + D) * (R : ℝ)⌋
  let nearBox2 : Finset Site :=
    Finset.Icc ⌈-D * (R : ℝ)⌉ ⌊(T + D) * (R : ℝ)⌋ ×ˢ
    Finset.Icc ⌈(I2_lo - D) * (R : ℝ)⌉ ⌊(I2_hi + D) * (R : ℝ)⌋
  let nearFin : Finset Site := nearBox1 ∪ nearBox2
  have hnear_mem : ∀ x : Site, sideDist R T r r' a x ≤ D → x ∈ nearFin := by
    intro x hx
    unfold sideDist at hx
    have h1 := le_trans (le_max_left _ _) hx
    have h2 := le_trans (le_max_right _ _) hx
    have ht := (intervalDist_le_iff hD_pos.le).mp h1
    have hx1 : x.1 ∈ Finset.Icc ⌈-D * (R : ℝ)⌉ ⌊(T + D) * (R : ℝ)⌋ :=
      mem_int_Icc_of_bounds
        (by have := (le_div_iff₀ hRpos).mp ht.1; linarith)
        (by have := (div_le_iff₀ hRpos).mp ht.2; linarith)
    rcases min_le_iff.mp h2 with hy1 | hy2
    · have hy := (intervalDist_le_iff hD_pos.le).mp hy1
      refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hx1, mem_int_Icc_of_bounds ?_ ?_⟩)
      · exact (le_div_iff₀ hRpos).mp hy.1
      · exact (div_le_iff₀ hRpos).mp hy.2
    · have hy := (intervalDist_le_iff hD_pos.le).mp hy2
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hx1, mem_int_Icc_of_bounds ?_ ?_⟩)
      · exact (le_div_iff₀ hRpos).mp hy.1
      · exact (div_le_iff₀ hRpos).mp hy.2
  have hnear_card : (nearFin.card : ℝ) ≤ C_near * T ^ 2 * (R : ℝ) ^ 2 := by
    have hbox : ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ b * T →
        (((Finset.Icc ⌈-D * (R : ℝ)⌉ ⌊(T + D) * (R : ℝ)⌋ ×ˢ
          Finset.Icc ⌈(lo - D) * (R : ℝ)⌉ ⌊(hi + D) * (R : ℝ)⌋).card : ℕ) : ℝ) ≤
        (2 + 2 * C') * (b + 1 + 2 * C') * T ^ 2 * (R : ℝ) ^ 2 := by
      intro lo hi hlo hlen
      rw [Finset.card_product, Nat.cast_mul]
      have hc1 : ((Finset.Icc ⌈-D * (R : ℝ)⌉ ⌊(T + D) * (R : ℝ)⌋).card : ℝ) ≤
          (2 + 2 * C') * T * (R : ℝ) := by
        calc _ ≤ (T + D) * (R : ℝ) - (-D * (R : ℝ)) + 2 :=
              card_int_Icc_le_of_le (by nlinarith)
          _ = (T + 2 * D) * (R : ℝ) + 2 := by ring
          _ ≤ (2 + 2 * C') * T * (R : ℝ) := by dsimp [D]; nlinarith
      have hc2 : ((Finset.Icc ⌈(lo - D) * (R : ℝ)⌉ ⌊(hi + D) * (R : ℝ)⌋).card : ℝ) ≤
          (b + 1 + 2 * C') * T * (R : ℝ) := by
        calc _ ≤ (hi + D) * (R : ℝ) - (lo - D) * (R : ℝ) + 2 :=
              card_int_Icc_le_of_le (by nlinarith)
          _ = ((hi - lo) + 2 * D) * (R : ℝ) + 2 := by ring
          _ ≤ (b * T + 2 * D) * (R : ℝ) + 2 := by nlinarith
          _ ≤ (b + 1 + 2 * C') * T * (R : ℝ) := by dsimp [D]; nlinarith
      have hmul := mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      linarith
    have hu : (nearFin.card : ℝ) ≤ (nearBox1.card : ℝ) + (nearBox2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le nearBox1 nearBox2
    have h1 := hbox I1_lo I1_hi hI1_le hI1_len
    have h2 := hbox I2_lo I2_hi hI2_le hI2_len
    dsimp [C_near]; linarith
  -- Explicit finite covering of each far shell `m : ℕ` (`D + m ≤ sideDist x < D + m + 1`)
  let shellBox : ℝ → ℝ → ℕ → Finset Site := fun lo hi m =>
    let d0 : ℝ := D + (m : ℝ)
    let d1 : ℝ := D + (m : ℝ) + 1
    (Finset.Icc ⌈-d1 * (R : ℝ)⌉ ⌊-d0 * (R : ℝ)⌋ ×ˢ Finset.Icc ⌈(lo - d1) * (R : ℝ)⌉ ⌊(hi + d1) * (R : ℝ)⌋) ∪
    (Finset.Icc ⌈(T + d0) * (R : ℝ)⌉ ⌊(T + d1) * (R : ℝ)⌋ ×ˢ Finset.Icc ⌈(lo - d1) * (R : ℝ)⌉ ⌊(hi + d1) * (R : ℝ)⌋) ∪
    (Finset.Icc ⌈-d1 * (R : ℝ)⌉ ⌊(T + d1) * (R : ℝ)⌋ ×ˢ Finset.Icc ⌈(lo - d1) * (R : ℝ)⌉ ⌊(lo - d0) * (R : ℝ)⌋) ∪
    (Finset.Icc ⌈-d1 * (R : ℝ)⌉ ⌊(T + d1) * (R : ℝ)⌋ ×ˢ Finset.Icc ⌈(hi + d0) * (R : ℝ)⌉ ⌊(hi + d1) * (R : ℝ)⌋)
  let shellFin : ℕ → Finset Site := fun m => shellBox I1_lo I1_hi m ∪ shellBox I2_lo I2_hi m
  have hshell_mem : ∀ (m : ℕ) (x : Site),
      D + (m : ℝ) ≤ sideDist R T r r' a x → sideDist R T r r' a x < D + (m : ℝ) + 1 →
      x ∈ shellFin m := by
    intro m x hlo hhi
    set d0 : ℝ := D + (m : ℝ)
    set d1 : ℝ := D + (m : ℝ) + 1
    have hd1_nn : 0 ≤ d1 := by positivity
    unfold sideDist at hlo hhi
    have hdt_lt : intervalDist 0 T ((x.1 : ℝ) / (R : ℝ)) ≤ d1 := le_trans (le_max_left _ _) hhi.le
    have hdy_lt : min (intervalDist I1_lo I1_hi ((x.2 : ℝ) / (R : ℝ)))
        (intervalDist I2_lo I2_hi ((x.2 : ℝ) / (R : ℝ))) ≤ d1 := le_trans (le_max_right _ _) hhi.le
    have hx1_full : x.1 ∈ Finset.Icc ⌈-d1 * (R : ℝ)⌉ ⌊(T + d1) * (R : ℝ)⌋ := by
      have ht := (intervalDist_le_iff hd1_nn).mp hdt_lt
      exact mem_int_Icc_of_bounds
        (by have := (le_div_iff₀ hRpos).mp ht.1; linarith)
        (by have := (div_le_iff₀ hRpos).mp ht.2; linarith)
    have hbox_mem : ∀ (lo hi : ℝ),
        intervalDist lo hi ((x.2 : ℝ) / (R : ℝ)) ≤ d1 →
        (d0 ≤ intervalDist 0 T ((x.1 : ℝ) / (R : ℝ)) ∨ d0 ≤ intervalDist lo hi ((x.2 : ℝ) / (R : ℝ))) →
        x ∈ shellBox lo hi m := by
      intro lo hi hy_le hor
      have hy_full : x.2 ∈ Finset.Icc ⌈(lo - d1) * (R : ℝ)⌉ ⌊(hi + d1) * (R : ℝ)⌋ := by
        have hy := (intervalDist_le_iff hd1_nn).mp hy_le
        exact mem_int_Icc_of_bounds ((le_div_iff₀ hRpos).mp hy.1) ((div_le_iff₀ hRpos).mp hy.2)
      rcases hor with hdt_ge | hdy_ge
      · unfold intervalDist at hdt_ge
        have hd0_pos : 0 < d0 := by positivity
        rcases le_max_iff.mp hdt_ge with hleft | hright
        · have h1 : (x.1 : ℝ) ≤ -d0 * (R : ℝ) := by
            have := (div_le_iff₀ hRpos).mp (show (x.1 : ℝ) / (R : ℝ) ≤ -d0 by linarith); linarith
          have h2 : -d1 * (R : ℝ) ≤ (x.1 : ℝ) := by
            have := (le_div_iff₀ hRpos).mp ((intervalDist_le_iff hd1_nn).mp hdt_lt).1; linarith
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨mem_int_Icc_of_bounds h2 h1, hy_full⟩)))
        · rcases le_max_iff.mp hright with hgt | hzero
          · have h1 : (T + d0) * (R : ℝ) ≤ (x.1 : ℝ) := by
              have := (le_div_iff₀ hRpos).mp (show T + d0 ≤ (x.1 : ℝ) / (R : ℝ) by linarith); linarith
            have h2 : (x.1 : ℝ) ≤ (T + d1) * (R : ℝ) := by
              have := (div_le_iff₀ hRpos).mp ((intervalDist_le_iff hd1_nn).mp hdt_lt).2; linarith
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨mem_int_Icc_of_bounds h1 h2, hy_full⟩)))
          · linarith
      · unfold intervalDist at hdy_ge
        have hd0_pos : 0 < d0 := by positivity
        rcases le_max_iff.mp hdy_ge with hleft | hright
        · have h1 : (x.2 : ℝ) ≤ (lo - d0) * (R : ℝ) :=
            (div_le_iff₀ hRpos).mp (show (x.2 : ℝ) / (R : ℝ) ≤ lo - d0 by linarith)
          have h2 : (lo - d1) * (R : ℝ) ≤ (x.2 : ℝ) :=
            (le_div_iff₀ hRpos).mp ((intervalDist_le_iff hd1_nn).mp hy_le).1
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨hx1_full, mem_int_Icc_of_bounds h2 h1⟩))
        · rcases le_max_iff.mp hright with hgt | hzero
          · have h1 : (hi + d0) * (R : ℝ) ≤ (x.2 : ℝ) :=
              (le_div_iff₀ hRpos).mp (show hi + d0 ≤ (x.2 : ℝ) / (R : ℝ) by linarith)
            have h2 : (x.2 : ℝ) ≤ (hi + d1) * (R : ℝ) :=
              (div_le_iff₀ hRpos).mp ((intervalDist_le_iff hd1_nn).mp hy_le).2
            exact Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨hx1_full, mem_int_Icc_of_bounds h1 h2⟩)
          · linarith
    rcases min_le_iff.mp hdy_lt with hy1 | hy2
    · refine Finset.mem_union_left _ (hbox_mem I1_lo I1_hi hy1 ?_)
      rcases le_max_iff.mp hlo with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (le_trans h2 (min_le_left _ _))
    · refine Finset.mem_union_right _ (hbox_mem I2_lo I2_hi hy2 ?_)
      rcases le_max_iff.mp hlo with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (le_trans h2 (min_le_right _ _))
  have hshell_card : ∀ m : ℕ, ((shellFin m).card : ℝ) ≤
      12 * (b + 5 + 4 * C') * T * ((m : ℝ) + 1) * (R : ℝ) ^ 2 := by
    intro m
    set d0 : ℝ := D + (m : ℝ)
    set d1 : ℝ := D + (m : ℝ) + 1
    have hd0_nn : 0 ≤ d0 := by positivity
    have hd1_nn : 0 ≤ d1 := by positivity
    have hstrip : ∀ α : ℝ, ((Finset.Icc ⌈α * (R : ℝ)⌉ ⌊(α + 1) * (R : ℝ)⌋).card : ℝ) ≤ 3 * (R : ℝ) := by
      intro α
      calc _ ≤ (α + 1) * (R : ℝ) - α * (R : ℝ) + 2 := card_int_Icc_le_of_le (by linarith)
        _ = (R : ℝ) + 2 := by ring
        _ ≤ 3 * (R : ℝ) := by linarith
    have hsbox : ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ b * T →
        ((shellBox lo hi m).card : ℝ) ≤ 6 * (b + 5 + 4 * C') * T * ((m : ℝ) + 1) * (R : ℝ) ^ 2 := by
      intro lo hi hlo hlen
      set A1 := Finset.Icc ⌈-d1 * (R : ℝ)⌉ ⌊-d0 * (R : ℝ)⌋
      set A2 := Finset.Icc ⌈(T + d0) * (R : ℝ)⌉ ⌊(T + d1) * (R : ℝ)⌋
      set A3 := Finset.Icc ⌈-d1 * (R : ℝ)⌉ ⌊(T + d1) * (R : ℝ)⌋
      set B1 := Finset.Icc ⌈(lo - d1) * (R : ℝ)⌉ ⌊(hi + d1) * (R : ℝ)⌋
      set B2 := Finset.Icc ⌈(lo - d1) * (R : ℝ)⌉ ⌊(lo - d0) * (R : ℝ)⌋
      set B3 := Finset.Icc ⌈(hi + d0) * (R : ℝ)⌉ ⌊(hi + d1) * (R : ℝ)⌋
      have hu1 : ((shellBox lo hi m).card : ℝ) ≤
          (A1.card : ℝ) * (B1.card : ℝ) + (A2.card : ℝ) * (B1.card : ℝ) +
          (A3.card : ℝ) * (B2.card : ℝ) + (A3.card : ℝ) * (B3.card : ℝ) := by
        have h1 := Finset.card_union_le (((A1 ×ˢ B1) ∪ (A2 ×ˢ B1)) ∪ (A3 ×ˢ B2)) (A3 ×ˢ B3)
        have h2 := Finset.card_union_le ((A1 ×ˢ B1) ∪ (A2 ×ˢ B1)) (A3 ×ˢ B2)
        have h3 := Finset.card_union_le (A1 ×ˢ B1) (A2 ×ˢ B1)
        simp only [Finset.card_product] at h1 h2 h3
        have hnat : (shellBox lo hi m).card ≤
            A1.card * B1.card + A2.card * B1.card + A3.card * B2.card + A3.card * B3.card :=
          le_trans h1 (Nat.add_le_add_right (le_trans h2 (Nat.add_le_add_right h3 _)) _)
        exact_mod_cast hnat
      have hs1 : (A1.card : ℝ) ≤ 3 * (R : ℝ) := by
        have := hstrip (-d1); rwa [show -d1 + 1 = -d0 by dsimp [d0, d1]; ring] at this
      have hs2 : (A2.card : ℝ) ≤ 3 * (R : ℝ) := by
        have := hstrip (T + d0); rwa [show T + d0 + 1 = T + d1 by dsimp [d0, d1]; ring] at this
      have hs3 : (B2.card : ℝ) ≤ 3 * (R : ℝ) := by
        have := hstrip (lo - d1); rwa [show lo - d1 + 1 = lo - d0 by dsimp [d0, d1]; ring] at this
      have hs4 : (B3.card : ℝ) ≤ 3 * (R : ℝ) := by
        have := hstrip (hi + d0); rwa [show hi + d0 + 1 = hi + d1 by dsimp [d0, d1]; ring] at this
      have hlong_y : (B1.card : ℝ) ≤ (b * T + 2 * d1 + 2) * (R : ℝ) := by
        have hle_y : (lo - d1) * (R : ℝ) ≤ (hi + d1) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hRpos.le
        calc (B1.card : ℝ) ≤ (hi + d1) * (R : ℝ) - (lo - d1) * (R : ℝ) + 2 := card_int_Icc_le_of_le hle_y
          _ = ((hi - lo) + 2 * d1) * (R : ℝ) + 2 := by ring
          _ ≤ (b * T + 2 * d1) * (R : ℝ) + 2 * (R : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show hi - lo + 2 * d1 ≤ b * T + 2 * d1 by linarith) hRpos.le
              linarith
          _ = (b * T + 2 * d1 + 2) * (R : ℝ) := by ring
      have hlong_x : (A3.card : ℝ) ≤ (T + 2 * d1 + 2) * (R : ℝ) := by
        have hle_x : -d1 * (R : ℝ) ≤ (T + d1) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hRpos.le
        calc (A3.card : ℝ) ≤ (T + d1) * (R : ℝ) - (-d1 * (R : ℝ)) + 2 := card_int_Icc_le_of_le hle_x
          _ = (T + 2 * d1) * (R : ℝ) + 2 := by ring
          _ ≤ (T + 2 * d1) * (R : ℝ) + 2 * (R : ℝ) := by linarith
          _ = (T + 2 * d1 + 2) * (R : ℝ) := by ring
      have hsum_bd : (b * T + 2 * d1 + 2) + (T + 2 * d1 + 2) ≤ (b + 5 + 4 * C') * T * ((m : ℝ) + 1) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h_exp : (b * T + 2 * d1 + 2) + (T + 2 * d1 + 2) =
            (b + 1 + 4 * C') * T + 4 * (m : ℝ) + 8 := by dsimp [d1, D]; ring
        rw [h_exp]
        have hT2 : 4 * (m : ℝ) + 8 ≤ 4 * T * ((m : ℝ) + 1) := by
          have h1 : 4 * T * ((m : ℝ) + 1) - (4 * (m : ℝ) + 8) = 4 * (T - 1) * (m : ℝ) + 4 * (T - 2) := by ring
          have h2 : 0 ≤ T - 1 := by linarith
          have h3 : 0 ≤ T - 2 := by linarith
          have h4 : 0 ≤ 4 * (T - 1) * (m : ℝ) + 4 * (T - 2) := by positivity
          linarith
        have h1 : (b + 1 + 4 * C') * T ≤ (b + 1 + 4 * C') * T * ((m : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        have h2 : (b + 1 + 4 * C') * T * ((m : ℝ) + 1) + 4 * T * ((m : ℝ) + 1) =
            (b + 5 + 4 * C') * T * ((m : ℝ) + 1) := by ring
        linarith
      have h1 := mul_le_mul hs1 hlong_y (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul hs2 hlong_y (Nat.cast_nonneg _) (by positivity)
      have h3 := mul_le_mul hlong_x hs3 (Nat.cast_nonneg _) (by positivity)
      have h4 := mul_le_mul hlong_x hs4 (Nat.cast_nonneg _) (by positivity)
      have htot : ((shellBox lo hi m).card : ℝ) ≤
          6 * ((b * T + 2 * d1 + 2) + (T + 2 * d1 + 2)) * (R : ℝ) ^ 2 := by
        have hcomb : (3 * (R : ℝ)) * ((b * T + 2 * d1 + 2) * (R : ℝ)) +
            (3 * (R : ℝ)) * ((b * T + 2 * d1 + 2) * (R : ℝ)) +
            ((T + 2 * d1 + 2) * (R : ℝ)) * (3 * (R : ℝ)) +
            ((T + 2 * d1 + 2) * (R : ℝ)) * (3 * (R : ℝ)) =
            6 * ((b * T + 2 * d1 + 2) + (T + 2 * d1 + 2)) * (R : ℝ) ^ 2 := by ring
        linarith
      have hfinal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 6)) (sq_nonneg (R : ℝ))
      linarith
    have hu : ((shellFin m).card : ℝ) ≤ ((shellBox I1_lo I1_hi m).card : ℝ) + ((shellBox I2_lo I2_hi m).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith [hsbox I1_lo I1_hi hI1_le hI1_len, hsbox I2_lo I2_hi hI2_le hI2_len]
  -- Bound `-∑'_x siteSpinShift x` via finite partial sums over any `F : Finset Site`
  refine ⟨hsum_ss, ?_⟩
  have htsum_ge : -(∑' x : Site, siteSpinShift R v T r r' a x) ≤
      C_near * T ^ 2 * (R : ℝ) ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) +
        C_far * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D) := by
    rw [← tsum_neg]
    have hnn : ∀ x : Site, 0 ≤ -siteSpinShift R v T r r' a x := fun x =>
      neg_nonneg.mpr (siteSpinShift_bounds_thm R hR hv0 T r r' a x).2
    refine (hsum_ss.neg).tsum_le_of_sum_le ?_
    intro F
    -- Split `F` into `F_near = F.filter (d ≤ D)` and `F_far = F.filter (D < d)`
    rw [← Finset.sum_filter_add_sum_filter_not F (fun x => sideDist R T r r' a x ≤ D)]
    refine add_le_add ?_ ?_
    · -- Near part
      have hsub : F.filter (fun x => sideDist R T r r' a x ≤ D) ⊆ nearFin := fun x hx =>
        hnear_mem x (Finset.mem_filter.mp hx).2
      calc ∑ x ∈ F.filter (fun x => sideDist R T r r' a x ≤ D), -siteSpinShift R v T r r' a x
          ≤ ∑ _x ∈ F.filter (fun x => sideDist R T r r' a x ≤ D),
              (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) :=
            Finset.sum_le_sum fun x _ => by linarith [(siteSpinShift_bounds_thm R hR hv0 T r r' a x).1]
        _ = ((F.filter (fun x => sideDist R T r r' a x ≤ D)).card : ℝ) *
              (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) := by simp
        _ ≤ (nearFin.card : ℝ) * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
              (mul_nonneg (by positivity) (mLat_nonneg R hv0))
        _ ≤ C_near * T ^ 2 * (R : ℝ) ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) :=
            mul_le_mul_of_nonneg_right hnear_card (mul_nonneg (by positivity) (mLat_nonneg R hv0))
    · -- Far part: bucket by shell `m = ⌊sideDist x - D⌋₊`
      set Ffar := F.filter (fun x => ¬ sideDist R T r r' a x ≤ D)
      set Mmax : ℕ := Ffar.sup (fun x => ⌊sideDist R T r r' a x - D⌋₊) + 1
      have hbucket : Ffar ⊆ (Finset.range Mmax).biUnion (fun m => shellFin m) := by
        intro x hx
        have hgt : D < sideDist R T r r' a x := not_le.mp (Finset.mem_filter.mp hx).2
        set m := ⌊sideDist R T r r' a x - D⌋₊
        have hm_lt : m < Mmax := Nat.lt_succ_of_le (Finset.le_sup (f := fun z => ⌊sideDist R T r r' a z - D⌋₊) hx)
        have hlo : D + (m : ℝ) ≤ sideDist R T r r' a x := by
          have := Nat.floor_le (sub_nonneg.mpr hgt.le); linarith
        have hhi : sideDist R T r r' a x < D + (m : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (sideDist R T r r' a x - D); linarith
        exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, hshell_mem m x hlo hhi⟩
      have hfar_term : ∀ x ∈ Ffar, -siteSpinShift R v T r r' a x ≤
          (C_inf / qLines R v T r r' a) * Real.exp (-ν * sideDist R T r r' a x) := by
        intro x hx
        have hgt : D < sideDist R T r r' a x := not_le.mp (Finset.mem_filter.mp hx).2
        have hc := hcov x (by linarith)
        rw [abs_mul, abs_of_pos hqpos] at hc
        rw [div_mul_eq_mul_div, le_div_iff₀ hqpos]
        have hneg : |siteSpinShift R v T r r' a x| = -siteSpinShift R v T r r' a x :=
          abs_of_nonpos (siteSpinShift_bounds_thm R hR hv0 T r r' a x).2
        rw [hneg] at hc; linarith
      calc ∑ x ∈ Ffar, -siteSpinShift R v T r r' a x
          ≤ ∑ x ∈ Ffar, (C_inf / qLines R v T r r' a) * Real.exp (-ν * sideDist R T r r' a x) :=
            Finset.sum_le_sum hfar_term
        _ ≤ ∑ m ∈ Finset.range Mmax,
              ∑ x ∈ Ffar.filter (fun x => ⌊sideDist R T r r' a x - D⌋₊ = m),
                (C_inf / qLines R v T r r' a) * Real.exp (-ν * sideDist R T r r' a x) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => ⌊sideDist R T r r' a x - D⌋₊)
              (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le
                (Finset.le_sup (f := fun z => ⌊sideDist R T r r' a z - D⌋₊) hx)))]
        _ ≤ ∑ m ∈ Finset.range Mmax,
              ((shellFin m).card : ℝ) * ((C_inf / qLines R v T r r' a) * Real.exp (-ν * (D + (m : ℝ)))) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hsub_m : Ffar.filter (fun x => ⌊sideDist R T r r' a x - D⌋₊ = m) ⊆ shellFin m := by
              intro x hx
              obtain ⟨hxF, hm_eq⟩ := Finset.mem_filter.mp hx
              have hgt : D < sideDist R T r r' a x := not_le.mp (Finset.mem_filter.mp hxF).2
              have hlo : D + (m : ℝ) ≤ sideDist R T r r' a x := by
                rw [← hm_eq]; linarith [Nat.floor_le (sub_nonneg.mpr hgt.le)]
              have hhi : sideDist R T r r' a x < D + (m : ℝ) + 1 := by
                rw [← hm_eq]; linarith [Nat.lt_floor_add_one (sideDist R T r r' a x - D)]
              exact hshell_mem m x hlo hhi
            calc ∑ x ∈ Ffar.filter (fun x => ⌊sideDist R T r r' a x - D⌋₊ = m),
                    (C_inf / qLines R v T r r' a) * Real.exp (-ν * sideDist R T r r' a x)
                ≤ ∑ _x ∈ Ffar.filter (fun x => ⌊sideDist R T r r' a x - D⌋₊ = m),
                    (C_inf / qLines R v T r r' a) * Real.exp (-ν * (D + (m : ℝ))) := by
                  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                  obtain ⟨hxF, hm_eq⟩ := Finset.mem_filter.mp hx
                  have hgt : D < sideDist R T r r' a x := not_le.mp (Finset.mem_filter.mp hxF).2
                  have hlo : D + (m : ℝ) ≤ sideDist R T r r' a x := by
                    rw [← hm_eq]; linarith [Nat.floor_le (sub_nonneg.mpr hgt.le)]
                  nlinarith
              _ = ((Ffar.filter (fun x => ⌊sideDist R T r r' a x - D⌋₊ = m)).card : ℝ) *
                    ((C_inf / qLines R v T r r' a) * Real.exp (-ν * (D + (m : ℝ)))) := by simp
              _ ≤ ((shellFin m).card : ℝ) *
                    ((C_inf / qLines R v T r r' a) * Real.exp (-ν * (D + (m : ℝ)))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_m) (by positivity)
        _ ≤ ∑ m ∈ Finset.range Mmax,
              (12 * (b + 5 + 4 * C') * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) *
                ((1 + 2 / ν) * (Real.exp (-(ν / 2))) ^ m) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hsc := hshell_card m
            have hm_exp : ((m : ℝ) + 1) * Real.exp (-ν * (m : ℝ)) ≤
                (1 + 2 / ν) * (Real.exp (-(ν / 2))) ^ m := by
              have h1 : (m : ℝ) + 1 ≤ (1 + 2 / ν) * Real.exp ((ν / 2) * (m : ℝ)) := by
                have hexp := Real.add_one_le_exp ((ν / 2) * (m : ℝ))
                have hprod : (1 + 2 / ν) * ((ν / 2) * (m : ℝ) + 1) =
                    (m : ℝ) + 1 + (ν / 2) * (m : ℝ) + 2 / ν := by field_simp [hν.ne']; ring
                have h2 : (m : ℝ) + 1 ≤ (1 + 2 / ν) * ((ν / 2) * (m : ℝ) + 1) := by
                  rw [hprod]
                  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                  have hterm1 : 0 ≤ (ν / 2) * (m : ℝ) := by positivity
                  have hterm2 : 0 ≤ 2 / ν := by positivity
                  linarith
                exact h2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-ν * (m : ℝ))).le
              rw [mul_assoc, ← Real.exp_add] at h2
              have h3 : (Real.exp (-(ν / 2))) ^ m = Real.exp ((ν / 2) * (m : ℝ) + -ν * (m : ℝ)) := by
                rw [← Real.exp_natCast_mul]; congr 1; ring
              rwa [← h3] at h2
            have hsplit : Real.exp (-ν * (D + (m : ℝ))) = Real.exp (-ν * D) * Real.exp (-ν * (m : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hsplit]
            calc ((shellFin m).card : ℝ) *
                    ((C_inf / qLines R v T r r' a) * (Real.exp (-ν * D) * Real.exp (-ν * (m : ℝ))))
                ≤ (12 * (b + 5 + 4 * C') * T * ((m : ℝ) + 1) * (R : ℝ) ^ 2) *
                    ((C_inf / qLines R v T r r' a) * (Real.exp (-ν * D) * Real.exp (-ν * (m : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hsc (by positivity)
              _ = (12 * (b + 5 + 4 * C') * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) *
                    (((m : ℝ) + 1) * Real.exp (-ν * (m : ℝ))) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hm_exp (by positivity)
        _ ≤ C_far * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            have hlt1 : Real.exp (-(ν / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            have hgeom : ∑ m ∈ Finset.range Mmax, (Real.exp (-(ν / 2))) ^ m ≤
                (1 - Real.exp (-(ν / 2)))⁻¹ := by
              have hgs := summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
              calc ∑ m ∈ Finset.range Mmax, (Real.exp (-(ν / 2))) ^ m
                  ≤ ∑' m : ℕ, (Real.exp (-(ν / 2))) ^ m :=
                    hgs.sum_le_tsum (Finset.range Mmax) (fun _ _ => pow_nonneg (Real.exp_pos _).le _)
                _ = (1 - Real.exp (-(ν / 2)))⁻¹ := tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1
            have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤
              (12 * (b + 5 + 4 * C') * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) *
                (1 + 2 / ν))
            calc (12 * (b + 5 + 4 * C') * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) *
                  ((1 + 2 / ν) * ∑ m ∈ Finset.range Mmax, (Real.exp (-(ν / 2))) ^ m)
                = ((12 * (b + 5 + 4 * C') * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) *
                    (1 + 2 / ν)) * ∑ m ∈ Finset.range Mmax, (Real.exp (-(ν / 2))) ^ m := by ring
              _ ≤ ((12 * (b + 5 + 4 * C') * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) *
                    (1 + 2 / ν)) * (1 - Real.exp (-(ν / 2)))⁻¹ := hmul
              _ = C_far * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D) := by
                  dsimp only [C_far]; ring
  -- Divide by `R²`
  have hR2_inv : (R : ℝ) ^ (-2 : ℝ) = ((R : ℝ) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hRpos.le, Real.rpow_natCast]
  rw [hR2_inv]
  have hdiv := mul_le_mul_of_nonneg_left htsum_ge (inv_nonneg.mpr (sq_nonneg (R : ℝ)))
  have hR2_ne : (R : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hRpos.ne'
  have h1 : ((R : ℝ) ^ 2)⁻¹ * (C_near * T ^ 2 * (R : ℝ) ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) +
      C_far * T * (R : ℝ) ^ 2 * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D)) =
      C_near * T ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) +
        C_far * T * (C_inf / qLines R v T r r' a) * Real.exp (-ν * D) := by
    field_simp [hR2_ne]
  rw [h1] at hdiv
  linarith

/-- The derivative estimate gives the following three conclusions.
1. `ContinuousOn (fun s => Real.log (qLines R s T r r' a)) (Set.Icc 0 1)`
2. `Real.log (qLines R u T r r' a) - Real.log (qLines R 0 T r r' a) ≥ u * L_deriv`
3. `(∫ x, x ∂(xLaw R u T r r' a)) ≥ R^{1/8} m_{R,u} A_R - C_near T² (2 R^{1/8} m_{R,u}) - C_far T (C_inf / q(u)) e^{-ν C' T}` -/
theorem qLines_deriv_split_thm (inp : PublishedZeroFieldInputs)
    {ν C_inf : ℝ} (hν : 0 < ν) (hC_inf : 0 < C_inf)
    (hcov : ∀ᶠ R : ℕ in atTop, ∀ (v T r r' a : ℝ) (x : Site),
      1 ≤ R → 0 ≤ v → v ≤ 1 → 2 ≤ T → 1 ≤ r → 1 ≤ r' → 2 ≤ sideDist R T r r' a x →
      |qLines R v T r r' a * siteSpinShift R v T r r' a x| ≤
        C_inf * Real.exp (-ν * sideDist R T r r' a x))
    {b C' : ℝ} (hb : 1 ≤ b) (hC' : 1 ≤ C') :
    ∃ C_near C_far : ℝ, 0 < C_near ∧ 0 < C_far ∧
      ∀ᶠ R : ℕ in atTop, ∀ (T r r' a : ℝ), 1 ≤ R → 2 ≤ T → 1 ≤ r → 1 ≤ r' →
        |a - (r' - r) / 2| ≤ b * T → |a + (r' - r) / 2| ≤ b * T →
        ContinuousOn (fun s => Real.log (qLines R s T r r' a)) (Set.Icc 0 1) ∧
        (∀ (u : ℝ), 0 < u → u ≤ 1 →
          ∀ (L_deriv : ℝ),
            (∀ v ∈ Set.Icc (0 : ℝ) u,
              -C_near * T ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R v) -
                C_far * T * (C_inf / qLines R v T r r' a) * Real.exp (-ν * (C' * T)) ≥ L_deriv) →
            Real.log (qLines R u T r r' a) - Real.log (qLines R 0 T r r' a) ≥ u * L_deriv) ∧
        (∀ (u : ℝ), 0 < u → u ≤ 1 →
          (∫ x, x ∂(xLaw R u T r r' a)) ≥ (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u * discArea R T r r' a -
            C_near * T ^ 2 * (2 * (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u) -
            C_far * T * (C_inf / qLines R u T r r' a) * Real.exp (-ν * (C' * T))) := by
  set C_near : ℝ := 2 * (2 + 2 * C') * (b + 1 + 2 * C')
  set C_far : ℝ := 12 * (b + 5 + 4 * C') * (1 + 2 / ν) / (1 - Real.exp (-(ν / 2)))
  have h1m : 0 < 1 - Real.exp (-(ν / 2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨C_near, C_far, by positivity, by positivity, ?_⟩
  filter_upwards [hcov] with R hcovR
  intro T r r' a hR hT hr hr' ha1 ha2
  refine ⟨continuousOn_log_qLines_thm inp R hR T r r' a, ?_, ?_⟩
  · -- Part 2: `log q(u) - log q(0) ≥ u * L_deriv`
    intro u hu0 hu1 L_deriv hL
    obtain ⟨hint_ginf, hlog_int⟩ := log_qLines_sub_eq_integral inp R hR T r r' a hu0
    rw [hlog_int]
    have hge : ∀ v ∈ Set.Icc (0 : ℝ) u,
        L_deriv ≤ (R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, siteSpinShift R v T r r' a x := fun v hv =>
      le_trans (hL v hv)
        (tsum_siteSpinShift_lower inp hν hC_inf hb hC' R hR hv.1 (hv.2.trans hu1) hT ha1 ha2
          (fun x hx => hcovR v T r r' a x hR hv.1 (hv.2.trans hu1) hT hr hr' hx)).2
    have hmono := intervalIntegral.integral_mono_on hu0.le intervalIntegrable_const hint_ginf hge
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  · -- Part 3: `meanX` lower bound from `integral_xLaw_eq` + `∑_{x ∈ S_R} siteSpinShift x ≥ ∑'_x siteSpinShift x`
    intro u hu0 hu1
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    set S := trapezoidSites R T r r' a
    set γ := bondsL R T r r' a
    set J := LatticeGibbs.Planar.J (betaScale R)
    have hJ := LatticeGibbs.Planar.ferro (betaScale_nonneg R)
    have hden_pos := state_disorderObs_pos R hu0.le _ (wellOriented_bondsL R T r r' a)
    -- Express `∫ x, x ∂xLaw - R^{1/8} mLat R u * discArea` as `R^{-2} * ∑ x ∈ S, siteSpinShift x`
    have hdiff_eq : (∫ x, x ∂(xLaw R u T r r' a)) - (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u * discArea R T r r' a =
        (R : ℝ) ^ (-2 : ℝ) * ∑ x ∈ S, siteSpinShift R u T r r' a x := by
      rw [integral_xLaw_eq R hu0.le T r r' a (fun x => x)]
      have hnum_lin : LatticeGibbs.state J .plus (fun _ => fieldScale R u)
          (fun σ => disorderObs R γ σ * trapMagObs R T r r' a σ) =
          (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
            LatticeGibbs.state J .plus (fun _ => fieldScale R u)
              (fun σ => disorderObs R γ σ * LatticeGibbs.coord x σ) := by
        have ht1 := LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu0.le) .plus
          ((local_disorderObs R γ).prod (local_trapMagObs R T r r' a))
        have ht2 : Tendsto (fun Λ => (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
            LatticeGibbs.boxMean J .plus (fun _ => fieldScale R u) Λ
              (fun σ => disorderObs R γ σ * LatticeGibbs.coord x σ)) atTop
            (𝓝 ((R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ S,
              LatticeGibbs.state J .plus (fun _ => fieldScale R u)
                (fun σ => disorderObs R γ σ * LatticeGibbs.coord x σ))) :=
          (tendsto_finsetSum S fun x _ =>
            LatticeGibbs.tendsto_boxMean hJ (fun _ => fieldScale_nonneg R hu0.le) .plus
              ((local_disorderObs R γ).prod (LatticeGibbs.coord_local x))).const_mul _
        refine tendsto_nhds_unique ht1 (ht2.congr fun Λ => ?_)
        unfold LatticeGibbs.boxMean
        rw [← LatticeGibbs.gibbsMean_sum, ← LatticeGibbs.gibbsMean_const_mul]
        congr 1; funext σ; unfold trapMagObs; rw [← Finset.mul_sum]; ring
      rw [hnum_lin]
      have hpow : (R : ℝ) ^ (-2 : ℝ) * (R : ℝ) ^ (1 / 8 : ℝ) = (R : ℝ) ^ (-(15 / 8 : ℝ)) := by
        rw [← Real.rpow_add hRpos]; norm_num
      have hR2_inv : (R : ℝ) ^ (-2 : ℝ) = ((R : ℝ) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hRpos.le, Real.rpow_natCast]
      unfold siteSpinShift discArea
      rw [← Finset.mul_sum, ← mul_assoc, hpow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_div, mul_sub]
      rw [mul_div_assoc]
      congr 1
      have hpow2 : (R : ℝ) ^ (-(15 / 8 : ℝ)) * ((S.card : ℝ) * mLat R u) =
          (R : ℝ) ^ (1 / 8 : ℝ) * mLat R u * ((S.card : ℝ) / (R : ℝ) ^ 2) := by
        rw [← hpow, hR2_inv]; ring
      exact hpow2.symm
    obtain ⟨hsum_ss, htsum_ge⟩ :=
      tsum_siteSpinShift_lower inp hν hC_inf hb hC' R hR hu0.le hu1 hT ha1 ha2
        (fun x hx => hcovR u T r r' a x hR hu0.le hu1 hT hr hr' hx)
    have hfin_ge : ∑' x : Site, siteSpinShift R u T r r' a x ≤ ∑ x ∈ S, siteSpinShift R u T r r' a x := by
      have h1 : ∑ x ∈ S, (-siteSpinShift R u T r r' a x) ≤ ∑' x : Site, (-siteSpinShift R u T r r' a x) :=
        hsum_ss.neg.sum_le_tsum S (fun x _ => neg_nonneg.mpr (siteSpinShift_bounds_thm R hR hu0.le T r r' a x).2)
      rw [Finset.sum_neg_distrib, tsum_neg] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfin_ge (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ (-2 : ℝ))
    linarith

end IsingWeakFieldParticles
