-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.RowDifferences

/-! The triangular weights count ordered pairs of sites in a finite row window. -/
@[expose] public section
open Filter Topology Finset TransferGap
noncomputable section
namespace LatticeGibbs.Planar
variable {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (b : Boundary)

def rowSpin (m : ℝ) (x : Site) (σ : Spins) : ℝ := coord x σ - m

theorem rowSpin_local (m : ℝ) (x : Site) : Local (rowSpin m x) :=
  (coord_local x).comp_real (fun a => a - m)

def window (m : ℝ) (L : ℕ) : Past where
  f σ := ∑ i ∈ range L, rowSpin m (0,i) σ
  loc := Local.finsum _ (fun i : ℕ => rowSpin m (0,i)) fun _ _ => rowSpin_local _ _
  dep _ _ h := sum_congr rfl fun i _ =>
    congrArg (fun a => spin a - m) (h (0,i) le_rfl)

def rowCov (β u : ℝ) (b : Boundary) (n : ℕ) (z : ℤ) := C β u b 0 (n,z)

def mag (β u : ℝ) (b : Boundary) := state (J β) b (fun _ => u) (coord 0)

include hβ hu

theorem state_coord_eq (x : Site) : state (J β) b (fun _ => u) (coord x) = mag β u b := by
  have h := state_translate (ferro hβ) hu b (J_translate β) x (coord_local 0)
  have he : (fun σ : Spins => coord 0 (fun z => σ (x+z))) = coord x := by funext σ; simp [coord]
  rwa [he] at h

private theorem centered_correlation (x y : Site) :
    state (J β) b (fun _ => u) (fun σ =>
      rowSpin (mag β u b) x σ * rowSpin (mag β u b) y σ) = C β u b x y := by
  let E := state (J β) b (fun _ => u)
  let m := mag β u b
  let e := boxMean (J β) b (fun _ => u)
  have hc := (ferro hβ).localConvergence (fun _ => hu) b
  have hs : Tendsto (fun Λ => e Λ (fun σ => coord x σ * coord y σ) - m * e Λ (coord y)
      - m * e Λ (coord x) + m * m) atTop
      (𝓝 (E (fun σ => coord x σ * coord y σ) - m * E (coord y) - m * E (coord x) + m * m)) :=
    (((hc _ ((coord_local x).prod (coord_local y))).sub
      ((hc _ (coord_local y)).const_mul m)).sub
      ((hc _ (coord_local x)).const_mul m)).add_const _
  have he (Λ : Finset Site) :
      e Λ (fun σ => rowSpin m x σ * rowSpin m y σ) =
        e Λ (fun σ => coord x σ * coord y σ) - m * e Λ (coord y) - m * e Λ (coord x) + m * m := by
    have hconst : e Λ (fun _ => m * m) = m*m := gibbsMean_const _ _ _
    have hrewrite (σ : Spins) : rowSpin m x σ * rowSpin m y σ =
        coord x σ * coord y σ - m * coord y σ - m * coord x σ + m * m := by
      unfold rowSpin; ring
    have hlin (f g : Spins → ℝ) : e Λ (fun σ => f σ - g σ) = e Λ f - e Λ g := by
      simp only [e, boxMean, gibbsMean, mul_sub, sum_sub_distrib, sub_div]
    simp only [hrewrite]
    rw [show e Λ = boxMean (J β) b (fun _ => u) Λ from rfl, boxMean_add]
    dsimp only [e] at hlin hconst
    rw [hlin, hlin, hconst, boxMean_const_mul, boxMean_const_mul]
  have ht := tendsto_nhds_unique
    (hc _ ((rowSpin_local m x).prod (rowSpin_local m y))) (hs.congr fun Λ => (he Λ).symm)
  refine ht.trans ?_
  unfold C cov
  dsimp only [E,m]
  rw [state_coord_eq hβ hu b x, state_coord_eq hβ hu b y]
  ring

private theorem state_range_sum (L : ℕ) (f : ℕ → Spins → ℝ)
    (hf : ∀ i, Local (f i)) :
    state (J β) b (fun _ => u) (fun σ => ∑ i ∈ range L, f i σ) =
    ∑ i ∈ range L, state (J β) b (fun _ => u) (f i) := by
  have hc := (ferro hβ).localConvergence (fun _ => hu) b
  have ht := tendsto_finsetSum (range L) fun i _ => hc _ (hf i)
  exact tendsto_nhds_unique (hc _ (Local.finsum _ f fun i _ => hf i))
    (ht.congr fun Λ => (gibbsMean_sum _ _ (range L) (fun i σ => f i (extend Λ σ))).symm)

theorem rowAvg_eq_lag {L : ℕ} (hL : 0 < L) (n : ℕ) :
    RowAvg (rowCov β u b) L (n+1) =
      (L : ℝ)⁻¹ * lag β u b (window (mag β u b) L) n := by
  let m := mag β u b
  let f (i j : ℕ) (σ : Spins) := rowSpin m (0,i) σ * rowSpin m (n+1,j) σ
  have hf (i j) : Local (f i j) := (rowSpin_local _ _).prod (rowSpin_local _ _)
  have hwindow : (fun σ => (window m L).f σ * (window m L).f (σ ∘ rowRef (n+1))) =
      (fun σ => ∑ i ∈ range L, ∑ j ∈ range L, f i j σ) := by
    funext σ
    simp only [window, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [f, rowSpin, coord, rowRef]
  rw [rowAvg_eq_double_sum _ hL, lag, hwindow, state_range_sum hβ hu b L
    (fun i σ => ∑ j ∈ range L, f i j σ) (fun i => Local.finsum _ _ fun j _ => hf i j)]
  apply congrArg ((L:ℝ)⁻¹ * ·)
  refine sum_congr rfl fun i _ => ?_
  rw [state_range_sum hβ hu b L (f i) (hf i)]
  refine sum_congr rfl fun j _ => ?_
  have he := (centered_correlation hβ hu b (0,i) (n+1,j)).trans (C_shift hβ hu b _ _)
  simpa [rowCov, f, m] using he.symm

end LatticeGibbs.Planar
end
