-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField

/-! # From lattice sequences to estimates in a neighborhood of a fixed displacement -/
@[expose] public section
noncomputable section
open Filter Topology
namespace IsingWeakFieldParticles

def latticePoint (R : ℕ) (x : Site) : ℝ × ℝ := (x.1 / (R:ℝ), x.2 / (R:ℝ))

lemma floor_grid (t : ℝ) :
    Tendsto (fun R : ℕ => (⌊t * R⌋:ℝ) / R) atTop (𝓝 t) := by
  have h : Tendsto (fun R : ℕ => 1 / (R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun R : ℕ => t - 1 / (R:ℝ)) atTop (𝓝 t) by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub h) (tendsto_const_nhds (x := t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hr : (0:ℝ) < R := by exact_mod_cast hR
    rw [le_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith [Int.lt_floor_add_one (t * R)]
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hr : (0:ℝ) < R := by exact_mod_cast hR
    exact (div_le_iff₀ hr).mpr (Int.floor_le _)

lemma lattice_subseq {F : ℕ → Site → ℝ} {p : ℝ × ℝ} {L : ℝ}
    (hF : ∀ x : ℕ → Site, Tendsto (fun R => latticePoint R (x R)) atTop (𝓝 p) →
      Tendsto (fun R => F R (x R)) atTop (𝓝 L))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : ℕ → Site}
    (hy : Tendsto (fun n => latticePoint (φ n) (y n)) atTop (𝓝 p)) :
    Tendsto (fun n => F (φ n) (y n)) atTop (𝓝 L) := by
  classical
  let g : ℕ → Site := fun R => (⌊p.1*R⌋,⌊p.2*R⌋)
  have hg : Tendsto (fun R => latticePoint R (g R)) atTop (𝓝 p) :=
    (floor_grid p.1).prodMk_nhds (floor_grid p.2)
  let x := Function.extend φ y g
  have hx : Tendsto (fun R => latticePoint R (x R)) atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hy ε hε
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hg ε hε
    refine ⟨max (φ N) M, fun R hR => ?_⟩
    obtain ⟨h1,h2⟩ := max_le_iff.mp hR
    by_cases hr : ∃ n, φ n = R
    · obtain ⟨n,rfl⟩ := hr
      rw [show x (φ n) = y n from hφ.injective.extend_apply y g n]
      exact hN n (hφ.le_iff_le.mp h1)
    · simpa [x,Function.extend,hr] using hM R h2
  simpa only [Function.comp_def,x,hφ.injective.extend_apply] using
    (hF x hx).comp hφ.tendsto_atTop

lemma lattice_near {F : ℕ → Site → ℝ} {p : ℝ × ℝ} {L : ℝ}
    (hF : ∀ x : ℕ → Site, Tendsto (fun R => latticePoint R (x R)) atTop (𝓝 p) →
      Tendsto (fun R => F R (x R)) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℕ in atTop, ∀ y : Site, dist (latticePoint R y) p < δ →
      |F R y - L| < ε := by
  by_contra! h
  have hb : ∀ n : ℕ, ∃ R : ℕ, n ≤ R ∧ ∃ y : Site,
      dist (latticePoint R y) p < 1 / (n+1:ℝ) ∧ ε ≤ |F R y - L| := by
    intro n
    exact frequently_atTop.mp (h (1/(n+1:ℝ)) (by positivity)) n
  choose R hn y hy her using hb
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hl : Tendsto (fun n => latticePoint (R n) (y n)) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hy i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have he := lattice_subseq hF hm (y := y ∘ φ) (hl.comp hφ.tendsto_atTop)
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  rw [Real.dist_eq] at hn'
  exact (her (φ n)).not_gt hn'

end IsingWeakFieldParticles
