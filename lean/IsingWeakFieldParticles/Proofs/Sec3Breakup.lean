-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField
public import IsingWeakFieldParticles.Proofs.Sec3Near
public import IsingWeakFieldParticles.Proofs.Sec4Spectrum
public import IsingWeakFieldParticles.Proofs.Sec3Field
public import IsingWeakFieldParticles.Proofs.Sec3Bridges
public import IsingWeakFieldParticles.Proofs.Sec3LocalGap
public import IsingWeakFieldParticles.Support.VagueCompactness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Section 3: Two Inequalities, Mass Gap, and Vague Convergence

Proves Lemma 3.1 (`brk:two`), Corollary 3.2 (`brk:close`), Lemma 3.3 (`brk:gap`),
and Lemma 3.4 (`brk:vague`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real ENNReal

namespace IsingWeakFieldParticles

/-- A vanishing mass projection forces zero field measure, and every positive
atom gives a nonzero projection of a centered field vector. -/
theorem kl_same_null_sets_thm {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 < u) :
    (∀ D : Set ℝ, MeasurableSet D → D ⊆ Set.Ioi (0 : ℝ) →
      (inp.specU u).proj D = 0 → inp.rhoU u D = 0) ∧
    (∀ s : ℝ, 0 < s → 0 < inp.rhoU u {s} →
      s ∈ massSpec (inp.specU u) ∧ (inp.specU u).proj {s} ≠ 0 ∧ inp.visible u s) := by
  have h := (inp.fields u hu).support
  refine ⟨h.1, fun s hs ha => ?_⟩
  obtain ⟨hm,hp,hf⟩ := h.2 s hs ha
  exact ⟨hm,hp,hu,hf⟩

/-- Positive-field convergence from PartFour. The neighborhood may shrink
with the desired accuracy in the zero-field limit. -/
theorem pair_pos_of_smeared {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedBreakupInputs 𝔥) (u r : ℝ) (hu : 0 < u) (hr : 0 < r)
    (L U w : ℝ) (hw : 0 < w)
    (hbnd : ∀ᶠ (R : ℕ) in atTop, ∀ x : Site, dist (latticePoint R x) (r,0) < w →
      |siteNorm x / (R : ℝ) - r| < 1 / (R : ℝ) + 1 / 100 →
      L ≤ (R : ℝ) ^ (1 / 4 : ℝ) * covLat R u (0, 0) x ∧
      (R : ℝ) ^ (1 / 4 : ℝ) * covLat R u (0, 0) x ≤ U) :
    L ≤ inp.Gu u r ∧ inp.Gu u r ≤ U := by
  have hGu_cont : ContinuousOn (inp.Gu u) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_klTransform (inp.rhoU u) (inp.rhoU_Iio_zero u hu) (inp.rhoU_zero_mass u hu)
      (fun t ht => (inp.Gu_kl u t hu ht).1)).congr fun t ht => (inp.Gu_kl u t hu ht).2
  refine pair_scaling_bound_of_smeared hGu_cont hr hw ?_
  intro f g hf_sm hg_sm hf_nn hg_nn hf_cs hg_cs hfg_dist
  have hlim := inp.smeared_cov_tendsto u f g hu hf_sm hg_sm hf_nn hg_nn hf_cs hg_cs
    ⟨r/2,half_pos hr,fun x y hfx hgy => (hfg_dist x y hfx hgy).1⟩
  have hlim_f := tendsto_riemann_sum_2d hf_sm.continuous hf_cs
  have hlim_g := tendsto_riemann_sum_2d hg_sm.continuous hg_cs
  have hlim_fg : Tendsto (fun R : ℕ =>
      ((R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) *
      ((R : ℝ) ^ (-2 : ℝ) * ∑' y : Site, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)))) atTop
      (𝓝 ((∫ x : ℝ × ℝ, f x) * (∫ y : ℝ × ℝ, g y))) := hlim_f.mul hlim_g
  -- Compact support implies finite support on `ℤ²` for each `R ≥ 1`
  obtain ⟨Mf, hMf⟩ := hf_cs.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨Mg, hMg⟩ := hg_cs.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hfin_supp : ∀ (φ : ℝ × ℝ → ℝ) (M : ℝ),
      (∀ p, φ p ≠ 0 → p ∈ Metric.closedBall (0 : ℝ × ℝ) M) →
      ∀ (R : ℕ), 1 ≤ R → ∃ F : Finset Site, ∀ x : Site, x ∉ F →
        φ ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) = 0 := by
    intro φ M hM R hR
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    let K : ℤ := ⌈max M 0 * (R : ℝ)⌉ + 1
    refine ⟨Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K, fun x hx => ?_⟩
    by_contra hne
    have hm := hM _ hne
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
      dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hm
    dsimp only at hm
    rw [abs_div, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos, div_le_iff₀ hRpos] at hm
    have hKge : max M 0 * (R : ℝ) ≤ (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Int.le_ceil (max M 0 * (R : ℝ))]
    have h1 : |(x.1 : ℝ)| ≤ (K : ℝ) := le_trans (le_trans hm.1 (mul_le_mul_of_nonneg_right (le_max_left M 0) hRpos.le)) hKge
    have h2 : |(x.2 : ℝ)| ≤ (K : ℝ) := le_trans (le_trans hm.2 (mul_le_mul_of_nonneg_right (le_max_left M 0) hRpos.le)) hKge
    apply hx
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast (abs_le.mp h1).1, by exact_mod_cast (abs_le.mp h1).2⟩,
           ⟨by exact_mod_cast (abs_le.mp h2).1, by exact_mod_cast (abs_le.mp h2).2⟩⟩
  have hsand : ∀ᶠ (R : ℕ) in atTop,
      L * (((R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) *
        ((R : ℝ) ^ (-2 : ℝ) * ∑' y : Site, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)))) ≤
      (R : ℝ) ^ (-(15 / 4 : ℝ)) *
        ∑' p : Site × Site,
          f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
            covLat R u p.1 p.2 ∧
      (R : ℝ) ^ (-(15 / 4 : ℝ)) *
        ∑' p : Site × Site,
          f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
            covLat R u p.1 p.2 ≤
      U * (((R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) *
        ((R : ℝ) ^ (-2 : ℝ) * ∑' y : Site, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hbnd] with R hR hbR
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    obtain ⟨Ff, hFf⟩ := hfin_supp f Mf (fun p hp => hMf (subset_tsupport f hp)) R hR
    obtain ⟨Fg, hFg⟩ := hfin_supp g Mg (fun p hp => hMg (subset_tsupport g hp)) R hR
    have htf : (∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) =
        ∑ x ∈ Ff, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) := tsum_eq_sum hFf
    have htg : (∑' y : Site, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ))) =
        ∑ y ∈ Fg, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)) := tsum_eq_sum hFg
    have htp : (∑' p : Site × Site,
        f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
          g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
          covLat R u p.1 p.2) =
        ∑ p ∈ Ff ×ˢ Fg,
          f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
            covLat R u p.1 p.2 := by
      refine tsum_eq_sum fun p hp => ?_
      rw [Finset.mem_product, not_and_or] at hp
      rcases hp with h1 | h2
      · simp [hFf p.1 h1]
      · simp [hFg p.2 h2]
    have hpow4 : (R : ℝ) ^ (-2 : ℝ) * (R : ℝ) ^ (-2 : ℝ) = (R : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hRpos]; norm_num
    have hpow15 : (R : ℝ) ^ (-(15 / 4 : ℝ)) = (R : ℝ) ^ (-4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hRpos]; norm_num
    have hprod_eq :
        ((R : ℝ) ^ (-2 : ℝ) * ∑' x : Site, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) *
        ((R : ℝ) ^ (-2 : ℝ) * ∑' y : Site, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ))) =
        (R : ℝ) ^ (-4 : ℝ) * ∑ p ∈ Ff ×ˢ Fg,
          f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) := by
      rw [htf, htg]
      calc ((R : ℝ) ^ (-2 : ℝ) * ∑ x ∈ Ff, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) *
            ((R : ℝ) ^ (-2 : ℝ) * ∑ y ∈ Fg, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)))
          = ((R : ℝ) ^ (-2 : ℝ) * (R : ℝ) ^ (-2 : ℝ)) *
              ((∑ x ∈ Ff, f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ))) *
                (∑ y ∈ Fg, g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)))) := by ring
        _ = (R : ℝ) ^ (-4 : ℝ) * ∑ x ∈ Ff, ∑ y ∈ Fg,
              f ((x.1 : ℝ) / (R : ℝ), (x.2 : ℝ) / (R : ℝ)) *
                g ((y.1 : ℝ) / (R : ℝ), (y.2 : ℝ) / (R : ℝ)) := by
            rw [hpow4, Finset.sum_mul_sum]
        _ = _ := by rw [← Finset.sum_product']
    rw [hprod_eq, htp, hpow15, mul_assoc]
    have hpt_bnd : ∀ p ∈ Ff ×ˢ Fg,
        L * (f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
              g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ))) ≤
        (R : ℝ) ^ (1 / 4 : ℝ) *
          (f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
            covLat R u p.1 p.2) ∧
        (R : ℝ) ^ (1 / 4 : ℝ) *
          (f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
            g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) *
            covLat R u p.1 p.2) ≤
        U * (f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
              g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ))) := by
      intro p _
      by_cases hf0 : f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) = 0
      · simp [hf0]
      · by_cases hg0 : g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) = 0
        · simp [hg0]
        · have hfg_nn : 0 ≤ f ((p.1.1 : ℝ) / (R : ℝ), (p.1.2 : ℝ) / (R : ℝ)) *
              g ((p.2.1 : ℝ) / (R : ℝ), (p.2.2 : ℝ) / (R : ℝ)) := mul_nonneg (hf_nn _) (hg_nn _)
          set d : Site := (p.2.1 - p.1.1, p.2.2 - p.1.2)
          have htr : covLat R u p.1 p.2 = covLat R u (0, 0) d := by
            rw [covLat_trans R hu.le p.1 p.2]
          have hnorm_eq : siteNorm d / (R : ℝ) =
              Real.sqrt (((p.1.1 : ℝ) / (R : ℝ) - (p.2.1 : ℝ) / (R : ℝ)) ^ 2 +
                ((p.1.2 : ℝ) / (R : ℝ) - (p.2.2 : ℝ) / (R : ℝ)) ^ 2) := by
            unfold siteNorm; dsimp [d]
            conv_lhs => rw [← Real.sqrt_sq hRpos.le]
            rw [← Real.sqrt_div (by positivity)]
            congr 1; push_cast; field_simp [hRpos.ne']; ring
          have hd_close : |siteNorm d / (R : ℝ) - r| < 1 / (R : ℝ) + 1 / 100 := by
            rw [hnorm_eq]
            have h1 := (hfg_dist _ _ hf0 hg0).2.2
            linarith [show (0 : ℝ) < 1 / (R : ℝ) by positivity]
          have hnear : dist (latticePoint R d) (r,0) < w := by
            have h := (hfg_dist _ _ hf0 hg0).2.1
            simpa only [latticePoint,d, Int.cast_sub, sub_div, Prod.mk_sub_mk] using h
          have hbd := hbR d hnear hd_close
          rw [htr]
          constructor
          · calc L * (f _ * g _) = (f _ * g _) * L := by ring
              _ ≤ (f _ * g _) * ((R : ℝ) ^ (1 / 4 : ℝ) * covLat R u (0, 0) d) :=
                  mul_le_mul_of_nonneg_left hbd.1 hfg_nn
              _ = _ := by ring
          · calc (R : ℝ) ^ (1 / 4 : ℝ) * (f _ * g _ * covLat R u (0, 0) d)
                = (f _ * g _) * ((R : ℝ) ^ (1 / 4 : ℝ) * covLat R u (0, 0) d) := by ring
              _ ≤ (f _ * g _) * U := mul_le_mul_of_nonneg_left hbd.2 hfg_nn
              _ = _ := by ring
    constructor
    · have hsum := Finset.sum_le_sum fun p hp => (hpt_bnd p hp).1
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hRpos.le (-4 : ℝ))
      linarith
    · have hsum := Finset.sum_le_sum fun p hp => (hpt_bnd p hp).2
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hRpos.le (-4 : ℝ))
      linarith
  have h1 := le_of_tendsto_of_tendsto (hlim_fg.const_mul L) hlim (hsand.mono fun _ h => h.1)
  have h2 := le_of_tendsto_of_tendsto hlim (hlim_fg.const_mul U) (hsand.mono fun _ h => h.2)
  exact ⟨by linarith, by linarith⟩

/-- The zero-field bound follows locally uniformly from the lattice
squeeze in Section 2. Only the positive-field smeared limit is an input. -/
theorem pair_scaling_bound_thm {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedBreakupInputs 𝔥) (u r : ℝ) (hu : 0 < u) (hr : 0 < r)
    (L U : ℝ)
    (hbnd : ∀ᶠ (R : ℕ) in atTop, ∀ x : Site,
      |siteNorm x / (R : ℝ) - r| < 1 / (R : ℝ) + 1 / 100 →
      L ≤ (R : ℝ) ^ (1 / 4 : ℝ) * (covLat R 0 (0, 0) x - covLat R u (0, 0) x) ∧
      (R : ℝ) ^ (1 / 4 : ℝ) * (covLat R 0 (0, 0) x - covLat R u (0, 0) x) ≤ U) :
    L ≤ inp.G0Radial r - inp.Gu u r ∧ inp.G0Radial r - inp.Gu u r ≤ U := by
  have hzero : ∀ x : ℕ → Site, Tendsto (fun R => latticePoint R (x R)) atTop (𝓝 (r,0)) →
      Tendsto (fun R : ℕ => (R:ℝ)^(1/4:ℝ) * cov0Lat R (x R)) atTop (𝓝 (inp.G0Radial r)) := by
    intro x hx
    have h := cim_scaling_limit_thm inp.toPublishedZeroFieldInputs (r,0)
      (by simp [hr.ne']) x hx.fst_nhds hx.snd_nhds
    simpa [Real.sqrt_sq hr.le] using h
  have hε' : ∀ ε : ℝ, 0 < ε →
      inp.G0Radial r - ε - U ≤ inp.Gu u r ∧ inp.Gu u r ≤ inp.G0Radial r + ε - L := by
    intro ε hε
    obtain ⟨δ,hδ,hlim⟩ := lattice_near (F := fun R y => (R:ℝ)^(1/4:ℝ) * cov0Lat R y) hzero hε
    refine pair_pos_of_smeared inp u r hu hr _ _ δ hδ ?_
    filter_upwards [hbnd,hlim] with R hb hl y hyd hy
    have hz := abs_lt.mp (hl y hyd)
    have he := hb y hy
    rw [covLat_zero, mul_sub] at he
    constructor <;> linarith
  constructor <;> apply le_of_forall_pos_le_add <;> intro ε hε <;> linarith [hε' ε hε]

/-- **Lemma 3.1 (`brk:two`):** Unconditional proof from `FoundationA.State`: for all `R ≥ 1`,
`u ≥ 0`, and sites `x, y : Site`,
`0 ≤ Cov_{R,0}(σ_x, σ_y) - Cov_{R,u}(σ_x, σ_y) ≤ m_{R,u}^2 - m_{R,0}^2`. -/
theorem lem_3_1 (R : ℕ) (_hR : 1 ≤ R) (x y : Site) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ covLat R 0 x y - covLat R u x y ∧
    covLat R 0 x y - covLat R u x y ≤ mLat R u ^ 2 - mLat R 0 ^ 2 := by
  have h1 := ghs_cov_antitone_thm R x y hu
  have h2 := griffiths_twoPt_mono_thm R x y hu
  exact ⟨by linarith, by linarith⟩

/-- **Corollary 3.2 (`brk:close`):** For all `u > 0` and `r > 0`,
`0 ≤ G_0(r) - G_u(r) ≤ M_u^2 - M_0^2`, and `sup_{r > 0} |G_u(r) - G_0(r)| → 0` as `u → 0⁺`. -/
theorem cor_3_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) :
    (∀ u r : ℝ, 0 < u → 0 < r →
      0 ≤ inp.G0Radial r - inp.Gu u r ∧
      inp.G0Radial r - inp.Gu u r ≤ inp.Mu u ^ 2 - M0 ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ∀ r : ℝ, 0 < r →
      |inp.Gu u r - inp.G0Radial r| < ε) := by
  have hbound : ∀ u r : ℝ, 0 < u → 0 < r →
      0 ≤ inp.G0Radial r - inp.Gu u r ∧
      inp.G0Radial r - inp.Gu u r ≤ inp.Mu u ^ 2 - M0 ^ 2 := by
    intro u r hu hr
    have hlim_u : Tendsto (fun R : ℕ => ((R : ℝ) ^ (1 / 8 : ℝ) * mLat R u) ^ 2)
        atTop (𝓝 (inp.Mu u ^ 2)) :=
      (inp.mag_scaling_limit u hu).pow 2
    have hlim_0 : Tendsto (fun R : ℕ => ((R : ℝ) ^ (1 / 8 : ℝ) * mLat R 0) ^ 2)
        atTop (𝓝 (M0 ^ 2)) := by
      have h0 := (prop_2_1 inp.toPublishedZeroFieldInputs).1.pow 2
      exact h0.congr (fun R => by rw [mLat_zero R])
    have hlim_diff : Tendsto (fun R : ℕ =>
        (R : ℝ) ^ (1 / 4 : ℝ) * (mLat R u ^ 2 - mLat R 0 ^ 2))
        atTop (𝓝 (inp.Mu u ^ 2 - M0 ^ 2)) := by
      have hsub := hlim_u.sub hlim_0
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
      have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow : ((R : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (R : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
        norm_num
      calc ((R : ℝ) ^ (1 / 8 : ℝ) * mLat R u) ^ 2 -
            ((R : ℝ) ^ (1 / 8 : ℝ) * mLat R 0) ^ 2
          = ((R : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * (mLat R u ^ 2 - mLat R 0 ^ 2) := by ring
        _ = (R : ℝ) ^ (1 / 4 : ℝ) * (mLat R u ^ 2 - mLat R 0 ^ 2) := by rw [hpow]
    have hle : ∀ δ : ℝ, 0 < δ →
        0 ≤ inp.G0Radial r - inp.Gu u r ∧
        inp.G0Radial r - inp.Gu u r ≤ inp.Mu u ^ 2 - M0 ^ 2 + δ := by
      intro δ hδ
      apply pair_scaling_bound_thm inp u r hu hr 0 (inp.Mu u ^ 2 - M0 ^ 2 + δ)
      have hev := hlim_diff.eventually (Iio_mem_nhds (by linarith : inp.Mu u ^ 2 - M0 ^ 2 < inp.Mu u ^ 2 - M0 ^ 2 + δ))
      filter_upwards [eventually_ge_atTop (1 : ℕ), hev] with R hR hlt x _
      have hRpos : (0 : ℝ) ≤ (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg R) _
      have hl := lem_3_1 R hR (0, 0) x hu.le
      constructor
      · exact mul_nonneg hRpos hl.1
      · exact le_trans (mul_le_mul_of_nonneg_left hl.2 hRpos) (le_of_lt hlt)
    refine ⟨(hle 1 one_pos).1, le_of_forall_pos_le_add fun δ hδ => (hle δ hδ).2⟩
  refine ⟨hbound, ?_⟩
  intro ε hε
  have hJ := prop_2_2 inp le_rfl
  set χ : ℝ := ∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
  have hχ_nonneg : 0 ≤ χ := by
    have h1 := prop_2_2 inp (u := 1) zero_le_one
    linarith [h1.2.1, h1.2.2]
  have hM0_nonneg : 0 ≤ M0 := Real.rpow_nonneg (by positivity) _
  set δu : ℝ := min 1 (ε / (2 * (2 * M0 * χ + χ ^ 2 + 1)))
  have hδu_pos : 0 < δu := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδu_pos] with u ⟨hu0, hu_lt⟩ r hr
  have hdiff := hbound u r hu0 hr
  have hjump := prop_2_2 inp hu0.le
  have hMu_sub : inp.Mu u - M0 ≤ u * χ := hjump.2.2
  have hMu_nonneg : 0 ≤ inp.Mu u - M0 := hjump.2.1
  have hu_le1 : u ≤ 1 := le_trans hu_lt.le (min_le_left _ _)
  have hsq : inp.Mu u ^ 2 - M0 ^ 2 ≤ u * (2 * M0 * χ + χ ^ 2) := by
    have hfac : inp.Mu u ^ 2 - M0 ^ 2 = (inp.Mu u - M0) * (2 * M0 + (inp.Mu u - M0)) := by ring
    rw [hfac]
    have h2 : 2 * M0 + (inp.Mu u - M0) ≤ 2 * M0 + χ := by nlinarith
    have h3 : (inp.Mu u - M0) * (2 * M0 + (inp.Mu u - M0)) ≤ (u * χ) * (2 * M0 + χ) :=
      mul_le_mul hMu_sub h2 (by linarith) (mul_nonneg hu0.le hχ_nonneg)
    linarith
  have hlt_eps : u * (2 * M0 * χ + χ ^ 2) < ε := by
    have hdenom : 0 < 2 * M0 * χ + χ ^ 2 + 1 := by positivity
    have hu_lt2 : u < ε / (2 * (2 * M0 * χ + χ ^ 2 + 1)) := lt_of_lt_of_le hu_lt (min_le_right _ _)
    have hmul : u * (2 * M0 * χ + χ ^ 2 + 1) < ε / 2 := by
      have := (lt_div_iff₀ (by linarith : 0 < 2 * (2 * M0 * χ + χ ^ 2 + 1))).mp hu_lt2
      linarith
    nlinarith
  rw [abs_sub_comm, abs_of_nonneg hdiff.1]
  linarith [hdiff.2]

/-- General exponential-decay-to-mass-gap lemma (reused for `α = μ` in Lemma 3.3 and `α = μ + δ`
in Theorem 1.1(i)): if `G_u(r) ≤ C e^{-α r}` for all `r ≥ 1`, then `E_u([0, α)) = 0`. -/
theorem spectral_gap_of_exp_decay {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥]
    [CompleteSpace 𝔥] (inp : PublishedBreakupInputs 𝔥) {u α : ℝ} (hu : 0 < u) (hα : 0 < α)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → inp.Gu u r ≤ C * Real.exp (-α * r)) :
    (inp.specU u).proj (Set.Iio α) = 0 :=
  LocalGap.projected_gap (inp.reconstruction u hu) betaScale_nonneg hu.le hα
    (fun r hr => ⟨inp.rhoU u, (inp.Gu_kl u r hu hr).2⟩) hdecay

/-- The lower bound on the energy spectrum for each reconstruction. -/
theorem energy_3_3 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 < u)
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (d : LocalGap.Reconstruction K betaScale u (inp.Gu u) (inp.specU u)) :
    d.E (Set.Iio mu) = 0 := by
  obtain ⟨_, _, C, _, hC, _, _, _, hG0⟩ := prop_2_1 inp.toPublishedZeroFieldInputs
  apply d.energy_gap betaScale_nonneg hu.le (by unfold mu kappa; norm_num) hC.le
  intro r hr
  have hr0 : 0 < r := by linarith
  refine ⟨?_, by linarith [((cor_3_2 inp).1 u r hu hr0).1,hG0 r hr]⟩
  rw [(inp.Gu_kl u r hu hr0).2]
  exact Disordered.kl_positive _ _

/-- **Lemma 3.3 (`brk:gap`):** For every `u > 0`, the spectrum of `M` on `ℋ ⊖ ℂΩ` is contained
in `[μ, ∞)` (i.e. `E_u([0, μ)) = 0` and `massSpec E_u ⊆ [μ, ∞)`). -/
theorem lem_3_3 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 < u) :
    (inp.specU u).proj (Set.Iio mu) = 0 ∧ massSpec (inp.specU u) ⊆ Set.Ici mu := by
  obtain ⟨_, _, C, c, hC, _, _, _, hG0⟩ := prop_2_1 inp.toPublishedZeroFieldInputs
  have hclose := (cor_3_2 inp).1
  have hproj : (inp.specU u).proj (Set.Iio mu) = 0 := by
    apply spectral_gap_of_exp_decay inp hu (by unfold mu kappa; norm_num)
    refine ⟨C, hC.le, fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    have hle := (hclose u r hu hr0).1
    linarith [hG0 r hr]
  refine ⟨hproj, ?_⟩
  intro s hs
  by_contra hlt
  have hs_lt : s < mu := not_le.mp hlt
  have hε : 0 < (mu - s) / 2 := by linarith
  have hsub : Set.Ioo (s - (mu - s) / 2) (s + (mu - s) / 2) ⊆ Set.Iio mu := fun x hx => by
    simp only [Set.mem_Iio, Set.mem_Ioo] at hx ⊢; linarith
  have hinter : Set.Ioo (s - (mu - s) / 2) (s + (mu - s) / 2) ∩ Set.Iio mu =
      Set.Ioo (s - (mu - s) / 2) (s + (mu - s) / 2) :=
    Set.inter_eq_left.mpr hsub
  have hzero : (inp.specU u).proj (Set.Ioo (s - (mu - s) / 2) (s + (mu - s) / 2)) = 0 := by
    rw [← hinter, (inp.specU u).proj_inter _ _ measurableSet_Ioo measurableSet_Iio, hproj]
    simp
  exact hs ((mu - s) / 2) hε hzero

/-- Helper: `inp.rhoU u` vanishes on `(-∞, μ)` for every `u > 0`. -/
theorem rhoU_Iio_mu {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 < u) :
    inp.rhoU u (Set.Iio mu) = 0 := by
  have hproj_iio : (inp.specU u).proj (Set.Iio mu) = 0 := (lem_3_3 inp hu).1
  have hproj_ioo : (inp.specU u).proj (Set.Ioo (0 : ℝ) mu) = 0 := by
    have hinter : Set.Ioo (0 : ℝ) mu ∩ Set.Iio mu = Set.Ioo (0 : ℝ) mu :=
      Set.inter_eq_left.mpr fun _ hx => hx.2
    rw [← hinter, (inp.specU u).proj_inter _ _ measurableSet_Ioo measurableSet_Iio, hproj_iio]
    simp
  have hrho_ioo : inp.rhoU u (Set.Ioo (0 : ℝ) mu) = 0 :=
    (kl_same_null_sets_thm inp hu).1 (Set.Ioo (0 : ℝ) mu) measurableSet_Ioo (fun _ hx => hx.1) hproj_ioo
  have hsplit : Set.Iio mu = (Set.Iio (0 : ℝ) ∪ {(0 : ℝ)}) ∪ Set.Ioo (0 : ℝ) mu := by
    ext s; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
    constructor
    · intro hs
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hgt, hs⟩
    · rintro ((hlt | rfl) | ⟨_, hs⟩)
      · exact lt_trans hlt (by unfold mu kappa; norm_num)
      · unfold mu kappa; norm_num
      · exact hs
  rw [hsplit]
  exact measure_union_null
    (measure_union_null (inp.rhoU_Iio_zero u hu) (inp.rhoU_zero_mass u hu)) hrho_ioo

/-- Helper: `ρ (Iio mu) = 0` gives `∀ᵐ s ∂ρ, mu ≤ s`. -/
theorem ae_ge_mu_of_Iio_zero {ρ : Measure ℝ} (h : ρ (Set.Iio mu) = 0) :
    ∀ᵐ s ∂ρ, mu ≤ s := by
  rw [ae_iff]
  have hset : {s : ℝ | ¬ mu ≤ s} = Set.Iio mu := by ext s; simp [not_le]
  rw [hset]
  exact h

/-- Helper: `Set.indicator (Set.Ioi 0) besselK0` is Borel measurable on `ℝ`. -/
theorem measurable_indicator_besselK0 :
    Measurable (Set.indicator (Set.Ioi (0 : ℝ)) besselK0) := by
  refine measurable_of_isOpen fun U hU => ?_
  have hopen_pos : IsOpen (Set.Ioi (0 : ℝ) ∩ besselK0 ⁻¹' U) := by
    have hcont : ContinuousOn besselK0 (Set.Ioi 0) := besselK0_continuousOn
    rw [continuousOn_iff] at hcont
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hx_pos, hxU⟩
    obtain ⟨V, hV_open, hxV, hVU⟩ := hcont x hx_pos U hU hxU
    refine ⟨V ∩ Set.Ioi 0, ?_, hV_open.inter isOpen_Ioi, ⟨hxV, hx_pos⟩⟩
    intro y ⟨hyV, hy_pos⟩
    exact ⟨hy_pos, hVU ⟨hyV, hy_pos⟩⟩
  by_cases h0 : (0 : ℝ) ∈ U
  · have heq : (Set.indicator (Set.Ioi (0 : ℝ)) besselK0) ⁻¹' U =
        (Set.Ioi (0 : ℝ) ∩ besselK0 ⁻¹' U) ∪ (Set.Ioi (0 : ℝ))ᶜ := by
      ext x
      by_cases hx : 0 < x
      · simp [hx]
      · simp [hx, h0, not_lt.mp hx]
    rw [heq]
    exact hopen_pos.measurableSet.union measurableSet_Ioi.compl
  · have heq : (Set.indicator (Set.Ioi (0 : ℝ)) besselK0) ⁻¹' U =
        Set.Ioi (0 : ℝ) ∩ besselK0 ⁻¹' U := by
      ext x
      by_cases hx : 0 < x
      · simp [hx]
      · simp [hx, h0]
    rw [heq]
    exact hopen_pos.measurableSet

/-- Helper: a measure `ρ` supported on `[mu, ∞)` for which `s ↦ besselK0 (s * r₀)` is integrable
for some `r₀ > 0` assigns finite measure to every `(-∞, R]` and is therefore `SigmaFinite`. -/
theorem measure_Iic_lt_top_of_besselK0_integrable {ρ : Measure ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsupp : ρ (Set.Iio mu) = 0)
    (hint : Integrable (fun s : ℝ => (1 / (2 * Real.pi)) * besselK0 (s * r₀)) ρ) (R : ℝ) :
    ρ (Set.Iic R) < ⊤ := by
  by_cases hR : R < mu
  · have hsub : Set.Iic R ⊆ Set.Iio mu := fun x hx => lt_of_le_of_lt hx hR
    have h0 : ρ (Set.Iic R) = 0 := measure_mono_null hsub hsupp
    rw [h0]; exact ENNReal.zero_lt_top
  · have hR' : mu ≤ R := not_lt.mp hR
    have hsub : Set.Iic R ⊆ Set.Iio mu ∪ Set.Icc mu R := fun x hx => by
      rcases lt_or_ge x mu with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨hge, hx⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [hsupp, zero_add]
    have hRpos : 0 < R * r₀ := mul_pos (lt_of_lt_of_le (by unfold mu kappa; norm_num) hR') hr₀
    set c : ℝ := (1 / (2 * Real.pi)) * besselK0 (R * r₀)
    have hc_pos : 0 < c := mul_pos (by positivity) (besselK0_pos hRpos)
    have hle : ENNReal.ofReal c * ρ (Set.Icc mu R) ≤
        ∫⁻ s, ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (s * r₀)) ∂ρ := by
      calc ENNReal.ofReal c * ρ (Set.Icc mu R)
          = ∫⁻ _ in Set.Icc mu R, ENNReal.ofReal c ∂ρ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ s in Set.Icc mu R, ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (s * r₀)) ∂ρ := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_)
            apply ENNReal.ofReal_le_ofReal
            have hs_pos : 0 < s * r₀ :=
              mul_pos (lt_of_lt_of_le (by unfold mu kappa; norm_num) hs.1) hr₀
            exact mul_le_mul_of_nonneg_left
              (besselK0_anti hs_pos (mul_le_mul_of_nonneg_right hs.2 hr₀.le)) (by positivity)
        _ ≤ ∫⁻ s, ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (s * r₀)) ∂ρ :=
            setLIntegral_le_lintegral _ _
    have hfin : (∫⁻ s, ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (s * r₀)) ∂ρ) < ⊤ := by
      have hnn : 0 ≤ᵐ[ρ] fun s => (1 / (2 * Real.pi)) * besselK0 (s * r₀) := by
        filter_upwards [ae_ge_mu_of_Iio_zero hsupp] with s hs
        have hs_pos : 0 < s * r₀ := mul_pos (lt_of_lt_of_le (by unfold mu kappa; norm_num) hs) hr₀
        exact mul_nonneg (by positivity) (besselK0_pos hs_pos).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ENNReal.ofReal_lt_top
    have hmul_lt2 : ENNReal.ofReal c * ρ (Set.Icc mu R) < ⊤ := lt_of_le_of_lt hle hfin
    by_contra htop
    have heq : ρ (Set.Icc mu R) = ⊤ := top_unique (not_lt.mp htop)
    rw [heq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul_lt2
    exact lt_irrefl ⊤ hmul_lt2

/-- Helper: `SigmaFinite` from finite measure on every `(-∞, R]`. -/
theorem sigmaFinite_of_measure_Iic_lt_top {ρ : Measure ℝ} (h : ∀ R : ℝ, ρ (Set.Iic R) < ⊤) :
    SigmaFinite ρ := by
  refine ⟨⟨⟨fun n => Set.Iic (n : ℝ), fun _ => trivial, fun n => h n, ?_⟩⟩⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
  exact exists_nat_ge x

/-- Helper: Line integral of a Källén–Lehmann transform equals `lineLaplace ρ t`.
Holds for any `t ≥ t₀ > 0` once `G r = klTransform ρ r` and `G r ≤ C e^{-μ r}` for `r ≥ t₀`. -/
theorem lineLaplace_eq_integral_klTransform {ρ : Measure ℝ} {G : ℝ → ℝ} {t₀ C : ℝ}
    (ht₀ : 0 < t₀) (hC : 0 ≤ C) (hsupp : ρ (Set.Iio mu) = 0)
    (hkl : ∀ r : ℝ, t₀ ≤ r →
      Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ ∧ G r = klTransform ρ r)
    (hG_bound : ∀ r : ℝ, t₀ ≤ r → G r ≤ C * Real.exp (-mu * r))
    {t : ℝ} (ht : t₀ ≤ t) :
    Integrable (fun y : ℝ => G (Real.sqrt (t ^ 2 + y ^ 2))) ∧
    Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ ∧
    lineLaplace ρ t = ∫ y : ℝ, G (Real.sqrt (t ^ 2 + y ^ 2)) := by
  have : SigmaFinite ρ := sigmaFinite_of_measure_Iic_lt_top
    (measure_Iic_lt_top_of_besselK0_integrable ht₀ hsupp (hkl t₀ le_rfl).1)
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hsqrt_ge_t : ∀ y : ℝ, t ≤ Real.sqrt (t ^ 2 + y ^ 2) := fun y => by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
      _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_ge_abs : ∀ y : ℝ, |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) := fun y => by
    calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
      _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hG_nonneg : ∀ r : ℝ, t₀ ≤ r → 0 ≤ G r := by
    intro r hr
    rw [(hkl r hr).2]
    unfold klTransform
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
    have hs_pos : 0 < s * r :=
      mul_pos (lt_of_lt_of_le (by unfold mu kappa; norm_num) hs) (lt_of_lt_of_le ht₀ hr)
    exact mul_nonneg (by positivity) (besselK0_pos hs_pos).le
  -- Define nonnegative measurable kernel K(y, s)
  let K : ℝ → ℝ → ℝ≥0∞ := fun y s =>
    ENNReal.ofReal ((1 / (2 * Real.pi)) *
      Set.indicator (Set.Ioi (0 : ℝ)) besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)))
  have hK_meas : Measurable (Function.uncurry K) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    exact measurable_indicator_besselK0.comp
      (measurable_snd.mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.add (measurable_fst.pow_const 2))))
  have hG_lint : ∀ y : ℝ, ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2))) = ∫⁻ s, K y s ∂ρ := by
    intro y
    have hr : t₀ ≤ Real.sqrt (t ^ 2 + y ^ 2) := le_trans ht (hsqrt_ge_t y)
    have hr_pos : 0 < Real.sqrt (t ^ 2 + y ^ 2) := lt_of_lt_of_le ht₀ hr
    rw [(hkl _ hr).2]
    unfold klTransform
    have hnn : 0 ≤ᵐ[ρ] fun s => (1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2)) := by
      filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
      exact mul_nonneg (by positivity)
        (besselK0_pos (mul_pos (lt_of_lt_of_le (by unfold mu kappa; norm_num) hs) hr_pos)).le
    rw [ofReal_integral_eq_lintegral_ofReal (hkl _ hr).1 hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
    have hpos : 0 < s * Real.sqrt (t ^ 2 + y ^ 2) :=
      mul_pos (lt_of_lt_of_le (by unfold mu kappa; norm_num) hs) hr_pos
    simp only [K, Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
  -- G(√(t² + y²)) is measurable via Tonelli
  have hG_aem : AEMeasurable (fun y : ℝ => ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2)))) volume := by
    have heq : (fun y : ℝ => ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2)))) =
        fun y : ℝ => ∫⁻ s, K y s ∂ρ := funext hG_lint
    rw [heq]
    exact hK_meas.lintegral_prod_right'.aemeasurable
  -- Integrability of y ↦ C * exp (-mu * |y|)
  have hdom_int : Integrable (fun y : ℝ => C * Real.exp (-mu * |y|)) volume := by
    have hpos_int : IntegrableOn (fun y : ℝ => Real.exp (-mu * y)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by unfold mu kappa; norm_num) 0
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hneg_int : IntegrableOn (fun y : ℝ => Real.exp (-mu * (-y))) (Set.Iic 0) := by
      have h1 : IntegrableOn (fun y : ℝ => Real.exp (-mu * (-y))) (Set.Iio 0) := by
        have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
          (s := Set.Ioi (0 : ℝ)) (f := fun y => Real.exp (-mu * y))).mpr hpos_int
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
        simpa [hpre, Function.comp_def] using hcomp
      exact h1.congr_set_ae Iio_ae_eq_Iic.symm
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (-mu * |y|)) (Set.Ioi 0) :=
      hpos_int.congr_fun (fun y hy => by rw [abs_of_pos (Set.mem_Ioi.mp hy)]) measurableSet_Ioi
    have h2 : IntegrableOn (fun y : ℝ => Real.exp (-mu * |y|)) (Set.Iic 0) :=
      hneg_int.congr_fun (fun y hy => by rw [abs_of_nonpos (Set.mem_Iic.mp hy)]) measurableSet_Iic
    have huniv : IntegrableOn (fun y : ℝ => Real.exp (-mu * |y|)) Set.univ := by
      rw [← Set.Iic_union_Ioi]
      exact h2.union h1
    exact (integrableOn_univ.mp huniv).const_mul C
  have hG_meas : AEStronglyMeasurable (fun y : ℝ => G (Real.sqrt (t ^ 2 + y ^ 2))) volume := by
    have h1 : (fun y : ℝ => G (Real.sqrt (t ^ 2 + y ^ 2))) =
        fun y : ℝ => (ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2)))).toReal := by
      ext y; exact (ENNReal.toReal_ofReal (hG_nonneg _ (le_trans ht (hsqrt_ge_t y)))).symm
    rw [h1]
    exact hG_aem.ennreal_toReal.aestronglyMeasurable
  have hG_int : Integrable (fun y : ℝ => G (Real.sqrt (t ^ 2 + y ^ 2))) volume := by
    refine hdom_int.mono' hG_meas (Filter.Eventually.of_forall fun y => ?_)
    have hr := le_trans ht (hsqrt_ge_t y)
    rw [Real.norm_of_nonneg (hG_nonneg _ hr)]
    calc G (Real.sqrt (t ^ 2 + y ^ 2))
        ≤ C * Real.exp (-mu * Real.sqrt (t ^ 2 + y ^ 2)) := hG_bound _ hr
      _ ≤ C * Real.exp (-mu * |y|) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply Real.exp_le_exp.mpr
          have hmu_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
          nlinarith [hsqrt_ge_abs y]
  -- Swap integrals via Tonelli
  have hswap : (∫⁻ y : ℝ, ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2)))) =
      ∫⁻ s, ENNReal.ofReal (Real.exp (-t * s) / (2 * s)) ∂ρ := by
    calc (∫⁻ y : ℝ, ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2))))
        = ∫⁻ y : ℝ, ∫⁻ s, K y s ∂ρ := lintegral_congr hG_lint
      _ = ∫⁻ s, ∫⁻ y : ℝ, K y s ∂volume ∂ρ := lintegral_lintegral_swap hK_meas.aemeasurable
      _ = ∫⁻ s, ENNReal.ofReal (Real.exp (-t * s) / (2 * s)) ∂ρ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
          have hs_pos : 0 < s := lt_of_lt_of_le (by unfold mu kappa; norm_num) hs
          have h_inner_eq : (fun y : ℝ => K y s) =
              fun y : ℝ => ENNReal.ofReal ((1 / (2 * Real.pi)) * besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) := by
            ext y
            have hpos : 0 < s * Real.sqrt (t ^ 2 + y ^ 2) :=
              mul_pos hs_pos (lt_of_lt_of_le ht_pos (hsqrt_ge_t y))
            simp only [K, Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
          rw [h_inner_eq]
          have hint_y : Integrable (fun y : ℝ => besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) volume := by
            have hcont_y : Continuous (fun y : ℝ => besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))) :=
              besselK0_continuousOn.comp_continuous
                (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))))
                fun y => Set.mem_Ioi.mpr (mul_pos hs_pos (lt_of_lt_of_le ht_pos (hsqrt_ge_t y)))
            have hdom_y : Integrable (fun y : ℝ => Real.sqrt (Real.pi / (s * t)) * Real.exp (-s * |y|)) volume := by
              have hpos_int : IntegrableOn (fun y : ℝ => Real.exp (-s * y)) (Set.Ioi 0) :=
                integrableOn_exp_mul_Ioi (by linarith) 0
              have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
              have hneg_int : IntegrableOn (fun y : ℝ => Real.exp (-s * (-y))) (Set.Iic 0) := by
                have h1 : IntegrableOn (fun y : ℝ => Real.exp (-s * (-y))) (Set.Iio 0) := by
                  have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
                    (s := Set.Ioi (0 : ℝ)) (f := fun y => Real.exp (-s * y))).mpr hpos_int
                  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
                  simpa [hpre, Function.comp_def] using hcomp
                exact h1.congr_set_ae Iio_ae_eq_Iic.symm
              have h1 : IntegrableOn (fun y : ℝ => Real.exp (-s * |y|)) (Set.Ioi 0) :=
                hpos_int.congr_fun (fun y hy => by rw [abs_of_pos (Set.mem_Ioi.mp hy)]) measurableSet_Ioi
              have h2 : IntegrableOn (fun y : ℝ => Real.exp (-s * |y|)) (Set.Iic 0) :=
                hneg_int.congr_fun (fun y hy => by rw [abs_of_nonpos (Set.mem_Iic.mp hy)]) measurableSet_Iic
              have huniv : IntegrableOn (fun y : ℝ => Real.exp (-s * |y|)) Set.univ := by
                rw [← Set.Iic_union_Ioi]; exact h2.union h1
              exact (integrableOn_univ.mp huniv).const_mul _
            refine hdom_y.mono' hcont_y.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
            have hw : 0 < s * Real.sqrt (t ^ 2 + y ^ 2) :=
              mul_pos hs_pos (lt_of_lt_of_le ht_pos (hsqrt_ge_t y))
            rw [Real.norm_of_nonneg (besselK0_pos hw).le]
            calc besselK0 (s * Real.sqrt (t ^ 2 + y ^ 2))
                ≤ Real.sqrt (Real.pi / (s * Real.sqrt (t ^ 2 + y ^ 2))) *
                    Real.exp (-(s * Real.sqrt (t ^ 2 + y ^ 2))) := besselK0_le_sqrt_exp hw
              _ ≤ Real.sqrt (Real.pi / (s * t)) * Real.exp (-s * |y|) := by
                  apply mul_le_mul
                  · apply Real.sqrt_le_sqrt
                    exact div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hs_pos ht_pos)
                      (mul_le_mul_of_nonneg_left (hsqrt_ge_t y) hs_pos.le)
                  · apply Real.exp_le_exp.mpr; nlinarith [hsqrt_ge_abs y]
                  · exact (Real.exp_pos _).le
                  · exact Real.sqrt_nonneg _
          have hint_scaled := hint_y.const_mul (1 / (2 * Real.pi))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled
            (Filter.Eventually.of_forall fun y =>
              mul_nonneg (by positivity) (besselK0_pos (mul_pos hs_pos (lt_of_lt_of_le ht_pos (hsqrt_ge_t y)))).le)]
          rw [integral_const_mul, besselK0_line_integral hs_pos ht_pos]
          congr 1
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi, hs_pos.ne']
  -- Deduce Integrable and Bochner integral equality
  have hfin_lhs : (∫⁻ y : ℝ, ENNReal.ofReal (G (Real.sqrt (t ^ 2 + y ^ 2)))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int
      (Filter.Eventually.of_forall fun y => hG_nonneg _ (le_trans ht (hsqrt_ge_t y)))]
    exact ENNReal.ofReal_lt_top
  have hfin_rhs : (∫⁻ s, ENNReal.ofReal (Real.exp (-t * s) / (2 * s)) ∂ρ) < ⊤ := by
    rw [← hswap]; exact hfin_lhs
  have hlap_int : Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ := by
    refine ⟨(by fun_prop : Measurable fun s : ℝ => Real.exp (-t * s) / (2 * s)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ s, ‖Real.exp (-t * s) / (2 * s)‖ₑ ∂ρ) =
        ∫⁻ s, ENNReal.ofReal (Real.exp (-t * s) / (2 * s)) ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (by unfold mu kappa; norm_num) hs
      have hnn : 0 ≤ Real.exp (-t * s) / (2 * s) := div_nonneg (Real.exp_pos _).le (by linarith)
      rw [Real.eNorm_eq_ofReal hnn]
    rw [heq]; exact hfin_rhs
  have heq_int : lineLaplace ρ t = ∫ y : ℝ, G (Real.sqrt (t ^ 2 + y ^ 2)) := by
    unfold lineLaplace
    have h1 := ofReal_integral_eq_lintegral_ofReal hG_int
      (Filter.Eventually.of_forall fun y => hG_nonneg _ (le_trans ht (hsqrt_ge_t y)))
    have h2 := ofReal_integral_eq_lintegral_ofReal hlap_int (by
      filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (by unfold mu kappa; norm_num) hs
      exact div_nonneg (Real.exp_pos _).le (by linarith))
    have hnn1 : 0 ≤ ∫ y : ℝ, G (Real.sqrt (t ^ 2 + y ^ 2)) :=
      integral_nonneg fun y => hG_nonneg _ (le_trans ht (hsqrt_ge_t y))
    have hnn2 : 0 ≤ ∫ s, Real.exp (-t * s) / (2 * s) ∂ρ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hsupp)] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (by unfold mu kappa; norm_num) hs
      exact div_nonneg (Real.exp_pos _).le (by linarith)
    have hof : ENNReal.ofReal (∫ s, Real.exp (-t * s) / (2 * s) ∂ρ) =
        ENNReal.ofReal (∫ y : ℝ, G (Real.sqrt (t ^ 2 + y ^ 2))) := by
      rw [h2, h1, hswap]
    exact (ENNReal.ofReal_eq_ofReal_iff hnn2 hnn1).mp hof
  exact ⟨hG_int, hlap_int, heq_int⟩

/-- **Lemma 3.4 (`brk:vague`):** As `u → 0⁺`, the Källén–Lehmann spectral measures `ρ_u` converge
vaguely on `[μ, ∞)` to the zero-field measure `ρ_0` of Proposition 2.1. -/
theorem lem_3_4 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {ρ0 : Measure ℝ}
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hρ0_kl : ∀ r : ℝ, 0 < r →
      Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ0 ∧
      inp.G0Radial r = klTransform ρ0 r) :
    VaguelyConvergesOn inp.rhoU ρ0 (Set.Ici mu) := by
  have hmu_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
  intro f
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  -- Extract a sequence u_n → 0⁺ with |∫ f dρ_{u_n} - ∫ f dρ_0| ≥ ε
  have hex : ∀ n : ℕ, ∃ u : ℝ, 0 < u ∧ u < 1 / ((n + 1 : ℕ) : ℝ) ∧
      ε ≤ |(∫ s in Set.Ici mu, f s ∂(inp.rhoU u)) - (∫ s in Set.Ici mu, f s ∂ρ0)| := by
    intro n
    have hmem : Set.Ioo (0 : ℝ) (1 / ((n + 1 : ℕ) : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by positivity)
    have hne := (hfreq.and_eventually hmem).exists
    obtain ⟨u, hdist, hu0, hult⟩ := hne
    exact ⟨u, hu0, hult, by simpa [Real.dist_eq] using hdist⟩
  choose u hu_pos hu_lt hfar using hex
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun n => (hu_pos n).le) (fun n => (hu_lt n).le) ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- Define weighted measures λ_n(ds) = K_0(s) ρ_{u_n}(ds)
  let lam : ℕ → Measure ℝ := fun n =>
    (inp.rhoU (u n)).withDensity (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s))
  have hG0_nonneg : 0 ≤ inp.G0Radial 1 := by
    rw [(hρ0_kl 1 one_pos).2]; unfold klTransform
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_ge_mu_of_Iio_zero (hρ0_supp)] with s hs
    have hs_pos : 0 < s * 1 := by linarith
    exact mul_nonneg (by positivity) (besselK0_pos hs_pos).le
  set M : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi * inp.G0Radial 1)
  have hlam_supp : ∀ n, lam n (Set.Iio mu) = 0 := by
    intro n
    rw [withDensity_apply _ measurableSet_Iio]
    have h0 : (inp.rhoU (u n)).restrict (Set.Iio mu) = 0 :=
      Measure.restrict_eq_zero.mpr (rhoU_Iio_mu inp (hu_pos n))
    rw [h0, lintegral_zero_measure]
  have hlam_mass : ∀ n, lam n Set.univ ≤ M := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint1 : Integrable (fun s => besselK0 s) (inp.rhoU (u n)) := by
      have h := ((inp.Gu_kl (u n) 1 (hu_pos n) one_pos).1).const_mul (2 * Real.pi)
      refine h.congr (Filter.Eventually.of_forall fun s => ?_)
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    have hint_ind : Integrable (Set.indicator (Set.Ici mu) besselK0) (inp.rhoU (u n)) :=
      hint1.indicator measurableSet_Ici
    have hnn : 0 ≤ᵐ[inp.rhoU (u n)] Set.indicator (Set.Ici mu) besselK0 := by
      filter_upwards with s
      by_cases hs : mu ≤ s
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs)]
        exact (besselK0_pos (lt_of_lt_of_le hmu_pos hs)).le
      · rw [Set.indicator_of_notMem hs]; simp
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ind hnn]
    apply ENNReal.ofReal_le_ofReal
    have heq_int : (∫ s, Set.indicator (Set.Ici mu) besselK0 s ∂(inp.rhoU (u n))) =
        2 * Real.pi * inp.Gu (u n) 1 := by
      rw [(inp.Gu_kl (u n) 1 (hu_pos n) one_pos).2]
      unfold klTransform
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (rhoU_Iio_mu inp (hu_pos n))] with s hs
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), mul_one]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    rw [heq_int]
    have hclose := ((cor_3_2 inp).1 (u n) 1 (hu_pos n) one_pos).1
    nlinarith [Real.pi_pos]
  -- Extract vaguely convergent subsequence λ_{φ n} → ν
  obtain ⟨ν, φ, hν_reg, hν_fin, hν_mass, hφ_mono, hν_vague⟩ :=
    exists_subseq_vague_tendsto lam ENNReal.ofReal_ne_top hlam_mass
  have : IsFiniteMeasure ν := hν_fin
  -- Show ν is supported on [mu, ∞)
  have hν_supp : ν (Set.Iio mu) = 0 := by
    rw [measurableSet_Iio.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν _)]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun K hKsub => iSup_le fun hK => ?_
    obtain ⟨g0, hg1, hg2, hg3, hg4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_Iio hKsub
    let g : CompactlySupportedContinuousMap ℝ ℝ := ⟨g0, hasCompactSupport_def.mpr hg2⟩
    have hg_zero : ∀ n, ∫ s, g s ∂(lam (φ n)) = 0 := by
      intro n
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hlam_supp (φ n))] with s hs
      have hnot_mem : s ∉ tsupport (g : ℝ → ℝ) := fun hmem =>
        not_lt.mpr hs (Set.mem_Iio.mp (hg3 hmem))
      exact image_eq_zero_of_notMem_tsupport hnot_mem
    have hg_int_zero : ∫ s, g s ∂ν = 0 := by
      have hlim := hν_vague g
      simp_rw [hg_zero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hK_le : ν.real K ≤ ∫ s, g s ∂ν := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) g.integrable fun x => ?_
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        change (1 : ℝ) ≤ g0 x
        rw [hg1 hx]; rfl
      · rw [Set.indicator_of_notMem hx]; exact (hg4 x).1
    have hνK0 : ν.real K ≤ 0 := by linarith
    have htoReal0 : (ν K).toReal = 0 := le_antisymm hνK0 ENNReal.toReal_nonneg
    have hzero : ν K = 0 := (ENNReal.toReal_eq_zero_iff (ν K)).mp htoReal0 |>.resolve_right (measure_ne_top ν K)
    rw [hzero]
  -- Helper: integral w.r.t. lam n equals weighted integral w.r.t. rhoU (u n)
  have hlam_int : ∀ (n : ℕ) (g : ℝ → ℝ),
      ∫ s, g s ∂(lam n) =
        ∫ s, Set.indicator (Set.Ici mu) besselK0 s * g s ∂(inp.rhoU (u n)) := by
    intro n g
    have hmeas_ind : Measurable (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s)) := by
      have heq : Set.indicator (Set.Ici mu) besselK0 =
          Set.indicator (Set.Ici mu) (Set.indicator (Set.Ioi (0 : ℝ)) besselK0) := by
        ext s; by_cases hs : mu ≤ s
        · have hs0 : (0 : ℝ) < s := lt_of_lt_of_le hmu_pos hs
          simp [hs, hs0]
        · simp [hs]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (measurable_indicator_besselK0.indicator measurableSet_Ici)
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_ind (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    have hnn : 0 ≤ Set.indicator (Set.Ici mu) besselK0 s := by
      by_cases hs : mu ≤ s
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs)]
        exact (besselK0_pos (lt_of_lt_of_le hmu_pos hs)).le
      · rw [Set.indicator_of_notMem hs]
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  -- For every r > 1, ∫ (K_0(s r) / K_0(s)) dν = 2π G_0(r)
  have hν_ratio : ∀ r : ℝ, 1 < r →
      (∫ s, (if mu ≤ s then besselK0 (s * r) / besselK0 s else 0) ∂ν) =
        2 * Real.pi * inp.G0Radial r := by
    intro r hr
    let ψ : ℝ → ℝ := fun s => if mu ≤ s then besselK0 (s * r) / besselK0 s else 0
    have hψ_bound : ∀ s : ℝ, 0 ≤ ψ s ∧ ψ s ≤ Real.exp (-s * (r - 1)) := by
      intro s
      dsimp only [ψ]
      split_ifs with hs
      · have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
        have hK_pos : 0 < besselK0 s := besselK0_pos hs_pos
        refine ⟨div_nonneg (besselK0_pos (mul_pos hs_pos (by linarith))).le hK_pos.le, ?_⟩
        rw [div_le_iff₀ hK_pos]
        exact besselK0_mul_le_exp_mul hs_pos hr.le
      · exact ⟨le_rfl, (Real.exp_pos _).le⟩
    have hψ_int_ν : Integrable ψ ν := by
      have hmeas : Measurable ψ := by
        have heq : ψ = Set.indicator (Set.Ici mu)
            (fun s => Set.indicator (Set.Ioi (0 : ℝ)) besselK0 (s * r) /
              Set.indicator (Set.Ioi (0 : ℝ)) besselK0 s) := by
          ext s; dsimp only [ψ]; by_cases hs : mu ≤ s
          · have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
            have hsr : 0 < s * r := mul_pos hs_pos (by linarith)
            simp [hs, hs_pos, hsr]
          · simp [hs]
        rw [heq]
        exact ((measurable_indicator_besselK0.comp (measurable_id.mul_const r)).div
          measurable_indicator_besselK0).indicator measurableSet_Ici
      refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hν_supp)] with s hs
      rw [Real.norm_of_nonneg (hψ_bound s).1]
      exact le_trans (hψ_bound s).2 (Real.exp_le_one_iff.mpr (by
        have hs0 : 0 ≤ s := le_trans hmu_pos.le hs
        nlinarith))
    -- Show |∫ ψ dν - 2π G_0(r)| < δ for every δ > 0
    refine eq_of_forall_dist_le fun δ hδ => ?_
    rw [Real.dist_eq]
    have hM_nonneg : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    -- Choose R > mu large enough that M.toReal * exp (-R * (r - 1)) < δ / 4
    set R : ℝ := max (mu + 1) ((Real.log ((M.toReal + 1) * 4 / δ) + 1) / (r - 1))
    have hR_gt : mu < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htail_lt : M.toReal * Real.exp (-R * (r - 1)) < δ / 4 := by
      have h1 : (Real.log ((M.toReal + 1) * 4 / δ) + 1) / (r - 1) ≤ R := le_max_right _ _
      have h2 : Real.log ((M.toReal + 1) * 4 / δ) < R * (r - 1) := by
        have := (div_le_iff₀ (sub_pos.mpr hr)).mp h1; linarith
      have hpos_q : 0 < (M.toReal + 1) * 4 / δ := by positivity
      have h3 : (M.toReal + 1) * 4 / δ < Real.exp (R * (r - 1)) := by
        rw [← Real.exp_log hpos_q]; exact Real.exp_lt_exp.mpr h2
      have h4 : (M.toReal + 1) * Real.exp (-R * (r - 1)) < δ / 4 := by
        have hpos_e : 0 < Real.exp (R * (r - 1)) := Real.exp_pos _
        have h5 : (M.toReal + 1) * 4 < δ * Real.exp (R * (r - 1)) := by
          linarith [(div_lt_iff₀ hδ).mp h3]
        have h6 : (M.toReal + 1) * Real.exp (-R * (r - 1)) * (4 * Real.exp (R * (r - 1))) <
            (δ / 4) * (4 * Real.exp (R * (r - 1))) := by
          have hexp_inv : Real.exp (-R * (r - 1)) * Real.exp (R * (r - 1)) = 1 := by
            rw [← Real.exp_add]; simp
          have hlhs : (M.toReal + 1) * Real.exp (-R * (r - 1)) * (4 * Real.exp (R * (r - 1))) =
              (M.toReal + 1) * 4 := by
            calc (M.toReal + 1) * Real.exp (-R * (r - 1)) * (4 * Real.exp (R * (r - 1)))
                = (M.toReal + 1) * 4 * (Real.exp (-R * (r - 1)) * Real.exp (R * (r - 1))) := by ring
              _ = (M.toReal + 1) * 4 := by rw [hexp_inv, mul_one]
          have hrhs : (δ / 4) * (4 * Real.exp (R * (r - 1))) = δ * Real.exp (R * (r - 1)) := by ring
          linarith
        exact lt_of_mul_lt_mul_right h6 (by positivity)
      nlinarith [Real.exp_pos (-R * (r - 1))]
    -- Cutoff χ ∈ C_c(ℝ, ℝ) with 0 ≤ χ ≤ 1, χ = 1 on [mu, R], tsupport χ ⊆ (mu/2, R + 1)
    obtain ⟨χ0, hχ1, hχ2, hχ3, hχ4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (isCompact_Icc (a := mu) (b := R))
        (isOpen_Ioo (a := mu / 2) (b := R + 1))
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    -- Product g(s) = χ(s) * (K_0(s r) / K_0(s)) on (mu/2, ∞) and 0 elsewhere
    let gfun : ℝ → ℝ := fun s => if mu / 2 < s then χ0 s * (besselK0 (s * r) / besselK0 s) else 0
    have hg_cont : Continuous gfun := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : mu / 2 < x
      · have hx_pos : 0 < x := by linarith
        have hxr_pos : 0 < x * r := mul_pos hx_pos (by linarith)
        have hopen : Set.Ioi (mu / 2) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
        have hloc : ContinuousAt (fun s => χ0 s * (besselK0 (s * r) / besselK0 s)) x := by
          have h1 : ContinuousAt (fun s => besselK0 (s * r)) x :=
            ((besselK0_continuousOn (x * r) (Set.mem_Ioi.mpr hxr_pos)).continuousAt
              (isOpen_Ioi.mem_nhds hxr_pos)).comp (f := fun s => s * r)
              (continuous_id.mul continuous_const).continuousAt
          have h2 : ContinuousAt besselK0 x :=
            (besselK0_continuousOn x (Set.mem_Ioi.mpr hx_pos)).continuousAt
              (isOpen_Ioi.mem_nhds hx_pos)
          exact χ0.continuous.continuousAt.mul (h1.div h2 (besselK0_pos hx_pos).ne')
        refine hloc.congr ?_
        filter_upwards [hopen] with y hy
        simp [gfun, Set.mem_Ioi.mp hy]
      · -- x ≤ mu / 2: since tsupport χ0 ⊆ (mu/2, R+1), x ∉ tsupport χ0, so gfun = 0 near x!
        have hnot_tsupp : x ∉ tsupport (χ0 : ℝ → ℝ) := fun hmem =>
          hx (Set.mem_Ioo.mp (hχ3 hmem)).1
        have hzero_nhds : (tsupport (χ0 : ℝ → ℝ))ᶜ ∈ 𝓝 x :=
          (isClosed_tsupport _).isOpen_compl.mem_nhds hnot_tsupp
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hzero_nhds] with y hy
        have hχy : χ0 y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [gfun, hχy]
    have hg_supp : HasCompactSupport gfun := by
      refine HasCompactSupport.of_support_subset_isCompact hχ2 ?_
      intro s hs
      have hχne : χ0 s ≠ 0 := by
        intro h0; apply hs; simp [gfun, h0]
      exact subset_tsupport _ hχne
    let g : CompactlySupportedContinuousMap ℝ ℝ := ⟨⟨gfun, hg_cont⟩, hg_supp⟩
    -- Compare ∫ ψ dν and ∫ g dν
    have hdiff_ν : |(∫ s, ψ s ∂ν) - (∫ s, g s ∂ν)| ≤ M.toReal * Real.exp (-R * (r - 1)) := by
      rw [← integral_sub hψ_int_ν g.integrable]
      calc |∫ s, (ψ s - g s) ∂ν|
          = ‖∫ s, (ψ s - g s) ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s, ‖ψ s - g s‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, Real.exp (-R * (r - 1)) ∂ν := by
            refine integral_mono_ae ((hψ_int_ν.sub g.integrable).norm) (integrable_const _) ?_
            filter_upwards [ae_ge_mu_of_Iio_zero (hν_supp)] with s hs
            have hs_gt : mu / 2 < s := by linarith
            have hgs : g s = χ0 s * ψ s := by
              change gfun s = χ0 s * ψ s
              simp only [gfun, ψ, hs_gt, hs, ↓reduceIte]
            rw [hgs, Real.norm_eq_abs]
            by_cases hsR : s ≤ R
            · simp only [hχ1 ⟨hs, hsR⟩, Pi.one_apply, one_mul, sub_self, abs_zero]
              exact (Real.exp_pos _).le
            · push Not at hsR
              have hsub : ψ s - χ0 s * ψ s = (1 - χ0 s) * ψ s := by ring
              rw [hsub, abs_of_nonneg (mul_nonneg (by linarith [(hχ4 s).2]) (hψ_bound s).1)]
              calc (1 - χ0 s) * ψ s
                  ≤ 1 * Real.exp (-s * (r - 1)) :=
                    mul_le_mul (by linarith [(hχ4 s).1]) (hψ_bound s).2 (hψ_bound s).1 zero_le_one
                _ = Real.exp (-s * (r - 1)) := one_mul _
                _ ≤ Real.exp (-R * (r - 1)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = ν.real Set.univ * Real.exp (-R * (r - 1)) := by rw [integral_const, smul_eq_mul]
        _ ≤ M.toReal * Real.exp (-R * (r - 1)) :=
            mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.ofReal_ne_top hν_mass) (Real.exp_pos _).le
    -- Compare ∫ g d(lam (φ n)) and 2π G_{u (φ n)}(r)
    have hdiff_n : ∀ n, |2 * Real.pi * inp.Gu (u (φ n)) r - ∫ s, g s ∂(lam (φ n))| ≤
        M.toReal * Real.exp (-R * (r - 1)) := by
      intro n
      have : IsFiniteMeasure (lam (φ n)) := ⟨lt_of_le_of_lt (hlam_mass (φ n)) ENNReal.ofReal_lt_top⟩
      have hGu_eq : 2 * Real.pi * inp.Gu (u (φ n)) r = ∫ s, ψ s ∂(lam (φ n)) := by
        rw [hlam_int, (inp.Gu_kl (u (φ n)) r (hu_pos (φ n)) (by linarith)).2]
        unfold klTransform
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_ge_mu_of_Iio_zero (rhoU_Iio_mu inp (hu_pos (φ n)))] with s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
        have hK_ne : besselK0 s ≠ 0 := (besselK0_pos hs_pos).ne'
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        simp only [ψ, Set.indicator_of_mem (Set.mem_Ici.mpr hs), hs, ↓reduceIte]
        field_simp [hpi, hK_ne]
      have hψ_int_n : Integrable ψ (lam (φ n)) := by
        have hmeas : Measurable ψ := by
          have heq : ψ = Set.indicator (Set.Ici mu)
              (fun s => Set.indicator (Set.Ioi (0 : ℝ)) besselK0 (s * r) /
                Set.indicator (Set.Ioi (0 : ℝ)) besselK0 s) := by
            ext s; dsimp only [ψ]; by_cases hs : mu ≤ s
            · have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
              have hsr : 0 < s * r := mul_pos hs_pos (by linarith)
              simp [hs, hs_pos, hsr]
            · simp [hs]
          rw [heq]
          exact ((measurable_indicator_besselK0.comp (measurable_id.mul_const r)).div
            measurable_indicator_besselK0).indicator measurableSet_Ici
        refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_ge_mu_of_Iio_zero (hlam_supp (φ n))] with s hs
        rw [Real.norm_of_nonneg (hψ_bound s).1]
        exact le_trans (hψ_bound s).2 (Real.exp_le_one_iff.mpr (by
          have hs0 : 0 ≤ s := le_trans hmu_pos.le hs; nlinarith))
      rw [hGu_eq, ← integral_sub hψ_int_n g.integrable]
      calc |∫ s, (ψ s - g s) ∂(lam (φ n))|
          = ‖∫ s, (ψ s - g s) ∂(lam (φ n))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s, ‖ψ s - g s‖ ∂(lam (φ n)) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, Real.exp (-R * (r - 1)) ∂(lam (φ n)) := by
            refine integral_mono_ae ((hψ_int_n.sub g.integrable).norm) (integrable_const _) ?_
            filter_upwards [ae_ge_mu_of_Iio_zero (hlam_supp (φ n))] with s hs
            have hs_gt : mu / 2 < s := by linarith
            have hgs : g s = χ0 s * ψ s := by
              change gfun s = χ0 s * ψ s
              simp only [gfun, ψ, hs_gt, hs, ↓reduceIte]
            rw [hgs, Real.norm_eq_abs]
            by_cases hsR : s ≤ R
            · simp only [hχ1 ⟨hs, hsR⟩, Pi.one_apply, one_mul, sub_self, abs_zero]
              exact (Real.exp_pos _).le
            · push Not at hsR
              have hsub : ψ s - χ0 s * ψ s = (1 - χ0 s) * ψ s := by ring
              rw [hsub, abs_of_nonneg (mul_nonneg (by linarith [(hχ4 s).2]) (hψ_bound s).1)]
              calc (1 - χ0 s) * ψ s
                  ≤ 1 * Real.exp (-s * (r - 1)) :=
                    mul_le_mul (by linarith [(hχ4 s).1]) (hψ_bound s).2 (hψ_bound s).1 zero_le_one
                _ = Real.exp (-s * (r - 1)) := one_mul _
                _ ≤ Real.exp (-R * (r - 1)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (lam (φ n)).real Set.univ * Real.exp (-R * (r - 1)) := by rw [integral_const, smul_eq_mul]
        _ ≤ M.toReal * Real.exp (-R * (r - 1)) :=
            mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlam_mass (φ n))) (Real.exp_pos _).le
    -- Pick n large enough that both |∫ g dλ_{φ n} - ∫ g dν| < δ/4 and |2π G_{u(φ n)}(r) - 2π G_0(r)| < δ/4
    have hlim_g := Metric.tendsto_atTop.mp (hν_vague g) (δ / 4) (by positivity)
    have hlim_Gu : Tendsto (fun n => 2 * Real.pi * inp.Gu (u (φ n)) r) atTop
        (𝓝 (2 * Real.pi * inp.G0Radial r)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hclose := (cor_3_2 inp).2 (η / (2 * Real.pi)) (by positivity)
      obtain ⟨δu, hδu, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hclose
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu_tendsto.comp hφ_mono.tendsto_atTop) δu hδu
      refine ⟨N, fun n hn => ?_⟩
      have hun_lt : u (φ n) < δu := by
        have := hN n hn
        simpa [Real.dist_eq, abs_of_pos (hu_pos (φ n))] using this
      have hGu_close := hball ⟨hu_pos (φ n), hun_lt⟩ r (by linarith)
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have := (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hGu_close
      linarith
    obtain ⟨N1, hN1⟩ := hlim_g
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hlim_Gu (δ / 4) (by positivity)
    set n := max N1 N2
    have h1 := hN1 n (le_max_left _ _)
    have h2 := hN2 n (le_max_right _ _)
    rw [Real.dist_eq] at h1 h2
    have h3 := hdiff_n n
    have htri : (∫ s, ψ s ∂ν) - 2 * Real.pi * inp.G0Radial r =
        ((∫ s, ψ s ∂ν) - ∫ s, g s ∂ν) +
        ((∫ s, g s ∂ν) - ∫ s, g s ∂(lam (φ n))) +
        ((∫ s, g s ∂(lam (φ n))) - 2 * Real.pi * inp.Gu (u (φ n)) r) +
        (2 * Real.pi * inp.Gu (u (φ n)) r - 2 * Real.pi * inp.G0Radial r) := by ring
    have ha1 := abs_add_le (((∫ s, ψ s ∂ν) - ∫ s, g s ∂ν) +
      ((∫ s, g s ∂ν) - ∫ s, g s ∂(lam (φ n))) +
      ((∫ s, g s ∂(lam (φ n))) - 2 * Real.pi * inp.Gu (u (φ n)) r))
      (2 * Real.pi * inp.Gu (u (φ n)) r - 2 * Real.pi * inp.G0Radial r)
    have ha2 := abs_add_le (((∫ s, ψ s ∂ν) - ∫ s, g s ∂ν) +
      ((∫ s, g s ∂ν) - ∫ s, g s ∂(lam (φ n))))
      ((∫ s, g s ∂(lam (φ n))) - 2 * Real.pi * inp.Gu (u (φ n)) r)
    have ha3 := abs_add_le ((∫ s, ψ s ∂ν) - ∫ s, g s ∂ν)
      ((∫ s, g s ∂ν) - ∫ s, g s ∂(lam (φ n)))
    have hsc1 : |(∫ s, g s ∂ν) - ∫ s, g s ∂(lam (φ n))| = |(∫ s, g s ∂(lam (φ n))) - ∫ s, g s ∂ν| :=
      abs_sub_comm _ _
    have hsc2 : |(∫ s, g s ∂(lam (φ n))) - 2 * Real.pi * inp.Gu (u (φ n)) r| =
        |2 * Real.pi * inp.Gu (u (φ n)) r - ∫ s, g s ∂(lam (φ n))| := abs_sub_comm _ _
    rw [htri]
    linarith
  -- Define ρ = K_0⁻¹ ν on [mu, ∞) and identify ρ = ρ0 via Laplace uniqueness
  let invK0 : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Set.indicator (Set.Ici mu) (fun x => (Set.indicator (Set.Ioi (0 : ℝ)) besselK0 x)⁻¹) s)
  have hinvK0_meas : Measurable invK0 :=
    ENNReal.measurable_ofReal.comp (measurable_indicator_besselK0.inv.indicator measurableSet_Ici)
  let ρ : Measure ℝ := ν.withDensity invK0
  have hρ_supp : ρ (Set.Iio mu) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr hν_supp, lintegral_zero_measure]
  have hρ_kl : ∀ r : ℝ, 1 < r →
      Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ ∧
      inp.G0Radial r = klTransform ρ r := by
    intro r hr
    have hK_eq_ae : ∀ᵐ s ∂ν,
        (invK0 s).toReal * ((1 / (2 * Real.pi)) * besselK0 (s * r)) =
          (1 / (2 * Real.pi)) * (if mu ≤ s then besselK0 (s * r) / besselK0 s else 0) := by
      filter_upwards [ae_ge_mu_of_Iio_zero (hν_supp)] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
      have hK_pos : 0 < besselK0 s := besselK0_pos hs_pos
      simp only [invK0, Set.indicator_of_mem (Set.mem_Ici.mpr hs),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hs_pos),
        hs, ↓reduceIte, ENNReal.toReal_ofReal (inv_nonneg.mpr hK_pos.le)]
      ring
    have hint_rhs : Integrable (fun s => (1 / (2 * Real.pi)) *
        (if mu ≤ s then besselK0 (s * r) / besselK0 s else 0)) ν := by
      have hmeas : Measurable (fun s => if mu ≤ s then besselK0 (s * r) / besselK0 s else 0) := by
        have heq : (fun s => if mu ≤ s then besselK0 (s * r) / besselK0 s else 0) =
            Set.indicator (Set.Ici mu)
              (fun s => Set.indicator (Set.Ioi (0 : ℝ)) besselK0 (s * r) /
                Set.indicator (Set.Ioi (0 : ℝ)) besselK0 s) := by
          ext s; by_cases hs : mu ≤ s
          · have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
            have hsr : 0 < s * r := mul_pos hs_pos (by linarith)
            simp [hs, hs_pos, hsr]
          · simp [hs]
        rw [heq]
        exact ((measurable_indicator_besselK0.comp (measurable_id.mul_const r)).div
          measurable_indicator_besselK0).indicator measurableSet_Ici
      refine ((integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_).const_mul _
      filter_upwards [ae_ge_mu_of_Iio_zero (hν_supp)] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
      simp only [hs, ↓reduceIte]
      rw [Real.norm_of_nonneg
        (div_nonneg (besselK0_pos (mul_pos hs_pos (by linarith))).le (besselK0_pos hs_pos).le)]
      calc besselK0 (s * r) / besselK0 s
          ≤ Real.exp (-s * (r - 1)) := (div_le_iff₀ (besselK0_pos hs_pos)).mpr (besselK0_mul_le_exp_mul hs_pos hr.le)
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_ρ : Integrable (fun s => (1 / (2 * Real.pi)) * besselK0 (s * r)) ρ := by
      rw [integrable_withDensity_iff hinvK0_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hint_rhs.congr (hK_eq_ae.mono fun s hs => by
        dsimp only; rw [← hs]; ring)
    refine ⟨hint_ρ, ?_⟩
    unfold klTransform
    rw [integral_withDensity_eq_integral_toReal_smul hinvK0_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have heq : (∫ s, (invK0 s).toReal • ((1 / (2 * Real.pi)) * besselK0 (s * r)) ∂ν) =
        (1 / (2 * Real.pi)) * ∫ s, (if mu ≤ s then besselK0 (s * r) / besselK0 s else 0) ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hK_eq_ae.mono fun s hs => by simpa [smul_eq_mul] using hs)
    rw [heq, hν_ratio r hr]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  -- Apply lineLaplace_eq_integral_klTransform for every t > 1 to ρ and ρ0
  obtain ⟨_, _, C0, _, hC0, _, _, _, hG0_dec⟩ := prop_2_1 inp.toPublishedZeroFieldInputs
  have hlap_eq : ∀ t : ℝ, 1 < t →
      Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρ ∧
      Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρ0 ∧
      lineLaplace ρ t = lineLaplace ρ0 t := by
    intro t ht
    have h1 := lineLaplace_eq_integral_klTransform (ht₀ := (by linarith : 0 < t)) hC0.le hρ_supp
      (fun r hr => hρ_kl r (lt_of_lt_of_le ht hr))
      (fun r hr => hG0_dec r (le_trans ht.le hr)) le_rfl
    have h2 := lineLaplace_eq_integral_klTransform (ht₀ := (by linarith : 0 < t)) hC0.le hρ0_supp
      (fun r hr => hρ0_kl r (by linarith))
      (fun r hr => hG0_dec r (le_trans ht.le hr)) le_rfl
    exact ⟨h1.2.1, h2.2.1, h1.2.2.trans h2.2.2.symm⟩
  -- Deduce ρ = ρ0 via laplace_measure_eq_of_eq_on_Ioi on μ_i = (1 / (2s)) ρ_i
  let w2s : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) (fun x => (2 * x)⁻¹) s)
  have hw2s_meas : Measurable w2s :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_id).inv.indicator measurableSet_Ici)
  let μ1 : Measure ℝ := ρ.withDensity w2s
  let μ2 : Measure ℝ := ρ0.withDensity w2s
  have hμ1_supp : μ1 (Set.Iio mu) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr hρ_supp, lintegral_zero_measure]
  have hμ2_supp : μ2 (Set.Iio mu) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_eq_zero.mpr hρ0_supp, lintegral_zero_measure]
  have hμ_eq : μ1 = μ2 := by
    apply laplace_measure_eq_of_eq_on_Ioi hmu_pos hμ1_supp hμ2_supp
    · intro t ht
      rw [integrable_withDensity_iff hw2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine (hlap_eq t ht).1.congr ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hρ_supp)] with s hs
      have hs0 : 0 < 2 * s := by linarith
      simp only [w2s, Set.indicator_of_mem (Set.mem_Ici.mpr hs),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hs0.le)]
      ring
    · intro t ht
      rw [integrable_withDensity_iff hw2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine (hlap_eq t ht).2.1.congr ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hρ0_supp)] with s hs
      have hs0 : 0 < 2 * s := by linarith
      simp only [w2s, Set.indicator_of_mem (Set.mem_Ici.mpr hs),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hs0.le)]
      ring
    · intro t ht
      rw [integral_withDensity_eq_integral_toReal_smul hw2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hw2s_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have h1 : (∫ s, (w2s s).toReal • Real.exp (-t * s) ∂ρ) = lineLaplace ρ t := by
        unfold lineLaplace
        refine integral_congr_ae ?_
        filter_upwards [ae_ge_mu_of_Iio_zero (hρ_supp)] with s hs
        have hs0 : 0 < 2 * s := by linarith
        simp only [w2s, Set.indicator_of_mem (Set.mem_Ici.mpr hs),
          ENNReal.toReal_ofReal (inv_nonneg.mpr hs0.le), smul_eq_mul]
        ring
      have h2 : (∫ s, (w2s s).toReal • Real.exp (-t * s) ∂ρ0) = lineLaplace ρ0 t := by
        unfold lineLaplace
        refine integral_congr_ae ?_
        filter_upwards [ae_ge_mu_of_Iio_zero (hρ0_supp)] with s hs
        have hs0 : 0 < 2 * s := by linarith
        simp only [w2s, Set.indicator_of_mem (Set.mem_Ici.mpr hs),
          ENNReal.toReal_ofReal (inv_nonneg.mpr hs0.le), smul_eq_mul]
        ring
      rw [h1, h2]
      exact (hlap_eq t ht).2.2
  -- Recover ρ = ρ0 from μ1 = μ2
  have hρ_eq_ρ0 : ρ = ρ0 := by
    have hwd := congrArg (fun m : Measure ℝ =>
      m.withDensity (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) (fun x => 2 * x) s))) hμ_eq
    have hcancel : ∀ (m : Measure ℝ), m (Set.Iio mu) = 0 →
        (m.withDensity w2s).withDensity
          (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) (fun x => 2 * x) s)) = m := by
      intro m hm
      have h2x_meas : Measurable (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) (fun x => 2 * x) s)) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_id).indicator measurableSet_Ici)
      refine Measure.ext fun A hA => ?_
      rw [withDensity_apply _ hA, ← lintegral_indicator hA,
        lintegral_withDensity_eq_lintegral_mul m hw2s_meas (h2x_meas.indicator hA)]
      calc (∫⁻ s, w2s s * A.indicator (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) (fun x => 2 * x) s)) s ∂m)
          = ∫⁻ s, A.indicator (1 : ℝ → ℝ≥0∞) s ∂m := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_ge_mu_of_Iio_zero (hm)] with s hs
            have hs0 : 0 < 2 * s := by linarith
            by_cases hsA : s ∈ A
            · simp only [Set.indicator_of_mem hsA, Pi.one_apply, w2s, Set.indicator_of_mem (Set.mem_Ici.mpr hs)]
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs0.le), inv_mul_cancel₀ hs0.ne', ENNReal.ofReal_one]
            · simp only [Set.indicator_of_notMem hsA, mul_zero]
        _ = m A := by rw [lintegral_indicator_one hA]
    rw [hcancel ρ hρ_supp, hcancel ρ0 hρ0_supp] at hwd
    exact hwd
  -- Recover ν = K_0 ρ0
  have hν_eq : ν = ρ0.withDensity (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s)) := by
    rw [← hρ_eq_ρ0]
    have hK_meas : Measurable (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s)) := by
      have heq : Set.indicator (Set.Ici mu) besselK0 =
          Set.indicator (Set.Ici mu) (Set.indicator (Set.Ioi (0 : ℝ)) besselK0) := by
        ext s; by_cases hs : mu ≤ s
        · have hs0 : 0 < s := lt_of_lt_of_le hmu_pos hs; simp [hs, hs0]
        · simp [hs]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (measurable_indicator_besselK0.indicator measurableSet_Ici)
    change ν = (ν.withDensity invK0).withDensity _
    refine Measure.ext fun A hA => ?_
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul ν hinvK0_meas (hK_meas.indicator hA)]
    calc ν A
        = ∫⁻ s, A.indicator (1 : ℝ → ℝ≥0∞) s ∂ν := (lintegral_indicator_one hA).symm
      _ = ∫⁻ s, invK0 s * A.indicator (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s)) s ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_ge_mu_of_Iio_zero (hν_supp)] with s hs
          have hs0 : 0 < s := lt_of_lt_of_le hmu_pos hs
          have hK0 : 0 < besselK0 s := besselK0_pos hs0
          by_cases hsA : s ∈ A
          · simp only [Set.indicator_of_mem hsA, Pi.one_apply, invK0, Set.indicator_of_mem (Set.mem_Ici.mpr hs),
              Set.indicator_of_mem (Set.mem_Ioi.mpr hs0)]
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hK0.le), inv_mul_cancel₀ hK0.ne', ENNReal.ofReal_one]
          · simp only [Set.indicator_of_notMem hsA, mul_zero]
  -- Test f / K_0 ∈ C_c(ℝ, ℝ) against λ_{φ n} → ν to contradict hfar!
  let ramp : ℝ → ℝ := fun s => max 0 (min 1 ((s - mu / 2) / (mu / 2)))
  have hramp_cont : Continuous ramp := by fun_prop
  let gfun : ℝ → ℝ := fun s => if mu / 2 < s then ramp s * f s / besselK0 s else 0
  have hg_cont : Continuous gfun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : mu / 2 < x
    · have hx_pos : 0 < x := by linarith
      have hopen : Set.Ioi (mu / 2) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
      have hK_at : ContinuousAt besselK0 x :=
        (besselK0_continuousOn x (Set.mem_Ioi.mpr hx_pos)).continuousAt
          (isOpen_Ioi.mem_nhds hx_pos)
      have hloc : ContinuousAt (fun s => ramp s * f s / besselK0 s) x :=
        (hramp_cont.continuousAt.mul f.continuous.continuousAt).div hK_at
          (besselK0_pos hx_pos).ne'
      refine hloc.congr ?_
      filter_upwards [hopen] with y hy
      simp [gfun, Set.mem_Ioi.mp hy]
    · push Not at hx
      by_cases hlt : x < mu / 2
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        have hnot : ¬ (mu / 2 < y) := not_lt.mpr (le_of_lt (Set.mem_Iio.mp hy))
        simp [gfun, hnot]
      · have hx_eq : x = mu / 2 := le_antisymm hx (not_lt.mp hlt)
        rw [hx_eq]
        -- Continuous at mu/2 because ramp(mu/2) = 0 and besselK0 is continuous positive near mu/2
        have hK_at : ContinuousAt besselK0 (mu / 2) :=
          (besselK0_continuousOn (mu / 2) (Set.mem_Ioi.mpr (by linarith))).continuousAt
            (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith)))
        have hloc : ContinuousAt (fun s => ramp s * f s / besselK0 s) (mu / 2) :=
          (hramp_cont.continuousAt.mul f.continuous.continuousAt).div hK_at
            (besselK0_pos (by linarith)).ne'
        have hval0 : ramp (mu / 2) * f (mu / 2) / besselK0 (mu / 2) = 0 := by
          simp [ramp]
        have hg0 : gfun (mu / 2) = 0 := by simp [gfun]
        rw [ContinuousAt, hg0]
        rw [ContinuousAt] at hloc
        rw [Metric.tendsto_nhds] at hloc ⊢
        intro δ hδ
        have hloc' := hloc δ hδ
        filter_upwards [hloc'] with y hy
        by_cases hy_gt : mu / 2 < y
        · simpa [gfun, hy_gt, hval0] using hy
        · simp [gfun, hy_gt, hδ]
  have hg_supp : HasCompactSupport gfun := by
    refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport ?_
    intro s hs
    have hfne : f s ≠ 0 := by intro h0; apply hs; simp [gfun, h0]
    exact subset_tsupport _ hfne
  let g : CompactlySupportedContinuousMap ℝ ℝ := ⟨⟨gfun, hg_cont⟩, hg_supp⟩
  have hlim_g := hν_vague g
  have hlhs_eq : ∀ n, ∫ s, g s ∂(lam (φ n)) = ∫ s in Set.Ici mu, f s ∂(inp.rhoU (u (φ n))) := by
    intro n
    rw [hlam_int]
    have hrestrict : (inp.rhoU (u (φ n))).restrict (Set.Ici mu) = inp.rhoU (u (φ n)) :=
      Measure.restrict_eq_self_of_ae_mem (ae_ge_mu_of_Iio_zero (rhoU_Iio_mu inp (hu_pos (φ n))))
    rw [hrestrict]
    refine integral_congr_ae ?_
    filter_upwards [ae_ge_mu_of_Iio_zero (rhoU_Iio_mu inp (hu_pos (φ n)))] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
    have hs_gt : mu / 2 < s := by linarith
    have hramp1 : ramp s = 1 := by
      dsimp only [ramp]
      have hge1 : 1 ≤ (s - mu / 2) / (mu / 2) := by
        rw [one_le_div (by linarith)]; linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    change Set.indicator (Set.Ici mu) besselK0 s * gfun s = f s
    simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hs), gfun, hs_gt, ↓reduceIte, hramp1, one_mul]
    exact mul_div_cancel₀ (f s) (besselK0_pos hs_pos).ne'
  have hrhs_eq : ∫ s, g s ∂ν = ∫ s in Set.Ici mu, f s ∂ρ0 := by
    rw [hν_eq]
    have hK_meas : Measurable (fun s => ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s)) := by
      have heq : Set.indicator (Set.Ici mu) besselK0 =
          Set.indicator (Set.Ici mu) (Set.indicator (Set.Ioi (0 : ℝ)) besselK0) := by
        ext s; by_cases hs : mu ≤ s
        · have hs0 : 0 < s := lt_of_lt_of_le hmu_pos hs; simp [hs, hs0]
        · simp [hs]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (measurable_indicator_besselK0.indicator measurableSet_Ici)
    rw [integral_withDensity_eq_integral_toReal_smul hK_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrestrict : ρ0.restrict (Set.Ici mu) = ρ0 :=
      Measure.restrict_eq_self_of_ae_mem (ae_ge_mu_of_Iio_zero (hρ0_supp))
    rw [hrestrict]
    refine integral_congr_ae ?_
    filter_upwards [ae_ge_mu_of_Iio_zero (hρ0_supp)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hmu_pos hs
    have hs_gt : mu / 2 < s := by linarith
    have hramp1 : ramp s = 1 := by
      dsimp only [ramp]
      have hge1 : 1 ≤ (s - mu / 2) / (mu / 2) := by
        rw [one_le_div (by linarith)]; linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    change (ENNReal.ofReal (Set.indicator (Set.Ici mu) besselK0 s)).toReal • gfun s = f s
    simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hs), ENNReal.toReal_ofReal (besselK0_pos hs_pos).le,
      smul_eq_mul, gfun, hs_gt, ↓reduceIte, hramp1, one_mul]
    exact mul_div_cancel₀ (f s) (besselK0_pos hs_pos).ne'
  simp_rw [hlhs_eq, hrhs_eq] at hlim_g
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_g ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq] at hlt
  linarith [hfar (φ N)]

end IsingWeakFieldParticles
