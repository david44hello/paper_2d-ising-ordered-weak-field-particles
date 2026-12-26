-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Isolation
public import IsingWeakFieldParticles.Proofs.Sec4Squeeze
public import IsingWeakFieldParticles.Proofs.Sec4Compact

/-! # From the exact disordered coupling to the sampled dual pair -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
open MeasureTheory Set
namespace IsingWeakFieldParticles
namespace Disordered

lemma pair_nonneg {β : ℝ} (h : 0 ≤ β) (x : Site) : 0 ≤ pairAtCoupling β x := by
  have hJ := ferro h
  have hn (y : Site) : 0 ≤ state (J β) .plus (fun _ => 0) (coord y) := by
    have he : monomial ({y} : Finset Site) = coord y := by funext σ; simp [monomial]
    rw [← he]
    exact (hJ.localConvergence (fun _ => le_rfl) .plus).gks1 hJ (fun _ => le_rfl) _
  have hc := cov_nonneg hJ (fun _ => le_rfl) .plus (0,0) x
  exact (mul_nonneg (hn _) (hn _)).trans (sub_nonneg.mp hc)

lemma far_length {R : ℕ} (hR : 24 ≤ R) (t y x a : ℝ) (h : 4 ≤ Real.sqrt (t^2+y^2)) :
    Real.sqrt (t^2+y^2) * R ≤ 2 * siteNorm (sampleSite R t y x a) := by
  let z := sampleSite R t y x a
  let N := siteNorm z
  have hnn : 0 ≤ N := Real.sqrt_nonneg _
  have hu : |(z.1:ℝ)| ≤ N := (Real.sqrt_sq_eq_abs _).ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hv : |(z.2:ℝ)| ≤ N := (Real.sqrt_sq_eq_abs _).ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have h1 : |(z.1:ℝ) - |t| * R| ≤ 3 := time_error R t y x a
  have h2 : |(z.2:ℝ) - y * R| ≤ 3 := displacement_error R x a y
  have hr : (24:ℝ) ≤ R := by exact_mod_cast hR
  have ha : |t * R| ≤ N+3 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg R : (0:ℝ) ≤ R)]
    linarith [(abs_le.mp h1).1,(abs_le.mp hu).2]
  have hb : |y * R| ≤ N+3 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h2,abs_le.mp hv]
  have he : (Real.sqrt (t^2+y^2)*R)^2 = (t*R)^2+(y*R)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hh : Real.sqrt (t^2+y^2)*R ≤ 3/2*(N+3) := by
    nlinarith only [he,sq_le_sq.mpr (ha.trans (le_abs_self _)),sq_le_sq.mpr (hb.trans (le_abs_self _)),
      hnn,sq_nonneg (N+3)]
  change _ ≤ 2*N
  nlinarith only [hh,h,hr]

theorem far (h : BulkDecay) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ t y x a : ℝ,
      4 ≤ Real.sqrt (t^2+y^2) →
      dualSample sample R t y x a ≤ C * Real.exp (-c * Real.sqrt (t^2+y^2)) := by
  obtain ⟨C,c,hC,hc,hbulk⟩ := h
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => by
    change n ≤ 2*n; omega) tendsto_id
  refine ⟨C,c/4,hC,by positivity,?_⟩
  filter_upwards [h2.eventually hbulk,betaDual_le_sub_half,eventually_ge_atTop (24:ℕ)]
    with R h2R hβ hR t y x a hdist
  let z := sampleSite R t y x a
  have hle : betaDual R ≤ coupling (2*R) :=
    le_trans (by push_cast; exact hβ) (le_max_right _ _)
  have hlen : Real.sqrt (t^2+y^2)*R ≤ 2 * siteNorm z := far_length hR t y x a hdist
  have hr : (24:ℝ) ≤ R := by exact_mod_cast hR
  have hN : (↑(2*R:ℕ):ℝ) ≤ siteNorm z := by push_cast; nlinarith
  have hp : (R:ℝ)^(1/4:ℝ) ≤ (↑(2*R:ℕ):ℝ)^(1/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show R ≤ 2*R by omega)) (by norm_num)
  change (R:ℝ)^(1/4:ℝ) * pairAtCoupling (betaDual R) z ≤ _
  refine (mul_le_mul hp (pair_mono (dual_nonneg _) hle z)
    (pair_nonneg (dual_nonneg _) z) (by positivity)).trans ((h2R z hN).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.exp_le_exp]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hlen hc.le]

end Disordered

namespace PublishedTrialInputs
open Disordered
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (inp : PublishedTrialInputs H)

lemma aLat_nonneg (inp : PublishedTrialInputs H) (R : ℕ) (t y x a : ℝ) (_hr : 1 ≤ R) :
    0 ≤ dualSample inp.dualPair R t y x a :=
  mul_nonneg (by positivity : 0 ≤ (R:ℝ)^(1/4:ℝ)) (pair_nonneg (dual_nonneg R) (sampleSite R t y x a))

lemma aLat_tendsto_aLimit (M ε : ℝ) (_hM : (1/2:ℝ) ≤ M) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t y x a : ℝ,
      1/2 ≤ Real.sqrt (t^2+y^2) → Real.sqrt (t^2+y^2) ≤ M →
      |dualSample inp.dualPair R t y x a - aLimitFromSpectral inp.aZ inp.aTildeRho t y| ≤ ε := by
  have hcont := continuousOn_klTransform inp.disMeasure
    (measure_mono_null Iio_subset_Iic_self inp.dis_zero)
    (measure_mono_null (singleton_subset_iff.mpr le_rfl) inp.dis_zero) inp.dis_bessel
  have hc := compact (F := fun R z => (R:ℝ)^(1/4:ℝ)*pairAtCoupling (betaDual R) z)
    hcont (fun p hp xx hx => by
      have hlen : 0 < Real.sqrt (p.1^2+p.2^2) := by
        apply Real.sqrt_pos.mpr
        by_contra! he
        exact hp (Prod.ext (by dsimp; nlinarith [sq_nonneg p.2]) (by dsimp; nlinarith [sq_nonneg p.1]))
      rw [Disordered.length,← inp.dis_cim _ hlen]
      exact pair_limit inp.toPublishedZeroFieldInputs inp.dis_cont p hp xx hx) M ε hε
  filter_upwards [hc] with R hR t y x a hlo hhi
  rw [← inp.pair_spectrum t y (by linarith)]
  exact hR t y x a hlo hhi

end PublishedTrialInputs
end IsingWeakFieldParticles
