-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Reflect
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol

/-! # Spin insertions in disorder expectations -/
@[expose] public section
noncomputable section
open Filter Topology LatticeGibbs LatticeGibbs.Planar
namespace IsingWeakFieldParticles
namespace Reflection

def law (R : ℕ) (v : ℝ) := E (betaScale R) (fieldScale R v)

lemma ginibre_prod {R : ℕ} {v : ℝ} (hv : 0 ≤ v) {γ : Finset (Site × Site)}
    (hγ : WellOrientedBonds γ) (x y : Site) (hxy : x ≠ y) :
    |law R v (fun σ => disorderObs R γ σ * (coord x σ * coord y σ))| ≤
      (covLat R v x y + mLat R v ^ 2) * law R v (disorderObs R γ) := by
  have hJ := ferro (betaScale_nonneg R)
  have hu := fieldScale_nonneg R hv
  let f := fun σ => coord x σ * coord y σ
  have hf : Local f := (coord_local x).prod (coord_local y)
  have hp : 0 < law R v (disorderObs R γ) := state_disorderObs_pos R hv γ hγ
  rw [← div_le_iff₀ hp, ← abs_of_pos hp, ← abs_div, covLat_eq_twoPt_sub_sq R hv, sub_add_cancel]
  have hc := hJ.localConvergence (fun _ => hu) .plus
  have ht := (hc _ ((local_disorderObs R γ).prod hf)).div (hc _ (local_disorderObs R γ)) hp.ne'
  refine le_of_tendsto_of_tendsto ht.abs (hc _ hf) ?_
  filter_upwards [eventually_ge_atTop (({x,y} : Finset Site) ∪ bondEndpoints γ)] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  have hs : bondEndpoints γ ⊆ Λ := Finset.Subset.trans Finset.subset_union_right hΛ
  let A : Finset Λ := {⟨x,hx⟩,⟨y,hy⟩}
  have he : (fun σ : Λ → Bool => f (extend Λ σ)) = finSpinProd Λ A := by
    have hne : (⟨x,hx⟩ : Λ) ≠ ⟨y,hy⟩ := fun h => hxy (congrArg Subtype.val h)
    funext σ
    simp only [f,coord,extend,dite_eq_left hx,dite_eq_left hy,finSpinProd,A,
      Finset.prod_insert (Finset.notMem_singleton.mpr hne),Finset.prod_singleton]
    rfl
  have he' : boxMean (J (betaScale R)) .plus (fun _ => fieldScale R v) Λ f =
      generalIsingExpect Λ (J (betaScale R)) (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ)
        (finSpinProd Λ A) := by
    unfold boxMean
    rw [generalIsingExpect_eq_gibbsMean,he]
    rfl
  dsimp only [Pi.div_apply,Function.comp_apply]
  rw [boxMean_disorderObs_mul_div_eq R v γ hγ Λ hs f, he, he']
  exact ginibre_flipped_bonds_box Λ (J (betaScale R)) (flippedJ (betaScale R) γ)
    (plusBoxFieldExt (betaScale R) (fieldScale R v) Λ) (fun u w => hJ.nonneg u w)
    (abs_flippedJ_le (betaScale R) (betaScale_nonneg R) _)
    (plusBoxFieldExt_nonneg (betaScale_nonneg R) hu Λ)
    (generalIsingExpect_griffiths1 Λ) A

lemma mean_sq_le {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (F : Past) :
    (E β u F.f)^2 ≤ pair β u F F 0 := by
  have h : 0 ≤ pair β u (center β u F) (center β u F) 0 :=
    lag_nonneg hβ hu .plus _ _
  rw [pair_center hβ hu] at h
  exact (sq _).trans_le (sub_nonneg.mp h)

lemma sandwich {μ : (Spins → ℝ) → ℝ} {F G X : Spins → ℝ} {D B : ℝ}
    (hf : |μ F| ≤ B) (hx : |μ X| ≤ B)
    (h1 : |cov μ F (fun σ => G σ * X σ)| ≤ D)
    (h2 : |cov μ F G| ≤ D) (h3 : |cov μ G X| ≤ D) :
    |cov μ (fun σ => F σ * G σ) X| ≤ (1+2*B) * D := by
  have he : cov μ (fun σ => F σ * G σ) X =
      cov μ F (fun σ => G σ * X σ) - μ X * cov μ F G + μ F * cov μ G X := by
    unfold cov
    simp only [mul_assoc]
    ring
  have hB := (abs_nonneg _).trans hf
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul, abs_mul]
  have h4 := mul_le_mul hx h2 (abs_nonneg _) hB
  have h5 := mul_le_mul hf h3 (abs_nonneg _) hB
  linarith

lemma shift_covariance {R : ℕ} {v : ℝ} (hv : 0 ≤ v) (T r s a : ℝ) (x : Site) :
    qLines R v T r s a * siteSpinShift R v T r s a x =
      (R:ℝ)^(1/2:ℝ) * (R:ℝ)^(1/8:ℝ) *
        cov (law R v) (disorderObs R (bondsL R T r s a)) (coord x) := by
  have hp := state_disorderObs_pos R hv _ (wellOriented_bondsL R T r s a)
  unfold qLines siteSpinShift cov law E
  rw [state_coord_eq_mLat R hv]
  field_simp [hp.ne']

lemma normalized_cov {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (c d : ℝ)
    {F G : Spins → ℝ} (hf : Local F) (hg : Local G) :
    cov (E β u) (fun σ => c * F σ) (fun σ => d * G σ) =
      c*d*cov (E β u) F G := by
  have sc (a : ℝ) {f : Spins → ℝ} (h : Local f) :
      E β u (fun σ => a * f σ) = a * E β u f := by simpa using affine hβ hu h a 0
  unfold cov
  simp_rw [show ∀ σ, c * F σ * (d * G σ) = c*d*(F σ*G σ) from fun _ => mul_mul_mul_comm _ _ _ _]
  rw [sc _ (hf.prod hg), sc _ hf, sc _ hg]
  ring

end Reflection
end IsingWeakFieldParticles
