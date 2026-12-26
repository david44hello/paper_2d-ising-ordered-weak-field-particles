-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Spectrum
public import IsingWeakFieldParticles.Proofs.Sec3Field
public import IsingWeakFieldParticles.Proofs.Sec3LocalGap

/-! # The disordered pair has an isolated atom at the interface mass -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
open MeasureTheory Set
namespace IsingWeakFieldParticles

/-- Helper: if `E.proj S = ∑ s ∈ F, E.proj {s}` and `A ⊆ S` is disjoint from `F`, then `E.proj A = 0`. -/
theorem proj_eq_zero_of_disjoint_finset {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (E : SpectralFamily 𝔥)
    {S A : Set ℝ} {F : Finset ℝ} (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hAS : A ⊆ S) (hsum : E.proj S = ∑ s ∈ F, E.proj {s}) (hdisj : ∀ s ∈ F, s ∉ A) :
    E.proj A = 0 := by
  have h1 : E.proj A = (E.proj A).comp (E.proj S) := by
    rw [← E.proj_inter _ _ hA hS, Set.inter_eq_left.mpr hAS]
  rw [h1, hsum]
  ext v
  have hsum_apply : ∀ (G : Finset ℝ) (g : ℝ → (𝔥 →L[ℂ] 𝔥)) (w : 𝔥),
      (∑ s ∈ G, g s) w = ∑ s ∈ G, g s w := by
    intro G g w
    classical
    induction G using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [ContinuousLinearMap.comp_apply, hsum_apply, map_sum]
  change ∑ x ∈ F, (E.proj A) ((E.proj {x}) v) = 0
  apply Finset.sum_eq_zero
  intro s hs
  have hinter : A ∩ {s} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxs⟩ =>
    hdisj s hs (by simpa [Set.mem_singleton_iff.mp hxs] using hxA)
  have hcomp : E.proj A (E.proj {s} v) = E.proj (A ∩ {s}) v := by
    rw [E.proj_inter _ _ hA (measurableSet_singleton s)]; rfl
  rw [hcomp, hinter, E.proj_empty]; rfl

/-- A finite spectrum on [0,3a/2] leaves an open interval immediately
above a with zero spectral projection. -/
lemma above_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : SpectralFamily H} {a : ℝ} (ha : 0 < a)
    (hf : HasFinitePointSpectrumOn M (Icc 0 (3*a/2))) :
    ∃ δ : ℝ, 0 < δ ∧ M.proj (Ioo a (a+δ)) = 0 := by
  obtain ⟨F,_,_,hsumF⟩ := hf
  classical
  let F' : Finset ℝ := F.filter (fun s => a < s)
  let δ : ℝ := if hne : F'.Nonempty then min (a / 4) ((F'.min' hne - a) / 2) else a / 4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · have hmem : F'.min' hne ∈ F' := Finset.min'_mem F' hne
      have hgt : a < F'.min' hne := (Finset.mem_filter.mp hmem).2
      exact lt_min (by linarith) (by linarith)
    · linarith
  have hδ_le : δ ≤ a / 4 := by
    dsimp only [δ]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hdisj : ∀ s ∈ F, s ∉ Set.Ioo a (a + δ) := by
    intro s hs hmem
    have hsF' : s ∈ F' := Finset.mem_filter.mpr ⟨hs, hmem.1⟩
    have hne : F'.Nonempty := ⟨s, hsF'⟩
    have hmin : F'.min' hne ≤ s := Finset.min'_le F' s hsF'
    have hδ_le2 : δ ≤ (F'.min' hne - a) / 2 := by
      dsimp only [δ]; split_ifs; exact min_le_right _ _
    have hgt : a < F'.min' hne := (Finset.mem_filter.mp (Finset.min'_mem F' hne)).2
    linarith [hmem.2]
  have hproj_ioo : M.proj (Set.Ioo a (a + δ)) = 0 :=
    proj_eq_zero_of_disjoint_finset M measurableSet_Icc measurableSet_Ioo
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) hsumF hdisj
  exact ⟨δ,hδ_pos,hproj_ioo⟩

namespace Disordered

lemma isolated {ρ : Measure ℝ} (hr : Reconstructed ρ) (hi : Bessel ρ)
    (hz : ρ (Iic 0) = 0) (hl : Leading ρ) :
    ρ (Iio kappa) = 0 ∧ ∃ b : ℝ, kappa < b ∧ ρ.restrict (Ioi kappa) (Iio b) = 0 := by
  obtain ⟨K,iN,iI,iC,M,model,⟨F⟩,hmin,hfin⟩ := hr
  have hproj := LocalGap.projected_gap model (fun _ => le_max_left _ _) le_rfl kpos
    (fun _ _ => ⟨ρ,rfl⟩) (kl_decay hi hz hl)
  have hsub (D : Set ℝ) (hd : MeasurableSet D) (h : D ⊆ Iio kappa) : M.proj D = 0 := by
    rw [← Set.inter_eq_left.mpr h, M.proj_inter _ _ hd measurableSet_Iio,hproj]
    simp
  have hgap : kappa ≤ massGap M := by
    by_contra! hh
    have hd := sub_pos.mpr hh
    apply hmin ((kappa-massGap M)/2) (by linarith)
    exact hsub _ measurableSet_Ioo fun x hx => show x < kappa by linarith [hx.2]
  have hk := kpos
  obtain ⟨δ,hδ,hp⟩ := above_finite hk (hfin _ (by linarith))
  constructor
  · have hm := F.support.1 _ measurableSet_Ioo (show Ioo (0:ℝ) kappa ⊆ Ioi 0 from fun _ h => h.1)
      (hsub _ measurableSet_Ioo Ioo_subset_Iio_self)
    exact measure_mono_null (fun s hs => (le_or_gt s 0).imp_right (fun h => ⟨h,hs⟩))
      (measure_union_null hz hm)
  · refine ⟨kappa+δ,by linarith,?_⟩
    rw [Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio]
    exact F.support.1 _ measurableSet_Ioo (fun _ h => hk.trans h.1) hp

end Disordered

namespace PublishedTrialInputs
open Disordered
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (inp : PublishedTrialInputs H)

lemma isolation :
    inp.disMeasure (Iio kappa) = 0 ∧ ∃ b : ℝ, kappa < b ∧ inp.aTildeRho (Iio b) = 0 :=
  isolated inp.dis_model inp.dis_bessel inp.dis_zero inp.dis_leading

def aKappaPrime := Classical.choose inp.isolation.2

lemma aKappaPrime_gt : kappa < inp.aKappaPrime := (Classical.choose_spec inp.isolation.2).1
lemma aTildeRho_supp : inp.aTildeRho (Iio inp.aKappaPrime) = 0 :=
  (Classical.choose_spec inp.isolation.2).2

lemma aZ_eq : inp.aZ = 2 * M0^2 :=
  residue inp.dis_bessel inp.isolation.1 inp.dis_leading inp.aKappaPrime_gt inp.aTildeRho_supp

lemma aTildeRho_fin : Integrable (fun s => Real.exp (-s) / s) inp.aTildeRho :=
  tail_finite inp.dis_bessel
lemma aTildeRho_bessel (r : ℝ) (hr : 0 < r) :
    Integrable (fun s => (1/(2*Real.pi))*besselK0 (s*r)) inp.aTildeRho :=
  (inp.dis_bessel r hr).restrict

lemma pair_spectrum (t y : ℝ) (hr : 0 < Real.sqrt (t^2 + y^2)) :
    klTransform inp.disMeasure (Real.sqrt (t^2+y^2)) = aLimitFromSpectral inp.aZ inp.aTildeRho t y :=
  kl_split inp.dis_bessel inp.isolation.1 hr

end PublishedTrialInputs
end IsingWeakFieldParticles
