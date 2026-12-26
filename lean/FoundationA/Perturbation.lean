-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Tilt
public import FoundationA.Symmetry

/-! Local perturbations of the free and plus states can have either sign. Only the
unperturbed field and couplings need be ferromagnetic. We transfer convergence from
the original law, instead of assuming it in order to differentiate. -/
@[expose] public section
open Filter Topology MeasureTheory
namespace LatticeGibbs
open _root_.LatticeGibbs.Tilt
variable {S : Type*} [DecidableEq S] {J K : S → S → ℝ} {b : Boundary} {h k : S → ℝ}
  {F B : (S → Bool) → ℝ} {t : ℝ}

theorem LocalConvergence.change (hc : LocalConvergence J b h)
    (hΔ : Change J b h K k B t) (hB : Local B) : LocalConvergence K b k := by
  intro f hf
  have ht := tendsto_boxMean_change hc hΔ hB hf
  rwa [state, ht.limUnder_eq]

theorem LocalConvergence.weak [Countable S] (hc : LocalConvergence J b h) :
    IsLimit J b h (limitLaw J b h) ∧ Tendsto (boxLaw J b h) atTop (𝓝 (limitLaw J b h)) := by
  obtain ⟨μ,hμ⟩ := exists_isLimit_of_tendsto (J := J) (b := b) (h := h)
    (fun f hf => ⟨_,hc f hf⟩)
  rw [← hμ.eq_limitLaw]
  exact ⟨hμ,hμ.tendsto_boxLaw⟩

theorem Ferro.local_reweight (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (hΔ : Change J b h K k B t) (hB : Local B) (hf : Local F) :
    state K b k F = tilted (state J b h) B t F :=
  state_change (hJ.localConvergence hh b) ((hJ.localConvergence hh b).change hΔ hB) hΔ hB hf

theorem Ferro.bond_derivative (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) {x y : S} (hxy : x ≠ y) (hf : Local F) (t : ℝ) :
    HasDerivAt (fun u => state (pairAt J x y u) b h F)
      (cov (state (pairAt J x y t) b h) F (bond x y)) t := by
  have hs := boundarySummable_of_ferro hJ b
  have hc := hJ.localConvergence hh b
  exact hasDerivAt_state_pairAt hs hc hxy
    (fun u => hc.change (change_pairAt hs h hxy u) (local_bond x y)) hf t

theorem Ferro.field_derivative (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) (x : S) (hf : Local F) (t : ℝ) :
    HasDerivAt (fun u => state J b (fieldAt h x u) F)
      (cov (state J b (fieldAt h x t)) F (coord x)) t := by
  have hc := hJ.localConvergence hh b
  exact hasDerivAt_state_fieldAt hc x
    (fun u => hc.change (change_fieldAt J b h x u) (coord_local x)) hf t

theorem Ferro.fieldOn_derivative (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) (A : Finset S) (a : S → ℝ) (hf : Local F) (t : ℝ) :
    HasDerivAt (fun u => state J b (fieldOn h A a u) F)
      (∑ x ∈ A, a x * cov (state J b (fieldOn h A a t)) F (coord x)) t := by
  have hc := hJ.localConvergence hh b
  exact hasDerivAt_state_fieldOn hc A a
    (fun u => hc.change (change_fieldOn J b h A a u) (local_fieldObs A a)) hf t

theorem Ferro.log_mgf_derivative (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) (A : Finset S) (a : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (state J b h (fun σ => Real.exp (u * fieldObs A a σ))))
      (state J b (fieldOn h A a t) (fieldObs A a)) t := by
  have hc := hJ.localConvergence hh b
  exact hasDerivAt_log_mgf_fieldOn hc A a t
    (hc.change (change_fieldOn J b h A a t) (local_fieldObs A a))

theorem Ferro.fieldOn_limit [Countable S] (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) (A : Finset S) (a : S → ℝ) (t : ℝ) :
    Tendsto (boxLaw J b (fieldOn h A a t)) atTop (𝓝 (limitLaw J b (fieldOn h A a t))) :=
  ((hJ.localConvergence hh b).change (change_fieldOn J b h A a t) (local_fieldObs A a)).weak.2

theorem Ferro.bond_limit [Countable S] (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (b : Boundary) {x y : S} (hxy : x ≠ y) (t : ℝ) :
    Tendsto (boxLaw (pairAt J x y t) b h) atTop (𝓝 (limitLaw (pairAt J x y t) b h)) :=
  ((hJ.localConvergence hh b).change
    (change_pairAt (boundarySummable_of_ferro hJ b) h hxy t) (local_bond x y)).weak.2

/-- Comparison at a single site, used for the log Laplace transform. -/
theorem state_coord_mono (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, h x ≤ k x)
    (b : Boundary) (x : S) : state J b h (coord x) ≤ state J b k (coord x) := by
  have he : monomial {x} = coord x := by funext σ; simp [monomial]
  rw [← he]
  exact state_monomial_mono hJ hJ (fun _ _ => le_rfl) hh hk b _

/-- The log-mgf slope in a nonnegative local field increment is bounded by the
number of sites times the mean in the corresponding homogeneous field. -/
theorem log_mgf_slope_bound [AddGroup S] (hJ : Ferro J)
    (hinv : ∀ a x y, J (a+x) (a+y) = J x y) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (b : Boundary) (A : Finset S) :
    deriv (fun s : ℝ => Real.log (state J b (fun _ => u)
      (fun σ => Real.exp (s * fieldObs A (fun _ => 1) σ)))) t ≤
      A.card * state J b (fun _ => u+t) (coord 0) := by
  let g := fieldOn (fun _ : S => u) A (fun _ => 1) t
  have hg (z) : 0 ≤ g z := by unfold g fieldOn; split <;> simp [hu, add_nonneg hu ht]
  have hl (z) : g z ≤ u + t := by
    unfold g fieldOn
    split <;> simp [ht]
  rw [(hJ.log_mgf_derivative (fun _ => hu) b A (fun _ => 1) t).deriv]
  unfold fieldObs
  rw [state_sum_mul (hJ.localConvergence hg b) A (fun _ => 1) coord coord_local,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [one_mul]
  have hv := state_translate hJ (add_nonneg hu ht) b hinv x (coord_local 0)
  have he : (fun σ : S → Bool => coord 0 (fun y => σ (x+y))) = coord x := by
    funext σ; simp [coord]
  rw [he] at hv
  exact (state_coord_mono hJ hg hl b x).trans_eq hv

end LatticeGibbs
