-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
-- Adapted from CriticalGlauber local laws.
public import FoundationA.Local
public import FoundationA.Volume

/-! Thermodynamic limits. No assumption on the plus magnetization is needed.
Uniqueness refers to the weak limit along this particular boundary prescription. -/
@[expose] public section

open Filter Topology MeasureTheory

noncomputable section

namespace LatticeGibbs

variable {S : Type*}

theorem local_const (c : ℝ) : Local (S := S) (fun _ => c) :=
  ⟨∅, fun _ _ _ => rfl⟩

theorem Local.exists_bound {F : (S → Bool) → ℝ} (hF : Local F) :
    ∃ M : ℝ, ∀ σ, |F σ| ≤ M := by
  classical
  obtain ⟨A, hA⟩ := hF
  refine ⟨∑ ξ : A → Bool, |F (extend A ξ)|, fun σ => ?_⟩
  have he : F σ = F (extend A fun v => σ v) :=
    hA σ _ fun x hx => by simp [extend, hx]
  rw [he]
  exact Finset.single_le_sum (f := fun ξ => |F (extend A ξ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

theorem Local.continuous {F : (S → Bool) → ℝ} (hF : Local F) : Continuous F := by
  classical
  obtain ⟨A, hA⟩ := hF
  have he : F = (fun ξ : A → Bool => F (extend A ξ)) ∘
      (fun (σ : S → Bool) (v : A) => σ v) := by
    funext σ
    exact hA σ _ fun x hx => by simp [extend, hx]
  rw [he]
  exact continuous_of_discreteTopology.comp (by fun_prop)

theorem Local.integrable [Countable S] {F : (S → Bool) → ℝ} (hF : Local F)
    (μ : Measure (S → Bool)) [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact Integrable.of_bound hF.continuous.aestronglyMeasurable M (Eventually.of_forall hM)

open MeasureTheory.Measure MeasurableSpace ProbabilityTheory Set in
theorem law_ext_of_local {μ ν : ProbabilityMeasure (S → Bool)}
    (h : ∀ F, Local F → ∫ σ, F σ ∂(μ : Measure (S → Bool))
      = ∫ σ, F σ ∂(ν : Measure (S → Bool))) : μ = ν := by
  classical
  apply Subtype.ext
  change (μ : Measure (S → Bool)) = (ν : Measure (S → Bool))
  refine ext_of_generate_finite (measurableCylinders fun _ : S => Bool)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (fun E hE => ?_) (by simp)
  obtain ⟨A, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hE
  have hmeas : MeasurableSet (cylinder (α := fun _ : S => Bool) A B) :=
    .cylinder A hB
  have hloc : Local ((cylinder (α := fun _ : S => Bool) A B).indicator
      (fun _ => (1 : ℝ))) := by
    refine ⟨A, fun σ τ hστ => ?_⟩
    have hr : A.restrict σ = A.restrict τ := funext fun x => hστ x x.2
    have hm : σ ∈ cylinder (α := fun _ : S => Bool) A B ↔
        τ ∈ cylinder (α := fun _ : S => Bool) A B := by
      change A.restrict σ ∈ B ↔ A.restrict τ ∈ B
      rw [hr]
    simp only [Set.indicator, hm]
  have he := h _ hloc
  simp only [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one] at he
  exact (ENNReal.ofReal_toReal (measure_ne_top (μ : Measure (S → Bool)) _)).symm.trans
    ((congrArg ENNReal.ofReal he).trans
      (ENNReal.ofReal_toReal (measure_ne_top (ν : Measure (S → Bool)) _)))

theorem Local.tendsto_integral [Countable S] {F : (S → Bool) → ℝ} (hF : Local F)
    {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure (S → Bool)}
    {μ : ProbabilityMeasure (S → Bool)} (hP : Tendsto P l (𝓝 μ)) :
    Tendsto (fun i => ∫ σ, F σ ∂(P i : Measure (S → Bool))) l
      (𝓝 (∫ σ, F σ ∂(μ : Measure (S → Bool)))) := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  let Fb : BoundedContinuousFunction (S → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hF.continuous M hM
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) Fb

theorem tendsto_iff_forall_local [Countable S] {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (S → Bool)} {μ : ProbabilityMeasure (S → Bool)} :
    Tendsto P l (𝓝 μ) ↔
      ∀ F, Local F → Tendsto (fun i => ∫ σ, F σ ∂(P i : Measure (S → Bool))) l
        (𝓝 (∫ σ, F σ ∂(μ : Measure (S → Bool)))) := by
  constructor
  · exact fun h F hF => hF.tendsto_integral h
  · intro h
    refine tendsto_nhds_of_unique_mapClusterPt fun ν hν =>
      law_ext_of_local fun F hF => ?_
    obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hν
    exact tendsto_nhds_unique (hF.tendsto_integral hlim) ((h F hF).mono_left hU)

variable [DecidableEq S]

theorem isProbabilityMeasure_boxSum (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (Λ : Finset S) :
    IsProbabilityMeasure (∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (boxJ J Λ) (boxField J b h Λ) σ /
        partitionFn (boxJ J Λ) (boxField J b h Λ)) •
      Measure.dirac (extend Λ σ)) := by
  refine ⟨?_⟩
  have hZ := partitionFn_pos (boxJ J Λ) (boxField J b h Λ)
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ =>
    div_nonneg (weight_pos (boxJ J Λ) (boxField J b h Λ) σ).le hZ.le,
    ← Finset.sum_div]
  change ENNReal.ofReal (partitionFn (boxJ J Λ) (boxField J b h Λ) /
    partitionFn (boxJ J Λ) (boxField J b h Λ)) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

def boxLaw (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S) :
    ProbabilityMeasure (S → Bool) :=
  ⟨∑ σ : Λ → Bool,
      ENNReal.ofReal (weight (boxJ J Λ) (boxField J b h Λ) σ /
        partitionFn (boxJ J Λ) (boxField J b h Λ)) •
      Measure.dirac (extend Λ σ),
    isProbabilityMeasure_boxSum J b h Λ⟩

theorem boxMean_eq_integral [Countable S] (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (Λ : Finset S) (F : (S → Bool) → ℝ) :
    boxMean J b h Λ F = ∫ σ, F σ ∂(boxLaw J b h Λ : Measure (S → Bool)) := by
  classical
  let K := boxJ J Λ
  let g := boxField J b h Λ
  let m : (Λ → Bool) → Measure (S → Bool) := fun σ =>
    ENNReal.ofReal (weight K g σ / partitionFn K g) • Measure.dirac (extend Λ σ)
  have hint (σ : Λ → Bool) : Integrable F (m σ) := by
    unfold m
    apply Integrable.smul_measure
    · apply integrable_dirac; simp
    · exact ENNReal.ofReal_ne_top
  have hsum (s : Finset (Λ → Bool)) :
      Integrable F (∑ σ ∈ s, m σ) ∧
      (∫ ω, F ω ∂(∑ σ ∈ s, m σ)) = ∑ σ ∈ s, ∫ ω, F ω ∂m σ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert σ s hσ ih =>
      simp only [Finset.sum_insert hσ]
      refine ⟨(hint σ).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hint σ) ih.1, ih.2]
  change (∑ σ : Λ → Bool, weight K g σ * F (extend Λ σ)) / partitionFn K g =
    ∫ ω, F ω ∂(∑ σ : Λ → Bool, m σ)
  rw [(hsum Finset.univ).2, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp := div_nonneg (weight_pos K g σ).le (partitionFn_pos K g).le
  simp only [m, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp, smul_eq_mul]
  ring

theorem abs_boxMean_le (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    {F : (S → Bool) → ℝ} {M : ℝ} (hF : ∀ σ, |F σ| ≤ M) :
    |boxMean J b h Λ F| ≤ M :=
  abs_gibbsMean_le (boxJ J Λ) (boxField J b h Λ) (fun σ => F (extend Λ σ)) M
    (fun σ => hF (extend Λ σ))

theorem boxMean_add (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    (F G : (S → Bool) → ℝ) :
    boxMean J b h Λ (fun σ => F σ + G σ) =
      boxMean J b h Λ F + boxMean J b h Λ G := by
  simp only [boxMean, gibbsMean, mul_add, Finset.sum_add_distrib, add_div]

theorem boxMean_const_mul (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    (c : ℝ) (F : (S → Bool) → ℝ) :
    boxMean J b h Λ (fun σ => c * F σ) = c * boxMean J b h Λ F :=
  gibbsMean_const_mul (boxJ J Λ) (boxField J b h Λ) c (fun σ => F (extend Λ σ))

variable {J : S → S → ℝ} {b : Boundary} {h : S → ℝ}

theorem IsLimit.unique {μ ν : ProbabilityMeasure (S → Bool)}
    (hμ : IsLimit J b h μ) (hν : IsLimit J b h ν) : μ = ν :=
  law_ext_of_local fun F hF => tendsto_nhds_unique (hμ F hF) (hν F hF)

theorem IsLimit.state_eq_integral {μ : ProbabilityMeasure (S → Bool)}
    (hμ : IsLimit J b h μ) {F : (S → Bool) → ℝ} (hF : Local F) :
    state J b h F = ∫ σ, F σ ∂(μ : Measure (S → Bool)) :=
  (hμ F hF).limUnder_eq

theorem IsLimit.tendsto_state {μ : ProbabilityMeasure (S → Bool)}
    (hμ : IsLimit J b h μ) {F : (S → Bool) → ℝ} (hF : Local F) :
    Tendsto (fun Λ => boxMean J b h Λ F) atTop (𝓝 (state J b h F)) := by
  rw [hμ.state_eq_integral hF]
  exact hμ F hF

theorem isLimit_iff_tendsto_boxLaw [Countable S] {μ : ProbabilityMeasure (S → Bool)} :
    IsLimit J b h μ ↔ Tendsto (boxLaw J b h) atTop (𝓝 μ) := by
  rw [tendsto_iff_forall_local]
  simp only [IsLimit, boxMean_eq_integral]

theorem IsLimit.tendsto_boxLaw [Countable S] {μ : ProbabilityMeasure (S → Bool)}
    (hμ : IsLimit J b h μ) : Tendsto (boxLaw J b h) atTop (𝓝 μ) :=
  isLimit_iff_tendsto_boxLaw.mp hμ

theorem tendsto_boxLaw_of_limit [Countable S] {μ : ProbabilityMeasure (S → Bool)}
    (hμ : IsLimit J b h μ) {ι : Type*} {l : Filter ι} {Λ : ι → Finset S}
    (hΛ : Tendsto Λ l atTop) :
    Tendsto (fun i => boxLaw J b h (Λ i)) l (𝓝 μ) :=
  hμ.tendsto_boxLaw.comp hΛ

theorem exists_isLimit_of_tendsto [Countable S]
    (hlim : ∀ F, Local F →
      ∃ a : ℝ, Tendsto (fun Λ => boxMean J b h Λ F) atTop (𝓝 a)) :
    ∃ μ : ProbabilityMeasure (S → Bool), IsLimit J b h μ := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace
    (Filter.map (boxLaw J b h) atTop)
  obtain ⟨U, hU, hconv⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  refine ⟨μ, fun F hF => ?_⟩
  obtain ⟨a, ha⟩ := hlim F hF
  have hU' : Tendsto (fun Λ => boxMean J b h Λ F) U
      (𝓝 (∫ σ, F σ ∂(μ : Measure (S → Bool)))) :=
    (hF.tendsto_integral hconv).congr fun Λ => (boxMean_eq_integral J b h Λ F).symm
  rwa [tendsto_nhds_unique hU' (ha.mono_left hU)]


theorem Ferro.localConvergence (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) :
    LocalConvergence J b h := by
  refine convergence_of_volume_order J b h ?_
  intro A Λ Δ hA hs
  cases b with
  | free => exact free_mono hJ hh hA hs
  | plus => exact plus_anti hJ hh hs

theorem tendsto_boxMean (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {F : (S → Bool) → ℝ} (hF : Local F) :
    Tendsto (fun Λ => boxMean J b h Λ F) atTop (𝓝 (state J b h F)) :=
  hJ.localConvergence hh b F hF

theorem tendsto_boxMean_of_exhaustion (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset S} (hex : ∀ A, ∀ᶠ i in l, A ⊆ Λ i)
    {F : (S → Bool) → ℝ} (hF : Local F) :
    Tendsto (fun i => boxMean J b h (Λ i) F) l (𝓝 (state J b h F)) :=
  (hJ.localConvergence hh b).exhaustion hex hF

section Weak

variable [Countable S]

theorem exists_limit_law (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) :
    ∃ μ : ProbabilityMeasure (S → Bool), IsLimit J b h μ :=
  exists_isLimit_of_tendsto fun _ hF => ⟨_, tendsto_boxMean hJ hh b hF⟩

theorem exists_unique_isLimit (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) :
    ∃! μ : ProbabilityMeasure (S → Bool), IsLimit J b h μ := by
  obtain ⟨μ, hμ⟩ := exists_limit_law hJ hh b
  exact ⟨μ, hμ, fun ν hν => hν.unique hμ⟩

def limitLaw (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) :
    ProbabilityMeasure (S → Bool) :=
  letI : Nonempty (ProbabilityMeasure (S → Bool)) := ⟨boxLaw J b h ∅⟩
  limUnder atTop (boxLaw J b h)

theorem IsLimit.eq_limitLaw {μ : ProbabilityMeasure (S → Bool)}
    (hμ : IsLimit J b h μ) : μ = limitLaw J b h := by
  let _ : Nonempty (ProbabilityMeasure (S → Bool)) := ⟨boxLaw J b h ∅⟩
  exact hμ.tendsto_boxLaw.limUnder_eq.symm

theorem isLimit_limitLaw (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) :
    IsLimit J b h (limitLaw J b h) := by
  obtain ⟨μ, hμ⟩ := exists_limit_law hJ hh b
  rw [← hμ.eq_limitLaw]
  exact hμ

theorem tendsto_boxLaw (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) :
    Tendsto (boxLaw J b h) atTop (𝓝 (limitLaw J b h)) :=
  (isLimit_limitLaw hJ hh b).tendsto_boxLaw

theorem tendsto_boxLaw_of_exhaustion (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {ι : Type*} {l : Filter ι} {Λ : ι → Finset S}
    (hΛ : ∀ A : Finset S, ∀ᶠ i in l, A ⊆ Λ i) :
    Tendsto (fun i => boxLaw J b h (Λ i)) l (𝓝 (limitLaw J b h)) := by
  apply tendsto_boxLaw_of_limit (isLimit_limitLaw hJ hh b)
  exact tendsto_atTop.2 hΛ

theorem state_eq_integral (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    {F : (S → Bool) → ℝ} (hF : Local F) :
    state J b h F = ∫ σ, F σ ∂(limitLaw J b h : Measure (S → Bool)) :=
  (isLimit_limitLaw hJ hh b).state_eq_integral hF

end Weak

end LatticeGibbs

end
