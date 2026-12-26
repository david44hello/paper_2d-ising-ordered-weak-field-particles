-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Dual
public import IsingWeakFieldParticles.Proofs.Sec4Schur
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The trial-state limit, rounding and polarization on a finite family -/
@[expose] public section
open MeasureTheory Filter Set Topology
noncomputable section
namespace IsingWeakFieldParticles.TrialCells

lemma cutLo_cell (R : ℕ) (r : ℝ) :
    cutLo R r = -(⌊r * (R : ℝ)⌋ / 2) := by
  unfold cutLo
  rw [show -r / 2 * (R : ℝ) = -(r * (R : ℝ) / (2 : ℕ)) by push_cast; ring,
    Int.ceil_neg, Int.floor_div_natCast]
  norm_num

lemma cuts_constant {R : ℕ} {r s : ℝ} (h : ⌊r * (R : ℝ)⌋ = ⌊s * (R : ℝ)⌋) :
    cutLo R r = cutLo R s ∧ cutHi R r = cutHi R s := by
  simp [cutHi, cutLo_cell, h]

lemma trial_cell {R : ℕ} {r s r' s' a b : ℝ}
    (h : ⌊r * (R : ℝ)⌋ = ⌊s * (R : ℝ)⌋)
    (h' : ⌊r' * (R : ℝ)⌋ = ⌊s' * (R : ℝ)⌋)
    (hab : ⌊a * (R : ℝ)⌋ = ⌊b * (R : ℝ)⌋) (T u : ℝ) :
    qTrapezoid R u T r r' a - dSingle R u r * dSingle R u r' =
    qTrapezoid R u T s s' b - dSingle R u s * dSingle R u s' := by
  obtain ⟨hl, hh⟩ := cuts_constant h
  obtain ⟨hl', hh'⟩ := cuts_constant h'
  simp only [qTrapezoid, dSingle, bondsI, bondsJ, hl, hh, hl', hh', hab]

def cell (R : ℕ) (n : ℤ) := Ico (mesh R n) (mesh R (n + 1))
def radius (R : ℕ) (x : ℝ) := mesh R ⌊x * R⌋

lemma cell_iff {R : ℕ} (hR : 0 < R) {n : ℤ} {x : ℝ} :
    x ∈ cell R n ↔ ⌊x * R⌋ = n := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  simp only [cell, mesh, mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp, Int.floor_eq_iff, Int.cast_add, Int.cast_one]

lemma cell_integral {R : ℕ} (hR : 0 < R) (n : ℤ) (z : ℂ) :
    ∫ _ in cell R n, z = (R : ℂ)⁻¹ * z := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  have width : mesh R (n + 1) - mesh R n = (R : ℝ)⁻¹ := by
    unfold mesh
    push_cast
    ring
  rw [setIntegral_const, Complex.real_smul, Measure.real_def, cell, Real.volume_Ico,
      width, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rfl

/-- The radius interval [1,L) is a disjoint union of whole cells. -/
lemma sum_cells {R L : ℕ} (hR : 0 < R) (F : ℤ → ℂ) :
    (∫ x in Ico (1 : ℝ) (L : ℝ), F ⌊x * R⌋) =
      (R : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (R : ℤ) (L * (R : ℤ)), F n := by
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  let s := Finset.Ico (R : ℤ) (L * (R : ℤ))
  have hU : Ico (1 : ℝ) (L : ℝ) = ⋃ n ∈ s, cell R n := by
    ext x
    have hf : (∃ n ∈ s, ⌊x * R⌋ = n) ↔ ⌊x * R⌋ ∈ s :=
      ⟨fun ⟨n, hn, he⟩ => he.symm ▸ hn, fun h => ⟨_,h,rfl⟩⟩
    simp only [mem_Ico, Set.mem_iUnion, cell_iff hR, exists_prop]
    rw [hf, Finset.mem_Ico]
    rw [Int.le_floor, Int.floor_lt]
    push_cast
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1,h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hd : Set.PairwiseDisjoint (↑s : Set ℤ) (cell R) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (((cell_iff hR).mp hi).symm.trans ((cell_iff hR).mp hj))
  have heq (n : ℤ) : Set.EqOn (fun x : ℝ => F ⌊x * R⌋) (fun _ => F n) (cell R n) :=
    fun _ h => congrArg F ((cell_iff hR).mp h)
  have hi (n : ℤ) : IntegrableOn (fun x : ℝ => F ⌊x * R⌋) (cell R n) volume :=
    (integrableOn_const (measure_Ico_lt_top.ne)).congr_fun (heq n).symm measurableSet_Ico
  have hm (n : ℤ) : MeasurableSet (cell R n) := measurableSet_Ico
  rw [hU, integral_biUnion_finset s (fun n _ => hm n) hd (fun i _ => hi i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [setIntegral_congr_fun (hm n) (heq n), cell_integral hR]

lemma radius_floor {R : ℕ} (hR : 0 < R) (x : ℝ) :
    ⌊radius R x * R⌋ = ⌊x * R⌋ := by
  have hn : (R : ℝ) ≠ 0 := by positivity
  unfold radius mesh
  rw [div_mul_cancel₀ _ hn, Int.floor_intCast]

lemma lattice_sum {R L : ℕ} (hR : 0 < R) (f g : ℝ → ℂ) (u T a : ℝ) :
    (∫ r in Ico (1 : ℝ) (L : ℝ), ∫ s in Ico (1 : ℝ) (L : ℝ),
      starRingEnd ℂ (f (radius R r)) * g (radius R s) * kernel R u T a r s) =
    (R : ℂ)⁻¹ ^ 2 * ∑ i ∈ Finset.Ico (R : ℤ) (L * (R : ℤ)),
      ∑ j ∈ Finset.Ico (R : ℤ) (L * (R : ℤ)),
        starRingEnd ℂ (f (mesh R i)) * g (mesh R j) *
          kernel R u T a (mesh R i) (mesh R j) := by
  let F := fun i j => starRingEnd ℂ (f (mesh R i)) * g (mesh R j) *
    kernel R u T a (mesh R i) (mesh R j)
  have hK (r s : ℝ) : kernel R u T a r s = kernel R u T a (radius R r) (radius R s) :=
    congrArg Complex.ofReal (trial_cell (radius_floor hR r).symm
      (radius_floor hR s).symm rfl T u)
  calc
    _ = ∫ r in Ico (1 : ℝ) (L : ℝ), ∫ s in Ico (1 : ℝ) (L : ℝ),
        F ⌊r * R⌋ ⌊s * R⌋ := by
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [hK r s]
      rfl
    _ = _ := by
      rw [sum_cells (L := L) hR (fun i => ∫ s in Ico (1 : ℝ) (L : ℝ), F i ⌊s * R⌋)]
      simp_rw [sum_cells (L := L) hR (F _)]
      rw [← Finset.mul_sum, ← mul_assoc, ← sq]

lemma radius_limit (x : ℝ) : Tendsto (fun R : ℕ => radius R x) atTop (𝓝 x) := by
  have hinv : Tendsto (fun R : ℕ => (R : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hinv)
    (tendsto_const_nhds (x := x)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with R hR
    have hp : 0 < (R : ℝ) := by positivity
    dsimp [radius, mesh]
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith [Int.lt_floor_add_one (x * R)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with R hR
    exact (div_le_iff₀ (by positivity : 0 < (R : ℝ))).mpr (Int.floor_le (x * R))

lemma radius_measurable (R : ℕ) : Measurable (radius R) :=
  (measurable_of_countable (mesh R)).comp (Int.measurable_floor.comp (measurable_id.mul_const (R : ℝ)))

lemma kernel_measurable (R : ℕ) (u T a : ℝ) :
    Measurable (fun q : ℝ × ℝ => kernel R u T a q.1 q.2) := by
  exact Complex.continuous_ofReal.measurable.comp
    ((measurable_qTrapezoid_comp R u T measurable_fst measurable_snd
      (measurable_const (a := a))).sub
        (((measurable_dSingle R u).comp measurable_fst).mul ((measurable_dSingle R u).comp measurable_snd)))

/-- With no convergence assumption on the kernels, a common bound on the compact
square allows us to replace sampled tests by continuous tests. -/
lemma replace_samples (μ : Measure ℝ) [IsFiniteMeasure μ] (F : ℝ × ℝ → ℂ)
    (hc : Continuous F) {M : ℝ} (hb : ∀ q, ‖F q‖ ≤ M)
    (u T a : ℝ) {C : ℝ}
    (hK : ∀ᶠ R : ℕ in atTop, ∀ᵐ q : ℝ × ℝ ∂(μ.prod μ), ‖kernel R u T a q.1 q.2‖ ≤ C) :
    Tendsto (fun R : ℕ =>
        (∫ x, ∫ y, F (x,y) * kernel R u T a x y ∂μ ∂μ) -
        (∫ x, ∫ y, F (radius R x, radius R y) * kernel R u T a x y ∂μ ∂μ))
      atTop (𝓝 0) := by
  let K := fun R (q : ℝ × ℝ) => kernel R u T a q.1 q.2
  let G := fun R (q : ℝ × ℝ) => F (radius R q.1, radius R q.2)
  have hG (R : ℕ) : Measurable (G R) :=
    hc.measurable.comp (((radius_measurable R).comp measurable_fst).prodMk
      ((radius_measurable R).comp measurable_snd))
  have h0 (q : ℝ × ℝ) : Tendsto (fun R => F q - G R q) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R => G R q) atTop (𝓝 (F q)) :=
      (hc.tendsto q).comp ((radius_limit q.1).prodMk_nhds (radius_limit q.2))
    simpa using (tendsto_const_nhds (x := F q)).sub hlim
  have hlim : Tendsto (fun R : ℕ => ∫ q : ℝ × ℝ, (F q - G R q) * K R q ∂μ.prod μ)
      atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℂ) ∂μ.prod μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (M + M) * C)
      (Eventually.of_forall fun R =>
        ((hc.measurable.sub (hG R)).mul (kernel_measurable R u T a)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hK] with R hk
      filter_upwards [hk] with q hq
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hb q) (hb _))) hq
        (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans (hb q)) ((norm_nonneg _).trans (hb q)))
    · obtain ⟨N,hN⟩ := eventually_atTop.mp hK
      filter_upwards [ae_all_iff.mpr (fun i : {k : ℕ // N ≤ k} => hN i i.property)] with q hq
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using (h0 q).norm.mul_const C)
      filter_upwards [eventually_ge_atTop N] with R hR
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hq ⟨R,hR⟩) (norm_nonneg _)
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hK] with R hk
  have hi (J : ℝ × ℝ → ℂ) (hj : Measurable J) (hbj : ∀ q, ‖J q‖ ≤ M) :
      Integrable (fun q => J q * K R q) (μ.prod μ) := by
    refine (integrable_const (M * C)).mono'
      (hj.mul (kernel_measurable R u T a)).aestronglyMeasurable ?_
    filter_upwards [hk] with q hq
    rw [norm_mul]
    exact mul_le_mul (hbj q) hq (norm_nonneg _) ((norm_nonneg _).trans (hb q))
  have hiF := hi F hc.measurable hb
  have hiG := hi (G R) (hG R) (fun _ => hb _)
  simp only [sub_mul]
  rw [integral_sub hiF hiG, integral_prod _ hiF, integral_prod _ hiG]

lemma bound_test {r0 r1 : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ r, r ∉ Icc r0 r1 → f r = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc r0 r1) hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases h : x ∈ Icc r0 r1
  · exact (hM x h).trans (le_max_left _ _)
  · rw [hs x h, norm_zero]; exact le_max_right _ _

lemma restrict_tests {r0 r1 : ℝ} {f g : ℝ → ℂ} {L : ℕ}
    (hr : 1 ≤ r0) (hL : r1 < (L : ℝ))
    (hs : ∀ r, r ∉ Icc r0 r1 → f r = 0) (ht : ∀ r, r ∉ Icc r0 r1 → g r = 0)
    (K : ℝ → ℝ → ℂ) :
    (∫ r in Ico (1 : ℝ) (L : ℝ), ∫ s in Ico (1 : ℝ) (L : ℝ),
      starRingEnd ℂ (f r) * g s * K r s) =
    (∫ r in Icc r0 r1, ∫ s in Icc r0 r1, starRingEnd ℂ (f r) * g s * K r s) := by
  have hin : Icc r0 r1 ⊆ Ico (1 : ℝ) (L : ℝ) :=
    fun _ h => ⟨hr.trans h.1, h.2.trans_lt hL⟩
  have he (S : Set ℝ) (h : Icc r0 r1 ⊆ S) :
      (∫ r in S, ∫ s in S, starRingEnd ℂ (f r) * g s * K r s) =
      (∫ r, ∫ s, starRingEnd ℂ (f r) * g s * K r s) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun r hr => by simp [hs r (mt (@h r) hr)])]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs' => by
      simp [ht s (mt (@h s) hs')])
  exact (he _ hin).trans (he _ Set.Subset.rfl).symm

theorem trial_limit_of_sum {r0 r1 u T a : ℝ} {f g : ℝ → ℂ} {L : ℕ}
    (hr : 1 ≤ r0) (hL : r1 < (L : ℝ))
    (hf : Continuous f) (hs : ∀ r, r ∉ Icc r0 r1 → f r = 0)
    (hg : Continuous g) (ht : ∀ r, r ∉ Icc r0 r1 → g r = 0)
    {C : ℝ} (hK : ∀ᶠ R : ℕ in atTop, ∀ r ∈ Icc (1 : ℝ) (L : ℝ),
      ∀ s ∈ Icc (1 : ℝ) (L : ℝ), ‖kernel R u T a r s‖ ≤ C)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {z : ℂ}
    (hz : Tendsto (fun k => latticeTrial (R k) L f g u T a) atTop (𝓝 z)) :
    Tendsto (fun k => ∫ r in Icc r0 r1, ∫ s in Icc r0 r1,
      starRingEnd ℂ (f r) * g s * kernel (R k) u T a r s) atTop (𝓝 z) := by
  let μ := volume.restrict (Ico (1 : ℝ) (L : ℝ))
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  let F := fun q : ℝ × ℝ => starRingEnd ℂ (f q.1) * g q.2
  have hFc : Continuous F := ((Complex.continuous_conj.comp hf).comp continuous_fst).mul
    (hg.comp continuous_snd)
  obtain ⟨M, hM, hMf⟩ := bound_test hf hs
  obtain ⟨N, _, hNg⟩ := bound_test hg ht
  have hFb (q) : ‖F q‖ ≤ M * N := by
    dsimp [F]
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hMf _) (hNg _) (norm_nonneg _) hM
  have hk : ∀ᶠ n : ℕ in atTop, ∀ᵐ q : ℝ × ℝ ∂μ.prod μ, ‖kernel n u T a q.1 q.2‖ ≤ C := by
    filter_upwards [hK] with n hn
    have hm : ∀ᵐ x ∂μ, x ∈ Icc (1 : ℝ) (L : ℝ) :=
      (ae_restrict_mem measurableSet_Ico).mono fun _ hx => Ico_subset_Icc_self hx
    filter_upwards [ae_prod_and hm hm] with q hq
    exact hn q.1 hq.1 q.2 hq.2
  have hsum := ((replace_samples μ F hFc hFb u T a hk).comp hR).add hz
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with k hk'
  dsimp only [Function.comp, F, μ, latticeTrial]
  rw [← lattice_sum (L := L) hk', sub_add_cancel, restrict_tests hr hL hs ht]

lemma kernel_bound {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (u T a r s : ℝ),
      0 ≤ u → 2 ≤ T → 1 ≤ r → 1 ≤ s → ‖kernel R u T a r s‖ ≤ C := by
  obtain ⟨B, c, hB, hc, hdecay⟩ := aLat_decay_thm inp
  refine ⟨4 * B ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hdecay] with R hR hdec u T a r s hu hT hr hs
  have hsample (t y x b : ℝ) (h : (1/2 : ℝ) ≤ Real.sqrt (t ^ 2 + y ^ 2)) :
      dualSample inp.dualPair R t y x b ∈ Icc (0 : ℝ) B := by
    obtain ⟨h0, h1⟩ := hdec t y x b h
    exact ⟨h0, h1.trans (mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))))⟩
  have hcross (y x : ℝ) := hsample T y x a (by
    calc (1/2 : ℝ) ≤ T := by linarith
      _ = Real.sqrt (T ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hside (y : ℝ) (hy : 1 ≤ y) := hsample 0 y (-y / 2) 0 (by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith)]
    linarith)
  have prod_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) B) (hy : y ∈ Icc (0 : ℝ) B) : x*y ≤ B^2 :=
    (mul_le_mul hx.2 hy.2 hy.1 hB.le).trans_eq (sq B).symm
  have hD (y : ℝ) (hy : 1 ≤ y) : dSingle R u y ∈ Icc (0 : ℝ) B :=
    let h := dSingle_le_aLat_thm inp R u y hR hu hy
    ⟨h.1, h.2.trans (hside y hy).2⟩
  have q := qTrapezoid_le_zero_thm R hu T r s a
  have p := (inp.lebowitz_four_bound R T r s a hR (by linarith only [hT]) hr hs).2
  unfold kernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hp := prod_le (hD r hr) (hD s hs)
  have hn := mul_nonneg (hD r hr).1 (hD s hs).1
  constructor
  · linarith [sq_nonneg B]
  · linarith [prod_le (hside r hr) (hside s hs), sq_nonneg B,
      prod_le (hcross (a - (s - r)/2) (-r/2)) (hcross (a + (s - r)/2) (r/2)),
      prod_le (hcross (a + (s + r)/2) (-r/2)) (hcross (a - (s + r)/2) (r/2))]

theorem trial_limit {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {r0 r1 u T : ℝ} {f g : ℝ → ℂ} {L : ℕ}
    (hu : 0 < u) (hT : 2 ≤ T) (hr : 1 ≤ r0) (hL : r1 < (L : ℝ))
    (hf : Continuous f) (hs : ∀ r, r ∉ Icc r0 r1 → f r = 0)
    (hg : Continuous g) (ht : ∀ r, r ∉ Icc r0 r1 → g r = 0)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {corr : ℝ → ℂ}
    (hz : ∀ a, Tendsto (fun k => latticeTrial (R k) L f g u T a) atTop (𝓝 (corr a))) :
    ∀ a, Tendsto (fun k => ∫ r in Icc r0 r1, ∫ s in Icc r0 r1,
      starRingEnd ℂ (f r) * g s * kernel (R k) u T a r s) atTop (𝓝 (corr a)) := by
  obtain ⟨C,_,hC⟩ := kernel_bound inp
  intro a
  refine trial_limit_of_sum hr hL hf hs hg ht (C := C) ?_ hR (hz a)
  filter_upwards [hC] with n hn r hr' s hs'
  exact hn u T a r s hu.le hT hr'.1 hs'.1

lemma lattice_sum_left (R L : ℕ) (u T a : ℝ) {n : ℕ}
    (f : Fin n → ℝ → ℂ) (c : Fin n → ℂ) (g : ℝ → ℂ) :
    latticeTrial R L (fun x => ∑ i, c i * f i x) g u T a =
    ∑ i, starRingEnd ℂ (c i) * latticeTrial R L (f i) g u T a := by
  let J := Finset.Ico (R : ℤ) (L * (R : ℤ))
  unfold latticeTrial
  simp only [map_sum, map_mul, Finset.sum_mul]
  have swap (H : ℤ → ℤ → Fin n → ℂ) :
      (∑ i ∈ J, ∑ j ∈ J, ∑ k, H i j k) = ∑ k, ∑ i ∈ J, ∑ j ∈ J, H i j k := by
    simp_rw [show ∀ i, (∑ j ∈ J, ∑ k, H i j k) = ∑ k, ∑ j ∈ J, H i j k from
      fun _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (starRingEnd ℂ (c i)), Finset.mul_sum (a := starRingEnd ℂ (c i))]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma lattice_sum_right (R L : ℕ) (u T a : ℝ) {n : ℕ}
    (f : ℝ → ℂ) (c : Fin n → ℂ) (g : Fin n → ℝ → ℂ) :
    latticeTrial R L f (fun x => ∑ i, c i * g i x) u T a =
    ∑ i, c i * latticeTrial R L f (g i) u T a := by
  let J := Finset.Ico (R : ℤ) (L * (R : ℤ))
  unfold latticeTrial
  simp only [Finset.mul_sum, Finset.sum_mul]
  let H := fun i j k => (R : ℂ)⁻¹ ^ 2 * (starRingEnd ℂ (f (mesh R i)) *
    (c k * g k (mesh R j)) * kernel R u T a (mesh R i) (mesh R j))
  change (∑ i ∈ J, ∑ j ∈ J, ∑ k, H i j k) = _
  simp_rw [show ∀ i, (∑ j ∈ J, ∑ k, H i j k) = ∑ k, ∑ j ∈ J, H i j k from
    fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  dsimp [H]
  ring

/-- Sesquilinearity requires one sequence for the family. Pairwise choices of
the subsequence do not give the needed identity. -/
theorem sesq_of_common_limit (R : ℕ → ℕ) (L : ℕ) (u T : ℝ) {n : ℕ}
    (f : Fin n → ℝ → ℂ) (c : Fin n → ℂ) (corr : Fin n → Fin n → ℝ → ℂ)
    (hlim : ∀ i j a, Tendsto (fun k => latticeTrial (R k) L (f i) (f j) u T a)
      atTop (𝓝 (corr i j a)))
    (hint : ∀ i j, Integrable (corr i j))
    (D : ℝ → ℂ)
    (hD : ∀ a, Tendsto (fun k => latticeTrial (R k) L
      (fun x => ∑ i, c i * f i x) (fun x => ∑ i, c i * f i x) u T a)
      atTop (𝓝 (D a))) :
    (∫ a, D a) = ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * (∫ a, corr i j a) := by
  let H := fun i j a => starRingEnd ℂ (c i) * c j * corr i j a
  have hi (i j) : Integrable (H i j) := (hint i j).const_mul _
  have he (a) : D a = ∑ i, ∑ j, H i j a := by
    apply tendsto_nhds_unique (hD a)
    have ht := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      (hlim i j a).const_mul (starRingEnd ℂ (c i) * c j)
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [lattice_sum_left (R k) L u T a f c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lattice_sum_right (R k) L u T a (f i) c f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (f := fun i a => ∑ j, H i j a)
    (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (f := H i) (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem integral_limit (inp : PublishedTrialInputs H) (h : CommonLimit inp.trialForm)
    (u : ℝ) (T : ℕ) (r0 r1 : ℝ) (f g : ℝ → ℂ)
    (hu : 0 < u) (hT : 2 ≤ T) (hr : 1 ≤ r0) (hle : r0 ≤ r1)
    (hf : Continuous f) (hs : ∀ r, r ∉ Icc r0 r1 → f r = 0)
    (hg : Continuous g) (ht : ∀ r, r ∉ Icc r0 r1 → g r = 0) :
    ∃ (R : ℕ → ℕ) (corr : ℝ → ℂ), Tendsto R atTop atTop ∧
      inp.trialForm u T f g = (∫ a, corr a) ∧
      ∀ a, Tendsto (fun k => ∫ r in Icc r0 r1, ∫ s in Icc r0 r1,
        starRingEnd ℂ (f r) * g s * kernel (R k) u T a r s) atTop (𝓝 (corr a)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt r1
  have hb : ∀ w ∈ ({f,g} : Set (ℝ → ℂ)), Continuous w ∧ ∀ x, x ∉ Icc (1 : ℝ) r1 → w x = 0 := by
    have hi := Icc_subset_Icc hr (le_refl r1)
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact ⟨hf,fun x hx => hs x (mt (@hi x) hx)⟩
    · exact ⟨hg,fun x hx => ht x (mt (@hi x) hx)⟩
  obtain ⟨R,corr,hR,hh⟩ := h u T L r1 hu hT (hr.trans hle) hL {f,g} (by simp) hb
  have hi := hh f (by simp) g (by simp)
  refine ⟨R,corr f g,hR,hi.1,trial_limit inp hu ?_ hr hL hf hs hg ht hR hi.2⟩
  exact_mod_cast hT

def Tail : Prop :=
  ∃ ν B : ℝ, 0 < ν ∧ 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ v T r s a : ℝ,
    0 ≤ v → 1 ≤ r → 1 ≤ s → 12 * (r+s) ≤ |a| →
    |qTrapezoid R v T r s a - dSingle R v r * dSingle R v s| ≤
      B * Real.exp (-ν * |a| / 2)

lemma corr_integrable (inp : PublishedTrialInputs H) (hcol : Tail)
    {r1 u T : ℝ} {f g : ℝ → ℂ} {L : ℕ}
    (hu : 0 < u) (hT : 2 ≤ T) (hL : r1 < (L : ℝ))
    (hf : Continuous f) (hs : ∀ r, r ∉ Icc 1 r1 → f r = 0)
    (hg : Continuous g) (ht : ∀ r, r ∉ Icc 1 r1 → g r = 0)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {corr : ℝ → ℂ}
    (hz : ∀ a, Tendsto (fun k => latticeTrial (R k) L f g u T a) atTop (𝓝 (corr a))) :
    Integrable corr := by
  obtain ⟨ν,B,hν,hB,hfar⟩ := hcol
  obtain ⟨A,hA,hnear⟩ := kernel_bound inp
  obtain ⟨U,hU,hfU⟩ := bound_test hf hs
  obtain ⟨V,hV,hgV⟩ := bound_test hg ht
  let μ := volume.restrict (Icc (1:ℝ) r1)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  let W := max B (A * Real.exp (12 * ν * r1))
  have hm : Measurable corr := by
    refine measurable_of_tendsto_metrizable (f := fun k a => latticeTrial (R k) L f g u T a)
      ?_ (tendsto_pi_nhds.mpr hz)
    intro k
    have hk (x y : ℝ) : Measurable (fun a => kernel (R k) u T a x y) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_qTrapezoid_comp (R k) u T (measurable_const (a := x))
          (measurable_const (a := y)) measurable_id).sub measurable_const)
    unfold latticeTrial
    fun_prop
  refine ((integrable_exp_neg_abs (half_pos hν)).const_mul
    (U * V * W * μ.real univ * μ.real univ)).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun a => ?_
  apply le_of_tendsto ((trial_limit inp hu hT le_rfl hL hf hs hg ht hR hz a).norm)
  filter_upwards [hR.eventually hnear, hR.eventually hfar] with k hn hfa
  have hk (r) (hr : r ∈ Icc (1:ℝ) r1) (s) (hs' : s ∈ Icc (1:ℝ) r1) :
      ‖kernel (R k) u T a r s‖ ≤ W * Real.exp (-(ν/2) * |a|) := by
    by_cases h : 12 * (r+s) ≤ |a|
    · unfold kernel
      rw [Complex.norm_real,Real.norm_eq_abs, show -(ν/2) * |a| = -ν * |a| / 2 by ring]
      exact (hfa u T r s a hu.le hr.1 hs'.1 h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    refine (hn u T a r s hu.le hT hr.1 hs'.1).trans ?_
    have hex : 1 ≤ Real.exp (12 * ν * r1) * Real.exp (-(ν/2) * |a|) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      nlinarith [hr.2,hs'.2]
    apply (le_mul_of_one_le_right hA.le hex).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have he : U * V * W * μ.real univ * μ.real univ * Real.exp (-(ν/2) * |a|) =
      U * V * (W * Real.exp (-(ν/2) * |a|)) * μ.real univ * μ.real univ := by ring
  rw [he]
  apply norm_integral_le_of_norm_le_const (μ := μ)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  apply norm_integral_le_of_norm_le_const (μ := μ)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (mul_le_mul (hfU _) (hgV _) (norm_nonneg _) hU)
    (hk r hr s hs') (norm_nonneg _) (mul_nonneg hU hV)

theorem sesq (inp : PublishedTrialInputs H) (h : CommonLimit inp.trialForm) (hcol : Tail)
    (u : ℝ) (T : ℕ) (r₁ : ℝ) (hu : 0 < u) (hT : 2 ≤ T) (hr : 1 ≤ r₁)
    (n : ℕ) (basis : Fin n → (ℝ → ℂ)) (c : Fin n → ℂ)
    (hb : ∀ i, Continuous (basis i) ∧ ∀ r, r ∉ Set.Icc (1 : ℝ) r₁ → basis i r = 0) :
    inp.trialForm u T (fun r => ∑ i, c i * basis i r) (fun r => ∑ i, c i * basis i r) =
      ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * inp.trialForm u T (basis i) (basis j) := by
  obtain ⟨L,hL⟩ := exists_nat_gt r₁
  let f := fun r => ∑ i, c i * basis i r
  let S := insert f (Set.range basis)
  have hfin : S.Finite := (Set.finite_range basis).insert _
  have hall : ∀ w ∈ S, Continuous w ∧ ∀ x, x ∉ Icc 1 r₁ → w x = 0 := by
    rintro w (rfl|⟨i,rfl⟩)
    · exact ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hb i).1,
        fun x hx => Finset.sum_eq_zero fun i _ => by rw [(hb i).2 x hx,mul_zero]⟩
    · exact hb i
  obtain ⟨R,corr,hR,hpair⟩ := h u T L r₁ hu hT hr hL S hfin hall
  have hf : f ∈ S := Set.mem_insert _ _
  have hi (i) : basis i ∈ S := Set.mem_insert_of_mem _ (Set.mem_range_self _)
  have hint (i j) : Integrable (corr (basis i) (basis j)) :=
    corr_integrable inp hcol hu (by exact_mod_cast hT : 2 ≤ (T:ℝ)) hL (hb i).1 (hb i).2
      (hb j).1 (hb j).2 hR (hpair _ (hi i) _ (hi j)).2
  have he := sesq_of_common_limit R L u T basis c _ (fun i j => (hpair _ (hi i) _ (hi j)).2)
      hint (corr f f) (hpair _ hf _ hf).2
  refine (hpair _ hf _ hf).1.trans (he.trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(hpair _ (hi i) _ (hi j)).1]

end IsingWeakFieldParticles.TrialCells
