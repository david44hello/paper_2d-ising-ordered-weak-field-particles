/-
Origin: Adapted verbatim from Google DeepMind's formal-papers library
(`PaperLib/MeasureTheory/Measure/VagueCompactness.lean`, Apache-2.0 license).
Modifications: Module header attribution added; proofs unchanged.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Vague Sequential Compactness and Concentration-Defect Measures

Establishes vague (local weak-*) sequential compactness for uniformly mass-bounded sequences of
Borel measures on locally compact, second-countable Hausdorff spaces, proves the Borel
domination and defect-measure decomposition theorem from vague lower semicontinuity, and derives
the $L^2$ concentration-defect measure decomposition for weakly convergent bounded sequences in
$L^2(\rho)$.

## Main declarations

- **Countable dense test families in `C_c(α, ℝ)`**:
  `MeasureTheory.exists_countable_dense_compactlySupported`.
- **Vague sequential compactness**:
  `MeasureTheory.exists_subseq_vague_tendsto`.
- **Domination and defect-measure decomposition**:
  `MeasureTheory.withDensity_le_of_integral_le_compactlySupported`,
  `MeasureTheory.exists_defectMeasure_of_integral_le_compactlySupported`,
  `MeasureTheory.exists_defectMeasure_of_vague_tendsto`.
- **$L^2$ concentration-defect decomposition**:
  `MeasureTheory.integral_mul_sq_le_liminf_of_weak_tendsto_L2`,
  `MeasureTheory.exists_subseq_vague_defect_of_weak_tendsto_L2`.
- **Concentration and mass-loss witnesses**:
  `MeasureTheory.vague_tendsto_dirac_inv_nat`,
  `MeasureTheory.vague_tendsto_dirac_nat_zero`.

## References

* Henryk Zähle, *A definition of qualitative robustness for general point estimators, and
  examples*, arXiv:1406.7711 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported InnerProductSpace
  Uniformity

namespace MeasureTheory

/-! ### 1. Countable dense test families in `C_c(α, ℝ)` -/

section CountableDense

variable {α : Type*} [TopologicalSpace α] [T2Space α] [LocallyCompactSpace α]
  [SecondCountableTopology α]

/-- On a locally compact, second-countable Hausdorff space `α`, there exists a countable family
`D : ℕ → C_c(α, ℝ)` such that every `f : C_c(α, ℝ)` is uniformly approximated on all of `α` by
elements of `D` whose supports lie inside a fixed compact set `K` containing `tsupport f`. -/
theorem exists_countable_dense_compactlySupported :
    ∃ D : ℕ → C_c(α, ℝ), ∀ f : C_c(α, ℝ),
      ∃ K : Set α, IsCompact K ∧ tsupport (f : α → ℝ) ⊆ K ∧
        ∀ ε > 0, ∃ k : ℕ, tsupport (D k : α → ℝ) ⊆ K ∧ ∀ x : α, |f x - D k x| ≤ ε := by
  let K : CompactExhaustion α := CompactExhaustion.choice α
  have hχ : ∀ n : ℕ, ∃ χ : C_c(α, ℝ),
      EqOn χ 1 (K n) ∧ tsupport (χ : α → ℝ) ⊆ interior (K (n + 1)) ∧ ∀ x, χ x ∈ Icc 0 1 := by
    intro n
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
    exact ⟨⟨g, hasCompactSupport_def.mpr hg2⟩, hg1, hg3, hg4⟩
  choose χ hχ1 hχ2 hχ3 using hχ
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq C(α, ℝ)
  let pair : ℕ × ℕ → C_c(α, ℝ) := fun p ↦ u p.2 • χ p.1
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨fun k ↦ pair (e k), fun f ↦ ?_⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  refine ⟨K (n + 1), K.isCompact (n + 1), hn.trans (K.subset_succ n), fun ε hε ↦ ?_⟩
  have h_ent : {pq : C(α, ℝ) × C(α, ℝ) | ∀ x ∈ K (n + 1), dist (pq.1 x) (pq.2 x) < ε} ∈
      𝓤 C(α, ℝ) := by
    rw [ContinuousMap.mem_compactConvergence_entourage_iff]
    exact ⟨K (n + 1), {ab : ℝ × ℝ | dist ab.1 ab.2 < ε}, K.isCompact (n + 1),
      Metric.dist_mem_uniformity hε, fun pq hpq x hx ↦ hpq x hx⟩
  have h_nhds : {g : C(α, ℝ) | ∀ x ∈ K (n + 1), dist (f x) (g x) < ε} ∈ 𝓝 f.toContinuousMap :=
    mem_nhds_left f.toContinuousMap h_ent
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ x ∈ K (n + 1), dist (f x) (u m x) < ε := by
    have hne : (range u ∩ {g : C(α, ℝ) | ∀ x ∈ K (n + 1), dist (f x) (g x) < ε}).Nonempty :=
      hu_dense.inter_nhds_nonempty h_nhds
    obtain ⟨_, ⟨m, rfl⟩, hg⟩ := hne
    exact ⟨m, hg⟩
  refine ⟨e.symm (n, m), ?_, fun x ↦ ?_⟩
  · dsimp only
    rw [e.apply_symm_apply]
    change tsupport (fun x ↦ u m x • χ n x) ⊆ K (n + 1)
    exact (tsupport_smul_subset_right (u m : α → ℝ) (χ n : α → ℝ)).trans
      ((hχ2 n).trans interior_subset)
  · dsimp only
    rw [e.apply_symm_apply]
    change |f x - u m x * χ n x| ≤ ε
    by_cases hx : x ∈ tsupport (χ n : α → ℝ)
    · have hxK : x ∈ K (n + 1) := interior_subset (hχ2 n hx)
      have hχx : χ n x ∈ Icc 0 1 := hχ3 n x
      have hf_mul : f x = f x * χ n x := by
        by_cases hfx : x ∈ tsupport (f : α → ℝ)
        · have h1 : (χ n) x = 1 := hχ1 n (hn hfx)
          rw [h1, mul_one]
        · rw [image_eq_zero_of_notMem_tsupport hfx, zero_mul]
      rw [hf_mul, ← sub_mul, abs_mul, abs_of_nonneg hχx.1]
      have hdist : |f x - u m x| < ε := by
        simpa [Real.dist_eq] using hm x hxK
      calc |f x - u m x| * χ n x
          ≤ |f x - u m x| * 1 := mul_le_mul_of_nonneg_left hχx.2 (abs_nonneg _)
        _ = |f x - u m x| := mul_one _
        _ ≤ ε := hdist.le
    · have hχ0 : χ n x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hfx0 : f x = 0 := by
        by_cases hfx : x ∈ tsupport (f : α → ℝ)
        · have h1 : χ n x = 1 := hχ1 n (hn hfx)
          linarith
        · exact image_eq_zero_of_notMem_tsupport hfx
      rw [hfx0, hχ0, mul_zero, sub_zero, abs_zero]
      exact hε.le

end CountableDense

/-! ### 2. Vague sequential compactness -/

section VagueCompactness

variable {α : Type*} [TopologicalSpace α] [T2Space α] [LocallyCompactSpace α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]

/-- Diagonal extraction for a countable family of bounded real sequences. -/
private theorem exists_subseq_tendsto_forall_of_bdd {a : ℕ → ℕ → ℝ} {C : ℕ → ℝ}
    (hbdd : ∀ k n, |a k n| ≤ C k) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ k, Tendsto (fun n ↦ a k (φ n)) atTop (𝓝 (L k)) := by
  have hstep : ∀ (k : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (ℓ : ℝ), StrictMono τ ∧
        Tendsto (fun n ↦ a k (ψ (τ n))) atTop (𝓝 ℓ) := by
    intro k ψ _
    have hmem : ∀ n, a k (ψ n) ∈ Icc (-C k) (C k) := fun n ↦ abs_le.mp (hbdd k (ψ n))
    obtain ⟨ℓ, _, τ, hτ_mono, hτ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨τ, ℓ, hτ_mono, hτ_lim⟩
  let step : (k : ℕ) →
      { p : (ℕ → ℕ) × ℝ // StrictMono p.1 ∧ Tendsto (fun n ↦ a k (p.1 n)) atTop (𝓝 p.2) } →
      { p : (ℕ → ℕ) × ℝ //
        StrictMono p.1 ∧ Tendsto (fun n ↦ a (k + 1) (p.1 n)) atTop (𝓝 p.2) } :=
    fun k prev ↦
      let h := hstep (k + 1) prev.val.1 prev.property.1
      let τ := Classical.choose h
      let ℓ := Classical.choose (Classical.choose_spec h)
      let hspec := Classical.choose_spec (Classical.choose_spec h)
      ⟨(prev.val.1 ∘ τ, ℓ), prev.property.1.comp hspec.1, hspec.2⟩
  let base : { p : (ℕ → ℕ) × ℝ //
      StrictMono p.1 ∧ Tendsto (fun n ↦ a 0 (p.1 n)) atTop (𝓝 p.2) } :=
    let h := hstep 0 id strictMono_id
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      Classical.choose_spec (Classical.choose_spec h)⟩
  let build : (k : ℕ) → { p : (ℕ → ℕ) × ℝ // StrictMono p.1 ∧
      Tendsto (fun n ↦ a k (p.1 n)) atTop (𝓝 p.2) } :=
    Nat.rec base step
  have hstep_sub : ∀ k, ∃ τ : ℕ →
    ℕ, StrictMono τ ∧ (build (k + 1)).val.1 = (build k).val.1 ∘ τ := by
    intro k
    let h := hstep (k + 1) (build k).val.1 (build k).property.1
    exact ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1, rfl⟩
  have hsub : ∀ k m, k ≤ m →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (build m).val.1 = (build k).val.1 ∘ ρ := by
    intro k m hkm
    induction hkm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨ρ, hρ_mono, hρ_eq⟩ := ih
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := hstep_sub m
      refine ⟨ρ ∘ τ, hρ_mono.comp hτ_mono, ?_⟩
      rw [hτ_eq, hρ_eq, Function.comp_assoc]
  let φ : ℕ → ℕ := fun n ↦ (build n).val.1 n
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hsub n (n + 1) (Nat.le_succ n)
    have h1 : φ (n + 1) = (build n).val.1 (ρ (n + 1)) := by
      change (build (n + 1)).val.1 (n + 1) = (build n).val.1 (ρ (n + 1))
      rw [hρ_eq]; rfl
    rw [h1]
    exact (build n).property.1 (lt_of_lt_of_le (Nat.lt_succ_self n) (hρ_mono.id_le (n + 1)))
  refine ⟨φ, fun k ↦ (build k).val.2, hφ_strict, fun k ↦ ?_⟩
  have htail : ∀ n, k ≤ n → ∃ m, n ≤ m ∧ φ n = (build k).val.1 m := by
    intro n hkn
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := hsub k n hkn
    refine ⟨ρ n, hρ_mono.id_le n, ?_⟩
    change (build n).val.1 n = (build k).val.1 (ρ n)
    rw [hρ_eq]; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (build k).property.2 ε hε
  refine ⟨max k N, fun n hn ↦ ?_⟩
  obtain ⟨m, hnm, hφ_eq⟩ := htail n (le_trans (le_max_left k N) hn)
  rw [hφ_eq]
  exact hN m (le_trans (le_max_right k N) (le_trans hn hnm))

private theorem abs_integral_sub_le_of_mass_le {μ : Measure α} {M : ℝ≥0∞}
    (hM_top : M ≠ ⊤) (hμ : μ univ ≤ M) (f g : C_c(α, ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ M.toReal * ε := by
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ hM_top.lt_top⟩
  rw [← integral_sub f.integrable g.integrable]
  calc |∫ x, (f x - g x) ∂μ|
      = ‖∫ x, (f x - g x) ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ε * μ.real univ := by
        refine norm_integral_le_of_norm_le_const (ae_of_all μ fun x ↦ ?_)
        rw [Real.norm_eq_abs]; exact hfg x
    _ = μ.real univ * ε := mul_comm _ _
    _ ≤ M.toReal * ε := mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM_top hμ) hε

/-- **Vague sequential compactness** (local weak-* sequential compactness): every sequence of Borel
measures `(μ n)` on a locally compact, second-countable Hausdorff space `α` with uniformly bounded
total mass `μ n univ ≤ M < ∞` has a subsequence `(μ (φ n))` converging vaguely to a finite regular
Borel measure `ν` with `ν univ ≤ M`. -/
theorem exists_subseq_vague_tendsto (μ : ℕ → Measure α) {M : ℝ≥0∞} (hM_top : M ≠ ⊤)
    (hμ : ∀ n, μ n univ ≤ M) :
    ∃ (ν : Measure α) (φ : ℕ → ℕ),
      ν.Regular ∧ IsFiniteMeasure ν ∧ ν univ ≤ M ∧ StrictMono φ ∧
      ∀ f : C_c(α, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(μ (φ n))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hfin : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨lt_of_le_of_lt (hμ n) hM_top.lt_top⟩
  obtain ⟨D, hD⟩ := exists_countable_dense_compactlySupported (α := α)
  let bound : C_c(α, ℝ) → ℝ := fun f ↦ ‖f.toBoundedContinuousFunction‖
  have hbound : ∀ (f : C_c(α, ℝ)) (n : ℕ), |∫ x, f x ∂(μ n)| ≤ M.toReal * bound f := by
    intro f n
    have hsub := abs_integral_sub_le_of_mass_le hM_top (hμ n) f 0 (norm_nonneg _) (fun x ↦ by
      simpa [bound, Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x)
    simpa using hsub
  obtain ⟨φ, L, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_forall_of_bdd (a := fun k n ↦ ∫ x, D k x ∂(μ n))
      (C := fun k ↦ M.toReal * bound (D k)) (fun k n ↦ hbound (D k) n)
  have hcauchy : ∀ f : C_c(α, ℝ), CauchySeq (fun n ↦ ∫ x, f x ∂(μ (φ n))) := by
    intro f
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (3 * (M.toReal + 1))
    have hden_pos : 0 < 3 * (M.toReal + 1) := by positivity
    have hδ_pos : 0 < δ := div_pos hε hden_pos
    obtain ⟨_, _, _, hDf⟩ := hD f
    obtain ⟨k, _, hk⟩ := hDf δ hδ_pos
    have hDk_cauchy : CauchySeq (fun n ↦ ∫ x, D k x ∂(μ (φ n))) := (hφ_lim k).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hDk_cauchy (ε / 3) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_integral_sub_le_of_mass_le hM_top (hμ (φ n)) f (D k) hδ_pos.le hk
    have h2 := abs_integral_sub_le_of_mass_le hM_top (hμ (φ m)) f (D k) hδ_pos.le hk
    have h3 : |(∫ x, D k x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ m)))| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn m hm
    have hMδ : M.toReal * δ ≤ ε / 3 := by
      have hle : M.toReal ≤ M.toReal + 1 := le_add_of_nonneg_right zero_le_one
      calc M.toReal * δ
          ≤ (M.toReal + 1) * (ε / (3 * (M.toReal + 1))) :=
            mul_le_mul_of_nonneg_right hle hδ_pos.le
        _ = ε / 3 := by field_simp
    have htri : (∫ x, f x ∂(μ (φ n))) - (∫ x, f x ∂(μ (φ m))) =
        ((∫ x, f x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ n)))) +
        (((∫ x, D k x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ m)))) -
          ((∫ x, f x ∂(μ (φ m))) - (∫ x, D k x ∂(μ (φ m))))) := by ring
    calc |(∫ x, f x ∂(μ (φ n))) - (∫ x, f x ∂(μ (φ m)))|
        ≤ |(∫ x, f x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ n)))| +
            |((∫ x, D k x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ m)))) -
              ((∫ x, f x ∂(μ (φ m))) - (∫ x, D k x ∂(μ (φ m))))| := by
          rw [htri]; exact abs_add_le _ _
      _ ≤ |(∫ x, f x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ n)))| +
            (|(∫ x, D k x ∂(μ (φ n))) - (∫ x, D k x ∂(μ (φ m)))| +
              |(∫ x, f x ∂(μ (φ m))) - (∫ x, D k x ∂(μ (φ m)))|) := by
          gcongr; exact abs_sub _ _
      _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  choose Λfun hΛlim using fun f ↦ cauchySeq_tendsto_of_complete (hcauchy f)
  let Λ : C_c(α, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := Λfun
        map_add' := fun f g ↦ by
          have hadd : Tendsto (fun n ↦ ∫ x, (f + g) x ∂(μ (φ n))) atTop (𝓝 (Λfun f + Λfun g)) := by
            have heq : (fun n ↦ ∫ x, (f + g) x ∂(μ (φ n))) =
                fun n ↦ (∫ x, f x ∂(μ (φ n))) + (∫ x, g x ∂(μ (φ n))) := by
              ext n
              have := hfin (φ n)
              exact integral_add f.integrable g.integrable
            rw [heq]
            exact (hΛlim f).add (hΛlim g)
          exact tendsto_nhds_unique (hΛlim (f + g)) hadd
        map_smul' := fun c f ↦ by
          have hsmul : Tendsto (fun n ↦ ∫ x, (c • f) x ∂(μ (φ n))) atTop (𝓝 (c * Λfun f)) := by
            have heq : (fun n ↦ ∫ x, (c • f) x ∂(μ (φ n))) =
                fun n ↦ c * (∫ x, f x ∂(μ (φ n))) := by
              ext n
              simpa [smul_eq_mul] using integral_const_mul c (fun x ↦ f x) (μ := μ (φ n))
            rw [heq]
            exact tendsto_const_nhds.mul (hΛlim f)
          simpa [smul_eq_mul] using tendsto_nhds_unique (hΛlim (c • f)) hsmul }
      fun f hf ↦ ge_of_tendsto' (hΛlim f) fun n ↦ integral_nonneg fun x ↦ hf x
  let ν : Measure α := RealRMK.rieszMeasure Λ
  have hν_int : ∀ f : C_c(α, ℝ), ∫ x, f x ∂ν = Λfun f := fun f ↦
    RealRMK.integral_rieszMeasure Λ f
  have hν_mass : ν univ ≤ M := by
    let K : CompactExhaustion α := CompactExhaustion.choice α
    have hK_le : ∀ j : ℕ, ν (K j) ≤ M := by
      intro j
      obtain ⟨g, hg1, hg2, _, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact j) isOpen_univ (subset_univ (K j))
      let χ : C_c(α, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
      have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x ↦ (hg4 x).1
      have hχ_one : ∀ x ∈ K j, χ x = 1 := fun x hx ↦ hg1 hx
      have h1 : ν (K j) ≤ ENNReal.ofReal (Λ χ) :=
        RealRMK.rieszMeasure_le_of_eq_one Λ hχ_nonneg (K.isCompact j) hχ_one
      have h2 : Λ χ ≤ M.toReal := by
        refine le_of_tendsto' (hΛlim χ) fun n ↦ ?_
        have := hfin (φ n)
        have hle_ind : ∀ x, χ x ≤ (1 : ℝ) := fun x ↦ (hg4 x).2
        calc ∫ x, χ x ∂(μ (φ n))
            ≤ ∫ _x, (1 : ℝ) ∂(μ (φ n)) :=
              integral_mono χ.integrable (integrable_const 1) hle_ind
          _ = (μ (φ n)).real univ := by simp
          _ ≤ M.toReal := ENNReal.toReal_mono hM_top (hμ (φ n))
      calc ν (K j)
          ≤ ENNReal.ofReal (Λ χ) := h1
        _ ≤ ENNReal.ofReal M.toReal := ENNReal.ofReal_le_ofReal h2
        _ = M := ENNReal.ofReal_toReal hM_top
    have hlim : Tendsto (fun j ↦ ν (K j)) atTop (𝓝 (ν (⋃ j, K j))) :=
      tendsto_measure_iUnion_atTop (fun _ _ h ↦ K.subset h)
    rw [K.iUnion_eq] at hlim
    exact le_of_tendsto' hlim hK_le
  have hν_fin : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hν_mass hM_top.lt_top⟩
  refine ⟨ν, φ, inferInstance, hν_fin, hν_mass, hφ_mono, fun f ↦ ?_⟩
  rw [hν_int f]
  exact hΛlim f

end VagueCompactness

/-! ### 3. Vague lower semicontinuity and defect measures -/

section DefectMeasure

variable {α : Type*} [TopologicalSpace α] [T2Space α] [LocallyCompactSpace α]
  [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]

/-- If `g : α → ℝ` is `ρ`-integrable and `0 ≤ᵐ[ρ] g`, and for every nonnegative `f : C_c(α, ℝ)`
we have `∫ x, f x * g x ∂ρ ≤ ∫ x, f x ∂ν` for a finite Borel measure `ν`, then the weighted
measure `ρ.withDensity (fun x ↦ ENNReal.ofReal (g x))` is dominated by `ν`. -/
theorem withDensity_le_of_integral_le_compactlySupported {ρ ν : Measure α} [IsFiniteMeasure ν]
    {g : α → ℝ} (hg_nn : 0 ≤ᵐ[ρ] g) (hg_int : Integrable g ρ)
    (hle : ∀ f : C_c(α, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x * g x ∂ρ ≤ ∫ x, f x ∂ν) :
    ρ.withDensity (fun x ↦ ENNReal.ofReal (g x)) ≤ ν := by
  let μg : Measure α := ρ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hμg_fin : IsFiniteMeasure μg := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    exact ENNReal.ofReal_ne_top
  have hμg_reg : μg.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μg
  have hν_reg : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hμg_int : ∀ f : C_c(α, ℝ), ∫ x, f x ∂μg = ∫ x, f x * g x ∂ρ := by
    intro f
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg_int.aemeasurable.ennreal_ofReal
      (ae_of_all ρ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  have hK_le : ∀ ⦃K : Set α⦄, IsCompact K → μg K ≤ ν K := by
    intro K hK
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨V, hKV, hV_open, hV_le⟩ :=
      exists_isOpen_le_add K ν (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f0, hf1, hf2, hf3, hf4⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    let f : C_c(α, ℝ) := ⟨f0, hasCompactSupport_def.mpr hf2⟩
    have hfV : ∀ x, f x ≤ V.indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ tsupport (f : α → ℝ)
      · rw [Set.indicator_of_mem (hf3 hx), Pi.one_apply]
        exact (hf4 x).2
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hfK : ∀ x, K.indicator 1 x ≤ f x := fun x ↦ by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (hf1 hx).ge
      · rw [Set.indicator_of_notMem hx]
        exact (hf4 x).1
    have hreal : μg.real K ≤ ν.real V := by
      calc μg.real K
          = ∫ x, K.indicator 1 x ∂μg := (integral_indicator_one hK.measurableSet).symm
        _ ≤ ∫ x, f x ∂μg := integral_mono
            ((integrable_const (1 : ℝ)).indicator hK.measurableSet) f.integrable hfK
        _ = ∫ x, f x * g x ∂ρ := hμg_int f
        _ ≤ ∫ x, f x ∂ν := hle f (fun x ↦ (hf4 x).1)
        _ ≤ ∫ x, V.indicator 1 x ∂ν := integral_mono f.integrable
            ((integrable_const (1 : ℝ)).indicator hV_open.measurableSet) hfV
        _ = ν.real V := integral_indicator_one hV_open.measurableSet
    have hμgV : μg K ≤ ν V := by
      rw [← ENNReal.toReal_le_toReal (measure_ne_top μg K) (measure_ne_top ν V)]
      exact hreal
    exact hμgV.trans hV_le
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [hs.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μg s)]
  refine iSup₂_le fun K hKs ↦ iSup_le fun hK ↦ (hK_le hK).trans (measure_mono hKs)

/-- Defect-measure decomposition under test-function domination: if `g : α → ℝ` is `ρ`-integrable
and `0 ≤ᵐ[ρ] g` with `∫ x, f x * g x ∂ρ ≤ ∫ x, f x ∂ν` for every nonnegative `f : C_c(α, ℝ)`,
then `ν = ρ.withDensity (fun x ↦ ENNReal.ofReal (g x)) + ν_def` for a finite Borel defect measure
`ν_def`, decomposing both total mass and integrals of all `ν`-integrable (hence all bounded
continuous and all compactly supported continuous) functions. -/
theorem exists_defectMeasure_of_integral_le_compactlySupported {ρ ν : Measure α}
    [IsFiniteMeasure ν] {g : α → ℝ} (hg_nn : 0 ≤ᵐ[ρ] g) (hg_int : Integrable g ρ)
    (hle : ∀ f : C_c(α, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x * g x ∂ρ ≤ ∫ x, f x ∂ν) :
    ∃ ν_def : Measure α,
      IsFiniteMeasure ν_def ∧
      ν = ρ.withDensity (fun x ↦ ENNReal.ofReal (g x)) + ν_def ∧
      ν univ = ENNReal.ofReal (∫ x, g x ∂ρ) + ν_def univ ∧
      (∀ h : α → ℝ, Integrable h ν →
        ∫ x, h x ∂ν = ∫ x, h x * g x ∂ρ + ∫ x, h x ∂ν_def) ∧
      (∀ h : α →ᵇ ℝ, ∫ x, h x ∂ν = ∫ x, h x * g x ∂ρ + ∫ x, h x ∂ν_def) ∧
      (∀ f : C_c(α, ℝ), ∫ x, f x ∂ν = ∫ x, f x * g x ∂ρ + ∫ x, f x ∂ν_def) := by
  let μg : Measure α := ρ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hle_meas : μg ≤ ν := withDensity_le_of_integral_le_compactlySupported hg_nn hg_int hle
  have hμg_fin : IsFiniteMeasure μg := isFiniteMeasure_of_le ν hle_meas
  let ν_def : Measure α := ν - μg
  have hν_def_fin : IsFiniteMeasure ν_def := inferInstance
  have hdecomp : ν = μg + ν_def := by
    rw [add_comm]
    exact (Measure.sub_add_cancel_of_le hle_meas).symm
  have hmass : ν univ = ENNReal.ofReal (∫ x, g x ∂ρ) + ν_def univ := by
    have hμg_univ : μg univ = ENNReal.ofReal (∫ x, g x ∂ρ) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    conv_lhs => rw [hdecomp]
    rw [_root_.add_apply, hμg_univ]
  have hint : ∀ h : α → ℝ, Integrable h ν →
      ∫ x, h x ∂ν = ∫ x, h x * g x ∂ρ + ∫ x, h x ∂ν_def := by
    intro h hh
    have hh_μg : Integrable h μg := hh.mono_measure hle_meas
    have hh_def : Integrable h ν_def := hh.mono_measure Measure.sub_le
    have hsplit : ∫ x, h x ∂ν = ∫ x, h x ∂μg + ∫ x, h x ∂ν_def := by
      conv_lhs => rw [hdecomp]
      exact integral_add_measure hh_μg hh_def
    rw [hsplit, integral_withDensity_eq_integral_toReal_smul₀ hg_int.aemeasurable.ennreal_ofReal
      (ae_of_all ρ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  refine ⟨ν_def, hν_def_fin, hdecomp, hmass, hint, ?_, ?_⟩
  · intro h
    have hh_int : Integrable (fun x ↦ h x) ν :=
      Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖
        (ae_of_all ν fun x ↦ BoundedContinuousFunction.norm_coe_le_norm h x)
    exact hint h hh_int
  · intro f
    exact hint f f.integrable

/-- Defect-measure decomposition for a vaguely convergent sequence `(μ n) → ν`: if `g : α → ℝ`
is `ρ`-integrable with `0 ≤ᵐ[ρ] g` and satisfies the vague lower semicontinuity inequality
`∫ x, f x * g x ∂ρ ≤ ∫ x, f x ∂ν` for every nonnegative `f : C_c(α, ℝ)`, then `ν` decomposes as
`ρ.withDensity (fun x ↦ ENNReal.ofReal (g x)) + ν_def` for a finite Borel defect measure `ν_def`,
and for every `f : C_c(α, ℝ)`,
`Tendsto (fun n ↦ ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x * g x ∂ρ + ∫ x, f x ∂ν_def))`. -/
theorem exists_defectMeasure_of_vague_tendsto {μ : ℕ → Measure α} {ρ ν : Measure α}
    [IsFiniteMeasure ν] {g : α → ℝ} (hg_nn : 0 ≤ᵐ[ρ] g) (hg_int : Integrable g ρ)
    (hvague : ∀ f : C_c(α, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂(μ n)) atTop (𝓝 (∫ x, f x ∂ν)))
    (hlsc : ∀ f : C_c(α, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x * g x ∂ρ ≤ ∫ x, f x ∂ν) :
    ∃ ν_def : Measure α,
      IsFiniteMeasure ν_def ∧
      ν = ρ.withDensity (fun x ↦ ENNReal.ofReal (g x)) + ν_def ∧
      ν univ = ENNReal.ofReal (∫ x, g x ∂ρ) + ν_def univ ∧
      (∀ h : α →ᵇ ℝ, ∫ x, h x ∂ν = ∫ x, h x * g x ∂ρ + ∫ x, h x ∂ν_def) ∧
      (∀ f : C_c(α, ℝ),
        Tendsto (fun n ↦ ∫ x, f x ∂(μ n)) atTop
          (𝓝 (∫ x, f x * g x ∂ρ + ∫ x, f x ∂ν_def))) := by
  obtain ⟨ν_def, hfin, hdecomp, hmass, _, hbcf, hcc⟩ :=
    exists_defectMeasure_of_integral_le_compactlySupported hg_nn hg_int hlsc
  refine ⟨ν_def, hfin, hdecomp, hmass, hbcf, fun f ↦ ?_⟩
  rw [← hcc f]
  exact hvague f

end DefectMeasure

/-! ### 4. $L^2$ concentration-defect measure decomposition -/

section L2Helpers

private theorem integral_sq_eq_norm_sq {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (u : Lp ℝ 2 ρ) :
    ∫ x, (u x) ^ 2 ∂ρ = ‖u‖ ^ 2 := by
  have h1 : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  rw [L2.inner_def] at h1
  simpa [sq] using h1

private theorem integrable_sq_of_Lp {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (u : Lp ℝ 2 ρ) :
    Integrable (fun x ↦ (u x) ^ 2) ρ :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private theorem memLp_mul_of_compactlySupported {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {ρ : Measure α} (f : C_c(α, ℝ)) (u : Lp ℝ 2 ρ) :
    MemLp (fun x ↦ f x * u x) 2 ρ := by
  let C : ℝ := ‖f.toBoundedContinuousFunction‖
  refine (Lp.memLp u).of_le_mul
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (c := C)
    (ae_of_all ρ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hfx : |f x| ≤ C := by
    simpa [C, Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
  exact mul_le_mul_of_nonneg_right hfx (abs_nonneg _)

end L2Helpers

section L2Defect

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]

/-- Weighted lower semicontinuity under weak $L^2$ convergence: if `w : ℕ → Lp ℝ 2 ρ` is
norm-bounded (`∀ n, ‖w n‖ ≤ M`) and converges weakly in `L²(ρ)` to `w₀`, then for every
nonnegative `f : C_c(α, ℝ)`,
`∫ x, f x * (w₀ x)^2 ∂ρ ≤ liminf (fun n ↦ ∫ x, f x * (w n x)^2 ∂ρ) atTop`. -/
theorem integral_mul_sq_le_liminf_of_weak_tendsto_L2 {ρ : Measure α}
    {w : ℕ → Lp ℝ 2 ρ} {w₀ : Lp ℝ 2 ρ} {M : ℝ} (hM : ∀ n, ‖w n‖ ≤ M)
    (hweak : ∀ g : Lp ℝ 2 ρ, Tendsto (fun n ↦ ⟪w n, g⟫_ℝ) atTop (𝓝 ⟪w₀, g⟫_ℝ))
    (f : C_c(α, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    ∫ x, f x * (w₀ x) ^ 2 ∂ρ ≤
      liminf (fun n ↦ ∫ x, f x * (w n x) ^ 2 ∂ρ) atTop := by
  let C : ℝ := ‖f.toBoundedContinuousFunction‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hf_le : ∀ x, ‖f x‖ ≤ C := fun x ↦
    BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction x
  let g : Lp ℝ 2 ρ := (memLp_mul_of_compactlySupported f w₀).toLp (fun x ↦ f x * w₀ x)
  have hg_ae : g =ᵐ[ρ] fun x ↦ f x * w₀ x :=
    (memLp_mul_of_compactlySupported f w₀).coeFn_toLp
  have hfw0_sq_int : Integrable (fun x ↦ f x * (w₀ x) ^ 2) ρ :=
    (integrable_sq_of_Lp w₀).bdd_mul f.continuous.aestronglyMeasurable (ae_of_all ρ hf_le)
  have hfwn_sq_int : ∀ n, Integrable (fun x ↦ f x * (w n x) ^ 2) ρ := fun n ↦
    (integrable_sq_of_Lp (w n)).bdd_mul f.continuous.aestronglyMeasurable (ae_of_all ρ hf_le)
  have hinner_w0 : ⟪w₀, g⟫_ℝ = ∫ x, f x * (w₀ x) ^ 2 ∂ρ := by
    rw [L2.inner_def]
    refine integral_congr_ae (hg_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, RCLike.inner_apply, conj_trivial]; ring
  have hinner_wn : ∀ n, ⟪w n, g⟫_ℝ = ∫ x, f x * (w n x * w₀ x) ∂ρ := fun n ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (hg_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, RCLike.inner_apply, conj_trivial]; ring
  have hcross_int : ∀ n, Integrable (fun x ↦ f x * (w n x * w₀ x)) ρ := fun n ↦ by
    have h1 : Integrable (fun x ↦ ⟪w n x, g x⟫_ℝ) ρ := L2.integrable_inner (w n) g
    refine h1.congr (hg_ae.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, RCLike.inner_apply, conj_trivial]; ring
  have hstep : ∀ n, 2 * ⟪w n, g⟫_ℝ - ∫ x, f x * (w₀ x) ^ 2 ∂ρ ≤
      ∫ x, f x * (w n x) ^ 2 ∂ρ := by
    intro n
    have hsq_nn : 0 ≤ ∫ x, f x * (w n x - w₀ x) ^ 2 ∂ρ :=
      integral_nonneg fun x ↦ mul_nonneg (hf x) (sq_nonneg _)
    have hexpand : (fun x ↦ f x * (w n x - w₀ x) ^ 2) =
        fun x ↦ (f x * (w n x) ^ 2 - 2 * (f x * (w n x * w₀ x))) + f x * (w₀ x) ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x ↦ f x * (w n x) ^ 2 - 2 * (f x * (w n x * w₀ x))) ρ :=
      (hfwn_sq_int n).sub ((hcross_int n).const_mul 2)
    have hsplit : ∫ x, f x * (w n x - w₀ x) ^ 2 ∂ρ =
        (∫ x, f x * (w n x) ^ 2 ∂ρ) - 2 * ⟪w n, g⟫_ℝ + ∫ x, f x * (w₀ x) ^ 2 ∂ρ := by
      rw [hexpand, integral_add hsub_int hfw0_sq_int,
        integral_sub (hfwn_sq_int n) ((hcross_int n).const_mul 2),
        integral_const_mul, ← hinner_wn n]
    linarith
  have hlim_lhs : Tendsto (fun n ↦ 2 * ⟪w n, g⟫_ℝ - ∫ x, f x * (w₀ x) ^ 2 ∂ρ)
      atTop (𝓝 (∫ x, f x * (w₀ x) ^ 2 ∂ρ)) := by
    have h1 : Tendsto (fun n ↦ 2 * ⟪w n, g⟫_ℝ - ∫ x, f x * (w₀ x) ^ 2 ∂ρ) atTop
        (𝓝 (2 * ⟪w₀, g⟫_ℝ - ∫ x, f x * (w₀ x) ^ 2 ∂ρ)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (hweak g)).sub tendsto_const_nhds
    have h2 : 2 * ⟪w₀, g⟫_ℝ - ∫ x, f x * (w₀ x) ^ 2 ∂ρ = ∫ x, f x * (w₀ x) ^ 2 ∂ρ := by
      rw [hinner_w0]; ring
    simpa [h2] using h1
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ x, f x * (w n x) ^ 2 ∂ρ) := by
    refine isBoundedUnder_of ⟨C * M ^ 2, fun n ↦ ?_⟩
    have hf_le' : ∀ x, f x ≤ C := fun x ↦ by
      have hax : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hf_le x
      exact (le_abs_self (f x)).trans hax
    calc ∫ x, f x * (w n x) ^ 2 ∂ρ
        ≤ ∫ x, C * (w n x) ^ 2 ∂ρ :=
          integral_mono (hfwn_sq_int n) ((integrable_sq_of_Lp (w n)).const_mul C) fun x ↦
            mul_le_mul_of_nonneg_right (hf_le' x) (sq_nonneg _)
      _ = C * ‖w n‖ ^ 2 := by rw [integral_const_mul, integral_sq_eq_norm_sq]
      _ ≤ C * M ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2) hC_nn
  rw [← hlim_lhs.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hstep)
    hlim_lhs.isBoundedUnder_ge hbdd_le.isCoboundedUnder_ge

/-- **$L^2$ Concentration-Defect Measure Decomposition**: if `w : ℕ → Lp ℝ 2 ρ` satisfies
`∀ n, ‖w n‖ ≤ M` and converges weakly in `L²(ρ)` to `w₀ : Lp ℝ 2 ρ`, then there exist a strictly
increasing subsequence `φ : ℕ → ℕ` and a finite Borel defect measure `ν_def : Measure α` such that
`∫ x, (w₀ x)^2 ∂ρ + (ν_def univ).toReal ≤ M^2` and for every `f : C_c(α, ℝ)`,
`∫ x, f x * (w (φ n) x)^2 ∂ρ → ∫ x, f x * (w₀ x)^2 ∂ρ + ∫ x, f x ∂ν_def`. -/
theorem exists_subseq_vague_defect_of_weak_tendsto_L2 [T2Space α] [LocallyCompactSpace α]
    [SecondCountableTopology α] {ρ : Measure α}
    {w : ℕ → Lp ℝ 2 ρ} {w₀ : Lp ℝ 2 ρ} {M : ℝ} (hM : ∀ n, ‖w n‖ ≤ M)
    (hweak : ∀ g : Lp ℝ 2 ρ, Tendsto (fun n ↦ ⟪w n, g⟫_ℝ) atTop (𝓝 ⟪w₀, g⟫_ℝ)) :
    ∃ (φ : ℕ → ℕ) (ν_def : Measure α),
      StrictMono φ ∧ IsFiniteMeasure ν_def ∧
      ∫ x, (w₀ x) ^ 2 ∂ρ + (ν_def univ).toReal ≤ M ^ 2 ∧
      ∀ f : C_c(α, ℝ),
        Tendsto (fun n ↦ ∫ x, f x * (w (φ n) x) ^ 2 ∂ρ) atTop
          (𝓝 (∫ x, f x * (w₀ x) ^ 2 ∂ρ + ∫ x, f x ∂ν_def)) := by
  let μ : ℕ → Measure α := fun n ↦ ρ.withDensity (fun x ↦ ENNReal.ofReal ((w n x) ^ 2))
  have hμ_mass : ∀ n, μ n univ ≤ ENNReal.ofReal (M ^ 2) := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_Lp (w n))
        (ae_of_all ρ fun _ ↦ sq_nonneg _),
      integral_sq_eq_norm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2)
  have hμ_int : ∀ (n : ℕ) (f : C_c(α, ℝ)), ∫ x, f x ∂(μ n) = ∫ x, f x * (w n x) ^ 2 ∂ρ := by
    intro n f
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (integrable_sq_of_Lp (w n)).aemeasurable.ennreal_ofReal
      (ae_of_all ρ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all ρ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  obtain ⟨ν, φ, _, hν_fin, hν_mass, hφ_mono, hvague⟩ :=
    exists_subseq_vague_tendsto μ ENNReal.ofReal_ne_top hμ_mass
  have hlsc : ∀ f : C_c(α, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x * (w₀ x) ^ 2 ∂ρ ≤ ∫ x, f x ∂ν := by
    intro f hf
    have hweak_sub : ∀ g : Lp ℝ 2 ρ,
        Tendsto (fun n ↦ ⟪w (φ n), g⟫_ℝ) atTop (𝓝 ⟪w₀, g⟫_ℝ) := fun g ↦
      (hweak g).comp hφ_mono.tendsto_atTop
    have hlim_sub : Tendsto (fun n ↦ ∫ x, f x * (w (φ n) x) ^ 2 ∂ρ) atTop (𝓝 (∫ x, f x ∂ν)) := by
      simpa only [hμ_int] using hvague f
    rw [← hlim_sub.liminf_eq]
    exact integral_mul_sq_le_liminf_of_weak_tendsto_L2 (fun n ↦ hM (φ n)) hweak_sub f hf
  obtain ⟨ν_def, hdef_fin, _, hmass_eq, _, hcc_lim⟩ :=
    exists_defectMeasure_of_vague_tendsto (ae_of_all ρ fun _ ↦ sq_nonneg _)
      (integrable_sq_of_Lp w₀) hvague hlsc
  have hmass_real : ∫ x, (w₀ x) ^ 2 ∂ρ + (ν_def univ).toReal ≤ M ^ 2 := by
    have h1 : (ν univ).toReal ≤ M ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg M)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hν_mass
    have h2 : (ν univ).toReal = ∫ x, (w₀ x) ^ 2 ∂ρ + (ν_def univ).toReal := by
      rw [hmass_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top ν_def univ),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    linarith
  refine ⟨φ, ν_def, hφ_mono, hdef_fin, hmass_real, fun f ↦ ?_⟩
  simpa only [hμ_int] using hcc_lim f

end L2Defect

/-! ### 5. Concentration and mass-loss witnesses on `ℝ` -/

section Witnesses

/-- Concentration witness: `δ_{1 / (n + 1)}` converges vaguely on `ℝ` to `δ_0`, which has unit
mass and represents a nonzero defect measure against the zero Lebesgue density. -/
theorem vague_tendsto_dirac_inv_nat :
    (∀ f : C_c(ℝ, ℝ),
      Tendsto (fun n : ℕ ↦ ∫ x, f x ∂Measure.dirac ((1 : ℝ) / (n + 1))) atTop
        (𝓝 (∫ x, f x ∂Measure.dirac (0 : ℝ)))) ∧
    Measure.dirac (0 : ℝ) univ = 1 ∧
    Measure.dirac (0 : ℝ) ≠ 0 := by
  refine ⟨fun f ↦ ?_, by simp, fun h ↦ by
    have h0 : Measure.dirac (0 : ℝ) univ = 0 := by rw [h]; simp
    simp at h0⟩
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ f ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (f 0)) :=
    (f.continuous.tendsto 0).comp h1
  simpa [integral_dirac] using h2

/-- Strict mass-drop witness: `δ_n` has unit total mass for every `n`, yet converges vaguely on
`ℝ` to the zero measure `0`, illustrating strict inequality `0 < 1` in vague sequential
compactness. -/
theorem vague_tendsto_dirac_nat_zero :
    (∀ n : ℕ, Measure.dirac (n : ℝ) univ = 1) ∧
    (0 : Measure ℝ) univ < 1 ∧
    ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun n : ℕ ↦ ∫ x, f x ∂Measure.dirac (n : ℝ)) atTop
        (𝓝 (∫ x, f x ∂(0 : Measure ℝ))) := by
  refine ⟨fun _ ↦ by simp, by simp, fun f ↦ ?_⟩
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hev : ∀ᶠ n : ℕ in atTop, ∫ x, f x ∂Measure.dirac (n : ℝ) = 0 := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [integral_dirac]
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hball := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hball
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  simpa using tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end Witnesses

end MeasureTheory
