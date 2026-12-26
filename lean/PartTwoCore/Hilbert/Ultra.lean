-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Modified from IsingCompleteness.Hilbert.Ultra for the model-independent library on Lean 4.37.1.
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import PartTwoCore.Hilbert.UltraCore

/-!
# The ultraproduct of a sequence of Hilbert spaces

The space of bounded sequences with the scalar product `lim ⟪x_k, y_k⟫` along an ultrafilter, made into a Hilbert space.
The construction of the space and of `map` follows `HilbertUltraproduct.lean` of https://github.com/openai/math (Apache-2.0).
-/

@[expose] public section

namespace PartTwoCore
open scoped InnerProductSpace ENNReal
open Filter

/-- Bounded sequences with the scalar product `lim ⟪x_k, y_k⟫` along the ultrafilter. -/
def PreUltra (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)] (_ω : Ultrafilter ℕ) : Type := lp E ∞

namespace PreUltra
variable (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] (ω : Ultrafilter ℕ)

/-- The additive group of the bounded sequences. -/
@[instance_reducible] noncomputable def addCommGroup : AddCommGroup (PreUltra E ω) := inferInstanceAs (AddCommGroup (lp E ∞))

attribute [local instance] addCommGroup

/-- The complex vector space of the bounded sequences. -/
@[instance_reducible] noncomputable def module : Module ℂ (PreUltra E ω) := inferInstanceAs (Module ℂ (lp E ∞))

attribute [local instance] module

variable {E}

/-- The sequence behind a point of the space. -/
def seq (x : PreUltra E ω) : lp E ∞ := x

theorem tendsto_inner_seq (x y : PreUltra E ω) :
    Tendsto (fun k => ⟪seq ω x k, seq ω y k⟫_ℂ) (ω : Filter ℕ)
      (nhds (limUnder (ω : Filter ℕ) fun k => ⟪seq ω x k, seq ω y k⟫_ℂ)) := by
  refine UltraCore.tendsto_limUnder_of_bdd ω _ ⟨‖seq ω x‖ * ‖seq ω y‖, fun k => ?_⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _) (norm_nonneg _) (norm_nonneg _))

variable (E)

/-- The scalar product `lim ⟪x_k, y_k⟫`. -/
@[instance_reducible] noncomputable def core : PreInnerProductSpace.Core ℂ (PreUltra E ω) where
  inner x y := limUnder (ω : Filter ℕ) fun k => ⟪seq ω x k, seq ω y k⟫_ℂ
  conj_inner_symm x y := tendsto_nhds_unique
    ((tendsto_inner_seq ω y x).star.congr fun k => inner_conj_symm (seq ω x k) (seq ω y k)) (tendsto_inner_seq ω x y)
  re_inner_nonneg x := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((Complex.continuous_re.tendsto _).comp (tendsto_inner_seq ω x x))
    (Eventually.of_forall fun k => inner_self_nonneg (𝕜 := ℂ) (x := seq ω x k))
  add_left x y z := by
    refine tendsto_nhds_unique (tendsto_inner_seq ω (x + y) z)
      (((tendsto_inner_seq ω x z).add (tendsto_inner_seq ω y z)).congr fun k => ?_)
    exact (inner_add_left (seq ω x k) (seq ω y k) (seq ω z k)).symm
  smul_left x y r := by
    refine tendsto_nhds_unique (tendsto_inner_seq ω (r • x) y)
      (((tendsto_inner_seq ω x y).const_mul ((starRingEnd ℂ) r)).congr fun k => ?_)
    exact (inner_smul_left (seq ω x k) (seq ω y k) r).symm

end PreUltra

section
variable (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] (ω : Ultrafilter ℕ)

noncomputable instance PreUltra.instSeminormed : SeminormedAddCommGroup (PreUltra E ω) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ _ _ (PreUltra.addCommGroup E ω) (PreUltra.module E ω) (PreUltra.core E ω)

noncomputable instance PreUltra.instInner : InnerProductSpace ℂ (PreUltra E ω) :=
  @InnerProductSpace.ofCore ℂ _ _ (PreUltra.addCommGroup E ω) (PreUltra.module E ω) (PreUltra.core E ω)

/-- The ultraproduct. -/
abbrev Ultra : Type := UniformSpace.Completion (PreUltra E ω)

end

namespace PreUltra
variable {E F : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)]
  [∀ k, InnerProductSpace ℂ (F k)] (ω : Ultrafilter ℕ)

theorem tendsto_inner (x y : PreUltra E ω) :
    Tendsto (fun k => ⟪seq ω x k, seq ω y k⟫_ℂ) (ω : Filter ℕ) (nhds ⟪x, y⟫_ℂ) := tendsto_inner_seq ω x y

/-- The seminorm is the limit of the norms. -/
theorem tendsto_norm (x : PreUltra E ω) : Tendsto (fun k => ‖seq ω x k‖) (ω : Filter ℕ) (nhds ‖x‖) := by
  have h := ((Complex.continuous_re.tendsto _).comp (tendsto_inner ω x x)).sqrt
  have h1 : ‖x‖ = √(⟪x, x⟫_ℂ).re := norm_eq_sqrt_re_inner (𝕜 := ℂ) x
  rw [h1]
  exact h.congr fun k => (norm_eq_sqrt_re_inner (𝕜 := ℂ) (seq ω x k)).symm

/-- The point of a bounded sequence. -/
def of (x : ∀ k, E k) (hx : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C) : PreUltra E ω :=
  (⟨x, memℓp_infty (hx.imp fun _ h => Set.forall_mem_range.2 h)⟩ : lp E ∞)

omit [∀ k, InnerProductSpace ℂ (E k)] in
theorem exists_of (x : PreUltra E ω) : ∃ (y : ∀ k, E k) (hy : ∃ C : ℝ, ∀ k, ‖y k‖ ≤ C), x = of ω y hy :=
  ⟨seq ω x, ⟨‖seq ω x‖, fun k => lp.norm_apply_le_norm ENNReal.top_ne_zero _ k⟩, rfl⟩

theorem bdd_apply (A : ∀ k, E k →L[ℂ] F k) (hA : ∃ C : ℝ, ∀ k, ‖A k‖ ≤ C) (x : ∀ k, E k) (hx : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C) :
    ∃ C : ℝ, ∀ k, ‖A k (x k)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hx
  exact ⟨C * D, fun k => ((A k).le_opNorm _).trans
    (mul_le_mul (hC k) (hD k) (norm_nonneg _) ((norm_nonneg _).trans (hC k)))⟩

/-- A bounded sequence of operators acts on the bounded sequences. -/
def mapLin (A : ∀ k, E k →L[ℂ] F k) (hA : ∃ C : ℝ, ∀ k, ‖A k‖ ≤ C) : PreUltra E ω →ₗ[ℂ] PreUltra F ω where
  toFun x := of ω (fun k => A k (seq ω x k))
    (bdd_apply A hA _ ⟨‖seq ω x‖, fun k => lp.norm_apply_le_norm ENNReal.top_ne_zero _ k⟩)
  map_add' x y := by
    apply lp.ext
    funext k
    exact (A k).map_add (seq ω x k) (seq ω y k)
  map_smul' c x := by
    apply lp.ext
    funext k
    exact (A k).map_smul c (seq ω x k)

theorem norm_mapLin_le (A : ∀ k, E k →L[ℂ] F k) (hA : ∃ C : ℝ, ∀ k, ‖A k‖ ≤ C) (C : ℝ)
    (h : ∀ᶠ k in (ω : Filter ℕ), ‖A k‖ ≤ C) (x : PreUltra E ω) : ‖mapLin ω A hA x‖ ≤ C * ‖x‖ := by
  refine le_of_tendsto_of_tendsto (tendsto_norm ω (mapLin ω A hA x)) ((tendsto_norm ω x).const_mul C) ?_
  exact h.mono fun k hk => ((A k).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

/-- The same as a continuous operator. -/
noncomputable def mapCont (A : ∀ k, E k →L[ℂ] F k) (hA : ∃ C : ℝ, ∀ k, ‖A k‖ ≤ C) : PreUltra E ω →L[ℂ] PreUltra F ω :=
  (mapLin ω A hA).mkContinuous hA.choose (norm_mapLin_le ω A hA _ (Eventually.of_forall hA.choose_spec))

end PreUltra

namespace Ultra
variable {E F G : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)]
  [∀ k, InnerProductSpace ℂ (F k)] [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)] {ω : Ultrafilter ℕ}

open Classical in
/-- The class of a sequence; zero if the sequence is not bounded. -/
noncomputable def mk (ω : Ultrafilter ℕ) (x : ∀ k, E k) : Ultra E ω :=
  if h : ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C then ((PreUltra.of ω x h : PreUltra E ω) : UniformSpace.Completion (PreUltra E ω)) else 0

/-- A sequence is bounded. -/
def Bdd (x : ∀ k, E k) : Prop := ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C

theorem mk_of_bdd (x : ∀ k, E k) (hx : Bdd x) :
    mk ω x = ((PreUltra.of ω x hx : PreUltra E ω) : UniformSpace.Completion (PreUltra E ω)) := dite_eq_left hx

omit [∀ k, InnerProductSpace ℂ (E k)] in
theorem Bdd.add {x y : ∀ k, E k} (hx : Bdd x) (hy : Bdd y) : Bdd fun k => x k + y k := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hD k))⟩

theorem Bdd.smul (c : ℂ) {x : ∀ k, E k} (hx : Bdd x) : Bdd fun k => c • x k := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨‖c‖ * C, fun k => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))⟩

omit [∀ k, InnerProductSpace ℂ (E k)] in
theorem Bdd.sub {x y : ∀ k, E k} (hx : Bdd x) (hy : Bdd y) : Bdd fun k => x k - y k := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  exact ⟨C + D, fun k => (norm_sub_le _ _).trans (add_le_add (hC k) (hD k))⟩

theorem inner_mk (x y : ∀ k, E k) (hx : Bdd x) (hy : Bdd y) : Tendsto (fun k => ⟪x k, y k⟫_ℂ) ω (nhds ⟪mk ω x, mk ω y⟫_ℂ) := by
  rw [mk_of_bdd x hx, mk_of_bdd y hy, UniformSpace.Completion.inner_coe]
  exact PreUltra.tendsto_inner ω (PreUltra.of ω x hx) (PreUltra.of ω y hy)

theorem norm_mk (x : ∀ k, E k) (hx : Bdd x) : Tendsto (fun k => ‖x k‖) ω (nhds ‖mk ω x‖) := by
  rw [mk_of_bdd x hx, UniformSpace.Completion.norm_coe]
  exact PreUltra.tendsto_norm ω (PreUltra.of ω x hx)

theorem mk_add (x y : ∀ k, E k) (hx : Bdd x) (hy : Bdd y) : mk ω (fun k => x k + y k) = mk ω x + mk ω y := by
  rw [mk_of_bdd x hx, mk_of_bdd y hy, mk_of_bdd _ (hx.add hy), ← UniformSpace.Completion.coe_add]
  rfl

theorem mk_smul (c : ℂ) (x : ∀ k, E k) (hx : Bdd x) : mk ω (fun k => c • x k) = c • mk ω x := by
  rw [mk_of_bdd x hx, mk_of_bdd _ (hx.smul c), ← UniformSpace.Completion.coe_smul]
  rfl

theorem mk_sub (x y : ∀ k, E k) (hx : Bdd x) (hy : Bdd y) : mk ω (fun k => x k - y k) = mk ω x - mk ω y := by
  rw [mk_of_bdd x hx, mk_of_bdd y hy, mk_of_bdd _ (hx.sub hy), ← UniformSpace.Completion.coe_sub]
  rfl

theorem mk_congr (x y : ∀ k, E k) (hx : Bdd x) (hy : Bdd y) (h : Tendsto (fun k => ‖x k - y k‖) ω (nhds 0)) : mk ω x = mk ω y := by
  have h1 := norm_mk (ω := ω) _ (hx.sub hy)
  rw [mk_sub x y hx hy] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h1 h))

/-- Bounded sequences are dense; for a free ultrafilter they are everything. -/
theorem dense_mk : Dense {v : Ultra E ω | ∃ x : ∀ k, E k, Bdd x ∧ v = mk ω x} := by
  refine (UniformSpace.Completion.denseRange_coe (α := PreUltra E ω)).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, rfl⟩ := PreUltra.exists_of ω x
  exact ⟨y, hy, (mk_of_bdd y hy).symm⟩

/-- A closed property that holds for the classes of bounded sequences holds everywhere. -/
theorem induction_mk {p : Ultra E ω → Prop} (hp : IsClosed {v | p v}) (h : ∀ x : ∀ k, E k, Bdd x → p (mk ω x))
    (v : Ultra E ω) : p v := by
  have h1 : {v : Ultra E ω | ∃ x : ∀ k, E k, Bdd x ∧ v = mk ω x} ⊆ {v | p v} := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  exact hp.closure_subset_iff.2 h1 (dense_mk v)

theorem ext_mk {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {S T : Ultra E ω →L[ℂ] X}
    (h : ∀ x : ∀ k, E k, Bdd x → S (mk ω x) = T (mk ω x)) : S = T :=
  ContinuousLinearMap.ext fun v => induction_mk (p := fun v => S v = T v) (isClosed_eq S.continuous T.continuous) h v

theorem exists_mk [∀ k, CompleteSpace (E k)] (hω : (ω : Filter ℕ) ≤ atTop) (v : Ultra E ω) : ∃ x : ∀ k, E k, Bdd x ∧ v = mk ω x := by
  classical
  have h0 : ∀ n : ℕ, ∃ x : ∀ k, E k, Bdd x ∧ ‖v - mk ω x‖ < (1 / 2 : ℝ) ^ n := fun n => by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := (dense_mk (E := E) (ω := ω)).exists_dist_lt v (ε := (1 / 2 : ℝ) ^ n) (by positivity)
    exact ⟨x, hx, by rwa [dist_eq_norm] at h⟩
  choose y hyB hy using h0
  have h1 : ∀ n, ∀ᶠ k in (ω : Filter ℕ), ‖y (n + 1) k - y n k‖ < 2 * (1 / 2 : ℝ) ^ n := fun n => by
    refine (norm_mk (ω := ω) _ ((hyB (n + 1)).sub (hyB n))).eventually_lt_const ?_
    rw [mk_sub _ _ (hyB (n + 1)) (hyB n)]
    have h2 := norm_sub_le (v - mk ω (y n)) (v - mk ω (y (n + 1)))
    rw [sub_sub_sub_cancel_left] at h2
    have h3 := hy (n + 1)
    have h4 := hy n
    have h5 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    rw [pow_succ] at h3
    linarith
  let good : ℕ → ℕ → Prop := fun k n => ∀ m < n, ‖y (m + 1) k - y m k‖ < 2 * (1 / 2 : ℝ) ^ m
  have hgood : ∀ n, ∀ᶠ k in (ω : Filter ℕ), good k n := fun n => by
    have := (eventually_all_finite (Set.finite_lt_nat n) (l := (ω : Filter ℕ))).2 fun m _ => h1 m
    exact this
  let top : ℕ → ℕ := fun k => Nat.findGreatest (good k) k
  have htop : ∀ k, good k (top k) := fun k => Nat.findGreatest_spec (P := good k) (Nat.zero_le k) fun m hm => absurd hm (Nat.not_lt_zero m)
  have hx : Bdd fun k => y (top k) k := by
    obtain ⟨C, hC⟩ := hyB 0
    refine ⟨C + 4, fun k => ?_⟩
    have h2 := UltraCore.telescope (fun n => y n k) 0 (top k) (Nat.zero_le _) (htop k)
    have h3 : ‖y (top k) k‖ ≤ ‖y (top k) k - y 0 k‖ + ‖y 0 k‖ := by simpa using norm_add_le (y (top k) k - y 0 k) (y 0 k)
    have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ top k := by positivity
    have h5 := hC k
    simp only [pow_zero, mul_one] at h2
    linarith
  refine ⟨_, hx, ?_⟩
  have h2 : ∀ n : ℕ, ‖v - mk ω fun k => y (top k) k‖ ≤ 5 * (1 / 2 : ℝ) ^ n := fun n => by
    have h3 : ‖mk ω (fun k => y (top k) k) - mk ω (y n)‖ ≤ 4 * (1 / 2 : ℝ) ^ n := by
      rw [← mk_sub _ _ hx (hyB n)]
      refine le_of_tendsto (norm_mk _ (hx.sub (hyB n))) ?_
      filter_upwards [hgood n, hω (eventually_ge_atTop n)] with k hk hkn
      have h4 := UltraCore.telescope (fun n => y n k) n (top k) (Nat.le_findGreatest hkn hk) (htop k)
      have h5 : (0 : ℝ) < (1 / 2 : ℝ) ^ top k := by positivity
      linarith
    have h4 : ‖v - mk ω fun k => y (top k) k‖ ≤ ‖v - mk ω (y n)‖ + ‖mk ω (fun k => y (top k) k) - mk ω (y n)‖ := by
      rw [show (v - mk ω fun k => y (top k) k) = (v - mk ω (y n)) - (mk ω (fun k => y (top k) k) - mk ω (y n)) by abel]
      exact norm_sub_le _ _
    have h5 := hy n
    linarith
  have h3 : Tendsto (fun n : ℕ => 5 * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 5
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (ge_of_tendsto' h3 h2) (norm_nonneg _)))

open Classical in
/-- A bounded sequence of operators acts on the ultraproduct; zero if the sequence is not bounded. -/
noncomputable def map (ω : Ultrafilter ℕ) (A : ∀ k, E k →L[ℂ] F k) : Ultra E ω →L[ℂ] Ultra F ω :=
  if h : ∃ C : ℝ, ∀ k, ‖A k‖ ≤ C then (PreUltra.mapCont ω A h).completion else 0

/-- A sequence of operators is bounded. -/
def OpBdd (A : ∀ k, E k →L[ℂ] F k) : Prop := ∃ C : ℝ, ∀ k, ‖A k‖ ≤ C

theorem OpBdd.apply {A : ∀ k, E k →L[ℂ] F k} (hA : OpBdd A) {x : ∀ k, E k} (hx : Bdd x) : Bdd fun k => A k (x k) :=
  PreUltra.bdd_apply A hA x hx

theorem map_mk (A : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) (x : ∀ k, E k) (hx : Bdd x) : map ω A (mk ω x) = mk ω fun k => A k (x k) := by
  have h : map ω A = (PreUltra.mapCont ω A hA).completion := dite_eq_left hA
  rw [h, mk_of_bdd x hx, mk_of_bdd _ (hA.apply hx), ContinuousLinearMap.completion_apply_coe]
  rfl

theorem OpBdd.comp {B : ∀ k, F k →L[ℂ] G k} {A : ∀ k, E k →L[ℂ] F k} (hB : OpBdd B) (hA : OpBdd A) :
    OpBdd fun k => (B k).comp (A k) := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨D, hD⟩ := hA
  exact ⟨C * D, fun k => ((B k).opNorm_comp_le (A k)).trans
    (mul_le_mul (hC k) (hD k) (norm_nonneg _) ((norm_nonneg _).trans (hC k)))⟩

theorem OpBdd.add {A B : ∀ k, E k →L[ℂ] F k} (hA : OpBdd A) (hB : OpBdd B) : OpBdd fun k => A k + B k := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  exact ⟨C + D, fun k => (norm_add_le _ _).trans (add_le_add (hC k) (hD k))⟩

theorem OpBdd.sub {A B : ∀ k, E k →L[ℂ] F k} (hA : OpBdd A) (hB : OpBdd B) : OpBdd fun k => A k - B k := by
  obtain ⟨C, hC⟩ := hA
  obtain ⟨D, hD⟩ := hB
  exact ⟨C + D, fun k => (norm_sub_le _ _).trans (add_le_add (hC k) (hD k))⟩

theorem OpBdd.smul (c : ℂ) {A : ∀ k, E k →L[ℂ] F k} (hA : OpBdd A) : OpBdd fun k => c • A k := by
  obtain ⟨C, hC⟩ := hA
  exact ⟨‖c‖ * C, fun k => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _))⟩

theorem opBdd_id : OpBdd fun k => ContinuousLinearMap.id ℂ (E k) := ⟨1, fun _ => ContinuousLinearMap.norm_id_le⟩

theorem map_comp (B : ∀ k, F k →L[ℂ] G k) (A : ∀ k, E k →L[ℂ] F k) (hB : OpBdd B) (hA : OpBdd A) :
    (map ω B).comp (map ω A) = map ω fun k => (B k).comp (A k) := by
  refine ext_mk fun x hx => ?_
  rw [ContinuousLinearMap.comp_apply, map_mk A hA x hx, map_mk B hB _ (hA.apply hx), map_mk _ (hB.comp hA) x hx]
  rfl

theorem map_id : map ω (fun k => ContinuousLinearMap.id ℂ (E k)) = ContinuousLinearMap.id ℂ (Ultra E ω) := by
  refine ext_mk fun x hx => ?_
  rw [map_mk _ opBdd_id x hx]
  rfl

theorem map_add (A B : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) (hB : OpBdd B) : map ω (fun k => A k + B k) = map ω A + map ω B := by
  refine ext_mk fun x hx => ?_
  rw [_root_.add_apply, map_mk A hA x hx, map_mk B hB x hx, map_mk _ (hA.add hB) x hx,
    ← mk_add _ _ (hA.apply hx) (hB.apply hx)]
  rfl

theorem map_smul (c : ℂ) (A : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) : map ω (fun k => c • A k) = c • map ω A := by
  refine ext_mk fun x hx => ?_
  rw [_root_.smul_apply, map_mk A hA x hx, map_mk _ (hA.smul c) x hx, ← mk_smul _ _ (hA.apply hx)]
  rfl

theorem map_sub (A B : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) (hB : OpBdd B) : map ω (fun k => A k - B k) = map ω A - map ω B := by
  refine ext_mk fun x hx => ?_
  rw [_root_.sub_apply, map_mk A hA x hx, map_mk B hB x hx, map_mk _ (hA.sub hB) x hx,
    ← mk_sub _ _ (hA.apply hx) (hB.apply hx)]
  rfl

theorem OpBdd.adjoint [∀ k, CompleteSpace (E k)] [∀ k, CompleteSpace (F k)] {A : ∀ k, E k →L[ℂ] F k} (hA : OpBdd A) :
    OpBdd fun k => ContinuousLinearMap.adjoint (A k) := by
  obtain ⟨C, hC⟩ := hA
  exact ⟨C, fun k => (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A k)).trans_le (hC k)⟩

theorem adjoint_map [∀ k, CompleteSpace (E k)] [∀ k, CompleteSpace (F k)] (A : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) :
    ContinuousLinearMap.adjoint (map ω A) = map ω fun k => ContinuousLinearMap.adjoint (A k) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
  refine induction_mk (p := fun v => ⟪map ω (fun k => ContinuousLinearMap.adjoint (A k)) v, w⟫_ℂ = ⟪v, map ω A w⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x hx => ?_) v
  refine induction_mk (p := fun w => ⟪map ω (fun k => ContinuousLinearMap.adjoint (A k)) (mk ω x), w⟫_ℂ = ⟪mk ω x, map ω A w⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun y hy => ?_) w
  rw [map_mk _ hA.adjoint x hx, map_mk A hA y hy]
  refine tendsto_nhds_unique (inner_mk _ _ (hA.adjoint.apply hx) hy) ((inner_mk _ _ hx (hA.apply hy)).congr fun k => ?_)
  exact (ContinuousLinearMap.adjoint_inner_left (A k) (y k) (x k)).symm

/-- A bound that holds for almost all `k` holds in the limit. -/
theorem norm_map_le (A : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) (C : ℝ) (h : ∀ᶠ k in (ω : Filter ℕ), ‖A k‖ ≤ C) : ‖map ω A‖ ≤ C := by
  obtain ⟨k0, hk0⟩ := h.exists
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hk0) fun v => ?_
  refine induction_mk (p := fun v => ‖map ω A v‖ ≤ C * ‖v‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun x hx => ?_) v
  rw [map_mk A hA x hx]
  refine le_of_tendsto_of_tendsto (norm_mk _ (hA.apply hx)) ((norm_mk x hx).const_mul C) ?_
  exact h.mono fun k hk => ((A k).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

theorem map_congr (A B : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A) (hB : OpBdd B) (h : Tendsto (fun k => ‖A k - B k‖) ω (nhds 0)) :
    map ω A = map ω B := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [← map_sub A B hA hB, zero_add]
  exact norm_map_le _ (hA.sub hB) ε ((h.eventually_lt_const hε).mono fun _ hk => hk.le)

theorem map_nonneg [∀ k, CompleteSpace (E k)] (A : ∀ k, E k →L[ℂ] E k) (hA : OpBdd A) (h : ∀ᶠ k in (ω : Filter ℕ), (A k).IsPositive) :
    (map ω A).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  have hc : IsClosed {z : ℂ | (RCLike.re z : ℂ) = z ∧ 0 ≤ RCLike.re z} :=
    (isClosed_eq (Complex.continuous_ofReal.comp Complex.continuous_re) continuous_id).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have hq : Continuous fun v : Ultra E ω => ⟪map ω A v, v⟫_ℂ := by fun_prop
  refine fun v => induction_mk (p := fun v => ⟪map ω A v, v⟫_ℂ ∈ {z : ℂ | (RCLike.re z : ℂ) = z ∧ 0 ≤ RCLike.re z})
    (hc.preimage hq) (fun x hx => ?_) v
  rw [map_mk A hA x hx]
  exact hc.mem_of_tendsto (inner_mk _ _ (hA.apply hx) hx)
    (h.mono fun k hk => (ContinuousLinearMap.isPositive_iff_complex (A k)).1 hk (x k))

/-- Polynomials of operators pass to the ultraproduct. -/
theorem map_aeval (A : ∀ k, E k →L[ℂ] E k) (hA : OpBdd A) (p : Polynomial ℝ) :
    OpBdd (fun k => Polynomial.aeval (A k) p) ∧ map ω (fun k => Polynomial.aeval (A k) p) = Polynomial.aeval (map ω A) p := by
  have hC : ∀ c : ℝ, OpBdd (fun k => algebraMap ℝ (E k →L[ℂ] E k) c) ∧
      map ω (fun k => algebraMap ℝ (E k →L[ℂ] E k) c) = algebraMap ℝ (Ultra E ω →L[ℂ] Ultra E ω) c := fun c => by
    have h1 : (fun k => algebraMap ℝ (E k →L[ℂ] E k) c) = fun k => (c : ℂ) • ContinuousLinearMap.id ℂ (E k) := by
      funext k
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1]
    refine ⟨opBdd_id.smul _, ?_⟩
    rw [map_smul _ _ opBdd_id, map_id, Algebra.algebraMap_eq_smul_one]
    rfl
  induction p using Polynomial.induction_on with
  | C c => simpa only [Polynomial.aeval_C] using hC c
  | add p q hp hq =>
    simp only [_root_.map_add]
    exact ⟨hp.1.add hq.1, by rw [map_add _ _ hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n c h =>
    simp only [pow_succ, ← mul_assoc]
    simp only [map_mul (Polynomial.aeval _) (_ * _) Polynomial.X, Polynomial.aeval_X]
    refine ⟨h.1.comp hA, ?_⟩
    rw [← h.2]
    exact (map_comp _ _ h.1 hA).symm

/-- The continuous functional calculus passes to the ultraproduct. -/
theorem map_cfc [∀ k, CompleteSpace (E k)] (A : ∀ k, E k →L[ℂ] E k) (hA : OpBdd A) (hs : ∀ k, IsSelfAdjoint (A k)) (C : ℝ)
    (hC : ∀ k, ‖A k‖ ≤ C) (f : ℝ → ℝ) (hf : Continuous f) :
    cfc f (map ω A) = map ω fun k => cfc f (A k) := by
  have hT : IsSelfAdjoint (map ω A) := by
    refine ContinuousLinearMap.isSelfAdjoint_iff'.2 ((adjoint_map A hA).trans ?_)
    congr 1
    funext k
    exact ContinuousLinearMap.isSelfAdjoint_iff'.1 (hs k)
  have hTC : ‖map ω A‖ ≤ C := norm_map_le A hA C (Eventually.of_forall hC)
  have hfB : OpBdd fun k => cfc f (A k) := by
    obtain ⟨D, hD⟩ := UltraCore.exists_norm_cfc_le f hf C
    exact ⟨D, fun k => hD (E k) (A k) (hC k)⟩
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-C) C f hf.continuousOn (ε / 2) (half_pos hε)
  have hp' : ∀ x ∈ Set.Icc (-C) C, |p.eval x - f x| ≤ ε / 2 := fun x hx => (hp x hx).le
  obtain ⟨hpB, hpm⟩ := map_aeval (ω := ω) A hA p
  have h1 := UltraCore.norm_cfc_sub_aeval_le (map ω A) hT C hTC f hf p (ε / 2) (half_pos hε).le hp'
  have h2 : ‖map ω (fun k => cfc f (A k)) - Polynomial.aeval (map ω A) p‖ ≤ ε / 2 := by
    rw [← hpm, ← map_sub _ _ hfB hpB]
    exact norm_map_le _ (hfB.sub hpB) _ (Eventually.of_forall fun k =>
      UltraCore.norm_cfc_sub_aeval_le (A k) (hs k) C (hC k) f hf p (ε / 2) (half_pos hε).le hp')
  have h3 := norm_sub_le (cfc f (map ω A) - Polynomial.aeval (map ω A) p)
    (map ω (fun k => cfc f (A k)) - Polynomial.aeval (map ω A) p)
  rw [sub_sub_sub_cancel_right] at h3
  linarith

theorem bdd_sum {N : ℕ} (s : Finset (Fin N)) (y : Fin N → ∀ k, E k) (hy : ∀ j, Bdd (y j)) :
    Bdd (fun k => ∑ j ∈ s, y j k) ∧ mk ω (fun k => ∑ j ∈ s, y j k) = ∑ j ∈ s, mk ω (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Bdd fun k => (0 : E k) := ⟨0, fun _ => by simp⟩
    refine ⟨by simpa using h0, ?_⟩
    have h1 := mk_smul (ω := ω) 0 _ h0
    simpa using h1
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ⟨(hy j).add ih.1, by rw [mk_add _ _ (hy j) ih.1, ih.2]⟩

/-- Operators whose ranges have frames of `N` vectors have a limit with values in the span of the limit vectors. -/
theorem map_mem_span {N : ℕ} (B : ∀ k, E k →L[ℂ] F k) (hB : OpBdd B) (e : ∀ k, Fin N → F k) (he : ∀ k j, ‖e k j‖ ≤ 1)
    (h : ∀ k x, ∑ j, ⟪e k j, B k x⟫_ℂ • e k j = B k x) (v : Ultra E ω) :
    map ω B v ∈ Submodule.span ℂ (Set.range fun j => mk ω fun k => e k j) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => mk ω fun k => e k j)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hcl : IsClosed (Submodule.span ℂ (Set.range fun j => mk ω fun k => e k j) : Set (Ultra F ω)) :=
    Submodule.isClosed_of_finiteDimensional _
  refine induction_mk (p := fun v => map ω B v ∈ Submodule.span ℂ (Set.range fun j => mk ω fun k => e k j))
    (hcl.preimage (map ω B).continuous) (fun x hx => ?_) v
  have heB : ∀ j, Bdd fun k => e k j := fun j => ⟨1, fun k => he k j⟩
  let c : Fin N → ℂ := fun j => ⟪mk ω (fun k => e k j), mk ω (fun k => B k (x k))⟫_ℂ
  have hc : ∀ j, Tendsto (fun k => ‖⟪e k j, B k (x k)⟫_ℂ - c j‖) ω (nhds 0) := fun j =>
    tendsto_iff_norm_sub_tendsto_zero.1 (inner_mk _ _ (heB j) (hB.apply hx))
  obtain ⟨hsB, hsm⟩ := bdd_sum (ω := ω) Finset.univ (fun j k => c j • e k j) fun j => (heB j).smul (c j)
  have h1 : mk ω (fun k => B k (x k)) = mk ω fun k => ∑ j, c j • e k j := by
    refine mk_congr _ _ (hB.apply hx) hsB ?_
    have h2 : Tendsto (fun k => ∑ j, ‖⟪e k j, B k (x k)⟫_ℂ - c j‖) ω (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => hc j
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h2
    conv_lhs => rw [← h k (x k), ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_smul, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he k j)
  rw [map_mk B hB x hx, h1, hsm]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mk_smul _ _ (heB j)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Limits of operators of bounded rank have bounded rank, and uniform limits of those are compact. -/
theorem compact_of_finiteRank [∀ k, CompleteSpace (F k)] (A : ∀ k, E k →L[ℂ] F k) (hA : OpBdd A)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ᶠ k in (ω : Filter ℕ), ∃ B : E k →L[ℂ] F k, ‖A k - B‖ ≤ ε ∧ Module.Finite ℂ (LinearMap.range B.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range B.toLinearMap) ≤ N) : IsCompactOperator (map ω A) := by
  classical
  have hcl : IsClosed {T : Ultra E ω →L[ℂ] Ultra F ω | IsCompactOperator T} := isClosed_setOfPred_isCompactOperator
  refine hcl.closure_subset ((Metric.mem_closure_iff (α := Ultra E ω →L[ℂ] Ultra F ω)).2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨C, hC⟩ := hA
  have h1 : ∀ k, ∃ (B : E k →L[ℂ] F k) (e : Fin N → F k), ‖B‖ ≤ C + ε / 2 ∧ (∀ j, ‖e j‖ ≤ 1) ∧
      (∀ x, ∑ j, ⟪e j, B x⟫_ℂ • e j = B x) ∧ ((∃ B : E k →L[ℂ] F k, ‖A k - B‖ ≤ ε / 2 ∧
        Module.Finite ℂ (LinearMap.range B.toLinearMap) ∧ Module.finrank ℂ (LinearMap.range B.toLinearMap) ≤ N) → ‖A k - B‖ ≤ ε / 2) := by
    intro k
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC k)
    by_cases hk : ∃ B : E k →L[ℂ] F k, ‖A k - B‖ ≤ ε / 2 ∧ Module.Finite ℂ (LinearMap.range B.toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range B.toLinearMap) ≤ N
    · obtain ⟨B, hB1, hB2, hB3⟩ := hk
      obtain ⟨e, he1, he2⟩ := UltraCore.exists_frame (LinearMap.range B.toLinearMap) hB2 N hB3
      refine ⟨B, e, ?_, he1, fun x => he2 _ ⟨x, rfl⟩, fun _ => hB1⟩
      have h2 : ‖B‖ ≤ ‖A k‖ + ‖A k - B‖ := by simpa using norm_sub_le (A k) (A k - B)
      exact h2.trans (add_le_add (hC k) hB1)
    · exact ⟨0, 0, by simpa using by positivity, by simp, by simp, fun h => absurd h hk⟩
  choose B e hB1 he1 he2 hB2 using h1
  have hB : OpBdd B := ⟨_, hB1⟩
  refine ⟨map ω B, ?_, ?_⟩
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j => mk ω fun k => e k j)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact UltraCore.compact_of_mem (map ω B) _ (map_mem_span B hB e he1 he2)
  · have h2 : ‖map ω A - map ω B‖ ≤ ε / 2 := by
      rw [← map_sub A B ⟨C, hC⟩ hB]
      exact norm_map_le _ (OpBdd.sub ⟨C, hC⟩ hB) (ε / 2) (hN.mono fun k hk => hB2 k hk)
    exact (dist_eq_norm (map ω A) (map ω B)).trans_lt (h2.trans_lt (half_lt_self hε))

end Ultra

end PartTwoCore
