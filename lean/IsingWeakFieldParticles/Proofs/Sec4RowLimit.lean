-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import PartTwoCore.Embedding
public import IsingWeakFieldParticles.Defs.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Simultaneous approximation in the row Hilbert spaces

A vector approximable by local readings in the ultraproduct is a continuum
vector. For a finite collection one sequence of scales works simultaneously
for all translated heat contractions. The translations need not be countable.
-/
@[expose] public section
noncomputable section
open PartTwoCore Filter Topology
open scoped InnerProductSpace
namespace IsingWeakFieldParticles.Rows

variable {A K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
  (D : OSData A K E) (ω : Ultrafilter ℕ)

def Represents (l : Filter ℕ) (x : ∀ k, E k) (v : K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : A, ‖v - D.vec a‖ < ε ∧ ∀ᶠ k in l, ‖x k - D.row a k‖ < ε

theorem realize [CompleteSpace K] (hω : (ω : Filter ℕ) ≤ atTop)
    {x : ∀ k, E k} (hb : Ultra.Bdd x) (ha : Approx D ω x) :
    ∃ v, Represents D (ω : Filter ℕ) x v := by
  obtain ⟨I,hI⟩ := D.exists_embedding hω
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∃ a, ‖Ultra.mk ω x - I (D.vec a)‖ < ε ∧
        ∀ᶠ k in (ω : Filter ℕ), ‖x k - D.row a k‖ < ε := by
    obtain ⟨a,hh⟩ := ha _ (half_pos hε)
    have ht := Ultra.norm_mk (ω := ω) _ (hb.sub (D.row_bdd a))
    rw [Ultra.mk_sub x (D.row a) hb (D.row_bdd a), ← hI a] at ht
    exact ⟨a,(le_of_tendsto ht (hh.mono fun _ h => h.le)).trans_lt (half_lt_self hε),
      hh.mono fun _ h => h.trans (half_lt_self hε)⟩
  have hm : Ultra.mk ω x ∈ Set.range I := by
    rw [← I.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨a,ha,_⟩ := hclose ε hε
    exact ⟨_,⟨D.vec a,rfl⟩,by rwa [dist_eq_norm]⟩
  obtain ⟨v,hv⟩ := hm
  refine ⟨v,fun ε hε => ?_⟩
  obtain ⟨a,ha,hk⟩ := hclose ε hε
  rw [← hv,← map_sub,I.norm_map] at ha
  exact ⟨a,ha,hk⟩

theorem choose_scales {ι : Type} [Fintype ι] (hω : (ω : Filter ℕ) ≤ atTop)
    (x : ι → ∀ k, E k) (v : ι → K)
    (h : ∀ i, Represents D (ω : Filter ℕ) (x i) (v i)) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ i, Represents D (map R atTop) (x i) (v i) := by
  let δ := fun m : ℕ => 1 / ((m:ℝ) + 1)
  choose a ha he using fun (m : ℕ) (i : ι) => h i (δ m) (by unfold δ; positivity)
  have hlarge (n : ℕ) : ∀ᶠ k in (ω : Filter ℕ),
      n ≤ k ∧ ∀ m ∈ Finset.range (n+1), ∀ i, ‖x i k - D.row (a m i) k‖ < δ m := by
    refine ((eventually_ge_atTop n).filter_mono hω).and ?_
    simp only [eventually_all_finset,eventually_all]
    exact fun m _ i => he m i
  choose R hR hk using fun n => (hlarge n).exists
  refine ⟨R,tendsto_atTop_mono hR tendsto_id,fun i ε hε => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  refine ⟨a m i,(ha m i).trans hm,?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (hk n m (Finset.mem_range.mpr (by omega)) i).trans hm

private lemma diff_bound {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T : X →L[ℂ] X) (hT : ‖T‖ ≤ 1) (x y a b : X) :
    ‖⟪x,T y⟫_ℂ - ⟪a,T b⟫_ℂ‖ ≤ ‖x-a‖ * ‖y‖ + ‖a‖ * ‖y-b‖ := by
  have h (z) : ‖T z‖ ≤ ‖z‖ :=
    (T.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  have he : ⟪x,T y⟫_ℂ - ⟪a,T b⟫_ℂ = ⟪x-a,T y⟫_ℂ + ⟪a,T (y-b)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]; ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))))

theorem extend_pair {l : Filter ℕ} (hl : l ≤ atTop)
    {x y : ∀ k, E k} {v w : K} (hx : Represents D l x v) (hy : Represents D l y w)
    (bx : Ultra.Bdd x) (by' : Ultra.Bdd y)
    (T : ∀ k, E k →L[ℂ] E k) (S : K →L[ℂ] K)
    (hT : ∀ k, ‖T k‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (ht : ∀ a b, Tendsto (fun k => ⟪D.row a k,T k (D.row b k)⟫_ℂ)
      atTop (𝓝 ⟪D.vec a,S (D.vec b)⟫_ℂ)) :
    Tendsto (fun k => ⟪x k,T k (y k)⟫_ℂ) l (𝓝 ⟪v,S w⟫_ℂ) := by
  obtain ⟨B,hB⟩ := bx
  obtain ⟨C,hC⟩ := by'
  have hb := (norm_nonneg _).trans (hB 0)
  have hc := (norm_nonneg _).trans (hC 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := B+C+‖v‖+‖w‖+4
  have hm : 0 < M := by unfold M; positivity
  let δ := min 1 (ε / M)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hδ : δ*M ≤ ε := (le_div_iff₀ hm).mp (min_le_right _ _)
  obtain ⟨a,hav,hea⟩ := hx δ hd
  obtain ⟨b,hbw,heb⟩ := hy δ hd
  have he := ((ht a b).mono_left hl).eventually (Metric.ball_mem_nhds _ hd)
  filter_upwards [hea,heb,he] with k hk hq hp
  rw [dist_eq_norm] at hp
  rw [dist_eq_norm]
  have hka : ‖D.row a k‖ ≤ B+1 := by
    simpa only [sub_sub_cancel] using
      (norm_sub_le (x k) (x k - D.row a k)).trans (add_le_add (hB k) (hk.le.trans hd1))
  have hva : ‖D.vec a‖ ≤ ‖v‖+1 := by
    simpa only [sub_sub_cancel] using
      (norm_sub_le v (v - D.vec a)).trans (add_le_add le_rfl (hav.le.trans hd1))
  have h1 := (diff_bound (T k) (hT k) (x k) (y k) (D.row a k) (D.row b k)).trans
    (add_le_add (mul_le_mul hk.le (hC k) (norm_nonneg _) hd.le)
      (mul_le_mul hka hq.le (norm_nonneg _) (by positivity)))
  have h2 := (diff_bound S hS v w (D.vec a) (D.vec b)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hav.le (norm_nonneg _))
      (mul_le_mul hva hbw.le (norm_nonneg _) (by positivity)))
  have h3 := norm_sub_le_norm_sub_add_norm_sub ⟪x k,T k (y k)⟫_ℂ
    ⟪D.row a k,T k (D.row b k)⟫_ℂ ⟪v,S w⟫_ℂ
  have h4 := norm_sub_le_norm_sub_add_norm_sub ⟪D.row a k,T k (D.row b k)⟫_ℂ
    ⟪D.vec a,S (D.vec b)⟫_ℂ ⟪v,S w⟫_ℂ
  rw [norm_sub_rev ⟪D.vec a,S (D.vec b)⟫_ℂ ⟪v,S w⟫_ℂ] at h4
  dsimp only [M] at hδ
  linarith

end IsingWeakFieldParticles.Rows
