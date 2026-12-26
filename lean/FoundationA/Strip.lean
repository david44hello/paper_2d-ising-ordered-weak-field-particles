-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Defs
public import FoundationA.Perron
public import FoundationA.Gap

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped Matrix InnerProductSpace

noncomputable section

namespace TransferGap

private theorem outer_posSemidef {α : Type*} [Fintype α] (v : α → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

private theorem posSemidef_map_exp {α : Type*} [Fintype α]
    {K : Matrix α α ℝ} (hK : K.PosSemidef) : (K.map Real.exp).PosSemidef := by
  let P (n : ℕ) := K.map (fun t => t ^ n)
  have hP (n : ℕ) : (P n).PosSemidef := by
    induction n with
    | zero =>
      let e : α → ℝ := fun _ => 1
      have h0 : P 0 = Matrix.vecMulVec e e := by
        ext a b
        simp only [P, Matrix.map_apply, pow_zero, Matrix.vecMulVec_apply, e, one_mul]
      rw [h0]
      exact outer_posSemidef e
    | succ n ih =>
      have hs : P (n + 1) = P n ⊙ K := by
        ext a b
        simp only [P, Matrix.map_apply, Matrix.hadamard_apply, pow_succ]
      rw [hs]
      exact ih.hadamard hK
  let B (n : ℕ) := (n.factorial : ℝ)⁻¹ • P n
  have hB (n : ℕ) : (B n).PosSemidef :=
    (hP n).smul (show 0 ≤ (n.factorial : ℝ)⁻¹ by positivity)
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, B n)
      atTop (𝓝 (K.map Real.exp)) := by
    change Tendsto (fun (N : ℕ) (a b : α) => (∑ n ∈ Finset.range N, B n) a b)
      atTop (𝓝 (fun a b => Real.exp (K a b)))
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp only [Matrix.sum_apply, B, Matrix.smul_apply, smul_eq_mul, P,
      Matrix.map_apply, inv_mul_eq_div, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (K a b)).tendsto_sum_nat
  exact (isClosed_setOfPred_posSemidef (n := α) (R := ℝ)).mem_of_tendsto hlim
    (Eventually.of_forall fun N =>
      Matrix.posSemidef_sum (x := B) (Finset.range N) fun n _ => hB n)

structure Strip (α ι : Type*) where
  weight : α → ℝ
  x : ι → α → ℝ
  J : ι → ℝ
  weight_pos : ∀ a, 0 < weight a
  J_nonneg : ∀ i, 0 ≤ J i

namespace Strip

def spinRow {I σ : Type*} (spin : σ → ℝ) (U : (I → σ) → ℝ)
    (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i) : Strip (I → σ) I where
  weight a := Real.exp (U a / 2)
  x i a := spin (a i)
  J := J
  weight_pos _ := Real.exp_pos _
  J_nonneg := hJ

def isingRow {I : Type*} [Fintype I] (K : I → I → ℝ) (g J : I → ℝ)
    (hJ : ∀ i, 0 ≤ J i) : Strip (I → Bool) I :=
  spinRow LatticeGibbs.spin (LatticeGibbs.interaction K g) J hJ

abbrev CenteredIndex (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α] :=
  {j : α // j ≠ topEigIdx}

variable {α ι : Type*} [Fintype ι] (s : Strip α ι)

def V : Matrix α α ℝ :=
  Matrix.of fun a b => s.weight a * s.weight b *
    Real.exp (∑ i, s.J i * s.x i a * s.x i b)

theorem V_apply (a b : α) :
    s.V a b = s.weight a * s.weight b *
      Real.exp (∑ i, s.J i * s.x i a * s.x i b) :=
  rfl

theorem V_pos (a b : α) : 0 < s.V a b :=
  mul_pos (mul_pos (s.weight_pos a) (s.weight_pos b)) (Real.exp_pos _)

variable [Fintype α]

theorem V_posSemidef : s.V.PosSemidef := by
  let K : Matrix α α ℝ := ∑ i, s.J i • Matrix.vecMulVec (s.x i) (s.x i)
  have hK : K.PosSemidef := by
    unfold K
    apply Matrix.posSemidef_sum
    intro i _
    exact (outer_posSemidef (s.x i)).smul (s.J_nonneg i)
  have hV : s.V = Matrix.vecMulVec s.weight s.weight ⊙ K.map Real.exp := by
    ext a b
    simp only [V_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      Matrix.map_apply, K, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hV]
  exact (outer_posSemidef s.weight).hadamard (posSemidef_map_exp hK)

theorem V_isHermitian : s.V.IsHermitian :=
  s.V_posSemidef.isHermitian

theorem V_isSymm : s.V.IsSymm :=
  s.V_isHermitian.isSymm

variable [DecidableEq α]

def eigenvalue (j : α) : ℝ :=
  s.V_isHermitian.eigenvalues j

theorem eigenvalue_nonneg (j : α) : 0 ≤ s.eigenvalue j :=
  s.V_posSemidef.eigenvalues_nonneg j

variable [Nonempty α]

theorem top_pos : 0 < s.eigenvalue topEigIdx :=
  (symmetric_perron_frobenius s.V_isHermitian s.V_pos).1

theorem top_same_sign (a b : α) :
    0 < ⇑(s.V_isHermitian.eigenvectorBasis topEigIdx) a *
      ⇑(s.V_isHermitian.eigenvectorBasis topEigIdx) b :=
  (symmetric_perron_frobenius s.V_isHermitian s.V_pos).2.1 a b

theorem eigenvalue_lt_top (j : α) (hj : j ≠ topEigIdx) :
    s.eigenvalue j < s.eigenvalue topEigIdx :=
  lt_of_le_of_lt (le_abs_self _)
    ((symmetric_perron_frobenius s.V_isHermitian s.V_pos).2.2 j hj)

theorem eigenvalue_eq_top_iff (j : α) :
    s.eigenvalue j = s.eigenvalue topEigIdx ↔ j = topEigIdx := by
  constructor
  · intro h
    by_contra hj
    exact (s.eigenvalue_lt_top j hj).ne h
  · rintro rfl
    rfl

theorem top_simple :
    Polynomial.rootMultiplicity (s.eigenvalue topEigIdx) s.V.charpoly = 1 := by
  rw [← Polynomial.count_roots, s.V_isHermitian.roots_charpoly_eq_eigenvalues,
    Multiset.count_map]
  change (Finset.univ.filter fun j : α =>
    s.eigenvalue topEigIdx = s.eigenvalue j).card = 1
  refine Finset.card_eq_one.mpr ⟨topEigIdx, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact eq_comm.trans (s.eigenvalue_eq_top_iff j)

def ratio (j : CenteredIndex α) : ℝ :=
  s.eigenvalue j.1 / s.eigenvalue topEigIdx

theorem ratio_nonneg (j : CenteredIndex α) : 0 ≤ s.ratio j :=
  div_nonneg (s.eigenvalue_nonneg j.1) s.top_pos.le

theorem ratio_lt_one (j : CenteredIndex α) : s.ratio j < 1 :=
  (div_lt_one s.top_pos).mpr (s.eigenvalue_lt_top j.1 j.2)

def centered :
    EuclideanSpace ℝ (CenteredIndex α) →L[ℝ] EuclideanSpace ℝ (CenteredIndex α) :=
  Matrix.toEuclideanCLM (n := CenteredIndex α) (𝕜 := ℝ) (Matrix.diagonal s.ratio)

theorem centered_apply (v : EuclideanSpace ℝ (CenteredIndex α)) (j : CenteredIndex α) :
    s.centered v j = s.ratio j * v j := by
  simp only [centered, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

theorem centered_inner (v w : EuclideanSpace ℝ (CenteredIndex α)) :
    ⟪v, s.centered w⟫_ℝ = ∑ j, s.ratio j * (v j * w j) := by
  rw [centered, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem norm_centered : ‖s.centered‖ = ‖s.ratio‖ := by
  rw [centered, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]

theorem norm_centered_lt_one : ‖s.centered‖ < 1 := by
  rw [s.norm_centered, pi_norm_lt_iff zero_lt_one]
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (s.ratio_nonneg j)]
  exact s.ratio_lt_one j

theorem ratio_mem_Icc (j : CenteredIndex α) :
    s.ratio j ∈ Set.Icc 0 ‖s.centered‖ := by
  refine ⟨s.ratio_nonneg j, ?_⟩
  rw [s.norm_centered]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (s.ratio_nonneg j)] using
    norm_le_pi_norm s.ratio j

theorem centered_stepBound : StepBound s.centered ‖s.centered‖ :=
  fun v => s.centered.le_opNorm v

theorem centered_positiveContraction : PositiveContraction s.centered := by
  constructor
  · intro v w
    rw [real_inner_comm w (s.centered v), s.centered_inner, s.centered_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (w j) (v j)]
  · intro v
    rw [s.centered_inner]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (s.ratio_nonneg j) (mul_self_nonneg (v j))
  · intro v
    exact (s.centered_stepBound v).trans
      (mul_le_of_le_one_left (norm_nonneg v) s.norm_centered_lt_one.le)

theorem spectral_gap :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      (∀ j : α, j ≠ topEigIdx →
        s.eigenvalue j / s.eigenvalue topEigIdx ∈ Set.Icc 0 r) ∧
      PositiveContraction s.centered ∧ StepBound s.centered r := by
  refine ⟨‖s.centered‖, norm_nonneg _, s.norm_centered_lt_one, ?_,
    s.centered_positiveContraction, s.centered_stepBound⟩
  intro j hj
  exact s.ratio_mem_Icc ⟨j, hj⟩

end Strip

end TransferGap

end
