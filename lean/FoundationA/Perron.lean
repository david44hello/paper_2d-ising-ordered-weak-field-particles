module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
/- Adapted from IsingDfinite.CylinderTransfer, symmetric Perron–Frobenius theorem.
MIT License

Copyright (c) 2026 Repository Contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace TransferGap
noncomputable section
open scoped BigOperators Matrix
private lemma abs_sum_lt_sum_abs_of_pos_neg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hf₁ : 0 < f i₁) (hf₂ : f i₂ < 0) :
    |∑ i ∈ s, f i| < ∑ i ∈ s, |f i| := by
  rw [abs_lt]
  constructor
  · have h1 : -|f i₁| < f i₁ := by
      rw [abs_of_pos hf₁]; linarith
    have hrest : ∑ i ∈ s.erase i₁, (-|f i|) ≤ ∑ i ∈ s.erase i₁, f i :=
      Finset.sum_le_sum fun i _ => neg_abs_le (f i)
    have hsum1 : -(∑ i ∈ s, |f i|) = -|f i₁| + ∑ i ∈ s.erase i₁, (-|f i|) := by
      rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ hi₁]
    have hsum2 : ∑ i ∈ s, f i = f i₁ + ∑ i ∈ s.erase i₁, f i :=
      (Finset.add_sum_erase _ _ hi₁).symm
    linarith
  · have h2 : f i₂ < |f i₂| := by
      rw [abs_of_neg hf₂]; linarith
    have hrest : ∑ i ∈ s.erase i₂, f i ≤ ∑ i ∈ s.erase i₂, |f i| :=
      Finset.sum_le_sum fun i _ => le_abs_self (f i)
    have hsum1 : ∑ i ∈ s, f i = f i₂ + ∑ i ∈ s.erase i₂, f i :=
      (Finset.add_sum_erase _ _ hi₂).symm
    have hsum2 : ∑ i ∈ s, |f i| = |f i₂| + ∑ i ∈ s.erase i₂, |f i| :=
      (Finset.add_sum_erase _ _ hi₂).symm
    linarith

/-- The index of the largest eigenvalue of a real Hermitian matrix `M` on a nonempty finite type. -/
@[expose] public def topEigIdx {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] : α :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))) ⟨0, Fintype.card_pos⟩

public lemma eigenvalues_le_topEig {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (i : α) :
    hM.eigenvalues i ≤ hM.eigenvalues topEigIdx := by
  unfold Matrix.IsHermitian.eigenvalues topEigIdx
  rw [Equiv.symm_apply_apply]
  exact hM.eigenvalues₀_antitone (Fin.zero_le _)

private lemma euclidean_basis_expand {α : Type*} [Fintype α] [DecidableEq α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) (w : α → ℝ) :
    w = ∑ i : α, (dotProduct (⇑(b i)) w) • ⇑(b i) := by
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 w
  have hx : x = ∑ i : α, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
  have hlin : w = ∑ i : α, (WithLp.linearEquiv 2 ℝ (α → ℝ)) ((inner ℝ (b i) x) • b i) := by
    have h1 := congrArg (WithLp.linearEquiv 2 ℝ (α → ℝ)) hx
    rw [map_sum] at h1
    exact h1
  refine hlin.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma orthonormal_dotProduct_self {α : Type*} [Fintype α] [DecidableEq α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) (i : α) :
    dotProduct (⇑(b i)) (⇑(b i)) = 1 := by
  have h := b.orthonormal.1 i
  have hsq : ‖b i‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  simpa only [dotProduct, sq] using hsq

private lemma quad_form_eq_spectral_sum {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (w : α → ℝ) :
    dotProduct w (M *ᵥ w) =
      ∑ i : α, hM.eigenvalues i * (dotProduct (⇑(hM.eigenvectorBasis i)) w) ^ 2 := by
  let b := hM.eigenvectorBasis
  have hw : w = ∑ i : α, (dotProduct (⇑(b i)) w) • ⇑(b i) := euclidean_basis_expand b w
  have hMw : M *ᵥ w = ∑ i : α, (dotProduct (⇑(b i)) w * hM.eigenvalues i) • ⇑(b i) := by
    conv_lhs => rw [hw]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul]
  rw [hMw, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w (⇑(b i))]
  ring

private lemma dotProduct_self_eq_spectral_sum {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (w : α → ℝ) :
    dotProduct w w = ∑ i : α, (dotProduct (⇑(hM.eigenvectorBasis i)) w) ^ 2 := by
  let b := hM.eigenvectorBasis
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 w
  have hnorm := b.sum_sq_norm_inner_right x
  have hlhs : ∑ i : α, ‖inner ℝ (b i) x‖ ^ 2 = ∑ i : α, (dotProduct (⇑(b i)) w) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
  have hrhs : ‖x‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x, Real.norm_eq_abs, sq_abs, dotProduct]
    refine Finset.sum_congr rfl fun a _ => sq (w a)
  linarith

private lemma quad_form_le_topEig {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (w : α → ℝ) :
    dotProduct w (M *ᵥ w) ≤ hM.eigenvalues topEigIdx * dotProduct w w := by
  rw [quad_form_eq_spectral_sum hM w, dotProduct_self_eq_spectral_sum hM w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_topEig hM i) (sq_nonneg _)

/-- **Symmetric Perron–Frobenius Theorem**:
For any real symmetric matrix `M` on a finite nonempty type with strictly positive entries:
1. The top eigenvalue `lam₀ = hM.eigenvalues topEigIdx` is strictly positive (`0 < lam₀`);
2. The top eigenvector `v₀ = ⇑(hM.eigenvectorBasis topEigIdx)` has strictly nonzero entries of
   constant sign (`∀ a b, 0 < v₀ a * v₀ b`);
3. Every other eigenvalue `lam_j` (`j ≠ topEigIdx`) satisfies `|lam_j| < lam₀` strictly. -/
public theorem symmetric_perron_frobenius {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (hpos : ∀ a b : α, 0 < M a b) :
    0 < hM.eigenvalues topEigIdx ∧
    (∀ a b : α, 0 < ⇑(hM.eigenvectorBasis topEigIdx) a * ⇑(hM.eigenvectorBasis topEigIdx) b) ∧
    (∀ j : α, j ≠ topEigIdx → |hM.eigenvalues j| < hM.eigenvalues topEigIdx) := by
  set i₀ : α := topEigIdx
  set lam₀ : ℝ := hM.eigenvalues i₀
  set v : α → ℝ := ⇑(hM.eigenvectorBasis i₀)
  let u : α → ℝ := fun a => |v a|
  have hv_norm : dotProduct v v = 1 := orthonormal_dotProduct_self hM.eigenvectorBasis i₀
  have hu_norm : dotProduct u u = 1 := by
    have : dotProduct u u = dotProduct v v := by
      simp only [dotProduct, u]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sq, sq_abs, sq]
    rw [this, hv_norm]
  have hv_quad : dotProduct v (M *ᵥ v) = lam₀ := by
    rw [hM.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hv_le_u : dotProduct v (M *ᵥ v) ≤ dotProduct u (M *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h1 : v a * (M a b * v b) = M a b * (v a * v b) := by ring
    have h2 : |v a| * (M a b * |v b|) = M a b * (|v a| * |v b|) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hpos a b).le
  have hu_le_lam : dotProduct u (M *ᵥ u) ≤ lam₀ := by
    simpa only [hu_norm, mul_one] using quad_form_le_topEig hM u
  have hu_quad : dotProduct u (M *ᵥ u) = lam₀ := le_antisymm hu_le_lam (hv_quad ▸ hv_le_u)
  -- Show `u` is also an eigenvector for `lam₀`
  have hu_eig : M *ᵥ u = lam₀ • u := by
    have hzero : ∑ i : α, (lam₀ - hM.eigenvalues i) *
        (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2 = 0 := by
      have h1 := quad_form_eq_spectral_sum hM u
      have h2 := dotProduct_self_eq_spectral_sum hM u
      rw [hu_quad] at h1
      rw [hu_norm] at h2
      calc
        ∑ i : α, (lam₀ - hM.eigenvalues i) * (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2
            = lam₀ * (∑ i : α, (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2) -
              ∑ i : α, hM.eigenvalues i * (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2 := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = lam₀ * 1 - lam₀ := by rw [← h2, ← h1]
        _ = 0 := by ring
    have hterm_zero : ∀ i : α, (lam₀ - hM.eigenvalues i) *
        (dotProduct (⇑(hM.eigenvectorBasis i)) u) ^ 2 = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (sub_nonneg.mpr (eigenvalues_le_topEig hM j)) (sq_nonneg _)).mp hzero i
        (Finset.mem_univ i)
    let b := hM.eigenvectorBasis
    have hu_exp : u = ∑ i : α, (dotProduct (⇑(b i)) u) • ⇑(b i) := euclidean_basis_expand b u
    conv_lhs => rw [hu_exp]
    rw [Matrix.mulVec_sum]
    conv_rhs => rw [hu_exp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis i, smul_smul, smul_smul]
    congr 1
    have ht := hterm_zero i
    rcases mul_eq_zero.mp ht with hsub | hsq
    · rw [show hM.eigenvalues i = lam₀ by linarith]; ring
    · rw [sq_eq_zero_iff.mp hsq]; ring
  -- Deduce `u a > 0` for all `a` and `lam₀ > 0`
  have hu_exists_pos : ∃ b : α, 0 < u b := by
    by_contra h
    push Not at h
    have hu0 : u = 0 := funext fun b => le_antisymm (h b) (abs_nonneg _)
    rw [hu0, dotProduct_zero] at hu_norm
    norm_num at hu_norm
  obtain ⟨b₀, hb₀⟩ := hu_exists_pos
  have hMu_pos : ∀ a : α, 0 < (M *ᵥ u) a := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos' (fun b _ => mul_nonneg (hpos a b).le (abs_nonneg _))
      ⟨b₀, Finset.mem_univ b₀, mul_pos (hpos a b₀) hb₀⟩
  have hlam_pos : 0 < lam₀ := by
    have h1 := hMu_pos b₀
    rw [hu_eig, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_left h1 (abs_nonneg _)
  have hu_pos : ∀ a : α, 0 < u a := fun a => by
    have h1 := hMu_pos a
    rw [hu_eig, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 hlam_pos.le
  -- Deduce `v a * v b = |v a| * |v b| > 0` for all `a, b`
  have hv_same_sign : ∀ a b : α, 0 < v a * v b := by
    have hdiff0 : ∑ p : α × α, M p.1 p.2 * (|v p.1| * |v p.2| - v p.1 * v p.2) = 0 := by
      rw [Fintype.sum_prod_type]
      have hsub : dotProduct u (M *ᵥ u) - dotProduct v (M *ᵥ v) = 0 := by linarith
      rw [← hsub]
      simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    intro a b
    have hterm : M a b * (|v a| * |v b| - v a * v b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        mul_nonneg (hpos p.1 p.2).le (sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self _))).mp
        hdiff0 (a, b) (Finset.mem_univ _)
    have heq : v a * v b = |v a| * |v b| := by
      rcases mul_eq_zero.mp hterm with hM0 | hsub0
      · exact absurd hM0 (hpos a b).ne'
      · linarith
    rw [heq]
    exact mul_pos (hu_pos a) (hu_pos b)
  -- Deduce strict dominance `|lam_j| < lam₀` for all `j ≠ i₀`
  refine ⟨hlam_pos, hv_same_sign, fun j hj => ?_⟩
  set w : α → ℝ := ⇑(hM.eigenvectorBasis j)
  have hw_norm : dotProduct w w = 1 := orthonormal_dotProduct_self hM.eigenvectorBasis j
  have hvw_orth : dotProduct v w = 0 := by
    have h : inner ℝ (hM.eigenvectorBasis i₀) (hM.eigenvectorBasis j) = 0 :=
      hM.eigenvectorBasis.orthonormal.2 hj.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  -- Since `v` has constant strict sign and `dotProduct v w = 0`, `w` has both `> 0` and `< 0` entries
  have hw_sign_change : (∃ a₁ : α, 0 < w a₁) ∧ (∃ a₂ : α, w a₂ < 0) := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hsign_prod : ∀ a : α, 0 < v a₀ * v a := fun a => hv_same_sign a₀ a
    have hsum0 : ∑ a : α, (v a₀ * v a) * w a = 0 := by
      have : ∑ a : α, (v a₀ * v a) * w a = v a₀ * dotProduct v w := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [this, hvw_orth, mul_zero]
    have hw_ne0 : ∃ a : α, w a ≠ 0 := by
      by_contra h
      push Not at h
      have hw0 : w = 0 := funext h
      rw [hw0, dotProduct_zero] at hw_norm
      norm_num at hw_norm
    obtain ⟨a, hwa⟩ := hw_ne0
    constructor
    · by_contra hno
      push Not at hno
      have hpos_neg : 0 < ∑ b : α, -((v a₀ * v b) * w b) :=
        Finset.sum_pos'
          (fun b _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hsign_prod b).le (hno b)))
          ⟨a, Finset.mem_univ a, neg_pos.mpr (mul_neg_of_pos_of_neg (hsign_prod a) (lt_of_le_of_ne (hno a) hwa))⟩
      rw [Finset.sum_neg_distrib, hsum0, neg_zero] at hpos_neg
      exact lt_irrefl 0 hpos_neg
    · by_contra hno
      push Not at hno
      have hgt : 0 < ∑ b : α, (v a₀ * v b) * w b :=
        Finset.sum_pos' (fun b _ => mul_nonneg (hsign_prod b).le (hno b))
          ⟨a, Finset.mem_univ a, mul_pos (hsign_prod a) (lt_of_le_of_ne (hno a) hwa.symm)⟩
      linarith
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := hw_sign_change
  have hlam_eq : hM.eigenvalues j = ∑ p : α × α, M p.1 p.2 * w p.1 * w p.2 := by
    have hq : dotProduct w (M *ᵥ w) = hM.eigenvalues j := by
      rw [hM.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hw_norm, mul_one]
    rw [← hq, Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have habs_lt : |hM.eigenvalues j| < ∑ p : α × α, |M p.1 p.2 * w p.1 * w p.2| := by
    rw [hlam_eq]
    exact abs_sum_lt_sum_abs_of_pos_neg Finset.univ (fun p : α × α => M p.1 p.2 * w p.1 * w p.2)
      (Finset.mem_univ (a₁, a₁)) (Finset.mem_univ (a₁, a₂))
      (mul_pos (mul_pos (hpos a₁ a₁) ha₁) ha₁)
      (mul_neg_of_pos_of_neg (mul_pos (hpos a₁ a₂) ha₁) ha₂)
  let wabs : α → ℝ := fun a => |w a|
  have hwabs_norm : dotProduct wabs wabs = 1 := by
    have : dotProduct wabs wabs = dotProduct w w := by
      simp only [dotProduct, wabs]
      refine Finset.sum_congr rfl fun a _ => by rw [← sq, sq_abs, sq]
    rw [this, hw_norm]
  have hsum_abs_eq : ∑ p : α × α, |M p.1 p.2 * w p.1 * w p.2| = dotProduct wabs (M *ᵥ wabs) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, wabs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (hpos a b)]
    ring
  calc
    |hM.eigenvalues j| < dotProduct wabs (M *ᵥ wabs) := hsum_abs_eq ▸ habs_lt
    _ ≤ lam₀ * dotProduct wabs wabs := quad_form_le_topEig hM wabs
    _ = lam₀ := by rw [hwabs_norm, mul_one]

end
end TransferGap
