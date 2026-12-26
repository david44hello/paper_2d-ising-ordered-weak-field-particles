-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 3.5: Logarithmic Lower Bound on Field-Visible Atoms (Theorem 3.5 / `rate:main`)

Proves Theorem 3.5 (`rate:main`): given `0 ≤ F_0(t) - F_u(t) ≤ C u log (1/u)` for `t ≥ 1` and
positive density of `ρ_0` on `(a, b) ⊆ (μ, 2μ)`, there exist `c, u_0 > 0` such that for
`0 < u ≤ u_0`, the measure `ρ_u` has at least `c log (1/u)` distinct atoms in `(a, b)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles

/-! ### Elementary logarithmic potential lower bound -/

private lemma mul_log_ge_tangent {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    x * Real.log δ + (x - δ) ≤ x * Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hδ hxpos)
    rw [Real.log_div hδ.ne' hxpos.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hxpos.le
    have hdiv : x * (δ / x - 1) = δ - x := by field_simp
    rw [hdiv] at hmul
    linarith

private lemma mul_log_sub_mul_log_ge {t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    2 * δ * Real.log δ ≤ (t + δ) * Real.log (t + δ) - (t - δ) * Real.log (t - δ) := by
  by_cases htd : t ≤ δ
  · have hp : 0 ≤ t + δ := by linarith
    have hq : 0 ≤ δ - t := by linarith
    have h1 := mul_log_ge_tangent hp hδ
    have h2 := mul_log_ge_tangent hq hδ
    have hneg : (t - δ) * Real.log (t - δ) = -((δ - t) * Real.log (δ - t)) := by
      have : t - δ = -(δ - t) := by ring
      rw [this, Real.log_neg_eq_log]
      ring
    rw [hneg]
    linarith
  · push Not at htd
    have ha : 0 < t - δ := by linarith
    have hb : 0 < t + δ := by linarith
    have hba : t - δ < t + δ := by linarith
    have hbd : δ < t + δ := by linarith
    have hlog_ba : Real.log (t - δ) ≤ Real.log (t + δ) := Real.log_le_log ha hba.le
    have hlog_bd : Real.log δ ≤ Real.log (t + δ) := Real.log_le_log hδ hbd.le
    have h1 : (t + δ) * Real.log (t + δ) - (t - δ) * Real.log (t - δ) =
        2 * δ * Real.log (t + δ) + (t - δ) * (Real.log (t + δ) - Real.log (t - δ)) := by ring
    rw [h1]
    have h2 : 0 ≤ (t - δ) * (Real.log (t + δ) - Real.log (t - δ)) :=
      mul_nonneg ha.le (sub_nonneg.mpr hlog_ba)
    have h3 : 2 * δ * Real.log δ ≤ 2 * δ * Real.log (t + δ) :=
      mul_le_mul_of_nonneg_left hlog_bd (by linarith)
    linarith

/-- Elementary integral lower bound for `log |ζ - ζ_i|` on `[ζ_0 - δ, ζ_0 + δ]`:
`∫_{ζ_0 - δ}^{ζ_0 + δ} log |ζ - z| dζ ≥ 2 δ (log δ - 1)` for every `z : ℝ` and `δ > 0`. -/
theorem integral_log_abs_sub_ge {ζ₀ δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    2 * δ * (Real.log δ - 1) ≤ ∫ ζ in (ζ₀ - δ)..(ζ₀ + δ), Real.log |ζ - z| := by
  have hlog_eq : (fun ζ : ℝ => Real.log |ζ - z|) = (fun ζ : ℝ => Real.log (ζ - z)) := by
    funext ζ; exact Real.log_abs (ζ - z)
  rw [hlog_eq, intervalIntegral.integral_comp_sub_right Real.log z]
  rw [integral_log]
  set t : ℝ := ζ₀ - z
  have hbounds : ζ₀ + δ - z = t + δ ∧ ζ₀ - δ - z = t - δ := by
    constructor <;> dsimp [t] <;> ring
  rw [hbounds.1, hbounds.2]
  have hmain : 2 * δ * Real.log δ ≤ (t + δ) * Real.log (t + δ) - (t - δ) * Real.log (t - δ) := by
    by_cases ht : 0 ≤ t
    · exact mul_log_sub_mul_log_ge hδ ht
    · push Not at ht
      have h' := mul_log_sub_mul_log_ge hδ (by linarith : 0 ≤ -t)
      have heq : (-t + δ) * Real.log (-t + δ) - (-t - δ) * Real.log (-t - δ) =
          (t + δ) * Real.log (t + δ) - (t - δ) * Real.log (t - δ) := by
        have h1 : -t + δ = -(t - δ) := by ring
        have h2 : -t - δ = -(t + δ) := by ring
        rw [h1, h2, Real.log_neg_eq_log, Real.log_neg_eq_log]
        ring
      linarith
  linarith

/-! ### `ℓ¹` coefficient norm for polynomials -/

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

private def polyL1 (P : Polynomial ℝ) : ℝ :=
  P.sum (fun _ c => |c|)

private lemma polyL1_eq_sum_range (P : Polynomial ℝ) {D : ℕ} (hD : P.natDegree ≤ D) :
    polyL1 P = ∑ k ∈ Finset.range (D + 1), |P.coeff k| := by
  unfold polyL1 Polynomial.sum
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hD))
  · simp only [Polynomial.mem_support_iff, not_not] at hk
    simp [hk]

private lemma polyL1_nonneg (P : Polynomial ℝ) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma polyL1_add (P Q : Polynomial ℝ) :
    polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  let D := max P.natDegree Q.natDegree
  have hPQ : (P + Q).natDegree ≤ D := (Polynomial.natDegree_add_le P Q).trans le_rfl
  rw [polyL1_eq_sum_range (P + Q) hPQ,
      polyL1_eq_sum_range P (le_max_left _ _),
      polyL1_eq_sum_range Q (le_max_right _ _),
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private lemma polyL1_neg (P : Polynomial ℝ) : polyL1 (-P) = polyL1 P := by
  have hD : (-P).natDegree ≤ P.natDegree := by simp
  rw [polyL1_eq_sum_range (-P) hD, polyL1_eq_sum_range P le_rfl]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.coeff_neg, abs_neg]

private lemma polyL1_sub (P Q : Polynomial ℝ) :
    polyL1 (P - Q) ≤ polyL1 P + polyL1 Q := by
  rw [sub_eq_add_neg]
  exact (polyL1_add P (-Q)).trans (by rw [polyL1_neg])

private lemma polyL1_C (a : ℝ) : polyL1 (Polynomial.C a) = |a| := by
  rw [polyL1_eq_sum_range (Polynomial.C a) (by simp : (Polynomial.C a).natDegree ≤ 0)]
  simp

private lemma polyL1_X : polyL1 (Polynomial.X : Polynomial ℝ) = 1 := by
  rw [polyL1_eq_sum_range Polynomial.X (by simp : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1)]
  simp [Finset.sum_range_succ]

private lemma polyL1_mul (P Q : Polynomial ℝ) :
    polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  classical
  let d1 := P.natDegree
  let d2 := Q.natDegree
  have hmul : (P * Q).natDegree ≤ d1 + d2 := Polynomial.natDegree_mul_le
  rw [polyL1_eq_sum_range (P * Q) hmul,
      polyL1_eq_sum_range P le_rfl,
      polyL1_eq_sum_range Q le_rfl]
  calc ∑ k ∈ Finset.range (d1 + d2 + 1), |(P * Q).coeff k|
      ≤ ∑ k ∈ Finset.range (d1 + d2 + 1),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff ij.1| * |Q.coeff ij.2| := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [Polynomial.coeff_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (by
          refine Finset.sum_le_sum (fun ij _ => ?_)
          rw [abs_mul])
    _ ≤ (∑ i ∈ Finset.range (d1 + 1), |P.coeff i|) *
          (∑ j ∈ Finset.range (d2 + 1), |Q.coeff j|) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hstep : ∑ k ∈ Finset.range (d1 + d2 + 1),
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff ij.1| * |Q.coeff ij.2| =
            ∑ ij ∈ (Finset.range (d1 + d2 + 1)).biUnion (fun k : ℕ => Finset.HasAntidiagonal.antidiagonal k),
              |P.coeff ij.1| * |Q.coeff ij.2| := by
          rw [Finset.sum_biUnion]
          intro k1 _ k2 _ hne
          change Disjoint (Finset.HasAntidiagonal.antidiagonal k1) (Finset.HasAntidiagonal.antidiagonal k2)
          rw [Finset.disjoint_left]
          intro ij h1 h2
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
          exact hne (h1.symm.trans h2)
        rw [hstep]
        let S := (Finset.range (d1 + d2 + 1)).biUnion (fun k : ℕ => Finset.HasAntidiagonal.antidiagonal k)
        let T := Finset.range (d1 + 1) ×ˢ Finset.range (d2 + 1)
        let f : ℕ × ℕ → ℝ := fun ij => |P.coeff ij.1| * |Q.coeff ij.2|
        have hsub : S.filter (fun ij => f ij ≠ 0) ⊆ T := by
          intro ij hij
          rw [Finset.mem_filter] at hij
          have hne : f ij ≠ 0 := hij.2
          have h1 : P.coeff ij.1 ≠ 0 := by intro h; simp [f, h] at hne
          have h2 : Q.coeff ij.2 ≠ 0 := by intro h; simp [f, h] at hne
          exact Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero h1)),
             Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero h2))⟩
        calc ∑ ij ∈ S, f ij
            = ∑ ij ∈ S.filter (fun ij => f ij ≠ 0), f ij := (Finset.sum_filter_ne_zero S).symm
          _ ≤ ∑ ij ∈ T, f ij :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma polyL1_pow (P : Polynomial ℝ) (m : ℕ) :
    polyL1 (P ^ m) ≤ polyL1 P ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero]
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, polyL1_C]
    norm_num
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1_mul _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1_nonneg P))

private lemma polyL1_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1 (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, polyL1_C]
    norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyL1_mul _ _).trans
      (mul_le_mul_of_nonneg_left ih (polyL1_nonneg (f a)))

/-- Coefficient `ℓ¹` bound for the localization polynomial
`Q(ζ) = ζ * (∏ i : Fin N, (ζ - ζ_i)^2) * (1 - (ζ - ζ_0)^2)^(2 K N)`:
its expansion `Q(ζ) = ∑_{k=1}^{D} q_k ζ^k` satisfies `∑ |q_k| ≤ 4^N * 5^(2 K N)` when
`|ζ_i| ≤ 1` and `|ζ_0| ≤ 1`. -/
theorem exists_locPoly_coeffs {N K : ℕ} {ζ₀ : ℝ} {ζ : Fin N → ℝ}
    (hζ₀ : |ζ₀| ≤ 1) (hζ : ∀ i, |ζ i| ≤ 1) :
    ∃ (D : ℕ) (q : Fin (D + 1) → ℝ),
      q 0 = 0 ∧
      (∀ x : ℝ,
        x * (∏ i : Fin N, (x - ζ i) ^ 2) * (1 - (x - ζ₀) ^ 2) ^ (2 * K * N) =
          ∑ k : Fin (D + 1), q k * x ^ (k : ℕ)) ∧
      (∑ k : Fin (D + 1), |q k|) ≤ (4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) := by
  let R : Polynomial ℝ :=
    (∏ i : Fin N, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) *
      (1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2) ^ (2 * K * N)
  let P : Polynomial ℝ := Polynomial.X * R
  refine ⟨P.natDegree, fun k => P.coeff k.1, ?_, ?_, ?_⟩
  · simp [P]
  · intro x
    have heval : P.eval x =
        x * (∏ i : Fin N, (x - ζ i) ^ 2) * (1 - (x - ζ₀) ^ 2) ^ (2 * K * N) := by
      simp [P, R, Polynomial.eval_prod, mul_assoc]
    rw [← heval, Polynomial.eval_eq_sum_range]
    exact (Fin.sum_univ_eq_sum_range (fun k => P.coeff k * x ^ k) (P.natDegree + 1)).symm
  · rw [Fin.sum_univ_eq_sum_range (fun k => |P.coeff k|) (P.natDegree + 1),
        ← polyL1_eq_sum_range P le_rfl]
    have hlin : ∀ a : ℝ, |a| ≤ 1 → polyL1 ((Polynomial.X - Polynomial.C a) ^ 2) ≤ 4 := by
      intro a ha
      have h1 : polyL1 (Polynomial.X - Polynomial.C a) ≤ 2 := by
        calc polyL1 (Polynomial.X - Polynomial.C a)
            ≤ polyL1 Polynomial.X + polyL1 (Polynomial.C a) := polyL1_sub _ _
          _ = 1 + |a| := by rw [polyL1_X, polyL1_C]
          _ ≤ 2 := by linarith
      calc polyL1 ((Polynomial.X - Polynomial.C a) ^ 2)
          ≤ polyL1 (Polynomial.X - Polynomial.C a) ^ 2 := polyL1_pow _ 2
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (polyL1_nonneg _) h1 2
        _ = 4 := by norm_num
    have hfac1 : polyL1 (∏ i : Fin N, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) ≤ (4 : ℝ) ^ N := by
      calc polyL1 (∏ i : Fin N, (Polynomial.X - Polynomial.C (ζ i)) ^ 2)
          ≤ ∏ i : Fin N, polyL1 ((Polynomial.X - Polynomial.C (ζ i)) ^ 2) := polyL1_prod _ _
        _ ≤ ∏ _i : Fin N, (4 : ℝ) :=
            finset_prod_le_prod Finset.univ _ _ (fun i _ => polyL1_nonneg _)
              (fun i _ => hlin (ζ i) (hζ i))
        _ = (4 : ℝ) ^ N := by simp
    have hfac2_base : polyL1 (1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2) ≤ 5 := by
      calc polyL1 (1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2)
          ≤ polyL1 (1 : Polynomial ℝ) + polyL1 ((Polynomial.X - Polynomial.C ζ₀) ^ 2) :=
            polyL1_sub _ _
        _ = 1 + polyL1 ((Polynomial.X - Polynomial.C ζ₀) ^ 2) := by
            rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, polyL1_C]; norm_num
        _ ≤ 1 + 4 := by linarith [hlin ζ₀ hζ₀]
        _ = 5 := by norm_num
    have hfac2 : polyL1 ((1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2) ^ (2 * K * N)) ≤
        (5 : ℝ) ^ (2 * K * N) := by
      calc polyL1 ((1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2) ^ (2 * K * N))
          ≤ polyL1 (1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2) ^ (2 * K * N) := polyL1_pow _ _
        _ ≤ 5 ^ (2 * K * N) := pow_le_pow_left₀ (polyL1_nonneg _) hfac2_base _
    calc polyL1 P
        ≤ polyL1 Polynomial.X * polyL1 R := polyL1_mul _ _
      _ = polyL1 R := by rw [polyL1_X, one_mul]
      _ ≤ polyL1 (∏ i : Fin N, (Polynomial.X - Polynomial.C (ζ i)) ^ 2) *
            polyL1 ((1 - (Polynomial.X - Polynomial.C ζ₀) ^ 2) ^ (2 * K * N)) := polyL1_mul _ _
      _ ≤ (4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) :=
          mul_le_mul hfac1 hfac2 (polyL1_nonneg _) (by positivity)

/-! ### Elementary inequalities and sum helpers -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x) 3
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have h2 : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    have hpoly : 1 ≤ (1 + 2 * x + (2 * x) ^ 2 / 2) * (1 - x) := by
      have : (1 + 2 * x + (2 * x) ^ 2 / 2) * (1 - x) - 1 = x * (1 - 2 * x ^ 2) := by ring
      have hsq : 2 * x ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    have h1x : 0 ≤ 1 - x := by linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_right h1 h1x)
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  calc (Real.exp (2 * x))⁻¹ = (Real.exp (2 * x))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.exp (2 * x))⁻¹ * (Real.exp (2 * x) * (1 - x)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hexp_pos.le)
    _ = 1 - x := by field_simp

private lemma measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, ih]

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [h1]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [h1, Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum' s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {ν : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun x => ∑ i ∈ s, f i x) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [h1]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {ν : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ x, (∑ i ∈ s, f i x) ∂ν = ∑ i ∈ s, ∫ x, f i x ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    have h1 : (fun x => ∑ i ∈ insert k s, f i x) = fun x => f k x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hk
    rw [h1, Finset.sum_insert hk]
    rw [integral_add (hf k (Finset.mem_insert_self k s))
      (integrable_finset_sum' s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_prod_sq_ge_exp {N : ℕ} {ζ₀ δ : ℝ} (hδ : 0 < δ) (ζ : Fin N → ℝ) :
    2 * δ * Real.exp (2 * (N : ℝ) * (Real.log δ - 1)) ≤
      ∫ x in (ζ₀ - δ)..(ζ₀ + δ), ∏ i : Fin N, (x - ζ i) ^ 2 := by
  set A : ℝ := 2 * (N : ℝ) * (Real.log δ - 1)
  have hle : ζ₀ - δ ≤ ζ₀ + δ := by linarith
  have hlog_int : ∀ i : Fin N,
      IntervalIntegrable (fun x : ℝ => Real.log |x - ζ i|) volume (ζ₀ - δ) (ζ₀ + δ) := by
    intro i
    have h1 : IntervalIntegrable (fun x : ℝ => Real.log (x - ζ i)) volume (ζ₀ - δ) (ζ₀ + δ) := by
      simpa using (intervalIntegral.intervalIntegrable_log'
        (a := ζ₀ - δ - ζ i) (b := ζ₀ + δ - ζ i)).comp_sub_right (ζ i)
    refine h1.congr (fun x _ => ?_)
    exact (Real.log_abs (x - ζ i)).symm
  have hsum_inner_int : IntervalIntegrable
      (fun x : ℝ => ∑ i : Fin N, 2 * Real.log |x - ζ i|) volume (ζ₀ - δ) (ζ₀ + δ) :=
    intervalIntegrable_finset_sum' Finset.univ _ (fun i _ => (hlog_int i).const_mul 2)
  have hsum_int : IntervalIntegrable
      (fun x : ℝ => Real.exp A * (1 + (∑ i : Fin N, 2 * Real.log |x - ζ i|) - A))
      volume (ζ₀ - δ) (ζ₀ + δ) :=
    ((intervalIntegrable_const.add hsum_inner_int).sub intervalIntegrable_const).const_mul _
  have hprod_int : IntervalIntegrable (fun x : ℝ => ∏ i : Fin N, (x - ζ i) ^ 2)
      volume (ζ₀ - δ) (ζ₀ + δ) := by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop
  have hae : (fun x : ℝ => Real.exp A * (1 + (∑ i : Fin N, 2 * Real.log |x - ζ i|) - A)) ≤ᵐ[volume]
      (fun x : ℝ => ∏ i : Fin N, (x - ζ i) ^ 2) := by
    have hfin : (Set.range ζ).Finite := Set.finite_range ζ
    have hnull : volume (Set.range ζ) = 0 := hfin.measure_zero volume
    have hmem : ∀ᵐ x ∂volume, x ∉ Set.range ζ := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬(x ∉ Set.range ζ)} = Set.range ζ := by ext x; simp
      rw [hset]
      exact hnull
    filter_upwards [hmem] with x hx
    have hne : ∀ i : Fin N, x - ζ i ≠ 0 := fun i h =>
      hx ⟨i, (sub_eq_zero.mp h).symm⟩
    have hprod_eq : ∏ i : Fin N, (x - ζ i) ^ 2 =
        Real.exp (∑ i : Fin N, 2 * Real.log |x - ζ i|) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have habs : 0 < |x - ζ i| := abs_pos.mpr (hne i)
      rw [show (2 : ℝ) * Real.log |x - ζ i| = Real.log (|x - ζ i| ^ 2) by
        rw [Real.log_pow]; ring]
      rw [Real.exp_log (pow_pos habs 2), sq_abs]
    rw [hprod_eq]
    have htan := Real.add_one_le_exp ((∑ i : Fin N, 2 * Real.log |x - ζ i|) - A)
    have hmul : Real.exp A * (1 + ((∑ i : Fin N, 2 * Real.log |x - ζ i|) - A)) ≤
        Real.exp A * Real.exp ((∑ i : Fin N, 2 * Real.log |x - ζ i|) - A) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos A).le
    rw [← Real.exp_add, add_sub_cancel] at hmul
    linarith
  have hint_le :
      ∫ x in (ζ₀ - δ)..(ζ₀ + δ), Real.exp A * (1 + (∑ i : Fin N, 2 * Real.log |x - ζ i|) - A) ≤
        ∫ x in (ζ₀ - δ)..(ζ₀ + δ), ∏ i : Fin N, (x - ζ i) ^ 2 :=
    intervalIntegral.integral_mono_ae hle hsum_int hprod_int hae
  have hlhs :
      ∫ x in (ζ₀ - δ)..(ζ₀ + δ), Real.exp A * (1 + (∑ i : Fin N, 2 * Real.log |x - ζ i|) - A) =
        Real.exp A * (2 * δ + 2 * (∑ i : Fin N, ∫ x in (ζ₀ - δ)..(ζ₀ + δ), Real.log |x - ζ i|) - 2 * δ * A) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hsum_inner_int) intervalIntegrable_const,
        intervalIntegral.integral_add intervalIntegrable_const hsum_inner_int,
        intervalIntegral_finset_sum' Finset.univ _ (fun i _ => (hlog_int i).const_mul 2)]
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, ← Finset.mul_sum]
    ring
  rw [hlhs] at hint_le
  have hsum_ge : 2 * (∑ i : Fin N, ∫ x in (ζ₀ - δ)..(ζ₀ + δ), Real.log |x - ζ i|) ≥ 2 * δ * A := by
    have h1 : ∑ i : Fin N, (2 * δ * (Real.log δ - 1)) ≤
        ∑ i : Fin N, ∫ x in (ζ₀ - δ)..(ζ₀ + δ), Real.log |x - ζ i| :=
      Finset.sum_le_sum (fun i _ => integral_log_abs_sub_ge hδ (ζ i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    dsimp [A]
    linarith
  have hstep : 2 * δ * Real.exp A ≤
      Real.exp A * (2 * δ + 2 * (∑ i : Fin N, ∫ x in (ζ₀ - δ)..(ζ₀ + δ), Real.log |x - ζ i|) - 2 * δ * A) := by
    have hpos : 0 < Real.exp A := Real.exp_pos A
    nlinarith
  exact hstep.trans hint_le

/-! ### Modular bounds for `ρ_u` (upper) and `ρ_0` (lower) -/

private lemma rate_main_rhou_upper
    {ρu : Measure ℝ} {a b C_F δ ζ0 : ℝ} {K N : ℕ} {ζ : Fin N → ℝ}
    (ha : mu ≤ a) (hb : b ≤ 2 * mu)
    (hδ_pos : 0 < δ)
    (_hζ0_pos : 0 < ζ0) (hζ0_lt1 : ζ0 < 1)
    (hδ_le_a : 2 * δ ≤ Real.exp (-a) - ζ0)
    (hδ_le_b : 2 * δ ≤ ζ0 - Real.exp (-b))
    (hρu_supp : ρu (Set.Iio mu) = 0)
    (hρu_atomic : IsFiniteAtomicOn ρu (Set.Icc 0 (2 * mu)))
    (hρu_int1 : Integrable (fun s => Real.exp (-(1 : ℝ) * s) / (2 * s)) ρu)
    (hFu1 : lineLaplace ρu 1 ≤ C_F)
    (hζ_bnd : ∀ i, |ζ i| ≤ 1 ∧ 0 < ζ i ∧ ζ i < 1)
    (hζ_cov : ∀ s ∈ atomSet ρu (Set.Ioo a b), ∃ i : Fin N, Real.exp (-s) = ζ i)
    (hQ_int : Integrable (fun s =>
      (Real.exp (-s) * (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) *
        (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N)) / (2 * s)) ρu) :
    ∫ s, (Real.exp (-s) * (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) *
        (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N)) / (2 * s) ∂ρu ≤
      C_F * Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) := by
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  let Q : ℝ → ℝ := fun x =>
    x * (∏ i : Fin N, (x - ζ i) ^ 2) * (1 - (x - ζ0) ^ 2) ^ (2 * K * N)
  have hae_supp : ∀ᵐ s ∂ρu, mu ≤ s := by
    rw [ae_iff]; convert hρu_supp using 2; ext s; simp
  have hzero_Ioo : ∀ᵐ s ∂ρu, s ∈ Set.Ioo a b → Q (Real.exp (-s)) = 0 := by
    obtain ⟨F, _, hF_eq⟩ := hρu_atomic
    rw [ae_iff]
    have hsub : {s : ℝ | ¬(s ∈ Set.Ioo a b → Q (Real.exp (-s)) = 0)} ⊆
        Set.Ioo a b \ atomSet ρu (Set.Ioo a b) := by
      intro s hs
      change ¬(s ∈ Set.Ioo a b → Q (Real.exp (-s)) = 0) at hs
      push Not at hs
      refine ⟨hs.1, fun hatom => hs.2 ?_⟩
      obtain ⟨i, hi⟩ := hζ_cov s hatom
      dsimp [Q]
      have hprod0 : ∏ j : Fin N, (Real.exp (-s) - ζ j) ^ 2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hprod0]
    refine measure_mono_null hsub ?_
    set S0 : Set ℝ := Set.Ioo a b \ atomSet ρu (Set.Ioo a b)
    have hS0_sub : S0 ⊆ Set.Icc 0 (2 * mu) := fun s hs =>
      ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hmeas_eq : ρu S0 = (ρu.restrict (Set.Icc 0 (2 * mu))) S0 := by
      rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hS0_sub]
    rw [hmeas_eq, hF_eq, measure_finset_sum_apply]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    rw [smul_apply, smul_eq_mul]
    by_cases hs : s ∈ S0
    · have hat : ¬(0 < ρu {s}) := fun hpos => hs.2 ⟨hs.1, hpos⟩
      have h0 : ρu {s} = 0 := le_antisymm (not_lt.mp hat) zero_le
      simp [h0]
    · have hdir : Measure.dirac s S0 = 0 := by
        refine le_antisymm ?_ zero_le
        calc Measure.dirac s S0
            ≤ Measure.dirac s ({s}ᶜ) := measure_mono (Set.subset_compl_singleton_iff.mpr hs)
          _ = 0 := by rw [Measure.dirac_apply' _ (measurableSet_singleton s).compl]; simp
      simp [hdir]
  have hae_le : (fun s => Q (Real.exp (-s)) / (2 * s)) ≤ᵐ[ρu]
      (fun s => Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * (Real.exp (-(1 : ℝ) * s) / (2 * s))) := by
    filter_upwards [hae_supp, hzero_Ioo] with s hs_mu hIoo
    have hs_pos : 0 < 2 * s := by linarith
    have hs_ne : s ≠ 0 := by linarith
    by_cases hs_in : s ∈ Set.Ioo a b
    · rw [hIoo hs_in, zero_div]
      positivity
    · have hxs0 : 0 < Real.exp (-s) := Real.exp_pos _
      have hxs1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hprod_le1 : ∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2 ≤ 1 := by
        calc ∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2
            ≤ ∏ _i : Fin N, (1 : ℝ) := by
              refine finset_prod_le_prod Finset.univ _ _ (fun i _ => sq_nonneg _) (fun i _ => ?_)
              have hζi := hζ_bnd i
              have habs : |Real.exp (-s) - ζ i| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              nlinarith [sq_abs (Real.exp (-s) - ζ i)]
          _ = 1 := by simp
      have hdist_ge : 2 * δ ≤ |Real.exp (-s) - ζ0| := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hs_in
        rcases hs_in with hsa | hsb
        · have : Real.exp (-a) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : Real.exp (-s) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
          rw [abs_of_nonpos (by linarith)]; linarith
      have hdist_le1 : |Real.exp (-s) - ζ0| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hbump_nn : 0 ≤ 1 - (Real.exp (-s) - ζ0) ^ 2 := by
        nlinarith [sq_abs (Real.exp (-s) - ζ0)]
      have hbump_le : 1 - (Real.exp (-s) - ζ0) ^ 2 ≤ Real.exp (-4 * δ ^ 2) := by
        have hsq : 4 * δ ^ 2 ≤ (Real.exp (-s) - ζ0) ^ 2 := by
          have h1 : (2 * δ) ^ 2 ≤ |Real.exp (-s) - ζ0| ^ 2 :=
            pow_le_pow_left₀ (by linarith) hdist_ge 2
          rw [sq_abs] at h1; linarith
        calc 1 - (Real.exp (-s) - ζ0) ^ 2 ≤ 1 - 4 * δ ^ 2 := by linarith
          _ ≤ Real.exp (-4 * δ ^ 2) := by linarith [Real.add_one_le_exp (-4 * δ ^ 2)]
      have hbump_pow : (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N) ≤
          Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) := by
        calc (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N)
            ≤ (Real.exp (-4 * δ ^ 2)) ^ (2 * K * N) :=
              pow_le_pow_left₀ hbump_nn hbump_le _
          _ = Real.exp (((2 * K * N : ℕ) : ℝ) * (-4 * δ ^ 2)) :=
              (Real.exp_natCast_mul _ _).symm
          _ = Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) := by
              congr 1; push_cast; ring
      have hQ_le : Q (Real.exp (-s)) ≤
          Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * Real.exp (-s) := by
        dsimp [Q]
        have hprod_nn : 0 ≤ ∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2 :=
          Finset.prod_nonneg (fun _ _ => sq_nonneg _)
        have h1 : Real.exp (-s) * (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) ≤ Real.exp (-s) := by
          nlinarith
        have h2 : Real.exp (-s) * (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) *
            (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N) ≤
            Real.exp (-s) * Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) :=
          mul_le_mul h1 hbump_pow (pow_nonneg hbump_nn _) hxs0.le
        linarith
      rw [div_le_iff₀ hs_pos, show -(1 : ℝ) * s = -s by ring]
      calc Q (Real.exp (-s))
          ≤ Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * Real.exp (-s) := hQ_le
        _ = Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * (Real.exp (-s) / (2 * s)) * (2 * s) := by
            field_simp [hs_ne]
  have hint1 := integral_mono_ae hQ_int
    (hρu_int1.const_mul (Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)))) hae_le
  rw [integral_const_mul] at hint1
  change ∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρu ≤
    Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * lineLaplace ρu 1 at hint1
  calc ∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρu
      ≤ Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * lineLaplace ρu 1 := hint1
    _ ≤ Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) * C_F :=
        mul_le_mul_of_nonneg_left hFu1 (Real.exp_pos _).le
    _ = C_F * Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) := mul_comm _ _

private lemma rate_main_rho0_lower
    {ρ0 : Measure ℝ} {a b δ ζ0 c0 : ℝ} {K N : ℕ} {ζ : Fin N → ℝ}
    (ha : mu ≤ a) (hb : b ≤ 2 * mu)
    (hδ_pos : 0 < δ) (hδ_le_quarter : δ ≤ 1 / 4)
    (_hζ0_pos : 0 < ζ0) (hζ0_lt1 : ζ0 < 1)
    (hζ0_sub_pos : 0 < ζ0 - δ)
    (hζ0_add_lt_ea : ζ0 + δ < Real.exp (-a))
    (hζ0_sub_gt_eb : Real.exp (-b) < ζ0 - δ)
    (hc0_def : c0 = (2 * M0 ^ 2 / Real.pi) *
      (Real.sqrt ((-Real.log (ζ0 + δ)) ^ 2 - mu ^ 2) / (2 * mu) ^ 2) * (1 / (4 * mu)))
    (hc0_pos : 0 < c0)
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hρ0_dens : ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu)))
    (hQ_int : Integrable (fun s =>
      (Real.exp (-s) * (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) *
        (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N)) / (2 * s)) ρ0) :
    (2 * δ * c0) * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1)) ≤
      ∫ s, (Real.exp (-s) * (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) *
        (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N)) / (2 * s) ∂ρ0 := by
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  let Q : ℝ → ℝ := fun x =>
    x * (∏ i : Fin N, (x - ζ i) ^ 2) * (1 - (x - ζ0) ^ 2) ^ (2 * K * N)
  set a' : ℝ := -Real.log (ζ0 + δ)
  set b' : ℝ := -Real.log (ζ0 - δ)
  have ha'_gt_a : a < a' := by
    dsimp [a']
    have h := Real.log_lt_log (by linarith) hζ0_add_lt_ea
    rw [Real.log_exp] at h; linarith
  have hb'_lt_b : b' < b := by
    dsimp [b']
    have h := Real.log_lt_log (Real.exp_pos (-b)) hζ0_sub_gt_eb
    rw [Real.log_exp] at h; linarith
  have ha'_lt_b' : a' < b' := by
    dsimp [a', b']
    have h := Real.log_lt_log hζ0_sub_pos (by linarith : ζ0 - δ < ζ0 + δ)
    linarith
  have hQ_nn_ρ0 : ∀ᵐ s ∂ρ0, 0 ≤ Q (Real.exp (-s)) / (2 * s) := by
    have hae_supp : ∀ᵐ s ∂ρ0, mu ≤ s := by
      rw [ae_iff]; convert hρ0_supp using 2; ext s; simp
    filter_upwards [hae_supp] with s hs
    have hs_pos : 0 < 2 * s := by linarith
    have hxs0 : 0 < Real.exp (-s) := Real.exp_pos _
    have hxs1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have habs : |Real.exp (-s) - ζ0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hbump_nn : 0 ≤ 1 - (Real.exp (-s) - ζ0) ^ 2 := by
      nlinarith [sq_abs (Real.exp (-s) - ζ0)]
    have hprod_nn : 0 ≤ ∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2 :=
      Finset.prod_nonneg (fun _ _ => sq_nonneg _)
    exact div_nonneg (mul_nonneg (mul_nonneg hxs0.le hprod_nn) (pow_nonneg hbump_nn _)) hs_pos.le
  have hsub_Icc : Set.Icc a' b' ⊆ Set.Icc mu (2 * mu) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hrestrict_le :
      ∫ s in Set.Icc a' b', Q (Real.exp (-s)) / (2 * s) ∂ρ0 ≤
        ∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρ0 :=
    setIntegral_le_integral hQ_int hQ_nn_ρ0
  have hmeas_Icc : ρ0.restrict (Set.Icc a' b') =
      rho0TwoWallMeasure.restrict (Set.Icc a' b') := by
    rw [← Measure.restrict_restrict_of_subset hsub_Icc, hρ0_dens,
        Measure.restrict_restrict_of_subset hsub_Icc]
  have hmeas_d : Measurable (fun s : ℝ => ENNReal.ofReal (rho0Density s)) := by
    refine Measurable.ennreal_ofReal ?_
    unfold rho0Density
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hrho_nn : ∀ s ∈ Set.Icc a' b', 0 ≤ rho0Density s := by
    intro s hs
    unfold rho0Density
    rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [hs.1] : mu ≤ s) h)]
    positivity
  have hint_withDensity :
      ∫ s in Set.Icc a' b', Q (Real.exp (-s)) / (2 * s) ∂ρ0 =
        ∫ s in Set.Icc a' b', rho0Density s * (Q (Real.exp (-s)) / (2 * s)) := by
    rw [hmeas_Icc]
    unfold rho0TwoWallMeasure
    rw [restrict_withDensity measurableSet_Icc]
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    simp [ENNReal.toReal_ofReal (hrho_nn s hs), smul_eq_mul]
  have hintegrand_le : ∀ s ∈ Set.Icc a' b',
      c0 * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ)) *
        ((∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) * Real.exp (-s)) ≤
        rho0Density s * (Q (Real.exp (-s)) / (2 * s)) := by
    intro s hs
    have hs_ge_a' : a' ≤ s := hs.1
    have hs_le_b' : s ≤ b' := hs.2
    have hs_ge_mu : mu ≤ s := by linarith
    have hs_le_2mu : s ≤ 2 * mu := by linarith
    have hs_pos : 0 < s := by linarith
    have hdens_ge : c0 ≤ rho0Density s / (2 * s) := by
      unfold rho0Density
      rw [ite_eq_left_iff.mpr (fun h => absurd hs_ge_mu h), hc0_def]
      have h1 : Real.sqrt (a' ^ 2 - mu ^ 2) ≤ Real.sqrt (s ^ 2 - mu ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : ((2 * mu) ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      have h3 : Real.sqrt (a' ^ 2 - mu ^ 2) / (2 * mu) ^ 2 ≤
          Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      have hconst_nn : 0 ≤ 2 * M0 ^ 2 / Real.pi := by positivity
      have h4 := mul_le_mul_of_nonneg_left h3 hconst_nn
      have h5 : (1 / (4 * mu)) ≤ (2 * s)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      rw [div_eq_mul_inv]
      exact mul_le_mul h4 h5 (by positivity) (mul_nonneg hconst_nn (div_nonneg (Real.sqrt_nonneg _) (by positivity)))
    have hexp_ge : ζ0 - δ ≤ Real.exp (-s) := by
      calc ζ0 - δ = Real.exp (Real.log (ζ0 - δ)) := (Real.exp_log hζ0_sub_pos).symm
        _ = Real.exp (-b') := by simp [b']
        _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    have hexp_le : Real.exp (-s) ≤ ζ0 + δ := by
      calc Real.exp (-s) ≤ Real.exp (-a') := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (ζ0 + δ)) := by simp [a']
        _ = ζ0 + δ := Real.exp_log (by linarith)
    have hsq_le : (Real.exp (-s) - ζ0) ^ 2 ≤ δ ^ 2 := by
      have habs : |Real.exp (-s) - ζ0| ≤ δ := by rw [abs_le]; constructor <;> linarith
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at this
    have hbump_ge : Real.exp (-2 * δ ^ 2) ≤ 1 - (Real.exp (-s) - ζ0) ^ 2 := by
      have h1 := exp_neg_two_mul_le_one_sub (sq_nonneg δ) (by nlinarith : δ ^ 2 ≤ 1 / 2)
      linarith
    have hbump_pow_ge : Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ)) ≤
        (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N) := by
      calc Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ))
          = Real.exp (((2 * K * N : ℕ) : ℝ) * (-2 * δ ^ 2)) := by
            congr 1; push_cast; ring
        _ = (Real.exp (-2 * δ ^ 2)) ^ (2 * K * N) := Real.exp_natCast_mul _ _
        _ ≤ (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hbump_ge _
    have hprod_nn : 0 ≤ ∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2 :=
      Finset.prod_nonneg (fun _ _ => sq_nonneg _)
    have hrearr : rho0Density s * (Q (Real.exp (-s)) / (2 * s)) =
        (rho0Density s / (2 * s)) * (1 - (Real.exp (-s) - ζ0) ^ 2) ^ (2 * K * N) *
          ((∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) * Real.exp (-s)) := by
      dsimp [Q]; ring
    rw [hrearr]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hprod_nn (Real.exp_pos _).le)
    exact mul_le_mul hdens_ge hbump_pow_ge (Real.exp_pos _).le (by linarith)
  have hint_cont_lhs : ContinuousOn
      (fun s : ℝ => c0 * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ)) *
        ((∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) * Real.exp (-s)))
      (Set.Icc a' b') := by
    apply Continuous.continuousOn; fun_prop
  have hint_int_rhs : IntegrableOn
      (fun s : ℝ => rho0Density s * (Q (Real.exp (-s)) / (2 * s)))
      (Set.Icc a' b') volume := by
    have hcont : ContinuousOn
        (fun s : ℝ => ((2 * M0 ^ 2 / Real.pi) * (Real.sqrt (s ^ 2 - mu ^ 2) / s ^ 2)) *
          (Q (Real.exp (-s)) / (2 * s)))
        (Set.Icc a' b') := by
      refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_const.mul (ContinuousOn.div ?_ (by fun_prop) ?_)
        · exact (by fun_prop : Continuous fun s : ℝ => Real.sqrt (s ^ 2 - mu ^ 2)).continuousOn
        · intro s hs
          have hs_pos : 0 < s := by linarith [hs.1]
          exact ne_of_gt (by positivity)
      · refine ContinuousOn.div (by dsimp [Q]; fun_prop) (by fun_prop) ?_
        intro s hs
        have hs_pos : 0 < s := by linarith [hs.1]
        exact ne_of_gt (by linarith)
    refine hcont.integrableOn_Icc.congr_fun (fun s hs => ?_) measurableSet_Icc
    unfold rho0Density
    rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith [hs.1] : mu ≤ s) h)]
  have hmono :=
    setIntegral_mono_on (hint_cont_lhs.integrableOn_Icc) hint_int_rhs measurableSet_Icc hintegrand_le
  have hcov_var :
      ∫ s in Set.Icc a' b', (∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) * Real.exp (-s) =
        ∫ x in (ζ0 - δ)..(ζ0 + δ), ∏ i : Fin N, (x - ζ i) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha'_lt_b'.le]
    let f : ℝ → ℝ := fun x => ∏ i : Fin N, (x - ζ i) ^ 2
    have hf_cont : Continuous f := by dsimp [f]; fun_prop
    have hg_deriv : ∀ s ∈ Set.uIcc a' b',
        HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
      simpa using h1.exp
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun t : ℝ => Real.exp (-t))
      (f' := fun t : ℝ => -Real.exp (-t))
      (g := f) hg_deriv
      (by fun_prop : Continuous (fun t : ℝ => -Real.exp (-t))).continuousOn
      hf_cont.continuousOn
    have hea' : Real.exp (-a') = ζ0 + δ := by
      dsimp [a']; rw [neg_neg, Real.exp_log (by linarith)]
    have heb' : Real.exp (-b') = ζ0 - δ := by
      dsimp [b']; rw [neg_neg, Real.exp_log hζ0_sub_pos]
    rw [hea', heb', intervalIntegral.integral_symm (ζ0 - δ) (ζ0 + δ)] at hcomp
    have hneg : ∫ x in a'..b', f (Real.exp (-x)) * (-Real.exp (-x)) =
        -(∫ x in a'..b', f (Real.exp (-x)) * Real.exp (-x)) := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    dsimp only [Function.comp_apply, f] at hcomp hneg
    linarith
  have hprod_ge := integral_prod_sq_ge_exp (ζ₀ := ζ0) hδ_pos ζ
  calc (2 * δ * c0) * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1))
      = c0 * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ)) *
          (2 * δ * Real.exp (2 * (N : ℝ) * (Real.log δ - 1))) := by
        rw [Real.exp_add]; ring
    _ ≤ c0 * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ)) *
          (∫ x in (ζ0 - δ)..(ζ0 + δ), ∏ i : Fin N, (x - ζ i) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    _ = ∫ s in Set.Icc a' b',
          c0 * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ)) *
            ((∏ i : Fin N, (Real.exp (-s) - ζ i) ^ 2) * Real.exp (-s)) := by
        rw [← hcov_var, integral_const_mul]
    _ ≤ ∫ s in Set.Icc a' b', rho0Density s * (Q (Real.exp (-s)) / (2 * s)) := hmono
    _ = ∫ s in Set.Icc a' b', Q (Real.exp (-s)) / (2 * s) ∂ρ0 := hint_withDensity.symm
    _ ≤ ∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρ0 := hrestrict_le

private lemma rate_main_step
    {ρ0 ρu : Measure ℝ}
    {a b C_F C_rate u δ c0 : ℝ} {K N : ℕ} {ζ : Fin N → ℝ}
    (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu)
    (hCF : 0 < C_F) (hCrate : 0 < C_rate)
    (hu0 : 0 < u) (hu12 : u ≤ 1 / 2)
    (hN : 1 ≤ N)
    (hδ_pos : 0 < δ) (hδ_le_quarter : δ ≤ 1 / 4)
    (hδ_le_a : 2 * δ ≤ Real.exp (-a) - Real.exp (-((a + b) / 2)))
    (hδ_le_b : 2 * δ ≤ Real.exp (-((a + b) / 2)) - Real.exp (-b))
    (hc0_def : c0 = (2 * M0 ^ 2 / Real.pi) *
      (Real.sqrt ((-Real.log (Real.exp (-((a + b) / 2)) + δ)) ^ 2 - mu ^ 2) / (2 * mu) ^ 2) *
      (1 / (4 * mu)))
    (hc0_pos : 0 < c0)
    (hK_ineq : 2 * (1 - Real.log δ) + |Real.log (2 * C_F / (2 * δ * c0))| + 1 ≤
      4 * δ ^ 2 * (K : ℝ))
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hρ0_dens : ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu)))
    (hρ0_int : ∀ t : ℝ, 1 ≤ t → Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρ0)
    (hρu_supp : ρu (Set.Iio mu) = 0)
    (hρu_atomic : IsFiniteAtomicOn ρu (Set.Icc 0 (2 * mu)))
    (hρu_int : ∀ t : ℝ, 1 ≤ t → Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρu)
    (hFu1 : lineLaplace ρu 1 ≤ C_F)
    (hFdiff : ∀ t : ℝ, 1 ≤ t →
      0 ≤ lineLaplace ρ0 t - lineLaplace ρu t ∧
      lineLaplace ρ0 t - lineLaplace ρu t ≤ C_rate * u * Real.log (1 / u))
    (hζ_bnd : ∀ i, |ζ i| ≤ 1 ∧ 0 < ζ i ∧ ζ i < 1)
    (hζ_cov : ∀ s ∈ atomSet ρu (Set.Ioo a b), ∃ i : Fin N, Real.exp (-s) = ζ i) :
    Real.exp (-(4 * δ ^ 2 * (K : ℝ) + 2 * (1 - Real.log δ) + Real.log 4 +
        2 * (K : ℝ) * Real.log 5) * (N : ℝ)) ≤
      (2 * C_rate / (2 * δ * c0)) * u * Real.log (1 / u) := by
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  set s0 : ℝ := (a + b) / 2
  set ζ0 : ℝ := Real.exp (-s0)
  have hζ0_pos : 0 < ζ0 := Real.exp_pos _
  have hζ0_lt1 : ζ0 < 1 := Real.exp_lt_one_iff.mpr (by dsimp [s0]; linarith)
  have hζ0_sub_pos : 0 < ζ0 - δ := by
    have : 0 < Real.exp (-b) := Real.exp_pos _
    linarith
  have hζ0_add_lt_ea : ζ0 + δ < Real.exp (-a) := by linarith
  have hζ0_sub_gt_eb : Real.exp (-b) < ζ0 - δ := by linarith
  set cδ : ℝ := 2 * δ * c0
  have hcδ_pos : 0 < cδ := by dsimp [cδ]; positivity
  let Q : ℝ → ℝ := fun x =>
    x * (∏ i : Fin N, (x - ζ i) ^ 2) * (1 - (x - ζ0) ^ 2) ^ (2 * K * N)
  obtain ⟨D, q, hq0, hQ_eq, hq_l1⟩ := exists_locPoly_coeffs (K := K)
    (by rw [abs_of_pos hζ0_pos]; exact hζ0_lt1.le) (fun i => (hζ_bnd i).1)
  have hterm_int_ρ0 : ∀ k : Fin (D + 1),
      Integrable (fun s => q k * (if k.1 = 0 then 0 else Real.exp (-(k.1 : ℝ) * s) / (2 * s))) ρ0 := by
    intro k
    by_cases hk : k.1 = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      exact (hρ0_int (k.1 : ℝ) hk1).const_mul (q k)
  have hterm_int_ρu : ∀ k : Fin (D + 1),
      Integrable (fun s => q k * (if k.1 = 0 then 0 else Real.exp (-(k.1 : ℝ) * s) / (2 * s))) ρu := by
    intro k
    by_cases hk : k.1 = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      exact (hρu_int (k.1 : ℝ) hk1).const_mul (q k)
  have hQ_expand : ∀ s : ℝ,
      Q (Real.exp (-s)) / (2 * s) =
        ∑ k : Fin (D + 1), q k * (if k.1 = 0 then 0 else Real.exp (-(k.1 : ℝ) * s) / (2 * s)) := by
    intro s
    have h1 := hQ_eq (Real.exp (-s))
    dsimp [Q]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k.1 = 0
    · have hk0 : k = 0 := Fin.ext hk
      simp [hk0, hq0]
    · simp only [hk, ↓reduceIte]
      rw [← Real.exp_natCast_mul]
      have hmul : (k.1 : ℝ) * (-s) = -(k.1 : ℝ) * s := by ring
      rw [hmul, mul_div_assoc]
  have hQ_int_ρ0 : Integrable (fun s => Q (Real.exp (-s)) / (2 * s)) ρ0 := by
    have h := integrable_finset_sum' Finset.univ _ (fun k _ => hterm_int_ρ0 k)
    simpa only [← hQ_expand] using h
  have hQ_int_ρu : Integrable (fun s => Q (Real.exp (-s)) / (2 * s)) ρu := by
    have h := integrable_finset_sum' Finset.univ _ (fun k _ => hterm_int_ρu k)
    simpa only [← hQ_expand] using h
  have hdiff_upper :
      (∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρ0) - (∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρu) ≤
        (4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) * (C_rate * u * Real.log (1 / u)) := by
    have hlog_pos : 0 ≤ Real.log (1 / u) :=
      Real.log_nonneg (by rw [one_le_div hu0]; linarith)
    have hC_nn : 0 ≤ C_rate * u * Real.log (1 / u) := by positivity
    have h_eq0 : ∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρ0 =
        ∑ k : Fin (D + 1), q k * (if k.1 = 0 then 0 else lineLaplace ρ0 (k.1 : ℝ)) := by
      simp_rw [hQ_expand]
      rw [integral_finset_sum' Finset.univ _ (fun k _ => hterm_int_ρ0 k)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul]
      by_cases hk : k.1 = 0 <;> simp [hk, lineLaplace]
    have h_equ : ∫ s, Q (Real.exp (-s)) / (2 * s) ∂ρu =
        ∑ k : Fin (D + 1), q k * (if k.1 = 0 then 0 else lineLaplace ρu (k.1 : ℝ)) := by
      simp_rw [hQ_expand]
      rw [integral_finset_sum' Finset.univ _ (fun k _ => hterm_int_ρu k)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul]
      by_cases hk : k.1 = 0 <;> simp [hk, lineLaplace]
    rw [h_eq0, h_equ, ← Finset.sum_sub_distrib]
    calc ∑ k : Fin (D + 1),
          (q k * (if k.1 = 0 then 0 else lineLaplace ρ0 (k.1 : ℝ)) -
            q k * (if k.1 = 0 then 0 else lineLaplace ρu (k.1 : ℝ)))
        ≤ ∑ k : Fin (D + 1), |q k| * (C_rate * u * Real.log (1 / u)) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          by_cases hk : k.1 = 0
          · simp only [hk, ↓reduceIte, mul_zero, sub_self]
            exact mul_nonneg (abs_nonneg _) hC_nn
          · simp only [hk, ↓reduceIte, ← mul_sub]
            have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
            have hF := hFdiff (k.1 : ℝ) hk1
            calc q k * (lineLaplace ρ0 (k.1 : ℝ) - lineLaplace ρu (k.1 : ℝ))
                ≤ |q k| * (lineLaplace ρ0 (k.1 : ℝ) - lineLaplace ρu (k.1 : ℝ)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hF.1
              _ ≤ |q k| * (C_rate * u * Real.log (1 / u)) :=
                  mul_le_mul_of_nonneg_left hF.2 (abs_nonneg _)
      _ = (∑ k : Fin (D + 1), |q k|) * (C_rate * u * Real.log (1 / u)) := by
          rw [Finset.sum_mul]
      _ ≤ (4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) * (C_rate * u * Real.log (1 / u)) :=
          mul_le_mul_of_nonneg_right hq_l1 hC_nn
  have hρu_upper := rate_main_rhou_upper ha hb hδ_pos hζ0_pos hζ0_lt1 hδ_le_a hδ_le_b
    hρu_supp hρu_atomic (hρu_int 1 le_rfl) hFu1 hζ_bnd hζ_cov hQ_int_ρu
  have hρ0_lower := rate_main_rho0_lower ha hb hδ_pos hδ_le_quarter hζ0_pos hζ0_lt1
    hζ0_sub_pos hζ0_add_lt_ea hζ0_sub_gt_eb hc0_def hc0_pos hρ0_supp hρ0_dens hQ_int_ρ0
  have hhalf_ge :
      C_F * Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) ≤
        (1 / 2 : ℝ) * (cδ * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1))) := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp_arg : Real.log (2 * C_F / cδ) ≤
        (N : ℝ) * (4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ)) := by
      have hstep1 : |Real.log (2 * C_F / cδ)| ≤ 4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ) := by
        dsimp [cδ]; linarith
      have hstep2 : 0 ≤ 4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ) :=
        (abs_nonneg _).trans hstep1
      calc Real.log (2 * C_F / cδ)
          ≤ |Real.log (2 * C_F / cδ)| := le_abs_self _
        _ ≤ 4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ) := hstep1
        _ = 1 * (4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ)) := (one_mul _).symm
        _ ≤ (N : ℝ) * (4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ)) :=
            mul_le_mul_of_nonneg_right hN_ge1 hstep2
    have hratio : 2 * C_F / cδ ≤
        Real.exp ((N : ℝ) * (4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ))) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C_F / cδ)]
      exact Real.exp_le_exp.mpr hexp_arg
    have hmul : 2 * C_F ≤
        cδ * Real.exp ((N : ℝ) * (4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ))) := by
      have h1 := (div_le_iff₀ hcδ_pos).mp hratio
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (Real.exp_pos (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ))).le
    have hexp_comb :
        Real.exp ((N : ℝ) * (4 * δ ^ 2 * (K : ℝ) - 2 * (1 - Real.log δ))) *
          Real.exp (-8 * δ ^ 2 * (K : ℝ) * (N : ℝ)) =
        Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc cδ, hexp_comb] at hmul2
    linarith
  have hcomb :
      (1 / 2 : ℝ) * (cδ * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1))) ≤
        (4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) * (C_rate * u * Real.log (1 / u)) := by
    linarith
  have hpow4 : (4 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 4) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hpow5 : (5 : ℝ) ^ (2 * K * N) = Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)) := by
    rw [show (N : ℝ) * (2 * (K : ℝ) * Real.log 5) = ((2 * K * N : ℕ) : ℝ) * Real.log 5 by
      push_cast; ring]
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  have hdiv :
      Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1)) ≤
        Real.exp ((N : ℝ) * Real.log 4) * Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)) *
          ((2 * C_rate / cδ) * u * Real.log (1 / u)) := by
    rw [← hpow4, ← hpow5]
    have h1 : cδ * Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1)) ≤
        2 * ((4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) * (C_rate * u * Real.log (1 / u))) := by
      linarith
    have h2 := (le_div_iff₀' hcδ_pos).mpr h1
    calc Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1))
        ≤ 2 * ((4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) * (C_rate * u * Real.log (1 / u))) / cδ := h2
      _ = (4 : ℝ) ^ N * (5 : ℝ) ^ (2 * K * N) * ((2 * C_rate / cδ) * u * Real.log (1 / u)) := by
          ring
  have hfin : Real.exp (-(4 * δ ^ 2 * (K : ℝ) + 2 * (1 - Real.log δ) + Real.log 4 +
        2 * (K : ℝ) * Real.log 5) * (N : ℝ)) =
      Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1)) *
        (Real.exp ((N : ℝ) * Real.log 4) * Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hfin]
  have hpos_prod : 0 < Real.exp ((N : ℝ) * Real.log 4) *
      Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)) := by positivity
  calc Real.exp (-4 * δ ^ 2 * (K : ℝ) * (N : ℝ) + 2 * (N : ℝ) * (Real.log δ - 1)) *
        (Real.exp ((N : ℝ) * Real.log 4) * Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)))⁻¹
      ≤ (Real.exp ((N : ℝ) * Real.log 4) * Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)) *
          ((2 * C_rate / cδ) * u * Real.log (1 / u))) *
        (Real.exp ((N : ℝ) * Real.log 4) * Real.exp ((N : ℝ) * (2 * (K : ℝ) * Real.log 5)))⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr hpos_prod.le)
    _ = (2 * C_rate / cδ) * u * Real.log (1 / u) := by field_simp

/-- **Theorem 3.5 (`rate:main`, pure analytic core):**
Let `μ ≤ a < b ≤ 2 μ`. Assume `ρ_0` is supported on `[μ, ∞)` with density `rho0Density` on
`[μ, 2 μ]`, each `ρ_u` (`u > 0`) is purely atomic on `(a, b)` and supported on `[μ, ∞)` with
uniformly bounded `F_u(1) ≤ C_F`, and `0 ≤ F_0(t) - F_u(t) ≤ C_rate u log(1/u)` for `t ≥ 1`
and `0 < u ≤ 1/2`. Then there exist `c, u_0 > 0` such that for all `0 < u ≤ u_0`,
`ρ_u` has at least `⌈c log(1/u)⌉` distinct atoms in `(a, b)`. -/
theorem rate_main_analytic
    {ρ0 : Measure ℝ} {ρu : ℝ → Measure ℝ}
    {a b C_F C_rate : ℝ}
    (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu)
    (hCF : 0 < C_F) (hCrate : 0 < C_rate)
    (hρ0_supp : ρ0 (Set.Iio mu) = 0)
    (hρ0_dens : ρ0.restrict (Set.Icc mu (2 * mu)) = rho0TwoWallMeasure.restrict (Set.Icc mu (2 * mu)))
    (hρ0_int : ∀ t : ℝ, 1 ≤ t → Integrable (fun s => Real.exp (-t * s) / (2 * s)) ρ0)
    (hρu_supp : ∀ u : ℝ, 0 < u → ρu u (Set.Iio mu) = 0)
    (hρu_atomic : ∀ u : ℝ, 0 < u → IsFiniteAtomicOn (ρu u) (Set.Icc 0 (2 * mu)))
    (hρu_int : ∀ (u t : ℝ), 0 < u → 1 ≤ t → Integrable (fun s => Real.exp (-t * s) / (2 * s)) (ρu u))
    (hFu1 : ∀ u : ℝ, 0 < u → u ≤ 1 / 2 → lineLaplace (ρu u) 1 ≤ C_F)
    (hFdiff : ∀ (u t : ℝ), 0 < u → u ≤ 1 / 2 → 1 ≤ t →
      0 ≤ lineLaplace ρ0 t - lineLaplace (ρu u) t ∧
      lineLaplace ρ0 t - lineLaplace (ρu u) t ≤ C_rate * u * Real.log (1 / u)) :
    ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
      ((Nat.ceil (c * Real.log (1 / u)) : ℕ) : ℕ∞) ≤ atomCount (ρu u) (Set.Ioo a b) := by
  have hmu_pos : 0 < mu := by unfold mu kappa; norm_num
  have hM0_pos : 0 < M0 := by
    unfold M0
    exact Real.rpow_pos_of_pos (by positivity) _
  set s0 : ℝ := (a + b) / 2
  set ζ0 : ℝ := Real.exp (-s0)
  have hs0_gt : a < s0 := by dsimp [s0]; linarith
  have hs0_lt : s0 < b := by dsimp [s0]; linarith
  have hζ0_pos : 0 < ζ0 := Real.exp_pos _
  have hζ0_lt1 : ζ0 < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hea_gt : ζ0 < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  have heb_lt : Real.exp (-b) < ζ0 := Real.exp_lt_exp.mpr (by linarith)
  set δ : ℝ := min (1 / 4) (min ((Real.exp (-a) - ζ0) / 2) ((ζ0 - Real.exp (-b)) / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]; exact lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_a : 2 * δ ≤ Real.exp (-a) - ζ0 := by
    have h1 : δ ≤ (Real.exp (-a) - ζ0) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_le_b : 2 * δ ≤ ζ0 - Real.exp (-b) := by
    have h1 : δ ≤ (ζ0 - Real.exp (-b)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hζ0_add_lt_ea : ζ0 + δ < Real.exp (-a) := by linarith
  set a' : ℝ := -Real.log (ζ0 + δ)
  have ha'_gt_mu : mu < a' := by
    dsimp [a']
    have h := Real.log_lt_log (by linarith) hζ0_add_lt_ea
    rw [Real.log_exp] at h; linarith
  set c0 : ℝ :=
    (2 * M0 ^ 2 / Real.pi) * (Real.sqrt (a' ^ 2 - mu ^ 2) / (2 * mu) ^ 2) * (1 / (4 * mu))
  have hc0_pos : 0 < c0 := by
    dsimp [c0]; have hsq : 0 < a' ^ 2 - mu ^ 2 := by nlinarith
    positivity
  set cδ : ℝ := 2 * δ * c0
  have hcδ_pos : 0 < cδ := by dsimp [cδ]; positivity
  have h1_sub_log_pos : 0 < 1 - Real.log δ := by
    have : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
    linarith
  set K : ℕ := max 1 (Nat.ceil ((2 * (1 - Real.log δ) + |Real.log (2 * C_F / cδ)| + 1) / (4 * δ ^ 2)))
  have hK_ineq : 2 * (1 - Real.log δ) + |Real.log (2 * C_F / cδ)| + 1 ≤ 4 * δ ^ 2 * (K : ℝ) := by
    have h1 : (2 * (1 - Real.log δ) + |Real.log (2 * C_F / cδ)| + 1) / (4 * δ ^ 2) ≤ (K : ℝ) := by
      calc (2 * (1 - Real.log δ) + |Real.log (2 * C_F / cδ)| + 1) / (4 * δ ^ 2)
          ≤ (Nat.ceil ((2 * (1 - Real.log δ) + |Real.log (2 * C_F / cδ)| + 1) / (4 * δ ^ 2)) : ℝ) :=
            Nat.le_ceil _
        _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 _
    have h4δ : 0 < 4 * δ ^ 2 := by positivity
    have h2 := (div_le_iff₀ h4δ).mp h1
    linarith
  set α : ℝ := 4 * δ ^ 2 * (K : ℝ) + 2 * (1 - Real.log δ) + Real.log 4 + 2 * (K : ℝ) * Real.log 5
  have hα_pos : 0 < α := by
    dsimp [α]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    positivity
  set β : ℝ := 2 * C_rate / cδ
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  set c : ℝ := 1 / (8 * α)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set L0 : ℝ := max 32 (max (8 * α) (4 * |Real.log β| + 4))
  have hL0_ge32 : 32 ≤ L0 := le_max_left _ _
  have hL0_ge8α : 8 * α ≤ L0 := (le_max_left _ _).trans (le_max_right _ _)
  have hL0_geβ : 4 * |Real.log β| + 4 ≤ L0 := (le_max_right _ _).trans (le_max_right _ _)
  set u0 : ℝ := min (1 / 2) (Real.exp (-L0))
  have hu0_pos : 0 < u0 := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨c, u0, hc_pos, hu0_pos, ?_⟩
  intro u hu0_lt hu_le
  have hu12 : u ≤ 1 / 2 := hu_le.trans (min_le_left _ _)
  have hu_exp : u ≤ Real.exp (-L0) := hu_le.trans (min_le_right _ _)
  set L : ℝ := Real.log (1 / u)
  have hL_ge_L0 : L0 ≤ L := by
    dsimp [L]
    have h1 : Real.exp L0 ≤ 1 / u := by
      rw [le_div_iff₀ hu0_lt]
      have := mul_le_mul_of_nonneg_left hu_exp (Real.exp_pos L0).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    calc L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log (1 / u) := Real.log_le_log (Real.exp_pos _) h1
  have hL_ge32 : 32 ≤ L := hL0_ge32.trans hL_ge_L0
  have hL_pos : 0 < L := by linarith
  have hlogL_le : Real.log L ≤ L / 4 := by
    have hx : 8 ≤ L / 4 := by linarith
    have hexp : 1 + (L / 4) + (L / 4) ^ 2 / 2 ≤ Real.exp (L / 4) := by
      have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ L / 4) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h
    have hL_le_exp : L ≤ Real.exp (L / 4) := by nlinarith
    calc Real.log L ≤ Real.log (Real.exp (L / 4)) := Real.log_le_log hL_pos hL_le_exp
      _ = L / 4 := Real.log_exp _
  cases hcard : atomCount (ρu u) (Set.Ioo a b) with
  | top => exact le_top
  | coe m =>
    have hfin : (atomSet (ρu u) (Set.Ioo a b)).Finite :=
      Set.finite_of_encard_eq_coe hcard
    have hncard : hfin.toFinset.card = m := by
      have h1 : (hfin.toFinset.card : ℕ∞) = (atomSet (ρu u) (Set.Ioo a b)).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
      unfold atomCount at hcard
      rw [hcard] at h1
      exact Nat.cast_injective h1
    set N : ℕ := max m 1
    have hN_ge1 : 1 ≤ N := le_max_right _ _
    have hm_le_N : m ≤ N := le_max_left _ _
    have hexists_ζ : ∃ ζ : Fin N → ℝ,
        (∀ i, |ζ i| ≤ 1 ∧ 0 < ζ i ∧ ζ i < 1) ∧
        (∀ s ∈ atomSet (ρu u) (Set.Ioo a b), ∃ i : Fin N, Real.exp (-s) = ζ i) := by
      let e : Fin m ≃ hfin.toFinset :=
        (Fintype.equivFinOfCardEq (by simp [hncard])).symm
      let ζ : Fin N → ℝ := fun i =>
        if hi : i.1 < m then Real.exp (-(e ⟨i.1, hi⟩).1) else ζ0
      refine ⟨ζ, ?_, ?_⟩
      · intro i
        dsimp [ζ]
        split_ifs with hi
        · have hs_mem : (e ⟨i.1, hi⟩).1 ∈ atomSet (ρu u) (Set.Ioo a b) :=
            hfin.mem_toFinset.mp (e ⟨i.1, hi⟩).2
          have hs_pos : 0 < (e ⟨i.1, hi⟩).1 := by linarith [hs_mem.1.1]
          have hpos : 0 < Real.exp (-(e ⟨i.1, hi⟩).1) := Real.exp_pos _
          have hlt1 : Real.exp (-(e ⟨i.1, hi⟩).1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          exact ⟨by rw [abs_of_pos hpos]; exact hlt1.le, hpos, hlt1⟩
        · exact ⟨by rw [abs_of_pos hζ0_pos]; exact hζ0_lt1.le, hζ0_pos, hζ0_lt1⟩
      · intro s hs
        let s' : hfin.toFinset := ⟨s, hfin.mem_toFinset.mpr hs⟩
        let j : Fin m := e.symm s'
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 hm_le_N⟩, ?_⟩
        have hej : (e j).1 = s := by
          have : e j = s' := e.apply_symm_apply s'
          exact congrArg Subtype.val this
        simp [ζ, j.2, hej]
    obtain ⟨ζ, hζ_bnd, hζ_cov⟩ := hexists_ζ
    have hbound : Real.exp (-α * (N : ℝ)) ≤ β * u * L :=
      rate_main_step ha hab hb hCF hCrate hu0_lt hu12 hN_ge1 hδ_pos hδ_le_quarter
        hδ_le_a hδ_le_b rfl hc0_pos hK_ineq hρ0_supp hρ0_dens hρ0_int
        (hρu_supp u hu0_lt) (hρu_atomic u hu0_lt) (hρu_int u · hu0_lt)
        (hFu1 u hu0_lt hu12) (hFdiff u · hu0_lt hu12) hζ_bnd hζ_cov
    have hlog_bound : -α * (N : ℝ) ≤ Real.log β - L + Real.log L := by
      have h1 := Real.log_le_log (Real.exp_pos _) hbound
      rw [Real.log_exp] at h1
      have h2 : Real.log (β * u * L) = Real.log β + Real.log u + Real.log L := by
        rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul hβ_pos.ne' hu0_lt.ne']
      have h3 : Real.log u = -L := by
        dsimp [L]; rw [one_div, Real.log_inv]; ring
      linarith
    have hαN_ge : (1 / 2 : ℝ) * L ≤ α * (N : ℝ) := by
      have hβ_le : Real.log β ≤ L / 4 := by
        have h1 : Real.log β ≤ |Real.log β| := le_abs_self _
        linarith
      linarith
    have hN_ge_real : 4 * c * L ≤ (N : ℝ) := by
      have h1 : 4 * c * L = (1 / (2 * α)) * L := by dsimp [c]; field_simp; ring
      rw [h1]
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * α)]
      linarith
    have hcL_ge1 : 1 ≤ c * L := by
      have h1 : 8 * α ≤ L := hL0_ge8α.trans hL_ge_L0
      dsimp [c]
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity : 0 < 8 * α)]
      exact h1
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
    have hm_eq_N : m = N := by
      have hN2 : 2 ≤ N := by exact_mod_cast hN_ge2
      dsimp [N] at hN2 ⊢
      omega
    have hceil_le : (Nat.ceil (c * L) : ℝ) ≤ (m : ℝ) := by
      rw [hm_eq_N]
      have h1 : (Nat.ceil (c * L) : ℝ) < c * L + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    exact_mod_cast (by exact_mod_cast hceil_le : Nat.ceil (c * L) ≤ m)

end IsingWeakFieldParticles
