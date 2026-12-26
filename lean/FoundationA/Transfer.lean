-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Defs

/-! Complete monotonicity for arbitrary real positive transfer contractions.
Two forward differences replace the observable by its increment. No gap hypothesis,
finite dimension, or completeness of the row space is required. -/
@[expose] public section
open Filter Topology Finset
open scoped InnerProductSpace
noncomputable section
namespace TransferGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}

def correlation (T : H →L[ℝ] H) (v : H) (n : ℕ) : ℝ := ⟪v, (T ^ n) v⟫_ℝ

theorem pow_add_apply (T : H →L[ℝ] H) (n k : ℕ) (x : H) :
    (T ^ (n + k)) x = (T ^ n) ((T ^ k) x) := by rw [pow_add]; rfl

namespace PositiveContraction
variable (h : PositiveContraction T)
include h

theorem pow_symm (n : ℕ) (v w : H) : ⟪(T ^ n) v, w⟫_ℝ = ⟪v, (T ^ n) w⟫_ℝ := by
  induction n generalizing w with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    change ⟪T ((T ^ n) v), w⟫_ℝ = ⟪v, (T ^ n) (T w)⟫_ℝ
    rw [h.symmetric, ih]

theorem shift (x : H) (d n : ℕ) : ⟪(T ^ d) x, (T ^ n) x⟫_ℝ = correlation T x (n + d) := by
  rw [h.pow_symm, correlation, Nat.add_comm n, pow_add_apply]

theorem two_step (v : H) (n : ℕ) :
    correlation T v (n + 2) = correlation T (T v) n := by
  rw [show n + 2 = n + 1 + 1 by rfl, ← h.shift, pow_succ]
  rfl

theorem corr_nonneg (v : H) (n : ℕ) : 0 ≤ correlation T v n := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero => simp [correlation]
  | one => simpa [correlation] using h.positive v
  | more n ih _ => rw [h.two_step]; exact ih _

theorem corr_antitone (v : H) : Antitone (correlation T v) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n using Nat.twoStepInduction generalizing v with
  | zero =>
    have hle := (real_inner_le_norm v (T v)).trans
      (mul_le_mul_of_nonneg_left (h.contract v) (norm_nonneg _))
    simpa [correlation, real_inner_self_eq_norm_sq, sq] using hle
  | one =>
    have hle := (real_inner_le_norm (T v) (T (T v))).trans
      (mul_le_mul_of_nonneg_left (h.contract (T v)) (norm_nonneg _))
    have hp := h.positive (v - T v)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← h.symmetric v (T v), real_inner_self_eq_norm_sq] at hp
    rw [h.two_step]
    simp only [correlation, pow_zero, pow_one]
    change ⟪T v, T v⟫_ℝ ≤ ⟪v, T v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    nlinarith
  | more n ih _ =>
    rw [show n + 2 + 1 = n + 1 + 2 by rfl, h.two_step, h.two_step]
    exact ih _

theorem diff_twice (v : H) (d : ℕ) :
    fwdDiff d (fwdDiff d (correlation T v)) = correlation T (v - (T ^ d) v) := by
  funext n
  simp only [fwdDiff]
  conv_rhs =>
    rw [correlation, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      h.shift, ← pow_add_apply, h.shift]
  unfold correlation
  ring

theorem alternating (v : H) (n d j : ℕ) :
    0 ≤ (-1 : ℝ) ^ j * ((fwdDiff d)^[j] (correlation T v)) n := by
  induction j using Nat.twoStepInduction generalizing v with
  | zero => simpa using h.corr_nonneg v n
  | one =>
    simp only [pow_one, Function.iterate_one, fwdDiff]
    linarith [h.corr_antitone v (Nat.le_add_right n d)]
  | more j ih _ =>
    rw [pow_add, Function.iterate_succ_apply, Function.iterate_succ_apply,
      h.diff_twice, neg_one_sq, mul_one]
    exact ih _

theorem cm (v : H) : CM (correlation T v) := by
  intro n d j
  have hh := h.alternating v n d j
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (-1 : ℝ)^j * (-1 : ℝ)^(j-i) = (-1 : ℝ)^i := by
    rw [← pow_add, show j + (j-i) = i + 2*(j-i) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc, ← mul_assoc, he]

end PositiveContraction

theorem CM.const_mul {a : ℕ → ℝ} (ha : CM a) {r : ℝ} (hr : 0 ≤ r) :
    CM (fun n => r * a n) := by
  intro n d j
  have h := mul_nonneg hr (ha n d j)
  rw [Finset.mul_sum] at h
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ => by ring)

theorem CM.of_limit {ι : Type*} {l : Filter ι} [l.NeBot] {a : ι → ℕ → ℝ} {b : ℕ → ℝ}
    (ha : ∀ᶠ i in l, CM (a i)) (hb : ∀ n, Tendsto (fun i => a i n) l (𝓝 (b n))) : CM b := by
  intro n d j
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
    (hb (n + i*d)).const_mul ((-1 : ℝ)^i * (Nat.choose j i : ℝ)))
    (ha.mono fun _ h => h n d j)

end TransferGap
end
