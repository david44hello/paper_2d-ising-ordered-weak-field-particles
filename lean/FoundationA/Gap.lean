-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Transfer

/-! A gap from a common decay rate on a dense family of centered vectors. The constants
may depend on the vector and on the strip. Only the rate survives the argument. -/
@[expose] public section
open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace TransferGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H} {r : ℝ}

/-- A bound on one centered transfer step. For a lattice spacing a the physical
rate ν corresponds to r = exp (-ν * a). -/
def StepBound (T : H →L[ℝ] H) (r : ℝ) : Prop := ∀ v, ‖T v‖ ≤ r * ‖v‖

theorem StepBound.iterate (h : StepBound T r) (hr : 0 ≤ r) (v : H) (n : ℕ) :
    ‖(T^n) v‖ ≤ r^n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T, pow_succ' r, mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem StepBound.mixed (h : StepBound T r) (hr : 0 ≤ r) (v w : H) (n : ℕ) :
    |⟪v, (T^n) w⟫_ℝ| ≤ ‖v‖ * ‖w‖ * r^n := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.iterate hr w n) (norm_nonneg v)).trans_eq (by ring)

theorem StepBound.decay {ν a : ℝ} (h : StepBound T (Real.exp (-ν * a))) (v w : H) (n : ℕ) :
    |⟪v, (T^n) w⟫_ℝ| ≤ ‖v‖ * ‖w‖ * Real.exp (-ν * (n * a)) := by
  rw [show -ν * (n * a) = (n : ℝ) * (-ν * a) by ring, Real.exp_natCast_mul]
  exact h.mixed (Real.exp_pos _).le v w n

theorem StepBound.influence {ν a d loss A B : ℝ} {n : ℕ} (hν : 0 ≤ ν)
    (h : StepBound T (Real.exp (-ν * a))) (v w : H)
    (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ B) (hd : d - loss ≤ n * a) :
    |⟪v, (T^n) w⟫_ℝ| ≤ A * B * Real.exp (ν * loss) * Real.exp (-ν * d) := by
  rw [mul_assoc (A*B), ← Real.exp_add]
  have hA := (norm_nonneg _).trans hv
  have hB := (norm_nonneg _).trans hw
  refine (h.decay v w n).trans (mul_le_mul (mul_le_mul hv hw (norm_nonneg _) hA)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (mul_nonneg hA hB))
  nlinarith [mul_le_mul_of_nonneg_left hd hν]

namespace PositiveContraction
variable (h : PositiveContraction T)
include h

theorem norm_sq_le (w : H) : ‖T w‖ ^ 2 ≤ ‖w‖ * ‖T (T w)‖ := by
  rw [← real_inner_self_eq_norm_sq, h.symmetric]
  exact real_inner_le_norm _ _

/-- Successive ratios of norms cannot decrease for a symmetric transfer. -/
theorem propagate (v : H) (q : ℝ) (hq : 0 ≤ q) (hv : q * ‖v‖ ≤ ‖T v‖) (n : ℕ) :
    q ^ n * ‖v‖ ≤ ‖(T ^ n) v‖ := by
  have hs (k : ℕ) : q * ‖(T ^ k) v‖ ≤ ‖(T ^ (k+1)) v‖ := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      let w := (T^k) v
      rw [pow_succ' T k] at ih
      rw [pow_succ' T (k+1), pow_succ' T k]
      change q * ‖w‖ ≤ ‖T w‖ at ih
      change q * ‖T w‖ ≤ ‖T (T w)‖
      by_cases hz : w = 0
      · simp [hz]
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
      calc
        ‖w‖ * (q * ‖T w‖) = (q * ‖w‖) * ‖T w‖ := by ring
        _ ≤ ‖T w‖ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)
        _ ≤ _ := h.norm_sq_le w
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hq).trans (hs n)

/-- Eventual diagonal estimates suffice. The prefactor disappears. -/
theorem step_of_corr (v : H) (hr : 0 < r) (C : ℝ)
    (hc : ∀ᶠ n : ℕ in atTop, correlation T v n ≤ C * r^n) : ‖T v‖ ≤ r * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hvp := norm_pos_iff.mpr hv
  by_contra! hbad
  let q := ‖T v‖ / ‖v‖
  have hq : r < q := (lt_div_iff₀ hvp).mpr hbad
  have hq' : q * ‖v‖ = ‖T v‖ := div_mul_cancel₀ _ hvp.ne'
  have hp : 1 < (q/r)^2 := one_lt_pow₀ ((one_lt_div hr).mpr hq) (by decide)
  have hb := (tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (eventually_gt_atTop (C / ‖v‖^2))
  have hd : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  obtain ⟨n, hn, hcn⟩ := (hb.and (hd.eventually hc)).exists
  have he : correlation T v (n+n) = ‖(T^n) v‖^2 := by
    rw [correlation, pow_add_apply, ← h.pow_symm, real_inner_self_eq_norm_sq]
  rw [he, pow_add] at hcn
  have hl := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (hr.trans hq).le n) hvp.le)
    (h.propagate v q (hr.trans hq).le hq'.le n) 2
  apply (not_le.mpr hn)
  rw [← pow_mul, Nat.mul_comm, pow_mul, div_pow, div_pow, div_le_div_iff₀
    (by positivity) (by positivity)]
  rw [mul_pow] at hl
  simpa only [sq, mul_assoc] using hl.trans hcn

theorem gap_of_dense {D : Set H} (hd : Dense D) (hr : 0 < r)
    (hc : ∀ v ∈ D, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, correlation T v n ≤ C * r^n) :
    StepBound T r := by
  have hs : IsClosed {v : H | ‖T v‖ ≤ r * ‖v‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  intro v
  apply closure_minimal (s := D) _ hs (hd v)
  intro w hw
  obtain ⟨C,hC⟩ := hc w hw
  exact h.step_of_corr w hr C hC

end PositiveContraction
end TransferGap
end
