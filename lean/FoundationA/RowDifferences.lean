-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Planar
public import FoundationA.RowSum

/-! A bounded family of reflection correlations that is closed under second
differences is completely monotone. This argument does not construct a Hilbert space.
Using reflections at positive separation avoids any convention about the middle row. -/
@[expose] public section
open Filter Topology Finset
namespace TransferGap

private theorem noninc_of_convex_bounded (a : ℕ → ℝ) (n d : ℕ)
    (hc : ∀ m, 0 ≤ fwdDiff d (fwdDiff d a) m) (M : ℝ) (hm : ∀ m, a m ≤ M) :
    a (n + d) ≤ a n := by
  let δ := a (n+d) - a n
  have hl (k : ℕ) : δ ≤ fwdDiff d a (n + k*d) := by
    induction k with
    | zero => simpa only [zero_mul, add_zero] using (show δ ≤ fwdDiff d a n from le_rfl)
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc]
      exact ih.trans (sub_nonneg.mp (hc (n+k*d)))
  have hg (k : ℕ) : a n + k * δ ≤ a (n + k*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← add_assoc, Nat.cast_succ]
      have h := hl k
      rw [fwdDiff] at h
      linarith
  by_contra! hbad
  have hp : 0 < δ := sub_pos.mpr hbad
  obtain ⟨k,hk⟩ := exists_nat_gt ((M - a n) / δ)
  have := (div_lt_iff₀ hp).mp hk
  linarith [(hg k).trans (hm _)]

theorem cm_of_diff_family {X : Type*} (a : X → ℕ → ℝ)
    (hp : ∀ x n, 0 ≤ a x n) (hb : ∀ x, ∃ M, ∀ n, a x n ≤ M)
    (hd : ∀ x d, ∃ y, fwdDiff d (fwdDiff d (a x)) = a y) (x : X) : CM (a x) := by
  intro n d j
  have hh : 0 ≤ (-1 : ℝ)^j * ((fwdDiff d)^[j] (a x)) n := by
    induction j using Nat.twoStepInduction generalizing x with
    | zero => simpa using hp x n
    | one =>
      obtain ⟨y,hy⟩ := hd x d
      obtain ⟨M,hm⟩ := hb x
      have hc : ∀ m, 0 ≤ fwdDiff d (fwdDiff d (a x)) m := by rw [hy]; exact hp y
      simp only [pow_one, Function.iterate_one, fwdDiff]
      linarith [noninc_of_convex_bounded (a x) n d hc M hm]
    | more j ih _ =>
      obtain ⟨y,hy⟩ := hd x d
      rw [pow_add, Function.iterate_succ_apply, Function.iterate_succ_apply, hy, neg_one_sq, mul_one]
      exact ih y
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum] at hh
  refine hh.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (-1 : ℝ)^j * (-1 : ℝ)^(j-i) = (-1 : ℝ)^i := by
    rw [← pow_add, show j + (j-i) = i + 2*(j-i) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← mul_assoc, ← mul_assoc, he]
end TransferGap

namespace LatticeGibbs.Planar
abbrev Spins := Site → Bool
def rowRef (n : ℕ) : Equiv.Perm Site where
  toFun z := ((n:ℤ)-z.1,z.2)
  invFun z := ((n:ℤ)-z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp

def pastShift (d : ℕ) : Equiv.Perm Site := Equiv.addLeft (-(d:ℤ), (0:ℤ))

structure Past where
  f : Spins → ℝ
  loc : Local f
  dep : ∀ σ τ : Spins, (∀ z, z.1 ≤ 0 → σ z = τ z) → f σ = f τ

def Past.diff (F : Past) (d : ℕ) : Past where
  f σ := F.f σ - F.f (σ ∘ pastShift d)
  loc := F.loc.combine (F.loc.relabel _) (· - ·)
  dep σ τ h := congrArg₂ (· - ·) (F.dep σ τ h)
    (F.dep _ _ fun z hz => h (pastShift d z) (by change -(d:ℤ) + z.1 ≤ 0; omega))

noncomputable def lag (β u : ℝ) (b : Boundary) (F : Past) (n : ℕ) : ℝ :=
  state (J β) b (fun _ => u) (fun σ => F.f σ * F.f (σ ∘ rowRef (n+1)))

variable {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (b : Boundary)
include hβ hu

theorem lag_bounded (F : Past) : ∃ M, ∀ n, lag β u b F n ≤ M := by
  obtain ⟨M,hM⟩ := F.loc.exists_bound
  refine ⟨M*M, fun n => ?_⟩
  apply le_of_tendsto (tendsto_boxMean (ferro hβ) (fun _ => hu) b
    (F.loc.prod (F.loc.relabel (rowRef (n+1)))))
  filter_upwards with Λ
  apply le_trans (le_abs_self _)
  apply abs_boxMean_le
  intro σ
  rw [abs_mul]
  exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM σ))

private theorem state_sub {f g : Spins → ℝ} (hf : Local f) (hg : Local g) :
    state (J β) b (fun _ => u) (fun σ => f σ - g σ) =
      state (J β) b (fun _ => u) f - state (J β) b (fun _ => u) g := by
  have hc := (ferro hβ).localConvergence (fun _ => hu) b
  exact tendsto_nhds_unique (hc _ (hf.combine hg (· - ·))) (((hc _ hf).sub (hc _ hg)).congr
    fun Λ => by simp only [boxMean, gibbsMean, mul_sub, sum_sub_distrib, sub_div])

private theorem lag_shift (F : Past) (n d : ℕ) :
    state (J β) b (fun _ => u)
      (fun σ => F.f (σ ∘ pastShift d) * F.f (σ ∘ rowRef (n+1))) = lag β u b F (n + d) := by
  have he := state_translate (ferro hβ) hu b (J_translate β) (-(d:ℤ),0)
    (F.loc.prod (F.loc.relabel (rowRef (n+d+1))))
  refine Eq.trans ?_ he
  apply congrArg
  funext σ
  apply congrArg (fun f => F.f (σ ∘ pastShift d) * F.f f)
  funext z
  apply congrArg σ
  change ((↑(n+1 : ℕ) : ℤ)-z.1,z.2) =
    ((-(d:ℤ),0) : Site) + ((↑(n+d+1 : ℕ) : ℤ)-z.1,z.2)
  ext <;> simp
  omega

theorem lag_diff (F : Past) (d : ℕ) :
    fwdDiff d (fwdDiff d (lag β u b F)) = lag β u b (F.diff d) := by
  funext n
  have he (m : ℕ) (σ : Spins) :
      (σ ∘ rowRef (m+1)) ∘ pastShift d = σ ∘ rowRef (m+d+1) := by
    funext z
    apply congrArg σ
    change ((↑(m+1 : ℕ) : ℤ)-(-(d:ℤ)+z.1), (0:ℤ)+z.2) = ((↑(m+d+1 : ℕ) : ℤ)-z.1,z.2)
    simp
    omega
  let L (m : ℕ) : Spins → ℝ := fun σ => F.f σ * F.f (σ ∘ rowRef (m+1))
  let R (m : ℕ) : Spins → ℝ := fun σ => F.f (σ ∘ pastShift d) * F.f (σ ∘ rowRef (m+1))
  have hl (m) : Local (L m) := F.loc.prod (F.loc.relabel _)
  have hr (m) : Local (R m) := (F.loc.relabel _).prod (F.loc.relabel _)
  have hsub (m) := (hl m).combine (hr m) (· - ·)
  have hc : (fun σ => (F.diff d).f σ * (F.diff d).f (σ ∘ rowRef (n+1))) =
      (fun σ => (L n σ - R n σ) - (L (n+d) σ - R (n+d) σ)) := by
    funext σ
    simp only [Past.diff, he, L, R]
    ring
  have hs (m) : state (J β) b (fun _ => u) (R m) = lag β u b F (m + d) :=
    lag_shift hβ hu b F m d
  have ht (m) : state (J β) b (fun _ => u) (L m) = lag β u b F m := rfl
  conv_rhs =>
    rw [lag, hc, state_sub hβ hu b (hsub n) (hsub (n+d)), state_sub hβ hu b (hl n) (hr n),
      state_sub hβ hu b (hl (n+d)) (hr (n+d)), hs, hs, ht, ht]
  simp only [fwdDiff]
  ring

end LatticeGibbs.Planar
