-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.RowLimit
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import FoundationA.LocalMixing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Reflection estimates for separated local observables -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection
variable {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)

def pair (β u : ℝ) (F G : Past) (n : ℕ) :=
  E β u (fun σ => F.f σ * G.f (σ ∘ rowRef (n+1)))

def shift (F : Past) (d : ℕ) : Past where
  f σ := F.f (σ ∘ pastShift d)
  loc := F.loc.relabel _
  dep σ τ h := F.dep _ _ fun z hz => h (pastShift d z) (by change -(d:ℤ) + z.1 ≤ 0; omega)

def combine (a : ℝ) (F G : Past) : Past where
  f σ := a * F.f σ + G.f σ
  loc := F.loc.combine G.loc (fun x y => a*x+y)
  dep σ τ h := by rw [F.dep σ τ h,G.dep σ τ h]

def center (β u : ℝ) (F : Past) : Past where
  f σ := F.f σ - E β u F.f
  loc := F.loc.combine F.loc (fun x _ => x - E β u F.f)
  dep σ τ h := by rw [F.dep σ τ h]

private lemma quadratic {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t^2*a + 2*t*b + c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with hz|hp
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    have hh := h (-(c+1)/(2*b))
    rw [mul_zero, zero_add, show 2 * (-(c+1)/(2*b)) * b = -(c+1) by field_simp] at hh
    linarith
  have hh := mul_nonneg hp.le (h (-b/a))
  rw [show a * ((-b/a)^2*a + 2*(-b/a)*b+c) = a*c - b^2 by field_simp; ring] at hh
  linarith

include hβ hu

lemma eval_add {F G : Spins → ℝ} (hf : Local F) (hg : Local G) (a : ℝ) :
    E β u (fun σ => a * F σ + G σ) = a * E β u F + E β u G := by
  have hc := (ferro hβ).localConvergence (fun _ => hu) .plus
  exact tendsto_nhds_unique (hc _ (hf.combine hg (fun x y => a*x+y)))
    ((((hc _ hf).const_mul a).add (hc _ hg)).congr fun Λ => by
      rw [boxMean_add,boxMean_const_mul])

lemma pair_comm (F G : Past) (n : ℕ) : pair β u F G n = pair β u G F n := by
  let r := rowRef (n+1)
  have hj (x y : Site) : J β (r x) (r y) = J β x y := by
    simp only [r,rowRef,J,Equiv.coe_fn_mk, sub_sub_sub_cancel_left,abs_sub_comm y.1 x.1]
  have he := state_symm (ferro hβ) (fun _ => hu) .plus r hj (fun _ => rfl)
    (F.loc.prod (G.loc.relabel r))
  refine he.symm.trans ?_
  unfold pair E
  congr 1
  funext σ
  have hr : (σ ∘ r) ∘ r = σ := funext fun z => congrArg σ (show r (r z) = z from r.left_inv z)
  rw [hr,mul_comm]

lemma pair_shift (F G : Past) (n d : ℕ) :
    pair β u (shift F d) G n = pair β u F G (n+d) := by
  have he := state_translate (ferro hβ) hu .plus (J_translate β) (-(d:ℤ),0)
    (F.loc.prod (G.loc.relabel (rowRef (n+d+1))))
  refine Eq.trans ?_ he
  unfold pair E
  apply congrArg
  funext σ
  apply congrArg (fun f => F.f (σ ∘ pastShift d) * G.f f)
  funext z
  apply congrArg σ
  change ((↑(n+1 : ℕ) : ℤ)-z.1,z.2) =
    ((-(d:ℤ),0) : Site) + ((↑(n+d+1 : ℕ) : ℤ)-z.1,z.2)
  ext <;> simp
  omega

lemma pair_add (a : ℝ) (F G H : Past) (n : ℕ) :
    pair β u (combine a F G) H n = a * pair β u F H n + pair β u G H n := by
  unfold pair
  rw [← eval_add hβ hu (F.loc.prod (H.loc.relabel (rowRef (n+1))))
    (G.loc.prod (H.loc.relabel (rowRef (n+1)))) a]
  simp only [combine,add_mul,mul_assoc]

lemma cs (F G : Past) (n : ℕ) :
    pair β u F G n ^ 2 ≤ pair β u F F n * pair β u G G n := by
  apply quadratic (show 0 ≤ pair β u F F n from lag_nonneg hβ hu .plus F n)
  intro a
  have h : 0 ≤ pair β u (combine a F G) (combine a F G) n :=
    lag_nonneg hβ hu .plus _ n
  rw [pair_add hβ hu, pair_comm hβ hu F, pair_comm hβ hu G, pair_add hβ hu,
    pair_add hβ hu, pair_comm hβ hu G F] at h
  linarith

lemma logconvex (F : Past) (n : ℕ) :
    pair β u F F (n+1) ^ 2 ≤ pair β u F F n * pair β u F F (n+2) := by
  have h := cs hβ hu F (shift F 1) n
  rw [pair_comm hβ hu F (shift F 1), pair_shift hβ hu, pair_shift hβ hu,
      pair_comm hβ hu F (shift F 1), pair_shift hβ hu] at h
  exact h

lemma affine {F : Spins → ℝ} (hf : Local F) (a b : ℝ) :
    E β u (fun σ => a * F σ + b) = a * E β u F + b := by
  rw [eval_add hβ hu hf (local_const b)]
  have hb : E β u (fun _ => b) = b := by
    simp only [E,state,boxMean,gibbsMean_const]
    exact tendsto_const_nhds.limUnder_eq
  rw [hb]

lemma pair_center (F G : Past) (n : ℕ) :
    pair β u (center β u F) (center β u G) n =
      pair β u F G n - E β u F.f * E β u G.f := by
  let r := rowRef (n+1)
  have hj (x y : Site) : J β (r x) (r y) = J β x y := by
    simp only [r,rowRef,J,Equiv.coe_fn_mk, sub_sub_sub_cancel_left,abs_sub_comm y.1 x.1]
  have he : E β u (fun σ => G.f (σ ∘ r)) = E β u G.f :=
    state_symm (ferro hβ) (fun _ => hu) .plus r hj (fun _ => rfl) G.loc
  let a := E β u F.f
  let b := E β u G.f
  have hprod := F.loc.prod (G.loc.relabel r)
  have haux : Local (fun σ => (-a) * G.f (σ ∘ r) + (1 * (F.f σ * G.f (σ ∘ r)) + a*b)) :=
    (G.loc.relabel r).combine hprod (fun x y => -a*x + (1*y+a*b))
  have aux (σ : Spins) : (F.f σ - a) * (G.f (σ ∘ r) - b) =
      -b * F.f σ + (-a * G.f (σ ∘ r) + (1 * (F.f σ * G.f (σ ∘ r)) + a*b)) := by ring
  change E β u (fun σ => (F.f σ - a) * (G.f (σ ∘ r) - b)) = _
  simp_rw [aux]
  rw [eval_add hβ hu F.loc haux, eval_add hβ hu (G.loc.relabel r)
    (hprod.combine hprod (fun x _ => 1*x+a*b)), affine hβ hu hprod, he]
  dsimp [pair,r,a,b]
  ring

lemma center_cov (F G : Past) (n : ℕ) :
    pair β u (center β u F) (center β u G) n =
      cov (E β u) F.f (fun σ => G.f (σ ∘ rowRef (n+1))) := by
  have hj (x y : Site) : J β (rowRef (n+1) x) (rowRef (n+1) y) = J β x y := by
    simp only [rowRef,J,Equiv.coe_fn_mk, sub_sub_sub_cancel_left,abs_sub_comm y.1 x.1]
  rw [pair_center hβ hu, cov, show E β u (fun σ => G.f (σ ∘ rowRef (n+1))) = E β u G.f from
    state_symm (ferro hβ) (fun _ => hu) .plus _ hj (fun _ => rfl) G.loc]
  rfl

omit hβ hu in
lemma logconvex_decay (f : ℕ → ℝ) (hnn : ∀ n, 0 ≤ f n)
    (hlog : ∀ n, f (n+1)^2 ≤ f n * f (n+2)) {r : ℝ} (hr : 0 < r)
    (hl : Tendsto (fun n => f n * r^n) atTop (𝓝 0)) (n : ℕ) :
    f n * r^n ≤ f 0 := by
  let g := fun n => f n * r^n
  have hg (k) : 0 ≤ g k := mul_nonneg (hnn k) (pow_nonneg hr.le _)
  have hc (k) : g (k+1) ^ 2 ≤ g k * g (k+2) := by
    dsimp [g]
    rw [mul_pow, mul_mul_mul_comm (f k), ← pow_add, ← pow_mul,
      show (k + 1) * 2 = k + (k+2) by omega]
    exact mul_le_mul_of_nonneg_right (hlog k) (by positivity)
  have hanti : Antitone g := by
    apply antitone_nat_of_succ_le
    intro k
    by_contra! h
    have hincr (i) (hi : k ≤ i) : g i < g (i+1) := by
      induction i, hi using Nat.le_induction with
      | base => exact h
      | succ i hi ih =>
        by_contra! hbad
        have hle := (hc i).trans (mul_le_mul_of_nonneg_left hbad (hg i))
        exact (not_lt.mpr hle) (by simpa [sq] using mul_lt_mul_of_pos_right ih ((hg i).trans_lt ih))
    have hp : 0 < g (k+1) := (hg k).trans_lt h
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds hp))
    have hmono (j) (hj : k+1 ≤ j) : g (k+1) ≤ g j := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact ih.trans (hincr j (by omega)).le
    exact (not_lt.mpr (hmono (max (k+1) m) (le_max_left _ _))) (hm _ (le_max_right _ _))
  simpa [g] using hanti (Nat.zero_le n)

def SpinBound (β u r : ℝ) : Prop :=
  ∀ x y : Site, Tendsto (fun n : ℕ =>
    cov (E β u) (coord x) (coord (rowRef (n+1) y)) * r^n) atTop (𝓝 0)

/-- Only fixed observable supports enter the asymptotic mixing estimate. -/
lemma centered_limit {r : ℝ} (hr : 0 < r) (hb : SpinBound β u r) (F : Past) :
    Tendsto (fun n => pair β u (center β u F) (center β u F) n * r^n) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := F.loc.exists_bound
  obtain ⟨A,hA⟩ := F.loc
  have hh : Tendsto (fun n : ℕ => M * M * ∑ x ∈ A, ∑ y ∈ A,
      cov (E β u) (coord x) (coord (rowRef (n+1) y)) * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum A fun x _ =>
      tendsto_finsetSum A fun y _ => hb x y).const_mul (M*M)
  refine squeeze_zero (fun n => mul_nonneg (lag_nonneg hβ hu .plus _ n)
    (pow_nonneg hr.le _)) (fun n => ?_) hh
  have hrel (σ τ : Spins) (he : ∀ z ∈ A.map (rowRef (n+1)).toEmbedding, σ z = τ z) :
      F.f (σ ∘ rowRef (n+1)) = F.f (τ ∘ rowRef (n+1)) :=
    hA _ _ fun x hx => he _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
  have hm := local_mixing (ferro hβ) (fun _ => hu) .plus hA hrel hM
    (fun σ => hM (σ ∘ rowRef (n+1)))
  rw [center_cov hβ hu]
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm)
    (pow_nonneg hr.le n)).trans_eq ?_
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, mul_assoc, Finset.sum_mul, E]

/-- Uniform prefactor from a bound at the reflecting plane. -/
lemma pair_decay {r : ℝ} (hr : 0 < r) (hb : SpinBound β u r)
    (F G : Past) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hf : pair β u F F 0 ≤ C) (hg : pair β u G G 0 ≤ C) :
    |cov (E β u) F.f (fun σ => G.f (σ ∘ rowRef (n+1)))| * r^n ≤ C := by
  have hbnd (A : Past) (hA : pair β u A A 0 ≤ C) :
      pair β u (center β u A) (center β u A) n * r^n ≤ C := by
    apply (logconvex_decay (pair β u (center β u A) (center β u A))
      (fun i => lag_nonneg hβ hu .plus (center β u A) i)
      (logconvex hβ hu _) hr (centered_limit hβ hu hr hb A) n).trans
    rw [pair_center hβ hu]
    exact (sub_le_self _ (mul_self_nonneg _)).trans hA
  rw [← center_cov hβ hu]
  have hh := cs hβ hu (center β u F) (center β u G) n
  have hsq := mul_le_mul (hbnd F hf) (hbnd G hg)
    (mul_nonneg (lag_nonneg hβ hu .plus _ n) (pow_nonneg hr.le n)) hc
  rw [mul_mul_mul_comm, ← sq, ← sq] at hsq
  have ha := (mul_le_mul_of_nonneg_right hh (sq_nonneg (r^n))).trans hsq
  exact (sq_le_sq₀ (by positivity) hc).mp (by rw [mul_pow,sq_abs]; exact ha)

omit hβ hu in
theorem spin_bound {R : ℕ} (hR : 1 ≤ R) {v C c : ℝ} (hv : 0 ≤ v) (hC : 0 < C)
    (hc : 0 < c)
    (hdec : ∀ z : Site, z ≠ (0,0) →
      (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R z ≤
        C * ((R : ℝ) / siteNorm z) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm z / R)) :
    SpinBound (betaScale R) (fieldScale R v) (Real.exp (c / 4 / R)) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRp : (0 : ℝ) < R := by linarith
  intro x y
  have hbase : Real.exp (-(c / 4 / R)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < c / 4 / R := by positivity
    linarith)
  have ht : Tendsto (fun n : ℕ => C * Real.exp (-(c / 4 / R))^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hbase).const_mul C
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun n => mul_nonneg (cov_nonneg (ferro (betaScale_nonneg R))
      (fun _ => fieldScale_nonneg R hv) .plus _ _) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * (x.1.natAbs + y.1.natAbs + R))] with n hn
  let z := rowRef (n+1) y - x
  have hz : 0 < z.1 ∧ (n : ℤ) ≤ 2*z.1 ∧ (R : ℤ) ≤ z.1 := by
    change 0 < (↑(n+1 : ℕ) : ℤ) - y.1 - x.1 ∧
      (n : ℤ) ≤ 2 * ((↑(n+1 : ℕ) : ℤ) - y.1 - x.1) ∧
      (R : ℤ) ≤ (↑(n+1 : ℕ) : ℤ) - y.1 - x.1
    omega
  have hz0 : z ≠ (0,0) := fun h => (ne_of_gt hz.1) (congrArg Prod.fst h)
  have hlen : (z.1 : ℝ) ≤ siteNorm z := by
    calc (z.1 : ℝ) ≤ |(z.1 : ℝ)| := le_abs_self _
      _ = Real.sqrt ((z.1 : ℝ)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hzr := (show (R : ℝ) ≤ z.1 by exact_mod_cast hz.2.2).trans hlen
  have hzn : (n : ℝ) ≤ 2 * siteNorm z :=
    (show (n : ℝ) ≤ 2 * z.1 by exact_mod_cast hz.2.1).trans (by linarith)
  have hp : ((R : ℝ) / siteNorm z) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hRp.le (hRp.le.trans hzr))
      ((div_le_one (hRp.trans_le hzr)).mpr hzr) (by norm_num)
  have hco : covLat R v x (rowRef (n+1) y) ≤ cov0Lat R z := by
    apply (ghs_cov_antitone_thm R x _ hv).trans
    rw [covLat_trans R le_rfl x]
    exact le_rfl
  have h1 : cov0Lat R z ≤ C * Real.exp (-c * siteNorm z / R) :=
    (le_mul_of_one_le_left (cov0Lat_nonneg R z) (Real.one_le_rpow hR1 (by norm_num :
      (0 : ℝ) ≤ 1/4))).trans ((hdec z hz0).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC.le hp) (Real.exp_pos _).le))
  apply (mul_le_mul_of_nonneg_right (hco.trans h1)
    (by positivity : 0 ≤ Real.exp (c / 4 / R)^n)).trans
  rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.exp_le_exp]
  field_simp
  nlinarith




end IsingWeakFieldParticles.Reflection
