-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Reflect
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField
public import IsingWeakFieldParticles.Proofs.Sec4Dual

/-! # Columns between two horizontal cuts -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles
namespace Columns
open Reflection

def cut (R : ℕ) (i l h : ℤ) (σ : Spins) :=
  (R : ℝ) ^ (1/4 : ℝ) * disorderObs R (edges i l h) σ

lemma edges_good (i l h : ℤ) : WellOrientedBonds (edges i l h) := by
  intro e he
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp he
  change (|i-(i+1)| + |y-y| = 1) ∧ (i < i+1 ∨ _)
  exact ⟨by simp, Or.inl (by omega)⟩

lemma cut_local (R : ℕ) (i l h : ℤ) : Local (cut R i l h) :=
  (local_const _).prod (local_disorderObs R _)

lemma cut_eval (R : ℕ) (i l h : ℤ) (σ : Spins) :
    cut R i l h σ = (R : ℝ) ^ (1/4 : ℝ) *
      ∏ y ∈ Finset.Ico l h, Real.exp (-2 * betaScale R * coord (i,y) σ * coord (i+1,y) σ) := by
  unfold cut disorderObs edges
  rw [Finset.prod_map]
  rfl

lemma cut_shift (R : ℕ) (i l h d b : ℤ) (σ : Spins) :
    cut R (i+d) (l+b) (h+b) σ = cut R i l h (fun x => σ ((d,b) + x)) := by
  rw [cut_eval,cut_eval]
  congr 1
  symm
  refine Finset.prod_bij (fun y _ => y+b) ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_Ico] at *; omega
  · intro a ha c hc hac; omega
  · intro y hy
    refine ⟨y-b,?_,by omega⟩
    simp only [Finset.mem_Ico] at *; omega
  · intro y _
    simp [coord,add_comm,add_left_comm,add_assoc]

lemma cut_mirror (R : ℕ) (i l h b : ℤ) (σ : Spins) :
    cut R i l h (fun x => σ (x.1,b-x.2)) = cut R i (b+1-h) (b+1-l) σ := by
  rw [cut_eval,cut_eval]
  congr 1
  refine Finset.prod_bij (fun y _ => b-y) ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_Ico] at *; omega
  · intro a ha c hc hac; omega
  · intro y hy
    refine ⟨b-y,?_,by omega⟩
    simp only [Finset.mem_Ico] at *; omega
  · intro y _; rfl

def past (R : ℕ) (i l h : ℤ) (hh : h ≤ 0) : Past where
  f σ := cut R i l h (σ ∘ Equiv.prodComm ℤ ℤ)
  loc := (cut_local R i l h).relabel (Equiv.prodComm ℤ ℤ)
  dep σ τ he := by
    rw [cut_eval, cut_eval]
    congr 1
    refine Finset.prod_congr rfl fun y hy => ?_
    have hle : y ≤ 0 := (Finset.mem_Ico.mp hy).2.le.trans hh
    simp only [coord, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      he (y,i) hle, he (y,i+1) hle]

lemma swap_J (β : ℝ) (x y : Site) :
    J β ((Equiv.prodComm ℤ ℤ) x) ((Equiv.prodComm ℤ ℤ) y) = J β x y := by
  simp [J,add_comm]

lemma pair_past {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h j k m : ℤ) (hh : h ≤ 0) (hm : m ≤ 0) (n : ℕ) :
    pair β u (past R i l h hh) (past R j k m hm) n =
    E β u (fun σ => cut R i l h σ *
      cut R j ((n:ℤ)+2-m) ((n:ℤ)+2-k) σ) := by
  let F := cut R i l h
  let G := cut R j ((n:ℤ)+2-m) ((n:ℤ)+2-k)
  have he := state_symm (ferro hβ) (fun _ => hu) .plus (Equiv.prodComm ℤ ℤ)
    (swap_J β) (fun _ => rfl) ((cut_local R i l h).prod (cut_local R j ((n:ℤ)+2-m) ((n:ℤ)+2-k)))
  refine Eq.trans ?_ he
  unfold pair E
  apply congrArg
  funext σ
  dsimp only [past]
  rw [show (n:ℤ)+2 = ((n+1 : ℕ) : ℤ)+1 by omega,
      ← cut_mirror R j k m ((n+1 : ℕ) : ℤ) (σ ∘ Equiv.prodComm ℤ ℤ)]
  rfl

lemma shift_E {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h d b : ℤ) :
    E β u (cut R (i+d) (l+b) (h+b)) = E β u (cut R i l h) := by
  rw [show cut R (i+d) (l+b) (h+b) = _ from funext (cut_shift R i l h d b)]
  exact state_translate (ferro hβ) hu .plus (J_translate β) (d,b) (cut_local _ _ _ _)

lemma shift_pair {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h j k m b : ℤ) :
    E β u (fun σ => cut R i (l+b) (h+b) σ * cut R j (k+b) (m+b) σ) =
    E β u (fun σ => cut R i l h σ * cut R j k m σ) := by
  have he := state_translate (ferro hβ) hu .plus (J_translate β) (0,b)
    ((cut_local R i l h).prod (cut_local R j k m))
  refine Eq.trans ?_ he
  unfold E
  apply congrArg
  funext σ
  simpa only [add_zero] using congrArg₂ (· * ·) (cut_shift R i l h 0 b σ) (cut_shift R j k m 0 b σ)

lemma past_mean {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h : ℤ) (hh : h ≤ 0) :
    E β u (past R i l h hh).f = E β u (cut R i l h) := by
  dsimp only [past, E]
  exact state_symm (F := cut R i l h) (ferro hβ) (fun _ => hu) .plus (Equiv.prodComm ℤ ℤ)
    (swap_J β) (fun _ => rfl) (cut_local R i l h)

lemma mirror_mean {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h b : ℤ) :
    E β u (cut R i (b+1-h) (b+1-l)) = E β u (cut R i l h) := by
  let e : Equiv.Perm Site :=
    ⟨fun x => (x.1,b-x.2), fun x => (x.1,b-x.2), by intro x; simp, by intro x; simp⟩
  have hj (x y : Site) : J β (e x) (e y) = J β x y := by
    simp only [e,Equiv.coe_fn_mk,J,sub_sub_sub_cancel_left,abs_sub_comm y.2 x.2]
  refine Eq.trans ?_ (state_symm (ferro hβ) (fun _ => hu) .plus e hj
    (fun _ => rfl) (cut_local R i l h))
  unfold E
  exact congrArg _ (funext fun σ => (cut_mirror R i l h b σ).symm)

lemma pair_cov {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h j k m : ℤ) (hh : h ≤ 0) (hm : m ≤ 0) (n : ℕ) :
    cov (E β u) (past R i l h hh).f (fun σ => (past R j k m hm).f (σ ∘ rowRef (n+1))) =
      cov (E β u) (cut R i l h) (cut R j ((n:ℤ)+2-m) ((n:ℤ)+2-k)) := by
  rw [← center_cov hβ hu, pair_center hβ hu, pair_past hβ hu,
    past_mean hβ hu, past_mean hβ hu]
  unfold cov
  rw [show (n:ℤ)+2 = ((n:ℤ)+1)+1 by omega, mirror_mean hβ hu]

lemma shift_cov {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (R : ℕ) (i l h j k m b : ℤ) :
    cov (E β u) (cut R i (l+b) (h+b)) (cut R j (k+b) (m+b)) =
    cov (E β u) (cut R i l h) (cut R j k m) := by
  have h1 := shift_E hβ hu R i l h 0 b
  have h2 := shift_E hβ hu R j k m 0 b
  rw [add_zero] at h1 h2
  rw [cov,cov,shift_pair hβ hu,h1,h2]

def MirrorBound (R : ℕ) (v B : ℝ) : Prop :=
  ∀ i l h : ℤ, (R : ℤ) ≤ h-l → h ≤ -(R : ℤ) →
    E (betaScale R) (fieldScale R v) (fun σ => cut R i l h σ * cut R i (2-h) (2-l) σ) ≤ B

lemma separated {R : ℕ} {v B c : ℝ} (hR : 1 ≤ R) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hspin : SpinBound (betaScale R) (fieldScale R v) (Real.exp (c / (R : ℝ))))
    (hmir : MirrorBound R v B) (i l h j k m : ℤ)
    (h1 : (R : ℤ) ≤ h-l) (h2 : (R : ℤ) ≤ m-k) (hgap : 2 * (R : ℤ) + 2 ≤ k-h) :
    |cov (E (betaScale R) (fieldScale R v)) (cut R i l h) (cut R j k m)| ≤
     B * Real.exp (-c * ((k:ℝ) - h - 2 * R - 2) / R) := by
  let b : ℤ := -h - R
  let n : ℕ := (k-h-2*R-2).toNat
  have hn : (n : ℤ) = k-h-2*R-2 := Int.toNat_of_nonneg (by omega)
  let k' : ℤ := n+2-(m+b)
  let m' : ℤ := n+2-(k+b)
  have he : h+b ≤ -(R:ℤ) := by dsimp [b]; omega
  have hf : m' ≤ -(R:ℤ) := by unfold m' b; omega
  have hβ := betaScale_nonneg R
  have hu := fieldScale_nonneg R hv
  have hmir' (t x y : ℤ) (hw : (R:ℤ) ≤ y-x) (hy : y ≤ -(R:ℤ)) :
      pair (betaScale R) (fieldScale R v)
        (past R t x y (by omega)) (past R t x y (by omega)) 0 ≤ B := by
    rw [pair_past hβ hu]
    simpa using hmir t x y hw hy
  have hp := pair_decay hβ hu (Real.exp_pos _) hspin
    (past R i (l+b) (h+b) (by omega)) (past R j k' m' (by omega)) n hB
    (hmir' _ _ _ (by omega) he) (hmir' _ _ _ (by unfold m' k'; omega) hf)
  rw [pair_cov hβ hu, show (n:ℤ)+2-m' = k+b by unfold m'; omega,
    show (n:ℤ)+2-k' = m+b by unfold k'; omega, shift_cov hβ hu,
    ← Real.exp_natCast_mul] at hp
  have hr : (n : ℝ) = (k:ℝ)-h-2*R-2 := by exact_mod_cast hn
  rw [hr] at hp
  rw [show -c * ((k:ℝ) - h - 2 * R - 2) / R =
      -(((k:ℝ) - h - 2 * R - 2) * (c / (R:ℝ))) by ring, Real.exp_neg,
      ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hp

lemma scale_mean {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (c : ℝ) {F : Spins → ℝ} (hf : Local F) :
    E β u (fun σ => c * F σ) = c * E β u F := by
  simpa using affine hβ hu hf c 0

lemma mean_prod {R : ℕ} (hR : 1 ≤ R) {v : ℝ} (hv : 0 ≤ v)
    (i l h j k m : ℤ) (hd : Disjoint (edges i l h) (edges j k m)) :
    E (betaScale R) (fieldScale R v) (fun σ => cut R i l h σ * cut R j k m σ) =
    (R : ℝ)^(1/2 : ℝ) * E (betaScale R) (fieldScale R v)
      (disorderObs R (edges i l h ∪ edges j k m)) := by
  rw [← scale_mean (betaScale_nonneg R) (fieldScale_nonneg R hv) _ (local_disorderObs _ _)]
  apply congrArg
  funext σ
  have hp : 0 < (R : ℝ) := by exact_mod_cast hR
  unfold cut disorderObs
  rw [Finset.prod_union hd, mul_mul_mul_comm, ← Real.rpow_add hp]
  norm_num

lemma mean_cut {R : ℕ} {v : ℝ} (hv : 0 ≤ v) (r : ℝ) (j b : ℤ) :
    E (betaScale R) (fieldScale R v) (cut R j (b + cutLo R r) (b + cutHi R r)) =
    dSingle R v r := by
  have hβ := betaScale_nonneg R
  have hu := fieldScale_nonneg R hv
  have eq := shift_E hβ hu R (-1) (cutLo R r) (cutHi R r) (j+1) b
  rw [show (-1:ℤ) + (j+1) = j by ring, add_comm (cutLo R r) b, add_comm (cutHi R r) b] at eq
  rw [eq]
  unfold cut
  rw [scale_mean hβ hu _ (local_disorderObs _ _)]
  rfl

lemma as_cov {R : ℕ} (hR : 1 ≤ R) {v : ℝ} (hv : 0 ≤ v) (T r s a : ℝ) :
    let b := ⌊a * (R : ℝ)⌋
    qTrapezoid R v T r s a - dSingle R v r * dSingle R v s =
      cov (E (betaScale R) (fieldScale R v))
        (cut R (-1) (cutLo R r) (cutHi R r))
        (cut R (trapSteps R T) (b + cutLo R s) (b + cutHi R s)) := by
  intro b
  have hd : Disjoint (edges (-1) (cutLo R r) (cutHi R r))
      (edges (trapSteps R T) (b + cutLo R s) (b + cutHi R s)) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y,_,heq⟩ := Finset.mem_map.mp hf
    have h := congrArg (fun e : Site × Site => e.1.1) heq
    change (trapSteps R T : ℤ) = -1 at h
    omega
  have h1 := mean_cut (R := R) hv r (-1) 0
  rw [zero_add,zero_add] at h1
  rw [cov,h1,mean_cut hv,mean_prod hR hv _ _ _ _ _ _ hd]
  rfl

lemma columns_bound {R : ℕ} (hR : 1 ≤ R) {v B c : ℝ} (hv : 0 ≤ v) (hB : 0 ≤ B) (hc : 0 < c)
    (hspin : SpinBound (betaScale R) (fieldScale R v) (Real.exp (c / (R : ℝ))))
    (hmir : MirrorBound R v B) (T r s a : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ha : 12 * (r+s) ≤ |a|) :
    |qTrapezoid R v T r s a - dSingle R v r * dSingle R v s| ≤
      B * Real.exp (-c * |a| / 2) := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let l := cutLo R r
  let h := cutHi R r
  let b := ⌊a * (R : ℝ)⌋
  let k := b + cutLo R s
  let m := b + cutHi R s
  have hwidth (x : ℝ) (hx : 1 ≤ x) : (R : ℤ) ≤ cutHi R x - cutLo R x := by
    unfold cutHi
    rw [add_sub_cancel_left, Int.le_floor]
    push_cast
    exact le_mul_of_one_le_left hRp.le hx
  have hw1 : (R : ℤ) ≤ h-l := hwidth r hr
  have hw2 : (R : ℤ) ≤ m-k := by
    unfold m k; rw [add_sub_add_left_eq_sub]; exact hwidth s hs
  have hl (x : ℝ) : -x/2 * R ≤ (cutLo R x : ℝ) := Int.le_ceil _
  have hh (x : ℝ) : (cutHi R x : ℝ) ≤ x/2 * R + 1 := by
    unfold cutHi
    rw [Int.cast_add]
    unfold cutLo
    linarith [Int.ceil_lt_add_one (-x / 2 * R), Int.floor_le (x * R)]
  have hest (i l h j k m : ℤ) (h1 : (R : ℤ) ≤ h-l) (h2 : (R : ℤ) ≤ m-k)
      (hsep : |a| / 2 * R ≤ (k:ℝ)-h-2*R-2) :
      |cov (E (betaScale R) (fieldScale R v)) (cut R i l h) (cut R j k m)| ≤
        B * Real.exp (-c * |a| / 2) := by
    have hgap : 2 * (R : ℤ) + 2 ≤ k-h := by
      have : 2 * (R : ℝ) + 2 ≤ (k:ℝ)-h := by linarith [show 0 ≤ |a| / 2 * R by positivity]
      exact_mod_cast this
    refine (separated hR hv hB hspin hmir _ _ _ _ _ _ h1 h2 hgap).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    rw [div_le_iff₀ hRp]
    nlinarith [mul_le_mul_of_nonneg_left hsep hc.le]
  rw [as_cov hR hv]
  have hsum := mul_le_mul_of_nonneg_right ha hRp.le
  have ht : 2 * (R:ℝ) ≤ (r + s) * R := by nlinarith
  rcases le_total 0 a with hpos | hneg
  · apply hest _ l h _ k m hw1 hw2
    unfold h k b
    rw [Int.cast_add]
    rw [abs_of_nonneg hpos] at hsum ⊢
    linarith [hl s, hh r, Int.lt_floor_add_one (a * R)]
  · rw [show ∀ F G, cov (E (betaScale R) (fieldScale R v)) F G =
        cov (E (betaScale R) (fieldScale R v)) G F from fun F G => by
          unfold cov; simp only [mul_comm]]
    apply hest _ k m _ l h hw2 hw1
    unfold l m b
    rw [Int.cast_add]
    rw [abs_of_nonpos hneg] at hsum ⊢
    linarith [hl r, hh s, Int.floor_le (a * R)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma horizontal_sample (a : ℕ → ℕ → ℤ → ℝ) {R : ℕ} (hR : 1 ≤ R)
    {n : ℤ} (hn : (R:ℤ) ≤ n) :
    let y := (n:ℝ) / R
    dualSample a R 0 y (-y/2) 0 = a R 0 n := by
  intro y
  have hy : 0 < y := div_pos (by exact_mod_cast (show (0:ℤ) < n by omega)) (by positivity)
  have he : ⌊y * R⌋ = n := by
    unfold y
    rw [div_mul_cancel₀ _ (by positivity : (R:ℝ) ≠ 0), Int.floor_intCast]
  unfold dualSample cutEnd
  rw [show -y / 2 + y - 0 = y/2 by ring, ite_eq_right (by linarith : ¬ y/2 < 0),
    ite_eq_left (by linarith : -y/2 < 0), show 2 * (y/2) = y by ring,
    show -2 * (-y/2) = y by ring]
  simp [cutHi,he]

lemma horizontal_uniform (inp : PublishedTrialInputs H) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ∀ n : ℤ, (R:ℤ) ≤ n →
      inp.dualPair R 0 n ∈ Set.Icc 0 A := by
  obtain ⟨A,c,hA,hc,h⟩ := aLat_decay_thm inp
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with R hb hR n hn
  let y := (n:ℝ) / R
  have hy : 1 ≤ y := (one_le_div (by positivity : 0 < (R : ℝ))).mpr (by exact_mod_cast hn)
  have he : Real.sqrt (0^2 + y^2) = y := by simp [Real.sqrt_sq (show 0 ≤ y by linarith)]
  have hd := hb 0 y (-y/2) 0 (by rw [he]; linarith)
  rw [he] at hd
  rw [← horizontal_sample inp.dualPair hR hn]
  exact ⟨hd.1,hd.2.trans (mul_le_of_le_one_right hA.le
    (Real.exp_le_one_iff.mpr (by nlinarith)))⟩

lemma mirror_uniform (inp : PublishedTrialInputs H) (h4 : RowFour inp.dualPair) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ v : ℝ, 0 ≤ v → MirrorBound R v B := by
  obtain ⟨A,hA,ha⟩ := horizontal_uniform inp
  refine ⟨3 * A^2,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with R hb hR v hv i l h hw hh
  let k := 2-h
  let m := 2-l
  have hd : Disjoint (edges i l h) (edges i k m) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y,hy,heq⟩ := Finset.mem_map.mp hf
    have hxy : y = x := (Prod.mk.inj (Prod.mk.inj heq).1).2
    simp only [Finset.mem_Ico] at hx hy
    dsimp [k,m] at *
    omega
  have hi := state_disorderObs_le_zero R hv _ ((edges_good i l h).union (edges_good i k m))
  rw [mean_prod hR hv i l h i k m hd]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (R : ℝ) ^ (1/2 : ℝ))).trans ?_
  have hsep : (R:ℤ) ≤ k-h := by unfold k; omega
  have hw' : (R:ℤ) ≤ m-k := by unfold m k; omega
  apply (h4 R hR i l h k m (by omega) (by omega) (by omega)).trans
  have hp (x y : ℤ) (hx : (R:ℤ) ≤ x) (hy : (R:ℤ) ≤ y) :
      inp.dualPair R 0 x * inp.dualPair R 0 y ≤ A^2 :=
    (mul_le_mul (hb x hx).2 (hb y hy).2 (hb y hy).1 hA.le).trans_eq (sq A).symm
  linarith only [hp (h-l) (m-k) hw hw', hp (k-l) (m-h) (by omega) (by omega),
    hp (m-l) (k-h) (by omega) hsep]

theorem column_decay (inp : PublishedTrialInputs H) (h4 : RowFour inp.dualPair) :
    ∃ ν B : ℝ, 0 < ν ∧ 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ v T r s a : ℝ,
      0 ≤ v → 1 ≤ r → 1 ≤ s → 12 * (r+s) ≤ |a| →
      |qTrapezoid R v T r s a - dSingle R v r * dSingle R v s| ≤
        B * Real.exp (-ν * |a| / 2) := by
  obtain ⟨B,hB,hm⟩ := mirror_uniform inp h4
  obtain ⟨C,c,hC,hc,hlat,_,_⟩ := (prop_2_1 inp.toPublishedZeroFieldInputs).2.2
  refine ⟨c/4,B,by positivity,hB,?_⟩
  filter_upwards [hm,eventually_ge_atTop (1 : ℕ)] with R hmir hR v T r s a hv hr hs ha
  exact columns_bound hR hv hB.le (by positivity : 0 < c / 4)
    (spin_bound hR hv hC hc (fun z => hlat R z hR))
    (hmir v hv) T r s a hr hs ha

end Columns
end IsingWeakFieldParticles
