-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Mirror
public import FoundationA.Perturbation
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField

/-! # Uniform reflected norms for spin insertions and disorder chains -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

open Endpoints

def spinX (R : ℕ) (x : Site) (σ : Spins) := (R:ℝ)^(1/8:ℝ)*coord x σ
def pathD (R m : ℕ) (γ : Bonds) (σ : Spins) := (R:ℝ)^((m:ℝ)/8)*disorderObs R γ σ

lemma localX (R : ℕ) (x : Site) : Local (spinX R x) := (local_const _).prod (coord_local x)
lemma localD (R m : ℕ) (γ : Bonds) : Local (pathD R m γ) :=
  (local_const _).prod (local_disorderObs R γ)

lemma behindX {R : ℕ} {x : Site} {f : Frame} (hx : (f.e x).1 ≤ -margin R) :
    Behind f 0 (spinX R x) := by
  intro σ τ h
  simp [spinX,coord,h x (by unfold margin at hx; omega)]

lemma behindD {R m : ℕ} {γ : Bonds} {f : Frame} (h : Deep R f γ) :
    Behind f 0 (pathD R m γ) := by
  intro σ τ he
  unfold pathD disorderObs
  congr 1
  apply Finset.prod_congr rfl
  intro e hz
  have hh := h _ hz
  unfold margin at hh
  simp [coord,he _ (by omega : (f.e e.1).1 ≤ 0),he _ (by omega : (f.e e.2).1 ≤ 0)]

def RefSpin (R : ℕ) (v M : ℝ) : Prop :=
  ∀ z : Site, z.1 ≤ -margin R →
    (R:ℝ)^(1/4:ℝ) * (covLat R v z (rowRef 1 z) + mLat R v ^ 2) ≤ M

lemma spin_dist {R : ℕ} (hR : 24 ≤ R) (z : Site) (hz : z.1 ≤ -margin R) :
    (R:ℤ) ≤ 2*((rowRef 1 z).1 - z.1) ∧ z ≠ rowRef 1 z := by
  unfold margin at hz
  change (R:ℤ) ≤ 2*((1:ℤ)-z.1-z.1) ∧ _
  refine ⟨by omega,?_⟩
  intro h
  have h1 : z.1 = 1-z.1 := congrArg Prod.fst h
  omega

lemma spin_pair {R : ℕ} (hr : 24 ≤ R) {v C c M : ℝ} (hv : 0 ≤ v) (hC : 0 < C)
    (hc : 0 < c) (hm : (R:ℝ)^(1/8:ℝ)*mLat R v ≤ M)
    (hdec : ∀ z : Site, z ≠ (0,0) →
      (R : ℝ) ^ (1 / 4 : ℝ) * cov0Lat R z ≤
        C * ((R : ℝ) / siteNorm z) ^ (1 / 4 : ℝ) * Real.exp (-c * siteNorm z / R)) :
    RefSpin R v (C*2^(1/4:ℝ) + M^2) := by
  intro x hx
  let z := rowRef 1 x - x
  have hp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hz : (R:ℝ) ≤ 2*z.1 := by
    exact_mod_cast (show (R:ℤ) ≤ 2*z.1 from (spin_dist hr x hx).1)
  have hz0 : z ≠ (0,0) := by
    intro h
    simp [h] at hz
    linarith
  have hlen : (z.1 : ℝ) ≤ siteNorm z := by
    calc (z.1 : ℝ) ≤ |(z.1 : ℝ)| := le_abs_self _
      _ = Real.sqrt ((z.1 : ℝ)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hpos : 0 < siteNorm z := by linarith
  have hco : covLat R v x (rowRef 1 x) ≤ cov0Lat R z := by
    apply (ghs_cov_antitone_thm R x _ hv).trans
    rw [covLat_trans R le_rfl x]
    exact le_rfl
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ (R:ℝ)^(1/4:ℝ))).trans
      ((hdec z hz0).trans ?_)
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
        hp.le))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ hpos).mpr (by linarith)) (by norm_num)) hC.le
  · have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (mLat_nonneg R hv)) hm 2
    rw [mul_pow,← Real.rpow_natCast ((R:ℝ)^(1/8:ℝ)) 2,← Real.rpow_mul hp.le] at h
    norm_num at h
    exact h

lemma scale_law {R : ℕ} {v : ℝ} (hv : 0 ≤ v) {F : Spins → ℝ} (hf : Local F) (a : ℝ) :
    law R v (fun σ => a * F σ) = a * law R v F := by
  simpa [law] using affine (betaScale_nonneg R) (fieldScale_nonneg R hv) hf a 0

lemma scale_sq {R : ℕ} (hr : 1 ≤ R) (m : ℝ) :
    (R:ℝ)^(m/8) * (R:ℝ)^(m/8) = (R:ℝ)^(m/4) := by
  rw [← Real.rpow_add (by exact_mod_cast hr : (0:ℝ) < R)]
  ring_nf

def cap (C : ℝ) (m : ℕ) :=
  (Fintype.card (Equiv.Perm (Fin m × Bool)):ℝ) * C^m

structure Control (R : ℕ) (v B ν : ℝ) : Prop where
  size : 24 ≤ R
  pos : 0 ≤ v
  cost : 1 ≤ B
  rate : 0 < ν
  decay : SpinBound (betaScale R) (fieldScale R v) (Real.exp (ν/R))
  pair : RefSpin R v B
  wick : ∀ m, m = 2 ∨ m = 4 → ∀ f : Frame, Grid f →
    ∀ γ, WellOrientedBonds γ → Deep R f γ → Marked R m γ →
    ∃ δ : Bonds, WellOrientedBonds δ ∧
    (∀ σ, disorderObs R δ σ = disorderObs R γ (σ ∘ f.e) * disorderObs R γ ((σ ∘ rowRef 1) ∘ f.e)) ∧
    (R:ℝ)^((m:ℝ)/4) * law R v (disorderObs R δ) ≤ B

theorem control {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (inp : PublishedTrialInputs H) :
    ∃ B ν : ℝ, 1 ≤ B ∧ 0 < ν ∧ ∀ᶠ R : ℕ in atTop, ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      Control R v B ν := by
  obtain ⟨C,c,hC,hc,hcov,_⟩ := (prop_2_1 inp.toPublishedZeroFieldInputs).2.2
  obtain ⟨A,a,hA,ha,hdec⟩ := aLat_decay_thm inp
  let M := inp.Mu 1 + 1
  let K := C*2^(1/4:ℝ) + M^2
  let B := max (max 1 K) (max (cap A 2) (cap A 4))
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hmag : ∀ᶠ R : ℕ in atTop, (R:ℝ)^(1/8:ℝ)*mLat R 1 ≤ M :=
    (inp.mag_scaling_limit 1 one_pos).eventually (Iic_mem_nhds (by unfold M; linarith))
  refine ⟨B,c/4,hB,by positivity,?_⟩
  filter_upwards [hdec,hmag,eventually_ge_atTop (24:ℕ)] with R hd hm hR v hv hv'
  have hr : 1 ≤ R := by omega
  have hlat (z : Site) := hcov R z hr
  refine ⟨hR,hv,hB,by positivity,spin_bound hr hv hC hc hlat,?_,?_⟩
  · have hmono : mLat R v ≤ mLat R 1 := state_coord_mono (ferro (betaScale_nonneg R))
      (fun _ => fieldScale_nonneg R hv)
      (fun _ => div_le_div_of_nonneg_right hv' (by positivity)) .plus (0,0)
    have hm' := (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ (R:ℝ)^(1/8:ℝ))).trans hm
    intro z hz
    exact (spin_pair hR hv hC hc hm' hlat z hz).trans
      (show K ≤ B from (le_max_right _ _).trans (le_max_left _ _))
  · intro m hm f hf γ hg h hp
    obtain ⟨δ,hδ,he,p,hp',hs⟩ := doubled hR hf hg h hp
    refine ⟨δ,hδ,he,?_⟩
    refine (mul_le_mul_of_nonneg_left (state_disorderObs_le_zero R hv δ hδ)
      (by positivity : 0 ≤ (R:ℝ)^((m:ℝ)/4))).trans ?_
    refine (wick_bd inp.dual_wick hr hδ p hp' hs (two_bd hR hA ha hd)).trans ?_
    change cap A m ≤ B
    rcases hm with rfl|rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

variable {R m : ℕ} {v B ν : ℝ} {f : Frame} {γ : Bonds}

lemma Control.big (h : Control R v B ν) : 1 ≤ B^2 := one_le_pow₀ h.cost
lemma Control.hr (h : Control R v B ν) : 1 ≤ R := le_trans (by decide : 1 ≤ 24) h.size
lemma Control.nn (h : Control R v B ν) : 0 ≤ B := zero_le_one.trans h.cost

lemma Control.mirrorD (h : Control R v B ν) (hm : m = 2 ∨ m = 4)
    (hf : Grid f) (hg : WellOrientedBonds γ) (hd : Deep R f γ) (hp : Marked R m γ) :
    mirror (betaScale R) (fieldScale R v) f (pathD R m γ) ≤ B^2 := by
  obtain ⟨δ,hδ,he,hbd⟩ := h.wick m hm f hf γ hg hd hp
  have eq : ∀ σ, pathD R m γ (σ ∘ f.e) * pathD R m γ ((σ ∘ rowRef 1) ∘ f.e) =
      (R:ℝ)^((m:ℝ)/4)*disorderObs R δ σ := by
    intro σ
    rw [pathD,pathD,he,mul_mul_mul_comm,scale_sq h.hr]
  unfold mirror
  simp_rw [eq]
  exact (scale_law h.pos (local_disorderObs R δ) _).trans_le
    (hbd.trans (by nlinarith [h.cost]))

lemma Control.mirrorX (h : Control R v B ν) (x : Site) (hx : (f.e x).1 ≤ -margin R) :
    mirror (betaScale R) (fieldScale R v) f (spinX R x) ≤ B^2 := by
  let z := f.e x
  have he : ∀ σ, spinX R x (σ ∘ f.e) * spinX R x ((σ ∘ rowRef 1) ∘ f.e) =
      (R:ℝ)^(1/4:ℝ) * (coord z σ * coord (rowRef 1 z) σ) := by
    intro σ
    rw [spinX,spinX,mul_mul_mul_comm,scale_sq h.hr]
    rfl
  unfold mirror
  simp_rw [he]
  refine (scale_law h.pos ((coord_local z).prod (coord_local (rowRef 1 z))) _).trans_le ?_
  have hb := h.pair z hx
  rw [covLat_eq_twoPt_sub_sq R h.pos,sub_add_cancel] at hb
  exact hb.trans (by nlinarith [h.cost])

lemma Control.mirrorDX (h : Control R v B ν) (hm : m = 2 ∨ m = 4)
    (hf : Grid f) (hg : WellOrientedBonds γ) (hd : Deep R f γ) (hp : Marked R m γ)
    (x : Site) (hx : (f.e x).1 ≤ -margin R) :
    mirror (betaScale R) (fieldScale R v) f (fun σ => pathD R m γ σ * spinX R x σ) ≤ B^2 := by
  obtain ⟨δ,hδ,he,hbd⟩ := h.wick m hm f hf γ hg hd hp
  let z := f.e x
  let y := rowRef 1 z
  let F := fun σ => disorderObs R δ σ * (coord z σ * coord y σ)
  let c := (R:ℝ)^((m:ℝ)/4)
  let d := (R:ℝ)^(1/4:ℝ)
  have eq : ∀ σ,
      (pathD R m γ (σ ∘ f.e) * spinX R x (σ ∘ f.e)) *
      (pathD R m γ ((σ ∘ rowRef 1) ∘ f.e) * spinX R x ((σ ∘ rowRef 1) ∘ f.e)) =
      c*d*F σ := by
    intro σ
    unfold F c d
    rw [← scale_sq h.hr,← scale_sq h.hr,he]
    simp only [pathD,spinX,coord,z,y,Function.comp_apply]
    ring
  unfold mirror
  simp_rw [eq]
  refine (scale_law h.pos ((local_disorderObs R δ).prod
    ((coord_local z).prod (coord_local y))) _).trans_le ?_
  have hc : 0 ≤ c := by unfold c; positivity
  have hd' : 0 ≤ d := by unfold d; positivity
  have hδ' : 0 ≤ law R v (disorderObs R δ) := (state_disorderObs_pos R h.pos _ hδ).le
  have hprod := ginibre_prod (R := R) h.pos hδ z y (spin_dist h.size z hx).2
  calc
    _ ≤ c*d*((covLat R v z y + mLat R v ^ 2)*law R v (disorderObs R δ)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hprod) (mul_nonneg hc hd')
    _ = d*(covLat R v z y + mLat R v ^ 2)*(c*law R v (disorderObs R δ)) := by ring
    _ ≤ B*B := mul_le_mul (h.pair z hx) hbd (mul_nonneg hc hδ') h.nn
    _ = B^2 := (sq B).symm

end IsingWeakFieldParticles.Reflection
