-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Defs
public import FoundationA.Exponential

@[expose] public section

open Filter Topology

noncomputable section

namespace LatticeGibbs
namespace Tilt

def tilted {Ω : Type*} (E : (Ω → ℝ) → ℝ) (B : Ω → ℝ) (t : ℝ)
    (F : Ω → ℝ) : ℝ :=
  E (fun σ => F σ * Real.exp (t * B σ)) / E (fun σ => Real.exp (t * B σ))

private theorem deriv_tilted {Ω : Type*} {E : (Ω → ℝ) → ℝ}
    {B F : Ω → ℝ} {t : ℝ}
    (hN : HasDerivAt (fun u : ℝ => E (fun σ => F σ * Real.exp (u * B σ)))
      (E (fun σ => F σ * B σ * Real.exp (t * B σ))) t)
    (hD : HasDerivAt (fun u : ℝ => E (fun σ => Real.exp (u * B σ)))
      (E (fun σ => B σ * Real.exp (t * B σ))) t)
    (hp : 0 < E (fun σ => Real.exp (t * B σ))) :
    HasDerivAt (fun u => tilted E B u F) (cov (tilted E B t) F B) t := by
  refine (hN.div hD hp.ne').congr_deriv ?_
  simp only [cov, tilted]
  generalize E (fun σ => F σ * B σ * Real.exp (t * B σ)) = a
  generalize E (fun σ => F σ * Real.exp (t * B σ)) = b
  generalize E (fun σ => B σ * Real.exp (t * B σ)) = c
  generalize E (fun σ => Real.exp (t * B σ)) = z at hp ⊢
  field_simp

theorem hasDerivAt_cov {Ω : Type*} {P : ℝ → (Ω → ℝ) → ℝ}
    {F G B : Ω → ℝ} {t : ℝ}
    (hF : HasDerivAt (fun u => P u F) (cov (P t) F B) t)
    (hG : HasDerivAt (fun u => P u G) (cov (P t) G B) t)
    (hFG : HasDerivAt (fun u => P u (fun σ => F σ * G σ))
      (cov (P t) (fun σ => F σ * G σ) B) t) :
    HasDerivAt (fun u => cov (P u) F G) (third (P t) F G B) t := by
  refine (hFG.sub (hF.mul hG)).congr_deriv ?_
  simp only [cov, third]
  ring

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {J K : V → V → ℝ} {g k : V → ℝ}
variable {B : (V → Bool) → ℝ} {t : ℝ}

theorem partitionFn_change
    (hΔ : ∀ σ, interaction K k σ = interaction J g σ + t * B σ) :
    partitionFn K k = ∑ σ, weight J g σ * Real.exp (t * B σ) := by
  unfold partitionFn
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [weight, hΔ, Real.exp_add, weight]

theorem gibbsMean_change
    (hΔ : ∀ σ, interaction K k σ = interaction J g σ + t * B σ)
    (F : (V → Bool) → ℝ) :
    gibbsMean K k F = tilted (gibbsMean J g) B t F := by
  have hw (σ : V → Bool) :
      weight K k σ = weight J g σ * Real.exp (t * B σ) := by
    rw [weight, hΔ, Real.exp_add, weight]
  unfold tilted gibbsMean
  rw [div_div_div_cancel_right₀ (partitionFn_pos J g).ne', partitionFn_change hΔ]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [hw]; ring

theorem gibbsMean_mgf_pos (J : V → V → ℝ) (g : V → ℝ)
    (B : (V → Bool) → ℝ) (t : ℝ) :
    0 < gibbsMean J g (fun σ => Real.exp (t * B σ)) :=
  div_pos (Finset.sum_pos (fun σ _ =>
    mul_pos (weight_pos _ _ σ) (Real.exp_pos _)) Finset.univ_nonempty)
    (partitionFn_pos _ _)

theorem hasDerivAt_gibbsMean_weighted (J : V → V → ℝ) (g : V → ℝ)
    (B F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => gibbsMean J g (fun σ => F σ * Real.exp (u * B σ)))
      (gibbsMean J g (fun σ => F σ * B σ * Real.exp (t * B σ))) t := by
  unfold gibbsMean
  refine HasDerivAt.div_const (HasDerivAt.fun_sum fun σ _ => ?_) _
  have he : HasDerivAt (fun u : ℝ => Real.exp (u * B σ))
      (Real.exp (t * B σ) * (1 * B σ)) t :=
    ((hasDerivAt_id t).mul_const (B σ)).exp
  refine ((he.const_mul (F σ)).const_mul (weight J g σ)).congr_deriv ?_
  ring

theorem hasDerivAt_gibbsMean_mgf (J : V → V → ℝ) (g : V → ℝ)
    (B : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => gibbsMean J g (fun σ => Real.exp (u * B σ)))
      (gibbsMean J g (fun σ => B σ * Real.exp (t * B σ))) t := by
  simpa only [one_mul] using
    hasDerivAt_gibbsMean_weighted J g B (fun _ => 1) t

theorem hasDerivAt_tilted_gibbsMean (J : V → V → ℝ) (g : V → ℝ)
    (B F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => tilted (gibbsMean J g) B u F)
      (cov (tilted (gibbsMean J g) B t) F B) t :=
  deriv_tilted (hasDerivAt_gibbsMean_weighted J g B F t)
    (hasDerivAt_gibbsMean_mgf J g B t) (gibbsMean_mgf_pos J g B t)

theorem hasDerivAt_log_mgf_gibbsMean (J : V → V → ℝ) (g : V → ℝ)
    (B : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (gibbsMean J g (fun σ => Real.exp (u * B σ))))
      (tilted (gibbsMean J g) B t B) t :=
  (hasDerivAt_gibbsMean_mgf J g B t).log (gibbsMean_mgf_pos J g B t).ne'

theorem hasDerivAt_gibbsMean_change
    {K : ℝ → V → V → ℝ} {k : ℝ → V → ℝ}
    (hΔ : ∀ u σ, interaction (K u) (k u) σ = interaction J g σ + u * B σ)
    (F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => gibbsMean (K u) (k u) F)
      (cov (gibbsMean (K t) (k t)) F B) t := by
  have he (u : ℝ) : gibbsMean (K u) (k u) = tilted (gibbsMean J g) B u :=
    funext (gibbsMean_change (hΔ u))
  simp_rw [he]
  exact hasDerivAt_tilted_gibbsMean J g B F t

end Finite

variable {S : Type*} [DecidableEq S]
variable {J J' : S → S → ℝ} {b : Boundary} {h h' : S → ℝ}
variable {F G B : (S → Bool) → ℝ}
variable {A Λ : Finset S} {x y : S} {t : ℝ}

abbrev Converges (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) : Prop :=
  ∀ F, Local F → Tendsto (fun Λ => boxMean J b h Λ F) atTop (𝓝 (state J b h F))

abbrev BoxChange (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (J' : S → S → ℝ) (h' : S → ℝ) (B : (S → Bool) → ℝ)
    (t : ℝ) (Λ : Finset S) : Prop :=
  ∀ σ : Λ → Bool,
    interaction (boxJ J' Λ) (boxField J' b h' Λ) σ =
      interaction (boxJ J Λ) (boxField J b h Λ) σ + t * B (extend Λ σ)

abbrev Change (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (J' : S → S → ℝ) (h' : S → ℝ) (B : (S → Bool) → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ Λ : Finset S in atTop, BoxChange J b h J' h' B t Λ

omit [DecidableEq S] in
theorem local_const (c : ℝ) : Local (fun _ : S → Bool => c) :=
  ⟨∅, fun _ _ _ => rfl⟩

omit [DecidableEq S] in
theorem local_coord (x : S) : Local (coord x) := by
  refine ⟨{x}, fun σ τ e => ?_⟩
  exact congrArg spin (e x (Finset.mem_singleton_self x))

omit [DecidableEq S] in
theorem local_map (hF : Local F) (f : ℝ → ℝ) :
    Local (fun σ => f (F σ)) := by
  obtain ⟨A, hA⟩ := hF
  exact ⟨A, fun σ τ e => congrArg f (hA σ τ e)⟩

theorem local_binary (hF : Local F) (hG : Local G) (f : ℝ → ℝ → ℝ) :
    Local (fun σ => f (F σ) (G σ)) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨C, hC⟩ := hG
  refine ⟨A ∪ C, fun σ τ e => ?_⟩
  dsimp only
  rw [hA σ τ (fun x hx => e x (Finset.mem_union_left _ hx)),
    hC σ τ (fun x hx => e x (Finset.mem_union_right _ hx))]

theorem local_mul (hF : Local F) (hG : Local G) :
    Local (fun σ => F σ * G σ) :=
  local_binary hF hG (· * ·)

omit [DecidableEq S] in
theorem local_exp (hB : Local B) (t : ℝ) :
    Local (fun σ => Real.exp (t * B σ)) :=
  local_map hB (fun r => Real.exp (t * r))

theorem local_sum_mul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (P : ι → (S → Bool) → ℝ) (hP : ∀ i, Local (P i)) :
    Local (fun σ => ∑ i ∈ s, a i * P i σ) := by
  unfold Local at hP
  choose C hC using hP
  refine ⟨s.biUnion C, fun σ τ e => ?_⟩
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hC i σ τ (fun x hx => e x (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩))]

private theorem restrict_eq {C : Finset S}
    (hC : ∀ σ τ : S → Bool, (∀ x ∈ C, σ x = τ x) → F σ = F τ)
    (σ : S → Bool) :
    F (extend C (fun u : C => σ u.1)) = F σ := by
  apply hC
  intro x hx
  simp [extend, hx]

theorem local_finite_range (hB : Local B) :
    ∃ D : Finset ℝ, ∀ σ, B σ ∈ D := by
  classical
  obtain ⟨C, hC⟩ := hB
  refine ⟨Finset.univ.image (fun τ : C → Bool => B (extend C τ)), ?_⟩
  intro σ
  exact Finset.mem_image.mpr
    ⟨(fun u : C => σ u.1), Finset.mem_univ _, restrict_eq hC σ⟩

theorem boxMean_sum_mul {ι : Type*} (J : S → S → ℝ) (b : Boundary)
    (h : S → ℝ) (Λ : Finset S) (s : Finset ι) (a : ι → ℝ)
    (P : ι → (S → Bool) → ℝ) :
    boxMean J b h Λ (fun σ => ∑ i ∈ s, a i * P i σ) =
      ∑ i ∈ s, a i * boxMean J b h Λ (P i) := by
  unfold boxMean
  rw [gibbsMean_sum (boxJ J Λ) (boxField J b h Λ) s
    (fun i σ => a i * P i (extend Λ σ))]
  exact Finset.sum_congr rfl fun i _ => gibbsMean_const_mul _ _ _ _

theorem state_sum_mul (hc : Converges J b h) {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (P : ι → (S → Bool) → ℝ)
    (hP : ∀ i, Local (P i)) :
    state J b h (fun σ => ∑ i ∈ s, a i * P i σ) =
      ∑ i ∈ s, a i * state J b h (P i) := by
  have ht (v : Finset ι) :
      Tendsto (fun Λ => ∑ i ∈ v, a i * boxMean J b h Λ (P i)) atTop
        (𝓝 (∑ i ∈ v, a i * state J b h (P i))) := by
    classical
    induction v using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i v hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hc _ (hP i)).const_mul (a i)).add ih
  refine tendsto_nhds_unique (hc _ (local_sum_mul s a P hP)) ?_
  exact (ht s).congr fun Λ => (boxMean_sum_mul J b h Λ s a P).symm

theorem state_pos (hc : Converges J b h) (hF : Local F)
    (hp : ∀ σ, 0 < F σ) : 0 < state J b h F := by
  have hlim := hc F hF
  obtain ⟨C, hC⟩ := hF
  obtain ⟨τ, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (C → Bool))
      (fun τ => F (extend C τ)) Finset.univ_nonempty
  have hbound (σ : S → Bool) : F (extend C τ) ≤ F σ :=
    (hmin (fun u : C => σ u.1) (Finset.mem_univ _)).trans_eq (restrict_eq hC σ)
  refine lt_of_lt_of_le (hp (extend C τ)) (ge_of_tendsto hlim ?_)
  refine Eventually.of_forall fun Λ => ?_
  rw [← gibbsMean_const (boxJ J Λ) (boxField J b h Λ) (F (extend C τ))]
  unfold boxMean
  exact gibbsMean_mono _ _ fun σ => hbound (extend Λ σ)

theorem boxMean_mgf_pos (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (Λ : Finset S) (B : (S → Bool) → ℝ) (t : ℝ) :
    0 < boxMean J b h Λ (fun σ => Real.exp (t * B σ)) :=
  gibbsMean_mgf_pos (boxJ J Λ) (boxField J b h Λ)
    (fun σ => B (extend Λ σ)) t

theorem state_mgf_pos (hc : Converges J b h) (hB : Local B) (t : ℝ) :
    0 < state J b h (fun σ => Real.exp (t * B σ)) :=
  state_pos hc (local_exp hB t) (fun _ => Real.exp_pos _)

theorem boxMean_change (hΔ : BoxChange J b h J' h' B t Λ)
    (F : (S → Bool) → ℝ) :
    boxMean J' b h' Λ F = tilted (boxMean J b h Λ) B t F :=
  gibbsMean_change (J := boxJ J Λ) (g := boxField J b h Λ)
    (K := boxJ J' Λ) (k := boxField J' b h' Λ)
    (B := fun σ => B (extend Λ σ)) (t := t) hΔ
    (fun σ => F (extend Λ σ))

theorem boxMean_change_mul (hΔ : BoxChange J b h J' h' B t Λ)
    (F : (S → Bool) → ℝ) :
    boxMean J' b h' Λ F * boxMean J b h Λ (fun σ => Real.exp (t * B σ)) =
      boxMean J b h Λ (fun σ => F σ * Real.exp (t * B σ)) := by
  rw [boxMean_change hΔ F, tilted,
    div_mul_cancel₀ _ (boxMean_mgf_pos J b h Λ B t).ne']

theorem tendsto_boxMean_change (hc : Converges J b h)
    (hΔ : Change J b h J' h' B t) (hB : Local B) (hF : Local F) :
    Tendsto (fun Λ => boxMean J' b h' Λ F) atTop
      (𝓝 (tilted (state J b h) B t F)) := by
  have he := local_exp hB t
  have ht := (hc _ (local_mul hF he)).div (hc _ he) (state_mgf_pos hc hB t).ne'
  refine ht.congr' ?_
  filter_upwards [hΔ] with Λ hΛ
  exact (boxMean_change hΛ F).symm

theorem state_change (hc : Converges J b h) (hc' : Converges J' b h')
    (hΔ : Change J b h J' h' B t) (hB : Local B) (hF : Local F) :
    state J' b h' F = tilted (state J b h) B t F :=
  tendsto_nhds_unique (hc' _ hF) (tendsto_boxMean_change hc hΔ hB hF)

theorem state_change_mul (hc : Converges J b h) (hc' : Converges J' b h')
    (hΔ : Change J b h J' h' B t) (hB : Local B) (hF : Local F) :
    state J' b h' F * state J b h (fun σ => Real.exp (t * B σ)) =
      state J b h (fun σ => F σ * Real.exp (t * B σ)) := by
  rw [state_change hc hc' hΔ hB hF, tilted,
    div_mul_cancel₀ _ (state_mgf_pos hc hB t).ne']

theorem hasDerivAt_state_weighted (hc : Converges J b h)
    (hB : Local B) (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u : ℝ => state J b h (fun σ => F σ * Real.exp (u * B σ)))
      (state J b h (fun σ => F σ * B σ * Real.exp (t * B σ))) t := by
  classical
  obtain ⟨D, hD⟩ := local_finite_range hB
  let P : ℝ → (S → Bool) → ℝ := fun r σ => if B σ = r then F σ else 0
  have hP (r : ℝ) : Local (P r) :=
    local_binary hB hF (fun v w => if v = r then w else 0)
  have hrep (f : ℝ → ℝ) :
      state J b h (fun σ => F σ * f (B σ)) =
        ∑ r ∈ D, f r * state J b h (P r) := by
    rw [← state_sum_mul hc D f P hP]
    apply congrArg (state J b h)
    funext σ
    rw [Finset.sum_eq_single_of_mem (B σ) (hD σ)]
    · simp [P, mul_comm]
    · intro r _ hr
      simp [P, Ne.symm hr]
  have hfun :
      (fun u : ℝ => state J b h (fun σ => F σ * Real.exp (u * B σ))) =
        fun u => ∑ r ∈ D, Real.exp (u * r) * state J b h (P r) :=
    funext fun u => hrep (fun r => Real.exp (u * r))
  have hval :
      state J b h (fun σ => F σ * B σ * Real.exp (t * B σ)) =
        ∑ r ∈ D, (r * Real.exp (t * r)) * state J b h (P r) := by
    rw [← hrep (fun r => r * Real.exp (t * r))]
    apply congrArg (state J b h)
    funext σ
    exact mul_assoc _ _ _
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun r _ => ?_
  have he : HasDerivAt (fun u : ℝ => Real.exp (u * r))
      (Real.exp (t * r) * (1 * r)) t :=
    ((hasDerivAt_id t).mul_const r).exp
  refine (he.mul_const (state J b h (P r))).congr_deriv ?_
  ring

theorem hasDerivAt_state_mgf (hc : Converges J b h) (hB : Local B) (t : ℝ) :
    HasDerivAt (fun u : ℝ => state J b h (fun σ => Real.exp (u * B σ)))
      (state J b h (fun σ => B σ * Real.exp (t * B σ))) t := by
  simpa only [one_mul] using
    hasDerivAt_state_weighted hc hB (local_const 1) t

theorem hasDerivAt_tilted_state (hc : Converges J b h)
    (hB : Local B) (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u => tilted (state J b h) B u F)
      (cov (tilted (state J b h) B t) F B) t :=
  deriv_tilted (hasDerivAt_state_weighted hc hB hF t)
    (hasDerivAt_state_mgf hc hB t) (state_mgf_pos hc hB t)

theorem hasDerivAt_log_mgf_state (hc : Converges J b h)
    (hB : Local B) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (state J b h (fun σ => Real.exp (u * B σ))))
      (tilted (state J b h) B t B) t :=
  (hasDerivAt_state_mgf hc hB t).log (state_mgf_pos hc hB t).ne'

theorem hasDerivAt_log_mgf_state_change (hc : Converges J b h)
    (hc' : Converges J' b h') (hΔ : Change J b h J' h' B t) (hB : Local B) :
    HasDerivAt (fun u : ℝ => Real.log (state J b h (fun σ => Real.exp (u * B σ))))
      (state J' b h' B) t := by
  rw [state_change hc hc' hΔ hB hB]
  exact hasDerivAt_log_mgf_state hc hB t

theorem hasDerivAt_tilted_boxMean (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (Λ : Finset S) (B F : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => tilted (boxMean J b h Λ) B u F)
      (cov (tilted (boxMean J b h Λ) B t) F B) t :=
  hasDerivAt_tilted_gibbsMean (boxJ J Λ) (boxField J b h Λ)
    (fun σ => B (extend Λ σ)) (fun σ => F (extend Λ σ)) t

theorem hasDerivAt_log_mgf_boxMean (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (Λ : Finset S) (B : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      Real.log (boxMean J b h Λ (fun σ => Real.exp (u * B σ))))
      (tilted (boxMean J b h Λ) B t B) t :=
  hasDerivAt_log_mgf_gibbsMean (boxJ J Λ) (boxField J b h Λ)
    (fun σ => B (extend Λ σ)) t

theorem hasDerivAt_log_mgf_boxMean_change
    (hΔ : BoxChange J b h J' h' B t Λ) :
    HasDerivAt (fun u : ℝ =>
      Real.log (boxMean J b h Λ (fun σ => Real.exp (u * B σ))))
      (boxMean J' b h' Λ B) t := by
  rw [boxMean_change hΔ B]
  exact hasDerivAt_log_mgf_boxMean J b h Λ B t

section Paths

variable {K : ℝ → S → S → ℝ} {k : ℝ → S → ℝ}

theorem hasDerivAt_boxMean_change
    (hΔ : ∀ u, BoxChange J b h (K u) (k u) B u Λ)
    (F : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => boxMean (K u) b (k u) Λ F)
      (cov (boxMean (K t) b (k t) Λ) F B) t := by
  have he (u : ℝ) :
      boxMean (K u) b (k u) Λ = tilted (boxMean J b h Λ) B u :=
    funext (boxMean_change (hΔ u))
  simp_rw [he]
  exact hasDerivAt_tilted_boxMean J b h Λ B F t

theorem hasDerivAt_boxMean_cov
    (hΔ : ∀ u, BoxChange J b h (K u) (k u) B u Λ)
    (F G : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => cov (boxMean (K u) b (k u) Λ) F G)
      (third (boxMean (K t) b (k t) Λ) F G B) t :=
  hasDerivAt_cov (P := fun u => boxMean (K u) b (k u) Λ)
    (hasDerivAt_boxMean_change hΔ F t)
    (hasDerivAt_boxMean_change hΔ G t)
    (hasDerivAt_boxMean_change hΔ (fun σ => F σ * G σ) t)

theorem hasDerivWithinAt_state_change {D : Set ℝ}
    (hc : Converges J b h)
    (hc' : ∀ u ∈ D, Converges (K u) b (k u))
    (hΔ : ∀ u ∈ D, Change J b h (K u) (k u) B u)
    (hB : Local B) (hF : Local F) (ht : t ∈ D) :
    HasDerivWithinAt (fun u => state (K u) b (k u) F)
      (cov (state (K t) b (k t)) F B) D t := by
  have he (u : ℝ) (hu : u ∈ D) {P : (S → Bool) → ℝ} (hP : Local P) :
      state (K u) b (k u) P = tilted (state J b h) B u P :=
    state_change hc (hc' u hu) (hΔ u hu) hB hP
  rw [cov, he t ht (local_mul hF hB), he t ht hF, he t ht hB]
  exact (hasDerivAt_tilted_state hc hB hF t).hasDerivWithinAt.congr
    (fun u hu => he u hu hF) (he t ht hF)

theorem hasDerivAt_state_change (hc : Converges J b h)
    (hc' : ∀ u, Converges (K u) b (k u))
    (hΔ : ∀ u, Change J b h (K u) (k u) B u)
    (hB : Local B) (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u => state (K u) b (k u) F)
      (cov (state (K t) b (k t)) F B) t := by
  apply hasDerivWithinAt_univ.mp
  exact hasDerivWithinAt_state_change (K := K) (k := k) hc
    (fun u _ => hc' u) (fun u _ => hΔ u) hB hF (Set.mem_univ t)

theorem hasDerivAt_state_cov (hc : Converges J b h)
    (hc' : ∀ u, Converges (K u) b (k u))
    (hΔ : ∀ u, Change J b h (K u) (k u) B u)
    (hB : Local B) (hF : Local F) (hG : Local G) (t : ℝ) :
    HasDerivAt (fun u => cov (state (K u) b (k u)) F G)
      (third (state (K t) b (k t)) F G B) t :=
  hasDerivAt_cov (P := fun u => state (K u) b (k u))
    (hasDerivAt_state_change hc hc' hΔ hB hF t)
    (hasDerivAt_state_change hc hc' hΔ hB hG t)
    (hasDerivAt_state_change hc hc' hΔ hB (local_mul hF hG) t)

theorem hasDerivWithinAt_state_cov {D : Set ℝ}
    (hc : Converges J b h)
    (hc' : ∀ u ∈ D, Converges (K u) b (k u))
    (hΔ : ∀ u ∈ D, Change J b h (K u) (k u) B u)
    (hB : Local B) (hF : Local F) (hG : Local G) (ht : t ∈ D) :
    HasDerivWithinAt (fun u => cov (state (K u) b (k u)) F G)
      (third (state (K t) b (k t)) F G B) D t := by
  have hdF := hasDerivWithinAt_state_change hc hc' hΔ hB hF ht
  have hdG := hasDerivWithinAt_state_change hc hc' hΔ hB hG ht
  have hdFG := hasDerivWithinAt_state_change hc hc' hΔ hB (local_mul hF hG) ht
  refine (hdFG.sub (hdF.mul hdG)).congr_deriv ?_
  simp only [cov, third]
  ring

end Paths

def fieldOn (h : S → ℝ) (A : Finset S) (a : S → ℝ) (t : ℝ) (u : S) : ℝ :=
  h u + if u ∈ A then t * a u else 0

def fieldObs (A : Finset S) (a : S → ℝ) (σ : S → Bool) : ℝ :=
  ∑ x ∈ A, a x * coord x σ

def fieldAt (h : S → ℝ) (x : S) (t : ℝ) (u : S) : ℝ :=
  h u + if u = x then t else 0

@[simp] theorem fieldOn_zero (h : S → ℝ) (A : Finset S) (a : S → ℝ) :
    fieldOn h A a 0 = h := by
  funext u
  simp [fieldOn]

@[simp] theorem fieldAt_zero (h : S → ℝ) (x : S) :
    fieldAt h x 0 = h := by
  funext u
  simp [fieldAt]

theorem local_fieldObs (A : Finset S) (a : S → ℝ) : Local (fieldObs A a) :=
  local_sum_mul A a coord local_coord

theorem boxField_fieldOn (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (A Λ : Finset S) (a : S → ℝ) (t : ℝ) (u : Λ) :
    boxField J b (fieldOn h A a t) Λ u =
      boxField J b h Λ u + (if (u : S) ∈ A then t * a u else 0) := by
  cases b with
  | free => rfl
  | plus =>
    simp only [boxField, fieldOn]
    ring

theorem boxChange_fieldOn (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (hA : A ⊆ Λ) (a : S → ℝ) (t : ℝ) :
    BoxChange J b h J (fieldOn h A a t) (fieldObs A a) t Λ := by
  intro σ
  have hd :
      (∑ u : Λ, (if (u : S) ∈ A then t * a u else 0) * spin (σ u)) =
        t * fieldObs A a (extend Λ σ) := by
    calc
      _ = ∑ u ∈ Λ, (if u ∈ A then t * a u else 0) * coord u (extend Λ σ) := by
        rw [← Finset.sum_coe_sort Λ]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [coord, extend, u.2]
      _ = ∑ u ∈ A, (if u ∈ A then t * a u else 0) * coord u (extend Λ σ) := by
        symm
        exact Finset.sum_subset hA fun u _ hu => by simp [hu]
      _ = t * fieldObs A a (extend Λ σ) := by
        rw [fieldObs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_left hu, mul_assoc]
  simp only [interaction, boxField_fieldOn, add_mul, Finset.sum_add_distrib, hd,
    add_assoc]

theorem change_fieldOn (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (A : Finset S) (a : S → ℝ) (t : ℝ) :
    Change J b h J (fieldOn h A a t) (fieldObs A a) t := by
  filter_upwards [eventually_ge_atTop A] with Λ hΛ
  exact boxChange_fieldOn J b h hΛ a t

theorem boxChange_fieldAt (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (hx : x ∈ Λ) (t : ℝ) :
    BoxChange J b h J (fieldAt h x t) (coord x) t Λ := by
  have hh : fieldOn h {x} (fun _ => 1) t = fieldAt h x t := by
    funext u
    simp [fieldOn, fieldAt]
  have ho : fieldObs {x} (fun _ => 1) = coord x := by
    funext σ
    simp [fieldObs]
  rw [← hh, ← ho]
  exact boxChange_fieldOn J b h (Finset.singleton_subset_iff.mpr hx)
    (fun _ => 1) t

theorem change_fieldAt (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (x : S) (t : ℝ) :
    Change J b h J (fieldAt h x t) (coord x) t := by
  filter_upwards [eventually_ge_atTop ({x} : Finset S)] with Λ hΛ
  exact boxChange_fieldAt J b h (Finset.singleton_subset_iff.mp hΛ) t

theorem boxMean_fieldOn (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (hA : A ⊆ Λ) (a : S → ℝ) (t : ℝ) (F : (S → Bool) → ℝ) :
    boxMean J b (fieldOn h A a t) Λ F =
      tilted (boxMean J b h Λ) (fieldObs A a) t F :=
  boxMean_change (boxChange_fieldOn J b h hA a t) F

theorem state_fieldOn (hc : Converges J b h) (A : Finset S) (a : S → ℝ)
    (t : ℝ) (hc' : Converges J b (fieldOn h A a t)) (hF : Local F) :
    state J b (fieldOn h A a t) F =
      tilted (state J b h) (fieldObs A a) t F :=
  state_change hc hc' (change_fieldOn J b h A a t) (local_fieldObs A a) hF

theorem boxMean_fieldAt (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (hx : x ∈ Λ) (t : ℝ) (F : (S → Bool) → ℝ) :
    boxMean J b (fieldAt h x t) Λ F =
      tilted (boxMean J b h Λ) (coord x) t F :=
  boxMean_change (boxChange_fieldAt J b h hx t) F

theorem state_fieldAt (hc : Converges J b h) (x : S) (t : ℝ)
    (hc' : Converges J b (fieldAt h x t)) (hF : Local F) :
    state J b (fieldAt h x t) F = tilted (state J b h) (coord x) t F :=
  state_change hc hc' (change_fieldAt J b h x t) (local_coord x) hF

omit [DecidableEq S] in
private theorem cov_fieldObs_eq (E : ((S → Bool) → ℝ) → ℝ)
    (A : Finset S) (a : S → ℝ) (F : (S → Bool) → ℝ)
    (he : E (fieldObs A a) = ∑ x ∈ A, a x * E (coord x))
    (hf : E (fun σ => ∑ x ∈ A, a x * (F σ * coord x σ)) =
      ∑ x ∈ A, a x * E (fun σ => F σ * coord x σ)) :
    cov E F (fieldObs A a) = ∑ x ∈ A, a x * cov E F (coord x) := by
  have hmul : (fun σ => F σ * fieldObs A a σ) =
      fun σ => ∑ x ∈ A, a x * (F σ * coord x σ) := by
    funext σ
    rw [fieldObs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [cov, hmul, he, hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cov]
  ring

theorem boxMean_cov_fieldObs (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (Λ A : Finset S) (a : S → ℝ) (F : (S → Bool) → ℝ) :
    cov (boxMean J b h Λ) F (fieldObs A a) =
      ∑ x ∈ A, a x * cov (boxMean J b h Λ) F (coord x) :=
  cov_fieldObs_eq _ A a F
    (boxMean_sum_mul J b h Λ A a coord)
    (boxMean_sum_mul J b h Λ A a (fun x σ => F σ * coord x σ))

theorem state_cov_fieldObs (hc : Converges J b h) (A : Finset S)
    (a : S → ℝ) (hF : Local F) :
    cov (state J b h) F (fieldObs A a) =
      ∑ x ∈ A, a x * cov (state J b h) F (coord x) :=
  cov_fieldObs_eq _ A a F
    (state_sum_mul hc A a coord local_coord)
    (state_sum_mul hc A a (fun x σ => F σ * coord x σ)
      (fun x => local_mul hF (local_coord x)))

theorem hasDerivAt_boxMean_fieldOn (J : S → S → ℝ) (b : Boundary)
    (h : S → ℝ) (hA : A ⊆ Λ) (a : S → ℝ) (F : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => boxMean J b (fieldOn h A a u) Λ F)
      (∑ x ∈ A, a x * cov (boxMean J b (fieldOn h A a t) Λ) F (coord x)) t := by
  rw [← boxMean_cov_fieldObs J b (fieldOn h A a t) Λ A a F]
  exact hasDerivAt_boxMean_change (K := fun _ => J) (k := fieldOn h A a)
    (boxChange_fieldOn J b h hA a) F t

theorem hasDerivAt_state_fieldOn (hc : Converges J b h)
    (A : Finset S) (a : S → ℝ)
    (hc' : ∀ u, Converges J b (fieldOn h A a u)) (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u => state J b (fieldOn h A a u) F)
      (∑ x ∈ A, a x * cov (state J b (fieldOn h A a t)) F (coord x)) t := by
  rw [← state_cov_fieldObs (hc' t) A a hF]
  exact hasDerivAt_state_change (K := fun _ => J) (k := fieldOn h A a)
    hc hc' (change_fieldOn J b h A a) (local_fieldObs A a) hF t

theorem hasDerivWithinAt_state_fieldOn {D : Set ℝ} (hc : Converges J b h)
    (A : Finset S) (a : S → ℝ)
    (hc' : ∀ u ∈ D, Converges J b (fieldOn h A a u))
    (hF : Local F) (ht : t ∈ D) :
    HasDerivWithinAt (fun u => state J b (fieldOn h A a u) F)
      (∑ x ∈ A, a x * cov (state J b (fieldOn h A a t)) F (coord x)) D t := by
  rw [← state_cov_fieldObs (hc' t ht) A a hF]
  exact hasDerivWithinAt_state_change (K := fun _ => J) (k := fieldOn h A a)
    hc hc' (fun u _ => change_fieldOn J b h A a u) (local_fieldObs A a) hF ht

theorem hasDerivAt_boxMean_fieldAt (J : S → S → ℝ) (b : Boundary)
    (h : S → ℝ) (hx : x ∈ Λ) (F : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => boxMean J b (fieldAt h x u) Λ F)
      (cov (boxMean J b (fieldAt h x t) Λ) F (coord x)) t :=
  hasDerivAt_boxMean_change (K := fun _ => J) (k := fieldAt h x)
    (boxChange_fieldAt J b h hx) F t

theorem hasDerivAt_state_fieldAt (hc : Converges J b h) (x : S)
    (hc' : ∀ u, Converges J b (fieldAt h x u)) (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u => state J b (fieldAt h x u) F)
      (cov (state J b (fieldAt h x t)) F (coord x)) t :=
  hasDerivAt_state_change (K := fun _ => J) (k := fieldAt h x)
    hc hc' (change_fieldAt J b h x) (local_coord x) hF t

theorem hasDerivWithinAt_state_fieldAt {D : Set ℝ} (hc : Converges J b h)
    (x : S) (hc' : ∀ u ∈ D, Converges J b (fieldAt h x u))
    (hF : Local F) (ht : t ∈ D) :
    HasDerivWithinAt (fun u => state J b (fieldAt h x u) F)
      (cov (state J b (fieldAt h x t)) F (coord x)) D t :=
  hasDerivWithinAt_state_change (K := fun _ => J) (k := fieldAt h x)
    hc hc' (fun u _ => change_fieldAt J b h x u) (local_coord x) hF ht

theorem hasDerivAt_boxMean_cov_fieldAt (J : S → S → ℝ) (b : Boundary)
    (h : S → ℝ) (hx : x ∈ Λ) (F G : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => cov (boxMean J b (fieldAt h x u) Λ) F G)
      (third (boxMean J b (fieldAt h x t) Λ) F G (coord x)) t :=
  hasDerivAt_boxMean_cov (K := fun _ => J) (k := fieldAt h x)
    (boxChange_fieldAt J b h hx) F G t

theorem hasDerivAt_state_cov_fieldAt (hc : Converges J b h) (x : S)
    (hc' : ∀ u, Converges J b (fieldAt h x u))
    (hF : Local F) (hG : Local G) (t : ℝ) :
    HasDerivAt (fun u => cov (state J b (fieldAt h x u)) F G)
      (third (state J b (fieldAt h x t)) F G (coord x)) t :=
  hasDerivAt_state_cov (K := fun _ => J) (k := fieldAt h x)
    hc hc' (change_fieldAt J b h x) (local_coord x) hF hG t

theorem hasDerivAt_boxMean_cov_fieldOn (J : S → S → ℝ) (b : Boundary)
    (h : S → ℝ) (hA : A ⊆ Λ) (a : S → ℝ)
    (F G : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => cov (boxMean J b (fieldOn h A a u) Λ) F G)
      (third (boxMean J b (fieldOn h A a t) Λ) F G (fieldObs A a)) t :=
  hasDerivAt_boxMean_cov (K := fun _ => J) (k := fieldOn h A a)
    (boxChange_fieldOn J b h hA a) F G t

theorem hasDerivAt_state_cov_fieldOn (hc : Converges J b h)
    (A : Finset S) (a : S → ℝ)
    (hc' : ∀ u, Converges J b (fieldOn h A a u))
    (hF : Local F) (hG : Local G) (t : ℝ) :
    HasDerivAt (fun u => cov (state J b (fieldOn h A a u)) F G)
      (third (state J b (fieldOn h A a t)) F G (fieldObs A a)) t :=
  hasDerivAt_state_cov (K := fun _ => J) (k := fieldOn h A a)
    hc hc' (change_fieldOn J b h A a) (local_fieldObs A a) hF hG t

theorem hasDerivAt_log_mgf_fieldAt (hc : Converges J b h) (x : S) (t : ℝ)
    (hc' : Converges J b (fieldAt h x t)) :
    HasDerivAt (fun u : ℝ =>
      Real.log (state J b h (fun σ => Real.exp (u * coord x σ))))
      (state J b (fieldAt h x t) (coord x)) t :=
  hasDerivAt_log_mgf_state_change hc hc' (change_fieldAt J b h x t) (local_coord x)

theorem hasDerivAt_log_mgf_fieldOn (hc : Converges J b h)
    (A : Finset S) (a : S → ℝ) (t : ℝ)
    (hc' : Converges J b (fieldOn h A a t)) :
    HasDerivAt (fun u : ℝ =>
      Real.log (state J b h (fun σ => Real.exp (u * fieldObs A a σ))))
      (state J b (fieldOn h A a t) (fieldObs A a)) t :=
  hasDerivAt_log_mgf_state_change hc hc' (change_fieldOn J b h A a t)
    (local_fieldObs A a)

theorem hasDerivAt_state_fieldSet (hc : Converges J b h) (A : Finset S)
    (hc' : ∀ u : ℝ, Converges J b (fun x => h x + if x ∈ A then u else 0))
    (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u : ℝ => state J b (fun x => h x + if x ∈ A then u else 0) F)
      (∑ x ∈ A, cov (state J b (fun y => h y + if y ∈ A then t else 0)) F (coord x))
      t := by
  have he (u : ℝ) : fieldOn h A (fun _ => 1) u =
      (fun x => h x + if x ∈ A then u else 0) := by
    funext x
    simp [fieldOn]
  have hconv (u : ℝ) : Converges J b (fieldOn h A (fun _ => 1) u) := by
    rw [he]
    exact hc' u
  simpa only [he, one_mul] using
    hasDerivAt_state_fieldOn hc A (fun _ => 1) hconv hF t

def pairAt (J : S → S → ℝ) (x y : S) (t : ℝ) (u v : S) : ℝ :=
  J u v + if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then t else 0

def bond (x y : S) (σ : S → Bool) : ℝ := coord x σ * coord y σ

abbrev BoundarySummable (J : S → S → ℝ) (b : Boundary) : Prop :=
  b = .plus → ∀ u, Summable (J u)

omit [DecidableEq S] in
theorem boundarySummable_of_ferro (hJ : Ferro J) (b : Boundary) :
    BoundarySummable J b :=
  fun _ => hJ.summable

omit [DecidableEq S] in
theorem boundarySummable_free (J : S → S → ℝ) :
    BoundarySummable J .free := by
  intro h
  cases h

@[simp] theorem pairAt_zero (J : S → S → ℝ) (x y : S) :
    pairAt J x y 0 = J := by
  funext u v
  simp [pairAt]

theorem local_bond (x y : S) : Local (bond x y) :=
  local_mul (local_coord x) (local_coord y)

theorem pairAt_symm (hJ : ∀ u v, J u v = J v u)
    (x y : S) (t : ℝ) (u v : S) :
    pairAt J x y t u v = pairAt J x y t v u := by
  have he : ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔
      ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact Or.inr ⟨hv, hu⟩
      · exact Or.inl ⟨hv, hu⟩
    · rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
      · exact Or.inr ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
  unfold pairAt
  rw [hJ u v]
  simp only [he]

theorem pairAt_diag (J : S → S → ℝ) (hxy : x ≠ y) (t : ℝ) (u : S) :
    pairAt J x y t u u = J u u := by
  have hn : ¬ ((u = x ∧ u = y) ∨ (u = y ∧ u = x)) := by
    rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact hxy (hx.symm.trans hy)
    · exact hxy (hx.symm.trans hy)
  simp [pairAt, hn]

private theorem pairAt_split (J : S → S → ℝ) (hxy : x ≠ y)
    (t : ℝ) (u v : S) :
    pairAt J x y t u v = J u v +
      ((if u = x then (if v = y then t else 0) else 0) +
       (if u = y then (if v = x then t else 0) else 0)) := by
  by_cases hu : u = x
  · subst u
    simp [pairAt, hxy]
  · by_cases hv : u = y
    · subst u
      simp [pairAt, Ne.symm hxy]
    · simp [pairAt, hu, hv]

theorem boxField_pairAt (hJ : BoundarySummable J b) (h : S → ℝ)
    (hx : x ∈ Λ) (hy : y ∈ Λ) (t : ℝ) :
    boxField (pairAt J x y t) b h Λ = boxField J b h Λ := by
  funext u
  cases b with
  | free => rfl
  | plus =>
    let D : S → ℝ := fun v =>
      if ((u : S) = x ∧ v = y) ∨ ((u : S) = y ∧ v = x) then t else 0
    have hd0 (v : S) (hv : v ∉ Λ) : D v = 0 := by
      have hvx : v ≠ x := fun e => hv (e.symm ▸ hx)
      have hvy : v ≠ y := fun e => hv (e.symm ▸ hy)
      simp [D, hvx, hvy]
    have hd : HasSum D (∑ v ∈ Λ, D v) :=
      hasSum_sum_of_ne_finset_zero hd0
    have ht : (∑' v, pairAt J x y t u v) =
        (∑' v, J u v) + ∑ v ∈ Λ, D v :=
      ((hJ rfl u).hasSum.add hd).tsum_eq
    have hs : (∑ v ∈ Λ, pairAt J x y t u v) =
        (∑ v ∈ Λ, J u v) + ∑ v ∈ Λ, D v := by
      change (∑ v ∈ Λ, (J u v + D v)) = _
      rw [Finset.sum_add_distrib]
    simp only [boxField, ht, hs]
    ring

private theorem pair_sum (J : S → S → ℝ) (Λ : Finset S) (σ : Λ → Bool) :
    (∑ u : Λ, ∑ v : Λ, boxJ J Λ u v * (spin (σ u) * spin (σ v))) =
      ∑ u ∈ Λ, ∑ v ∈ Λ,
        J u v * (coord u (extend Λ σ) * coord v (extend Λ σ)) := by
  rw [← Finset.sum_coe_sort Λ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_coe_sort Λ]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [boxJ, coord, extend, u.2, v.2]

private theorem directed_pair_sum (hx : x ∈ Λ) (hy : y ∈ Λ)
    (t : ℝ) (m : S → ℝ) :
    (∑ u ∈ Λ, ∑ v ∈ Λ,
      (if u = x then (if v = y then t else 0) else 0) * (m u * m v)) =
        t * (m x * m y) := by
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [Finset.sum_eq_single_of_mem y hy]
    · simp
    · intro v _ hv
      simp [hv]
  · intro u _ hu
    simp [hu]

theorem boxChange_pairAt (hJ : BoundarySummable J b) (h : S → ℝ)
    (hxy : x ≠ y) (hx : x ∈ Λ) (hy : y ∈ Λ) (t : ℝ) :
    BoxChange J b h (pairAt J x y t) h (bond x y) t Λ := by
  intro σ
  unfold interaction
  rw [boxField_pairAt hJ h hx hy t, pair_sum (pairAt J x y t) Λ σ,
    pair_sum J Λ σ]
  simp only [pairAt_split J hxy t, add_mul, Finset.sum_add_distrib]
  rw [directed_pair_sum hx hy t (fun u => coord u (extend Λ σ)),
    directed_pair_sum hy hx t (fun u => coord u (extend Λ σ)), bond]
  ring

theorem change_pairAt (hJ : BoundarySummable J b) (h : S → ℝ)
    (hxy : x ≠ y) (t : ℝ) :
    Change J b h (pairAt J x y t) h (bond x y) t := by
  filter_upwards [eventually_ge_atTop ({x} : Finset S),
    eventually_ge_atTop ({y} : Finset S)] with Λ hx hy
  exact boxChange_pairAt hJ h hxy (Finset.singleton_subset_iff.mp hx)
    (Finset.singleton_subset_iff.mp hy) t

theorem boxMean_pairAt (hJ : BoundarySummable J b) (h : S → ℝ)
    (hxy : x ≠ y) (hx : x ∈ Λ) (hy : y ∈ Λ) (t : ℝ)
    (F : (S → Bool) → ℝ) :
    boxMean (pairAt J x y t) b h Λ F =
      tilted (boxMean J b h Λ) (bond x y) t F :=
  boxMean_change (boxChange_pairAt hJ h hxy hx hy t) F

theorem state_pairAt (hJ : BoundarySummable J b) (hc : Converges J b h)
    (hxy : x ≠ y) (t : ℝ) (hc' : Converges (pairAt J x y t) b h)
    (hF : Local F) :
    state (pairAt J x y t) b h F =
      tilted (state J b h) (bond x y) t F :=
  state_change hc hc' (change_pairAt hJ h hxy t) (local_bond x y) hF

theorem hasDerivAt_boxMean_pairAt (hJ : BoundarySummable J b) (h : S → ℝ)
    (hxy : x ≠ y) (hx : x ∈ Λ) (hy : y ∈ Λ)
    (F : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => boxMean (pairAt J x y u) b h Λ F)
      (cov (boxMean (pairAt J x y t) b h Λ) F (bond x y)) t :=
  hasDerivAt_boxMean_change (K := pairAt J x y) (k := fun _ => h)
    (boxChange_pairAt hJ h hxy hx hy) F t

theorem hasDerivAt_state_pairAt (hJ : BoundarySummable J b)
    (hc : Converges J b h) (hxy : x ≠ y)
    (hc' : ∀ u, Converges (pairAt J x y u) b h) (hF : Local F) (t : ℝ) :
    HasDerivAt (fun u => state (pairAt J x y u) b h F)
      (cov (state (pairAt J x y t) b h) F (bond x y)) t :=
  hasDerivAt_state_change (K := pairAt J x y) (k := fun _ => h)
    hc hc' (change_pairAt hJ h hxy) (local_bond x y) hF t

theorem hasDerivWithinAt_state_pairAt {D : Set ℝ} (hJ : BoundarySummable J b)
    (hc : Converges J b h) (hxy : x ≠ y)
    (hc' : ∀ u ∈ D, Converges (pairAt J x y u) b h)
    (hF : Local F) (ht : t ∈ D) :
    HasDerivWithinAt (fun u => state (pairAt J x y u) b h F)
      (cov (state (pairAt J x y t) b h) F (bond x y)) D t :=
  hasDerivWithinAt_state_change (K := pairAt J x y) (k := fun _ => h)
    hc hc' (fun u _ => change_pairAt hJ h hxy u) (local_bond x y) hF ht

theorem hasDerivAt_boxMean_cov_pairAt (hJ : BoundarySummable J b) (h : S → ℝ)
    (hxy : x ≠ y) (hx : x ∈ Λ) (hy : y ∈ Λ)
    (F G : (S → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u => cov (boxMean (pairAt J x y u) b h Λ) F G)
      (third (boxMean (pairAt J x y t) b h Λ) F G (bond x y)) t :=
  hasDerivAt_boxMean_cov (K := pairAt J x y) (k := fun _ => h)
    (boxChange_pairAt hJ h hxy hx hy) F G t

theorem hasDerivAt_state_cov_pairAt (hJ : BoundarySummable J b)
    (hc : Converges J b h) (hxy : x ≠ y)
    (hc' : ∀ u, Converges (pairAt J x y u) b h)
    (hF : Local F) (hG : Local G) (t : ℝ) :
    HasDerivAt (fun u => cov (state (pairAt J x y u) b h) F G)
      (third (state (pairAt J x y t) b h) F G (bond x y)) t :=
  hasDerivAt_state_cov (K := pairAt J x y) (k := fun _ => h)
    hc hc' (change_pairAt hJ h hxy) (local_bond x y) hF hG t

theorem hasDerivAt_log_mgf_pairAt (hJ : BoundarySummable J b)
    (hc : Converges J b h) (hxy : x ≠ y) (t : ℝ)
    (hc' : Converges (pairAt J x y t) b h) :
    HasDerivAt (fun u : ℝ =>
      Real.log (state J b h (fun σ => Real.exp (u * bond x y σ))))
      (state (pairAt J x y t) b h (bond x y)) t :=
  hasDerivAt_log_mgf_state_change hc hc' (change_pairAt hJ h hxy t)
    (local_bond x y)

end Tilt
end LatticeGibbs

end
