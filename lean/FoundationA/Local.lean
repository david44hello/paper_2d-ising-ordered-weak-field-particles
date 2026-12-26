-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Association
public import FoundationA.Exponential

/-! From convergence of spin products to all local functions, without a bound on
the number of spins in their support. This includes the disorder-line weights. -/
@[expose] public section
open Filter Topology Finset
namespace LatticeGibbs
variable {S : Type*} {F G : (S → Bool) → ℝ}

theorem coord_local (x : S) : Local (coord x) :=
  ⟨{x}, fun _ _ h => congrArg spin (h x (mem_singleton_self _))⟩

theorem monomial_local (A : Finset S) : Local (monomial A) :=
  ⟨A, fun _ _ h => prod_congr rfl fun x hx => congrArg spin (h x hx)⟩

theorem Local.combine (hf : Local F) (hg : Local G) (f : ℝ → ℝ → ℝ) :
    Local (fun σ => f (F σ) (G σ)) := by
  classical
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨A ∪ B, fun σ τ h => congrArg₂ f
    (hA σ τ fun i hi => h i (mem_union_left B hi))
    (hB σ τ fun i hi => h i (mem_union_right A hi))⟩

theorem Local.prod (hf : Local F) (hg : Local G) : Local (fun σ => F σ * G σ) :=
  hf.combine hg (· * ·)

theorem Local.comp_real (hf : Local F) (g : ℝ → ℝ) : Local (fun σ => g (F σ)) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A, fun σ τ h => congrArg g (hA σ τ h)⟩

theorem Local.finprod {ι : Type*} (A : Finset ι) (f : ι → (S → Bool) → ℝ)
    (hf : ∀ i ∈ A, Local (f i)) : Local (fun σ => ∏ i ∈ A, f i σ) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ => by simp⟩
  | @insert i A hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).prod (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Local.finsum {ι : Type*} (A : Finset ι) (f : ι → (S → Bool) → ℝ)
    (hf : ∀ i ∈ A, Local (f i)) : Local (fun σ => ∑ i ∈ A, f i σ) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ => by simp⟩
  | @insert i A hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).combine
      (ih fun j hj => hf j (mem_insert_of_mem hj)) (· + ·)

variable [DecidableEq S] {J : S → S → ℝ} {b : Boundary} {h : S → ℝ}

def LocalConvergence (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) : Prop :=
  ∀ F, Local F → Tendsto (fun Λ => boxMean J b h Λ F) atTop (𝓝 (state J b h F))

private theorem convergence_aux
    (hm : ∀ B, ∃ r, Tendsto (fun Λ => boxMean J b h Λ (monomial B)) atTop (𝓝 r))
    (A : Finset S) (B : Finset S) (hd : Disjoint A B)
    (f : (S → Bool) → ℝ) (hf : ∀ σ τ, (∀ x ∈ A, σ x = τ x) → f σ = f τ) :
    ∃ r, Tendsto (fun Λ => boxMean J b h Λ (fun σ => monomial B σ * f σ)) atTop (𝓝 r) := by
  induction A using Finset.induction_on generalizing B f with
  | empty =>
    let c := f (fun _ => true)
    have hc (σ) : f σ = c := hf _ _ (by simp)
    obtain ⟨r,hr⟩ := hm B
    refine ⟨c*r, (hr.const_mul c).congr' (Eventually.of_forall fun Λ => ?_)⟩
    dsimp only
    rw [boxMean, boxMean, ← gibbsMean_const_mul]
    congr 1
    funext σ
    rw [hc, mul_comm]
  | @insert x A hx ih =>
    rw [disjoint_insert_left] at hd
    let p (σ : S → Bool) := f (Function.update σ x true)
    let m (σ : S → Bool) := f (Function.update σ x false)
    have hpm (σ τ : S → Bool) (hst : ∀ y ∈ A, σ y = τ y) (v : Bool) :
        f (Function.update σ x v) = f (Function.update τ x v) := by
      apply hf
      intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      simp only [Function.update_of_ne hyx, hst y ((mem_insert.mp hy).resolve_left hyx)]
    let f₀ := fun σ => (p σ + m σ) / 2
    let f₁ := fun σ => (p σ - m σ) / 2
    obtain ⟨r₀,hr₀⟩ := ih B hd.2 f₀ (fun σ τ hst => by
      simp only [f₀, p, m, hpm σ τ hst])
    obtain ⟨r₁,hr₁⟩ := ih (insert x B) (disjoint_insert_right.mpr ⟨hx,hd.2⟩)
      f₁ (fun σ τ hst => by simp only [f₁, p, m, hpm σ τ hst])
    have he (σ) : monomial B σ * f σ =
        monomial B σ * f₀ σ + monomial (insert x B) σ * f₁ σ := by
      have hx' : Function.update σ x (σ x) = σ := Function.update_eq_self x σ
      simp only [monomial, prod_insert hd.1, f₀, f₁, p, m, coord]
      cases hv : σ x <;> rw [hv] at hx' <;> rw [hx'] <;> norm_num [spin] <;> ring
    refine ⟨r₀+r₁, (hr₀.add hr₁).congr' (Eventually.of_forall fun Λ => ?_)⟩
    simp only [boxMean, gibbsMean, he, mul_add, sum_add_distrib, add_div]

theorem localConvergence_of_monomials
    (hm : ∀ B, ∃ r, Tendsto (fun Λ => boxMean J b h Λ (monomial B)) atTop (𝓝 r)) :
    LocalConvergence J b h := by
  rintro f ⟨A,hA⟩
  obtain ⟨r,hr⟩ := convergence_aux hm A ∅ (by simp) f hA
  have hl : Tendsto (fun Λ => boxMean J b h Λ f) atTop (𝓝 r) := by
    simpa only [monomial, prod_empty, one_mul] using hr
  rwa [state, hl.limUnder_eq]

omit [DecidableEq S] in
theorem abs_monomial (A : Finset S) (σ : S → Bool) : |monomial A σ| = 1 := by
  rw [monomial, Finset.abs_prod]
  exact prod_eq_one fun x _ => by unfold coord; cases σ x <;> norm_num [spin]

theorem convergence_of_volume_order (J : S → S → ℝ) (b : Boundary) (h : S → ℝ)
    (order : ∀ A : Finset S, ∀ Λ Δ, A ⊆ Λ → Λ ⊆ Δ →
      if b = .free then boxMean J b h Λ (monomial A) ≤ boxMean J b h Δ (monomial A)
      else boxMean J b h Δ (monomial A) ≤ boxMean J b h Λ (monomial A)) :
    LocalConvergence J b h := by
  apply localConvergence_of_monomials
  intro A
  let g (Λ : Finset S) := boxMean J b h (A ∪ Λ) (monomial A)
  have hg (Λ : Finset S) : |g Λ| ≤ 1 :=
    abs_gibbsMean_le _ _ _ _ fun _ => (abs_monomial _ _).le
  have he : g =ᶠ[atTop] (fun Λ => boxMean J b h Λ (monomial A)) := by
    filter_upwards [eventually_ge_atTop A] with Λ hΛ
    simp only [g, Finset.union_eq_right.mpr hΛ]
  have ho (Λ Δ : Finset S) (hsub : Λ ⊆ Δ) :=
    order A (A ∪ Λ) (A ∪ Δ) subset_union_left (union_subset_union (Subset.refl A) hsub)
  by_cases hb : b = .free
  · have hmono : Monotone g := fun Λ Δ hs => by simpa only [ite_eq_left hb] using ho Λ Δ hs
    have hbdd : BddAbove (Set.range g) := ⟨1, by rintro _ ⟨a,rfl⟩; exact (abs_le.mp (hg a)).2⟩
    exact ⟨_, (tendsto_atTop_ciSup hmono hbdd).congr' he⟩
  · have hanti : Antitone g := fun Λ Δ hs => by simpa only [ite_eq_right hb] using ho Λ Δ hs
    have hbdd : BddBelow (Set.range g) := ⟨-1, by rintro _ ⟨a,rfl⟩; exact (abs_le.mp (hg a)).1⟩
    exact ⟨_, (tendsto_atTop_ciInf hanti hbdd).congr' he⟩

namespace LocalConvergence
variable (hc : LocalConvergence J b h)
include hc

theorem exhaustion {ι : Type*} {l : Filter ι} {Λ : ι → Finset S}
    (hex : ∀ A, ∀ᶠ i in l, A ⊆ Λ i) (hf : Local F) :
    Tendsto (fun i => boxMean J b h (Λ i) F) l (𝓝 (state J b h F)) :=
  (hc _ hf).comp (tendsto_atTop.2 hex)

theorem cov_limit (hf : Local F) (hg : Local G) :
    Tendsto (fun Λ => cov (boxMean J b h Λ) F G) atTop (𝓝 (cov (state J b h) F G)) :=
  (hc _ (hf.prod hg)).sub ((hc _ hf).mul (hc _ hg))

theorem fkg (hf : Local F) (hg : Local G) (hJ : Ferro J) (hf' : Monotone F) (hg' : Monotone G) :
    0 ≤ cov (state J b h) F G :=
  ge_of_tendsto (hc.cov_limit hf hg) (Eventually.of_forall fun Λ => box_fkg hJ _ _ Λ hf' hg')

theorem gks1 (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (A : Finset S) :
    0 ≤ state J b h (monomial A) :=
  ge_of_tendsto (hc _ (monomial_local A))
    ((eventually_ge_atTop A).mono fun _ hs => box_griffithsI hJ hh b hs)

theorem gks2 (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (A B : Finset S) :
    0 ≤ cov (state J b h) (monomial A) (monomial B) :=
  ge_of_tendsto (hc.cov_limit (monomial_local A) (monomial_local B))
    (((eventually_ge_atTop A).and (eventually_ge_atTop B)).mono fun _ hs =>
      box_griffithsII hJ hh b hs.1 hs.2)

end LocalConvergence
end LatticeGibbs
