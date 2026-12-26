-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.LocalMixing

/-! A Lipschitz observable of finitely many smeared spins is dominated in both
orders by the field smeared with the sum of the absolute tests, times the Lipschitz
constant. Reflections and translates may use different relabelings of the sites. -/
@[expose] public section
open Filter Topology Finset
noncomputable section
namespace LatticeGibbs

variable {S I : Type*} [Fintype I]

/-- The elementary line-segment argument for smooth functions with bounded partials. -/
theorem l1_lipschitz_of_partials [DecidableEq I] {Ψ : (I → ℝ) → ℝ} {L : ℝ}
    (hd : Differentiable ℝ Ψ)
    (hp : ∀ x i, |fderiv ℝ Ψ x (Pi.single i 1)| ≤ L) (x y : I → ℝ) :
    |Ψ y - Ψ x| ≤ L * ∑ i, |y i - x i| := by
  let v := y - x
  let p := fun t : ℝ => x + t • v
  let D := fun t => fderiv ℝ Ψ (p t) v
  have hder (t : ℝ) : HasDerivAt (Ψ ∘ p) (D t) t := by
    have hv : HasDerivAt p v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
    exact (hd (p t)).hasFDerivAt.comp_hasDerivAt t hv
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope (Ψ ∘ p) D (show (0:ℝ)<1 by norm_num)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have he : D t = Ψ y - Ψ x := by
    simpa [p,v] using ht
  rw [← he]
  let T := fderiv ℝ Ψ (p t)
  have hsum : D t = ∑ i, v i * T (Pi.single i 1) := by
    change T v = _
    rw [← T.sum_comp_single ℝ (fun _ : I => ℝ) v]
    refine sum_congr rfl fun i _ => ?_
    let R := T.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i)
    have hR : R (v i) = v i * R 1 := by
      simpa only [smul_eq_mul, mul_one] using R.map_smul (v i) (1:ℝ)
    simpa only [R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] using hR
  rw [hsum,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hp (p t) i) (abs_nonneg _)

structure Tests (S I : Type*) [Fintype I] where
  support : Finset S
  a : I → S → ℝ
  Ψ : (I → ℝ) → ℝ
  L : ℝ
  nonneg : 0 ≤ L
  lip : ∀ x y, |Ψ y - Ψ x| ≤ L * ∑ i, |y i - x i|

namespace Tests
variable (T : Tests S I)

def smear (e : Equiv.Perm S) (σ : S → Bool) (i : I) : ℝ :=
  ∑ x ∈ T.support, T.a i x * coord (e x) σ

def A (e : Equiv.Perm S) (σ : S → Bool) := T.Ψ (T.smear e σ)

def coeff (x : S) := T.L * ∑ i, |T.a i x|

def B (e : Equiv.Perm S) : (S → Bool) → ℝ := ∑ x ∈ T.support, T.coeff x • coord (e x)

theorem B_eq (e : Equiv.Perm S) (σ : S → Bool) :
    T.B e σ = T.L * ∑ i, ∑ x ∈ T.support, |T.a i x| * coord (e x) σ := by
  simp only [B, coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ), Finset.mul_sum]

theorem local_A (e : Equiv.Perm S) : Local (T.A e) := by
  refine ⟨T.support.map e.toEmbedding, fun σ τ h => congrArg T.Ψ ?_⟩
  funext i
  exact sum_congr rfl fun x hx => congrArg (T.a i x * ·)
    (congrArg spin (h (e x) (mem_map.mpr ⟨x,hx,rfl⟩)))

theorem local_B (e : Equiv.Perm S) : Local (T.B e) := by
  have he : T.B e = fun σ => ∑ x ∈ T.support, T.coeff x * coord (e x) σ := by
    funext σ
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Local.finsum T.support (fun x σ => T.coeff x * coord (e x) σ)
    (fun x _ => (coord_local _).comp_real (T.coeff x * ·))

theorem increment (e : Equiv.Perm S) {σ τ : S → Bool} (hs : σ ≤ τ) :
    |T.A e τ - T.A e σ| ≤ T.B e τ - T.B e σ := by
  refine (T.lip _ _).trans ?_
  rw [T.B_eq,T.B_eq,← mul_sub,← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) T.nonneg
  rw [smear,smear,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (coord_mono (e x) hs)), mul_sub]

theorem monotone_pair (e : Equiv.Perm S) :
    Monotone (T.B e + T.A e) ∧ Monotone (T.B e - T.A e) := by
  constructor
  · intro σ τ hs
    simp only [Pi.add_apply]
    linarith [(abs_le.mp (T.increment e hs)).1]
  · intro σ τ hs
    simp only [Pi.sub_apply]
    linarith [(abs_le.mp (T.increment e hs)).2]

variable [DecidableEq S] {J : S → S → ℝ} {h : S → ℝ}

def Signs (E : ((S → Bool) → ℝ) → ℝ) (p q : Equiv.Perm S) : Prop :=
  0 ≤ cov E (T.B p) (T.B q) - cov E (T.B p) (T.A q) +
    cov E (T.A p) (T.B q) - cov E (T.A p) (T.A q) ∧
  0 ≤ cov E (T.B p) (T.B q) + cov E (T.B p) (T.A q) -
    cov E (T.A p) (T.B q) - cov E (T.A p) (T.A q)

def boxLin (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S) :
    ((S → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun := boxMean J b h Λ
  map_add' := fun P Q => boxMean_add J b h Λ P Q
  map_smul' := fun c P => boxMean_const_mul J b h Λ c P

theorem finite_fkg (hJ : Ferro J) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    (p q : Equiv.Perm S) : T.Signs (boxMean J b h Λ) p q := by
  let D := covarianceForm (boxLin J b h Λ)
  have hpm : 0 ≤ D (T.B p + T.A p) (T.B q - T.A q) :=
    box_fkg hJ b h Λ (T.monotone_pair p).1 (T.monotone_pair q).2
  have hmp : 0 ≤ D (T.B p - T.A p) (T.B q + T.A q) :=
    box_fkg hJ b h Λ (T.monotone_pair p).2 (T.monotone_pair q).1
  rw [D.map_add₂, map_sub, map_sub] at hpm
  rw [D.map_sub₂, map_add, map_add] at hmp
  rw [← add_sub_assoc] at hpm
  rw [← sub_sub] at hmp
  exact ⟨hpm,hmp⟩

theorem state_fkg (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    (p q : Equiv.Perm S) : T.Signs (state J b h) p q := by
  have hc := hJ.localConvergence hh b
  have hbb := hc.cov_limit (T.local_B p) (T.local_B q)
  have hba := hc.cov_limit (T.local_B p) (T.local_A q)
  have hab := hc.cov_limit (T.local_A p) (T.local_B q)
  have haa := hc.cov_limit (T.local_A p) (T.local_A q)
  exact ⟨ge_of_tendsto (((hbb.sub hba).add hab).sub haa)
    (Eventually.of_forall fun Λ => (T.finite_fkg hJ b h Λ p q).1),
    ge_of_tendsto (((hbb.add hba).sub hab).sub haa)
      (Eventually.of_forall fun Λ => (T.finite_fkg hJ b h Λ p q).2)⟩

theorem finite_linear (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S)
    (p q : Equiv.Perm S) :
    cov (boxMean J b h Λ) (T.B p) (T.B q) =
      ∑ x ∈ T.support, ∑ y ∈ T.support, T.coeff x * T.coeff y *
        cov (boxMean J b h Λ) (coord (p x)) (coord (q y)) := by
  let D := covarianceForm (boxLin J b h Λ)
  change D (T.B p) (T.B q) = ∑ x ∈ T.support, ∑ y ∈ T.support, T.coeff x * T.coeff y *
    D (coord (p x)) (coord (q y))
  rw [B,B,D.map_sum₂]
  refine sum_congr rfl fun x _ => ?_
  rw [D.map_smul₂, smul_eq_mul, map_sum, mul_sum]
  simp only [map_smul, smul_eq_mul, mul_assoc]

theorem state_linear_bound (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary)
    (p q : Equiv.Perm S) (G : ℝ)
    (hp : ∀ x ∈ T.support, ∀ y ∈ T.support,
      cov (state J b h) (coord (p x)) (coord (q y)) ≤ G) :
    cov (state J b h) (T.B p) (T.B q) ≤ (∑ x ∈ T.support, T.coeff x)^2 * G := by
  have hc := hJ.localConvergence hh b
  have he := tendsto_finsetSum T.support fun x _ => tendsto_finsetSum T.support fun y _ =>
    (hc.cov_limit (coord_local (p x)) (coord_local (q y))).const_mul (T.coeff x * T.coeff y)
  have hbb := hc.cov_limit (T.local_B p) (T.local_B q)
  have hh' := tendsto_nhds_unique hbb (he.congr fun Λ => (T.finite_linear J b h Λ p q).symm)
  rw [hh', sq, Finset.sum_mul_sum, Finset.sum_mul]
  have hpos (x) : 0 ≤ T.coeff x := mul_nonneg T.nonneg (sum_nonneg fun _ _ => abs_nonneg _)
  refine sum_le_sum fun x hx => ?_
  rw [Finset.sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hp x hx y hy)
    (mul_nonneg (hpos x) (hpos y))

end Tests
end LatticeGibbs
end
