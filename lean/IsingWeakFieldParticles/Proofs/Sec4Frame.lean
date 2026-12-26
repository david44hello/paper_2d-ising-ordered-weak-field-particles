-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4Reflect

/-! # Expressing separated observables in a common reflection frame -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Reflection

structure Frame where
  e : Equiv.Perm Site
  preserves : ∀ (β : ℝ) x y, J β (e x) (e y) = J β x y

def time : Frame := ⟨Equiv.refl _,fun _ _ _ => rfl⟩
def column : Frame := ⟨Equiv.prodComm ℤ ℤ,fun _ _ _ => by simp [J,add_comm]⟩

def Frame.thenFrame (f g : Frame) : Frame where
  e := f.e.trans g.e
  preserves β x y := (g.preserves β (f.e x) (f.e y)).trans (f.preserves β x y)

def Frame.back (f : Frame) : Frame :=
  f.thenFrame ⟨rowRef 0,by
    intro β x y
    simp only [J,rowRef,Equiv.coe_fn_mk,sub_sub_sub_cancel_left,abs_sub_comm y.1 x.1]⟩

def Frame.move (f : Frame) (k : ℤ) : Frame :=
  f.thenFrame ⟨Equiv.addLeft (-k,0),fun β => J_translate β (-k,0)⟩

def Frame.other (f : Frame) (n : ℕ) : Frame :=
  f.thenFrame ⟨rowRef (n+1),by intro β x y; simp [J,rowRef,abs_sub_comm]⟩

def Behind (f : Frame) (k : ℤ) (F : Spins → ℝ) : Prop :=
  ∀ σ τ : Spins, (∀ x : Site, (f.e x).1 ≤ k → σ x = τ x) → F σ = F τ

def Frame.past (f : Frame) (F : Spins → ℝ) (hl : Local F) (hb : Behind f 0 F) : Past where
  f σ := F (σ ∘ f.e)
  loc := hl.relabel _
  dep _ _ h := hb _ _ fun x hx => h (f.e x) hx

def mirror (β u : ℝ) (f : Frame) (F : Spins → ℝ) :=
  E β u (fun σ => F (σ ∘ f.e) * F ((σ ∘ rowRef 1) ∘ f.e))

lemma Frame.symm {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (f : Frame)
    {F : Spins → ℝ} (hl : Local F) :
    E β u (fun σ => F (σ ∘ f.e)) = E β u F :=
  state_symm (ferro hβ) (fun _ => hu) .plus f.e (f.preserves _) (fun _ => rfl) hl

lemma Frame.covariance {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u) (f : Frame)
    {F G : Spins → ℝ} (hl : Local F) (hl' : Local G) :
    cov (E β u) (fun σ => F (σ ∘ f.e)) (fun σ => G (σ ∘ f.e)) =
      cov (E β u) F G := by
  unfold cov
  rw [f.symm hβ hu hl,f.symm hβ hu hl']
  apply congrArg (fun z => z - E β u F * E β u G)
  exact f.symm hβ hu (F := fun σ => F σ * G σ) (hl.prod hl')

lemma behind_mono {f : Frame} {F : Spins → ℝ} {k m : ℤ} (h : Behind f k F) (hkm : k ≤ m) :
    Behind f m F := fun σ τ he => h σ τ fun x hx => he x (hx.trans hkm)

lemma behind_prod {f : Frame} {F G : Spins → ℝ} {k : ℤ} (h : Behind f k F) (hg : Behind f k G) :
    Behind f k (fun σ => F σ * G σ) := fun σ τ he => congrArg₂ (· * ·) (h σ τ he) (hg σ τ he)

lemma cov_frame {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    {r : ℝ} (hr : 0 < r) (hspin : SpinBound β u r)
    (f : Frame) (n : ℕ) {F G : Spins → ℝ} (hl : Local F) (hl' : Local G)
    (hp : Behind f 0 F) (hq : Behind (f.other n) 0 G)
    {B : ℝ} (hB : 0 ≤ B) (hF : mirror β u f F ≤ B) (hG : mirror β u (f.other n) G ≤ B) :
    |cov (E β u) F G| * r^n ≤ B := by
  have he := pair_decay hβ hu hr hspin (f.past _ hl hp) ((f.other n).past _ hl' hq) n hB hF hG
  have hh : (fun σ => ((f.other n).past G hl' hq).f (σ ∘ rowRef (n+1))) =
      (fun σ => G (σ ∘ f.e)) := by
    funext σ
    apply congrArg G
    funext x
    exact congrArg σ ((rowRef (n+1)).left_inv (f.e x))
  rw [hh] at he
  rw [← f.covariance hβ hu hl hl']
  exact he

lemma cov_physical {β u : ℝ} (hβ : 0 ≤ β) (hu : 0 ≤ u)
    {R : ℕ} (_hR : 1 ≤ R) {ν : ℝ} (hν : 0 < ν) (hspin : SpinBound β u (Real.exp (ν/R)))
    (f : Frame) (n : ℕ) {F G : Spins → ℝ} (hl : Local F) (hl' : Local G)
    (hp : Behind f 0 F) (hq : Behind (f.other n) 0 G)
    {B : ℝ} (hB : 0 ≤ B) (hF : mirror β u f F ≤ B) (hG : mirror β u (f.other n) G ≤ B)
    {d : ℝ} (hn : d - 2 ≤ (n:ℝ)/R) :
    |cov (E β u) F G| ≤ B * Real.exp (ν*2) * Real.exp (-ν*d) := by
  have h := cov_frame hβ hu (Real.exp_pos _) hspin f n hl hl' hp hq hB hF hG
  rw [← Real.exp_natCast_mul] at h
  rw [mul_assoc,← Real.exp_add]
  refine (le_div_iff₀ (Real.exp_pos _)).mpr h |>.trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left hn hν.le
  linarith [show (n:ℝ) * (ν/R) = ν * (n/R) by ring]

end IsingWeakFieldParticles.Reflection
