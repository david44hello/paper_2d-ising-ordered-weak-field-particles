-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec3Near

import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Dual coupling and the disordered lattice limit -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Disordered

def invertCoupling (t : ℝ) := (1/2:ℝ) * Real.arsinh (Real.sinh (2*(betaC+t)))⁻¹

lemma dual_first :
    Tendsto (fun R : ℕ => (R:ℝ)*(betaDual R-betaC)) atTop (𝓝 (-1)) := by
  have h₁ : HasDerivAt (fun t => 2*(betaC+t)) 2 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add betaC).const_mul 2)
  have h₂ : HasDerivAt (fun t => Real.sinh (2*(betaC+t))) (Real.sqrt 2 * 2) 0 := by
    simpa only [add_zero,cosh_two_betaC] using! (Real.hasDerivAt_sinh _).comp 0 h₁
  have h₃ := h₂.inv (by simp [sinh_two_betaC])
  have h₄ := ((Real.hasDerivAt_arsinh _).comp 0 h₃).const_mul (1/2:ℝ)
  have h : HasDerivAt invertCoupling (-1) 0 := by
    simp only [Pi.inv_apply, Function.comp_apply,add_zero,sinh_two_betaC,
      inv_one,one_pow,div_one,one_add_one_eq_two] at h₄
    rw [show (1/2:ℝ) * ((Real.sqrt 2)⁻¹ * -(Real.sqrt 2 * 2)) = -1 by field_simp] at h₄
    exact h₄
  have he : invertCoupling 0 = betaC := by
    have he' := Real.arsinh_sinh (2*betaC)
    rw [sinh_two_betaC] at he'
    simp only [invertCoupling,add_zero,sinh_two_betaC,inv_one,he']
    ring
  have hlim : Tendsto (fun R : ℕ => (R:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine (h.tendsto_slope_zero_right.comp hlim).congr fun R => ?_
  simp only [Function.comp_apply,zero_add,inv_inv,smul_eq_mul,he]
  simp only [betaDual,invertCoupling,betaScale,Real.arsinh,one_div,add_comm]

lemma dual_nonneg (R : ℕ) : 0 ≤ betaDual R := by
  have he : betaDual R = invertCoupling (1/R) := by
    simp only [betaDual,invertCoupling,betaScale,Real.arsinh,add_comm]
  rw [he,invertCoupling]
  have hβ : 0 ≤ 2*(betaC+1/(R:ℝ)) := mul_nonneg (by norm_num) (betaScale_nonneg R)
  exact mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr
    (inv_nonneg.mpr (by simpa using Real.sinh_strictMono.monotone hβ)))

lemma pair_mono {β b : ℝ} (hb : 0 ≤ β) (hle : β ≤ b) (y : Site) :
    pairAtCoupling β y ≤ pairAtCoupling b y := by
  exact griffiths_twoPt_mono (ferro hb) (ferro (hb.trans hle))
    (fun x z => by unfold J; split <;> [exact hle; exact le_rfl]) (fun _ => le_rfl)
    (fun _ => le_rfl) .plus (0,0) y

lemma cim_first (inp : PublishedZeroFieldInputs) (m : ℝ) :
    Tendsto (fun R : ℕ => (R:ℝ)*(inp.betaCIM R m - betaC)) atTop (𝓝 (-m/2)) := by
  have hh := (inp.betaCIM_asymp m).sub_const (m/2)
  rw [zero_sub,← neg_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  field_simp
  ring

lemma cim_squeeze (inp : PublishedZeroFieldInputs) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y : Site,
      pairAtCoupling (inp.betaCIM R (2+ε)) y ≤ pairAtCoupling (betaDual R) y ∧
      pairAtCoupling (betaDual R) y ≤ pairAtCoupling (inp.betaCIM R (2-ε)) y := by
  have hlo := (cim_first inp (2+ε)).eventually_lt dual_first (by linarith)
  have hhi := dual_first.eventually_lt (cim_first inp (2-ε)) (by linarith)
  filter_upwards [hlo,hhi,eventually_ge_atTop 1] with R h1 h2 hR y
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  exact ⟨pair_mono (inp.betaCIM_nonneg _ _ hR)
      (by linarith only [le_of_mul_le_mul_left h1.le hr]) y,
    pair_mono (dual_nonneg R) (by linarith only [le_of_mul_le_mul_left h2.le hr]) y⟩

lemma pair_limit (inp : PublishedZeroFieldInputs)
    (hcont : ∀ r, 0 < r → ContinuousAt (fun m => inp.G0Full m r) 2)
    (p : ℝ × ℝ) (hp : p ≠ (0,0)) (x : ℕ → Site)
    (hx : Tendsto (fun R => latticePoint R (x R)) atTop (𝓝 p)) :
    Tendsto (fun R : ℕ => (R:ℝ)^(1/4:ℝ)*pairAtCoupling (betaDual R) (x R))
      atTop (𝓝 (inp.G0Full 2 (Real.sqrt (p.1^2+p.2^2)))) := by
  have ht := pair_limit_of_squeeze 2 0 (fun _ => 0)
    (fun R => pairAtCoupling (betaDual R)) (fun R m => pairAtCoupling (inp.betaCIM R m))
    inp.G0Full (by simp)
    hcont inp.cim_full_limit (fun _ h => cim_squeeze inp h) p hp x hx.fst_nhds hx.snd_nhds
  simpa only [zero_pow two_ne_zero,sub_zero] using ht

end IsingWeakFieldParticles.Disordered
