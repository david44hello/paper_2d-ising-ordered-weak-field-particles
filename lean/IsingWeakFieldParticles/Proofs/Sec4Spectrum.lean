-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec3Bridges
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Separating the first atom from the disordered spectrum -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
open MeasureTheory Set
open scoped Real ENNReal
namespace IsingWeakFieldParticles.Disordered

lemma kp : 1 ≤ kappa := by unfold kappa; norm_num
lemma kpos : 0 < kappa := zero_lt_one.trans_le kp

lemma kl_positive (ρ : Measure ℝ) (r : ℝ) : 0 ≤ klTransform ρ r :=
  integral_nonneg fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

lemma kl_decay {ρ : Measure ℝ} (hint : Bessel ρ) (hzero : ρ (Iic 0) = 0)
    (hl : Leading ρ) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → klTransform ρ r ≤ C * Real.exp (-kappa*r) := by
  let L := 2*M0^2/(2*Real.pi)+1
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hl.eventually (gt_mem_nhds (show 2*M0^2/(2*Real.pi) < L by unfold L; linarith)))
  let C := max (L * Real.sqrt Real.pi) (klTransform ρ 1 * Real.exp (kappa*N))
  have hL : 0 < L := by unfold L; positivity
  have hk := kpos
  refine ⟨C, (by unfold C; positivity),fun r hr => ?_⟩
  have hr' : 0 < r := by linarith
  rcases le_total N r with hnr|hnr
  · have hp := besselK0_pos (mul_pos hk hr')
    have hu := ((div_lt_iff₀ hp).mp (hN r hnr)).le
    refine hu.trans ((mul_le_mul_of_nonneg_left (besselK0_le_sqrt_exp (mul_pos hk hr')) hL.le).trans ?_)
    rw [← mul_assoc, neg_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le
      (one_le_mul_of_one_le_of_one_le kp hr))) hL.le
  · have ha : ∀ᵐ s ∂ρ, 0 < s := ae_iff.mpr (by simpa [Iic_def] using hzero)
    have hi : klTransform ρ r ≤ klTransform ρ 1 := by
      refine integral_mono_ae (hint _ hr') (hint _ one_pos) ?_
      filter_upwards [ha] with s hs
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (besselK0_anti hs (le_mul_of_one_le_right hs.le hr)) (by positivity : 0 ≤ 1/(2*Real.pi))
    refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    rw [mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right (kl_positive _ _) (Real.one_le_exp (by nlinarith))

lemma kl_split {ρ : Measure ℝ} (hint : Bessel ρ) (hzero : ρ (Iio kappa) = 0)
    {r : ℝ} (hr : 0 < r) :
    klTransform ρ r = (ρ {kappa}).toReal/(2*Real.pi)*besselK0 (kappa*r) +
      klTransform (ρ.restrict (Ioi kappa)) r := by
  let F := fun s => 1/(2*Real.pi) * besselK0 (s*r)
  have hi : Integrable F ρ := hint _ hr
  have hh : (∫ s in Ioi kappa, F s ∂ρ) + (∫ s in Iic kappa, F s ∂ρ) = ∫ s, F s ∂ρ := by
    simpa only [compl_Ioi] using integral_add_compl measurableSet_Ioi hi
  have he : (∫ s in Iic kappa, F s ∂ρ) = (ρ {kappa}).toReal * F kappa := by
    have hc : Iic kappa = Iio kappa ∪ {kappa} := by ext; simp [le_iff_lt_or_eq]
    rw [hc,setIntegral_union (by simp) (measurableSet_singleton _) hi.integrableOn hi.integrableOn,
      setIntegral_measure_zero _ hzero,zero_add,Measure.restrict_singleton,integral_smul_measure,integral_dirac,smul_eq_mul]
  rw [he] at hh
  change (∫ s, F s ∂ρ) = _ + (∫ s in Ioi kappa, F s ∂ρ)
  rw [← hh,add_comm]
  unfold F
  ring

lemma tail_finite {ρ : Measure ℝ} (hint : Bessel ρ) :
    Integrable (fun s => Real.exp (-s)/s) (ρ.restrict (Ioi kappa)) := by
  have hi := ((hint 1 one_pos).restrict (s := Ioi kappa)).const_mul (2*Real.pi*Real.exp 1)
  refine hi.mono' ((show Measurable (fun s : ℝ => Real.exp (-s)/s) by fun_prop).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs1 : 1 ≤ s := kp.trans (le_of_lt hs)
  have hsp : 0 < s := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one]
  have hp : s⁻¹ ≤ s^(-(1/2:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have he := mul_le_mul_of_nonneg_left (besselK0_ge_sqrt_exp hs1) (Real.exp_pos 1).le
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at he
  calc Real.exp (-s)/s = s⁻¹ * Real.exp (-s) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans he
    _ = _ := by field_simp

lemma tail_ratio {ρ : Measure ℝ} (hi : Bessel ρ) {b : ℝ} (hb : kappa < b)
    (hs : ρ (Iio b) = 0) :
    Tendsto (fun r => klTransform ρ r / besselK0 (kappa*r)) atTop (𝓝 0) := by
  have hk := kpos
  let C := klTransform ρ 1 * Real.exp b * Real.exp 1 * kappa^(1/2:ℝ)
  have hNN := kl_positive ρ 1
  have hC : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto (fun r : ℝ => C * (r^(1/2:ℝ) * Real.exp (-(b-kappa)*r)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (b-kappa) (by linarith)).const_mul C
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact div_nonneg (kl_positive _ _) (besselK0_pos (mul_pos hk hr)).le
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : 0 < r := by linarith
  have hupper : klTransform ρ r ≤ Real.exp (-b*(r-1)) * klTransform ρ 1 := by
    unfold klTransform
    rw [← integral_const_mul]
    refine integral_mono_ae (hi r hr0) ((hi _ one_pos).const_mul _) ?_
    have hae : ∀ᵐ s ∂ρ, b ≤ s := ae_iff.mpr (by simpa [Iio_def] using hs)
    filter_upwards [hae] with s hs'
    have hp : 0 < s := by linarith
    rw [mul_one,mul_left_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (besselK0_mul_le_exp_mul hp hr).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (besselK0_pos hp).le)
  rw [div_le_iff₀ (besselK0_pos (mul_pos hk hr0))]
  refine hupper.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (besselK0_ge_sqrt_exp (one_le_mul_of_one_le_of_one_le kp hr)) (by positivity)))
  have e : Real.exp (-(b-kappa)*r) * Real.exp (-(kappa*r)) = Real.exp (-b*(r-1)) / Real.exp b := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  unfold C
  rw [Real.rpow_neg (mul_pos hk hr0).le,Real.mul_rpow hk.le hr0.le,Real.exp_neg (1:ℝ)]
  rw [eq_div_iff (Real.exp_pos _).ne'] at e
  rw [← e]
  exact le_of_eq (by field_simp)

lemma residue {ρ : Measure ℝ} (hi : Bessel ρ) (hz : ρ (Iio kappa) = 0) (hl : Leading ρ)
    {b : ℝ} (hb : kappa < b) (hs : ρ.restrict (Ioi kappa) (Iio b) = 0) :
    (ρ {kappa}).toReal = 2*M0^2 := by
  have htail := tail_ratio (ρ := ρ.restrict (Ioi kappa)) (fun r hr => (hi r hr).restrict) hb hs
  have ht : Tendsto (fun r => klTransform ρ r / besselK0 (kappa*r)) atTop
      (𝓝 ((ρ {kappa}).toReal/(2*Real.pi))) := by
    have h := htail.const_add ((ρ {kappa}).toReal/(2*Real.pi))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [kl_split hi hz hr,add_div,mul_div_cancel_right₀ _ (besselK0_pos (mul_pos kpos hr)).ne']
  exact (div_left_inj₀ (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp (tendsto_nhds_unique ht hl)

end IsingWeakFieldParticles.Disordered
