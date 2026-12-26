-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
/-!
# Factorial domination of the ordered Ising form factors

We use Witte and Forrester (1.12) and (1.14) with the even and odd variables
rescaled by the lattice modulus. Sorting both sets of coordinates bounds the
Vandermonde ratio by one matching. Summing over the possible matchings and
integrating gives a factorial rather than its square.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Real
namespace IsingWeakFieldParticles
/-! ### Critical coupling, hyperbolic helpers, and `k_lat`, `q_lat` basics -/

private lemma cosh_strictMonoOn_Ici : StrictMonoOn Real.cosh (Set.Ici (0 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn (fun x hx => by
    rw [interior_Ici] at hx
    rw [Real.deriv_cosh]
    exact Real.sinh_pos_iff.mpr hx)

private lemma one_lt_cosh_of_pos {θ : ℝ} (hθ : 0 < θ) : 1 < Real.cosh θ := by
  simpa [Real.cosh_zero] using cosh_strictMonoOn_Ici (Set.mem_Ici.mpr le_rfl) hθ.le hθ

private lemma continuous_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun x : ℝ => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

private lemma hasSum_exp_div_factorial (x : ℝ) :
    HasSum (fun j : ℕ => x ^ j / (Nat.factorial j : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  refine h.congr_fun (fun j => ?_)
  simp [div_eq_mul_inv]

private lemma ae_prod_Ioi :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
      p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Set.Ioi (0 : ℝ) := by
  rw [Measure.prod_restrict]
  exact (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    (ae_of_all _ (fun p hp => hp))

private lemma integral_Iio_zero_eq_Ioi_zero (f : ℝ → ℝ) :
    ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
  have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact neg_lt_zero.mpr hx
    · intro hy; exact ⟨-y, neg_pos.mpr hy, neg_neg y⟩
  have hinj : Set.InjOn (fun x : ℝ => -x) (Set.Ioi (0 : ℝ)) := fun _ _ _ _ h => neg_injective h
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => -t) (-1) (Set.Ioi (0 : ℝ)) x :=
    fun x _ => (hasDerivAt_id x).neg.hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj f]
  simp

private lemma Iio_union_Ioi_ae_univ :
    (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.univ : Set ℝ) := by
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ))ᶜ = {0} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff,
      not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
  rw [ae_eq_univ, hcompl]
  exact measure_singleton 0

private lemma sinh_two_betaC : Real.sinh (2 * betaC) = 1 := by
  unfold betaC
  have h1 : 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = Real.log (1 + Real.sqrt 2) := by ring
  rw [h1, Real.sinh_eq]
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  rw [Real.exp_neg, Real.exp_log hpos]
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    field_simp
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hinv]
  ring

private lemma cosh_two_betaC : Real.cosh (2 * betaC) = Real.sqrt 2 := by
  have hsq : Real.cosh (2 * betaC) ^ 2 = 2 := by
    have h := Real.cosh_sq_sub_sinh_sq (2 * betaC)
    rw [sinh_two_betaC] at h
    linarith
  have hpos : 0 ≤ Real.cosh (2 * betaC) := (Real.cosh_pos _).le
  rw [← Real.sqrt_sq hpos, hsq]

private lemma kLat_pos_lt_one {R : ℕ} (hR : 1 ≤ R) : 0 < kLat R ∧ kLat R < 1 := by
  unfold kLat betaScale
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hlt : 2 * betaC < 2 * (betaC + 1 / (R : ℝ)) := by
    have : (0 : ℝ) < 1 / (R : ℝ) := by positivity
    linarith
  have hsinh_gt1 : 1 < Real.sinh (2 * (betaC + 1 / (R : ℝ))) :=
    calc (1 : ℝ) = Real.sinh (2 * betaC) := sinh_two_betaC.symm
      _ < Real.sinh (2 * (betaC + 1 / (R : ℝ))) := Real.sinh_strictMono hlt
  have hinv_pos : 0 < (Real.sinh (2 * (betaC + 1 / (R : ℝ))))⁻¹ :=
    inv_pos.mpr (by linarith)
  have hinv_lt1 : (Real.sinh (2 * (betaC + 1 / (R : ℝ))))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hsinh_gt1
  exact ⟨sq_pos_of_pos hinv_pos, by nlinarith⟩

private lemma qLat_pos {R : ℕ} (hR : 1 ≤ R) {z : ℝ} (hz0 : 0 < z) (hzk : z < kLat R) :
    0 < qLat R z := by
  have hk := kLat_pos_lt_one hR
  unfold qLat
  have h1 : 0 < 1 - kLat R * z := by nlinarith
  have h2 : 0 < kLat R / z - 1 := by
    rw [sub_pos, one_lt_div hz0]; exact hzk
  exact mul_pos h1 h2

private lemma aScale_pos {R : ℕ} (hR : 1 ≤ R) : 0 < aScale R := by
  unfold aScale
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  positivity

private lemma kappaR_pos {R : ℕ} (hR : 1 ≤ R) : 0 < kappaR R := by
  unfold kappaR
  have ha := aScale_pos hR
  have hk := kLat_pos_lt_one hR
  have hlog : 0 < Real.log (1 / kLat R) := Real.log_pos (by rw [one_lt_div hk.1]; exact hk.2)
  positivity

private lemma exp_neg_aScale_kappaR {R : ℕ} (hR : 1 ≤ R) :
    Real.exp (-aScale R * kappaR R) = kLat R := by
  have ha := aScale_pos hR
  have hk := kLat_pos_lt_one hR
  unfold kappaR
  have hlog_inv : Real.log (1 / kLat R) = -Real.log (kLat R) := by
    rw [one_div, Real.log_inv]
  have hmul : -aScale R * (1 / aScale R * Real.log (1 / kLat R)) = Real.log (kLat R) := by
    rw [hlog_inv]
    field_simp [ha.ne']
  rw [hmul, Real.exp_log hk.1]

private lemma integrable_sqrt_qLat_mul_pow {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    IntegrableOn (fun z : ℝ => Real.sqrt (qLat R z) * z ^ N) (Set.Ioo 0 (kLat R)) volume := by
  have hk := kLat_pos_lt_one hR
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := kLat R ^ N)) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold qLat; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z hz => ?_))
    have hz0 : 0 < z := hz.1
    have hzk : z < kLat R := hz.2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hz0.le _))]
    have hq_le : qLat R z ≤ kLat R / z := by
      unfold qLat
      have h1 : 1 - kLat R * z ≤ 1 := by nlinarith
      have h2 : 0 ≤ kLat R / z - 1 := by rw [sub_nonneg, one_le_div hz0]; exact hzk.le
      calc (1 - kLat R * z) * (kLat R / z - 1) ≤ 1 * (kLat R / z - 1) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ ≤ kLat R / z := by linarith
    have hsqrt_le : Real.sqrt (qLat R z) * z ≤ kLat R := by
      calc Real.sqrt (qLat R z) * z
          ≤ Real.sqrt (kLat R / z) * z :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq_le) hz0.le
        _ = Real.sqrt (kLat R * z) := by
            rw [Real.sqrt_div hk.1.le, Real.sqrt_mul hk.1.le]
            have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz0).ne'
            have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0.le
            field_simp [hsz]; rw [hsq]
        _ ≤ Real.sqrt (kLat R * kLat R) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hzk.le hk.1.le)
        _ = kLat R := Real.sqrt_mul_self hk.1.le
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [pow_succ, pow_succ]
    have hpow : z ^ m ≤ kLat R ^ m := pow_le_pow_left₀ hz0.le hzk.le m
    calc Real.sqrt (qLat R z) * (z ^ m * z)
        = z ^ m * (Real.sqrt (qLat R z) * z) := by ring
      _ ≤ kLat R ^ m * kLat R :=
          mul_le_mul hpow hsqrt_le (mul_nonneg (Real.sqrt_nonneg _) hz0.le) (pow_nonneg hk.1.le _)

private lemma integrable_inv_sqrt_qLat_mul_pow {R N : ℕ} (hR : 1 ≤ R) :
    IntegrableOn (fun z : ℝ => (Real.sqrt (qLat R z))⁻¹ * z ^ N) (Set.Ioo 0 (kLat R)) volume := by
  have hk := kLat_pos_lt_one hR
  set C : ℝ := kLat R ^ N / Real.sqrt (1 - kLat R ^ 2)
  have h1k2 : 0 < 1 - kLat R ^ 2 := by nlinarith
  have hint_dom : IntegrableOn (fun z : ℝ => C * (kLat R - z) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo 0 (kLat R)) volume := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (kLat R) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun z : ℝ => (kLat R - z) ^ (-(1 / 2 : ℝ))) volume 0 (kLat R) := by
      simpa using (h1.comp_sub_left (kLat R)).symm
    have h3 : IntegrableOn (fun z : ℝ => (kLat R - z) ^ (-(1 / 2 : ℝ)))
        (Set.Ioc 0 (kLat R)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hk.1.le).mp h2
    exact (h3.mono_set Set.Ioo_subset_Ioc_self).const_mul C
  refine Integrable.mono' hint_dom ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold qLat; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z hz => ?_))
    have hz0 : 0 < z := hz.1
    have hzk : z < kLat R := hz.2
    have hkz_pos : 0 < kLat R - z := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg hz0.le _))]
    have hq_ge : (1 - kLat R ^ 2) * (kLat R - z) / kLat R ≤ qLat R z := by
      unfold qLat
      have h1 : 1 - kLat R ^ 2 ≤ 1 - kLat R * z := by nlinarith
      have h2 : (kLat R - z) / kLat R ≤ kLat R / z - 1 := by
        rw [show kLat R / z - 1 = (kLat R - z) / z by field_simp [hz0.ne']]
        exact div_le_div_of_nonneg_left hkz_pos.le hz0 hzk.le
      have h3 : 0 ≤ (kLat R - z) / kLat R := div_nonneg hkz_pos.le hk.1.le
      calc (1 - kLat R ^ 2) * (kLat R - z) / kLat R
          = (1 - kLat R ^ 2) * ((kLat R - z) / kLat R) := by ring
        _ ≤ (1 - kLat R * z) * (kLat R / z - 1) := mul_le_mul h1 h2 h3 (by nlinarith)
    have hinv_le : (Real.sqrt (qLat R z))⁻¹ ≤
        Real.sqrt (kLat R) / (Real.sqrt (1 - kLat R ^ 2) * Real.sqrt (kLat R - z)) := by
      have hpos_lhs : 0 < Real.sqrt ((1 - kLat R ^ 2) * (kLat R - z) / kLat R) :=
        Real.sqrt_pos.mpr (div_pos (mul_pos h1k2 hkz_pos) hk.1)
      have hle := inv_anti₀ hpos_lhs (Real.sqrt_le_sqrt hq_ge)
      have hrew : (Real.sqrt ((1 - kLat R ^ 2) * (kLat R - z) / kLat R))⁻¹ =
          Real.sqrt (kLat R) / (Real.sqrt (1 - kLat R ^ 2) * Real.sqrt (kLat R - z)) := by
        rw [Real.sqrt_div (mul_nonneg h1k2.le hkz_pos.le), Real.sqrt_mul h1k2.le, inv_div]
      rwa [hrew] at hle
    have hsqrt_k_le : Real.sqrt (kLat R) ≤ 1 := by
      calc Real.sqrt (kLat R) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hk.2.le
        _ = 1 := Real.sqrt_one
    have hpow_le : z ^ N ≤ kLat R ^ N := pow_le_pow_left₀ hz0.le hzk.le N
    have hkz_rpow : (Real.sqrt (kLat R - z))⁻¹ = (kLat R - z) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hkz_pos.le]
    calc (Real.sqrt (qLat R z))⁻¹ * z ^ N
        ≤ (Real.sqrt (kLat R) / (Real.sqrt (1 - kLat R ^ 2) * Real.sqrt (kLat R - z))) * kLat R ^ N :=
          mul_le_mul hinv_le hpow_le (pow_nonneg hz0.le _) (by positivity)
      _ ≤ (1 / (Real.sqrt (1 - kLat R ^ 2) * Real.sqrt (kLat R - z))) * kLat R ^ N := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hk.1.le _)
          exact div_le_div_of_nonneg_right hsqrt_k_le (by positivity)
      _ = C * (kLat R - z) ^ (-(1 / 2 : ℝ)) := by
          dsimp [C]; rw [← hkz_rpow]; ring

private lemma e1Diag_tendsto_zero {R : ℕ} (hR : 1 ≤ R) :
    Tendsto (fun N : ℕ => e1Diag R N) atTop (𝓝 0) := by
  have hk := kLat_pos_lt_one hR
  set μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (kLat R))
  have hint_z1 : Integrable (fun z => Real.sqrt (qLat R z) * z) μ := by
    have h := integrable_sqrt_qLat_mul_pow (N := 1) hR le_rfl
    simpa [IntegrableOn, μ] using h
  have hint_z'1 : Integrable (fun z' => (Real.sqrt (qLat R z'))⁻¹ * z') μ := by
    have h := integrable_inv_sqrt_qLat_mul_pow (N := 1) hR
    simpa [IntegrableOn, μ] using h
  set C : ℝ := (1 / Real.pi ^ 2) * ((1 - kLat R ^ 2) ^ 2)⁻¹ *
    (∫ z, Real.sqrt (qLat R z) * z ∂μ) * (∫ z', (Real.sqrt (qLat R z'))⁻¹ * z' ∂μ)
  have hbound : ∀ N : ℕ, 1 ≤ N → 0 ≤ e1Diag R N ∧ e1Diag R N ≤ C * (kLat R ^ 2) ^ (N - 1) := by
    intro N hN
    have hnn : 0 ≤ e1Diag R N := by
      unfold e1Diag
      refine mul_nonneg (by positivity) ?_
      refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z hz => ?_)))
      refine integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z' hz' => ?_)))
      have hzz : 0 ≤ z * z' := mul_nonneg hz.1.le hz'.1.le
      positivity
    refine ⟨hnn, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    simp only [Nat.add_sub_cancel]
    have h1k2 : 0 < (1 - kLat R ^ 2) ^ 2 := by
      have hpos1 : 0 < 1 - kLat R ^ 2 := by nlinarith
      positivity
    have hpt : ∀ z ∈ Set.Ioo (0 : ℝ) (kLat R), ∀ z' ∈ Set.Ioo (0 : ℝ) (kLat R),
        Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2) ≤
          ((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m *
            (Real.sqrt (qLat R z) * z) * ((Real.sqrt (qLat R z'))⁻¹ * z') := by
      intro z hz z' hz'
      rw [Real.sqrt_div (qLat_pos hR hz.1 hz.2).le, div_eq_mul_inv, pow_succ]
      have hzz_le : (z * z') ^ m ≤ (kLat R ^ 2) ^ m :=
        pow_le_pow_left₀ (mul_nonneg hz.1.le hz'.1.le) (by nlinarith [hz.1, hz.2, hz'.1, hz'.2]) m
      have hinv : ((1 - z * z') ^ 2)⁻¹ ≤ ((1 - kLat R ^ 2) ^ 2)⁻¹ :=
        inv_anti₀ h1k2 (by
          have hpos1 : 0 < 1 - kLat R ^ 2 := by nlinarith
          have hzzk : z * z' ≤ kLat R ^ 2 := by nlinarith [hz.1, hz.2, hz'.1, hz'.2]
          nlinarith)
      have hprod_le : (z * z') ^ m * ((1 - z * z') ^ 2)⁻¹ ≤ (kLat R ^ 2) ^ m * ((1 - kLat R ^ 2) ^ 2)⁻¹ :=
        mul_le_mul hzz_le hinv (by positivity) (pow_nonneg (sq_nonneg _) _)
      have hfac_nn : 0 ≤ Real.sqrt (qLat R z) * (Real.sqrt (qLat R z'))⁻¹ * (z * z') := by
        have := hz.1.le; have := hz'.1.le; positivity
      calc Real.sqrt (qLat R z) * (Real.sqrt (qLat R z'))⁻¹ * ((z * z') ^ m * (z * z') / (1 - z * z') ^ 2)
          = (Real.sqrt (qLat R z) * (Real.sqrt (qLat R z'))⁻¹ * (z * z')) * ((z * z') ^ m * ((1 - z * z') ^ 2)⁻¹) := by
            ring
        _ ≤ (Real.sqrt (qLat R z) * (Real.sqrt (qLat R z'))⁻¹ * (z * z')) * ((kLat R ^ 2) ^ m * ((1 - kLat R ^ 2) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hprod_le hfac_nn
        _ = ((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m * (Real.sqrt (qLat R z) * z) * ((Real.sqrt (qLat R z'))⁻¹ * z') := by
            ring
    have hint_in : ∀ z ∈ Set.Ioo (0 : ℝ) (kLat R),
        Integrable (fun z' => Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2)) μ := by
      intro z hz
      refine Integrable.mono' (hint_z'1.const_mul (((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m * (Real.sqrt (qLat R z) * z))) ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_; unfold qLat; fun_prop
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z' hz' => ?_))
        have hzz : 0 ≤ z * z' := mul_nonneg hz.1.le hz'.1.le
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt z hz z' hz'
    have hinner_le : ∀ z ∈ Set.Ioo (0 : ℝ) (kLat R),
        (∫ z', Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2) ∂μ) ≤
          ((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m * (Real.sqrt (qLat R z) * z) *
            (∫ z', (Real.sqrt (qLat R z'))⁻¹ * z' ∂μ) := by
      intro z hz
      rw [← integral_const_mul]
      exact integral_mono_ae (hint_in z hz) (hint_z'1.const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z' hz' => hpt z hz z' hz')))
    have hint_out : Integrable (fun z => ∫ z', Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2) ∂μ) μ := by
      refine Integrable.mono' (hint_z1.const_mul (((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m *
          (∫ z', (Real.sqrt (qLat R z'))⁻¹ * z' ∂μ))) ?_ ?_
      · have hsm : StronglyMeasurable (fun p : ℝ × ℝ =>
            Real.sqrt (qLat R p.1 / qLat R p.2) * ((p.1 * p.2) ^ (m + 1) / (1 - p.1 * p.2) ^ 2)) :=
          (by unfold qLat; fun_prop : Measurable _).stronglyMeasurable
        exact (hsm.integral_prod_right' (ν := μ)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z hz => ?_))
        have hnn_in : 0 ≤ ∫ z', Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2) ∂μ :=
          integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z' hz' => by
            have := mul_nonneg hz.1.le hz'.1.le; positivity)))
        rw [Real.norm_of_nonneg hnn_in]
        linarith [hinner_le z hz]
    have houter_le : (∫ z, (∫ z', Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2) ∂μ) ∂μ) ≤
        ((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m *
          (∫ z, Real.sqrt (qLat R z) * z ∂μ) * (∫ z', (Real.sqrt (qLat R z'))⁻¹ * z' ∂μ) := by
      have h1 := integral_mono_ae hint_out
        (hint_z1.const_mul (((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m * (∫ z', (Real.sqrt (qLat R z'))⁻¹ * z' ∂μ)))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fun z hz => by linarith [hinner_le z hz])))
      rw [integral_const_mul] at h1
      linarith
    unfold e1Diag
    calc (1 / Real.pi ^ 2) * ∫ z, (∫ z', Real.sqrt (qLat R z / qLat R z') * ((z * z') ^ (m + 1) / (1 - z * z') ^ 2) ∂μ) ∂μ
        ≤ (1 / Real.pi ^ 2) * (((1 - kLat R ^ 2) ^ 2)⁻¹ * (kLat R ^ 2) ^ m *
            (∫ z, Real.sqrt (qLat R z) * z ∂μ) * (∫ z', (Real.sqrt (qLat R z'))⁻¹ * z' ∂μ)) :=
          mul_le_mul_of_nonneg_left houter_le (by positivity)
      _ = C * (kLat R ^ 2) ^ m := by dsimp [C]; ring
  have hk2_lt1 : kLat R ^ 2 < 1 := by nlinarith
  have htend_rhs : Tendsto (fun N : ℕ => C * (kLat R ^ 2) ^ (N - 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => (kLat R ^ 2) ^ (N - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hk2_lt1).comp
        (tendsto_sub_atTop_nat 1)
    simpa using hpow.const_mul C
  exact squeeze_zero' (eventually_atTop.mpr ⟨1, fun N hN => (hbound N hN).1⟩)
    (eventually_atTop.mpr ⟨1, fun N hN => (hbound N hN).2⟩) htend_rhs

namespace FormFactor
variable {p : ℕ}

lemma vand_perm (x : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    vandSq (x ∘ σ) = vandSq x := by
  unfold vandSq
  conv_rhs => rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.prod_comp σ]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

lemma cross_perm (x y : Fin p → ℝ) (σ τ : Equiv.Perm (Fin p)) :
    cross (x ∘ σ) (y ∘ τ) = cross x y := by
  unfold cross
  conv_rhs => rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.prod_comp τ]
  rfl

lemma body_perm (A B : ℝ → ℝ) (x y : Fin p → ℝ) (σ τ : Equiv.Perm (Fin p)) :
    body A B (x ∘ σ) (y ∘ τ) = body A B x y := by
  unfold body
  rw [vand_perm, vand_perm, cross_perm]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i => A (x i)), Equiv.prod_comp τ (fun i => B (y i))]

private lemma nonneg_gap (x : Fin p → ℝ) : 0 ≤ vandSq x := by
  unfold vandSq
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  split <;> positivity

private lemma sorted_gap {x y : Fin p → ℝ} (hx : Monotone x) (hy : Monotone y)
    (h : ∀ i j, 0 < 1 - x i * y j) :
    vandSq x * vandSq y * (∏ i, (1 - x i * y i)) ^ 2 ≤ cross x y ^ 2 := by
  have he : cross x y ^ 2 = ∏ i, ∏ j, ((1 - x i * y j) * (1 - x j * y i)) := by
    simp_rw [Finset.prod_mul_distrib]
    rw [sq, Finset.prod_comm (f := fun i j => 1 - x j * y i)]
    rfl
  rw [he, vandSq, vandSq, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => ?_)
      (Finset.prod_nonneg fun j _ => ?_)) (sq_nonneg _) <;> split <;> positivity
  rw [← Finset.prod_mul_distrib, ← Fintype.prod_ite_eq i (fun j => (1 - x i * y j) ^ 2),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · split <;> positivity
  by_cases hij : i = j
  · subst j; simp [sq]
  simp only [ite_eq_right hij, mul_one]
  have hp := mul_pos (h i i) (h j j)
  rcases le_total i j with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (hx hle)), abs_of_nonpos (sub_nonpos.mpr (hy hle))]
    nlinarith only [hp]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hx hle)), abs_of_nonneg (sub_nonneg.mpr (hy hle))]
    nlinarith only [hp]

lemma body_le_sorted {x y : Fin p → ℝ} (hx : Monotone x) (hy : Monotone y)
    {A B : ℝ → ℝ} (ha : ∀ i, 0 ≤ A (x i)) (hb : ∀ i, 0 ≤ B (y i))
    (h : ∀ i j, 0 < 1 - x i * y j) :
    body A B x y ≤ ∏ i, single A B (x i) (y i) := by
  have hd : 0 < cross x y :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => h i j
  have hm : 0 < ∏ i, (1 - x i * y i) := Finset.prod_pos fun i _ => h i i
  unfold body single
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, div_eq_mul_inv
    ((∏ i, A (x i)) * ∏ i, B (y i))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Finset.prod_nonneg fun i _ => ha i)
    (Finset.prod_nonneg fun i _ => hb i))
  rw [← one_div, div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hm), one_mul]
  exact sorted_gap hx hy h

lemma match_bound {x y : Fin p → ℝ} {A B : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ A (x i)) (hb : ∀ i, 0 ≤ B (y i)) (h : ∀ i j, 0 < 1 - x i * y j) :
    body A B x y ≤ ∑ σ : Equiv.Perm (Fin p), ∏ i, single A B (x (σ i)) (y i) := by
  let σ := Tuple.sort x
  let τ := Tuple.sort y
  let matching := τ.symm.trans σ
  have hm := body_le_sorted (Tuple.monotone_sort x) (Tuple.monotone_sort y)
    (A := A) (B := B) (fun i => ha (σ i)) (fun i => hb (τ i)) (fun i j => h (σ i) (τ j))
  rw [body_perm] at hm
  refine hm.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun ρ : Equiv.Perm (Fin p) => ∏ i, single A B (x (ρ i)) (y i))
    (fun ρ _ => Finset.prod_nonneg fun i _ =>
      div_nonneg (mul_nonneg (ha _) (hb _)) (sq_nonneg _)) (Finset.mem_univ matching)))
  rw [← Equiv.prod_comp τ (fun i => single A B (x (matching i)) (y i))]
  simp [matching,σ,τ]

lemma cube_ae {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℝ → Prop} (h : ∀ᵐ z ∂μ, P z) (p : ℕ) :
    ∀ᵐ x ∂cube μ p, ∀ i : Fin p, P (x i) :=
  ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin p => μ) i).ae h

lemma body_nonneg {x y : Fin p → ℝ} {A B : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ A (x i)) (hb : ∀ i, 0 ≤ B (y i)) :
    0 ≤ body A B x y :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => ha i) (Finset.prod_nonneg fun i _ => hb i))
    (div_nonneg (mul_nonneg (nonneg_gap _) (nonneg_gap _)) (sq_nonneg _))

lemma inner_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (A B : ℝ → ℝ)
    (x : Fin p → ℝ) (ha : ∀ i, 0 ≤ A (x i)) (hb : ∀ᵐ z ∂μ, 0 ≤ B z)
    (hd : ∀ i, ∀ᵐ z ∂μ, 0 < 1 - x i * z)
    (hi : ∀ i, Integrable (single A B (x i)) μ) :
    (∫ y, body A B x y ∂cube μ p) ≤ (Nat.factorial p : ℝ) *
      ∏ i, ∫ z, single A B (x i) z ∂μ := by
  let F (σ : Equiv.Perm (Fin p)) (y : Fin p → ℝ) := ∏ i, single A B (x (σ i)) (y i)
  have hF (σ) : Integrable (F σ) (cube μ p) :=
    Integrable.fintype_prod (f := fun i => single A B (x (σ i))) (fun i => hi (σ i))
  have hval (σ) : (∫ y, F σ y ∂cube μ p) = ∏ i, ∫ z, single A B (x i) z ∂μ :=
    (integral_fintype_prod_eq_prod (μ := fun _ => μ)
      (fun i => single A B (x (σ i)))).trans
        (Equiv.prod_comp σ fun i => ∫ z, single A B (x i) z ∂μ)
  calc
    _ ≤ ∫ y, ∑ σ, F σ y ∂cube μ p := by
      apply integral_mono_of_nonneg _ (integrable_finsetSum _ (fun σ _ => hF σ))
      · filter_upwards [cube_ae hb p, ae_all_iff.mpr (fun i => cube_ae (hd i) p)] with y hy hd'
        exact match_bound ha hy hd'
      · filter_upwards [cube_ae hb p] with y hy
        exact body_nonneg ha hy
    _ = _ := by
      rw [integral_finsetSum _ (fun σ _ => hF σ)]
      simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem integral_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (p : ℕ) (A B : ℝ → ℝ)
    (ha : ∀ᵐ z ∂μ, 0 ≤ A z) (hb : ∀ᵐ z ∂μ, 0 ≤ B z)
    (hd : ∀ᵐ z ∂μ, ∀ᵐ w ∂μ, 0 < 1 - z * w)
    (hi : ∀ᵐ z ∂μ, Integrable (single A B z) μ)
    (ho : Integrable (fun z => ∫ w, single A B z w ∂μ) μ) :
    (∫ x, ∫ y, body A B x y ∂cube μ p ∂cube μ p) ∈
      Icc 0 ((Nat.factorial p : ℝ) * (∫ z, ∫ w, single A B z w ∂μ ∂μ)^p) := by
  have hnn : ∀ᵐ x ∂cube μ p, 0 ≤ ∫ y, body A B x y ∂cube μ p := by
    filter_upwards [cube_ae ha p] with x hx
    exact integral_nonneg_of_ae ((cube_ae hb p).mono fun y hy => body_nonneg hx hy)
  refine ⟨integral_nonneg_of_ae hnn, ?_⟩
  have hprod : Integrable (fun x : Fin p → ℝ => ∏ i, ∫ w, single A B (x i) w ∂μ) (cube μ p) :=
    Integrable.fintype_prod (f := fun _ z => ∫ w, single A B z w ∂μ) (fun _ => ho)
  calc
    _ ≤ ∫ x, (Nat.factorial p : ℝ) * ∏ i, ∫ w, single A B (x i) w ∂μ ∂cube μ p := by
      refine integral_mono_of_nonneg hnn (hprod.const_mul _) ?_
      filter_upwards [cube_ae ha p, cube_ae hd p, cube_ae hi p] with x hx hdx hix
      exact inner_bound A B x hx hb hdx hix
    _ = _ := by
      rw [integral_const_mul, cube, integral_fintype_prod_eq_pow (fun z => ∫ w, single A B z w ∂μ),
        Fintype.card_fin]

lemma first_integral {μ : Measure ℝ} [IsFiniteMeasure μ] (A B : ℝ → ℝ) :
    (∫ x, ∫ y, body A B x y ∂cube μ 1 ∂cube μ 1) = ∫ z, ∫ w, single A B z w ∂μ ∂μ := by
  have h (x y : Fin 1 → ℝ) : body A B x y = ∏ i, single A B (x i) (y i) := by
    simp [body, single, vandSq, cross, div_eq_mul_inv]
  have h1 (x : Fin 1 → ℝ) :
      (∫ y, body A B x y ∂cube μ 1) = ∏ i, ∫ w, single A B (x i) w ∂μ := by
    simp_rw [h]
    exact integral_fintype_prod_eq_prod (μ := fun _ => μ) (fun i => single A B (x i))
  simp_rw [h1]
  rw [cube, integral_fintype_prod_eq_pow (fun z => ∫ w, single A B z w ∂μ),
    Fintype.card_fin, pow_one]

private lemma single_integrable {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    let μ := volume.restrict (Ioo (0 : ℝ) (kLat R))
    let A := fun z => Real.sqrt (qLat R z) * z ^ N
    let B := fun z => (Real.sqrt (qLat R z))⁻¹ * z ^ N
    Integrable (Function.uncurry (single A B)) (μ.prod μ) := by
  intro μ A B
  have hk := kLat_pos_lt_one hR
  have hpos : 0 < (1 - kLat R ^ 2) := by nlinarith
  have ha : Integrable A μ := integrable_sqrt_qLat_mul_pow hR hN
  have hb : Integrable B μ := integrable_inv_sqrt_qLat_mul_pow hR
  refine ((ha.mul_prod hb).div_const ((1 - kLat R ^ 2) ^ 2)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry single A B qLat
    fun_prop
  · have hm : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) (kLat R) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
      Measure.quasiMeasurePreserving_snd.ae hm] with z hz hw
    have hzw : z.1 * z.2 ≤ kLat R ^ 2 := by nlinarith [hz.1,hz.2,hw.1,hw.2]
    have hnn : 0 ≤ A z.1 * B z.2 := by
      have := hz.1
      have := hw.1
      unfold A B
      positivity
    unfold Function.uncurry single
    rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg _))]
    exact div_le_div_of_nonneg_left hnn (sq_pos_of_pos hpos)
      (pow_le_pow_left₀ hpos.le (sub_le_sub_left hzw _) 2)

private lemma single_value {R N : ℕ} (hR : 1 ≤ R) :
    let μ := volume.restrict (Ioo (0 : ℝ) (kLat R))
    let A := fun z => Real.sqrt (qLat R z) * z ^ N
    let B := fun z => (Real.sqrt (qLat R z))⁻¹ * z ^ N
    (1 / Real.pi ^ 2) * (∫ z, ∫ w, single A B z w ∂μ ∂μ) = e1Diag R N := by
  intro μ A B
  unfold e1Diag
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [single,A,B]
  rw [Real.sqrt_div (qLat_pos hR hz.1 hz.2).le, mul_pow]
  ring

theorem term_one {R N : ℕ} (hR : 1 ≤ R) : term R N 1 = e1Diag R N := by
  simp only [term, one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, one_pow, div_one]
  rw [first_integral]
  exact single_value hR

theorem term_bound {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) (p : ℕ) :
    0 ≤ term R N p ∧ term R N p ≤ e1Diag R N ^ p / (Nat.factorial p : ℝ) := by
  by_cases hp : p = 0
  · subst p; simp [term]
  let μ := volume.restrict (Ioo (0 : ℝ) (kLat R))
  have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioo]⟩
  let A := fun z => Real.sqrt (qLat R z) * z ^ N
  let B := fun z => (Real.sqrt (qLat R z))⁻¹ * z ^ N
  have hm : ∀ᵐ z ∂μ, z ∈ Ioo (0 : ℝ) (kLat R) := ae_restrict_mem measurableSet_Ioo
  have ha : ∀ᵐ z ∂μ, 0 ≤ A z := hm.mono fun z hz => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hz.1.le _)
  have hb : ∀ᵐ z ∂μ, 0 ≤ B z := hm.mono fun z hz =>
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg hz.1.le _)
  have hd : ∀ᵐ z ∂μ, ∀ᵐ w ∂μ, 0 < 1 - z * w := by
    have hk := kLat_pos_lt_one hR
    filter_upwards [hm] with z hz
    filter_upwards [hm] with w hw
    nlinarith [hz.1,hz.2,hw.1,hw.2]
  have hi : Integrable (Function.uncurry (single A B)) (μ.prod μ) := single_integrable hR hN
  have h := integral_bound p A B ha hb hd
    ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1 hi.integral_prod_left
  have hfac : 0 < (Nat.factorial p : ℝ) := by positivity
  rw [term, ite_eq_right hp]
  refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left h.2 (by positivity :
    0 ≤ (1 / Real.pi ^ 2) ^ p / (Nat.factorial p : ℝ) ^ 2)).trans ?_
  rw [← single_value (N := N) hR, mul_pow]
  dsimp [A,B,μ]
  exact le_of_eq (by field_simp)



lemma term_summable {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    Summable (term R N) :=
  Summable.of_nonneg_of_le (fun p => (term_bound hR hN p).1)
    (fun p => (term_bound hR hN p).2) (hasSum_exp_div_factorial _).summable

lemma series_bound {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    1 + ∑' j, term R N j ∈ Icc 1 (Real.exp (e1Diag R N)) := by
  refine ⟨le_add_of_nonneg_right (tsum_nonneg fun j => (term_bound hR hN j).1), ?_⟩
  have h0 : HasSum (fun j : ℕ => if j = 0 then (1 : ℝ) else (0 : ℝ)) 1 :=
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun (fun j => by by_cases hj : j = 0 <;> simp [hj])
  have hl := h0.add (term_summable hR hN).hasSum
  refine hasSum_le ?_ hl (hasSum_exp_div_factorial _)
  intro j
  by_cases hj : j = 0
  · subst j; simp [term]
  · simpa [hj] using (term_bound hR hN j).2

/-- Given the published low-temperature expansion of the uncentered pair,
clustering identifies the prefactor. The bounds above give convergence to one
for the normalized two-point function. -/
theorem diagonal_expansion {R : ℕ} (hR : 1 ≤ R)
    (hc : Tendsto (fun N : ℕ => cov0Lat R (N,N)) atTop (𝓝 0))
    (hw : ∀ N : ℕ, 1 ≤ N → twoPt0Lat R (N,N) =
      (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) * (1 + ∑' j, term R N j))
    {N : ℕ} (hN : 1 ≤ N) :
    m0Lat R ^ 2 = (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) ∧
    ∃ e : ℕ → ℝ, e 0 = 0 ∧ e 1 = e1Diag R N ∧
      (∀ j : ℕ, 1 ≤ j → 0 ≤ e j ∧ e j ≤ e1Diag R N ^ j / (Nat.factorial j : ℝ)) ∧
      Summable e ∧ cov0Lat R (N,N) = m0Lat R ^ 2 * ∑' j : ℕ, e j := by
  have ht : Tendsto (fun M : ℕ => Real.exp (e1Diag R M)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (e1Diag_tendsto_zero hR)
  have hlim : Tendsto (fun M : ℕ => 1 + ∑' j, term R M j) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (eventually_atTop.mpr ⟨1,fun _ h => (series_bound hR h).1⟩)
      (eventually_atTop.mpr ⟨1,fun _ h => (series_bound hR h).2⟩)
  have hpair := hlim.const_mul ((1 - kLat R ^ 2) ^ (1 / 4 : ℝ))
  rw [mul_one] at hpair
  have htwo : Tendsto (fun M : ℕ => twoPt0Lat R (M,M)) atTop
      (𝓝 ((1 - kLat R ^ 2) ^ (1 / 4 : ℝ))) :=
    hpair.congr' (eventually_atTop.mpr ⟨1,fun M h => (hw M h).symm⟩)
  have hcov : Tendsto (fun M : ℕ => cov0Lat R (M,M)) atTop
      (𝓝 ((1 - kLat R ^ 2) ^ (1 / 4 : ℝ) - m0Lat R ^ 2)) := by
    simpa [cov0Lat_def] using htwo.sub tendsto_const_nhds
  have heq := (sub_eq_zero.mp (tendsto_nhds_unique hcov hc)).symm
  refine ⟨heq,term R N,by simp [term],term_one hR,fun j _ => term_bound hR hN j,
    term_summable hR hN,?_⟩
  rw [cov0Lat_def,hw N hN,← heq]
  ring




end FormFactor

/-- **Lemma 2.3 (`zero:diag`):** For `R ≥ 1` and `N ≥ 1`, `m_{R,0}^2 = (1 - k_lat^2)^{1/4}` and
`γ_N = m_{R,0}^2 ∑_{j≥1} e_j(N)` with `0 ≤ e_j(N) ≤ e_1(N)^j / j!` and `e_1(N) = e1Diag R N`. -/
theorem lem_2_3 (inp : PublishedZeroFieldInputs) (R N : ℕ) (hR : 1 ≤ R) (hN : 1 ≤ N) :
    m0Lat R ^ 2 = (1 - kLat R ^ 2) ^ (1 / 4 : ℝ) ∧
    ∃ e : ℕ → ℝ,
      e 0 = 0 ∧
      e 1 = e1Diag R N ∧
      (∀ j : ℕ, 1 ≤ j → 0 ≤ e j ∧ e j ≤ e1Diag R N ^ j / (Nat.factorial j : ℝ)) ∧
      Summable e ∧
      cov0Lat R (N, N) = m0Lat R ^ 2 * ∑' j : ℕ, e j :=
  FormFactor.diagonal_expansion hR (inp.cov0Lat_diag_tendsto_zero R hR)
    (inp.low_temperature_expansion R hR) hN

end IsingWeakFieldParticles
