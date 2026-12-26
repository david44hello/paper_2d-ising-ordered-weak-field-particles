-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.Sec3Breakup
public import IsingWeakFieldParticles.Proofs.Sec4TrialField
public import PartTwoCore.Fibers.Trial

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 4.3–4.4: Spectral Min–Max Lemma and Particle Counting / Airy Upper Bounds

Proves Lemma 4.5 (`trial:minmax`) and Theorem 4.1 (`trial:main`, parts (i) and (ii)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real InnerProductSpace ContDiff FourierTransform

namespace IsingWeakFieldParticles

/-! ### Part 1: Dispersion Lipschitz Bound, Spectral Subspace Monotonicity, and Lemma 4.5 -/

/-- Uniform Lipschitz bound on the exponential relativistic dispersion:
`|e^{-√(s^2 + P^2)} - e^{-s}| ≤ |P|` for all `s ≥ 0` and `P : ℝ`. -/
theorem abs_exp_neg_omegaDisp_sub_le {s : ℝ} (hs : 0 ≤ s) (P : ℝ) :
    |Real.exp (-omegaDisp s P) - Real.exp (-s)| ≤ |P| := by
  have hge : s ≤ omegaDisp s P := by
    unfold omegaDisp
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
      _ ≤ Real.sqrt (s ^ 2 + P ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hle : omegaDisp s P ≤ s + |P| := by
    unfold omegaDisp
    have h1 : s ^ 2 + P ^ 2 ≤ (s + |P|) ^ 2 := by
      have : |P| ^ 2 = P ^ 2 := sq_abs P
      nlinarith [abs_nonneg P]
    calc Real.sqrt (s ^ 2 + P ^ 2) ≤ Real.sqrt ((s + |P|) ^ 2) := Real.sqrt_le_sqrt h1
      _ = s + |P| := Real.sqrt_sq (by linarith [abs_nonneg P])
  have hdiff_nonpos : Real.exp (-omegaDisp s P) - Real.exp (-s) ≤ 0 := by
    have := Real.exp_le_exp.mpr (neg_le_neg hge)
    linarith
  rw [abs_of_nonpos hdiff_nonpos]
  have h1 : Real.exp (-s) - Real.exp (-omegaDisp s P) =
      Real.exp (-s) * (1 - Real.exp (-(omegaDisp s P - s))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  rw [neg_sub, h1]
  have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub_le : 1 - Real.exp (-(omegaDisp s P - s)) ≤ omegaDisp s P - s := by
    linarith [Real.add_one_le_exp (-(omegaDisp s P - s))]
  have hnonneg : 0 ≤ 1 - Real.exp (-(omegaDisp s P - s)) := by
    have : Real.exp (-(omegaDisp s P - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  calc Real.exp (-s) * (1 - Real.exp (-(omegaDisp s P - s)))
      ≤ 1 * (omegaDisp s P - s) := mul_le_mul hexp_le1 hsub_le hnonneg zero_le_one
    _ = omegaDisp s P - s := one_mul _
    _ ≤ |P| := by linarith

private lemma le_subspaceDim_of_injective {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Submodule ℂ E) (n : ℕ) (f : (Fin n → ℂ) →ₗ[ℂ] W) (hf : Function.Injective f) :
    (n : ℕ∞) ≤ subspaceDim W :=
  le_sSup ⟨n, rfl, f, hf⟩

private lemma particleCountWithMult_mono {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (E : SpectralFamily 𝔥)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    particleCountWithMult E A ≤ particleCountWithMult E B := by
  unfold particleCountWithMult subspaceDim
  refine sSup_le ?_
  rintro k ⟨n, rfl, f, hf⟩
  have hsub : LinearMap.range (E.proj A).toLinearMap ≤ LinearMap.range (E.proj B).toLinearMap := by
    rintro v ⟨w, rfl⟩
    refine ⟨E.proj A w, ?_⟩
    have hcomp : E.proj B (E.proj A w) = E.proj (B ∩ A) w := by
      rw [E.proj_inter B A hB hA]; rfl
    change E.proj B (E.proj A w) = E.proj A w
    rw [hcomp, Set.inter_eq_right.mpr hAB]
  refine le_sSup ⟨n, rfl, (Submodule.inclusion hsub).comp f, ?_⟩
  exact (Submodule.inclusion_injective hsub).comp hf

private lemma specMeas_univ_eq_norm_sq {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (w : 𝔥) :
    E.specMeas w Set.univ = ENNReal.ofReal (‖w‖ ^ 2) := by
  have hunion : (Set.univ : Set ℝ) = Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) := by
    ext s; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ici, true_iff]
    exact lt_or_ge s 0
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h2 h1)
  rw [hunion, measure_union hdisj measurableSet_Ici, E.specMeas_Iio_zero w, zero_add,
    E.specMeas_apply w (Set.Ici 0) measurableSet_Ici, E.proj_nonneg]
  rfl

private lemma semigroup_zero_inner_re {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (E : SpectralFamily 𝔥) (P : ℝ) (w : 𝔥) :
    (⟪w, E.semigroup P 0 w⟫_ℂ).re = ‖w‖ ^ 2 := by
  rw [E.semigroup_inner P 0 le_rfl w]
  simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, specMeas_univ_eq_norm_sq E w, ENNReal.toReal_ofReal (sq_nonneg ‖w‖)]

/-- **Lemma 4.5 (`trial:minmax`):** Let `basis : Fin n → (ℝ → ℂ)` span an `n`-dimensional space
`V` of continuous functions supported in `[1, r₁]`, `T = 2 t ≥ 2`, and `E > 0`.
Proved from the a.e.-`P` matrix-element direct integral via `PartTwoCore.Trial.common_momentum`
and compactness of the `ℓ¹` unit sphere in `Fin n → ℂ`.
(i) If `Re G_{T+1}(f, f) > e^{-E} Re G_T(f, f)` for all nonzero `f ∈ V`, then
`n ≤ particleCountWithMult (specU u) (Set.Ioo 0 E)`.
(ii) For `ε > 0`, if `Re G_{T+2}(f, f) - 2 e^{-E} Re G_{T+1}(f, f) + e^{-2E} Re G_T(f, f) < ε² Re G_T(f, f)`
for all nonzero `f ∈ V`, then `n ≤ particleCountWithMult (specU u) {s | |e^{-s} - e^{-E}| ≤ 2 ε}`. -/
theorem lem_4_5 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {u r₁ E : ℝ} (hu : 0 < u) (hr₁ : 1 ≤ r₁) (hE : 0 < E)
    {t n : ℕ} (ht : 1 ≤ t) (basis : Fin n → (ℝ → ℂ))
    (hbasis : ∀ i, Continuous (basis i) ∧ ∀ r, r ∉ Set.Icc (1 : ℝ) r₁ → basis i r = 0) :
    ((∀ c : Fin n → ℂ, c ≠ 0 →
        let f : ℝ → ℂ := fun r => ∑ i, c i * basis i r
        Real.exp (-E) * (inp.trialForm u (2 * t) f f).re < (inp.trialForm u (2 * t + 1) f f).re) →
      (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo 0 E)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ c : Fin n → ℂ, c ≠ 0 →
        let f : ℝ → ℂ := fun r => ∑ i, c i * basis i r
        (inp.trialForm u (2 * t + 2) f f).re -
          2 * Real.exp (-E) * (inp.trialForm u (2 * t + 1) f f).re +
          Real.exp (-2 * E) * (inp.trialForm u (2 * t) f f).re <
          ε ^ 2 * (inp.trialForm u (2 * t) f f).re) →
      (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) {s : ℝ | |Real.exp (-s) - Real.exp (-E)| ≤ 2 * ε}) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨fun _ => by simp, fun _ _ _ => by simp⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨v, G, hG_cont, hG_zero, hG_ae⟩ := inp.trial_direct_integral u t r₁ hu ht hr₁ n basis hbasis
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Compactness and nonemptiness of the `ℓ¹` unit sphere `S = {c | ∑ ‖c i‖ = 1}`
  let S : Set (Fin n → ℂ) := {c : Fin n → ℂ | ∑ i : Fin n, ‖c i‖ = 1}
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S :=
      isClosed_eq (by fun_prop : Continuous fun c : Fin n → ℂ => ∑ i : Fin n, ‖c i‖) continuous_const
    have hsub : S ⊆ Metric.closedBall (0 : Fin n → ℂ) 1 := by
      intro c hc
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc ‖c i‖ ≤ ∑ j : Fin n, ‖c j‖ :=
            Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ i)
        _ = 1 := hc
    exact (isCompact_closedBall (0 : Fin n → ℂ) 1).of_isClosed_subset hclosed hsub
  have hS_nonempty : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hn_pos⟩ (1 : ℂ), ?_⟩
    dsimp [S]
    rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_ne_zero : ∀ c ∈ S, c ≠ 0 := by
    intro c hc h0
    subst h0
    simp [S] at hc
  -- Quadratic form `Q τ c = Re (trialForm u (2*t + τ) f_c f_c)` and its continuity + relation to `G`
  let Q : Fin 3 → (Fin n → ℂ) → ℝ := fun τ c =>
    (inp.trialForm u (2 * t + τ.1) (fun r => ∑ i, c i * basis i r)
      (fun r => ∑ i, c i * basis i r)).re
  have hQ_eq : ∀ τ c, Q τ c =
      (2 * Real.pi) * (PartTwoCore.Trial.form (fun i j => G τ i j 0) c).re := by
    intro τ c
    have hsesq := TrialCells.sesq inp inp.trial_common (Columns.column_decay inp inp.dual_row_four)
      u (2 * t + τ.1) r₁ hu (by omega) hr₁ n basis c hbasis
    have hform : PartTwoCore.Trial.form (fun i j => G τ i j 0) c =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          inp.trialForm u (2 * t + τ.1) (fun r => ∑ i, c i * basis i r)
            (fun r => ∑ i, c i * basis i r) := by
      rw [hsesq]
      unfold PartTwoCore.Trial.form
      simp_rw [hG_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hre := congrArg Complex.re hform
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    dsimp [Q]
    rw [hre]
    field_simp [h2pi_pos.ne']
  have hQ_cont : ∀ τ : Fin 3, Continuous (Q τ) := by
    intro τ
    have heq : Q τ = fun c => (2 * Real.pi) *
        (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j * G τ i j 0).re := by
      ext c; exact hQ_eq τ c
    rw [heq]
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    fun_prop
  -- Linear fiber map `vecP P c = ∑ i, c i • v P i`
  let vecP : ℝ → ((Fin n → ℂ) →ₗ[ℂ] 𝔥) := fun P =>
    { toFun := fun c => ∑ i : Fin n, c i • v P i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hscale_S : ∀ c : Fin n → ℂ, c ≠ 0 →
      ∃ c' ∈ S, ∃ α : ℂ, α ≠ 0 ∧ c' = α • c := by
    intro c hc
    have hsum_pos : 0 < ∑ i : Fin n, ‖c i‖ := by
      have hne : ∃ i, c i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hc (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      exact lt_of_lt_of_le (norm_pos_iff.mpr hi₀)
        (Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ i₀))
    let α : ℂ := ((∑ i : Fin n, ‖c i‖)⁻¹ : ℝ)
    refine ⟨α • c, ?_, α, Complex.ofReal_ne_zero.mpr (inv_ne_zero hsum_pos.ne'), rfl⟩
    dsimp [S, α]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsum_pos), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_pos.ne'
  constructor
  · -- Part (i)
    intro hstrict
    let g : (Fin n → ℂ) → ℝ := fun c => Q ⟨1, by omega⟩ c - Real.exp (-E) * Q ⟨0, by omega⟩ c
    have hg_cont : Continuous g := (hQ_cont ⟨1, by omega⟩).sub (continuous_const.mul (hQ_cont ⟨0, by omega⟩))
    obtain ⟨c_min, hc_min_mem, hc_min⟩ := hS_compact.exists_isMinOn hS_nonempty hg_cont.continuousOn
    set η : ℝ := g c_min
    have hη_pos : 0 < η := by
      have hlt := hstrict c_min (hS_ne_zero c_min hc_min_mem)
      dsimp [η, g, Q] at hlt ⊢
      linarith
    set ε₀ : ℝ := η / (4 * (2 * Real.pi) * (1 + Real.exp (-E)))
    have hε₀_pos : 0 < ε₀ := by positivity
    obtain ⟨P, _, hP⟩ := PartTwoCore.Trial.common_momentum (μ := volume) (p₀ := (0 : ℝ))
      (D := Set.univ) Filter.univ_mem v (fun (τ : Fin 3) P => (inp.specU u).semigroup P (τ.1 : ℝ))
      G hG_cont hG_ae hε₀_pos
    let A : Set ℝ := Set.Ioo 0 E
    let Φ : (Fin n → ℂ) →ₗ[ℂ] LinearMap.range ((inp.specU u).proj A).toLinearMap :=
      LinearMap.codRestrict (LinearMap.range ((inp.specU u).proj A).toLinearMap)
        (((inp.specU u).proj A).toLinearMap.comp (vecP P))
        (fun c => ⟨vecP P c, rfl⟩)
    refine le_subspaceDim_of_injective _ n Φ ?_
    rw [injective_iff_map_eq_zero]
    intro c hc0
    by_contra hne
    obtain ⟨c', hc'S, α, _, rfl⟩ := hscale_S c hne
    have hproj_zero : (inp.specU u).proj A (vecP P (α • c)) = 0 := by
      have h0 : (inp.specU u).proj A (vecP P c) = 0 := congrArg Subtype.val hc0
      rw [map_smul, map_smul, h0, smul_zero]
    set w : 𝔥 := vecP P (α • c)
    have hfin : IsFiniteMeasure ((inp.specU u).specMeas w) := by
      refine ⟨?_⟩
      rw [specMeas_univ_eq_norm_sq]
      exact ENNReal.ofReal_lt_top
    have hA_zero : (inp.specU u).specMeas w A = 0 := by
      rw [(inp.specU u).specMeas_apply w A measurableSet_Ioo, hproj_zero, norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero]
    have hgap0 : (inp.specU u).proj (Set.Iio mu) = 0 :=
      (lem_3_3 inp.toPublishedBreakupInputs hu).1
    have hzero_atom : (inp.specU u).specMeas w {0} = 0 := by
      have hproj0 : (inp.specU u).proj {0} = 0 := by
        have hsub : ({0} : Set ℝ) ⊆ Set.Iio mu :=
          Set.singleton_subset_iff.mpr (by unfold mu kappa; norm_num)
        rw [← Set.inter_eq_left.mpr hsub, (inp.specU u).proj_inter _ _ (measurableSet_singleton 0) measurableSet_Iio,
          hgap0, ContinuousLinearMap.comp_zero]
      rw [(inp.specU u).specMeas_apply w {0} (measurableSet_singleton 0), hproj0]
      simp
    have hIioE_zero : (inp.specU u).specMeas w (Set.Iio E) = 0 := by
      have hsub : Set.Iio E ⊆ (Set.Iio (0 : ℝ) ∪ {0}) ∪ A := fun s hs => by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hgt, hs⟩
      exact measure_mono_null hsub (measure_union_null
        (measure_union_null ((inp.specU u).specMeas_Iio_zero w) hzero_atom) hA_zero)
    have hae_geE : ∀ᵐ s ∂((inp.specU u).specMeas w), E ≤ s := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬ E ≤ s} = Set.Iio E := by ext s; simp [not_le]
      rw [hset]; exact hIioE_zero
    have h1_int : Integrable (fun s : ℝ => Real.exp (-1 * omegaDisp s P)) ((inp.specU u).specMeas w) := by
      refine (integrable_const (1 : ℝ)).mono' (by unfold omegaDisp; fun_prop : Measurable _).aestronglyMeasurable
        (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by unfold omegaDisp; linarith [Real.sqrt_nonneg (s ^ 2 + P ^ 2)])
    have hle_inner : (⟪w, (inp.specU u).semigroup P 1 w⟫_ℂ).re ≤
        Real.exp (-E) * (⟪w, (inp.specU u).semigroup P 0 w⟫_ℂ).re := by
      rw [(inp.specU u).semigroup_inner P 1 zero_le_one w, semigroup_zero_inner_re]
      have hconst : Real.exp (-E) * ‖w‖ ^ 2 = ∫ _ : ℝ, Real.exp (-E) ∂((inp.specU u).specMeas w) := by
        rw [integral_const, smul_eq_mul, Measure.real_def, specMeas_univ_eq_norm_sq,
          ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
      rw [hconst]
      refine integral_mono_ae h1_int (integrable_const _) ?_
      filter_upwards [hae_geE] with s hs
      apply Real.exp_le_exp.mpr
      have hs0 : 0 ≤ s := le_trans hE.le hs
      have hom_ge : s ≤ omegaDisp s P := by
        unfold omegaDisp
        conv_lhs => rw [← Real.sqrt_sq hs0]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg P])
      linarith
    have herr : ∀ τ : Fin 3,
        |(2 * Real.pi) * (⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ).re - Q τ (α • c)| ≤
          (2 * Real.pi) * ε₀ := by
      intro τ
      have h1 := hP τ (α • c)
      rw [hc'S, one_pow, mul_one] at h1
      have hre : |(⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ).re -
          (PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)).re| ≤ ε₀ := by
        calc |(⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ).re -
                (PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)).re|
            = |(⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ -
                PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)).re| := by rw [Complex.sub_re]
          _ ≤ ‖⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ -
                PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)‖ := Complex.abs_re_le_norm _
          _ ≤ ε₀ := h1
      rw [hQ_eq τ (α • c), ← mul_sub, abs_mul, abs_of_pos h2pi_pos]
      exact mul_le_mul_of_nonneg_left hre h2pi_pos.le
    have he0 := abs_le.mp (herr 0)
    have he1 := abs_le.mp (herr 1)
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at he0 he1
    have hg_ge : η ≤ g (α • c) := hc_min hc'S
    set T0 : ℝ := (2 * Real.pi) * (⟪w, (inp.specU u).semigroup P 0 w⟫_ℂ).re
    set T1 : ℝ := (2 * Real.pi) * (⟪w, (inp.specU u).semigroup P 1 w⟫_ℂ).re
    set Q0 : ℝ := Q 0 (α • c)
    set Q1 : ℝ := Q 1 (α • c)
    have hmul_le : T1 ≤ Real.exp (-E) * T0 := by
      have := mul_le_mul_of_nonneg_left hle_inner h2pi_pos.le
      dsimp [T0, T1]; linarith
    have hε0_val : (2 * Real.pi) * ε₀ + Real.exp (-E) * ((2 * Real.pi) * ε₀) = η / 4 := by
      have : (2 * Real.pi) * ε₀ * (1 + Real.exp (-E)) = η / 4 := by
        dsimp [ε₀]; field_simp [h2pi_pos.ne', (show 0 < 1 + Real.exp (-E) by positivity).ne']
      linarith
    have hce : Real.exp (-E) * (T0 - Q0) ≤ Real.exp (-E) * ((2 * Real.pi) * ε₀) :=
      mul_le_mul_of_nonneg_left he0.2 (Real.exp_pos _).le
    have hce_exp : Real.exp (-E) * T0 - Real.exp (-E) * Q0 ≤ Real.exp (-E) * ((2 * Real.pi) * ε₀) := by
      linarith
    have hg_ge' : η ≤ Q1 - Real.exp (-E) * Q0 := hg_ge
    have he1' : -(2 * Real.pi * ε₀) ≤ T1 - Q1 := he1.1
    linarith
  · -- Part (ii)
    intro ε hε hstrict
    let g : (Fin n → ℂ) → ℝ := fun c =>
      ε ^ 2 * Q ⟨0, by omega⟩ c -
        (Q ⟨2, by omega⟩ c - 2 * Real.exp (-E) * Q ⟨1, by omega⟩ c +
          Real.exp (-2 * E) * Q ⟨0, by omega⟩ c)
    have hg_cont : Continuous g :=
      (continuous_const.mul (hQ_cont ⟨0, by omega⟩)).sub
        (((hQ_cont ⟨2, by omega⟩).sub (continuous_const.mul (hQ_cont ⟨1, by omega⟩))).add
          (continuous_const.mul (hQ_cont ⟨0, by omega⟩)))
    obtain ⟨c_min, hc_min_mem, hc_min⟩ := hS_compact.exists_isMinOn hS_nonempty hg_cont.continuousOn
    set η : ℝ := g c_min
    have hη_pos : 0 < η := by
      have hlt := hstrict c_min (hS_ne_zero c_min hc_min_mem)
      dsimp [η, g, Q] at hlt ⊢
      linarith
    set W : ℝ := 1 + 2 * Real.exp (-E) + Real.exp (-2 * E) + ε ^ 2
    have hW_pos : 0 < W := by positivity
    set ε₀ : ℝ := η / (4 * (2 * Real.pi) * W)
    have hε₀_pos : 0 < ε₀ := by positivity
    obtain ⟨P, hP_ball, hP⟩ := PartTwoCore.Trial.common_momentum (μ := volume) (p₀ := (0 : ℝ))
      (D := Metric.ball (0 : ℝ) ε) (Metric.ball_mem_nhds 0 hε) v
      (fun (τ : Fin 3) P => (inp.specU u).semigroup P (τ.1 : ℝ)) G hG_cont hG_ae hε₀_pos
    have hP_abs : |P| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hP_ball
    let A : Set ℝ := {s : ℝ | |Real.exp (-s) - Real.exp (-E)| ≤ 2 * ε}
    have hA_meas : MeasurableSet A :=
      isClosed_le (by fun_prop : Continuous fun s : ℝ => |Real.exp (-s) - Real.exp (-E)|) continuous_const
        |>.measurableSet
    let Φ : (Fin n → ℂ) →ₗ[ℂ] LinearMap.range ((inp.specU u).proj A).toLinearMap :=
      LinearMap.codRestrict (LinearMap.range ((inp.specU u).proj A).toLinearMap)
        (((inp.specU u).proj A).toLinearMap.comp (vecP P))
        (fun c => ⟨vecP P c, rfl⟩)
    refine le_subspaceDim_of_injective _ n Φ ?_
    rw [injective_iff_map_eq_zero]
    intro c hc0
    by_contra hne
    obtain ⟨c', hc'S, α, _, rfl⟩ := hscale_S c hne
    have hproj_zero : (inp.specU u).proj A (vecP P (α • c)) = 0 := by
      have h0 : (inp.specU u).proj A (vecP P c) = 0 := congrArg Subtype.val hc0
      rw [map_smul, map_smul, h0, smul_zero]
    set w : 𝔥 := vecP P (α • c)
    have hfin : IsFiniteMeasure ((inp.specU u).specMeas w) := by
      refine ⟨?_⟩
      rw [specMeas_univ_eq_norm_sq]
      exact ENNReal.ofReal_lt_top
    have hA_zero : (inp.specU u).specMeas w A = 0 := by
      rw [(inp.specU u).specMeas_apply w A hA_meas, hproj_zero, norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero]
    have hae_out : ∀ᵐ s ∂((inp.specU u).specMeas w),
        0 ≤ s ∧ 2 * ε < |Real.exp (-s) - Real.exp (-E)| := by
      rw [ae_iff]
      have hsub : {s : ℝ | ¬ (0 ≤ s ∧ 2 * ε < |Real.exp (-s) - Real.exp (-E)|)} ⊆
          Set.Iio (0 : ℝ) ∪ A := fun s hs => by
        by_cases h0 : s < 0
        · exact Or.inl h0
        · exact Or.inr (not_lt.mp (fun hgt => hs ⟨not_lt.mp h0, hgt⟩))
      exact measure_mono_null hsub (measure_union_null ((inp.specU u).specMeas_Iio_zero w) hA_zero)
    have hsq_int : Integrable (fun s : ℝ => (Real.exp (-omegaDisp s P) - Real.exp (-E)) ^ 2)
        ((inp.specU u).specMeas w) := by
      refine (integrable_const ((1 + Real.exp (-E)) ^ 2)).mono'
        (by unfold omegaDisp; fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle1 : Real.exp (-omegaDisp s P) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by unfold omegaDisp; linarith [Real.sqrt_nonneg (s ^ 2 + P ^ 2)])
      have hnn : 0 ≤ Real.exp (-omegaDisp s P) := (Real.exp_pos _).le
      nlinarith [Real.exp_pos (-E)]
    have hge_norm : ε ^ 2 * ‖w‖ ^ 2 ≤
        ‖(inp.specU u).semigroup P 1 w - ((Real.exp (-E) : ℝ) : ℂ) • w‖ ^ 2 := by
      rw [(inp.specU u).semigroup_sub_norm_sq P (Real.exp (-E)) w]
      have hconst : ε ^ 2 * ‖w‖ ^ 2 = ∫ _ : ℝ, ε ^ 2 ∂((inp.specU u).specMeas w) := by
        rw [integral_const, smul_eq_mul, Measure.real_def, specMeas_univ_eq_norm_sq,
          ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
      rw [hconst]
      refine integral_mono_ae (integrable_const _) hsq_int ?_
      filter_upwards [hae_out] with s ⟨hs0, hgt⟩
      have hlip : |Real.exp (-omegaDisp s P) - Real.exp (-s)| ≤ |P| :=
        abs_exp_neg_omegaDisp_sub_le hs0 P
      have htri : |Real.exp (-s) - Real.exp (-E)| ≤
          |Real.exp (-s) - Real.exp (-omegaDisp s P)| + |Real.exp (-omegaDisp s P) - Real.exp (-E)| :=
        abs_sub_le _ _ _
      rw [abs_sub_comm (Real.exp (-s)) (Real.exp (-omegaDisp s P))] at htri
      have hgt' : ε < |Real.exp (-omegaDisp s P) - Real.exp (-E)| := by linarith
      rw [← sq_abs (Real.exp (-omegaDisp s P) - Real.exp (-E))]
      nlinarith [abs_nonneg (Real.exp (-omegaDisp s P) - Real.exp (-E))]
    rw [(inp.specU u).semigroup_sq_expand P (Real.exp (-E)) w] at hge_norm
    have hexp2 : Real.exp (-E) ^ 2 = Real.exp (-2 * E) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2, ← semigroup_zero_inner_re (inp.specU u) P w] at hge_norm
    have herr : ∀ τ : Fin 3,
        |(2 * Real.pi) * (⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ).re - Q τ (α • c)| ≤
          (2 * Real.pi) * ε₀ := by
      intro τ
      have h1 := hP τ (α • c)
      rw [hc'S, one_pow, mul_one] at h1
      have hre : |(⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ).re -
          (PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)).re| ≤ ε₀ := by
        calc |(⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ).re -
                (PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)).re|
            = |(⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ -
                PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)).re| := by rw [Complex.sub_re]
          _ ≤ ‖⟪w, (inp.specU u).semigroup P (τ.1 : ℝ) w⟫_ℂ -
                PartTwoCore.Trial.form (fun i j => G τ i j 0) (α • c)‖ := Complex.abs_re_le_norm _
          _ ≤ ε₀ := h1
      rw [hQ_eq τ (α • c), ← mul_sub, abs_mul, abs_of_pos h2pi_pos]
      exact mul_le_mul_of_nonneg_left hre h2pi_pos.le
    have he0 := abs_le.mp (herr 0)
    have he1 := abs_le.mp (herr 1)
    have he2 := abs_le.mp (herr 2)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at he0 he1 he2
    have hg_ge : η ≤ g (α • c) := hc_min hc'S
    have hmul_ge := mul_le_mul_of_nonneg_left hge_norm h2pi_pos.le
    set T0 : ℝ := (2 * Real.pi) * (⟪w, (inp.specU u).semigroup P 0 w⟫_ℂ).re
    set T1 : ℝ := (2 * Real.pi) * (⟪w, (inp.specU u).semigroup P 1 w⟫_ℂ).re
    set T2 : ℝ := (2 * Real.pi) * (⟪w, (inp.specU u).semigroup P 2 w⟫_ℂ).re
    set Q0 : ℝ := Q 0 (α • c)
    set Q1 : ℝ := Q 1 (α • c)
    set Q2 : ℝ := Q 2 (α • c)
    have hε0_val : (2 * Real.pi) * ε₀ + 2 * Real.exp (-E) * ((2 * Real.pi) * ε₀) +
        Real.exp (-2 * E) * ((2 * Real.pi) * ε₀) + ε ^ 2 * ((2 * Real.pi) * ε₀) = η / 4 := by
      have : (2 * Real.pi) * ε₀ * W = η / 4 := by
        dsimp [ε₀]; field_simp [h2pi_pos.ne', hW_pos.ne']
      dsimp [W] at this; linarith
    have hge_T : ε ^ 2 * T0 ≤ T2 - 2 * Real.exp (-E) * T1 + Real.exp (-2 * E) * T0 := by
      dsimp [T0, T1, T2]; linarith
    have he0_lo : -(2 * Real.pi * ε₀) ≤ T0 - Q0 := he0.1
    have he0_hi : T0 - Q0 ≤ 2 * Real.pi * ε₀ := he0.2
    have he1_lo : -(2 * Real.pi * ε₀) ≤ T1 - Q1 := he1.1
    have he2_hi : T2 - Q2 ≤ 2 * Real.pi * ε₀ := he2.2
    have hc1 : -2 * Real.exp (-E) * T1 + 2 * Real.exp (-E) * Q1 ≤
        2 * Real.exp (-E) * ((2 * Real.pi) * ε₀) := by
      have := mul_le_mul_of_nonneg_left he1_lo (by positivity : 0 ≤ 2 * Real.exp (-E))
      linarith
    have hc0 : Real.exp (-2 * E) * T0 - Real.exp (-2 * E) * Q0 ≤
        Real.exp (-2 * E) * ((2 * Real.pi) * ε₀) := by
      have := mul_le_mul_of_nonneg_left he0_hi (Real.exp_pos (-2 * E)).le
      linarith
    have hce : ε ^ 2 * Q0 - ε ^ 2 * T0 ≤ ε ^ 2 * ((2 * Real.pi) * ε₀) := by
      have := mul_le_mul_of_nonneg_left (by linarith [he0_lo] : Q0 - T0 ≤ 2 * Real.pi * ε₀) (sq_nonneg ε)
      linarith
    have hg_ge' : η ≤ ε ^ 2 * Q0 - (Q2 - 2 * Real.exp (-E) * Q1 + Real.exp (-2 * E) * Q0) := hg_ge
    linarith

/-! ### Part 2: Physicist's Fourier Transform, Plancherel Identities, and `aHat` Bounds -/

/-- Physicist's Fourier transform `f̂(p) = ∫ e^{-i p r} f(r) dr`. -/
private def pHat (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  ∫ r : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r

private lemma pHat_eq_fourier (f : ℝ → ℂ) (p : ℝ) :
    pHat f p = 𝓕 f (p / (2 * Real.pi)) := by
  unfold pHat
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  congr 1; congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : -(2 * Real.pi) * (p / (2 * Real.pi) * r) = -(p * r) := by field_simp [hpi]
  rw [show -2 * Real.pi * (p / (2 * Real.pi) * r) = -(2 * Real.pi) * (p / (2 * Real.pi) * r) by ring, h1]
  push_cast; ring

private lemma pHat_two_pi_mul (f : ℝ → ℂ) (ξ : ℝ) :
    pHat f (2 * Real.pi * ξ) = 𝓕 f ξ := by
  rw [pHat_eq_fourier, mul_div_cancel_left₀ ξ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]

private lemma integral_pHat_change_var {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) :
    (1 / (2 * Real.pi)) • ∫ p : ℝ, h p = ∫ ξ : ℝ, h (2 * Real.pi * ξ) := by
  rw [Measure.integral_comp_mul_left h (2 * Real.pi)]
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), one_div]

private lemma integrable_pHat_norm_sq {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) :
    Integrable (fun p : ℝ => ‖pHat f p‖ ^ 2) volume := by
  let fS : SchwartzMap ℝ ℂ := hf_cs.toSchwartzMap hf_cd
  have h1 : Integrable (fun ξ : ℝ => ‖(𝓕 fS) ξ‖ ^ 2) volume := by
    have h2 : Integrable (fun ξ : ℝ => ‖(𝓕 fS) ξ‖ * ‖(𝓕 fS) ξ‖) volume := by
      have hbdd : ∃ C : ℝ, ∀ ξ : ℝ, ‖(𝓕 fS) ξ‖ ≤ C := by
        obtain ⟨C, hC⟩ := (𝓕 fS).decay' 0 0
        exact ⟨C, fun ξ => by
          have h0 := hC ξ
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
          exact h0⟩
      obtain ⟨C, hC⟩ := hbdd
      refine ((𝓕 fS).integrable.norm.const_mul (max C 0)).mono'
        ((𝓕 fS).continuous.norm.mul (𝓕 fS).continuous.norm).aestronglyMeasurable
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_trans (hC ξ) (le_max_left _ _)) (norm_nonneg _)
    simpa [sq] using h2
  have hcomp := h1.comp_mul_left' (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))
  refine hcomp.congr (ae_of_all _ fun p => ?_)
  dsimp only [Function.comp_def]
  rw [pHat_eq_fourier, div_eq_inv_mul]
  rfl

private lemma plancherel_inner {f g : ℝ → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ p : ℝ, starRingEnd ℂ (pHat f p) * pHat g p) =
      ∫ r : ℝ, starRingEnd ℂ (f r) * g r := by
  let fS : SchwartzMap ℝ ℂ := hf_cs.toSchwartzMap hf_cd
  let gS : SchwartzMap ℝ ℂ := hg_cs.toSchwartzMap hg_cd
  have hcv : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ p : ℝ, starRingEnd ℂ (pHat f p) * pHat g p) =
      ∫ ξ : ℝ, starRingEnd ℂ (pHat f (2 * Real.pi * ξ)) * pHat g (2 * Real.pi * ξ) := by
    rw [← Complex.real_smul, integral_pHat_change_var]
  rw [hcv]
  have h1 := SchwartzMap.integral_inner_fourier_fourier fS gS
  have heq_l : (fun ξ : ℝ => starRingEnd ℂ (pHat f (2 * Real.pi * ξ)) * pHat g (2 * Real.pi * ξ)) =
      fun ξ : ℝ => ⟪(𝓕 fS) ξ, (𝓕 gS) ξ⟫_ℂ := by
    ext ξ
    rw [pHat_two_pi_mul, pHat_two_pi_mul, RCLike.inner_apply, mul_comm]
    rfl
  have heq_r : (fun r : ℝ => starRingEnd ℂ (f r) * g r) =
      fun r : ℝ => ⟪fS r, gS r⟫_ℂ := by
    ext r
    rw [RCLike.inner_apply, mul_comm]; rfl
  rw [heq_l, heq_r, h1]

private lemma contDiff_infty_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    refine contDiff_infty.mpr fun m => ?_
    exact (contDiff_succ_iff_deriv.mp (contDiff_infty.mp ih (m + 1))).2.2

private lemma hasCompactSupport_deriv {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (deriv f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf (fun x hx => ?_)
  by_contra hnot
  have hev : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact hx (by rw [hev.deriv_eq]; exact deriv_const x (0 : ℂ))

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact hasCompactSupport_deriv ih

private lemma plancherel_norm_sq {f : ℝ → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    (1 / (2 * Real.pi)) * (∫ p : ℝ, ‖pHat f p‖ ^ 2) = ∫ r : ℝ, ‖f r‖ ^ 2 := by
  have h := congrArg Complex.re (plancherel_inner hf_cd hf_cs hf_cd hf_cs)
  have hnorm : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : (∫ p : ℝ, starRingEnd ℂ (pHat f p) * pHat f p) = ((∫ p : ℝ, ‖pHat f p‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm]; exact integral_ofReal
  have h2 : (∫ r : ℝ, starRingEnd ℂ (f r) * f r) = ((∫ r : ℝ, ‖f r‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm]; exact integral_ofReal
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h
  exact h

private lemma pHat_deriv {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) (p : ℝ) :
    pHat (deriv f) p = Complex.I * (p : ℂ) * pHat f p := by
  have hint : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (iteratedDeriv k f) volume :=
    fun k _ => ((contDiff_infty_iteratedDeriv hf_cd k).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hf_cs k)
  have h := congrFun (Real.fourier_iteratedDeriv hf_cd hint (n := 1) le_top) (p / (2 * Real.pi))
  simp only [iteratedDeriv_one, pow_one, smul_eq_mul] at h
  rw [pHat_eq_fourier, pHat_eq_fourier, h]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

private lemma pHat_iteratedDeriv_two {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_cs : HasCompactSupport f) (p : ℝ) :
    pHat (iteratedDeriv 2 f) p = -((p : ℂ) ^ 2) * pHat f p := by
  have hint : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (iteratedDeriv k f) volume :=
    fun k _ => ((contDiff_infty_iteratedDeriv hf_cd k).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hf_cs k)
  have h := congrFun (Real.fourier_iteratedDeriv hf_cd hint (n := 2) le_top) (p / (2 * Real.pi))
  simp only [smul_eq_mul] at h
  rw [pHat_eq_fourier, pHat_eq_fourier, h]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hpi]
  linear_combination (p : ℂ) ^ 2 * 𝓕 f (p / (2 * Real.pi)) * hI

private lemma plancherel_deriv_sq {f : ℝ → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    Integrable (fun p : ℝ => p ^ 2 * ‖pHat f p‖ ^ 2) volume ∧
    (1 / (2 * Real.pi)) * (∫ p : ℝ, p ^ 2 * ‖pHat f p‖ ^ 2) = ∫ r : ℝ, ‖deriv f r‖ ^ 2 := by
  have hd_cd : ContDiff ℝ ∞ (deriv f) := by
    simpa [iteratedDeriv_one] using contDiff_infty_iteratedDeriv hf_cd 1
  have hd_cs : HasCompactSupport (deriv f) := hasCompactSupport_deriv hf_cs
  have heq : (fun p : ℝ => ‖pHat (deriv f) p‖ ^ 2) = fun p : ℝ => p ^ 2 * ‖pHat f p‖ ^ 2 := by
    ext p
    rw [pHat_deriv hf_cd hf_cs p, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨heq ▸ integrable_pHat_norm_sq hd_cd hd_cs, ?_⟩
  rw [← heq]
  exact plancherel_norm_sq hd_cd hd_cs

private lemma plancherel_iteratedDeriv_two_sq {f : ℝ → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    Integrable (fun p : ℝ => p ^ 4 * ‖pHat f p‖ ^ 2) volume ∧
    (1 / (2 * Real.pi)) * (∫ p : ℝ, p ^ 4 * ‖pHat f p‖ ^ 2) =
      ∫ r : ℝ, ‖iteratedDeriv 2 f r‖ ^ 2 := by
  have hd_cd : ContDiff ℝ ∞ (iteratedDeriv 2 f) := contDiff_infty_iteratedDeriv hf_cd 2
  have hd_cs : HasCompactSupport (iteratedDeriv 2 f) := hasCompactSupport_iteratedDeriv hf_cs 2
  have heq : (fun p : ℝ => ‖pHat (iteratedDeriv 2 f) p‖ ^ 2) = fun p : ℝ => p ^ 4 * ‖pHat f p‖ ^ 2 := by
    ext p
    rw [pHat_iteratedDeriv_two hf_cd hf_cs p, norm_mul, norm_neg, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num]
    have : |p| ^ 4 = p ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rw [this]
  refine ⟨heq ▸ integrable_pHat_norm_sq hd_cd hd_cs, ?_⟩
  rw [← heq]
  exact plancherel_norm_sq hd_cd hd_cs

private lemma plancherel_deriv_shift_sq {f : ℝ → ℂ} (p0 : ℝ)
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    Integrable (fun p : ℝ => (p - p0) ^ 2 * ‖pHat f p‖ ^ 2) volume ∧
    (1 / (2 * Real.pi)) * (∫ p : ℝ, (p - p0) ^ 2 * ‖pHat f p‖ ^ 2) =
      ∫ r : ℝ, ‖deriv f r - Complex.I * (p0 : ℂ) * f r‖ ^ 2 := by
  let g : ℝ → ℂ := fun r => deriv f r - Complex.I * (p0 : ℂ) * f r
  have hd_cd : ContDiff ℝ ∞ (deriv f) := by simpa [iteratedDeriv_one] using contDiff_infty_iteratedDeriv hf_cd 1
  have hd_cs : HasCompactSupport (deriv f) := hasCompactSupport_deriv hf_cs
  have hg_cd : ContDiff ℝ ∞ g := hd_cd.sub (contDiff_const.mul hf_cd)
  have hg_cs : HasCompactSupport g := hd_cs.sub (hf_cs.mul_left)
  have hg_hat : ∀ p : ℝ, pHat g p = Complex.I * ((p - p0 : ℝ) : ℂ) * pHat f p := by
    intro p
    have hint1 : Integrable (fun r : ℝ => Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * deriv f r) volume :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport (hd_cs.mul_left)
    have hint2 : Integrable (fun r : ℝ => Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) *
        (Complex.I * (p0 : ℂ) * f r)) volume :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport (hf_cs.mul_left.mul_left)
    have hsplit : (fun r : ℝ => Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) *
        (deriv f r - Complex.I * (p0 : ℂ) * f r)) =
        fun r : ℝ => Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * deriv f r -
          Complex.I * (p0 : ℂ) * (Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r) := by
      ext r; ring
    have hint2' : Integrable (fun r : ℝ => Complex.I * (p0 : ℂ) *
        (Complex.exp (-(Complex.I * (p : ℂ) * (r : ℂ))) * f r)) volume := by
      refine hint2.congr (ae_of_all _ fun r => by ring)
    have hstep : pHat g p = pHat (deriv f) p - Complex.I * (p0 : ℂ) * pHat f p := by
      unfold pHat g
      rw [hsplit, integral_sub hint1 hint2', integral_const_mul]
    rw [hstep, pHat_deriv hf_cd hf_cs p]
    push_cast; ring
  have heq : (fun p : ℝ => ‖pHat g p‖ ^ 2) = fun p : ℝ => (p - p0) ^ 2 * ‖pHat f p‖ ^ 2 := by
    ext p
    rw [hg_hat p, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨heq ▸ integrable_pHat_norm_sq hg_cd hg_cs, ?_⟩
  rw [← heq]
  exact plancherel_norm_sq hg_cd hg_cs

private lemma real_cauchy_schwarz_integral {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) volume)
    (hv : Integrable (fun x => v x ^ 2) volume)
    (huv : Integrable (fun x => |u x * v x|) volume) :
    ∫ x : ℝ, |u x * v x| ≤ Real.sqrt (∫ x : ℝ, u x ^ 2) * Real.sqrt (∫ x : ℝ, v x ^ 2) := by
  set A : ℝ := ∫ x : ℝ, u x ^ 2
  set B : ℝ := ∫ x : ℝ, v x ^ 2
  set C : ℝ := ∫ x : ℝ, |u x * v x|
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have h1 : 0 ≤ ∫ x : ℝ, (t * |u x| - |v x|) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x : ℝ => (t * |u x| - |v x|) ^ 2) =
        fun x : ℝ => t ^ 2 * u x ^ 2 - 2 * t * |u x * v x| + v x ^ 2 := by
      ext x
      rw [abs_mul]
      have hu2 : |u x| ^ 2 = u x ^ 2 := sq_abs (u x)
      have hv2 : |v x| ^ 2 = v x ^ 2 := sq_abs (v x)
      nlinarith
    have h_sub : Integrable (fun x : ℝ => t ^ 2 * u x ^ 2 - 2 * t * |u x * v x|) volume :=
      (hu.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))
    rw [hexp, integral_add h_sub hv,
      integral_sub (hu.const_mul (t ^ 2)) (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hCne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCne)
      have := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at this
      have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
      linarith
    rw [hC0]; positivity
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hdisc := hquad (C / A)
    have hsimpl : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimpl, div_nonneg_iff] at hdisc
    have hC2 : C ^ 2 ≤ A * B := by
      rcases hdisc with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-! ### Bounds on `inp.aHat T p` in equation (4.7) -/

private lemma omegaDisp_ge_self {s p : ℝ} (hs : 0 ≤ s) : s ≤ omegaDisp s p := by
  unfold omegaDisp
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ Real.sqrt (s ^ 2 + p ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

private lemma aHat_decomp_bounds {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) :
    let cGap : ℝ := inp.aKappaPrime - kappa
    0 < cGap ∧
    ∃ C_hat C_tail : ℝ, 0 < C_hat ∧ 0 < C_tail ∧
      ∀ (T : ℝ) (p : ℝ), 2 ≤ T →
        0 ≤ inp.aHat T p ∧
        inp.aHat T p ≤ C_hat * Real.exp (-kappa * T) ∧
        0 ≤ inp.aHat T p ^ 2 -
          (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * T * omegaDisp kappa p) ∧
        inp.aHat T p ^ 2 -
          (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * T * omegaDisp kappa p) ≤
          C_tail * Real.exp (-cGap * T) * Real.exp (-2 * kappa * T) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hkp_gt : kappa < inp.aKappaPrime := inp.aKappaPrime_gt
  have hkp_pos : 0 < inp.aKappaPrime := lt_trans hκ_pos hkp_gt
  have hcGap_pos : 0 < inp.aKappaPrime - kappa := sub_pos.mpr hkp_gt
  have haZ_pos : 0 < inp.aZ := by rw [inp.aZ_eq]; unfold M0; positivity
  set I0 : ℝ := ∫ s, Real.exp (-s) / s ∂inp.aTildeRho
  have hae_kp : ∀ᵐ s ∂inp.aTildeRho, inp.aKappaPrime ≤ s := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ inp.aKappaPrime ≤ s} = Set.Iio inp.aKappaPrime := by ext s; simp [not_le]
    rw [hset]; exact inp.aTildeRho_supp
  have hI0_nn : 0 ≤ I0 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_kp] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
    positivity
  set M_main : ℝ := inp.aZ / (2 * kappa)
  set M_tail : ℝ := (1 / 2 : ℝ) * Real.exp inp.aKappaPrime * I0
  set C_hat : ℝ := M_main + M_tail + 1
  set C_tail : ℝ := M_tail * (2 * M_main + M_tail) + 1
  refine ⟨hcGap_pos, C_hat, C_tail, by positivity, by positivity, ?_⟩
  intro T p hT
  have hom_ge : kappa ≤ omegaDisp kappa p := omegaDisp_ge_self hκ_pos.le
  have hom_pos : 0 < omegaDisp kappa p := lt_of_lt_of_le hκ_pos hom_ge
  set main : ℝ := (inp.aZ / (2 * omegaDisp kappa p)) * Real.exp (-T * omegaDisp kappa p)
  set tail : ℝ := ∫ s, Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p) ∂inp.aTildeRho
  have hmain_nn : 0 ≤ main := by positivity
  have hmain_le : main ≤ M_main * Real.exp (-kappa * T) := by
    have h1 : inp.aZ / (2 * omegaDisp kappa p) ≤ inp.aZ / (2 * kappa) :=
      div_le_div_of_nonneg_left haZ_pos.le (by positivity) (by linarith)
    have h2 : Real.exp (-T * omegaDisp kappa p) ≤ Real.exp (-kappa * T) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have htail_nn : 0 ≤ tail := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_kp] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
    have homs : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos (omegaDisp_ge_self hs_pos.le)
    positivity
  have htail_le : tail ≤ M_tail * Real.exp (-(inp.aKappaPrime - kappa) * T) * Real.exp (-kappa * T) := by
    have hcoeff_eq : M_tail * Real.exp (-(inp.aKappaPrime - kappa) * T) * Real.exp (-kappa * T) =
        ((1 / 2 : ℝ) * Real.exp (-(T - 1) * inp.aKappaPrime)) * I0 := by
      dsimp [M_tail]
      have hexp : Real.exp inp.aKappaPrime * Real.exp (-(inp.aKappaPrime - kappa) * T) * Real.exp (-kappa * T) =
          Real.exp (-(T - 1) * inp.aKappaPrime) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (1 / 2 : ℝ) * Real.exp inp.aKappaPrime * I0 *
            Real.exp (-(inp.aKappaPrime - kappa) * T) * Real.exp (-kappa * T)
          = (1 / 2 : ℝ) * (Real.exp inp.aKappaPrime * Real.exp (-(inp.aKappaPrime - kappa) * T) *
              Real.exp (-kappa * T)) * I0 := by ring
        _ = (1 / 2 : ℝ) * Real.exp (-(T - 1) * inp.aKappaPrime) * I0 := by rw [hexp]
    rw [hcoeff_eq]
    dsimp [tail, I0]
    rw [← integral_const_mul]
    have hdom_int : Integrable (fun s => ((1 / 2 : ℝ) * Real.exp (-(T - 1) * inp.aKappaPrime)) *
        (Real.exp (-s) / s)) inp.aTildeRho := inp.aTildeRho_fin.const_mul _
    have htail_int : Integrable (fun s => Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)) inp.aTildeRho := by
      refine hdom_int.mono' (by unfold omegaDisp; fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [hae_kp] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
      have homs_ge : s ≤ omegaDisp s p := omegaDisp_ge_self hs_pos.le
      have homs_pos : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos homs_ge
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-T * omegaDisp s p) ≤ Real.exp (-(T - 1) * inp.aKappaPrime) * Real.exp (-s) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hdiv : (2 * omegaDisp s p)⁻¹ ≤ (2 * s)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      calc Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)
          = Real.exp (-T * omegaDisp s p) * (2 * omegaDisp s p)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (Real.exp (-(T - 1) * inp.aKappaPrime) * Real.exp (-s)) * (2 * s)⁻¹ :=
            mul_le_mul hexp hdiv (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * Real.exp (-(T - 1) * inp.aKappaPrime) * (Real.exp (-s) / s) := by ring
    refine integral_mono_ae htail_int hdom_int ?_
    filter_upwards [hae_kp] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
    have homs_ge : s ≤ omegaDisp s p := omegaDisp_ge_self hs_pos.le
    have homs_pos : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos homs_ge
    have hexp : Real.exp (-T * omegaDisp s p) ≤ Real.exp (-(T - 1) * inp.aKappaPrime) * Real.exp (-s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have hdiv : (2 * omegaDisp s p)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)
        = Real.exp (-T * omegaDisp s p) * (2 * omegaDisp s p)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.exp (-(T - 1) * inp.aKappaPrime) * Real.exp (-s)) * (2 * s)⁻¹ :=
          mul_le_mul hexp hdiv (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-(T - 1) * inp.aKappaPrime) * (Real.exp (-s) / s) := by ring
  have haHat_eq : inp.aHat T p = main + tail := rfl
  have hexp_gap_le1 : Real.exp (-(inp.aKappaPrime - kappa) * T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hmain_sq : main ^ 2 = (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * T * omegaDisp kappa p) := by
    dsimp [main]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hexp_2k : Real.exp (-kappa * T) * Real.exp (-kappa * T) = Real.exp (-2 * kappa * T) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨by rw [haHat_eq]; linarith, ?_, ?_, ?_⟩
  · rw [haHat_eq]
    have htail_le' : tail ≤ M_tail * Real.exp (-kappa * T) :=
      le_trans htail_le (by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_gap_le1 (by positivity : 0 ≤ M_tail))
          (Real.exp_pos (-kappa * T)).le
        simpa using this)
    dsimp [C_hat]
    nlinarith [Real.exp_pos (-kappa * T)]
  · rw [haHat_eq, ← hmain_sq]; nlinarith
  · rw [haHat_eq, ← hmain_sq]
    have hdiff : (main + tail) ^ 2 - main ^ 2 = tail * (2 * main + tail) := by ring
    rw [hdiff]
    have htail_le' : tail ≤ M_tail * Real.exp (-kappa * T) :=
      le_trans htail_le (by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_gap_le1 (by positivity : 0 ≤ M_tail))
          (Real.exp_pos (-kappa * T)).le
        simpa using this)
    have h2 : 2 * main + tail ≤ (2 * M_main + M_tail) * Real.exp (-kappa * T) := by linarith
    calc tail * (2 * main + tail)
        ≤ (M_tail * Real.exp (-(inp.aKappaPrime - kappa) * T) * Real.exp (-kappa * T)) *
            ((2 * M_main + M_tail) * Real.exp (-kappa * T)) :=
          mul_le_mul htail_le h2 (by linarith) (by positivity)
      _ = (M_tail * (2 * M_main + M_tail)) * Real.exp (-(inp.aKappaPrime - kappa) * T) *
            (Real.exp (-kappa * T) * Real.exp (-kappa * T)) := by ring
      _ = (M_tail * (2 * M_main + M_tail)) * Real.exp (-(inp.aKappaPrime - kappa) * T) *
            Real.exp (-2 * kappa * T) := by rw [hexp_2k]
      _ ≤ C_tail * Real.exp (-(inp.aKappaPrime - kappa) * T) * Real.exp (-2 * kappa * T) := by
          dsimp [C_tail]
          nlinarith [Real.exp_pos (-(inp.aKappaPrime - kappa) * T), Real.exp_pos (-2 * kappa * T)]

private lemma aHat_sq_local_bound {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥) {p0 : ℝ} (hp0 : 0 < p0) :
    ∃ c_loc C_loc : ℝ, 0 < c_loc ∧ 0 < C_loc ∧
      ∀ (T : ℝ) (p : ℝ), 2 ≤ T → |p - p0| ≤ 1 →
        (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * T * omegaDisp kappa p) ≤
          inp.aHat T p ^ 2 ∧
        inp.aHat T p ^ 2 ≤
          (1 + C_loc * Real.exp (-c_loc * T)) *
            ((inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * T * omegaDisp kappa p)) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hkp_gt : kappa < inp.aKappaPrime := inp.aKappaPrime_gt
  have hkp_pos : 0 < inp.aKappaPrime := lt_trans hκ_pos hkp_gt
  have haZ_pos : 0 < inp.aZ := by rw [inp.aZ_eq]; unfold M0; positivity
  set c_loc : ℝ := (inp.aKappaPrime ^ 2 - kappa ^ 2) /
    (omegaDisp inp.aKappaPrime (p0 + 1) + omegaDisp kappa (p0 + 1))
  have hc_loc_pos : 0 < c_loc := by
    have hnum : 0 < inp.aKappaPrime ^ 2 - kappa ^ 2 := by nlinarith
    have hden : 0 < omegaDisp inp.aKappaPrime (p0 + 1) + omegaDisp kappa (p0 + 1) := by
      have h1 : 0 < omegaDisp inp.aKappaPrime (p0 + 1) := lt_of_lt_of_le hkp_pos (omegaDisp_ge_self hkp_pos.le)
      have h2 : 0 < omegaDisp kappa (p0 + 1) := lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le)
      linarith
    exact div_pos hnum hden
  set I0 : ℝ := ∫ s, Real.exp (-s) / s ∂inp.aTildeRho
  have hae_kp : ∀ᵐ s ∂inp.aTildeRho, inp.aKappaPrime ≤ s := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ inp.aKappaPrime ≤ s} = Set.Iio inp.aKappaPrime := by ext s; simp [not_le]
    rw [hset]; exact inp.aTildeRho_supp
  have hI0_nn : 0 ≤ I0 := integral_nonneg_of_ae (hae_kp.mono fun s hs => by
    have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs; positivity)
  set Wmax : ℝ := omegaDisp kappa (p0 + 1)
  have hWmax_pos : 0 < Wmax := lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le)
  set K1 : ℝ := (Wmax / inp.aZ) * Real.exp (Wmax + c_loc) * I0
  set C_loc : ℝ := 2 * K1 + K1 ^ 2 + 1
  refine ⟨c_loc, C_loc, hc_loc_pos, by positivity, ?_⟩
  intro T p hT hp
  have hp_abs : |p| ≤ p0 + 1 := by
    rw [abs_le] at hp ⊢; constructor <;> linarith
  have hom_le_W : omegaDisp kappa p ≤ Wmax := by
    unfold omegaDisp Wmax
    apply Real.sqrt_le_sqrt
    have hp2 : p ^ 2 ≤ (p0 + 1) ^ 2 := by
      rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg p) hp_abs 2
    linarith
  have hom_pos : 0 < omegaDisp kappa p := lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le)
  set main : ℝ := (inp.aZ / (2 * omegaDisp kappa p)) * Real.exp (-T * omegaDisp kappa p)
  set tail : ℝ := ∫ s, Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p) ∂inp.aTildeRho
  have hmain_pos : 0 < main := by positivity
  have htail_nn : 0 ≤ tail := integral_nonneg_of_ae (hae_kp.mono fun s hs => by
    have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
    have homs : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos (omegaDisp_ge_self hs_pos.le)
    positivity)
  have hgap_p : ∀ s : ℝ, inp.aKappaPrime ≤ s → omegaDisp kappa p + c_loc ≤ omegaDisp s p := by
    intro s hs
    have h1 : omegaDisp inp.aKappaPrime p ≤ omegaDisp s p := by
      unfold omegaDisp; exact Real.sqrt_le_sqrt (by nlinarith)
    have hdiff : omegaDisp inp.aKappaPrime p - omegaDisp kappa p =
        (inp.aKappaPrime ^ 2 - kappa ^ 2) / (omegaDisp inp.aKappaPrime p + omegaDisp kappa p) := by
      have hden_pos : 0 < omegaDisp inp.aKappaPrime p + omegaDisp kappa p :=
        add_pos (lt_of_lt_of_le hkp_pos (omegaDisp_ge_self hkp_pos.le)) hom_pos
      rw [eq_div_iff hden_pos.ne']
      unfold omegaDisp
      have hsq1 : Real.sqrt (inp.aKappaPrime ^ 2 + p ^ 2) ^ 2 = inp.aKappaPrime ^ 2 + p ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (kappa ^ 2 + p ^ 2) ^ 2 = kappa ^ 2 + p ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have hden_le : omegaDisp inp.aKappaPrime p + omegaDisp kappa p ≤
        omegaDisp inp.aKappaPrime (p0 + 1) + omegaDisp kappa (p0 + 1) := by
      have hp2 : p ^ 2 ≤ (p0 + 1) ^ 2 := by
        rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg p) hp_abs 2
      have ha : omegaDisp inp.aKappaPrime p ≤ omegaDisp inp.aKappaPrime (p0 + 1) := by
        unfold omegaDisp; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have hden_pos : 0 < omegaDisp inp.aKappaPrime p + omegaDisp kappa p :=
      add_pos (lt_of_lt_of_le hkp_pos (omegaDisp_ge_self hkp_pos.le)) hom_pos
    have h2 : c_loc ≤ omegaDisp inp.aKappaPrime p - omegaDisp kappa p := by
      rw [hdiff]
      exact div_le_div_of_nonneg_left (by nlinarith) hden_pos hden_le
    linarith
  have htail_le : tail ≤ (K1 * Real.exp (-c_loc * T)) * main := by
    have hcoeff : (K1 * Real.exp (-c_loc * T)) * main ≥
        ((1 / 2 : ℝ) * Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc))) * I0 := by
      have h1 : (1 / 2 : ℝ) * Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) ≤
          (Wmax / inp.aZ) * Real.exp (Wmax + c_loc) * Real.exp (-c_loc * T) * main := by
        dsimp [main]
        have hW : (1 / 2 : ℝ) ≤ (Wmax / inp.aZ) * (inp.aZ / (2 * omegaDisp kappa p)) := by
          have : (Wmax / inp.aZ) * (inp.aZ / (2 * omegaDisp kappa p)) = Wmax / (2 * omegaDisp kappa p) := by
            field_simp [haZ_pos.ne', hom_pos.ne']
          rw [this, le_div_iff₀ (by positivity)]
          linarith
        have hexp : Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) ≤
            Real.exp (Wmax + c_loc) * Real.exp (-c_loc * T) * Real.exp (-T * omegaDisp kappa p) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
        calc (1 / 2 : ℝ) * Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc))
            ≤ ((Wmax / inp.aZ) * (inp.aZ / (2 * omegaDisp kappa p))) *
                (Real.exp (Wmax + c_loc) * Real.exp (-c_loc * T) * Real.exp (-T * omegaDisp kappa p)) :=
              mul_le_mul hW hexp (Real.exp_pos _).le (by positivity)
          _ = (Wmax / inp.aZ) * Real.exp (Wmax + c_loc) * Real.exp (-c_loc * T) *
                (inp.aZ / (2 * omegaDisp kappa p) * Real.exp (-T * omegaDisp kappa p)) := by ring
      have := mul_le_mul_of_nonneg_right h1 hI0_nn
      dsimp [K1] at *
      linarith
    refine le_trans ?_ hcoeff
    dsimp [tail, I0]
    rw [← integral_const_mul]
    have hdom_int : Integrable (fun s => ((1 / 2 : ℝ) * Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc))) *
        (Real.exp (-s) / s)) inp.aTildeRho := inp.aTildeRho_fin.const_mul _
    have htail_int : Integrable (fun s => Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)) inp.aTildeRho := by
      refine hdom_int.mono' (by unfold omegaDisp; fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [hae_kp] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
      have homs_ge : s ≤ omegaDisp s p := omegaDisp_ge_self hs_pos.le
      have homs_pos : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos homs_ge
      have hg := hgap_p s hs
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-T * omegaDisp s p) ≤
          Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) * Real.exp (-s) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have hdiv : (2 * omegaDisp s p)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      calc Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)
          = Real.exp (-T * omegaDisp s p) * (2 * omegaDisp s p)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) * Real.exp (-s)) * (2 * s)⁻¹ :=
            mul_le_mul hexp hdiv (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) * (Real.exp (-s) / s) := by ring
    refine integral_mono_ae htail_int hdom_int ?_
    filter_upwards [hae_kp] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
    have homs_ge : s ≤ omegaDisp s p := omegaDisp_ge_self hs_pos.le
    have homs_pos : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos homs_ge
    have hg := hgap_p s hs
    have hexp : Real.exp (-T * omegaDisp s p) ≤
        Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) * Real.exp (-s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have hdiv : (2 * omegaDisp s p)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)
        = Real.exp (-T * omegaDisp s p) * (2 * omegaDisp s p)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) * Real.exp (-s)) * (2 * s)⁻¹ :=
          mul_le_mul hexp hdiv (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-(T - 1) * (omegaDisp kappa p + c_loc)) * (Real.exp (-s) / s) := by ring
  have haHat_eq : inp.aHat T p = main + tail := rfl
  have hmain_sq : main ^ 2 = (inp.aZ / (2 * omegaDisp kappa p)) ^ 2 * Real.exp (-2 * T * omegaDisp kappa p) := by
    dsimp [main]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  have hexp_le1 : Real.exp (-c_loc * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [haHat_eq, ← hmain_sq]
  refine ⟨by nlinarith, ?_⟩
  have hsq : (main + tail) ^ 2 ≤ ((1 + K1 * Real.exp (-c_loc * T)) * main) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith)
    linarith
  have hcoef : (1 + K1 * Real.exp (-c_loc * T)) ^ 2 ≤ 1 + C_loc * Real.exp (-c_loc * T) := by
    have hsq_e : Real.exp (-c_loc * T) ^ 2 ≤ Real.exp (-c_loc * T) := by
      rw [sq]; exact mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1
    dsimp [C_loc]
    nlinarith [Real.exp_pos (-c_loc * T), sq_nonneg K1]
  calc (main + tail) ^ 2 ≤ (1 + K1 * Real.exp (-c_loc * T)) ^ 2 * main ^ 2 := by
        simpa [mul_pow] using hsq
    _ ≤ (1 + C_loc * Real.exp (-c_loc * T)) * main ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg main)

private lemma aHat_continuous {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥)
    {T : ℝ} (hT : 2 ≤ T) : Continuous (fun p : ℝ => inp.aHat T p) := by
  have hκ_pos : 0 < kappa := by unfold kappa; norm_num
  have hkp_pos : 0 < inp.aKappaPrime := lt_trans hκ_pos inp.aKappaPrime_gt
  have hae_kp : ∀ᵐ s ∂inp.aTildeRho, inp.aKappaPrime ≤ s := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ inp.aKappaPrime ≤ s} = Set.Iio inp.aKappaPrime := by ext s; simp [not_le]
    rw [hset]; exact inp.aTildeRho_supp
  unfold PublishedTrialInputs.aHat aHatFromSpectral
  refine Continuous.add ?_ ?_
  · have hpos : ∀ p : ℝ, 2 * omegaDisp kappa p ≠ 0 := fun p =>
      (mul_pos two_pos (lt_of_lt_of_le hκ_pos (omegaDisp_ge_self hκ_pos.le))).ne'
    exact (continuous_const.div (continuous_const.mul (by unfold omegaDisp; fun_prop)) hpos).mul
      (by unfold omegaDisp; fun_prop)
  · refine continuous_of_dominated
      (bound := fun s : ℝ => (1 / 2 : ℝ) * (Real.exp (-s) / s)) ?_ ?_
      (inp.aTildeRho_fin.const_mul _) ?_
    · intro p
      exact (by unfold omegaDisp; fun_prop : Measurable _).aestronglyMeasurable
    · intro p
      filter_upwards [hae_kp] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
      have homs_ge : s ≤ omegaDisp s p := omegaDisp_ge_self hs_pos.le
      have homs_pos : 0 < omegaDisp s p := lt_of_lt_of_le hs_pos homs_ge
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-T * omegaDisp s p) ≤ Real.exp (-s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hdiv : (2 * omegaDisp s p)⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      calc Real.exp (-T * omegaDisp s p) / (2 * omegaDisp s p)
          = Real.exp (-T * omegaDisp s p) * (2 * omegaDisp s p)⁻¹ := div_eq_mul_inv _ _
        _ ≤ Real.exp (-s) * (2 * s)⁻¹ := mul_le_mul hexp hdiv (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * (Real.exp (-s) / s) := by ring
    · filter_upwards [hae_kp] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hkp_pos hs
      have hpos : ∀ p : ℝ, 2 * omegaDisp s p ≠ 0 := fun p =>
        (mul_pos two_pos (lt_of_lt_of_le hs_pos (omegaDisp_ge_self hs_pos.le))).ne'
      exact (by unfold omegaDisp; fun_prop : Continuous _).div
        (continuous_const.mul (by unfold omegaDisp; fun_prop)) hpos

private lemma opAT_re_eq {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥)
    {T : ℕ} (hT : 2 ≤ T) {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    (inp.opAT T f f).re = (1 / (2 * Real.pi)) * ∫ p : ℝ, inp.aHat (T : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 := by
  change (opATFromSymbol inp.aHat T f f).re = _
  unfold opATFromSymbol
  have hnorm : ∀ p : ℝ, (((inp.aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
      starRingEnd ℂ (pHat f p) * pHat f p =
      (((inp.aHat (T : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 : ℝ) : ℂ)) := fun p => by
    rw [mul_assoc, mul_comm (starRingEnd ℂ (pHat f p)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ p : ℝ, (((inp.aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (pHat f p) * pHat f p).re = _
  have hint_eq : (∫ p : ℝ, (((inp.aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (pHat f p) * pHat f p) =
      ((∫ p : ℝ, inp.aHat (T : ℝ) p ^ 2 * ‖pHat f p‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hnorm]; exact integral_ofReal
  rw [hint_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma opATWeight_re_eq {𝔥 : Type*} [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥] (inp : PublishedTrialInputs 𝔥)
    {T : ℕ} (hT : 2 ≤ T) {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    (inp.opATWeight T f f).re =
      (1 / (2 * Real.pi)) * ∫ p : ℝ, inp.aHat (T : ℝ) p ^ 2 *
        (2 * (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p).re) := by
  change (opATWeightFromSymbol inp.aHat T f f).re = _
  unfold opATWeightFromSymbol
  have hsym : ∀ z w : ℂ, starRingEnd ℂ z * w + starRingEnd ℂ w * z =
      ((2 * (starRingEnd ℂ z * w).re : ℝ) : ℂ) := fun z w => by
    have hconj : starRingEnd ℂ w * z = starRingEnd ℂ (starRingEnd ℂ z * w) := by
      rw [map_mul, starRingEnd_self_apply, mul_comm]
    rw [hconj, Complex.add_conj]
  change (((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ p : ℝ, (((inp.aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p +
       starRingEnd ℂ (pHat f p) * pHat (fun r => (r : ℂ) * f r) p)).re = _
  have hint_eq : (∫ p : ℝ, (((inp.aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p +
       starRingEnd ℂ (pHat f p) * pHat (fun r => (r : ℂ) * f r) p)) =
      ((∫ p : ℝ, inp.aHat (T : ℝ) p ^ 2 *
        (2 * (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p).re) : ℝ) : ℂ) := by
    simp_rw [hsym]
    have hreal : ∀ p : ℝ, (((inp.aHat (T : ℝ) p) ^ 2 : ℝ) : ℂ) *
        ((2 * (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p).re : ℝ) : ℂ) =
        (((inp.aHat (T : ℝ) p ^ 2 * (2 * (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p).re) : ℝ) : ℂ)) :=
      fun p => by push_cast; rfl
    simp_rw [hreal]; exact integral_ofReal
  rw [hint_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma plancherel_weight_re {f : ℝ → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f) :
    (1 / (2 * Real.pi)) *
      (∫ p : ℝ, 2 * (starRingEnd ℂ (pHat (fun r => (r : ℂ) * f r) p) * pHat f p).re) =
      2 * ∫ r : ℝ, r * ‖f r‖ ^ 2 := by
  let g : ℝ → ℂ := fun r => (r : ℂ) * f r
  have hg_cd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.mul hf_cd
  have hg_cs : HasCompactSupport g := hf_cs.mul_left
  have h := congrArg Complex.re (plancherel_inner hg_cd hg_cs hf_cd hf_cs)
  have hrf : ∀ r : ℝ, (starRingEnd ℂ (g r) * f r).re = r * ‖f r‖ ^ 2 := fun r => by
    dsimp [g]
    rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (starRingEnd ℂ (f r)),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_l : Integrable (fun p : ℝ => starRingEnd ℂ (pHat g p) * pHat f p) volume := by
    have h1 := integrable_pHat_norm_sq hg_cd hg_cs
    have h2 := integrable_pHat_norm_sq hf_cd hf_cs
    have hm1 : Continuous (pHat g) := by
      have : pHat g = fun p => 𝓕 (hg_cs.toSchwartzMap hg_cd) (p / (2 * Real.pi)) :=
        funext (fun p => pHat_eq_fourier g p)
      rw [this]; exact (𝓕 (hg_cs.toSchwartzMap hg_cd)).continuous.comp (by fun_prop)
    have hm2 : Continuous (pHat f) := by
      have : pHat f = fun p => 𝓕 (hf_cs.toSchwartzMap hf_cd) (p / (2 * Real.pi)) :=
        funext (fun p => pHat_eq_fourier f p)
      rw [this]; exact (𝓕 (hf_cs.toSchwartzMap hf_cd)).continuous.comp (by fun_prop)
    refine ((h1.add h2).const_mul (1 / 2 : ℝ)).mono'
      ((Complex.continuous_conj.comp hm1).mul hm2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_conj]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖pHat g p‖ - ‖pHat f p‖)]
  have hint_r : Integrable (fun r : ℝ => starRingEnd ℂ (g r) * f r) volume :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (hg_cs.comp_left (map_zero _) |>.mul_right)
  have hre_l : (∫ p : ℝ, starRingEnd ℂ (pHat g p) * pHat f p).re =
      ∫ p : ℝ, (starRingEnd ℂ (pHat g p) * pHat f p).re :=
    (Complex.reCLM.integral_comp_comm hint_l).symm
  have hre_r : (∫ r : ℝ, starRingEnd ℂ (g r) * f r).re =
      ∫ r : ℝ, (starRingEnd ℂ (g r) * f r).re :=
    (Complex.reCLM.integral_comp_comm hint_r).symm
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  rw [hre_l, hre_r] at h
  simp_rw [hrf] at h
  rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi)) 2, mul_assoc, h]

/-! ### Part 3: Global Elementary Dispersion Expansion for Airy Scaling -/

private lemma omega_disp_poly_approx {T : ℝ} (hT : 0 ≤ T) (p : ℝ) :
    let A : ℝ := kappa ^ 2 / (kappa ^ 2 + p ^ 2)
    let B : ℝ := Real.exp (-2 * T * (omegaDisp kappa p - kappa))
    |1 - A * B| ≤ (1 / kappa ^ 2 + T / kappa) * p ^ 2 ∧
    |A * B - (1 - (1 / kappa ^ 2 + T / kappa) * p ^ 2)| ≤
      (1 / kappa ^ 4 + 5 * T / (4 * kappa ^ 3) + T ^ 2 / (2 * kappa ^ 2)) * p ^ 4 := by
  have hκ : 0 < kappa := by unfold kappa; norm_num
  set om : ℝ := omegaDisp kappa p
  have hom_ge : kappa ≤ om := omegaDisp_ge_self hκ.le
  have hom_pos : 0 < om := lt_of_lt_of_le hκ hom_ge
  have hom_sq : om ^ 2 = kappa ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hom_diff : om - kappa = p ^ 2 / (om + kappa) := by
    rw [eq_div_iff (by linarith : om + kappa ≠ 0)]; nlinarith
  have hom_diff_nn : 0 ≤ om - kappa := by linarith
  have hom_diff_le : om - kappa ≤ p ^ 2 / (2 * kappa) := by
    rw [hom_diff]; exact div_le_div_of_nonneg_left (sq_nonneg p) (by positivity) (by linarith)
  have hom_err_nn : 0 ≤ p ^ 2 / (2 * kappa) - (om - kappa) := by linarith
  have hom_err_le : p ^ 2 / (2 * kappa) - (om - kappa) ≤ p ^ 4 / (8 * kappa ^ 3) := by
    have hident : p ^ 2 / (2 * kappa) - (om - kappa) = (om - kappa) ^ 2 / (2 * kappa) := by
      field_simp [hκ.ne']; nlinarith
    rw [hident]
    have hsq : (om - kappa) ^ 2 ≤ (p ^ 2 / (2 * kappa)) ^ 2 :=
      pow_le_pow_left₀ hom_diff_nn hom_diff_le 2
    calc (om - kappa) ^ 2 / (2 * kappa)
        ≤ (p ^ 2 / (2 * kappa)) ^ 2 / (2 * kappa) := div_le_div_of_nonneg_right hsq (by positivity)
      _ = p ^ 4 / (8 * kappa ^ 3) := by field_simp [hκ.ne']; ring
  set A : ℝ := kappa ^ 2 / (kappa ^ 2 + p ^ 2)
  set B : ℝ := Real.exp (-2 * T * (om - kappa))
  have hA_pos : 0 < A := by positivity
  have hA_le1 : A ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h1mA : 1 - A = p ^ 2 / (kappa ^ 2 + p ^ 2) := by
    dsimp [A]; field_simp [(show kappa ^ 2 + p ^ 2 ≠ 0 by positivity)]; ring
  have h1mA_le : 1 - A ≤ p ^ 2 / kappa ^ 2 := by
    rw [h1mA]; exact div_le_div_of_nonneg_left (sq_nonneg p) (by positivity) (by nlinarith)
  set x : ℝ := 2 * T * (om - kappa)
  have hx_nn : 0 ≤ x := by positivity
  have hx_le : x ≤ (T / kappa) * p ^ 2 := by
    dsimp [x]
    calc 2 * T * (om - kappa) ≤ 2 * T * (p ^ 2 / (2 * kappa)) :=
          mul_le_mul_of_nonneg_left hom_diff_le (by positivity)
      _ = (T / kappa) * p ^ 2 := by field_simp [hκ.ne']
  have hB_eq : B = Real.exp (-x) := by dsimp [B, x]; congr 1; ring
  have hB_pos : 0 < B := Real.exp_pos _
  have hB_le1 : B ≤ 1 := by rw [hB_eq]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h1mB_le : 1 - B ≤ x := by rw [hB_eq]; linarith [Real.add_one_le_exp (-x)]
  have hB_taylor : 0 ≤ B - (1 - x) ∧ B - (1 - x) ≤ x ^ 2 / 2 := by
    rw [hB_eq]
    constructor
    · linarith [Real.add_one_le_exp (-x)]
    · -- Elementary integral / MVT proof: `f(t) = e^{-t} - (1 - t + t^2/2)` has `f(0) = 0` and `f'(t) = -e^{-t} + 1 - t ≤ 0` for `t ≥ 0`
      let g : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2)
      have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivAt g (-Real.exp (-t) + 1 - t) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          simpa [Function.comp_def] using this
        have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
          have ha := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          have hb := ((hasDerivAt_id t).pow 2).div_const 2
          refine (ha.add hb).congr_deriv ?_; simp
        refine (h1.sub h2).congr_deriv ?_; ring
      have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (Continuous.continuousOn (by fun_prop))
          (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        rw [(hg_deriv t (interior_subset ht)).deriv]
        have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        linarith
      have hgx : g x ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) hx_nn hx_nn
      dsimp [g] at hgx
      simp only [neg_zero, Real.exp_zero, sub_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_self] at hgx
      linarith
  constructor
  · have hnn : 0 ≤ 1 - A * B := by nlinarith
    rw [abs_of_nonneg hnn]
    have hident : 1 - A * B = (1 - A) + A * (1 - B) := by ring
    rw [hident]
    have h2 : A * (1 - B) ≤ 1 - B := by nlinarith
    calc (1 - A) + A * (1 - B) ≤ p ^ 2 / kappa ^ 2 + (T / kappa) * p ^ 2 := by linarith
      _ = (1 / kappa ^ 2 + T / kappa) * p ^ 2 := by ring
  · have hident : A * B - (1 - (1 / kappa ^ 2 + T / kappa) * p ^ 2) =
        (A - 1) * (B - 1) + (A - (1 - p ^ 2 / kappa ^ 2)) + (B - (1 - (T / kappa) * p ^ 2)) := by ring
    rw [hident]
    have hA_err : |A - (1 - p ^ 2 / kappa ^ 2)| ≤ p ^ 4 / kappa ^ 4 := by
      have heq : A - (1 - p ^ 2 / kappa ^ 2) = p ^ 4 / (kappa ^ 2 * (kappa ^ 2 + p ^ 2)) := by
        dsimp [A]; field_simp [hκ.ne', (show kappa ^ 2 + p ^ 2 ≠ 0 by positivity)]; ring
      rw [heq, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hB_err : |B - (1 - (T / kappa) * p ^ 2)| ≤
        (T / (4 * kappa ^ 3) + T ^ 2 / (2 * kappa ^ 2)) * p ^ 4 := by
      have hsplit : B - (1 - (T / kappa) * p ^ 2) =
          (B - (1 - x)) + 2 * T * (p ^ 2 / (2 * kappa) - (om - kappa)) := by
        dsimp [x]; field_simp [hκ.ne']; ring
      have hnn : 0 ≤ B - (1 - (T / kappa) * p ^ 2) := by
        rw [hsplit]; linarith [hB_taylor.1, mul_nonneg (by positivity : 0 ≤ 2 * T) hom_err_nn]
      rw [abs_of_nonneg hnn, hsplit]
      have hx2 : x ^ 2 / 2 ≤ T ^ 2 / (2 * kappa ^ 2) * p ^ 4 := by
        have := pow_le_pow_left₀ hx_nn hx_le 2
        calc x ^ 2 / 2 ≤ ((T / kappa) * p ^ 2) ^ 2 / 2 := div_le_div_of_nonneg_right this (by norm_num)
          _ = T ^ 2 / (2 * kappa ^ 2) * p ^ 4 := by field_simp [hκ.ne']
      have h2t : 2 * T * (p ^ 2 / (2 * kappa) - (om - kappa)) ≤ T / (4 * kappa ^ 3) * p ^ 4 := by
        calc 2 * T * (p ^ 2 / (2 * kappa) - (om - kappa))
            ≤ 2 * T * (p ^ 4 / (8 * kappa ^ 3)) := mul_le_mul_of_nonneg_left hom_err_le (by positivity)
          _ = T / (4 * kappa ^ 3) * p ^ 4 := by field_simp [hκ.ne']; ring
      linarith [hB_taylor.2]
    have hcross : |(A - 1) * (B - 1)| ≤ (T / kappa ^ 3) * p ^ 4 := by
      rw [show (A - 1) * (B - 1) = (1 - A) * (1 - B) by ring, abs_of_nonneg (by nlinarith)]
      calc (1 - A) * (1 - B) ≤ (p ^ 2 / kappa ^ 2) * ((T / kappa) * p ^ 2) :=
            mul_le_mul h1mA_le (le_trans h1mB_le hx_le) (by linarith) (by positivity)
        _ = (T / kappa ^ 3) * p ^ 4 := by field_simp [hκ.ne']
    have htri : |(A - 1) * (B - 1) + (A - (1 - p ^ 2 / kappa ^ 2)) + (B - (1 - (T / kappa) * p ^ 2))| ≤
        |(A - 1) * (B - 1)| + |A - (1 - p ^ 2 / kappa ^ 2)| + |B - (1 - (T / kappa) * p ^ 2)| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    calc |(A - 1) * (B - 1) + (A - (1 - p ^ 2 / kappa ^ 2)) + (B - (1 - (T / kappa) * p ^ 2))|
        ≤ |(A - 1) * (B - 1)| + |A - (1 - p ^ 2 / kappa ^ 2)| + |B - (1 - (T / kappa) * p ^ 2)| := htri
      _ ≤ (T / kappa ^ 3) * p ^ 4 + p ^ 4 / kappa ^ 4 +
            (T / (4 * kappa ^ 3) + T ^ 2 / (2 * kappa ^ 2)) * p ^ 4 := by linarith
      _ = (1 / kappa ^ 4 + 5 * T / (4 * kappa ^ 3) + T ^ 2 / (2 * kappa ^ 2)) * p ^ 4 := by ring

/-! ### Part 4: Proof of Theorem 4.1(i) (`trial:main` part (i)) -/

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun r => ∑ i ∈ s, f i r) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero ℝ ℝ volume
  | insert a s ha ih =>
    have hfun : (fun r => ∑ i ∈ insert a s, f i r) = fun r => f a r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ r : ℝ, (∑ i ∈ s, f i r) = ∑ i ∈ s, ∫ r : ℝ, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun r => ∑ i ∈ insert a s, f i r) = fun r => f a r + ∑ i ∈ s, f i r := by
      ext r; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]


/-! ### Part 5: Smooth Unit Bump Function and Proof of Theorem 4.1(ii) (`trial:main` part (ii)) -/

private lemma exists_unit_bump :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ r : ℝ, r ∉ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) → χ r = 0) ∧
      (∫ r : ℝ, (χ r) ^ 2) = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ b := b.contDiff
  have hb_supp : ∀ r : ℝ, r ∉ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) → b r = 0 := by
    intro r hr
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    apply hr
    exact ⟨by dsimp [b] at hlt; linarith, by dsimp [b] at hlt; linarith⟩
  have hb_cs : HasCompactSupport (b : ℝ → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun r hr => by
      by_contra hnot; exact hr (hb_supp r hnot))
  have hb_sq_int : Integrable (fun r : ℝ => (b r) ^ 2) volume :=
    (by fun_prop : Continuous fun r : ℝ => (b r) ^ 2).integrable_of_hasCompactSupport
      (hb_cs.comp_left (g := fun y : ℝ => y ^ 2) (by simp))
  set I : ℝ := ∫ r : ℝ, (b r) ^ 2
  have hI_pos : 0 < I := by
    have hlow : ∫ _ in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), (1 : ℝ) ≤
        ∫ r in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), (b r) ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hb_sq_int.integrableOn measurableSet_Icc (fun r hr => ?_)
      have hdist : dist r (1 / 2 : ℝ) ≤ b.rIn := by
        rw [Real.dist_eq, abs_le]; dsimp [b]; constructor <;> linarith [hr.1, hr.2]
      rw [b.one_of_mem_closedBall hdist, one_pow]
    have hle_full : ∫ r in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), (b r) ^ 2 ≤ I :=
      setIntegral_le_integral hb_sq_int (ae_of_all _ fun _ => sq_nonneg _)
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)] at hlow
    linarith
  refine ⟨fun r => b r / Real.sqrt I, hb_cd.div_const _, fun r hr => by dsimp only; rw [hb_supp r hr, zero_div], ?_⟩
  have heq : (fun r : ℝ => (b r / Real.sqrt I) ^ 2) = fun r : ℝ => (1 / I) * (b r) ^ 2 := by
    ext r; rw [div_pow, Real.sq_sqrt hI_pos.le]; ring
  rw [heq, integral_const_mul, one_div_mul_cancel hI_pos.ne']


end IsingWeakFieldParticles
