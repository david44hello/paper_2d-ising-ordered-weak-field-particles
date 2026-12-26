-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module

public import IsingWeakFieldParticles.Defs.Basic
public import IsingWeakFieldParticles.Proofs.Sec4Isolation
public import IsingWeakFieldParticles.Proofs.BesselK0
public import IsingWeakFieldParticles.Proofs.Sec2ZeroField
public import IsingWeakFieldParticles.Proofs.Sec3Breakup
public import IsingWeakFieldParticles.Proofs.Sec3Rate
public import IsingWeakFieldParticles.Proofs.Sec4TrialField
public import IsingWeakFieldParticles.Proofs.Sec4MinMax

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Section 1 & Section 3.4: Main Theorem 1.1 (`thm:N1`) and Corollary 1.2 (`cor:N`)

Assembles all five parts of Theorem 1.1 (`thm:N1`) and Corollary 1.2 (`cor:N`) from the
results of Sections 2, 3, and 4.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace IsingWeakFieldParticles

/-- Helper: restricting a measure to a finite set `F` gives the finite sum of Dirac masses. -/
private theorem restrict_finset_eq_sum_dirac (ρ : Measure ℝ) (F : Finset ℝ) :
    ρ.restrict (F : Set ℝ) = ∑ s ∈ F, ρ {s} • Measure.dirac s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Finset.sum_insert ha, ← ih]
    refine Measure.ext fun A hA => ?_
    rw [add_apply, smul_apply, Measure.dirac_apply' a hA, smul_eq_mul,
      Measure.restrict_apply hA, Measure.restrict_apply hA]
    have hdisj : Disjoint (A ∩ {a}) (A ∩ (s : Set ℝ)) :=
      Set.disjoint_iff.mpr fun x ⟨⟨_, hxa⟩, ⟨_, hxs⟩⟩ =>
        ha (by simpa [Set.mem_singleton_iff.mp hxa] using hxs)
    have hunion : A ∩ insert a (s : Set ℝ) = (A ∩ {a}) ∪ (A ∩ (s : Set ℝ)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [hunion, measure_union hdisj (hA.inter s.measurableSet)]
    congr 1
    by_cases hmem : a ∈ A
    · have heq : A ∩ {a} = {a} := by ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor; exact fun h => h.2; rintro rfl; exact ⟨hmem, rfl⟩
      rw [heq, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · have heq : A ∩ {a} = ∅ := by ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨hx, rfl⟩; exact hmem hx
      rw [heq, measure_empty, Set.indicator_of_notMem hmem, mul_zero]

/-- **Theorem 1.1(i) (`thm:N1` part (i)):** For every `u > 0`, `m(u) > μ` strictly; on `[0, 2 μ]`
the spectrum of `M` on `ℋ ⊖ ℂΩ` consists of finitely many eigenvalues, each with finitely many
stable particles; `ρ_u` is a finite sum of point masses on `[0, 2 μ]` with `ρ_u([0, μ]) = 0`;
and each atom of `ρ_u` in `(μ, 2 μ]` is the mass of at least one stable particle created from
the vacuum by the field. -/
theorem thm_1_1_i {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {u : ℝ} (hu : 0 < u) :
    mu < massGap (inp.specU u) ∧
    HasFinitePointSpectrumOn (inp.specU u) (Set.Icc 0 (2 * mu)) ∧
    IsFiniteAtomicOn (inp.rhoU u) (Set.Icc 0 (2 * mu)) ∧
    inp.rhoU u (Set.Icc 0 mu) = 0 ∧
    (∀ s ∈ Set.Ioc mu (2 * mu), 0 < inp.rhoU u {s} →
      s ∈ massSpec (inp.specU u) ∧ (inp.specU u).proj {s} ≠ 0 ∧ inp.visible u s) := by
  have hmu_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
  have hpf := inp.partFour_thm1_1 u hu
  have h33 := lem_3_3 inp hu
  have hgap_ge : mu ≤ massGap (inp.specU u) := h33.2 hpf.1
  have hrho_iio : inp.rhoU u (Set.Iio mu) = 0 := rhoU_Iio_mu inp hu
  -- Step 1: ρ_u({μ}) = 0 by comparing G_u(r) ≤ C r^{-2} e^{-μ r} against c r^{-1/2} e^{-μ r}
  have hrho_mu_zero : inp.rhoU u {mu} = 0 := by
    by_contra hne
    have hfin_mu : inp.rhoU u {mu} < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun x hx => by simp [Set.mem_singleton_iff.mp hx]))
        (measure_Iic_lt_top_of_besselK0_integrable one_pos hrho_iio (inp.Gu_kl u 1 hu one_pos).1 mu)
    have hm_pos : 0 < (inp.rhoU u {mu}).toReal := ENNReal.toReal_pos hne hfin_mu.ne
    obtain ⟨_, _, C, _, hC, _, _, hG0_r2, _⟩ := prop_2_1 inp.toPublishedZeroFieldInputs
    set Kconst : ℝ := (inp.rhoU u {mu}).toReal * (1 / (2 * Real.pi)) * Real.exp (-1) * mu ^ (-(1 / 2 : ℝ))
    have hKconst_pos : 0 < Kconst := by positivity
    -- For every r ≥ 1, Kconst * r^{-1/2} * e^{-μ r} ≤ C * r^{-2} * e^{-μ r}, so Kconst * r^{3/2} ≤ C
    have hbound_r : ∀ r : ℝ, 1 ≤ r → Kconst * r ^ (-(1 / 2 : ℝ)) ≤ C * r ^ (-2 : ℝ) := by
      intro r hr
      have hr0 : 0 < r := by linarith
      have hGu_le : inp.Gu u r ≤ C * r ^ (-2 : ℝ) * Real.exp (-mu * r) :=
        le_trans (by linarith [((cor_3_2 inp).1 u r hu hr0).1]) (hG0_r2 r hr)
      have hGu_ge : Kconst * r ^ (-(1 / 2 : ℝ)) * Real.exp (-mu * r) ≤ inp.Gu u r := by
        rw [(inp.Gu_kl u r hu hr0).2]
        unfold klTransform
        have hnn : 0 ≤ᵐ[inp.rhoU u] fun s => (1 / (2 * Real.pi)) * besselK0 (s * r) := by
          filter_upwards [ae_ge_mu_of_Iio_zero (hrho_iio)] with s hs
          exact mul_nonneg (by positivity) (besselK0_pos (mul_pos (lt_of_lt_of_le hmu_pos hs) hr0)).le
        have hsing : (∫ s in ({mu} : Set ℝ), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂(inp.rhoU u)) ≤
            ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂(inp.rhoU u) :=
          setIntegral_le_integral (inp.Gu_kl u r hu hr0).1 hnn
        have heval : (∫ s in ({mu} : Set ℝ), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂(inp.rhoU u)) =
            (inp.rhoU u {mu}).toReal * ((1 / (2 * Real.pi)) * besselK0 (mu * r)) := by
          rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]
        have hK0_ge := besselK0_ge_sqrt_exp (w := mu * r) (by unfold mu kappa; nlinarith)
        have hpow_mul : (mu * r) ^ (-(1 / 2 : ℝ)) = mu ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow hmu_pos.le hr0.le
        rw [hpow_mul] at hK0_ge
        calc Kconst * r ^ (-(1 / 2 : ℝ)) * Real.exp (-mu * r)
            = (inp.rhoU u {mu}).toReal * ((1 / (2 * Real.pi)) *
                (Real.exp (-1) * (mu ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) * Real.exp (-(mu * r)))) := by
              dsimp only [Kconst]; rw [neg_mul]; ring
          _ ≤ (inp.rhoU u {mu}).toReal * ((1 / (2 * Real.pi)) * besselK0 (mu * r)) := by
              apply mul_le_mul_of_nonneg_left _ hm_pos.le
              exact mul_le_mul_of_nonneg_left hK0_ge (by positivity)
          _ = ∫ s in ({mu} : Set ℝ), (1 / (2 * Real.pi)) * besselK0 (s * r) ∂(inp.rhoU u) := heval.symm
          _ ≤ ∫ s, (1 / (2 * Real.pi)) * besselK0 (s * r) ∂(inp.rhoU u) := hsing
      exact le_of_mul_le_mul_right (le_trans hGu_ge hGu_le) (Real.exp_pos (-mu * r))
    -- Pick r large enough that r ≥ 1 and Kconst * r > C (since r^{3/2} ≥ r for r ≥ 1)
    set r : ℝ := max 1 (C / Kconst + 1)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hr0 : 0 < r := by linarith
    have hbr := hbound_r r hr1
    have hmul := mul_le_mul_of_nonneg_right hbr (Real.rpow_pos_of_pos hr0 (2 : ℝ)).le
    have hlhs : Kconst * r ^ (-(1 / 2 : ℝ)) * r ^ (2 : ℝ) = Kconst * r ^ (3 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hr0]; norm_num
    have hrhs : C * r ^ (-2 : ℝ) * r ^ (2 : ℝ) = C := by
      rw [mul_assoc, ← Real.rpow_add hr0]; norm_num
    rw [hlhs, hrhs] at hmul
    have hr_le_r32 : r ≤ r ^ (3 / 2 : ℝ) := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hC_lt : C < Kconst * r := by
      have : C / Kconst < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := (div_lt_iff₀ hKconst_pos).mp this
      linarith
    nlinarith
  have hrho_Icc0mu : inp.rhoU u (Set.Icc 0 mu) = 0 := by
    have hsub : Set.Icc (0 : ℝ) mu ⊆ Set.Iio mu ∪ {mu} := fun x hx => by
      rcases lt_or_eq_of_le hx.2 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Set.mem_singleton_iff.mpr heq)
    exact measure_mono_null hsub (measure_union_null hrho_iio hrho_mu_zero)
  -- Step 2: Strict mass gap μ < massGap (specU u) via finite point spectrum on [0, 3μ/2]
  have hgap_gt : mu < massGap (inp.specU u) := by
    obtain ⟨δ,hδ_pos,hproj_ioo⟩ := above_finite hmu_pos (hpf.2.2 _ (by linarith))
    have hrho_ioo : inp.rhoU u (Set.Ioo mu (mu + δ)) = 0 :=
      (kl_same_null_sets_thm inp hu).1 (Set.Ioo mu (mu + δ)) measurableSet_Ioo
        (fun _ hx => lt_trans hmu_pos hx.1) hproj_ioo
    have hrho_gap : inp.rhoU u (Set.Iio (mu + δ)) = 0 := by
      have hsub : Set.Iio (mu + δ) ⊆ (Set.Iio mu ∪ {mu}) ∪ Set.Ioo mu (mu + δ) := fun x hx => by
        rcases lt_trichotomy x mu with hlt | rfl | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hgt, hx⟩
      exact measure_mono_null hsub
        (measure_union_null (measure_union_null hrho_iio hrho_mu_zero) hrho_ioo)
    -- Exponential decay G_u(r) ≤ (exp(μ+δ) * G_u(1)) * exp(-(μ+δ) r) for r ≥ 1
    have hGu1_nn : 0 ≤ inp.Gu u 1 := by
      rw [(inp.Gu_kl u 1 hu one_pos).2]; unfold klTransform
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_ge_mu_of_Iio_zero (hrho_iio)] with s hs
      exact mul_nonneg (by positivity) (besselK0_pos (by linarith)).le
    have hproj_gap : (inp.specU u).proj (Set.Iio (mu + δ)) = 0 := by
      apply spectral_gap_of_exp_decay inp hu (by linarith)
      refine ⟨Real.exp (mu + δ) * inp.Gu u 1, mul_nonneg (Real.exp_pos _).le hGu1_nn, fun r hr => ?_⟩
      have hr0 : 0 < r := by linarith
      rw [(inp.Gu_kl u r hu hr0).2, (inp.Gu_kl u 1 hu one_pos).2]
      unfold klTransform
      have hexp_eq : Real.exp (mu + δ) * (∫ s, (1 / (2 * Real.pi)) * besselK0 (s * 1) ∂(inp.rhoU u)) *
          Real.exp (-(mu + δ) * r) =
          ∫ s, Real.exp (-(mu + δ) * (r - 1)) * ((1 / (2 * Real.pi)) * besselK0 (s * 1)) ∂(inp.rhoU u) := by
        rw [integral_const_mul (Real.exp (-(mu + δ) * (r - 1)))]
        have h1 : Real.exp (mu + δ) * Real.exp (-(mu + δ) * r) = Real.exp (-(mu + δ) * (r - 1)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (mu + δ) * (∫ s, (1 / (2 * Real.pi)) * besselK0 (s * 1) ∂(inp.rhoU u)) *
              Real.exp (-(mu + δ) * r)
            = (Real.exp (mu + δ) * Real.exp (-(mu + δ) * r)) *
                (∫ s, (1 / (2 * Real.pi)) * besselK0 (s * 1) ∂(inp.rhoU u)) := by ring
          _ = Real.exp (-(mu + δ) * (r - 1)) *
                (∫ s, (1 / (2 * Real.pi)) * besselK0 (s * 1) ∂(inp.rhoU u)) := by rw [h1]
      rw [hexp_eq]
      refine integral_mono_ae (inp.Gu_kl u r hu hr0).1
        ((inp.Gu_kl u 1 hu one_pos).1.const_mul _) ?_
      have hae_gap : ∀ᵐ s ∂(inp.rhoU u), mu + δ ≤ s := by
        rw [ae_iff]
        have hset : {s : ℝ | ¬ mu + δ ≤ s} = Set.Iio (mu + δ) := by ext s; simp [not_le]
        rw [hset]; exact hrho_gap
      filter_upwards [hae_gap] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs
      rw [mul_one]
      have hK_le := besselK0_mul_le_exp_mul hs_pos hr
      have hexp_le : Real.exp (-s * (r - 1)) ≤ Real.exp (-(mu + δ) * (r - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (1 / (2 * Real.pi)) * besselK0 (s * r)
          ≤ (1 / (2 * Real.pi)) * (Real.exp (-s * (r - 1)) * besselK0 s) :=
            mul_le_mul_of_nonneg_left hK_le (by positivity)
        _ ≤ (1 / (2 * Real.pi)) * (Real.exp (-(mu + δ) * (r - 1)) * besselK0 s) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_le (besselK0_pos hs_pos).le) (by positivity)
        _ = Real.exp (-(mu + δ) * (r - 1)) * ((1 / (2 * Real.pi)) * besselK0 s) := by ring
    -- Deduce massGap ≥ μ + δ > μ
    have hmem_spec : massGap (inp.specU u) ∈ Set.Ici (mu + δ) := by
      by_contra hlt
      have hs_lt : massGap (inp.specU u) < mu + δ := not_le.mp hlt
      set ε := (mu + δ - massGap (inp.specU u)) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have hsub : Set.Ioo (massGap (inp.specU u) - ε) (massGap (inp.specU u) + ε) ⊆ Set.Iio (mu + δ) :=
        fun x hx => by simp only [Set.mem_Iio, Set.mem_Ioo] at hx ⊢; dsimp only [ε] at hx; linarith
      have hzero : (inp.specU u).proj (Set.Ioo (massGap (inp.specU u) - ε) (massGap (inp.specU u) + ε)) = 0 := by
        rw [← Set.inter_eq_left.mpr hsub, (inp.specU u).proj_inter _ _ measurableSet_Ioo measurableSet_Iio, hproj_gap]
        simp
      exact hpf.1 ε hε hzero
    exact lt_of_lt_of_le (by linarith) hmem_spec
  -- Step 3: Finite point spectrum on [0, 2μ] and finite atomicity of ρ_u on [0, 2μ]
  have hfin_spec : HasFinitePointSpectrumOn (inp.specU u) (Set.Icc 0 (2 * mu)) :=
    hpf.2.2 (2 * mu) (by linarith)
  have hfin_atom : IsFiniteAtomicOn (inp.rhoU u) (Set.Icc 0 (2 * mu)) := by
    obtain ⟨F, hF_mem, _, hsumF⟩ := hfin_spec
    refine ⟨F, fun s hs => (hF_mem s hs).1, ?_⟩
    set D : Set ℝ := (Set.Icc 0 (2 * mu) \ (F : Set ℝ)) ∩ Set.Ioi 0
    have hD_meas : MeasurableSet D := (measurableSet_Icc.diff F.measurableSet).inter measurableSet_Ioi
    have hproj_D : (inp.specU u).proj D = 0 :=
      proj_eq_zero_of_disjoint_finset (inp.specU u) measurableSet_Icc hD_meas
        (fun x hx => hx.1.1) hsumF (fun s hs hmem => hmem.1.2 hs)
    have hrho_D : inp.rhoU u D = 0 :=
      (kl_same_null_sets_thm inp hu).1 D hD_meas (fun _ hx => hx.2) hproj_D
    have hdiff_zero : inp.rhoU u (Set.Icc 0 (2 * mu) \ (F : Set ℝ)) = 0 := by
      have hsub : Set.Icc 0 (2 * mu) \ (F : Set ℝ) ⊆ {(0 : ℝ)} ∪ D := fun x hx => by
        rcases eq_or_lt_of_le hx.1.1 with rfl | hpos
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hpos⟩
      exact measure_mono_null hsub (measure_union_null (inp.rhoU_zero_mass u hu) hrho_D)
    have hF_sub : (F : Set ℝ) ⊆ Set.Icc 0 (2 * mu) := fun s hs => (hF_mem s hs).1
    have hres_eq : (inp.rhoU u).restrict (Set.Icc 0 (2 * mu)) = (inp.rhoU u).restrict (F : Set ℝ) := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      have hsplit : A ∩ Set.Icc 0 (2 * mu) = (A ∩ (F : Set ℝ)) ∪ (A ∩ (Set.Icc 0 (2 * mu) \ (F : Set ℝ))) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨hxA, hxI⟩
          by_cases hxF : x ∈ (F : Set ℝ)
          · exact Or.inl ⟨hxA, hxF⟩
          · exact Or.inr ⟨hxA, hxI, hxF⟩
        · rintro (⟨hxA, hxF⟩ | ⟨hxA, hxI, _⟩)
          · exact ⟨hxA, hF_sub hxF⟩
          · exact ⟨hxA, hxI⟩
      have hdisj : Disjoint (A ∩ (F : Set ℝ)) (A ∩ (Set.Icc 0 (2 * mu) \ (F : Set ℝ))) :=
        Set.disjoint_iff.mpr fun x ⟨⟨_, hxF⟩, ⟨_, _, hnotF⟩⟩ => hnotF hxF
      rw [hsplit, measure_union hdisj (hA.inter (measurableSet_Icc.diff F.measurableSet)),
        measure_mono_null Set.inter_subset_right hdiff_zero, add_zero]
    rw [hres_eq, restrict_finset_eq_sum_dirac]
  refine ⟨hgap_gt, hfin_spec, hfin_atom, hrho_Icc0mu, ?_⟩
  intro s hs hs_atom
  exact (kl_same_null_sets_thm inp hu).2 s (lt_trans hmu_pos hs.1) hs_atom

/-- **Theorem 3.5 (`rate:main`) applied to `PublishedBreakupInputs`:**
For `μ ≤ a < b ≤ 2 μ`, there are `c, u_0 > 0` such that for `0 < u ≤ u_0`, `ρ_u` has at least
`⌈c log (1/u)⌉` distinct atoms in `(a, b)`. -/
theorem thm_3_5 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {a b : ℝ} (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu) :
    ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
      ((Nat.ceil (c * Real.log (1 / u)) : ℕ) : ℕ∞) ≤ atomCount (inp.rhoU u) (Set.Ioo a b) := by
  have hmu_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
  obtain ⟨_, ⟨ρ0, hρ0_supp, hρ0_kl, hρ0_dens⟩, C0, _, hC0, _, _, _, hG0_dec⟩ :=
    prop_2_1 inp.toPublishedZeroFieldInputs
  -- Line-Laplace identity for ρ0 and ρ_u at all t ≥ 1
  have hlap0 : ∀ t : ℝ, 1 ≤ t →
      Integrable (fun y : ℝ => inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2))) ∧
      Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) ρ0 ∧
      lineLaplace ρ0 t = ∫ y : ℝ, inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) :=
    fun t ht => lineLaplace_eq_integral_klTransform one_pos hC0.le hρ0_supp
      (fun r hr => hρ0_kl r (by linarith)) hG0_dec ht
  have hlapu : ∀ (u t : ℝ), 0 < u → 1 ≤ t →
      Integrable (fun y : ℝ => inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2))) ∧
      Integrable (fun s : ℝ => Real.exp (-t * s) / (2 * s)) (inp.rhoU u) ∧
      lineLaplace (inp.rhoU u) t = ∫ y : ℝ, inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2)) := by
    intro u t hu ht
    refine lineLaplace_eq_integral_klTransform one_pos hC0.le (rhoU_Iio_mu inp hu)
      (fun r hr => inp.Gu_kl u r hu (by linarith)) (fun r hr => ?_) ht
    have hclose := ((cor_3_2 inp).1 u r hu (by linarith)).1
    linarith [hG0_dec r hr]
  -- Bound M_u² - M_0² ≤ C1 * u for 0 < u ≤ 1/2
  set χ : ℝ := ∫ x : ℝ × ℝ, inp.G0Radial (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))
  have hχ_nn : 0 ≤ χ := by
    have h1 := prop_2_2 inp (u := 1) zero_le_one
    linarith [h1.2.1, h1.2.2]
  have hM0_nn : 0 ≤ M0 := Real.rpow_nonneg (by positivity) _
  set C1 : ℝ := 2 * M0 * χ + χ ^ 2 + 1
  have hC1_pos : 0 < C1 := by positivity
  have hdiff_pt : ∀ (u r : ℝ), 0 < u → u ≤ 1 / 2 → 0 < r →
      0 ≤ inp.G0Radial r - inp.Gu u r ∧ inp.G0Radial r - inp.Gu u r ≤ C1 * u := by
    intro u r hu hu_half hr
    have hclose := (cor_3_2 inp).1 u r hu hr
    have hjump := prop_2_2 inp hu.le
    have hMu_nn : 0 ≤ inp.Mu u - M0 := hjump.2.1
    have hMu_le : inp.Mu u - M0 ≤ u * χ := hjump.2.2
    have hsq : inp.Mu u ^ 2 - M0 ^ 2 ≤ C1 * u := by
      have hfac : inp.Mu u ^ 2 - M0 ^ 2 = (inp.Mu u - M0) * (2 * M0 + (inp.Mu u - M0)) := by ring
      rw [hfac]
      have h2 : 2 * M0 + (inp.Mu u - M0) ≤ 2 * M0 + χ := by nlinarith
      have h3 : (inp.Mu u - M0) * (2 * M0 + (inp.Mu u - M0)) ≤ (u * χ) * (2 * M0 + χ) :=
        mul_le_mul hMu_le h2 (by linarith) (mul_nonneg hu.le hχ_nn)
      dsimp only [C1]; nlinarith
    exact ⟨hclose.1, le_trans hclose.2 hsq⟩
  -- Constants C_F and C_rate
  have hF0_nn : 0 ≤ lineLaplace ρ0 1 := by
    unfold lineLaplace
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_ge_mu_of_Iio_zero (hρ0_supp)] with s hs
    exact div_nonneg (Real.exp_pos _).le (by linarith)
  set C_F : ℝ := lineLaplace ρ0 1 + 1
  have hCF_pos : 0 < C_F := by linarith
  set C_rate : ℝ := 2 * C1 / mu + 2 * C0 / (mu * Real.log 2) + 1
  have hCrate_pos : 0 < C_rate := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  -- Apply rate_main_analytic
  refine rate_main_analytic (ρ0 := ρ0) (ρu := inp.rhoU) (C_F := C_F) (C_rate := C_rate)
    ha hab hb hCF_pos hCrate_pos hρ0_supp hρ0_dens (fun t ht => (hlap0 t ht).2.1)
    (fun u hu => rhoU_Iio_mu inp hu)
    (fun u hu => (thm_1_1_i inp hu).2.2.1)
    (fun u t hu ht => (hlapu u t hu ht).2.1)
    (fun u hu _ => ?_)
    (fun u t hu hu_half ht => ?_)
  · -- F_u(1) ≤ C_F
    rw [(hlapu u 1 hu le_rfl).2.2]
    have hle : (∫ y : ℝ, inp.Gu u (Real.sqrt (1 ^ 2 + y ^ 2))) ≤
        ∫ y : ℝ, inp.G0Radial (Real.sqrt (1 ^ 2 + y ^ 2)) := by
      refine integral_mono (hlapu u 1 hu le_rfl).1 (hlap0 1 le_rfl).1 fun y => ?_
      have hr : 0 < Real.sqrt (1 ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith [((cor_3_2 inp).1 u _ hu hr).1]
    rw [← (hlap0 1 le_rfl).2.2] at hle
    dsimp only [C_F]; linarith
  · -- 0 ≤ F_0(t) - F_u(t) ≤ C_rate * u * log (1 / u)
    rw [(hlap0 t ht).2.2, (hlapu u t hu ht).2.2, ← integral_sub (hlap0 t ht).1 (hlapu u t hu ht).1]
    have hnn_int : ∀ y : ℝ, 0 ≤ inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) -
        inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2)) := fun y =>
      ((cor_3_2 inp).1 u _ hu (Real.sqrt_pos.mpr (by nlinarith))).1
    refine ⟨integral_nonneg hnn_int, ?_⟩
    set Y : ℝ := (1 / mu) * Real.log (1 / u)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (1 / u) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hu]; linarith)
    have hY_pos : 0 < Y := mul_pos (by positivity) (lt_of_lt_of_le hlog2 hlog_ge)
    -- Dominator g(y) = if |y| ≤ Y then C1 * u else C0 * exp (-mu * |y|)
    let g : ℝ → ℝ := fun y => if |y| ≤ Y then C1 * u else C0 * Real.exp (-mu * |y|)
    have hIcc_eq : {y : ℝ | |y| ≤ Y} = Set.Icc (-Y) Y := by ext y; simp [abs_le]
    have hexp_Ioi : IntegrableOn (fun y : ℝ => Real.exp (-mu * y)) (Set.Ioi Y) :=
      integrableOn_exp_mul_Ioi (by linarith) Y
    have hexp_Ioi_val : ∫ y in Set.Ioi Y, Real.exp (-mu * y) = Real.exp (-mu * Y) / mu := by
      rw [integral_exp_mul_Ioi (by linarith) Y]
      ring
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hexp_Iio : IntegrableOn (fun y : ℝ => Real.exp (-mu * (-y))) (Set.Iio (-Y)) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi Y = Set.Iio (-Y) := by ext y; simp
      have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (s := Set.Ioi Y) (f := fun y => Real.exp (-mu * y))).mpr hexp_Ioi
      simpa [hpre, Function.comp_def] using hcomp
    have hexp_Iio_val : ∫ y in Set.Iio (-Y), Real.exp (-mu * (-y)) = Real.exp (-mu * Y) / mu := by
      rw [← hexp_Ioi_val, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hcomp := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
        (Set.indicator (Set.Ioi Y) (fun y => Real.exp (-mu * y)))
      rw [← hcomp]
      congr 1; ext y
      by_cases hy : y < -Y
      · have hy1 : y ∈ Set.Iio (-Y) := Set.mem_Iio.mpr hy
        have hy2 : -y ∈ Set.Ioi Y := Set.mem_Ioi.mpr (by linarith)
        rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
      · have hy1 : y ∉ Set.Iio (-Y) := by simpa [Set.mem_Iio] using hy
        have hy2 : -y ∉ Set.Ioi Y := by simp [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
    have hg_Icc : IntegrableOn g (Set.Icc (-Y) Y) := by
      refine (integrableOn_const (C := C1 * u) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).congr_fun ?_ measurableSet_Icc
      intro y hy; dsimp only [g]; rw [if_pos (abs_le.mpr hy)]
    have hg_Ioi : IntegrableOn g (Set.Ioi Y) := by
      have h1 : IntegrableOn (fun y : ℝ => C0 * Real.exp (-mu * y)) (Set.Ioi Y) :=
        Integrable.const_mul hexp_Ioi C0
      refine h1.congr_fun ?_ measurableSet_Ioi
      intro y hy; have hy' : Y < y := Set.mem_Ioi.mp hy
      dsimp only [g]; rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
    have hg_Iio : IntegrableOn g (Set.Iio (-Y)) := by
      have h1 : IntegrableOn (fun y : ℝ => C0 * Real.exp (-mu * (-y))) (Set.Iio (-Y)) :=
        Integrable.const_mul hexp_Iio C0
      refine h1.congr_fun ?_ measurableSet_Iio
      intro y hy; have hy' : y < -Y := Set.mem_Iio.mp hy
      dsimp only [g]; rw [if_neg (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
    have huniv_split : (Set.univ : Set ℝ) = Set.Iio (-Y) ∪ (Set.Icc (-Y) Y ∪ Set.Ioi Y) := by
      ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
      rcases lt_or_ge y (-Y) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt y Y with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)
    have hg_int : Integrable g volume := by
      rw [← integrableOn_univ, huniv_split]
      exact hg_Iio.union (hg_Icc.union hg_Ioi)
    have hmono : (∫ y : ℝ, (inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) -
        inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2)))) ≤ ∫ y : ℝ, g y := by
      refine integral_mono ((hlap0 t ht).1.sub (hlapu u t hu ht).1) hg_int fun y => ?_
      have hr1 : 1 ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
        calc (1 : ℝ) ≤ t := ht
          _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hr0 : 0 < Real.sqrt (t ^ 2 + y ^ 2) := by linarith
      dsimp only [g]
      split_ifs with hy
      · exact (hdiff_pt u _ hu hu_half hr0).2
      · have hGu_nn : 0 ≤ inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2)) := by
          rw [(inp.Gu_kl u _ hu hr0).2]; unfold klTransform
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_ge_mu_of_Iio_zero (rhoU_Iio_mu inp hu)] with s hs
          exact mul_nonneg (by positivity) (besselK0_pos (mul_pos (lt_of_lt_of_le hmu_pos hs) hr0)).le
        have habs_le : |y| ≤ Real.sqrt (t ^ 2 + y ^ 2) := by
          calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
            _ ≤ Real.sqrt (t ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        calc inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) - inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2))
            ≤ inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) := by linarith
          _ ≤ C0 * Real.exp (-mu * Real.sqrt (t ^ 2 + y ^ 2)) := hG0_dec _ hr1
          _ ≤ C0 * Real.exp (-mu * |y|) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC0.le
    have hg_eval : ∫ y : ℝ, g y = 2 * Y * (C1 * u) + 2 * C0 * (Real.exp (-mu * Y) / mu) := by
      rw [← setIntegral_univ, huniv_split]
      have hd1 : Disjoint (Set.Iio (-Y)) (Set.Icc (-Y) Y ∪ Set.Ioi Y) :=
        Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ => by
          have hy1 : y < -Y := Set.mem_Iio.mp h1
          rcases h2 with h2a | h2b
          · linarith [h2a.1]
          · have hy2 : Y < y := Set.mem_Ioi.mp h2b
            linarith
      have hd2 : Disjoint (Set.Icc (-Y) Y) (Set.Ioi Y) :=
        Set.disjoint_iff.mpr fun y ⟨⟨_, h1⟩, h2⟩ => by linarith [Set.mem_Ioi.mp h2]
      rw [setIntegral_union hd1 (measurableSet_Icc.union measurableSet_Ioi) hg_Iio (hg_Icc.union hg_Ioi),
        setIntegral_union hd2 measurableSet_Ioi hg_Icc hg_Ioi]
      have hval_Icc : ∫ y in Set.Icc (-Y) Y, g y = 2 * Y * (C1 * u) := by
        have hcon : ∫ y in Set.Icc (-Y) Y, g y = ∫ _ in Set.Icc (-Y) Y, (C1 * u) := by
          refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
          dsimp only [g]; rw [if_pos (abs_le.mpr hy)]
        rw [hcon, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      have hval_Ioi : ∫ y in Set.Ioi Y, g y = C0 * (Real.exp (-mu * Y) / mu) := by
        have hcon : ∫ y in Set.Ioi Y, g y = ∫ y in Set.Ioi Y, C0 * Real.exp (-mu * y) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
          have hy' : Y < y := Set.mem_Ioi.mp hy
          dsimp only [g]; rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
        rw [hcon, integral_const_mul, hexp_Ioi_val]
      have hval_Iio : ∫ y in Set.Iio (-Y), g y = C0 * (Real.exp (-mu * Y) / mu) := by
        have hcon : ∫ y in Set.Iio (-Y), g y = ∫ y in Set.Iio (-Y), C0 * Real.exp (-mu * (-y)) := by
          refine setIntegral_congr_fun measurableSet_Iio fun y hy => ?_
          have hy' : y < -Y := Set.mem_Iio.mp hy
          dsimp only [g]; rw [if_neg (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
        rw [hcon, integral_const_mul, hexp_Iio_val]
      rw [hval_Icc, hval_Ioi, hval_Iio]; ring
    have hexpY : Real.exp (-mu * Y) = u := by
      dsimp only [Y]
      have harg : -mu * (1 / mu * Real.log (1 / u)) = Real.log u := by
        rw [one_div u, Real.log_inv]; field_simp [hmu_pos.ne']
      rw [harg, Real.exp_log hu]
    have hterm2 : 2 * C0 * (u / mu) ≤ (2 * C0 / (mu * Real.log 2)) * u * Real.log (1 / u) := by
      have h1 : 1 ≤ Real.log (1 / u) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C0 * (u / mu))
      have hrhs : 2 * C0 * (u / mu) * (Real.log (1 / u) / Real.log 2) =
          (2 * C0 / (mu * Real.log 2)) * u * Real.log (1 / u) := by ring
      linarith
    have hterm1 : 2 * Y * (C1 * u) = (2 * C1 / mu) * u * Real.log (1 / u) := by
      dsimp only [Y]; ring
    have hpos_ul : 0 ≤ u * Real.log (1 / u) := mul_nonneg hu.le (le_trans hlog2.le hlog_ge)
    calc (∫ y : ℝ, (inp.G0Radial (Real.sqrt (t ^ 2 + y ^ 2)) -
          inp.Gu u (Real.sqrt (t ^ 2 + y ^ 2))))
        ≤ ∫ y : ℝ, g y := hmono
      _ = 2 * Y * (C1 * u) + 2 * C0 * (u / mu) := by rw [hg_eval, hexpY]
      _ ≤ (2 * C1 / mu) * u * Real.log (1 / u) +
            (2 * C0 / (mu * Real.log 2)) * u * Real.log (1 / u) := by linarith
      _ ≤ C_rate * u * Real.log (1 / u) := by
            dsimp only [C_rate]; nlinarith

/-- **Theorem 1.1(iii) (`thm:N1` part (iii)):** For `μ ≤ a < b ≤ 2 μ`, the number of distinct
atoms of `ρ_u` in `(a, b)` tends to `∞` as `u → 0⁺`, and `sup_{s ∈ (a, b)} ρ_u({s}) → 0`. -/
theorem thm_1_1_iii {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) {a b : ℝ} (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu) :
    Tendsto (fun u : ℝ => atomCount (inp.rhoU u) (Set.Ioo a b)) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) ∧
    Tendsto (fun u : ℝ => ⨆ s : Set.Ioo a b, (inp.rhoU u {s.1}).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hmu_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
  constructor
  · -- Part 1: atomCount → ∞ immediately from thm_3_5
    obtain ⟨c, u0, hc, hu0, hrate⟩ := thm_3_5 inp ha hab hb
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N
    set δ : ℝ := min u0 (Real.exp (-((N : ℝ) + 2) / c))
    have hδ_pos : 0 < δ := lt_min hu0 (Real.exp_pos _)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with u ⟨hu_pos, hu_lt⟩
    have hu_le0 : u ≤ u0 := le_trans hu_lt.le (min_le_left _ _)
    have hu_exp : u < Real.exp (-((N : ℝ) + 2) / c) := lt_of_lt_of_le hu_lt (min_le_right _ _)
    have hlog_gt : ((N : ℝ) + 2) / c < Real.log (1 / u) := by
      have h1 : Real.log u < -((N : ℝ) + 2) / c := by
        rw [← Real.log_exp (-((N : ℝ) + 2) / c)]
        exact Real.log_lt_log hu_pos hu_exp
      rw [neg_div] at h1
      rw [one_div, Real.log_inv]
      linarith
    have hcl : (N : ℝ) < c * Real.log (1 / u) := by
      have := (div_lt_iff₀ hc).mp hlog_gt
      linarith
    have hN_lt_ceil : N < Nat.ceil (c * Real.log (1 / u)) := Nat.lt_ceil.mpr hcl
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hN_lt_ceil) (hrate u hu_pos hu_le0)
  · -- Part 2: sup_{s ∈ (a, b)} ρ_u({s}) → 0 via lem_3_4
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    -- Uniform bound on ρ_u([a, b]) for u > 0
    have hbdd_u : ∀ u : ℝ, 0 < u →
        BddAbove (Set.range (fun s : Set.Ioo a b => (inp.rhoU u {s.1}).toReal)) := by
      intro u hu
      have hfin : inp.rhoU u (Set.Iic b) < ⊤ :=
        measure_Iic_lt_top_of_besselK0_integrable one_pos (rhoU_Iio_mu inp hu)
          (inp.Gu_kl u 1 hu one_pos).1 b
      refine ⟨(inp.rhoU u (Set.Iic b)).toReal, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact ENNReal.toReal_mono hfin.ne (measure_mono (fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]; exact le_of_lt s.2.2))
    have hsup_nonneg : ∀ u : ℝ, 0 < u →
        0 ≤ ⨆ s : Set.Ioo a b, (inp.rhoU u {s.1}).toReal := by
      intro u hu
      have : Nonempty (Set.Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
      exact le_ciSup_of_le (hbdd_u u hu) ⟨(a + b) / 2, by linarith, by linarith⟩ ENNReal.toReal_nonneg
    -- Extract sequences u_n → 0⁺ and s_n ∈ (a, b) with ρ_{u_n}({s_n}).toReal ≥ ε / 2
    have hex : ∀ n : ℕ, ∃ (u : ℝ) (s : ℝ),
        0 < u ∧ u < 1 / ((n + 1 : ℕ) : ℝ) ∧ s ∈ Set.Ioo a b ∧ ε / 2 ≤ (inp.rhoU u {s}).toReal := by
      intro n
      have hmem : Set.Ioo (0 : ℝ) (1 / ((n + 1 : ℕ) : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      obtain ⟨u, hdist, hu0, hult⟩ := (hfreq.and_eventually hmem).exists
      have hsup_ge : ε ≤ ⨆ s : Set.Ioo a b, (inp.rhoU u {s.1}).toReal := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nonneg u hu0)] using hdist
      have hlt_sup : ε / 2 < ⨆ s : Set.Ioo a b, (inp.rhoU u {s.1}).toReal := by linarith
      have : Nonempty (Set.Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
      obtain ⟨⟨s, hs⟩, hs_gt⟩ := exists_lt_of_lt_ciSup hlt_sup
      exact ⟨u, s, hu0, hult, hs, hs_gt.le⟩
    choose u s hu_pos hu_lt hs_mem hs_mass using hex
    -- Compactness of [a, b] yields a subsequence s_{φ n} → s_* ∈ [a, b]
    obtain ⟨sStar, hsStar_mem, φ, hφ_mono, hs_lim⟩ :=
      isCompact_Icc.tendsto_subseq (x := s) (fun n => ⟨le_of_lt (hs_mem n).1, le_of_lt (hs_mem n).2⟩)
    have hu_lim : Tendsto (fun n => u (φ n)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (hu_pos (φ n))⟩
      have hu0 : Tendsto u atTop (𝓝 (0 : ℝ)) :=
        squeeze_zero (fun n => (hu_pos n).le) (fun n => (hu_lt n).le)
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact hu0.comp hφ_mono.tendsto_atTop
    -- Apply lem_3_4 to ρ0 from prop_2_1
    obtain ⟨_, ⟨ρ0, hρ0_supp, hρ0_kl, hρ0_dens⟩, _⟩ := prop_2_1 inp.toPublishedZeroFieldInputs
    have hvague := lem_3_4 inp hρ0_supp hρ0_kl
    -- Show ρ0({sStar}) = 0
    have hρ0_sing : ρ0 {sStar} = 0 := by
      have hsStar_Icc : sStar ∈ Set.Icc mu (2 * mu) := ⟨le_trans ha hsStar_mem.1, le_trans hsStar_mem.2 hb⟩
      have h1 : ρ0 {sStar} = (ρ0.restrict (Set.Icc mu (2 * mu))) {sStar} := by
        rw [Measure.restrict_apply (measurableSet_singleton sStar),
          Set.singleton_inter_of_mem hsStar_Icc]
      rw [h1, hρ0_dens, Measure.restrict_apply (measurableSet_singleton sStar),
        Set.singleton_inter_of_mem hsStar_Icc]
      unfold rho0TwoWallMeasure
      rw [withDensity_apply _ (measurableSet_singleton sStar), Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, lintegral_zero_measure]
    -- For every δ > 0, ε / 2 ≤ (ρ0 (Icc (sStar - 2δ) (sStar + 2δ))).toReal
    have hle_ball : ∀ δ : ℝ, 0 < δ → ε / 2 ≤ (ρ0 (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ))).toReal := by
      intro δ hδ
      let ffun : ℝ → ℝ := fun x => max 0 (min 1 (2 - |x - sStar| / δ))
      have hf_cont : Continuous ffun := by fun_prop
      have hf_supp : HasCompactSupport ffun := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := sStar - 2 * δ) (b := sStar + 2 * δ)) ?_
        intro x hx
        by_contra hnot_mem
        apply hx
        have hgt : 2 * δ < |x - sStar| := by
          rw [Set.mem_Icc, not_and_or] at hnot_mem
          rcases hnot_mem with h1 | h2
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
        have hle0 : 2 - |x - sStar| / δ ≤ 0 := by
          have : 2 < |x - sStar| / δ := (lt_div_iff₀ hδ).mpr (by linarith)
          linarith
        dsimp only [ffun]
        rw [min_eq_right (by linarith), max_eq_left hle0]
      let f : CompactlySupportedContinuousMap ℝ ℝ := ⟨⟨ffun, hf_cont⟩, hf_supp⟩
      have hf_nn : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
      have hf_le1 : ∀ x, f x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
      have hf_one : ∀ x, |x - sStar| ≤ δ → f x = 1 := by
        intro x hx
        have hge1 : 1 ≤ 2 - |x - sStar| / δ := by
          have : |x - sStar| / δ ≤ 1 := (div_le_one hδ).mpr hx
          linarith
        change max 0 (min 1 (2 - |x - sStar| / δ)) = 1
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      have hf_zero_out : ∀ x, x ∉ Set.Icc (sStar - 2 * δ) (sStar + 2 * δ) → f x = 0 := by
        intro x hx
        have hgt : 2 * δ < |x - sStar| := by
          rw [Set.mem_Icc, not_and_or] at hx
          rcases hx with h1 | h2
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2; rw [abs_of_pos (by linarith)]; linarith
        have hle0 : 2 - |x - sStar| / δ ≤ 0 := by
          have : 2 < |x - sStar| / δ := (lt_div_iff₀ hδ).mpr (by linarith)
          linarith
        change max 0 (min 1 (2 - |x - sStar| / δ)) = 0
        rw [min_eq_right (by linarith), max_eq_left hle0]
      have hlim := (hvague f).comp hu_lim
      have hev_ge : ∀ᶠ n in atTop, ε / 2 ≤ ∫ x in Set.Ici mu, f x ∂(inp.rhoU (u (φ n))) := by
        have hclose := Metric.tendsto_atTop.mp hs_lim δ hδ
        obtain ⟨N, hN⟩ := hclose
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have hsn_close : |s (φ n) - sStar| ≤ δ := le_of_lt (by simpa [Real.dist_eq] using hN n hn)
        have hsn_mem : s (φ n) ∈ Set.Ici mu := le_trans ha (le_of_lt (hs_mem (φ n)).1)
        have hfin_u : inp.rhoU (u (φ n)) (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)) < ⊤ :=
          lt_of_le_of_lt (measure_mono (fun x hx => hx.2))
            (measure_Iic_lt_top_of_besselK0_integrable one_pos (rhoU_Iio_mu inp (hu_pos (φ n)))
              (inp.Gu_kl (u (φ n)) 1 (hu_pos (φ n)) one_pos).1 (sStar + 2 * δ))
        have hf_int_u : IntegrableOn (fun x => f x) (Set.Ici mu) (inp.rhoU (u (φ n))) := by
          have h1 : IntegrableOn (fun x => f x) (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)) (inp.rhoU (u (φ n))) :=
            (integrableOn_const (C := (1 : ℝ)) hfin_u.ne).mono' f.continuous.aestronglyMeasurable
              (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le1 x)
          have h2 : Integrable (fun x => f x) (inp.rhoU (u (φ n))) := by
            have h1' : Integrable ((Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)).indicator (fun x => f x)) (inp.rhoU (u (φ n))) :=
              (integrable_indicator_iff measurableSet_Icc).mpr h1
            refine h1'.congr (ae_of_all _ fun x => ?_)
            by_cases hx : x ∈ Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]; exact (hf_zero_out x hx).symm
          exact h2.integrableOn
        have hsing_le : (∫ x in ({s (φ n)} : Set ℝ), f x ∂(inp.rhoU (u (φ n)))) ≤
            ∫ x in Set.Ici mu, f x ∂(inp.rhoU (u (φ n))) :=
          setIntegral_mono_set hf_int_u (ae_of_all _ hf_nn)
            (ae_of_all _ (Set.singleton_subset_iff.mpr hsn_mem))
        rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
          hf_one _ hsn_close, mul_one] at hsing_le
        exact le_trans (hs_mass (φ n)) hsing_le
      have hge_lim : ε / 2 ≤ ∫ x in Set.Ici mu, f x ∂ρ0 := ge_of_tendsto hlim hev_ge
      -- Upper bound ∫_{Ici mu} f dρ0 ≤ (ρ0 (Icc (sStar - 2δ) (sStar + 2δ))).toReal
      have hfin_ρ0 : ρ0 (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)) < ⊤ :=
        lt_of_le_of_lt (measure_mono (fun x hx => hx.2))
          (measure_Iic_lt_top_of_besselK0_integrable one_pos hρ0_supp (hρ0_kl 1 one_pos).1 (sStar + 2 * δ))
      have hf_int_ρ0 : Integrable (fun x => f x) ρ0 := by
        have h1 : IntegrableOn (fun x => f x) (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)) ρ0 :=
          (integrableOn_const (C := (1 : ℝ)) hfin_ρ0.ne).mono' f.continuous.aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le1 x)
        have h1' : Integrable ((Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)).indicator (fun x => f x)) ρ0 :=
          (integrable_indicator_iff measurableSet_Icc).mpr h1
        refine h1'.congr (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact (hf_zero_out x hx).symm
      have hind_int_ρ0 : Integrable ((Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)).indicator (1 : ℝ → ℝ)) ρ0 :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C := (1 : ℝ)) hfin_ρ0.ne)
      have hle_ind : (∫ x in Set.Ici mu, f x ∂ρ0) ≤ (ρ0 (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ))).toReal := by
        calc (∫ x in Set.Ici mu, f x ∂ρ0)
            ≤ ∫ x, f x ∂ρ0 := setIntegral_le_integral hf_int_ρ0 (ae_of_all _ hf_nn)
          _ ≤ ∫ x, (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)).indicator (1 : ℝ → ℝ) x ∂ρ0 := by
              refine integral_mono hf_int_ρ0 hind_int_ρ0 fun x => ?_
              by_cases hx : x ∈ Set.Icc (sStar - 2 * δ) (sStar + 2 * δ)
              · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact hf_le1 x
              · rw [Set.indicator_of_notMem hx, hf_zero_out x hx]
          _ = (ρ0 (Set.Icc (sStar - 2 * δ) (sStar + 2 * δ))).toReal := by
              rw [integral_indicator_one measurableSet_Icc, Measure.real_def]
      exact le_trans hge_lim hle_ind
    -- Take δ_k = 1 / (2 * (k + 1)) → 0: downward continuity gives ρ0(Icc (sStar - 1/(k+1)) (sStar + 1/(k+1))) → ρ0 {sStar} = 0
    let A : ℕ → Set ℝ := fun k => Set.Icc (sStar - 1 / ((k + 1 : ℕ) : ℝ)) (sStar + 1 / ((k + 1 : ℕ) : ℝ))
    have hA_anti : Antitone A := by
      intro i j hij x hx
      have hle : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hA_inter : (⋂ k : ℕ, A k) = {sStar} := by
      ext x; simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff, A]
      constructor
      · intro hx
        by_contra hne
        have hpos : 0 < |x - sStar| := abs_pos.mpr (sub_ne_zero.mpr hne)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        have hkx := hx k
        have habs : |x - sStar| ≤ 1 / ((k + 1 : ℕ) : ℝ) := abs_le.mpr ⟨by linarith [hkx.1], by linarith [hkx.2]⟩
        push_cast at habs
        linarith
      · rintro rfl k
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
    have hA_fin : ρ0 (A 0) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (fun x (hx : x ∈ A 0) => by
          have := hx.2; norm_num at this; exact this))
        (measure_Iic_lt_top_of_besselK0_integrable one_pos hρ0_supp (hρ0_kl 1 one_pos).1 (sStar + 1))).ne
    have hA_tendsto : Tendsto (fun k => ρ0 (A k)) atTop (𝓝 (ρ0 {sStar})) := by
      rw [← hA_inter]
      exact tendsto_measure_iInter_atTop (fun k => (measurableSet_Icc).nullMeasurableSet) hA_anti ⟨0, hA_fin⟩
    rw [hρ0_sing] at hA_tendsto
    have hA_toReal : Tendsto (fun k => (ρ0 (A k)).toReal) atTop (𝓝 (0 : ℝ)) := by
      change Tendsto (ENNReal.toReal ∘ fun k => ρ0 (A k)) atTop (𝓝 (0 : ℝ))
      simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hA_tendsto
    have hge_all : ∀ k : ℕ, ε / 2 ≤ (ρ0 (A k)).toReal := by
      intro k
      have h := hle_ball (1 / (2 * ((k + 1 : ℕ) : ℝ))) (by positivity)
      have heq1 : sStar - 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = sStar - 1 / ((k + 1 : ℕ) : ℝ) := by ring
      have heq2 : sStar + 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ))) = sStar + 1 / ((k + 1 : ℕ) : ℝ) := by ring
      rw [heq1, heq2] at h
      exact h
    have hge0 : ε / 2 ≤ 0 := ge_of_tendsto' hA_toReal hge_all
    linarith

/-- **Theorem 1.1(ii) (`thm:N1` part (ii)):** `m(u) → μ` as `u → 0⁺`. -/
theorem thm_1_1_ii {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) :
    Tendsto (fun u : ℝ => massGap (inp.specU u)) (𝓝[>] (0 : ℝ)) (𝓝 mu) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set b : ℝ := min (mu + ε / 2) (2 * mu)
  have hmu_lt_b : mu < b := by
    have hmu_pos : (0 : ℝ) < mu := by unfold mu kappa; norm_num
    exact lt_min (by linarith) (by linarith)
  have hb_le : b ≤ 2 * mu := min_le_right _ _
  have hcnt := (thm_1_1_iii inp le_rfl hmu_lt_b hb_le).1
  have hev_pos : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), (0 : ℕ∞) < atomCount (inp.rhoU u) (Set.Ioo mu b) :=
    (ENat.tendsto_nhds_top_iff_natCast_lt.mp hcnt) 0
  filter_upwards [hev_pos, self_mem_nhdsWithin] with u hu_cnt hu_pos
  have hu0 : 0 < u := Set.mem_Ioi.mp hu_pos
  have hpart1 := thm_1_1_i inp hu0
  have hgt : mu < massGap (inp.specU u) := hpart1.1
  have hne : (atomSet (inp.rhoU u) (Set.Ioo mu b)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    unfold atomCount at hu_cnt
    rw [hempty, Set.encard_empty] at hu_cnt
    exact lt_irrefl 0 hu_cnt
  obtain ⟨s, hs_mem, hs_atom⟩ := hne
  have hs_pos : 0 < s := by
    have : (0 : ℝ) < mu := by unfold mu kappa; norm_num
    linarith [hs_mem.1]
  have hs_spec : s ∈ massSpec (inp.specU u) := ((kl_same_null_sets_thm inp hu0).2 s hs_pos hs_atom).1
  have hbdd : BddBelow (massSpec (inp.specU u)) := by
    refine ⟨mu, fun x hx => (lem_3_3 inp hu0).2 hx⟩
  have hle_s : massGap (inp.specU u) ≤ s := csInf_le hbdd hs_spec
  have hs_lt : s < mu + ε := lt_of_lt_of_le hs_mem.2 (le_trans (min_le_left _ _) (by linarith))
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
  linarith

/-- **Theorem 1.1(iv) (`thm:N1` part (iv)):** For `μ ≤ a < b ≤ 2 μ`, there are `c, u_0 > 0`
such that for `0 < u ≤ u_0`, `ρ_u` has at least `⌈c log(1/u)⌉` distinct atoms in `(a, b)` and
there are at least `⌈c / u⌉` stable particles with masses in `(a, b)` counted with multiplicity. -/
theorem thm_1_1_iv {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {a b : ℝ} (ha : mu ≤ a) (hab : a < b) (hb : b ≤ 2 * mu) :
    ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
      ((Nat.ceil (c * Real.log (1 / u)) : ℕ) : ℕ∞) ≤ atomCount (inp.rhoU u) (Set.Ioo a b) ∧
      ((Nat.ceil (c / u) : ℕ) : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo a b) := by
  obtain ⟨c₁, u₁, hc₁, hu₁, hrate⟩ := thm_3_5 inp.toPublishedBreakupInputs ha hab hb
  obtain ⟨c₂, u₂, hc₂, hu₂, hmult⟩ := (thm_4_1 inp).2 a b ha hab hb
  refine ⟨min c₁ c₂, min u₁ (min u₂ (1 / 2)), lt_min hc₁ hc₂, lt_min hu₁ (lt_min hu₂ (by norm_num)), ?_⟩
  intro u hu0 hu_le
  have hu_le1 : u ≤ u₁ := le_trans hu_le (min_le_left _ _)
  have hu_le2 : u ≤ u₂ := le_trans hu_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_le_half : u ≤ 1 / 2 := le_trans hu_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hlog_nonneg : 0 ≤ Real.log (1 / u) := Real.log_nonneg (by rw [one_le_div hu0]; linarith)
  constructor
  · have hle : min c₁ c₂ * Real.log (1 / u) ≤ c₁ * Real.log (1 / u) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hlog_nonneg
    exact le_trans (Nat.cast_le.mpr (Nat.ceil_mono hle)) (hrate u hu0 hu_le1)
  · have hle : min c₁ c₂ / u ≤ c₂ / u := div_le_div_of_nonneg_right (min_le_right _ _) hu0.le
    exact le_trans (Nat.cast_le.mpr (Nat.ceil_mono hle)) (hmult u hu0 hu_le2)

/-- **Theorem 1.1(v) (`thm:N1` part (v)):** For every `n ≥ 1`, the `n`-th smallest particle mass
`m_n(u)` (counted with multiplicity) satisfies
`∀ ε > 0, ∀ᶠ (u : ℝ) in 𝓝[>] 0, u^(-2/3) * (m_n(u) - μ) ≤ λ_n + ε`
(equivalently, `limsup_{u → 0⁺} u^{-2/3} (m_n(u) - μ) ≤ z_n (2 M_0)^{2/3} / κ^{1/3}`). -/
theorem thm_1_1_v {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) {n : ℕ} (hn : 1 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ),
      u ^ (-(2 / 3 : ℝ)) * (nthParticleMass (inp.specU u) n - mu) ≤ airyLevel n + ε := by
  intro ε hε
  obtain ⟨u0, hu0, htrial⟩ := (thm_4_1 inp).1 n ε hn hε
  filter_upwards [Ioo_mem_nhdsGT hu0] with u ⟨hu_pos, hu_lt⟩
  have hcount := (htrial u hu_pos hu_lt.le).1
  set E : ℝ := mu + (airyLevel n + ε) * u ^ (2 / 3 : ℝ)
  have hsub_le : particleCountWithMult (inp.specU u) (Set.Ioo 0 E) ≤
      particleCountWithMult (inp.specU u) (Set.Iic E) := by
    unfold particleCountWithMult subspaceDim
    apply sSup_le_sSup
    rintro k ⟨m, rfl, f, hf⟩
    refine ⟨m, rfl, ?_⟩
    -- E(Ioo 0 E) = E(Ioo 0 E ∩ Iic E) = E(Iic E) ∘ E(Ioo 0 E), so range(E(Ioo 0 E)) ⊆ range(E(Iic E))
    have hinter : Set.Ioo (0 : ℝ) E ∩ Set.Iic E = Set.Ioo 0 E :=
      Set.inter_eq_left.mpr fun x hx => le_of_lt hx.2
    have hproj_comp : (inp.specU u).proj (Set.Ioo 0 E) =
        ((inp.specU u).proj (Set.Iic E)).comp ((inp.specU u).proj (Set.Ioo 0 E)) := by
      rw [← (inp.specU u).proj_inter _ _ measurableSet_Iic measurableSet_Ioo,
        Set.inter_comm, hinter]
    have hrange_le : LinearMap.range ((inp.specU u).proj (Set.Ioo 0 E)).toLinearMap ≤
        LinearMap.range ((inp.specU u).proj (Set.Iic E)).toLinearMap := by
      rintro y ⟨v, rfl⟩
      refine ⟨(inp.specU u).proj (Set.Ioo 0 E) v, ?_⟩
      change (inp.specU u).proj (Set.Iic E) ((inp.specU u).proj (Set.Ioo 0 E) v) =
        (inp.specU u).proj (Set.Ioo 0 E) v
      have := congrArg (fun T => T v) hproj_comp
      exact this.symm
    exact ⟨(Submodule.inclusion hrange_le).comp f, (Submodule.inclusion_injective hrange_le).comp hf⟩
  have hmem : E ∈ {x : ℝ | (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Iic x)} :=
    le_trans hcount hsub_le
  have hbdd : BddBelow {x : ℝ | (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Iic x)} := by
    refine ⟨0, fun x hx => ?_⟩
    by_contra hx_neg
    have hlt0 : x < 0 := not_le.mp hx_neg
    have hsub0 : Set.Iic x ⊆ Set.Iio (0 : ℝ) := fun y hy => lt_of_le_of_lt hy hlt0
    have hproj0 : (inp.specU u).proj (Set.Iic x) = 0 := by
      have hinter : Set.Iic x ∩ Set.Iio mu = Set.Iic x :=
        Set.inter_eq_left.mpr fun y hy => lt_trans (hsub0 hy) (by unfold mu kappa; norm_num)
      rw [← hinter, (inp.specU u).proj_inter _ _ measurableSet_Iic measurableSet_Iio,
        (lem_3_3 inp.toPublishedBreakupInputs hu_pos).1]
      simp
    have hdim0 : particleCountWithMult (inp.specU u) (Set.Iic x) = 0 := by
      unfold particleCountWithMult subspaceDim
      rw [hproj0]
      apply le_antisymm _ (bot_le)
      apply sSup_le
      rintro k ⟨m, rfl, f, hf⟩
      cases m with
      | zero => simp
      | succ m' =>
        exfalso
        have h1 : f (fun _ => (1 : ℂ)) = f 0 := by
          apply Subtype.ext
          obtain ⟨w1, h1'⟩ := (f (fun _ => (1 : ℂ))).2
          obtain ⟨w0, h0'⟩ := (f 0).2
          rw [← h1', ← h0']
          simp
        have hneq : (fun _ : Fin (m' + 1) => (1 : ℂ)) ≠ 0 := by
          intro h
          have := congrFun h 0
          norm_num at this
        exact hneq (hf h1)
    change (n : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Iic x) at hx
    rw [hdim0] at hx
    have h1 : (1 : ℕ∞) ≤ 0 := le_trans (Nat.cast_le.mpr hn) hx
    exact absurd h1 (by decide)
  have hmn_le : nthParticleMass (inp.specU u) n ≤ E := csInf_le hbdd hmem
  have hsub_mn : nthParticleMass (inp.specU u) n - mu ≤ (airyLevel n + ε) * u ^ (2 / 3 : ℝ) := by
    dsimp only [E] at hmn_le; linarith
  have hpow_pos : 0 < u ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hu_pos _
  have hmul := mul_le_mul_of_nonneg_left hsub_mn hpow_pos.le
  have hcancel : u ^ (-(2 / 3 : ℝ)) * ((airyLevel n + ε) * u ^ (2 / 3 : ℝ)) = airyLevel n + ε := by
    rw [mul_left_comm, ← Real.rpow_add hu_pos]
    norm_num
  linarith

/-- **Theorem 1.1 (`thm:N1`, Breakup of the cut — full statement, all five parts (i)–(v)).** -/
theorem thm_1_1 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedTrialInputs 𝔥) :
    (∀ u : ℝ, 0 < u →
      mu < massGap (inp.specU u) ∧
      HasFinitePointSpectrumOn (inp.specU u) (Set.Icc 0 (2 * mu)) ∧
      IsFiniteAtomicOn (inp.rhoU u) (Set.Icc 0 (2 * mu)) ∧
      inp.rhoU u (Set.Icc 0 mu) = 0 ∧
      (∀ s ∈ Set.Ioc mu (2 * mu), 0 < inp.rhoU u {s} →
        s ∈ massSpec (inp.specU u) ∧ (inp.specU u).proj {s} ≠ 0 ∧ inp.visible u s)) ∧
    Tendsto (fun u : ℝ => massGap (inp.specU u)) (𝓝[>] (0 : ℝ)) (𝓝 mu) ∧
    (∀ a b : ℝ, mu ≤ a → a < b → b ≤ 2 * mu →
      Tendsto (fun u : ℝ => atomCount (inp.rhoU u) (Set.Ioo a b)) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) ∧
      Tendsto (fun u : ℝ => ⨆ s : Set.Ioo a b, (inp.rhoU u {s.1}).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) ∧
    (∀ a b : ℝ, mu ≤ a → a < b → b ≤ 2 * mu →
      ∃ c u0 : ℝ, 0 < c ∧ 0 < u0 ∧ ∀ u : ℝ, 0 < u → u ≤ u0 →
        ((Nat.ceil (c * Real.log (1 / u)) : ℕ) : ℕ∞) ≤ atomCount (inp.rhoU u) (Set.Ioo a b) ∧
        ((Nat.ceil (c / u) : ℕ) : ℕ∞) ≤ particleCountWithMult (inp.specU u) (Set.Ioo a b)) ∧
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ),
      u ^ (-(2 / 3 : ℝ)) * (nthParticleMass (inp.specU u) n - mu) ≤ airyLevel n + ε) :=
  ⟨fun _ hu => thm_1_1_i inp.toPublishedBreakupInputs hu,
   thm_1_1_ii inp.toPublishedBreakupInputs,
   fun _ _ ha hab hb => thm_1_1_iii inp.toPublishedBreakupInputs ha hab hb,
   fun _ _ ha hab hb => thm_1_1_iv inp ha hab hb,
   fun _ ε hn hε => thm_1_1_v inp hn ε hε⟩

/-- **Corollary 1.2 (`cor:N`):** For every `N : ℕ`, there is `u_N > 0` such that for all
`0 < u < u_N`, the scaling limit has more than `N` distinct masses in `(μ, 2 μ)`, each belonging
to a stable particle with a nonzero vacuum-to-particle matrix element of the field, and all
strictly below the two-particle threshold `2 m(u)`. -/
theorem cor_1_2 {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℂ 𝔥] [CompleteSpace 𝔥]
    (inp : PublishedBreakupInputs 𝔥) (N : ℕ) :
    ∃ uN : ℝ, 0 < uN ∧ ∀ u : ℝ, 0 < u → u < uN →
      ((N : ℕ∞) < atomCount (inp.rhoU u) (Set.Ioo mu (2 * mu))) ∧
      (∀ s ∈ atomSet (inp.rhoU u) (Set.Ioo mu (2 * mu)),
        s ∈ massSpec (inp.specU u) ∧ (inp.specU u).proj {s} ≠ 0 ∧ inp.visible u s ∧ s < 2 * massGap (inp.specU u)) := by
  have hmu_lt : mu < 2 * mu := by unfold mu kappa; norm_num
  have hcnt := (thm_1_1_iii inp le_rfl hmu_lt le_rfl).1
  have hev : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), (N : ℕ∞) < atomCount (inp.rhoU u) (Set.Ioo mu (2 * mu)) :=
    (ENat.tendsto_nhds_top_iff_natCast_lt.mp hcnt) N
  obtain ⟨uN, huN, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨uN, huN, fun u hu0 hu_lt => ?_⟩
  have hgt : (N : ℕ∞) < atomCount (inp.rhoU u) (Set.Ioo mu (2 * mu)) := hball ⟨hu0, hu_lt⟩
  refine ⟨hgt, ?_⟩
  have hpart1 := thm_1_1_i inp hu0
  intro s ⟨hs_mem, hs_atom⟩
  have hs_ioc : s ∈ Set.Ioc mu (2 * mu) := ⟨hs_mem.1, le_of_lt hs_mem.2⟩
  have hsp := hpart1.2.2.2.2 s hs_ioc hs_atom
  exact ⟨hsp.1, hsp.2.1, hsp.2.2, by linarith [hs_mem.2, hpart1.1]⟩

end IsingWeakFieldParticles
