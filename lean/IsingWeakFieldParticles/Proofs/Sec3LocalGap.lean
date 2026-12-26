-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.IsingInfiniteVol
public import FoundationA.Dominators
public import PartTwoCore.Spectral.DenseGap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The mass gap from the covariance of local fields

Use integer times for the spectral gap argument. Reflection and translation at
those times preserve the lattice. The full space of centered states carries
energy, whereas the fiber carries mass. A packet supported near zero momentum
transfers the energy estimate to the mass spectrum.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set LatticeGibbs
open scoped ContDiff ENNReal
namespace IsingWeakFieldParticles
namespace LocalGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def Test.grid (t : Test) (R : ℕ) : Tests Site (Fin t.n) where
  support := t.support R
  a i x := (R : ℝ)^(-(15/8 : ℝ)) * t.ψ i ((x.1 : ℝ)/R,(x.2 : ℝ)/R)
  Ψ := t.Ψ
  L := t.L
  nonneg := t.hL
  lip := l1_lipschitz_of_partials t.deriv t.partials

lemma Test.grid_B (t : Test) (R : ℕ) (p : Equiv.Perm Site) :
    (t.grid R).B p = linearField t.majorant t.support R p := by
  funext σ
  rw [Tests.B_eq]
  unfold linearField
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [Test.grid, Test.majorant]
  simp_rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ (R : ℝ)^(-(15/8 : ℝ)))
    (t.nonneg _ _))]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma Test.dominate (t : Test) {β : ℕ → ℝ} (hβ : ∀ R, 0 ≤ β R) {u : ℝ} (hu : 0 ≤ u) (m R : ℕ) :
    t.aa β u m R ≤ linearCov t.majorant t.support β u m R := by
  have hs := (t.grid R).state_fkg (Planar.ferro (hβ R))
    (fun _ => fieldScale_nonneg R hu) .plus reflectTime (shiftTime R m)
  unfold Tests.Signs at hs
  rw [t.grid_B, t.grid_B] at hs
  exact PartTwoCore.Spectral.fkg_cancel hs.1 hs.2

lemma Test.majorant_nn (t : Test) (x : ℝ × ℝ) : 0 ≤ t.majorant x :=
  mul_nonneg t.hL (Finset.sum_nonneg fun i _ => t.nonneg i x)

lemma Test.majorant_time (t : Test) (x : ℝ × ℝ) (h : t.majorant x ≠ 0) : 0 < x.1 := by
  by_contra hn
  have hψ (i) : t.ψ i x = 0 := Classical.byContradiction fun hi => hn (t.posTime i x hi)
  exact h (by simp [Test.majorant,hψ])

lemma Test.majorant_int (t : Test) : Integrable t.majorant :=
  (integrable_finsetSum Finset.univ fun i _ =>
    (t.smooth i).continuous.integrable_of_hasCompactSupport (t.compact i)).const_mul t.L

lemma Test.majorant_smooth (t : Test) : ContDiff ℝ ∞ t.majorant :=
  contDiff_const.mul (ContDiff.sum fun i _ => t.smooth i)

lemma Test.majorant_compact (t : Test) : HasCompactSupport t.majorant := by
  have hh : HasCompactSupport (∑ i, t.ψ i) :=
    HasCompactSupport.finset_sum (fun i _ => t.compact i)
  have heq : t.majorant = (fun _ => t.L) * (∑ i, t.ψ i) := by
    funext x; simp [majorant,Finset.sum_apply]
  rw [heq]
  exact hh.mul_left

lemma Test.majorant_cover (t : Test) (R : ℕ) (hR : 1 ≤ R) (x : Site)
    (hx : t.majorant ((x.1 : ℝ)/R,(x.2 : ℝ)/R) ≠ 0) : x ∈ t.support R := by
  by_contra h
  have hz (i) : t.ψ i ((x.1 : ℝ)/R,(x.2 : ℝ)/R) = 0 :=
    Classical.byContradiction fun hi => h (t.cover R hR i x hi)
  exact hx (by simp [majorant,hz])

lemma Test.pair_le (t : Test) {G : ℝ → ℝ} {C α : ℝ} (ha : 0 < α) (hc : 0 ≤ C)
    (hg : ∀ r : ℝ, 1 ≤ r → 0 ≤ G r ∧ G r ≤ C * Real.exp (-α * r))
    {m : ℕ} (hm : 1 ≤ m) :
    pair t.majorant G m ≤ (∫ x, t.majorant x)^2 * C * Real.exp (-α * m) := by
  let b := C * Real.exp (-α * m)
  have hb : 0 ≤ b := mul_nonneg hc (Real.exp_pos _).le
  have hp (x y : ℝ × ℝ) :
      t.majorant x * t.majorant y * G (distTime m x y) ∈
        Icc 0 (t.majorant x * t.majorant y * b) := by
    by_cases hx : t.majorant x = 0
    · simp [hx]
    by_cases hy : t.majorant y = 0
    · simp [hy]
    have hd : (m : ℝ) ≤ distTime m x y := by
      have hx' := t.majorant_time x hx
      have hy' := t.majorant_time y hy
      unfold distTime
      calc (m : ℝ) ≤ m + x.1 + y.1 := by linarith
        _ = Real.sqrt (((m : ℝ) + x.1 + y.1)^2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h := hg _ ((show (1 : ℝ) ≤ m by exact_mod_cast hm).trans hd)
    have hp := mul_nonneg (t.majorant_nn x) (t.majorant_nn y)
    exact ⟨mul_nonneg hp h.1, mul_le_mul_of_nonneg_left (h.2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr ha.le))) hc)) hp⟩
  have hn (x) : 0 ≤ ∫ y, t.majorant x * t.majorant y * G (distTime m x y) :=
    integral_nonneg fun y => (hp x y).1
  have hl (x) : (∫ y, t.majorant x * t.majorant y * G (distTime m x y)) ≤
      t.majorant x * (∫ y, t.majorant y) * b := by
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_mono_of_nonneg (Eventually.of_forall fun y => (hp x y).1)
      ((t.majorant_int.const_mul _).mul_const _) (Eventually.of_forall fun y => (hp x y).2)
  calc pair t.majorant G m ≤ ∫ x, t.majorant x * (∫ y, t.majorant y) * b :=
      integral_mono_of_nonneg (Eventually.of_forall hn)
        ((t.majorant_int.mul_const _).mul_const _) (Eventually.of_forall hl)
    _ = _ := by rw [integral_mul_const, integral_mul_const]; dsimp [b]; ring

variable {β : ℕ → ℝ} {u α : ℝ} {G : ℝ → ℝ} {M : SpectralFamily H}

lemma Reconstruction.energy_gap (d : Reconstruction K β u G M) (hβ : ∀ R, 0 ≤ β R) (hu : 0 ≤ u) (ha : 0 < α)
    {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ r : ℝ, 1 ≤ r → 0 ≤ G r ∧ G r ≤ C * Real.exp (-α * r)) :
    d.E (Iio α) = 0 := by
  have : ∀ t, IsFiniteMeasure (d.σ (d.v t)) := fun t => d.finite _
  apply PartTwoCore.Spectral.dense_gap d.v d.total (fun t => d.σ (d.v t))
    (fun t => ae_iff.mpr (measure_mono_null (fun _ h => not_le.mp h) (d.positive (d.v t))))
    (ν := α) _ (fun t => d.spectral (d.v t) _ measurableSet_Iio) tendsto_natCast_atTop_atTop
  intro t
  refine ⟨(∫ x, t.majorant x)^2 * C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hb := d.linear t.majorant t.support t.majorant_smooth t.majorant_compact
    t.majorant_nn t.majorant_time t.majorant_cover m hm
  exact (le_of_tendsto_of_tendsto (d.os t m hm) hb
    (Eventually.of_forall fun R => t.dominate hβ hu m R)).trans (t.pair_le ha hc hg hm)

lemma Reconstruction.mass_gap (d : Reconstruction K β u G M) (ha : 0 < α)
    (he : d.E (Iio α) = 0) : M.proj (Iio α) = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hvanish (δ : ℝ) (hd : 0 < δ) : M.specMeas w (Ico 0 (α - δ)) = 0 := by
    obtain ⟨v,hv⟩ := d.packet w δ hd
    have hz : (∫⁻ p in Ioo (-δ) δ, M.specMeas w {s | omegaDisp s p ∈ Iio α}) = 0 := by
      rw [← hv _ measurableSet_Iio, d.spectral _ _ measurableSet_Iio, he]
      simp
    have hh : (∫⁻ _p in Ioo (-δ) δ, M.specMeas w (Ico 0 (α-δ))) ≤
        ∫⁻ p in Ioo (-δ) δ, M.specMeas w {s | omegaDisp s p ∈ Iio α} := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      apply measure_mono
      intro s hs
      change Real.sqrt (s^2 + p^2) < α
      rw [Real.sqrt_lt' ha]
      have h1 : p^2 ≤ δ^2 := by nlinarith [hp.1,hp.2]
      have h2 : s + δ < α := by linarith [hs.2]
      nlinarith [hs.1]
    rw [hz, setLIntegral_const] at hh
    have hp : 0 < volume (Ioo (-δ) δ) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hh)).resolve_right hp.ne'
  have hcover : Iio α ⊆ Iio (0 : ℝ) ∪ ⋃ n : ℕ, Ico (0 : ℝ) (α - 1 / ((n : ℝ) + 1)) := by
    intro s hs
    rcases lt_or_ge s 0 with h|h
    · exact Or.inl h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show s < α from hs))
    exact Or.inr (Set.mem_iUnion.mpr ⟨n, h, by linarith⟩)
  have hz := measure_mono_null hcover (measure_union_null (M.specMeas_Iio_zero w)
    (measure_iUnion_null fun n => hvanish _ (by positivity)))
  rw [M.specMeas_apply _ _ measurableSet_Iio] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (sq_nonneg _)))

theorem projected_gap (D : HasReconstruction β u G M) (hβ : ∀ R, 0 ≤ β R) (hu : 0 ≤ u) (ha : 0 < α)
    (hG : ∀ r, 0 < r → ∃ ρ, G r = klTransform ρ r)
    (hdecay : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → G r ≤ C * Real.exp (-α * r)) :
    M.proj (Iio α) = 0 := by
  obtain ⟨K, instN, instI, ⟨d⟩⟩ := D
  obtain ⟨C,hC,hdec⟩ := hdecay
  refine d.mass_gap ha (d.energy_gap hβ hu ha hC (fun r hr => ⟨?_, hdec r hr⟩))
  obtain ⟨ρ,hρ⟩ := hG r (by linarith)
  rw [hρ]
  exact integral_nonneg fun _ => mul_nonneg (by positivity)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

end LocalGap
end IsingWeakFieldParticles
