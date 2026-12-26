-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import FoundationA.Weak
public import FoundationA.Field

/-! GHS and Griffiths in the thermodynamic limit. The response of the plus state
is bounded by its susceptibility at the initial field, possibly zero. At coexistence
this bounds the increment, without assuming that the original mean vanishes. -/
@[expose] public section
open Filter Topology Finset
namespace LatticeGibbs
variable {S : Type*} [DecidableEq S] {J K : S → S → ℝ} {h k : S → ℝ}

omit [DecidableEq S] in
theorem coord_mono (x : S) : Monotone (coord x) :=
  fun _ _ hστ => spin_mono (hστ x)

theorem cov_nonneg (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) (x y : S) :
    0 ≤ cov (state J b h) (coord x) (coord y) :=
  (hJ.localConvergence hh b).fkg (coord_local x) (coord_local y) hJ (coord_mono x) (coord_mono y)

theorem box_coord (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) {Λ : Finset S} {x : S}
    (hx : x ∈ Λ) : boxMean J b h Λ (coord x) =
      spinMean (boxJ J Λ) (boxField J b h Λ) ⟨x,hx⟩ := by
  simp only [boxMean, coord, extend, dite_eq_left hx, spinMean]

theorem box_cov (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) {Λ : Finset S} {x y : S}
    (hx : x ∈ Λ) (hy : y ∈ Λ) : cov (boxMean J b h Λ) (coord x) (coord y) =
      spinCov (boxJ J Λ) (boxField J b h Λ) ⟨x,hx⟩ ⟨y,hy⟩ := by
  simp only [cov, boxMean, coord, extend, dite_eq_left hx, dite_eq_left hy, spinCov, spinMean]

theorem ghs_cov_antitone (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, h x ≤ k x)
    (b : Boundary) (x y : S) :
    cov (state J b k) (coord x) (coord y) ≤ cov (state J b h) (coord x) (coord y) := by
  have hk' := fun z => (hh z).trans (hk z)
  apply le_of_tendsto_of_tendsto
    ((hJ.localConvergence hk' b).cov_limit (coord_local x) (coord_local y))
    ((hJ.localConvergence hh b).cov_limit (coord_local x) (coord_local y))
  filter_upwards [eventually_ge_atTop ({x,y} : Finset S)] with Λ hΛ
  have hx := hΛ (show x ∈ ({x,y} : Finset S) by simp)
  have hy := hΛ (show y ∈ ({x,y} : Finset S) by simp)
  rw [box_cov J b k hx hy, box_cov J b h hx hy]
  refine spinCov_antitone (boxJ J Λ) (fun u v => hJ.nonneg u v) _ _ (hJ.field_nonneg hh b Λ) ?_ _ _
  intro z
  cases b with
  | free => exact hk z
  | plus => exact add_le_add_left (hk z) _

theorem state_ghs (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) (b : Boundary) (x y z : S) :
    third (state J b h) (coord x) (coord y) (coord z) ≤ 0 := by
  have hc := hJ.localConvergence hh b
  have hx := coord_local x
  have hy := coord_local y
  have hz := coord_local z
  have hl : Tendsto (fun Λ => third (boxMean J b h Λ) (coord x) (coord y) (coord z))
      atTop (𝓝 (third (state J b h) (coord x) (coord y) (coord z))) :=
    ((((hc _ ((hx.prod hy).prod hz)).sub ((hc _ (hx.prod hy)).mul (hc _ hz))).sub
      ((hc _ (hx.prod hz)).mul (hc _ hy))).sub ((hc _ (hy.prod hz)).mul (hc _ hx))).add
      ((((hc _ hx).const_mul 2).mul (hc _ hy)).mul (hc _ hz))
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop ({x,y,z} : Finset S)] with Λ hΛ
  have hx' := hΛ (show x ∈ ({x,y,z} : Finset S) by simp)
  have hy' := hΛ (show y ∈ ({x,y,z} : Finset S) by simp)
  have hz' := hΛ (show z ∈ ({x,y,z} : Finset S) by simp)
  simp only [third, boxMean, coord, extend, dite_eq_left hx', dite_eq_left hy', dite_eq_left hz']
  exact GHS.third_cumulant_nonpos (boxJ J Λ) (fun u v => hJ.nonneg u v)
    (boxField J b h Λ) (hJ.field_nonneg hh b Λ) ⟨x,hx'⟩ ⟨y,hy'⟩ ⟨z,hz'⟩

omit [DecidableEq S] in
theorem boxField_mono (hJ : Ferro J) (hK : Ferro K) (hJK : ∀ x y, J x y ≤ K x y)
    (hk : ∀ x, h x ≤ k x) (b : Boundary) (Λ : Finset S) (x : Λ) :
    boxField J b h Λ x ≤ boxField K b k Λ x := by
  cases b with
  | free => exact hk x
  | plus =>
    refine add_le_add (hk x) ?_
    have hd := (hK.summable x).sub (hJ.summable x)
    have hl := hd.sum_le_tsum Λ (fun y _ => sub_nonneg.mpr (hJK x y))
    simp only [Finset.sum_sub_distrib, (hK.summable x).tsum_sub (hJ.summable x)] at hl
    linarith

/-- Coupling and field comparison, including the induced plus boundary field. -/
theorem state_monomial_mono (hJ : Ferro J) (hK : Ferro K) (hJK : ∀ x y, J x y ≤ K x y)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, h x ≤ k x) (b : Boundary) (A : Finset S) :
    state J b h (monomial A) ≤ state K b k (monomial A) := by
  apply le_of_tendsto_of_tendsto (tendsto_boxMean hJ hh b (monomial_local A))
    (tendsto_boxMean hK (fun x => (hh x).trans (hk x)) b (monomial_local A))
  filter_upwards [eventually_ge_atTop A] with Λ hΛ
  obtain ⟨e, he⟩ := monomial_on_box hΛ
  rw [boxMean, boxMean, he]
  exact gibbsMean_spinProd_mono (boxJ J Λ) (boxJ K Λ) (fun u v => hJ.nonneg u v)
    (fun u v => hJK u v) _ _ (hJ.field_nonneg hh b Λ) (boxField_mono hJ hK hJK hk b Λ) e

theorem griffiths_twoPt_mono (hJ : Ferro J) (hK : Ferro K) (hJK : ∀ x y, J x y ≤ K x y)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, h x ≤ k x) (b : Boundary) (x y : S) :
    state J b h (fun σ => coord x σ * coord y σ) ≤
      state K b k (fun σ => coord x σ * coord y σ) := by
  by_cases he : x = y
  · subst y
    have hc (σ : S → Bool) : coord x σ * coord x σ = 1 := spin_mul_self _
    simp only [hc]
    have one (L : S → S → ℝ) (g : S → ℝ) : state L b g (fun _ => 1) = 1 := by
      simp only [state, boxMean, gibbsMean_const]
      exact tendsto_const_nhds.limUnder_eq
    rw [one, one]
  · have hp : monomial {x,y} = fun σ => coord x σ * coord y σ := by
      funext σ
      simp [monomial, he]
    rw [← hp]
    exact state_monomial_mono hJ hK hJK hh hk b {x,y}

theorem plus_cov_le_state (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x) {Λ : Finset S}
    {x y : S} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    cov (boxMean J .plus h Λ) (coord x) (coord y) ≤ cov (state J .plus h) (coord x) (coord y) := by
  refine ge_of_tendsto ((hJ.localConvergence hh .plus).cov_limit (coord_local x) (coord_local y)) ?_
  filter_upwards [eventually_ge_atTop Λ] with Δ hΔ
  exact plus_cov_mono (fun _ _ _ => spinCov_antitone) hJ hh hΔ hx hy

theorem ghs_mag_deriv_bound (hJ : Ferro J) (hh : ∀ x, 0 ≤ h x)
    (x : S) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable fun y => cov (state J .plus h) (coord x) (coord y)) :
    0 ≤ state J .plus (fun v => h v + t) (coord x) - state J .plus h (coord x) ∧
    state J .plus (fun v => h v + t) (coord x) - state J .plus h (coord x) ≤
      t * ∑' y, cov (state J .plus h) (coord x) (coord y) := by
  have hl := (tendsto_boxMean hJ (fun v => add_nonneg (hh v) ht) .plus (coord_local x)).sub
    (tendsto_boxMean hJ hh .plus (coord_local x))
  apply isClosed_Icc.mem_of_tendsto hl
  filter_upwards [eventually_ge_atTop ({x} : Finset S)] with Λ hΛ
  have hx := hΛ (mem_singleton_self x)
  have hf : boxField J .plus (fun v => h v + t) Λ =
      fun v => boxField J .plus h Λ v + t := by
    funext v
    simp only [boxField]
    ring
  simp only [Set.mem_Icc, box_coord J .plus _ hx, hf]
  have hi := spinMean_increment (boxJ J Λ) (fun u v => hJ.nonneg u v) _
    (hJ.field_nonneg hh .plus Λ) ⟨x,hx⟩ t ht
  refine ⟨hi.1, hi.2.trans (mul_le_mul_of_nonneg_left ?_ ht)⟩
  refine le_trans ?_ (hs.sum_le_tsum Λ (fun y _ => cov_nonneg hJ hh .plus x y))
  conv_rhs => rw [← Finset.sum_attach]
  refine Finset.sum_le_sum (s := Λ.attach) fun y _ => ?_
  rw [← box_cov J .plus h hx y.2]
  exact plus_cov_le_state hJ hh hx y.2

end LatticeGibbs
