-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec4RowLimit
public import IsingWeakFieldParticles.Proofs.Sec4Recovery
public import IsingWeakFieldParticles.Proofs.Sec4Columns
public import IsingWeakFieldParticles.Proofs.Sec4Cells

/-! # Positive-time row data and localized trial states -/
@[expose] public section
noncomputable section
open PartTwoCore Filter Topology Set MeasureTheory LatticeGibbs LatticeGibbs.Planar
open scoped InnerProductSpace FourierTransform
namespace IsingWeakFieldParticles
namespace Rows

variable {A K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {X : ℕ → Type} [∀ k, NormedAddCommGroup (X k)] [∀ k, InnerProductSpace ℂ (X k)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {ω : Ultrafilter ℕ} {u : ℝ} {M : SpectralFamily H}
    (d : Model u M ω A K X)

lemma Model.pin_bound (t L : ℕ) (ht : 1 ≤ t) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ F, Slab R L F → (∀ σ, 0 ≤ F σ) →
        ‖d.read R t F - d.proj R m (d.read R t F)‖ ≤ ε m * ‖d.read R t F‖ := by
  obtain ⟨δ,hδ,hpin⟩ := d.pins t L ht
  refine ⟨fun m => Real.exp (δ m)-1,?_,?_⟩
  · simpa using hδ.rexp.sub (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [hpin] with m hm
  filter_upwards [hm] with R hR F hs hf
  let U := d.read R t F
  let V := d.proj R m U
  rw [← (d.repr R).norm_map,← (d.repr R).norm_map (d.read R t F)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  rw [map_sub]
  filter_upwards [hR F hs hf,Lp.coeFn_sub (d.repr R U) (d.repr R V)] with σ hq he
  obtain ⟨q,hpos,hlog,hq⟩ := hq
  change ‖(d.repr R U - d.repr R V) σ‖ ≤ (Real.exp (δ m)-1) * ‖d.repr R U σ‖
  change d.repr R U σ = (q : ℂ) * d.repr R V σ at hq
  have h1 : d.repr R V σ = ((q⁻¹:ℝ) : ℂ) * d.repr R U σ := by
    rw [hq,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hpos.ne',Complex.ofReal_one,one_mul]
  have h2 : |1-q⁻¹| ≤ Real.exp (δ m)-1 := by
    have hplus : q ≤ Real.exp (δ m) := (Real.log_le_iff_le_exp hpos).mp (abs_le.mp hlog).2
    have hminus : q⁻¹ ≤ Real.exp (δ m) := by
      rw [← Real.log_le_iff_le_exp (by positivity),Real.log_inv]; exact neg_le.mp (abs_le.mp hlog).1
    rw [abs_le]
    have hh : 2 ≤ q + q⁻¹ := by field_simp; nlinarith [sq_nonneg (q-1)]
    constructor <;> linarith
  rw [he,Pi.sub_apply,h1,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

open TrialCells Columns

def baseCut (R : ℕ) (r : ℝ) := cut R (-1) (cutLo R r) (cutHi R r)

lemma baseCut_pos (R : ℕ) (r : ℝ) (σ : Spins) : 0 ≤ baseCut R r σ :=
  mul_nonneg (by positivity : 0 ≤ (R:ℝ)^(1/4:ℝ)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

lemma baseCut_slab {R L : ℕ} {r : ℝ} (_hr : 1 ≤ r) (hrL : r < (L:ℝ)) (hR : 1 ≤ R) :
    Slab R (L+1) (baseCut R r) := by
  intro σ τ he
  unfold baseCut
  rw [cut_eval,cut_eval]
  congr 1
  refine Finset.prod_congr rfl fun y hy => ?_
  have hRy : |y| ≤ ((↑(L+1 : ℕ) : ℤ)*R) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hy
    have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast hR
    have hrl := mul_le_mul_of_nonneg_right hrL.le (show 0 ≤ (R:ℝ) by positivity)
    have hy1 : -r/2 * R ≤ (y:ℝ) :=
      (Int.le_ceil _).trans (by exact_mod_cast h1)
    have hy2 : (y:ℝ) < r/2 * R + 1 := by
      have hy' : (y : ℝ) < (cutHi R r : ℝ) := by exact_mod_cast h2
      unfold cutHi cutLo at hy'
      rw [Int.cast_add] at hy'
      linarith [Int.ceil_lt_add_one (-r/2*R),Int.floor_le (r*R)]
    have hreal : |(y:ℝ)| ≤ (L+1 : ℝ)*R := by rw [abs_le]; constructor <;> nlinarith
    exact_mod_cast hreal
  unfold coord
  rw [he (-1,y) (by norm_num) hRy,he (-1+1,y) (by norm_num) hRy]

lemma baseCut_move (R n : ℕ) (r : ℝ) (b : ℤ) :
    (fun σ => baseCut R r (σ ∘ reflectShift n b)) =
      cut R n (b + cutLo R r) (b + cutHi R r) := by
  funext σ
  have hm := cut_shift R (-1) (cutLo R r) (cutHi R r) ((n:ℤ)+1) b σ
  rw [show (-1:ℤ)+(n+1) = n by ring, add_comm (cutLo R r), add_comm (cutHi R r)] at hm
  rw [hm]
  unfold baseCut
  rw [cut_eval,cut_eval]
  congr 1
  refine Finset.prod_congr rfl fun y _ => ?_
  simp only [coord,Function.comp_apply,reflectShift,Prod.mk_add_mk]
  rw [show (n:ℤ) - -1 = n+1 by omega, show (-1:ℤ)+1 = 0 by omega,
    sub_zero,show (n:ℤ)+1 + -1 = n by omega,add_zero]
  ring_nf

lemma exact_steps {R m : ℕ} (hR : 1 ≤ R) (hm : 2 ≤ m) :
    trapSteps R m = R*m := by
  unfold trapSteps
  rw [← Nat.cast_mul, Nat.floor_natCast,max_eq_right (by nlinarith : 2 ≤ m*R),mul_comm]

lemma Model.gram {t L R : ℕ} (hR : 1 ≤ R) (ht : 1 ≤ t) (hu : 0 ≤ u)
    {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrL : r < (L:ℝ)) (hsL : s < (L:ℝ))
    (τ : Fin 3) (a : ℝ) :
    ⟪d.heat R t (d.read R t (baseCut R r)),d.shift R τ a (d.heat R t (d.read R t (baseCut R s)))⟫_ℂ =
    kernel R u (↑(2*t+τ.val : ℕ)) a r s := by
  rw [d.correlate R t (L+1) hR ht _ _ (baseCut_slab hr hrL hR) (baseCut_slab hs hsL hR),
      baseCut_move]
  unfold kernel
  rw [as_cov hR hu]
  dsimp only [baseCut]
  rw [exact_steps hR (by omega : 2 ≤ 2*t+τ.val)]

lemma Model.read_sq {t L R : ℕ} (hR : 1 ≤ R) (ht : 1 ≤ t) (hu : 0 ≤ u)
    {r : ℝ} (hr : 1 ≤ r) (hrL : r < (L:ℝ)) :
    ‖d.read R t (baseCut R r)‖ ^ 2 =
      qTrapezoid R u ((halfSteps R t : ℝ) / R) r r 0 := by
  have hd : Disjoint (edges (-1) (cutLo R r) (cutHi R r))
      (edges (halfSteps R t) (cutLo R r) (cutHi R r)) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨y,_,heq⟩ := Finset.mem_map.mp hf
    have h : (halfSteps R t : ℤ) = -1 := congrArg (fun w : Site × Site => w.1.1) heq
    omega
  have hrt : 1 ≤ R*t := by nlinarith
  have hsteps : trapSteps R ((halfSteps R t : ℝ) / R) = halfSteps R t := by
    unfold trapSteps
    rw [div_mul_cancel₀ _ (by positivity : (R:ℝ) ≠ 0),Nat.floor_natCast]
    apply max_eq_right
    unfold halfSteps
    omega
  rw [d.reflect R t (L+1) hR ht _ (baseCut_slab hr hrL hR)]
  simp_rw [show ∀ σ, baseCut R r (σ ∘ reflectShift (halfSteps R t) 0) =
    cut R (halfSteps R t) (cutLo R r) (cutHi R r) σ from fun σ => by
      simpa only [zero_add] using congrFun (baseCut_move R (halfSteps R t) r 0) σ]
  unfold baseCut
  rw [mean_prod hR hu _ _ _ _ _ _ hd]
  unfold qTrapezoid bondsJ
  simp only [hsteps,zero_mul,Int.floor_zero,zero_add]
  rfl

/-- The coincident-radius case of the dual four-point inequality.
For t=1 the reflecting rows can be only one physical unit apart. -/
def AtOne (inp : PublishedTrialInputs H) : Prop :=
  ∀ (R : ℕ) (T r : ℝ), 1 ≤ R → 1 ≤ T → 1 ≤ r →
    qTrapezoid R 0 T r r 0 -
      dualSample inp.dualPair R T (0 - (r-r)/2) (-r/2) 0 *
        dualSample inp.dualPair R T (0 + (r-r)/2) (r/2) 0 ≤
      dualSample inp.dualPair R 0 r (-r/2) 0 * dualSample inp.dualPair R 0 r (-r/2) 0 +
      dualSample inp.dualPair R T (0 + (r+r)/2) (-r/2) 0 *
        dualSample inp.dualPair R T (0 - (r+r)/2) (r/2) 0

lemma Model.read_uniform (inp : PublishedTrialInputs H) (hf : AtOne inp)
    {t : ℕ} (ht : 1 ≤ t) (hu : 0 ≤ u) (L : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ∀ r : ℝ, 1 ≤ r → r < (L:ℝ) →
      ‖d.read R t (baseCut R r)‖ ≤ A := by
  obtain ⟨B,c,hB,hc,hdec⟩ := aLat_decay_thm inp
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [hdec,eventually_ge_atTop (1:ℕ)] with R hd hR r hr hrL
  let T : ℝ := (halfSteps R t : ℝ) / R
  have hT : 1 ≤ T := by
    unfold T
    rw [one_le_div (by positivity : (0:ℝ) < R)]
    have : R ≤ R*t := by nlinarith
    exact_mod_cast (show R ≤ halfSteps R t by unfold halfSteps; omega)
  have hb (s y x : ℝ) (hs : 1 ≤ s ∨ 1 ≤ y) :
      dualSample inp.dualPair R s y x 0 ∈ Icc 0 B := by
    have h1 : (1/2:ℝ) ≤ Real.sqrt (s^2+y^2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      rcases hs with h|h <;> nlinarith [sq_nonneg s,sq_nonneg y]
    obtain ⟨h0,h2⟩ := hd s y x 0 h1
    exact ⟨h0,h2.trans (mul_le_of_le_one_right hB.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.sqrt_nonneg _))))⟩
  have hp {x y : ℝ} (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) :
      x*y ≤ B^2 := (mul_le_mul hx.2 hy.2 hy.1 hB.le).trans_eq (sq B).symm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [d.read_sq hR ht hu hr hrL]
  apply (qTrapezoid_le_zero_thm R hu T r r 0).2.trans
  have h0 := hb 0 r (-r/2) (Or.inr hr)
  linarith only [sq_nonneg B,hf R T r hR hT hr, hp h0 h0,
    hp (hb T (0-(r-r)/2) (-r/2) (Or.inl hT)) (hb T (0+(r-r)/2) (r/2) (Or.inl hT)),
    hp (hb T (0+(r+r)/2) (-r/2) (Or.inl hT)) (hb T (0-(r+r)/2) (r/2) (Or.inl hT))]

def grid (R L : ℕ) := Finset.Ico (R : ℤ) ((L : ℤ)*R)

lemma mesh_bounds {R L : ℕ} (hR : 1 ≤ R) {n : ℤ} (hn : n ∈ grid R L) :
    1 ≤ mesh R n ∧ mesh R n < (L : ℝ) := by
  have hp : 0 < (R : ℝ) := by positivity
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
  unfold mesh
  rw [one_le_div hp, div_lt_iff₀ hp]
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

def Model.raw (t L : ℕ) (f : ℝ → ℂ) (R : ℕ) :=
  ((R : ℂ)⁻¹) • ∑ i ∈ grid R L, f (mesh R i) • d.read R t (baseCut R (mesh R i))

def Model.vec (t L : ℕ) (f : ℝ → ℂ) (R : ℕ) := d.heat R t (d.raw t L f R)

lemma Model.form_eq {t L R : ℕ} (hR : 1 ≤ R) (ht : 1 ≤ t) (hu : 0 ≤ u)
    (f g : ℝ → ℂ) (τ : Fin 3) (a : ℝ) :
    ⟪d.vec t L f R, d.shift R τ a (d.vec t L g R)⟫_ℂ =
      latticeTrial R L f g u (↑(2*t+τ.val : ℕ)) a := by
  unfold Model.vec Model.raw latticeTrial
  simp only [map_smul, map_sum, inner_smul_left, inner_smul_right, map_inv₀,
    map_natCast, inner_sum, sum_inner]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2⟩ := mesh_bounds hR hi
  obtain ⟨h3,h4⟩ := mesh_bounds hR hj
  rw [d.gram hR ht hu h1 h3 h2 h4]
  ring

lemma grid_estimate {R L : ℕ} (hR : 1 ≤ R) {f : ℝ → ℂ} {B C : ℝ}
    (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) (hc : 0 ≤ C)
    (z : ℤ → X R) (hz : ∀ i ∈ grid R L, ‖z i‖ ≤ C) :
    ‖((R : ℂ)⁻¹) • ∑ i ∈ grid R L, f (mesh R i) • z i‖ ≤ (L : ℝ) * B * C := by
  have hp : 0 < (R : ℝ) := by positivity
  have hcard : ((grid R L).card : ℝ) ≤ (L:ℝ)*R := by
    have h : (grid R L).card ≤ L*R := by
      unfold grid
      rw [Int.card_Ico]
      have : (0:ℤ) ≤ (L:ℤ)*R := by positivity
      rw [← Nat.cast_mul]
      omega
    exact_mod_cast h
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans ?_
  have hs : (∑ i ∈ grid R L, ‖f (mesh R i) • z i‖) ≤ ∑ _i ∈ grid R L, B * C :=
    Finset.sum_le_sum fun i hi => by
      rw [norm_smul]; exact mul_le_mul (hf _) (hz i hi) (norm_nonneg _) hb
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  apply (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hcard
    (mul_nonneg hb hc))) (inv_nonneg.mpr hp.le)).trans
  exact le_of_eq (by field_simp)

omit [∀ k, InnerProductSpace ℂ (X k)] in
lemma bounded_of_eventual {x : ∀ k, X k} {M : ℝ} (h : ∀ᶠ k in atTop, ‖x k‖ ≤ M) :
    Ultra.Bdd x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max M (∑ k ∈ Finset.range N, ‖x k‖),fun k => ?_⟩
  rcases lt_or_ge k N with hk|hk
  · exact (Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_range.mpr hk)).trans
      (le_max_right _ _)
  · exact (hN k hk).trans (le_max_left _ _)

theorem Model.localized (inp : PublishedTrialInputs H) (hf : AtOne inp)
    (hω : (ω : Filter ℕ) ≤ atTop) {t : ℕ} (ht : 1 ≤ t) (hu : 0 ≤ u)
    (L : ℕ) {f : ℝ → ℂ} {B : ℝ} (hb : 0 ≤ B) (hfb : ∀ x, ‖f x‖ ≤ B) :
    Ultra.Bdd (d.vec t L f) ∧ Approx d.os ω (d.vec t L f) := by
  obtain ⟨C,hC,he⟩ := d.read_uniform inp hf ht hu L
  have hraw : Ultra.Bdd (d.raw t L f) := by
    apply bounded_of_eventual (M := (L:ℝ)*B*C)
    filter_upwards [eventually_ge_atTop (1:ℕ),he] with R hR h
    exact grid_estimate hR hb hfb hC.le _ (fun i hi =>
      h _ (mesh_bounds hR hi).1 (mesh_bounds hR hi).2)
  constructor
  · obtain ⟨M,hM⟩ := hraw
    refine ⟨M,fun k => ?_⟩
    exact ((d.heat k t).le_of_opNorm_le (d.hh k t) _).trans (by rw [one_mul]; exact hM k)
  intro ε hε
  obtain ⟨δ,hδ,hpin⟩ := d.pin_bound t (L+1) ht
  have hl : Tendsto (fun m => (L:ℝ)*B*(max (δ m) 0 * C)) atTop (𝓝 0) := by
    simpa using ((hδ.max (tendsto_const_nhds (x := (0:ℝ)))).mul_const C).const_mul ((L:ℝ)*B)
  obtain ⟨m,hm,hgood⟩ := (hpin.and (hl.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨a,ha⟩ := d.localize t m ht _ hraw _ (half_pos hε)
  refine ⟨a,?_⟩
  filter_upwards [ha,hm.filter_mono hω,he.filter_mono hω,
    (eventually_ge_atTop (1:ℕ)).filter_mono hω] with R hloc hpin' hnorm hR
  let U (i : ℤ) := d.read R t (baseCut R (mesh R i))
  have hz (i) (hi : i ∈ grid R L) : ‖U i - d.proj R m (U i)‖ ≤ max (δ m) 0 * C := by
    obtain ⟨h1,h2⟩ := mesh_bounds hR hi
    exact (hpin' _ (baseCut_slab h1 h2 hR) (baseCut_pos _ _)).trans
      (mul_le_mul (le_max_left _ _) (hnorm _ h1 h2) (norm_nonneg _) (le_max_right _ _))
  have hbound : ‖d.raw t L f R - d.proj R m (d.raw t L f R)‖ ≤
      (L:ℝ)*B*(max (δ m) 0*C) := by
    unfold Model.raw
    simp only [map_smul,map_sum,← smul_sub,← Finset.sum_sub_distrib]
    exact grid_estimate hR hb hfb (by positivity) (fun i => U i - d.proj R m (U i)) hz
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (d.heat R t
    (d.proj R m (d.raw t L f R))) _) ?_
  have ht' := (d.heat R t).le_of_opNorm_le (d.hh R t)
    (d.raw t L f R - d.proj R m (d.raw t L f R))
  rw [map_sub,one_mul] at ht'
  unfold Model.vec
  linarith

lemma truncation {r1 : ℝ} {f g : ℝ → ℂ} {L R : ℕ} (hR : 1 ≤ R) (hLR : L ≤ R)
    (hl : r1 < (L:ℝ)) (hs : ∀ x, x ∉ Icc 1 r1 → f x = 0)
    (ht : ∀ x, x ∉ Icc 1 r1 → g x = 0) (u T a : ℝ) :
    latticeTrial R L f g u T a = latticeTrial R R f g u T a := by
  have hsub : grid R L ⊆ grid R R := Finset.Ico_subset_Ico le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hLR) (by positivity))
  have hout (i) (hi : i ∈ grid R R) (ho : i ∉ grid R L) : mesh R i ∉ Icc 1 r1 := by
    intro h
    apply ho
    refine Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,?_⟩
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < R)).mp (h.2.trans_lt hl)
    exact_mod_cast hh
  unfold latticeTrial
  congr 1
  refine Eq.trans ?_ (Finset.sum_subset hsub (f := fun i =>
    ∑ j ∈ grid R R, starRingEnd ℂ (f (mesh R i)) * g (mesh R j) *
      kernel R u T a (mesh R i) (mesh R j)) (fun i hi ho => by simp [hs _ (hout i hi ho)]))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_subset hsub fun j hj ho => ?_
  rw [ht _ (hout j hj ho),mul_zero,zero_mul]

variable [CompleteSpace K]

/-- Represent a finite set of trial states and select the common approximating scales. -/
theorem Model.simultaneous (inp : PublishedTrialInputs H) (hf : AtOne inp)
    (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] {t L : ℕ}
    (ht : 1 ≤ t) (hu : 0 < u) {r1 : ℝ} (hL : r1 < (L:ℝ))
    (f : ι → ℝ → ℂ) (hb : ∀ i, Continuous (f i) ∧ ∀ x, x ∉ Icc 1 r1 → f i x = 0) :
    ∃ (v : ι → K) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ ∀ i j (τ : Fin 3) a,
      corr ω u (2*t+τ.val) (f i) (f j) a = ⟪v i,d.cont τ a (v j)⟫_ℂ ∧
      Tendsto (fun k => latticeTrial (R k) L (f i) (f j) u (↑(2*t+τ.val : ℕ)) a)
        atTop (𝓝 (corr ω u (2*t+τ.val) (f i) (f j) a)) := by
  let x := fun i => d.vec t L (f i)
  have hx (i) : Ultra.Bdd (x i) ∧ Approx d.os ω (x i) := by
    obtain ⟨B,hB,hfB⟩ := bound_test (hb i).1 (hb i).2
    exact d.localized inp hf hω ht hu.le L hB hfB
  choose v hv using fun i => realize d.os ω hω (hx i).1 (hx i).2
  obtain ⟨R,hR,hvR⟩ := choose_scales d.os ω hω x v hv
  refine ⟨v,R,hR,fun i j τ a => ?_⟩
  have he (l : Filter ℕ) (hl : l ≤ atTop) (hh : ∀ i, Represents d.os l (x i) (v i)) :
      Tendsto (fun k => latticeTrial k L (f i) (f j) u (↑(2*t+τ.val : ℕ)) a)
      l (𝓝 ⟪v i,d.cont τ a (v j)⟫_ℂ) := by
    have hj := extend_pair d.os hl (hh i) (hh j) (hx i).1 (hx j).1
      (fun k => d.shift k τ a) (d.cont τ a) (fun k => d.hs k τ a)
      (d.hc τ a) (d.convergence τ a)
    exact hj.congr' (((eventually_ge_atTop (1:ℕ)).filter_mono hl).mono fun k hk =>
      d.form_eq hk ht hu.le (f i) (f j) τ a)
  have h1 : corr ω u (2*t+τ.val) (f i) (f j) a = ⟪v i,d.cont τ a (v j)⟫_ℂ := by
    unfold corr
    apply Tendsto.limUnder_eq
    apply (he _ hω hv).congr'
    filter_upwards [(eventually_ge_atTop (1:ℕ)).filter_mono hω,
      (eventually_ge_atTop L).filter_mono hω] with k hk hkL
    exact truncation hk hkL hL (hb i).2 (hb j).2 _ _ _
  refine ⟨h1,?_⟩
  rw [h1]
  exact tendsto_map'_iff.mp (he _ hR hvR)

include d in
theorem Model.common (inp : PublishedTrialInputs H) (hf : AtOne inp)
    (hω : (ω : Filter ℕ) ≤ atTop) (hu : 0 < u)
    (T L : ℕ) (r1 : ℝ) (hT : 2 ≤ T) (_hr : 1 ≤ r1) (hL : r1 < (L:ℝ))
    (S : Set (ℝ → ℂ)) (hs : S.Finite)
    (hb : ∀ f ∈ S, Continuous f ∧ ∀ x, x ∉ Icc 1 r1 → f x = 0) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ f ∈ S, ∀ g ∈ S, ∀ a,
      Tendsto (fun k => latticeTrial (R k) L f g u T a) atTop (𝓝 (corr ω u T f g a)) := by
  let _ := hs.fintype
  let τ : Fin 3 := ⟨T%2,by omega⟩
  obtain ⟨v,R,hR,h⟩ := d.simultaneous inp hf hω (show 1 ≤ T/2 by omega) hu hL
    (fun i : S => i.val) (fun i => hb i i.property)
  refine ⟨R,hR,fun f hF g hG a => ?_⟩
  have hl := (h ⟨f,hF⟩ ⟨g,hG⟩ τ a).2
  rw [show 2 * (T/2) + τ.val = T by dsimp [τ]; omega] at hl
  exact hl

include d in
theorem Model.direct (inp : PublishedTrialInputs H) (hf : AtOne inp)
    (hω : (ω : Filter ℕ) ≤ atTop) (hu : 0 < u)
    (t : ℕ) (r₁ : ℝ) (ht : 1 ≤ t) (_hr : 1 ≤ r₁)
    (n : ℕ) (basis : Fin n → (ℝ → ℂ))
    (hb : ∀ i, Continuous (basis i) ∧ ∀ r, r ∉ Set.Icc (1 : ℝ) r₁ → basis i r = 0) :
    ∃ (v : ℝ → Fin n → H) (G : Fin 3 → Fin n → Fin n → ℝ → ℂ),
      (∀ τ i j, ContinuousAt (G τ i j) 0) ∧
      (∀ τ i j, G τ i j 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        form ω u (2 * t + τ.1) (basis i) (basis j)) ∧
      (∀ τ i j, ∀ᵐ P ∂volume,
        ⟪v P i, M.semigroup P (τ.1 : ℝ) (v P j)⟫_ℂ = G τ i j P) := by
  obtain ⟨L,hL⟩ := exists_nat_gt r₁
  obtain ⟨v,R,hR,h⟩ := d.simultaneous inp hf hω ht hu hL basis hb
  have hcol : Tail := Columns.column_decay inp inp.dual_row_four
  have hrep (τ : Fin 3) (i j : Fin n) :
      ∃ G : ℝ → ℂ, Continuous G ∧ G 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        form ω u (2*t+τ.val) (basis i) (basis j) ∧
        ∀ᵐ p ∂volume, ⟪d.fiber (v i) p, M.semigroup p (τ.val : ℝ) (d.fiber (v j) p)⟫_ℂ = G p := by
    have hT : (2 : ℝ) ≤ (↑(2*t+τ.val : ℕ)) := by exact_mod_cast (show 2 ≤ 2*t+τ.val by omega)
    have hi := corr_integrable inp hcol hu hT hL (hb i).1 (hb i).2 (hb j).1 (hb j).2 hR
      (fun a => (h i j τ a).2)
    obtain ⟨hfi,hfe⟩ := d.spec τ (v i) (v j)
    exact Recovery.recover hfi hi (fun x => (h i j τ _).1.trans (hfe x))
  choose G hG hz ha using hrep
  exact ⟨fun p i => d.fiber (v i) p,G,fun τ i j => (hG τ i j).continuousAt,hz,ha⟩

theorem make_common (inp : PublishedTrialInputs H) (hf : AtOne inp)
    (hω : (ω : Filter ℕ) ≤ atTop)
    (hm : ∀ u, 0 < u → Available u (inp.specU u) ω) :
    TrialCells.CommonLimit (form ω) := by
  intro u T L r1 hu hT hr hL S hs hb
  obtain ⟨A,K,iK,jK,cK,X,iX,jX,⟨D⟩⟩ := hm u hu
  obtain ⟨R,hR,h⟩ := D.common inp hf hω hu T L r1 hT hr hL S hs hb
  exact ⟨R,corr ω u T,hR,fun f hF g hG => ⟨rfl,h f hF g hG⟩⟩

theorem make_direct (inp : PublishedTrialInputs H) (hf : AtOne inp)
    (hω : (ω : Filter ℕ) ≤ atTop)
    (hm : ∀ u, 0 < u → Available u (inp.specU u) ω)
    (u : ℝ) (t : ℕ) (r₁ : ℝ) (hu : 0 < u) (ht : 1 ≤ t) (hr : 1 ≤ r₁)
    (n : ℕ) (basis : Fin n → (ℝ → ℂ))
    (hb : ∀ i, Continuous (basis i) ∧ ∀ r, r ∉ Set.Icc (1 : ℝ) r₁ → basis i r = 0) :
    ∃ (v : ℝ → Fin n → H) (G : Fin 3 → Fin n → Fin n → ℝ → ℂ),
      (∀ τ i j, ContinuousAt (G τ i j) 0) ∧
      (∀ τ i j, G τ i j 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        form ω u (2 * t + τ.1) (basis i) (basis j)) ∧
      (∀ τ i j, ∀ᵐ P ∂volume,
        ⟪v P i, (inp.specU u).semigroup P (τ.1 : ℝ) (v P j)⟫_ℂ = G τ i j P) := by
  obtain ⟨A,K,iK,jK,cK,X,iX,jX,⟨D⟩⟩ := hm u hu
  exact D.direct inp hf hω hu t r₁ ht hr n basis hb

lemma at_one (inp : PublishedTrialInputs H) : AtOne inp :=
  fun R T r hR hT hr => (inp.lebowitz_four_bound R T r r 0 hR hT hr hr).2

end Rows

namespace PublishedTrialInputs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem trial_common (inp : PublishedTrialInputs H) : TrialCells.CommonLimit inp.trialForm :=
  Rows.make_common inp (Rows.at_one inp) inp.rowFilter_free inp.rows

theorem trial_direct_integral (inp : PublishedTrialInputs H)
    (u : ℝ) (t : ℕ) (r₁ : ℝ) (hu : 0 < u) (ht : 1 ≤ t) (hr : 1 ≤ r₁)
    (n : ℕ) (basis : Fin n → (ℝ → ℂ))
    (hb : ∀ i, Continuous (basis i) ∧ ∀ r, r ∉ Set.Icc (1 : ℝ) r₁ → basis i r = 0) :
    ∃ (v : ℝ → Fin n → H) (G : Fin 3 → Fin n → Fin n → ℝ → ℂ),
      (∀ τ i j, ContinuousAt (G τ i j) 0) ∧
      (∀ τ i j, G τ i j 0 = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        inp.trialForm u (2 * t + τ.1) (basis i) (basis j)) ∧
      (∀ τ i j, ∀ᵐ P ∂volume,
        ⟪v P i, (inp.specU u).semigroup P (τ.1 : ℝ) (v P j)⟫_ℂ = G τ i j P) :=
  Rows.make_direct inp (Rows.at_one inp) inp.rowFilter_free inp.rows u t r₁ hu ht hr n basis hb

end PublishedTrialInputs
end IsingWeakFieldParticles
