-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0, see LICENSE.
module
public import IsingWeakFieldParticles.Proofs.Sec3Near

/-! # Uniform convergence for the actual displacements of rounded cuts -/
@[expose] public section
noncomputable section
open LatticeGibbs LatticeGibbs.Planar Filter Topology
namespace IsingWeakFieldParticles.Disordered

lemma cutEnd_error (R : ℕ) (x : ℝ) : |(cutEnd R x : ℝ) - x * R| ≤ 1 := by
  unfold cutEnd cutHi cutLo
  split
  · rw [abs_le]
    constructor <;> linarith [Int.le_ceil (-(-2 * x) / 2 * R), Int.ceil_lt_add_one (-(-2 * x) / 2 * R)]
  · rw [Int.cast_add, abs_le]
    constructor <;> linarith [Int.le_ceil (-(2 * x) / 2 * R), Int.ceil_lt_add_one (-(2 * x) / 2 * R),
      Int.floor_le (2 * x * R), Int.lt_floor_add_one (2 * x * R)]

lemma displacement_error (R : ℕ) (x a y : ℝ) :
    |((⌊a * R⌋ + cutEnd R (x + y - a) - cutEnd R x : ℤ) : ℝ) - y * R| ≤ 3 := by
  rw [Int.cast_sub, Int.cast_add, abs_le]
  constructor <;> linarith [abs_le.mp (cutEnd_error R x),
    abs_le.mp (cutEnd_error R (x+y-a)), Int.floor_le (a * R), Int.lt_floor_add_one (a * R)]

def sampleSite (R : ℕ) (t y x a : ℝ) : Site :=
  (((if t = 0 then 0 else trapSteps R |t|+1 : ℕ) : ℤ),
    ⌊a * R⌋ + cutEnd R (x + y - a) - cutEnd R x)

lemma time_error (R : ℕ) (t y x a : ℝ) :
    |((sampleSite R t y x a).1:ℝ) - |t| * R| ≤ 3 := by
  simp only [sampleSite,trapSteps,Int.cast_natCast]
  have hnn : 0 ≤ |t| * (R:ℝ) := by positivity
  split
  · subst t; norm_num
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_max,Nat.cast_ofNat,abs_le]
  have hlo := Nat.floor_le hnn
  have hhi := Nat.lt_floor_add_one (|t| * (R:ℝ))
  rcases le_total (2:ℝ) (⌊|t| * R⌋₊:ℝ) with h|h
  · rw [max_eq_right h]; constructor <;> linarith
  · rw [max_eq_left h]; constructor <;> linarith

lemma sample_dist {R : ℕ} (hr : 1 ≤ R) (t y x a : ℝ) :
    dist (latticePoint R (sampleSite R t y x a)) (|t|,y) ≤ 3/(R:ℝ) := by
  have hR : (0:ℝ) < R := by exact_mod_cast hr
  have bound (j : ℤ) (u : ℝ) (hj : |(j:ℝ)-u*R| ≤ 3) :
      |(j:ℝ)/R-u| ≤ 3/(R:ℝ) := by
    rw [div_sub' hR.ne',mul_comm (R:ℝ) u,abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right hj hR.le
  simp only [latticePoint,Prod.dist_eq,Real.dist_eq,max_le_iff]
  exact ⟨bound _ _ (time_error R t y x a),bound _ _ (displacement_error R x a y)⟩

def length (p : ℝ × ℝ) := Real.sqrt (p.1^2+p.2^2)
lemma length_abs (t y : ℝ) : length (|t|,y) = Real.sqrt (t^2+y^2) := by simp [length]

lemma compact {F : ℕ → Site → ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Ioi 0))
    (hF : ∀ p : ℝ × ℝ, p ≠ (0,0) → ∀ x : ℕ → Site,
      Tendsto (fun R => latticePoint R (x R)) atTop (𝓝 p) →
      Tendsto (fun R => F R (x R)) atTop (𝓝 (G (length p))))
    (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t y x a : ℝ,
      1/2 ≤ Real.sqrt (t^2+y^2) → Real.sqrt (t^2+y^2) ≤ M →
      |F R (sampleSite R t y x a) - G (Real.sqrt (t^2+y^2))| ≤ ε := by
  by_contra! h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop h
  choose t y x a hlo hhi herr using hbad
  let p := fun i => (|t i|,y i)
  let w := fun i => sampleSite (φ i) (t i) (y i) (x i) (a i)
  have hb (i) : p i ∈ Set.Icc (-M) M ×ˢ Set.Icc (-M) M := by
    have h1 : |t i| ≤ M :=
      (Real.sqrt_sq_eq_abs _).ge.trans ((Real.sqrt_le_sqrt
        (le_add_of_nonneg_right (sq_nonneg (y i)))).trans (hhi i))
    have h2 : |y i| ≤ M :=
      (Real.sqrt_sq_eq_abs _).ge.trans ((Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (sq_nonneg (t i)))).trans (hhi i))
    exact ⟨⟨by dsimp [p]; linarith [abs_nonneg (t i)],h1⟩,abs_le.mp h2⟩
  obtain ⟨q,_,ψ,hψ,hq⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hb
  have hlen : Tendsto (fun n => length (p (ψ n))) atTop (𝓝 (length q)) :=
    (show Continuous length by unfold length; fun_prop).continuousAt.tendsto.comp hq
  have hqpos : 1/2 ≤ length q := ge_of_tendsto hlen (Eventually.of_forall fun n =>
    (hlo (ψ n)).trans_eq (length_abs _ _).symm)
  have hq0 : q ≠ (0,0) := by intro hh; rw [hh] at hqpos; norm_num [length] at hqpos
  have hGq := (hG.continuousAt (isOpen_Ioi.mem_nhds (show 0 < length q by linarith))).tendsto.comp hlen
  have hmono := hφ.comp hψ
  have hw : Tendsto (fun n => latticePoint ((φ ∘ ψ) n) ((w ∘ ψ) n)) atTop (𝓝 q) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n => 3/((φ (ψ n)):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
    have hsum := hlim.add (tendsto_iff_dist_tendsto_zero.mp hq)
    rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsum
    filter_upwards [hmono.tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
    exact (dist_triangle _ (p (ψ n)) q).trans (add_le_add
      (sample_dist hn (t (ψ n)) (y (ψ n)) (x (ψ n)) (a (ψ n))) le_rfl)
  have hl := lattice_subseq (hF q hq0) hmono hw
  have hdiff := (hl.sub hGq).abs
  rw [sub_self,abs_zero] at hdiff
  obtain ⟨n,hn⟩ := (hdiff.eventually (gt_mem_nhds hε)).exists
  have he := herr (ψ n)
  rw [← length_abs (t _) (y _)] at he
  exact he.not_ge (le_of_lt hn)

end IsingWeakFieldParticles.Disordered
