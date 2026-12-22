import Bases.Rapid
import Bases.Regimes
import Bases.Tangent

/-!
# The second term and stability at the upper envelope

The saddle parameter has an implicit definition. Its rapid-error inequality
gives the secondary coefficient as well as rigidity of near extremizers.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

def leadGap (L : ℝ) := log L - 2*log (log L) + log 4
def secondary : ℝ := 4*(log 2-1)

lemma saddle_log {t : ℝ} (h : 0 < t) :
    log (saddle t) = log 4+log (t/(t+2))+2*t := by
  rw [saddle,log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp]

lemma saddle_origin (hu : Tendsto u l atTop) :
    Tendsto (fun i => log (u i)-2*saddleRoot (u i)) l (𝓝 (log 4)) := by
  have hw := saddle_grow.comp hu
  have e := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hw
  have a := (e.const_add 1).inv₀ (by norm_num)
  have b : Tendsto (fun i => saddleRoot (u i)/(saddleRoot (u i)+2)) l (𝓝 1) := by
    norm_num at a
    apply a.congr'
    filter_upwards [eventually_pos hw] with i hi
    dsimp only [Function.comp_def] at *
    field_simp
  have z := (b.log one_ne_zero).const_add (log 4)
  rw [log_one,add_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_pos hu,eventually_pos hw] with i hi he
  have t := saddle_log he
  simp only [Function.comp_def,(saddle_cross hi.le).2] at t
  linarith

lemma saddle_ratio (hu : Tendsto u l atTop) (c : ℝ) :
    Tendsto (fun i => 2*(saddleRoot (u i)+c)/log (u i)) l (𝓝 1) := by
  have h := ((saddle_origin hu).sub_const (2*c)).div_atTop (tendsto_log_atTop.comp hu)
  have a := h.const_sub 1
  rw [sub_zero] at a
  apply a.congr'
  filter_upwards [eventually_pos (tendsto_log_atTop.comp hu)] with i hi
  dsimp only [Function.comp_def] at *
  field_simp; ring

lemma saddle_div (hu : Tendsto u l atTop) :
    Tendsto (fun i => saddleRoot (u i)/log (u i)) l (𝓝 (1/2)) := by
  simpa only [add_zero,mul_div_assoc,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
    (saddle_ratio hu 0).div_const 2

lemma saddle_phi (hu : Tendsto u l atTop) (c : ℝ) :
    Tendsto (fun i => log (u i) * log (log (u i)/(2*(saddleRoot (u i)+c)))) l
      (𝓝 (log 4-2*c)) := by
  have e : Tendsto (fun i => log (u i)/(2*(saddleRoot (u i)+c))) l (𝓝 1) := by
    simpa only [inv_div,inv_one] using (saddle_ratio hu c).inv₀ one_ne_zero
  apply log_delta e
  have h := (saddle_origin hu).sub_const (2*c)
  have a := e.mul h
  rw [one_mul] at a
  apply a.congr'
  filter_upwards [(saddle_grow.comp hu).eventually (eventually_gt_atTop (-c))] with i hi
  have ht : 0 < saddleRoot (u i)+c := by change -c < saddleRoot (u i) at hi; linarith
  field_simp; ring

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

lemma saddle_expansion (hu : Tendsto u l atTop) :
    Tendsto (fun i => log (u i)*(envelope (u i)-leadGap (u i))) l (𝓝 secondary) := by
  have hl : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)];ring
  have t := (saddle_phi hu 0).add (saddle_phi hu 2)
  rw [show log 4 - 2*0 + (log 4-2*2) = secondary by unfold secondary; linarith] at t
  apply t.congr'
  filter_upwards [eventually_pos hu,eventually_pos (saddle_grow.comp hu),
    eventually_pos (tendsto_log_atTop.comp hu)] with i hi he hg
  dsimp only [Function.comp_def] at he hg
  have g := saddle_log he
  rw [(saddle_cross hi.le).2,log_div he.ne' (by positivity)] at g
  rw [add_zero,← mul_add,envelope,limitGap,leadGap,
    log_div hg.ne' (by positivity),log_div hg.ne' (by positivity),
    log_mul two_ne_zero he.ne',log_mul two_ne_zero (by positivity)]
  exact congrArg (log (u i)*·) (by linarith)

lemma saddle_leading (hu : Tendsto u l atTop) :
    Null l (fun i => envelope (u i)-leadGap (u i)) := by
  apply ((saddle_expansion hu).div_atTop (tendsto_log_atTop.comp hu)).congr'
  filter_upwards [eventually_pos (tendsto_log_atTop.comp hu)] with i hi
  exact mul_div_cancel_left₀ _ hi.ne'

lemma secondary_negative : secondary < 0 := by
  unfold secondary
  have := log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num)
  linarith

lemma lead_ratio (hu : Tendsto u l atTop) :
    Tendsto (fun i => leadGap (u i)/log (u i)) l (𝓝 1) := by
  have q := log_power_div (tendsto_log_atTop.comp hu) 1
  simp only [Function.comp_def,pow_one] at q
  have a := ((tendsto_const_nhds (x := (1:ℝ))).sub (nconst 2 q)).add
    ((tendsto_const_nhds (x := log 4)).div_atTop (tendsto_log_atTop.comp hu))
  rw [sub_zero,add_zero] at a
  apply a.congr'
  filter_upwards [eventually_pos (tendsto_log_atTop.comp hu)] with i hi
  unfold leadGap
  simp only [Function.comp_def] at *
  rw [add_div,sub_div,div_self hi.ne',mul_div_assoc]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable (large : Tendsto (fun i => (T i).n) l atTop)
include large

lemma rapid_center : Rapid l (fun i => (T i).L) (fun i => centProb (T i).G) := by
  apply Rapid.from_square
  refine (((rapid_log large).times).scale 2).down ?_
  refine .of_forall fun i => ⟨sq_nonneg _,?_⟩
  change pick (T i).G (bCenter (T i).G)^2 ≤ 2*((orderR (T i).G)⁻¹*logN (T i).G)
  rw [pick_sq _ (bc _).1,← div_eq_inv_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((center_order _).trans (y_range _).2) (order_pos _).le

lemma rapid_slack : Rapid l (fun i => log (T i).L)
    (fun i => slackGap (saddleRoot (T i).L) (centProb (T i).G)) := by
  have t : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  have a := (rapid_center large).resize t (show Null l (fun i => log (T i).L/(T i).L) by
    simpa only [pow_one] using log_power_div t 1)
  have w := saddle_grow.comp t
  have b := rapid_exp w
  have e : Tendsto (fun i => log (T i).L/(saddleRoot (T i).L)) l (𝓝 (1/2 : ℝ)⁻¹) := by
    simpa only [inv_div] using (saddle_div t).inv₀ (by norm_num)
  refine ((a.scale 2).add (((b.times.add (b.scale 2)).resize w e).scale 2)).congr ?_
  exact .of_forall fun _ => by unfold slackGap; dsimp only [Function.comp_def]; ring

lemma envelope_rapid : Rapid l (fun i => log (T i).L) (fun i =>
    max 0 (gap (T i).G - envelope (T i).L)) := by
  have t : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  apply ((rapid_slack large).abs.scale 2).down
  filter_upwards [t.eventually (eventually_ge_atTop 1),
    (rapid_center large).null.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hv
  exact ⟨le_max_left _ _,max_le (by positivity)
    ((gap_upper _ hi hv).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)))⟩

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable (large : Tendsto (fun i => (T i).n) l atTop)
include large

theorem secondary_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, log (T i).L * (gap (T i).G-leadGap (T i).L) < secondary + ε := by
  have t : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  have a := (saddle_expansion t).add ((envelope_rapid large).times.null)
  rw [add_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    eventually_pos (tendsto_log_atTop.comp t)] with i hi he
  dsimp only [Function.comp_def] at he
  linarith [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ)
    (gap (T i).G-envelope (T i).L)) he.le]

theorem centering_gap :
    ∀ᶠ i in l, 0 ≤ gap (T i).G ∧ gap (T i).G < leadGap (T i).L := by
  have t : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  filter_upwards [secondary_upper large (neg_pos.mpr secondary_negative),
    eventually_pos (tendsto_log_atTop.comp t)] with i hi he
  rw [add_neg_cancel] at hi
  exact ⟨sub_nonneg.mpr (center_order _),
    sub_neg.mp (neg_of_mul_neg_right hi he.le)⟩

lemma gap_small : Null l (fun i => gap (T i).G/(T i).L) := by
  have t : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  have u := (lead_ratio t).mul (log_power_div t 1)
  rw [one_mul] at u
  refine nbound u ?_
  filter_upwards [centering_gap large,eventually_pos t,
    eventually_pos (tendsto_log_atTop.comp t)] with i hi he ha
  dsimp only [Function.comp_def] at ha
  rw [pow_one,← mul_div_assoc,div_mul_cancel₀ _ ha.ne']
  exact ⟨div_nonneg hi.1 he.le,div_le_div_of_nonneg_right hi.2.le he.le⟩

lemma saddle_rigid (h : Null l (fun i => gap (T i).G - envelope (T i).L)) :
    Null l (fun i => bCenter (T i).G - (T i).L) := by
  have t : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  let q := fun i => saddleRoot (T i).L
  have g : Tendsto q l atTop := saddle_grow.comp t
  have k : Limited l (fun i => charge (q i)) :=
    limited_of_nonneg (.of_forall fun _ => le_trans zero_le_one
      (saddle_charge (saddle_cross (Play.L_nn _)).1).1)
      (.of_forall fun _ => (saddle_charge (saddle_cross (Play.L_nn _)).1).2.1)
  have d : Null l (fun i => tiltCenter (T i).G-optimum (q i) (T i).L) := by
    apply nsquare
    apply nbound (nsub (rapid_slack large).null (k.mul_null (show
      Null l (fun i => (gap (T i).G-envelope (T i).L)/2) by simpa using h.div_const 2)))
    filter_upwards [t.eventually (eventually_ge_atTop 1),
      (rapid_center large).null.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi he
    exact ⟨sq_nonneg _,le_sub_iff_add_le.mpr (by rw [add_comm]; exact stability_envelope _ hi he)⟩
  have r : Tendsto (fun i => optimum (q i) (T i).L) l (𝓝 1) := by
    have s := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop g).const_add 1
    have f := (s.inv₀ (by norm_num)).sqrt
    rw [add_zero,inv_one,sqrt_one] at f
    apply f.congr'
    filter_upwards [eventually_pos g] with i hi
    have a := square_complete (saddle_cross (T i).L_nn).1 (saddle_cross (T i).L_nn).2 0
    change -_ + _*0 = q i/(q i+2) - (0-optimum (q i) (T i).L)^2 at a
    have hn : 0 ≤ optimum (q i) (T i).L := by unfold optimum; positivity
    rw [show (1+2/q i)⁻¹ = q i/(q i+2) by field_simp,
      show q i/(q i+2) = optimum (q i) (T i).L ^ 2 by linarith,sqrt_sq hn]
  have e := ((via_diff d r).log one_ne_zero).const_mul (-2)
  simp only [tiltCenter,log_one,mul_zero,log_exp] at e
  exact e.congr fun _ => by rw [Play.L];ring

end

end Bases
