import Bases.Sizing

/-!
# Sharpness to all logarithmic orders

Trial centers give both intensity equations up to rapid error. A uniform
crossing estimate transfers this accuracy to the true centers.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {q d : ι → ℝ}

namespace Tall

variable (a : Tall l q d)
include a

lemma root_payment :
    Rapid l (fineScale q) (fun i => √(idealB (q i) (d i) (W (q i))/d i)-W (q i)) := by
  have h : Rapid l (fineScale q) (fun i =>
      (idealB (q i) (d i) (W (q i))/d i)/W (q i)^2-1) := by
    refine (a.b_ratio.product a.accurate.inv_one).congr ?_
    filter_upwards [eventually_pos (base_grow a.grows),eventually_pos (W_grow a.grows)] with i hi he
    have := a.dpos i
    rw [model,idealD]
    field_simp
  have t : Limited l (fun i => W (q i)/fineScale q i) :=
    limited_lim (saddle_div (base_grow a.grows))
  refine (h.sqrt_one.factor (fine_grow a.grows) t).congr ?_
  filter_upwards [eventually_pos (W_grow a.grows),eventually_pos (base_grow a.grows),
    a.b_ratio.near.eventually (lt_mem_nhds zero_lt_one)] with i hi he hg
  have x := (div_pos_iff_of_pos_right he).mp hg
  rw [sqrt_div (div_nonneg x.le (a.dpos i).le),sqrt_sq hi.le,sub_mul,
    div_mul_cancel₀ _ hi.ne',one_mul]

lemma pay_rapid :
    Rapid l (fineScale q) (fun i => shiftPay (baseLog (q i)) (idealB (q i) (d i) (W (q i)))
      (d i) (W (q i)) (q i)) := by
  have f : Limited l (fun i => (2*d i)⁻¹) :=
    limited_lim (tendsto_inv_atTop_zero.comp (a.d_grow.const_mul_atTop zero_lt_two))
  refine (((a.accurate.log.scale (1/2)).sub a.root_payment).add
    ((a.small (limited_lim a.b_ratio.near)).right f)).congr ?_
  exact .of_forall fun i => by rw [shiftPay,model]; ring

lemma bulk_rapid : Rapid l (fineScale q) (fun i =>
    (1-(q i)⁻¹)*exp (idealB (q i) (d i) (W (q i))/q i)-1) :=
  a.q_tiny.flip.product (a.small (limited_lim a.b_ratio.near)).exp_sub

lemma log_change : Rapid l (fineScale q) (fun i =>
    envelope (baseLog (q i)+log (d i))-limitGap (W (q i))) := by
  refine a.d_tiny.below ?_
  filter_upwards [eventually_pos (base_grow a.grows)] with i hi
  have k := gap_continuity hi (le_add_of_nonneg_right (log_nonneg (a.d_one i)))
  rw [add_sub_cancel_left] at k
  exact k

end Tall

end

section

variable {ι : Type*} {l : Filter ι} {q d : ι → ℝ} {T : ι → Play}

namespace Tall

variable (a : Tall l q d) (s : ∀ i, ProductProfile (T i).G (q i) (d i))
include a s

lemma L_eq (i : ι) : (T i).L = baseLog (q i)+log (d i) :=
  (s i).log_size (a.pos i) (a.dpos i)

lemma full_ratio : Rapid l (fineScale q) (fun i => (T i).L/baseLog (q i)-1) := by
  simp only [a.L_eq s]
  exact a.size_ratio

lemma log_order : Tendsto (fun i => (T i).L) l atTop :=
  ratio_grows (base_grow a.grows) (a.full_ratio s).near one_pos

lemma full_grow : Tendsto (fun i => (T i).n) l atTop :=
  (tendsto_exp_atTop.comp (a.log_order s)).congr fun _ => Play.L_exp _

lemma domain {x : ι → ℝ} (tx : Tendsto (fun i => x i/baseLog (q i)) l (𝓝 1)) :
    ∀ᶠ i in l, 0 ≤ x i ∧ x i ≤ (T i).n := by
  have u := ratio_grows (base_grow a.grows) tx one_pos
  filter_upwards [eventually_pos u,eventually_pos (base_grow a.grows),
    tx.eventually (ge_mem_nhds one_lt_two)] with i hi he ht
  have m : baseLog (q i) ≤ (T i).L := by
    rw [a.L_eq s]
    exact le_add_of_nonneg_right (log_nonneg (a.d_one i))
  have t : 2*(T i).L ≤ (T i).n := (logN_range _).2
  exact ⟨hi.le, by linarith [(div_le_iff₀ he).mp ht]⟩

lemma y_value : Rapid l (fineScale q) (fun i =>
    thetaSum (T i).G (idealY (q i) (d i))-1) := by
  have b := limited_lim a.q_tiny.flip.near
  have t := limited_lim (a.small (limited_lim a.y_ratio.near)).null.rexp
  refine ((a.inverse.right b).right t).congr ?_
  exact .of_forall fun i => by rw [(s i).uncorrected_value (a.pos i) (a.dpos i),add_sub_cancel_left]

lemma b_value : Rapid l (fineScale q) (fun i =>
    curve (T i).G (idealB (q i) (d i) (W (q i)))-1) := by
  have f : ∀ᶠ i in l, 0 < W (q i) := eventually_pos (W_grow a.grows)
  have p : Limited l (fun i => 2/(W (q i)+2)) :=
    limited_of_nonneg (c := 1) (f.mono fun _ _ => by positivity)
      (f.mono fun _ _ => (div_le_one (by positivity)).mpr (by linarith))
  have u : Limited l (fun i => W (q i)/(W (q i)+2)) :=
    limited_of_nonneg (c := 1) (f.mono fun _ _ => by positivity)
      (f.mono fun _ _ => (div_le_one (by positivity)).mpr (by linarith))
  refine ((a.pay_rapid.exp_sub.left p).add (a.bulk_rapid.left u)).congr ?_
  filter_upwards [f,eventually_pos (base_grow a.grows),a.domain s a.b_ratio.near] with i hi he ht
  rw [(s i).corrected_value (a.pos i) (a.dpos i) ht.1 rfl hi,
    pay_shift hi (a.dpos i) (saddle_cross he.le).2]
  have e : 2/(W (q i)+2)+W (q i)/(W (q i)+2) = 1 := by
    rw [← add_div,add_comm,div_self (by positivity)]
  linarith

end Tall

end

section

variable {ι : Type*} {l : Filter ι} {q d : ι → ℝ} {T : ι → Play}

namespace Tall

variable (a : Tall l q d) (s : ∀ i, ProductProfile (T i).G (q i) (d i))
include a s

lemma y_center : Rapid l (fineScale q) (fun i =>
    yCenter (T i).G-idealY (q i) (d i)) := by
  apply Rapid.upper_approx _ (a.y_value s)
  filter_upwards [a.domain s a.y_ratio.near,
    (a.y_value s).near.eventually (lt_mem_nhds zero_lt_one)] with i hi he
  exact (theta_slope _).error (yc _) hi.1 hi.2 he

lemma b_center : Rapid l (fineScale q) (fun i =>
    bCenter (T i).G-idealB (q i) (d i) (W (q i))) := by
  apply Rapid.upper_approx _ (a.b_value s)
  filter_upwards [a.domain s a.b_ratio.near,
    (a.b_value s).near.eventually (lt_mem_nhds zero_lt_one)] with i hi he
  exact (curve_slope _).error (bc _) hi.1 hi.2 he

lemma matching_base : Rapid l (fineScale q) (fun i =>
    gap (T i).G-envelope (T i).L) := by
  refine ((((a.y_center s).sub (a.b_center s)).add a.accurate.log).sub a.log_change).congr ?_
  filter_upwards [eventually_pos (base_grow a.grows),eventually_pos (W_grow a.grows)] with i hi he
  rw [a.L_eq s,gap]
  unfold model
  linarith [ideal_gap (q := q i) he (a.dpos i) (saddle_cross hi.le).2]

theorem matching : Rapid l (fun i => log (T i).L) (fun i =>
    gap (T i).G-envelope (T i).L) := by
  apply (a.matching_base s).resize (fine_grow a.grows) (x := 1)
  have t := ((a.full_ratio s).log.null.div_atTop (fine_grow a.grows)).add_const 1
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_pos (base_grow a.grows),eventually_pos (a.log_order s),
    eventually_pos (fine_grow a.grows)] with i hi he hv
  unfold fineScale at hv ⊢
  rw [log_div he.ne' hi.ne',sub_div,div_self hv.ne',sub_add_cancel]

theorem matched_secondary : Tendsto (fun i => log (T i).L *
    (gap (T i).G-leadGap (T i).L)) l (𝓝 secondary) := by
  have r := (saddle_expansion (a.log_order s)).add (a.matching s).times.null
  rw [add_zero] at r
  exact r.congr fun _ => by ring

theorem matched_leading : Null l (fun i => gap (T i).G-leadGap (T i).L) := by
  have r := nadd (a.matching s).null (saddle_leading (a.log_order s))
  exact r.congr fun _ => by ring

end Tall

end

section

def baseQ (k : ℕ) := orderR (fq 2 k)
def cyclicSize (k : ℕ) := oddSize (baseQ k)
def sharpGroup (k : ℕ) : Play :=
  host (PairGroup (0:fq 2 k) × Cycle (oddSize (baseQ k)))

lemma sharp_size : Tall atTop baseQ (fun k => (cyclicSize k:ℝ)) :=
  tall_size (fq_grow 2) (fun _ => order_pos _)

lemma sharp_formula (k : ℕ) :
    ProductProfile (sharpGroup k).G (baseQ k) (cyclicSize k) :=
  cyclic_profile (binary_good k) (size_odd _)

theorem exact_sharpness :
    Tendsto (fun k => (sharpGroup k).n) atTop atTop ∧
    Tendsto (fun k => cyclicSize k / (4*baseLog (baseQ k)/(log (baseLog (baseQ k)))^2))
      atTop (𝓝 1) ∧
    Rapid atTop (fun k => log (sharpGroup k).L)
      (fun k => gap (sharpGroup k).G-envelope (sharpGroup k).L) ∧
    Tendsto (fun k => log (sharpGroup k).L * (gap (sharpGroup k).G-leadGap (sharpGroup k).L))
      atTop (𝓝 secondary) ∧
    Null atTop (fun k => gap (sharpGroup k).G-leadGap (sharpGroup k).L) :=
  ⟨sharp_size.full_grow sharp_formula,sharp_size.asymptotic_size,
    sharp_size.matching sharp_formula,sharp_size.matched_secondary sharp_formula,
    sharp_size.matched_leading sharp_formula⟩

end

end Bases
