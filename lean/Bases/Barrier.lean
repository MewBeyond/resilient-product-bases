import Bases.Light
import Bases.Phase

/-!
# Universal bounds below the critical scale

A large fraction of labels have at most two square roots. Their aggregate
probability forces a universal lower bound on the sampling scale.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma reference_lower (hp : 0 ≤ p) (g : G) :
    (1-rt g*p)*psi h (scale G p) ≤ failure h p g := by
  have e := scale_nn G p
  have r := mul_nonneg (rt_nn g) hp
  apply le_trans _ (psi_anti (mu_nn hp g) (mu_hi p g) h)
  apply le_trans _ (psi_log_lower e (le_add_of_nonneg_right r) h)
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (scale G p -
    (scale G p+rt g*p))]) (psi_nn e _)

lemma aggregate_lower (hp : 0 ≤ p) :
    (1-p)*orderR G*psi h (scale G p) ≤ intensity G h p := by
  have r := sum_le_sum (s := (univ : Finset G)) (fun g _ => reference_lower (h := h) hp g)
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_rt] at r
  change (_ ≤ ∑ g : G, failure h p g)
  refine le_trans (le_of_eq ?_) r
  rw [orderR];ring

lemma bulk_log (hh : 0 < h) (hp : 0 ≤ p) {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hx : scale G p ≤ a*h+d) :
    (1-p)*exp (logN G- h*cost a-d-(log a+log (h:ℝ)/2+1)) ≤ intensity G h p := by
  have hn := order_pos G
  rcases le_total 1 p with e|e
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le) (intensity_nn _ _ hp)
  apply le_trans _ (aggregate_lower hp)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have i : 0 < a*h := by positivity
  have r := exp_le_exp.mpr (cost_lower hh ha)
  rw [exp_log (psi_pos i.le hh)] at r
  have u := (psi_log_lower i.le (le_add_of_nonneg_right hd) h).trans (psi_anti (scale_nn ..) hx h)
  have t := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left r (exp_pos _).le).trans u) hn.le
  rw [← exp_add] at t
  refine le_trans (le_of_eq ?_) t
  conv_rhs => lhs;rw [← exp_log hn]
  rw [← exp_add,logN]
  congr 1;ring

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def Subcritical (l : Filter ι) (T : ι → Play) (a : ℝ) :=
  Tendsto (fun i => ((T i).L - (T i).h*cost a)/√(T i).L) l atTop

namespace Regime

variable (e : Regime l T) {a : ℝ}
include e

lemma test_mass (v : Subcritical l T a) (b : ℝ) :
    Tendsto (fun i => exp ((T i).L-(T i).h*cost a-b*√(T i).L-
      (log a + log (T i).h/2 + 1))) l atTop := by
  obtain ⟨_,_,A,_,_,ha,t⟩ := e.conditions
  apply tendsto_exp_atTop.comp
  apply tendsto_atTop_mono' _ _ (div_trial (v := fun i => (T i).L-(T i).h*cost a)
    e.log_grow v b (log a+log A/2+1))
  filter_upwards [t,eventually_pos e.log_grow] with i hi he
  have p : (0:ℝ) < (T i).h := Nat.cast_pos.mpr hi.2.2.2.2.2.1
  have r := log_le_log p hi.2.2.2.2.2.2
  rw [log_mul ha.ne' he.ne'] at r
  linarith

theorem forced (ha : 1 < a) (t : BoundedMean l T) (v : Subcritical l T a) :
    Tendsto (fun i => ((T i).x-a*(T i).h)/√(T i).L) l atTop := by
  obtain ⟨c,_,h⟩ := t
  apply tendsto_atTop.2
  intro b
  let w := max 0 b
  have r : 0 ≤ w := le_max_left _ _
  filter_upwards [e.prob,e.allowance,h,eventually_pos e.log_grow,
    e.prob_null.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    (e.test_mass v w).eventually (eventually_gt_atTop (2*c))] with i hp hh hc hi he ht
  apply le_trans (le_max_right (0:ℝ) b)
  rw [le_div_iff₀ (sqrt_pos.mpr hi)]
  by_contra! hs
  have u := bulk_log (G := (T i).G) hh hp.1 (zero_lt_one.trans ha)
    (mul_nonneg r (sqrt_nonneg (T i).L)) (by change (T i).x ≤ _;linarith)
  have z : (T i).lam ≤ c := (le_abs_self _).trans hc
  change (1-(T i).p)*exp ((T i).L-_-_-_) ≤ (T i).lam at u
  nlinarith [mul_nonneg (sub_nonneg.mpr he)
    (exp_pos ((T i).L-(T i).h*cost a-w*√(T i).L-(log a+log (T i).h/2+1))).le]

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def stretch (j : ℕ) : ℝ := (1-1/(2*(j:ℝ)))⁻¹
def alpha (j : ℕ) := barrier (stretch j)

lemma stretch_gt {j : ℕ} (hj : 1 ≤ j) : 1 < stretch j := by
  have a : (1:ℝ) ≤ j := by exact_mod_cast hj
  have b : 0 < (j:ℝ) := zero_lt_one.trans_le a
  unfold stretch
  rw [one_lt_inv₀]
  · exact sub_lt_self _ (by positivity)
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))

lemma class_mu {p : ℝ} (hp : Chance p) {G : Type} [Group G] [Fintype G] (g : G)
    {j : ℕ} (hj : 1 ≤ j) (hc : (j:ℝ) ≤ cl g) : scale G p/stretch j ≤ mu p g := by
  have a : (0:ℝ) < j := Nat.cast_pos.mpr hj
  refine le_trans ?_ (mu_lo hp g)
  rw [stretch,div_inv_eq_mul,mul_comm,rate]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) _)
    (scale_nn ..)

namespace Regime

variable (e : Regime l T) {a : ℝ}
include e

lemma from_limsup (ha : 1 < a)
    (v : limsup (fun i => (T i).h / (T i).L) l < barrier a) : Subcritical l T a := by
  obtain ⟨b,hb,hc⟩ := exists_between v
  have hp := cost_pos ha
  have t : 0 < 1-b*cost a := by
    rw [barrier,← one_div,lt_div_iff₀ hp] at hc
    exact sub_pos.mpr hc
  obtain ⟨_,_,A,_,_,_,h⟩ := e.conditions
  have z : ∀ᶠ i in l, ((T i).h:ℝ)/(T i).L ≤ A :=
    (h.and (eventually_pos e.log_grow)).mono fun _ h =>
      (div_le_iff₀ h.2).mpr h.1.2.2.2.2.2.2
  apply root_dominates e.log_grow t
  filter_upwards [eventually_lt_of_limsup_lt hb (isBoundedUnder_of_eventually_le z),
    eventually_pos e.log_grow] with i hi he
  nlinarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hi).le hp.le]

lemma phase_tail (ha : 1 < a) (t : BoundedMean l T) (v : Subcritical l T a) :
    Null l (fun i => psi (T i).h ((T i).x/a)) := by
  have h := (e.forced ha t v).atTop_div_const (zero_lt_one.trans ha)
  have z : Tendsto (fun i => ((T i).x/a-(T i).h)/√(T i).L) l atTop := by
    apply h.congr'
    filter_upwards [eventually_pos e.log_grow] with i hi
    have := zero_lt_one.trans ha
    field_simp
  have r := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp z)
  obtain ⟨_,C,_,hc,hC,_,a'⟩ := e.conditions
  apply nbound (nconst (C/a) r)
  filter_upwards [a',eventually_pos e.log_grow,eventually_pos z,e.allowance]
    with i hi he hh hw
  have k := (div_pos_iff_of_pos_right (sqrt_pos.mpr he)).mp hh
  have x := zero_lt_one.trans ha
  refine ⟨psi_nn (div_nonneg (T i).x_nn x.le) _,le_trans (tail_power hw (sub_pos.mp k)) ?_⟩
  dsimp only [Function.comp_def]
  rw [div_pow,sq_sqrt he.le,inv_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hi.2.2.2.2.1 x.le

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

lemma stretch_one : stretch 1 = 2 := by norm_num [stretch]
lemma stretch_two : stretch 2 = 4/3 := by norm_num [stretch]

lemma alpha_one : alpha 1 = (1-log 2)⁻¹ := by
  rw [alpha,stretch_one,barrier,cost,show (2:ℝ)-1 = 1 by norm_num]
lemma alpha_two : alpha 2 = (1/3-log (4/3))⁻¹ := by
  rw [alpha,stretch_two,barrier,cost,show (4:ℝ)/3-1 = 1/3 by norm_num]

theorem phase_light (e : Regime l T) (t : BoundedMean l T) {j : ℕ} (hj : 1 ≤ j)
    (a : Subcritical l T (stretch j)) : LightAt l T j := by
  intro ε hε
  filter_upwards [(e.phase_tail (stretch_gt hj) t a).eventually (gt_mem_nhds hε),
    e.prob] with i hi he
  intro g hg
  exact lt_of_le_of_lt (psi_anti (div_nonneg (T i).x_nn (zero_lt_one.trans (stretch_gt hj)).le)
    (class_mu he g hj hg) _) hi

theorem universal_phase (e : Regime l T) (t : BoundedMean l T) (r : Rule) :
    (∀ j : ℕ, 1 ≤ j → limsup (fun i => (T i).h / (T i).L) l < alpha j → LightAt l T j) ∧
    (limsup (fun i => (T i).h / (T i).L) l < alpha 1 →
      Null l (fun i => countTV ((T i).D r) (T i).lam)) ∧
    (limsup (fun i => (T i).h / (T i).L) l < alpha 2 →
      Null l (fun i => TV ((T i).D r) (T i).B)) := by
  have h : ∀ j : ℕ, 1 ≤ j → limsup (fun i => (T i).h / (T i).L) l < alpha j → LightAt l T j :=
    fun j hj u => phase_light e t hj (e.from_limsup (stretch_gt hj) u)
  exact ⟨h,fun u => e.poisson_TV t (h 1 le_rfl u) r,
    fun u => e.bernoulli_TV t (h 2 (by decide) u) r⟩

end

section

set_option maxHeartbeats 3500000 in
theorem alpha_two_decimal :
    21.905200003 < alpha 2 ∧ alpha 2 < 21.905200004 := by
  have h := abs_le.mp (abs_log_sub_add_sum_range_le (x := 1/4) (by norm_num) 23)
  rw [show 1-1/4 = ((4:ℝ)/3)⁻¹ by norm_num,log_inv] at h
  norm_num [sum_range_succ] at h
  rw [alpha,stretch_two,barrier,← one_div,lt_div_iff₀ (cost_pos (by norm_num)),
    div_lt_iff₀ (cost_pos (by norm_num))]
  unfold cost
  constructor <;> linarith

set_option maxHeartbeats 3500000 in
theorem alpha_one_decimal :
    3.258891353 < alpha 1 ∧ alpha 1 < 3.258891354 := by
  have h := abs_le.mp (abs_log_sub_add_sum_range_le (x := 1/2) (by norm_num) 37)
  rw [show 1-1/2 = (2:ℝ)⁻¹ by norm_num,log_inv] at h
  norm_num [sum_range_succ] at h
  rw [alpha,stretch_one,barrier,← one_div,lt_div_iff₀ (cost_pos (by norm_num)),
    div_lt_iff₀ (cost_pos (by norm_num))]
  unfold cost
  constructor <;> linarith

end

end Bases
