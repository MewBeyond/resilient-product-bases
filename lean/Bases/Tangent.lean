import Bases.Centers

/-!
# Two tangents and the optimal upper envelope

One tangent keeps the bulk term. A second detects labels whose centralizer
term is large but whose loops suppress failure. Complete the square after summing.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable (G)

lemma bulk_reserve (x p : ℝ) (h : x = scale G p) :
    exp (logN G-x)*(1-p) ≤ intensity G 1 p := by
  have a (g : G) : exp (-x)*(1-rt g*p) ≤ failure 1 p g := by
    rw [failure,psi_one]
    calc
      _ ≤ exp (-x)*exp (-(rt g*p)) :=
        mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(rt g*p))]) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add,exp_le_exp,h]
        linarith [mu_hi p g]
  have b := sum_le_sum (s := univ) (fun g _ => a g)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_mul,sum_rt] at b
  rw [logN,sub_eq_add_neg,exp_add,exp_log (order_pos _)]
  refine le_trans (le_of_eq ?_) b
  unfold orderR
  ring

lemma reserve_one : exp (logN G-bCenter G)*(1-pick G (bCenter G)) ≤ 1 := by
  have h := bulk_reserve G _ _ (pick_exact G (bc G).1).symm
  exact h.trans (bc G).2.2.le

lemma reserve_two (h : pick G (bCenter G) ≤ 1/2) :
    exp (logN G-bCenter G) ≤ 2 := by
  nlinarith [reserve_one G,exp_pos (logN G-bCenter G)]

lemma b_range (h : pick G (bCenter G) ≤ 1/2) :
    logN G-log 2 ≤ bCenter G ∧ bCenter G ≤ 2*logN G := by
  have v := log_le_log (exp_pos _) (reserve_two G h)
  rw [log_exp] at v
  exact ⟨by linarith,(center_order G).trans (y_range G).2⟩

variable {G}
variable {x y w p : ℝ}

lemma tangent_label (hx : 0 ≤ x) (hs : x ≤ y) (hw : 0 ≤ w) (hp : 0 ≤ p)
    (he : scale G p = x) (g : G) :
    exp (-x)*(1-rt g*p) + exp (-w)*((1+w)*(exp ((y-x)/2)*exp (-(rate g*y))-exp (-x)) -
      rt g*p*exp (-(x/2))) ≤ exp (-mu p g) := by
  let u := rt g*(p-p^2/2)
  have ha : u ≤ rt g*p := by
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p]) (rt_nn _)
  have first : 1-rt g*p ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
  have second : exp (-w)*(1+w-rt g*p) ≤ exp (-u) := calc
    _ ≤ exp (-w)*exp (w-u) := mul_le_mul_of_nonneg_left
        (by linarith [add_one_le_exp (w-u)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf
  have lo : exp (-x) ≤ exp (-(rate g*x)) := exp_le_exp.mpr (by nlinarith [(rate_range g).2])
  have hi : exp (-(rate g*x)) ≤ exp (-(x/2)) := exp_le_exp.mpr (by nlinarith [(rate_range g).1])
  have move : exp ((y-x)/2)*exp (-(rate g*y)) ≤ exp (-(rate g*x)) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [(rate_range g).1]
  have t : (1+w)*(exp ((y-x)/2)*exp (-(rate g*y))-exp (-x))-rt g*p*exp (-(x/2)) ≤
      (exp (-(rate g*x))-exp (-x))*(1+w-rt g*p) := by
    linarith [mul_le_mul_of_nonneg_left move (show 0 ≤ 1+w by positivity),
      mul_le_mul_of_nonneg_left (show exp (-(rate g*x))-exp (-x) ≤ exp (-(x/2)) by
        linarith [exp_pos (-x)]) (mul_nonneg (rt_nn g) hp)]
  rw [mu,he,neg_add,exp_add]
  change _ ≤ exp (-(rate g*x))*exp (-u)
  linarith [mul_le_mul_of_nonneg_left t (exp_pos (-w)).le,
    mul_le_mul_of_nonneg_left second (sub_nonneg.mpr lo),
    mul_le_mul_of_nonneg_left first (exp_pos (-x)).le]

end

section

variable {G : Type} [Group G] [Fintype G]

variable (G)

lemma pick_term {x : ℝ} (hx : 0 ≤ x) :
    orderR G*pick G x*exp (-(x/2)) = √x*exp ((logN G-x)/2) := by
  have n := order_pos G
  have t : exp (logN G/2) = √(orderR G) := by
    rw [← Real.sqrt_sq (exp_pos _).le,← exp_nat_mul,logN]
    norm_num [show 2 * (log (orderR G)/2) = log (orderR G) by ring, exp_log n]
  rw [show (logN G-x)/2 = logN G/2+-(x/2) by ring,exp_add,t,pick,sqrt_div hx]
  have := sqrt_pos_of_pos n
  field_simp
  rw [sq_sqrt n.le,mul_comm]

lemma tangent_sum (w : ℝ) (hw : 0 ≤ w) :
    (1+w)*exp ((yCenter G-bCenter G)/2-w) ≤ 1-exp (logN G-bCenter G) +
      exp (logN G-bCenter G)*pick G (bCenter G) +
      (1+w)*exp (-w)*exp (logN G-bCenter G) +
      exp (-w)*√(bCenter G)*exp ((logN G-bCenter G)/2) := by
  have t := sum_le_sum (s := univ) (fun g _ => tangent_label (bc G).1 (center_order G)
    hw (pick_nn ..) (pick_exact G (bc G).1) g)
  rw [← curve_formula,(bc G).2.2,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,
    nsmul_eq_mul,card_univ,← sum_mul,sum_rt,← mul_sum,sum_sub_distrib,← mul_sum,
    sum_sub_distrib,← mul_sum,← thetaSum,(yc G).2.2,sum_const,nsmul_eq_mul,card_univ,
    ← sum_mul,← sum_mul,sum_rt,pick_term G (bc G).1] at t
  rw [sub_eq_add_neg _ w,exp_add,sub_eq_add_neg (logN G) (bCenter G),exp_add,
    show exp (logN G) = orderR G by exact exp_log (order_pos _)]
  rw [sub_eq_add_neg (logN G)] at t
  change (exp _ * (orderR G * _ - _) + _ * (_ * (_ - orderR G * _) - _)) ≤ _ at t
  linarith

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def saddle (w : ℝ) := 4 * (w/(w+2)) * exp (2*w)
def saddleRoot (x : ℝ) := if h : ∃ t, 0 ≤ t ∧ saddle t = x then h.choose else 0

lemma saddle_mono : StrictMonoOn saddle (Set.Ici 0) := by
  intro a ha b _ h
  change 0 ≤ a at ha
  have hb := ha.trans h.le
  have t : a/(a+2) < b/(b+2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold saddle
  apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) _ (by positivity) (by positivity)
  exact exp_le_exp.mpr (by linarith)

lemma saddle_cross (h : 0 ≤ x) : 0 ≤ saddleRoot x ∧ saddle (saddleRoot x) = x := by
  have hx : 1 ≤ 4*((x+2)/(x+2+2)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have a : x ≤ saddle (x+2) := by
    calc
      _ ≤ exp (2*(x+2)) := by linarith [add_one_le_exp (2*(x+2))]
      _ ≤ _ := le_mul_of_one_le_left (exp_pos _).le hx
  have b : ContinuousOn saddle (Set.Icc 0 (x+2)) := by
    unfold saddle
    have hn : ∀ y ∈ Set.Icc 0 (x+2), y+2 ≠ 0 := by
      intro y hy
      have := hy.1
      positivity
    fun_prop (disch := exact hn)
  have c : ∃ t, 0 ≤ t ∧ saddle t = x := by
    obtain ⟨t,⟨ht,_⟩,ht'⟩ := intermediate_value_Icc (by positivity) b
      (show x ∈ _ from ⟨by simpa [saddle] using h,a⟩)
    exact ⟨t,ht,ht'⟩
  rw [saddleRoot,dif_pos c]
  exact c.choose_spec

lemma saddle_grow : Tendsto saddleRoot atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [eventually_ge_atTop (saddle (max z 0)),eventually_ge_atTop 0] with t ht h
  obtain ⟨p,q⟩ := saddle_cross h
  rw [← q] at ht
  exact (le_max_left _ _).trans ((saddle_mono.le_iff_le (show 0 ≤ max z 0 from le_max_right _ _) p).mp ht)

def limitGap (w : ℝ) := 2*(w+log 2-log (w+2))
def envelope (L : ℝ) := limitGap (saddleRoot L)

lemma limit_exp (h : 0 ≤ x) : exp (limitGap x/2-x) = 2/(x+2) := by
  rw [show limitGap x/2-x = log 2-log (x+2) by unfold limitGap; ring,
    ← log_div (by norm_num) (by positivity),exp_log (by positivity)]

lemma square_complete (hx : 0 ≤ x) (h : saddle x = y) (z : ℝ) :
    -z^2+exp (-x)*√y*z = x/(x+2) - (z-exp (-x)*√y/2)^2 := by
  have hy : 0 ≤ y := by rw [← h,saddle]; positivity
  have he : exp (-x)^2*y = 4*(x/(x+2)) := by
    rw [← h,saddle,← exp_nat_mul,Nat.cast_ofNat,mul_neg,exp_neg]
    field_simp
  nlinarith [congrArg (exp (-x)^2 * ·) (sq_sqrt hy)]

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def optimum (w L : ℝ) := exp (-w)*√L/2
def charge (w : ℝ) := 1+w/(w+2)
def slackGap (w p : ℝ) := 2*p + 2*(w+2)*exp (-w)

lemma saddle_charge (hx : 0 ≤ x) :
    1 ≤ charge x ∧ charge x ≤ 2 ∧ (1+x)*exp (limitGap x/2-x) = charge x := by
  rw [limit_exp hx,charge]
  have lo : 0 ≤ x/(x+2) := by positivity
  have hi : x/(x+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨by linarith,by linarith,by field_simp; ring⟩

lemma sqrt_charge (h : 1 ≤ x) (hy : 0 ≤ y) :
    √y*exp ((x-y)/2) ≤ √x*exp ((x-y)/2) + 2 := by
  have hx : 0 ≤ x := by linarith
  have h1 : 1 ≤ √x := by simpa using sqrt_le_sqrt h
  have e : √y ≤ √x+2*exp ((y-x)/2) := by
    rcases le_total y x with t|t
    · linarith [sqrt_le_sqrt t,exp_pos ((y-x)/2)]
    have a := sqrt_le_sqrt t
    nlinarith [sq_sqrt hx,sq_sqrt hy,add_one_le_exp ((y-x)/2)]
  have r := mul_le_mul_of_nonneg_right e (exp_pos ((x-y)/2)).le
  rw [add_mul,mul_assoc,← exp_add,show (y-x)/2 + (x-y)/2 = 0 by ring,exp_zero,mul_one] at r
  exact r

lemma gap_bound_core {s t L p w : ℝ} (hw : 0 ≤ w) (h : saddle w = L)
    (a : (1+w)*exp (s/2-w) ≤ 1-t^2+exp (-w)*√L*t + slackGap w p) :
    charge w * ((s-limitGap w)/2) + (t-optimum w L)^2 ≤ slackGap w p := by
  have lo := mul_le_mul_of_nonneg_left (add_one_le_exp ((s-limitGap w)/2))
    ((show (0:ℝ) ≤ 1 by norm_num).trans (saddle_charge hw).1)
  rw [← (saddle_charge hw).2.2,mul_assoc _ _ (exp _),
    ← exp_add,show limitGap w/2-w+(s-limitGap w)/2 = s/2-w by ring,
    (saddle_charge hw).2.2] at lo
  unfold optimum
  have sq := square_complete hw h t
  linarith [show charge w = 1+w/(w+2) by rfl,(saddle_charge hw).2.2]

end

section

variable {G : Type} [Group G] [Fintype G]

def tiltCenter (G : Type) [Fintype G] [Group G] := exp ((logN G-bCenter G)/2)
def gap (G : Type) [Fintype G] [Group G] := yCenter G - bCenter G
def centProb (G : Type) [Fintype G] [Group G] := pick G (bCenter G)

variable (G)

lemma stability_envelope (h : 1 ≤ logN G) (hp : centProb G ≤ 1/2) :
    charge (saddleRoot (logN G)) * ((gap G - envelope (logN G))/2) +
    (tiltCenter G-optimum (saddleRoot (logN G)) (logN G))^2 ≤
    slackGap (saddleRoot (logN G)) (centProb G) := by
  obtain ⟨hw,hw'⟩ := saddle_cross (logN_range G).1
  apply gap_bound_core hw hw'
  let w := saddleRoot (logN G)
  have h2 := reserve_two G hp
  have a := mul_le_mul_of_nonneg_left (sqrt_charge h (bc G).1) (exp_pos (-w)).le
  have b := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (1+w)*exp (-w) by have : 0 ≤ w := hw; positivity)
  have c := mul_le_mul_of_nonneg_right h2 (pick_nn G (bCenter G))
  have v : tiltCenter G ^ 2 = exp (logN G - bCenter G) := by
    rw [tiltCenter,← exp_nat_mul]; norm_num; ring
  rw [v]
  change (1+w)*exp ((yCenter G-bCenter G)/2-w) ≤ 1-_ + exp (-w)*√(logN G)*tiltCenter G +
    slackGap w (pick G (bCenter G))
  unfold tiltCenter slackGap
  linarith [tangent_sum G w hw]

theorem gap_upper (h : 1 ≤ logN G) (hp : centProb G ≤ 1/2) :
    gap G - envelope (logN G) ≤ 2 * slackGap (saddleRoot (logN G)) (centProb G) := by
  have r := (saddle_cross (logN_range G).1).1
  have p : 0 ≤ centProb G := pick_nn ..
  by_cases e : gap G - envelope (logN G) ≤ 0
  · exact e.trans (by unfold slackGap; positivity)
  obtain u := stability_envelope G h hp
  nlinarith [(saddle_charge r).1,
    sq_nonneg (tiltCenter G-optimum (saddleRoot (logN G)) (logN G))]

end

end Bases
