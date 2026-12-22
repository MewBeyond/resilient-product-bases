import Mathlib.Analysis.Convex.Deriv
import Bases.Means

/-!
# The two crossing points and the Yadin parameter

The centralizer-only sum and the true intensity at level one both have unique
crossings. The first is tied directly to Yadin's implicit equation.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def Slope (f : ℝ → ℝ) (z : ℝ) := ∀ ⦃a b⦄, 0 ≤ a → a ≤ b → b ≤ z →
  exp ((b-a)/2)*f b ≤ f a

def Crossing (f : ℝ → ℝ) (z b : ℝ) := 0 ≤ b ∧ b ≤ z ∧ f b = 1

variable {f : ℝ → ℝ}

lemma Slope.left (s : Slope f z) (r : Crossing f z b) (hx : 0 ≤ x) (h : x ≤ b) :
    exp ((b-x)/2) ≤ f x := by
  simpa only [r.2.2,mul_one] using s hx h r.2.1

lemma Slope.right (s : Slope f z) (r : Crossing f z b) (hx : x ≤ z) (h : b ≤ x) :
    f x ≤ exp ((b-x)/2) := by
  have t := s r.1 h hx
  rw [r.2.2] at t
  rw [show (b-x)/2 = -((x-b)/2) by ring,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact t

lemma Slope.locate (s : Slope f z) (r : Crossing f z b) (hx : 0 ≤ x) (h : f x ≤ 1) :
    b ≤ x := by
  by_contra! ht
  have := exp_le_exp.mp ((s.left r hx ht.le).trans (h.trans exp_zero.ge))
  linarith

lemma Slope.unique (s : Slope f z) (r : Crossing f z b) (t : Crossing f z x) :
    x = b :=
  le_antisymm (s.locate t r.1 r.2.2.le) (s.locate r t.1 t.2.2.le)

lemma Slope.error (s : Slope f z) (r : Crossing f z b) (hx : 0 ≤ x) (hy : x ≤ z)
    (hp : 0 < f x) : |b-x| ≤ 2*|log (f x)| := by
  rcases le_total x b with h|h
  · have := log_le_log (exp_pos _) (s.left r hx h)
    rw [log_exp] at this
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [le_abs_self (log (f x))]
  · have := log_le_log hp (s.right r hy h)
    rw [log_exp] at this
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [neg_le_abs (log (f x))]

lemma make_crossing (u : Continuous f) (hz : 0 ≤ z) (h : 1 ≤ f 0) (k : f z ≤ 1) :
    ∃ b, Crossing f z b := by
  obtain ⟨b,⟨h0,hz'⟩,he⟩ := intermediate_value_Icc' hz u.continuousOn (show 1 ∈ _ from ⟨k,h⟩)
  exact ⟨b,h0,hz',he⟩

end

section

variable {G : Type} [Group G] [Fintype G]

variable {x y : ℝ}

def pick (G : Type) [Fintype G] (x : ℝ) := √(x/orderR G)
def thetaSum (G : Type) [Fintype G] [Group G] (x : ℝ) := ∑ g : G, exp (-(rate g*x))
def curve (G : Type) [Fintype G] [Group G] (x : ℝ) := intensity G 1 (pick G x)

lemma pick_nn (G : Type) [Fintype G] (x : ℝ) : 0 ≤ pick G x := sqrt_nonneg _
lemma pick_mono (G : Type) [Fintype G] [Nonempty G] (h : x ≤ y) : pick G x ≤ pick G y :=
  sqrt_le_sqrt (div_le_div_of_nonneg_right h (order_pos _).le)
lemma pick_ok (h : x ≤ orderR G) : Chance (pick G x) :=
  ⟨pick_nn ..,sqrt_le_one.mpr ((div_le_one (order_pos G)).mpr h)⟩
lemma pick_sq (G : Type) [Fintype G] [Nonempty G] (h : 0 ≤ x) :
    pick G x ^ 2 = x/orderR G := sq_sqrt (div_nonneg h (order_pos _).le)
lemma pick_exact (G : Type) [Fintype G] [Nonempty G] (h : 0 ≤ x) :
    scale G (pick G x) = x := by
  rw [scale,pick_sq G h,mul_div_cancel₀ _ (order_pos _).ne']
lemma reselect (G : Type) [Fintype G] [Nonempty G] (h : 0 ≤ x) :
    pick G (scale G x) = x := by
  rw [pick,scale,mul_div_cancel_left₀ _ (order_pos _).ne',sqrt_sq h]

lemma curve_formula (G : Type) [Fintype G] [Group G] (x : ℝ) :
    curve G x = ∑ g : G, exp (-mu (pick G x) g) := by
  simp only [curve,intensity,failure,psi_one]

lemma theta_slope (G : Type) [Fintype G] [Group G] : Slope (thetaSum G) (orderR G) := by
  intro x y _ h _
  rw [thetaSum,mul_sum,thetaSum]
  apply sum_le_sum
  intro g _
  rw [← exp_add,exp_le_exp]
  nlinarith [(rate_range g).1]

lemma curve_slope (G : Type) [Fintype G] [Group G] : Slope (curve G) (orderR G) := by
  intro x y hx h hy
  rw [curve_formula,mul_sum,curve_formula]
  apply sum_le_sum
  intro g _
  rw [← exp_add,exp_le_exp,mu,mu,pick_exact G hx,pick_exact G (hx.trans h)]
  have a := pick_mono G h
  have b := (pick_ok hy).2
  have c : pick G x - pick G x^2/2 ≤ pick G y - pick G y^2/2 := by nlinarith
  nlinarith [(rate_range g).1,mul_le_mul_of_nonneg_left c (rt_nn g)]

lemma curve_le (hx : 0 ≤ x) (hy : x ≤ orderR G) : curve G x ≤ thetaSum G x := by
  rw [curve_formula,thetaSum]
  refine sum_le_sum fun g _ => exp_le_exp.mpr (neg_le_neg ?_)
  simpa only [pick_exact G hx] using mu_lo (pick_ok hy) g

end

section

variable {G : Type} [Group G] [Fintype G]

variable {x : ℝ}

lemma theta_bounds (G : Type) [Fintype G] [Group G] (hx : 0 ≤ x) :
    exp (logN G - x) ≤ thetaSum G x ∧ thetaSum G x ≤ exp (logN G - x/2) := by
  have s (a : ℝ) : exp (logN G - a) = ∑ _ : G, exp (-a) := by
    rw [logN,sub_eq_add_neg,exp_add,exp_log (order_pos _),sum_const,card_univ,
      nsmul_eq_mul,orderR]
  rw [s,s,thetaSum]
  constructor <;> apply sum_le_sum <;> intro g _ <;> rw [exp_le_exp] <;>
    nlinarith [(rate_range g).1,(rate_range g).2]

lemma logN_range (G : Type) [Fintype G] [Nonempty G] :
    0 ≤ logN G ∧ 2*logN G ≤ orderR G := by
  have hh := order_pos G
  refine ⟨log_nonneg (order_one _),?_⟩
  have := log_le_sub_one_of_pos (show 0 < orderR G/2 by positivity)
  rw [log_div hh.ne' (by norm_num)] at this
  unfold logN
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

variable (G) in
lemma theta_cross : ∃ b, Crossing (thetaSum G) (orderR G) b := by
  apply make_crossing _ (order_pos _).le
  · simpa [thetaSum,orderR] using (order_one G)
  · exact (theta_bounds G (order_pos _).le).2.trans
      (exp_le_one_iff.mpr (by linarith [(logN_range G).2]))
  · unfold thetaSum
    exact continuous_finset_sum _ (fun _ _ => by fun_prop)

variable (G) in
lemma curve_cross : ∃ b, Crossing (curve G) (orderR G) b := by
  apply make_crossing _ (order_pos _).le
  · simpa [curve_formula,mu,scale,pick,orderR] using (order_one G)
  · exact (curve_le (order_pos G).le le_rfl).trans ((theta_bounds G (order_pos _).le).2.trans
      (exp_le_one_iff.mpr (by linarith [(logN_range G).2])))
  · simp_rw [show curve G = fun x => ∑ g : G, exp (-mu (pick G x) g) from funext (curve_formula G)]
    unfold mu scale pick
    exact continuous_finset_sum _ (fun _ _ => by fun_prop)

def yCenter (G : Type) [Group G] [Fintype G] := (theta_cross G).choose
def bCenter (G : Type) [Group G] [Fintype G] := (curve_cross G).choose

variable (G)

lemma yc : Crossing (thetaSum G) (orderR G) (yCenter G) := (theta_cross G).choose_spec
lemma bc : Crossing (curve G) (orderR G) (bCenter G) := (curve_cross G).choose_spec

lemma center_order : bCenter G ≤ yCenter G :=
  (curve_slope G).locate (bc G) (yc G).1
    ((curve_le (yc G).1 (yc G).2.1).trans (yc G).2.2.le)

lemma y_range : logN G ≤ yCenter G ∧ yCenter G ≤ 2*logN G := by
  obtain ⟨h,k⟩ := theta_bounds G (yc G).1
  rw [(yc G).2.2,exp_le_one_iff] at h
  rw [(yc G).2.2,one_le_exp_iff] at k
  constructor <;> linarith

end

section

variable {G : Type} [Group G] [Fintype G]

def yadinSum (G : Type) [Fintype G] [Group G] (z : ℝ) :=
  ∑ g : G, exp (z * logN G * cent g / orderR G)

def Theta (G : Type) [Fintype G] [Group G] := yCenter G/(2*logN G)

lemma yadin_equation (z : ℝ) :
    2*z*logN G = log (yadinSum G z) ↔ thetaSum G (2*z*logN G) = 1 := by
  have e : thetaSum G (2*z*logN G) = exp (-(2*z*logN G)) * yadinSum G z := by
    rw [thetaSum,yadinSum,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← exp_add]
    congr 1
    have := order_pos G
    field_simp
    linarith [congrArg (· * z * logN G) (rate_order g)]
  have hp : 0 < yadinSum G z := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  rw [e,exp_neg,inv_mul_eq_one₀ (exp_pos _).ne']
  exact ⟨fun h => by rw [h,exp_log hp],fun h => by rw [← h,log_exp]⟩

theorem yadin_identity (h : 0 < logN G) :
    1/2 ≤ Theta G ∧ Theta G ≤ 1 ∧ 2*Theta G*logN G = yCenter G ∧
    (∀ z : ℝ, 1/2 ≤ z → z ≤ 1 → (2*z*logN G = log (yadinSum G z) ↔ z = Theta G)) := by
  have e : 2*Theta G*logN G = yCenter G := by unfold Theta; field_simp
  obtain ⟨a,b⟩ := y_range G
  refine ⟨?_,?_,e,?_⟩
  · exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  intro z hz hz'
  rw [yadin_equation]
  constructor
  · intro t
    have m := (theta_slope G).unique (yc G) (x := 2*z*logN G)
      ⟨by nlinarith,by nlinarith [(logN_range G).2],t⟩
    exact mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ h.ne' (m.trans e.symm))
  · rintro rfl
    rw [e,(yc G).2.2]

def threshold (G : Type) [Group G] [Fintype G] := √(orderR G * yCenter G)
lemma threshold_nn (G : Type) [Group G] [Fintype G] : 0 ≤ threshold G := sqrt_nonneg _

end

end Bases
