import Bases.Classes
import Bases.Scales
import Bases.Transfer

/-!
# Games, uniformity and scaling

A play packages the varying group and its parameters. All sampling conditions
and both scale bounds are eventual, permitting arbitrary initial values.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

structure Play where
  G : Type
  [group : Group G]
  [finite : Fintype G]
  p : ℝ
  h : ℕ
  s : Scheme
  m : ℕ

attribute [instance] Play.group Play.finite

namespace Play

variable (t : Play)

def n := orderR t.G
def L := logN t.G
def x := scale t.G t.p
def lam := intensity t.G t.h t.p
def Q := reference t.G t.h t.p
def D (r : Rule) := actual t.G r t.s t.m t.h t.p
def O (r : Rule) := observed t.G r t.h t.p
def B := bits univ (failure t.h t.p : t.G → ℝ)
def d := (t.L^2)⁻¹
def low := lo t.p t.d
def high := hi t.p t.d
def u (k : ℕ) := 4 * (t.h + ((k:ℝ)+4)*t.L)
def relative (p : ℝ) (k : ℕ) := slack k p (t.u k)
def residue (k : ℕ) := exp (t.h - t.u k/4)
def classValue := ∏ K ∈ classes t.G, coupled t.G t.h t.p (safe K t.h)
def top := Finset.univ.sup' (univ_nonempty (α := t.G)) (failure t.h t.p)

def Fits (c C A : ℝ) := Matches t.G t.s t.m t.p ∧ 0 < t.p ∧ t.p < 1 ∧
  c*t.L ≤ t.x ∧ t.x ≤ C*t.L ∧ 1 ≤ t.h ∧ (t.h:ℝ) ≤ A*t.L

lemma n_pos : 0 < t.n := order_pos _
lemma n_one : 1 ≤ t.n := order_one _
lemma L_nn : 0 ≤ t.L := log_nonneg t.n_one
lemma L_exp : exp t.L = t.n := exp_log t.n_pos
lemma u_nn (k : ℕ) : 0 ≤ t.u k := by have := t.L_nn; unfold u; positivity
lemma x_nn : 0 ≤ t.x := scale_nn ..
lemma surv_Q : survive t.Q = t.classValue := conjugacy_product ..

end Play

variable {ι : Type*} {l : Filter ι} {T : ι → Play}

structure Regime (l : Filter ι) (T : ι → Play) : Prop where
  large : Tendsto (fun i => (T i).n) l atTop
  conditions : ∃ c C A : ℝ, 0 < c ∧ c < C ∧ 0 < A ∧ ∀ᶠ i in l, (T i).Fits c C A

def LightAt (l : Filter ι) (T : ι → Play) (j : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ g : (T i).G, (j:ℝ) ≤ cl g → failure (T i).h (T i).p g < ε

def BoundedMean (l : Filter ι) (T : ι → Play) := Limited l fun i => (T i).lam

def GrowingMean (l : Filter ι) (T : ι → Play) := Tendsto (fun i => (T i).lam) l atTop

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma weaken {l' : Filter ι} (h : l' ≤ l) : Regime l' T := by
  obtain ⟨c,C,A,hc,hC,hA,t⟩ := e.conditions
  exact ⟨e.large.mono_left h,c,C,A,hc,hC,hA,t.filter_mono h⟩

lemma log_grow : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp e.large

lemma scale_grow : Tendsto (fun i => (T i).x) l atTop := by
  obtain ⟨c,C,A,hc,_,_,t⟩ := e.conditions
  exact tendsto_atTop_mono' l (t.mono fun _ h => h.2.2.2.1) (e.log_grow.const_mul_atTop hc)

lemma prob : ∀ᶠ i in l, Chance (T i).p := by
  obtain ⟨_,_,_,_,_,_,t⟩ := e.conditions
  exact t.mono fun _ h => ⟨h.2.1.le,h.2.2.1.le⟩

lemma allowance : ∀ᶠ i in l, 1 ≤ (T i).h := by
  obtain ⟨_,_,_,_,_,_,t⟩ := e.conditions
  exact t.mono fun _ h => h.2.2.2.2.2.1

lemma selection : ∀ᶠ i in l, Matches (T i).G (T i).s (T i).m (T i).p := by
  obtain ⟨_,_,_,_,_,_,t⟩ := e.conditions
  exact t.mono fun _ h => h.1

lemma small_log (k : ℕ) : Null l (fun i => (T i).p * (T i).L^k) := by
  obtain ⟨c,C,A,_,_,_,t⟩ := e.conditions
  apply nsquare
  refine nbound (nconst C (log_power_div e.large (1+k*2))) ?_
  filter_upwards [t] with i hi
  set y := T i
  refine ⟨sq_nonneg _,?_⟩
  have h : y.n * y.p^2 ≤ C*y.L := hi.2.2.2.2.1
  change (y.p*y.L^k)^2 ≤ C*(y.L^(1+k*2)/y.n)
  rw [pow_add,pow_one,pow_mul,← mul_div_assoc,le_div_iff₀ y.n_pos]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (y.L^k))]

lemma prob_null : Null l (fun i => (T i).p) := by simpa using e.small_log 0

lemma budget_limit (k : ℕ) : Null l (fun i => (T i).p*(T i).u k) := by
  obtain ⟨c,C,A,_,_,_,t⟩ := e.conditions
  have lim : Null l (fun i => (T i).p*(T i).L) := by simpa using e.small_log 1
  refine nbound (nconst (4*(A+(k+4:ℝ))) lim) ?_
  filter_upwards [t] with i hi
  refine ⟨mul_nonneg hi.2.1.le ((T i).u_nn k),?_⟩
  unfold Play.u
  linarith [mul_le_mul_of_nonneg_left hi.2.2.2.2.2.2 hi.2.1.le]

lemma d_null : Null l (fun i => (T i).d) :=
  by
    have t := tendsto_inv_atTop_zero.comp e.log_grow
    simpa only [Function.comp_def,Play.d,inv_pow,zero_pow (by decide : (2:ℕ) ≠ 0)] using t.pow 2

lemma has_bracket : ∀ᶠ i in l, Bracket (T i).p (T i).d := by
  obtain ⟨_,_,_,_,_,_,t⟩ := e.conditions
  filter_upwards [t,eventually_pos e.log_grow,
    e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    e.d_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with i hi hl hs hd
  exact ⟨hi.2.1,hs,by unfold Play.d; positivity,hd⟩

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma risk_limit : Null l (fun i => risk (T i).G (T i).p (T i).d) := by
  refine nbound (nadd (nconst 2 (e.small_log 4)) (e.small_log 2)) ?_
  filter_upwards [e.has_bracket,e.scale_grow.eventually (eventually_ge_atTop 1)] with i h h1
  set y := T i
  have t : 1 ≤ y.n*y.p^2 := h1
  have a := y.n_pos
  have b := h.pos
  have c := h.rad
  refine ⟨by unfold risk orderR;positivity,?_⟩
  change 2/(y.d^2*(y.n*y.p)) + y.p/y.d ≤ _
  have g : y.p/y.d = y.p*y.L^2 := by simp [Play.d]
  rw [g]
  apply add_le_add_right
  have v : 1/(y.n*y.p) ≤ y.p := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have w : 2/(y.d^2*(y.n*y.p)) = 2*(1/(y.n*y.p)*y.L^4) := by
    rw [Play.d,inv_pow,div_mul_eq_div_div,div_inv_eq_mul]
    ring
  rw [w]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (by positivity)) (by norm_num)

lemma radius_budget (k : ℕ) : Null l (fun i => (T i).d*(T i).u k) := by
  obtain ⟨c,C,A,_,_,_,t⟩ := e.conditions
  refine nbound (nconst (4*(A+((k:ℝ)+4))) (tendsto_inv_atTop_zero.comp e.log_grow)) ?_
  filter_upwards [t,eventually_pos e.log_grow] with i hi hl
  refine ⟨mul_nonneg (by unfold Play.d;positivity) ((T i).u_nn _),?_⟩
  unfold Play.d Play.u
  dsimp
  field_simp
  linarith [hi.2.2.2.2.2.2]

lemma multiplier (k : ℕ) : Tendsto (fun i => exp (32*(T i).d*(T i).u k)) l (𝓝 1) := by
  simpa only [mul_assoc,exp_zero] using (nconst 32 (e.radius_budget k)).rexp

lemma residue_limit (k : ℕ) : Null l (fun i => (T i).n^2*(T i).residue k) := by
  refine nbound (tendsto_inv_atTop_zero.comp e.large) ?_
  filter_upwards with i
  set t := T i
  refine ⟨mul_nonneg (sq_nonneg _) (exp_pos _).le,?_⟩
  unfold Play.residue Play.u
  change _ ≤ t.n⁻¹
  rw [← t.L_exp,← exp_neg,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith [t.L_nn,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) t.L_nn]

lemma residue_one (k : ℕ) : Null l (fun i => (T i).n*(T i).residue k) := by
  refine nbound (e.residue_limit k) (.of_forall fun i => ?_)
  have := (T i).n_one
  have a : 0 < (T i).residue k := exp_pos _
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by nlinarith) a.le⟩

lemma residue_zero (k : ℕ) : Null l (fun i => (T i).residue k) := by
  refine nbound (e.residue_one k) (.of_forall fun i => ?_)
  have a : 0 < (T i).residue k := exp_pos _
  exact ⟨a.le,le_mul_of_one_le_left a.le (T i).n_one⟩

end Regime

end

end Bases
