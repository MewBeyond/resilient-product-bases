import Bases.Elementary
import Bases.Neighbors

/-!
# Averaging the insertion cost in a word

Average before estimating the second-order term. Both the mean degree and its
second moment enter the signed correction for sampling with replacement.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

variable (d : SplitGraph g)
include d

lemma mean_first (j : ℕ) :
    fair G (fun x => iid G j (mark (forbid g x) (freeAt g))) =
      3/2*unitP G*voidP g j - fair G (fun x => localP g x*visits g j x) := by
  simp only [mean_mark,d.append]
  rw [Law.swap',←d.mean,←times,←Law.sub]
  apply (fair G).congr
  intro v
  rw [times,←mul_sub]
  apply congrArg (· * (voidP g j - visits g j v))
  exact (fair G).congr fun w => congrArg flag (propext forbid_symm)

lemma mean_penalty (j : ℕ) (s : ((j:ℝ)+1)*unitP G ≤ 1/10000) :
    99/100*((j:ℝ)+1)*(5/2*unitP G^2)*voidP g (j+1) ≤
      fair G (fun x => localP g x*visits g (j+1) x) := by
  rw [←d.square,←Law.mul,←times]
  apply (fair G).mono
  intro x
  have b := mul_le_mul_of_nonneg_left (visit_lower d j s x) (local_nn g x)
  have n : 0 ≤ 99/100*((j:ℝ)+1)*localP g x^2 := by positivity
  linarith only [b,mul_le_mul_of_nonneg_left (void_down g j) n]

lemma mean_refined (j : ℕ) (s : ((j:ℝ)+1)*unitP G ≤ 1/10000) :
    fair G (visits g (j+2)) ≤ ((j:ℝ)+2)*(3/2*unitP G)*voidP g (j+1) -
      37/10*((j:ℝ)+2)*(j+1)*unitP G^2*voidP g (j+1) := by
  have a := (fair G).mono (refined_cap d j (by linarith [tiny_pos G]))
  rw [Law.sub, Law.mul, times, Law.mul, d.square, mean_first d] at a
  linarith only [a,mul_le_mul_of_nonneg_left (mean_penalty d j s) (by positivity : 0 ≤ (j:ℝ)+2)]

end Draws

end

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

variable (d : SplitGraph g)
include d

lemma mean_growth (j : ℕ) (s : ((j:ℝ)+1)*unitP G ≤ 1/10000) :
    voidP g (j+1) ≤ (1+101/100*((j:ℝ)+1)*(3/2*unitP G))*voidP g (j+2) := by
  have n := tiny_pos G
  have b : voidP g j ≤ 101/100 * voidP g (j+2) := by
    linarith [d.ratio j (by linarith),d.ratio (j+1) (by simpa using s),void_nn g (j+2)]
  have v : 0 ≤ ((j:ℝ)+1)*(3/2*unitP G) := by positivity
  linarith only [mul_le_mul_of_nonneg_left b v,d.mean_cap j,d.recursion (j+1)]

lemma final_cap (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) :
    fair G (visits g j) ≤
      (3/2*j*unitP G - 11/8*j*((j:ℝ)-1)*unitP G^2)*voidP g j := by
  have empty : visits g 0 = fun _ => 0 := funext fun _ => hit_zero ..
  match j with
  | 0 =>
    simp [empty, Law.const]
  | 1 =>
    have y : voidP g 1 = voidP g 0 := by simp [d.recursion 0,empty,Law.const]
    rw [y]
    have c := d.mean_cap 0
    norm_num at c ⊢
    linarith
  | j+2 =>
    have n := tiny_pos G
    rw [Nat.cast_add,Nat.cast_ofNat] at s ⊢
    have u : ((j:ℝ)+1)*unitP G ≤ 1/10000 := by linarith
    have v : 0 ≤ ((j:ℝ)+2)*(3/2*unitP G) := by positivity
    have w : 0 ≤ ((j:ℝ)+2)*(j+1)*unitP G^2 := by positivity
    linarith only [mean_refined d j u,mul_le_mul_of_nonneg_left (mean_growth d j u) v,
      mul_le_mul_of_nonneg_left (void_down g (j+1)) w,mul_nonneg w (void_nn g (j+2))]

end Draws

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

namespace Draws

lemma exp_neg_quadratic (h : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  have e := Real.sum_le_exp_of_nonneg h 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have f : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (1-x)]
  have t : 1+x+x^2/2 ≤ exp x := by linarith
  linarith only [show 0 ≤ x^4 by positivity,mul_le_mul_of_nonneg_right t f]

def avoidExp (j z : ℝ) := -3/4*j^2*z + j^3*z^2/64

lemma exponent_step (h : 0 ≤ x) (w : 0 ≤ z) (b : z ≤ 1/4)
    (s : x*z ≤ 1/10000) :
    exp (avoidExp (x+1) z - avoidExp x z) ≤ 1 - (3/2*x*z - 11/8*x*(x-1)*z^2) := by
  let u := avoidExp x z - avoidExp (x+1) z
  have r : x^2*z^2 ≤ x*z/10000 := by linarith [mul_le_mul_of_nonneg_left s (mul_nonneg h w)]
  have t : x*z^2 ≤ z/10000 := by linarith [mul_le_mul_of_nonneg_right s w]
  have l : z^2 ≤ z/4 := by nlinarith
  have a : 0 ≤ u := by unfold u avoidExp; linarith [mul_nonneg h w]
  have j : u ≤ (3/2*x+3/4)*z := by
    unfold u avoidExp
    linarith [mul_nonneg h (sq_nonneg z),sq_nonneg z,mul_nonneg (sq_nonneg x) (sq_nonneg z)]
  rw [←neg_sub]
  refine (exp_neg_quadratic a).trans ?_
  have c := pow_le_pow_left₀ a j 2
  unfold u avoidExp at *
  linarith only [c,l,t,w,mul_nonneg (sq_nonneg x) (sq_nonneg z)]

end Draws

end

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

variable (d : SplitGraph g)
include d

lemma avoid_lower (b : unitP G ≤ 1/4) (m : ℕ) (s : (m:ℝ)*unitP G ≤ 1/10000) :
    exp (avoidExp m (unitP G)) ≤ voidP g m := by
  induction m with
  | zero =>
    rw [voidP,iid_zero]
    change _ ≤ freeAt g ∅
    simp [freeAt,represented,avoidExp]
  | succ j ih =>
    have n := tiny_pos G
    rw [Nat.cast_succ] at s ⊢
    have u : (j:ℝ)*unitP G ≤ 1/10000 := by linarith
    have v := exponent_step (Nat.cast_nonneg j) n.le b u
    have r := mul_le_mul v (ih u) (exp_pos _).le ((exp_pos _).le.trans v)
    rw [←exp_add,sub_add_cancel] at r
    linarith only [r,final_cap d j u,d.recursion j]

theorem word_marginal_gap (hp : 0 < p) (hs : p ≤ 1/10000)
    (s : (m:ℝ) = orderR G*p) (t : 32 ≤ scale G p)
    (a : rate g = 3/4) (r : Rule) :
    scale G p*p/64 * failure 1 p g ≤ marg (actual G r .repeatDraw m 1 p) g -
      marg (reference G 1 p) g := by
  have n := order_pos G
  have w : (m:ℝ)*unitP G = p := by rw [s,unitP]; field_simp
  have z : 4 ≤ orderR G := by
    rw [scale] at t
    nlinarith [mul_le_mul_of_nonneg_left (show p^2 ≤ 1 by nlinarith) n.le]
  have e := avoid_lower d (by unfold unitP; rw [inv_le_iff_one_le_mul₀ n]; linarith)
    m (w.trans_le hs)
  have h : avoidExp m (unitP G) = -(3/4*scale G p) + scale G p*p/64 := by
    unfold avoidExp unitP scale
    rw [s]
    field_simp
  rw [h,exp_add] at e
  rw [actual,void_identity,reference_marg hp.le,failure,psi_one,mu,a,rootless d.free]
  simp only [zero_mul,add_zero,sample]
  have u := mul_le_mul_of_nonneg_left (add_one_le_exp (scale G p*p/64))
    (exp_pos (-(3/4*scale G p))).le
  unfold voidP at e
  linarith only [e,u]

end Draws

end

end Bases
