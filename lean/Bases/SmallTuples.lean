import Bases.LabelledRate

/-!
# Transfer of pair covariances without a mean bound

The order-two estimate transfers absolute covariance bounds to the observed
law even when the total expected number of failures grows without bound.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

theorem joint_envelope (k : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l, ∀ r : Rule,
       Envelope ((T i).D r) (T i).Q k (R*((T i).x*(T i).p)) (3*((T i).n^(k+3))⁻¹) := by
  obtain ⟨c,_,A,hc,_,hA,fits⟩ := e.conditions
  let B := 4 + 16*(A+↑(k+3:ℕ))/c
  have b : 4 ≤ B := le_add_of_nonneg_right (by positivity)
  have u : Null l (fun i => listPrice k B (T i).p (T i).x) := nconst _ e.xp_null
  refine ⟨512*(B*k)^2+1,by positivity,?_⟩
  filter_upwards [fits,e.large.eventually (eventually_ge_atTop 4),
    e.scale_grow.eventually (eventually_ge_atTop 1),
    e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/512))] with i w n v s z r
  let y := T i
  have q : (y.h:ℝ)-B*y.x/16 ≤ -(↑(k+3:ℕ)*y.L) := by
    have o : (16*(A+↑(k+3:ℕ))/c)*(c*y.L) = 16*(A+↑(k+3:ℕ))*y.L := by field_simp
    have h₀ : c*y.L ≤ y.x := w.2.2.2.1
    have h₁ : (y.h:ℝ) ≤ A*y.L := w.2.2.2.2.2.2
    have h₂ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 16*(A+↑(k+3:ℕ))/c)
    unfold B
    linarith [y.x_nn]
  have t := exp_le_exp.mpr q
  rw [exp_neg,exp_nat_mul,y.L_exp] at t
  have p := w.2.1
  have h := (T i).x_nn
  have l := (T i).n_pos
  refine ⟨by positivity,by positivity,?_⟩
  intro K m
  refine (joint_window p s w.2.2.2.2.2.1 n v w.1 m b z r).trans
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (joint_chance ..).1)
      (mul_le_mul_of_nonneg_left t (by norm_num)))
  unfold listPrice
  unfold Play.x at h ⊢
  linarith only [mul_nonneg h p.le]

end Regime

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {i j : ι} {f : Finset ι → ℝ}

lemma covariance_transfer {a b : ℝ} (e : Envelope P Q 2 a b) (i j : ι) :
    |cov P i j - cov Q i j| ≤ 3*(a+b) := by
  have w (K : Finset ι) (t : K.card ≤ 2) :
      |joint P K - joint Q K| ≤ a+b :=
    (e.2.2 K t).trans (add_le_add_right (mul_le_of_le_one_right e.1 (joint_chance ..).2) _)
  have d (i : ι) : |marg P i - marg Q i| ≤ a+b := w {i} (by simp)
  have u := w {i,j} ((card_insert_le ..).trans (by simp))
  have q := mul_le_mul_of_nonneg_right (d i) (marg_chance Q j).1
  have v := mul_le_mul_of_nonneg_right (d j) (marg_chance P i).1
  have h := add_nonneg e.1 e.2.1
  have r := q.trans (mul_le_of_le_one_right h (marg_chance Q j).2)
  have l := v.trans (mul_le_of_le_one_right h (marg_chance P i).2)
  rw [←abs_of_nonneg (marg_chance Q j).1,←abs_mul] at r
  rw [←abs_of_nonneg (marg_chance P i).1,←abs_mul] at l
  unfold cov
  rw [abs_le] at r l u ⊢
  constructor <;> linarith [r.1,r.2,l.1,l.2,u.1,u.2]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma covariance_small {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ i in l, ∀ (r : Rule) (g y : (T i).G),
    |cov ((T i).D r) g y - cov (T i).Q g y| < ε := by
  obtain ⟨R,_,ev⟩ := e.joint_envelope 2
  have w : Null l (fun i => ((T i).n^(2+3))⁻¹) := by
    simpa only [inv_pow,Pi.inv_apply,Pi.pow_apply,zero_pow (by decide : 2+3≠0)]
      using e.large.inv_tendsto_atTop.pow (2+3)
  have v := nconst 3 (nadd (nconst R e.xp_null) (nconst 3 w))
  filter_upwards [ev,v.eventually (gt_mem_nhds h)] with i a u r g y
  exact lt_of_le_of_lt (covariance_transfer (a r) g y) u

end Regime

end

end Bases
