import Bases.CoupledReadout
import Bases.EmptyTest
import Bases.Optimal

/-!
# A relative expansion of the survival error at low intensity

The remainder has small second moment because every pair of defects has
either two small marginals or a small covariance row.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases
namespace Profile

set_option autoImplicit false
set_option maxHeartbeats 650000

open Switch
variable {G : Type} [Group G] [Fintype G]
variable {p : ℝ} {h : ℕ} {A B : Edges G} {S e U K : Finset G}
variable {v : G → ℕ} {i j g : G}

lemma pair_bill (hp : Chance p) (hx : 0 < scale G p) :
    pairs (reference G 1 p) ≤ intensity G 1 p * (44/scale G p + intensity G 1 p) := by
  have a (g : G) : row (reference G 1 p) g ≤ 44 / scale G p * failure 1 p g := by
    have v := mu_half hp g
    have q : 0 < mu p g := by linarith
    have h := row_decay (g := g) hp (a := 0) (by simpa using q.le)
    norm_num at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    apply le_of_mul_le_mul_left _ q
    linarith only [h,mul_le_mul_of_nonneg_right v
      (mul_nonneg q.le (row_nn (reference_assoc G p 1) g))]
  have e := sum_le_sum (s := univ) fun i _ => a i
  simp only [← mul_sum] at e
  apply (pairs_le _).trans
  rw [reference_total hp.1]
  change spanRows (reference G 1 p) univ ≤ 44/scale G p*intensity G 1 p at e
  linarith only [e]

lemma sparse_bound (hp : Chance p) (hx : 0 < scale G p) (U : Finset G) :
    remainder (reference G 1 p) U ^2 ≤
      intensity G 1 p * (44/scale G p + intensity G 1 p)*(exp (3280*intensity G 1 p)-1) := by
  have v := intensity_nn G 1 hp.1
  apply (remainder_bound _ _).trans
  refine mul_le_mul (pair_bill hp hx) (sub_le_sub ?_ le_rfl) ?_ (by positivity)
  · refine (factorial_bound hp.1 1 U (by norm_num : 0 ≤ (81:ℝ))).trans ?_
    rw [show ((81:ℝ)^2-1)/2=3280 by norm_num,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => (valid_failure hp.1 _ _).1)) (by norm_num)
  exact sub_nonneg.mpr (Law.lower _ fun _ => one_le_pow₀ (by norm_num))

lemma sparse_small (hp : Chance p) (hx : 10^32 ≤ scale G p) (hu : intensity G 1 p ≤ 1/10^22)
    (U : Finset G) :
    remainder (reference G 1 p) U ≤ intensity G 1 p / 2^26 := by
  have u := intensity_nn G 1 hp.1
  have v : 0 < scale G p := lt_of_lt_of_le (by norm_num) hx
  have c : 44/scale G p + intensity G 1 p ≤ 2/10^22 := by
    linarith only [hu,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 44)
      (by norm_num : (0:ℝ)<10^32) hx]
  have a : exp (3280*intensity G 1 p)-1 ≤ 6560*intensity G 1 p := by
    linarith only [exp_budget (by positivity : 0 ≤ 3280*intensity G 1 p) (by linarith only [hu])]
  refine le_of_sq_le_sq ((sparse_bound hp v U).trans ?_) (by positivity)
  have e : 0 ≤ exp (3280*intensity G 1 p)-1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left c u) a e (by positivity)).trans
  linarith only [sq_nonneg (intensity G 1 p)]

variable {s : Scheme} {m : ℕ} {a : ℝ}

def smallMean : ℝ := 1/10^24

/-- Conditions eventually satisfied on the shifted benchmarks. -/
structure Scarce (G : Type) [Fintype G] [Group G] (K : Finset G) (p : ℝ) : Prop where
  pos : 0 < p
  sml : p ≤ 1/10000
  order : 4 ≤ orderR G
  large : 10^32 ≤ scale G p
  lower : logN G ≤ scale G p
  price : scale G p*p ≤ 1/10^8
  low : smallMean/2 ≤ weightAt K 1 p
  high : intensity G 1 p ≤ 2*smallMean

namespace Scarce

variable (u : Scarce G K p)
include u

lemma chance : Chance p := ⟨u.pos.le,by linarith [u.sml]⟩

lemma saved : exp (-(scale G p/2)) ≤ p := by
  have a : exp (-(logN G/2))^2 = 1/orderR G := by
    rw [sq,← exp_add,show -(logN G/2) + -(logN G/2) = -logN G by ring,exp_neg,
      logN,exp_log (order_pos G),one_div]
  refine (exp_le_exp.mpr (by linarith only [u.lower] : -(scale G p/2) ≤ -(logN G/2))).trans
    (le_of_sq_le_sq ?_ u.pos.le)
  rw [a,div_le_iff₀ (order_pos G),mul_comm,← scale]
  linarith only [u.large]

lemma excluded (q : Matches G s m p) (r : Rule) (g : G) :
    marg (actual G r s m 1 p) g ≤ 3*p ∧ marg (reference G 1 p) g ≤ p := by
  have v : marg (reference G 1 p) g ≤ p := by
    rw [reference_marg u.pos.le,failure,psi_one]
    exact (exp_le_exp.mpr (by linarith only [mu_half u.chance g])).trans u.saved
  refine ⟨?_,v⟩
  rcases le_total (rt g*p) (64*scale G p) with c|c
  · have t : listPrice ({g} : Finset G).card 64 p (scale G p) ≤ 1/512 := by
      rw [listPrice,card_singleton,Nat.cast_one];linarith only [u.price]
    have a := sample_tuple u.pos (by linarith [u.sml]) (by norm_num : (4:ℝ) ≤ 64)
      u.order (by linarith [u.large]) q (by decide : 1 ≤ 1) (K := {g})
      (fun i hi => (mem_singleton.mp hi).symm ▸ c) t r
    unfold marg at *
    linarith only [(abs_le.mp a).2,v,u.pos,mul_le_mul_of_nonneg_right t
      (joint_chance (reference G 1 p) {g}).1]
  have a := many_roots q u.pos (by linarith [u.sml]) (by decide : 1 ≤ 1)
    (mul_nonneg (by norm_num) (scale_nn ..)) c r
  exact a.trans (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
    (by push_cast;linarith only [u.large])).trans u.saved) (by norm_num))

end Scarce

end Profile
end Bases
