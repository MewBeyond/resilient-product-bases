import Bases.SparseMean

/-!
# The signs of the survival errors

An excess of marginal deficiencies gives a deficit for survival. For the
uniform subset the signs reverse.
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

variable {m : ℕ} {s : Scheme} {r : Rule} {a : ℝ}

def direction : Scheme → ℝ
  | .uniform => -1
  | _ => 1

lemma direction_unit (s : Scheme) : |direction s| = 1 := by
  cases s <;> simp [direction]

omit [Group G] in
lemma trim_empty {P : Law (Finset G)} {q : ℝ} (z : Kᶜ.card ≤ 2) (h : 0 ≤ q)
    (u : ∀ g, marg P g ≤ q) :
    |survive P - P (fun S => flag (S ∩ K = ∅))| ≤ 2*q := by
  have e := review_outside P K (Test.flag (fun S => S = ∅))
  refine e.trans ((sum_le_card_nsmul Kᶜ _ q (fun i _ => u i)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) h

lemma Scarce.displacement (u : Scarce G K p) (q : Matches G s m p) (core : CoreLabels K a)
    (r : Rule) :
    let P := actual G r s m 1 p
    let Q := reference G 1 p
    |survive P-survive Q + imbalance P Q K| ≤
      8*p + (scale G p*p/1024)*(2*smallMean) := by
  intro P Q
  have x := scale_nn G p
  have y := u.pos.le
  have t := sample_truncation u.pos (by linarith [u.sml]) (le_refl 4) u.order
    (by linarith [u.large]) q (by decide : 1 ≤ 1) (K := K) (fun i v => by
      rw [core.free i v,zero_mul];positivity) r
  have b : totalPrice 4 p (scale G p) ≤ 1/2 := by unfold totalPrice;linarith only [u.price]
  have z := empty_remainder t Subset.rfl b
  rw [thinning_empty] at z
  have e : remainder Q K ≤ 2*smallMean/2^26 := by
    have v : 2*smallMean ≤ 1/10^22 := by norm_num [smallMean]
    exact (sparse_small u.chance u.large (u.high.trans v) K).trans
      (div_le_div_of_nonneg_right u.high (by positivity))
  have a := trim_empty (P := P) core.tiny (by positivity : 0 ≤ 3*p)
    (fun g => (u.excluded q r g).1)
  have d := trim_empty (P := Q) core.tiny y (fun g => (u.excluded q r g).2)
  have j := z.trans (mul_le_mul_of_nonneg_left e t.1)
  change |P _ - Q _ + imbalance P Q K| ≤ _ at j
  unfold totalPrice at j
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp d).1,
      (abs_le.mp d).2,(abs_le.mp j).1,(abs_le.mp j).2]

def Gain (K : Finset G) (s : Scheme) (m : ℕ) (p : ℝ) :=
  ∀ g ∈ K, ∀ r : Rule, (scale G p*p/64)*failure 1 p g ≤
    direction s * (marg (actual G r s m 1 p) g - marg (reference G 1 p) g)

theorem Scarce.bias (u : Scarce G K p) (q : Matches G s m p) (core : CoreLabels K a)
    (gain : Gain K s m p) (r : Rule) :
    smallMean/256*(scale G p*p) ≤ direction s *
      (survive (reference G 1 p)-survive (actual G r s m 1 p)) := by
  have y := u.displacement q core r
  have h := le_abs_self (direction s * (survive (actual G r s m 1 p) -
    survive (reference G 1 p)+imbalance (actual G r s m 1 p) (reference G 1 p) K))
  rw [abs_mul,direction_unit,one_mul] at h
  have g := sum_le_sum (s := K) fun i hi => gain i hi r
  rw [← mul_sum,← mul_sum] at g
  have t := mul_le_mul_of_nonneg_left u.low (mul_nonneg (scale_nn G p) u.pos.le)
  have z := mul_le_mul_of_nonneg_right u.large u.pos.le
  have j := h.trans y
  unfold imbalance smallMean at j
  unfold weightAt smallMean at t
  unfold smallMean
  linarith only [j,t,z,g,u.pos]

end Profile
end Bases
