import Bases.SmallCounts

/-!
# Damping contact costs by the overflow probability

Charge a simultaneous packing failure and a small count of failures of
the requested rule under the same remaining law.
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

variable {r : Rule} {l : ℕ} {b : ℝ} {J : Finset G}

def restraint (U : Finset G) (l h : ℕ) (p b : ℝ) :=
  exp ((l:ℝ)+16-3*weightAt U h p/8) + budget U p b h + 32*p*weightAt U h p

namespace Panel

variable (d : Panel U p b h) (st : Stage U (insert e A) B) (ea : e ∉ A)
include d

lemma restraint_nn (l : ℕ) : 0 ≤ restraint U l h p b := by
  have m : 0 ≤ weightAt U h p := sum_nonneg fun _ _ => (valid_failure d.pos.le _ _).1
  have c := d.toWindow.positive
  have w := d.pos
  unfold restraint budget
  positivity

include st ea

lemma cross (t : J.card ≤ 4) (y : g ∈ U) :
    cloud p h B (crossBill J h A g) ≤ 32*p*failure h p g := by
  have a : cloud p h B (test .matching reps {g} h A) ≤ 4*failure h p g := by
    rw [← reference_marg d.pos.le, marg]
    exact d.pair st ea (by simp) (singleton_subset_iff.mpr y)
  unfold crossBill
  rw [cloud_sum _ _ _ _ (fun x v S => flag ({x} ⊆ S)*test .matching reps {g} h A v S)]
  refine (sum_le_sum (g := fun _ => p*(4*failure h p g)) fun x _ => ?_).trans ?_
  · rw [cloud_force d.toWindow.hp _ _ {x} (test .matching reps {g} h A),card_singleton,pow_one]
    exact mul_le_mul_of_nonneg_left ((cloud_mono fun _ _ =>
      test_anti _ _ _ _ _ _ subset_union_right).trans a) d.pos.le
  rw [sum_const,nsmul_eq_mul]
  have c : ((crossAt g J).card : ℝ) ≤ 8 := by exact_mod_cast cross_size g J t
  have v := (valid_failure d.pos.le h g).1
  have q := d.pos
  linarith only [mul_le_mul_of_nonneg_right c (mul_nonneg q.le v)]

lemma forced (r : Rule) (l : ℕ) (t : J.card ≤ 4) :
    cloud p h B (possible r U l h A J) ≤ restraint U l h p b := by
  have y := cloud_mono (p := p) (h := h) (B := B) (forced_candidate t U r e l h A)
  rw [cloud_add, cloud_sum _ _ _ _ (crossBill J h A)] at y
  have q := d.few st r (l+16)
  push_cast at q
  refine y.trans (add_le_add q ?_)
  rw [weightAt,mul_sum]
  exact sum_le_sum fun _ a => d.cross st ea t a

lemma charged (r : Rule) (l : ℕ) (t : J.card ≤ 4)
    (n : K.card ≤ 2) (k : K ⊆ U) :
    cloud p h B (fun v S => test .matching reps K h A v S * possible r U l h A J v S) ≤
      4*joint (reference G h p) K * restraint U l h p b := by
  refine (cloud_opposed d.toWindow.hp A B K .matching
    (fun _ _ _ _ a d => possible_mono Subset.rfl a d)).trans ?_
  exact mul_le_mul (d.pair st ea n k) (d.forced st ea r l t)
    (Law.lower _ fun _ => Law.lower _ fun _ => flag_nn _)
    (mul_nonneg (by norm_num) (joint_chance ..).1)

end Panel

end Profile
end Bases
