import Bases.MarkedContacts

/-!
# A localized replacement estimate

The cost for a label pair is the usual tariff times an additional lower-tail probability.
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

namespace Panel

variable (d : Panel U p b h) (st : Stage U (insert e A) B) (ea : e ∉ A)
include d st ea

lemma contact (r : Rule) (l : ℕ) (t : J.card ≤ 2)
    (n : K.card ≤ 2) (k : K ⊆ U) :
    cloud p h B (fun v S => flag (J \ e ⊆ S) * (test .matching reps K h A v S *
        possible r U l h A e v S)) ≤
      p^(J\e).card * (4*joint (reference G h p) K * restraint U l h p b) := by
  have m : (e ∪ J).card ≤ 4 := (card_union_le ..).trans
    (Nat.add_le_add (pool_shape (st.within (mem_insert_self ..))).2 t)
  rw [cloud_force d.toWindow.hp _ _ (J\e) (fun v S =>
    test .matching reps K h A v S * possible r U l h A e v S)]
  refine mul_le_mul_of_nonneg_left ((cloud_mono ?_).trans (d.charged st ea r l m n k))
    (pow_nonneg d.pos.le _)
  intro v S
  refine mul_le_mul (test_anti _ _ _ _ _ _ subset_union_right) (force_more subset_union_left ?_)
    (flag_nn _) (flag_nn _)
  rw [← union_assoc,union_sdiff_self_eq_union]

lemma cost (r : Rule) (l : ℕ) (n : K.card ≤ 2) (k : K ⊆ U) :
    cloud p h B (fun v S => costAt p h A v e K S * possible r U l h A e v S) ≤
      tariff p e K * (4*joint (reference G h p) K * restraint U l h p b) := by
  by_cases a : e ∈ pool K
  · let u := 4*joint (reference G h p) K * restraint U l h p b
    let M := near ((pool K).erase e) e
    let Y (v : G → ℕ) (S : Finset G) :=
      test .matching reps K h A v S * possible r U l h A e v S
    have x : cloud p h B Y ≤ u := d.charged st ea r l
      ((pool_shape a).2.trans (by decide)) n k
    have y : cloud p h B (fun v S => (∑ f ∈ M, flag (f \ e ⊆ S)) * Y v S) ≤
        (∑ f ∈ M, p^(f\e).card)*u := by
      simp only [sum_mul,cloud_sum]
      refine sum_le_sum fun f hf => d.contact st ea r l ?_ n k
      exact (pool_shape (mem_erase.mp (mem_filter.mp hf).1).2).2
    have z (f : Finset G) : p^(e∪f).card = p^e.card*p^(f \ e).card := by
      rw [← pow_add,← card_union_of_disjoint (show Disjoint e (f \ e) from
        disjoint_left.mpr fun i hi hf => (mem_sdiff.mp hf).2 hi),union_sdiff_self_eq_union]
    simp only [costAt,tariff,if_pos a,bill,z,← mul_sum,add_mul,mul_assoc,cloud_add,cloud_mul]
    rw [← mul_assoc 4]
    exact add_le_add (mul_le_mul_of_nonneg_left x (sq_nonneg _))
      (mul_le_mul_of_nonneg_left y (pow_nonneg d.pos.le _))
  · simp only [costAt,tariff,if_neg a,zero_mul,cloud_const,le_refl]

end Panel

def localRate (U : Finset G) (l h : ℕ) (p b : ℝ) (e : Finset G) :=
  3 * ∑ i ∈ U, ∑ j ∈ U,
    tariff p e {i,j} * (4*joint (reference G h p) {i,j}*restraint U l h p b)

theorem Panel.one_step (d : Panel U p b h) (st : Stage U (insert e A) B) (ea : e ∉ A)
    {f : Option (Scores G) → ℝ} (hf : Test f) (r : Rule) (l : ℕ) :
    let F := ask r l h f
    |cloud p h B (localTest F U h (insert e A)) -
      cloud p h (insert e B) (localTest F U h A)| ≤ localRate U l h p b e := by
  intro F
  have t := (pool_shape (st.within (mem_insert_self ..))).1
  let C (v : G → ℕ) (S : Finset G) := 3 * ∑ i ∈ U, ∑ j ∈ U,
    costAt p h A v e {i,j} S * possible r U l h A e v S
  have s (v : G → ℕ) :
      |draw G p (localTest F U h (insert e A) v) -
        step p h reps e (fun y => draw G p (localTest F U h A (y+v)))| ≤ draw G p (C v) := by
    rw [insert_test d.toWindow.hp, Law.swap]
    exact (draw G p).bound (active_change d.pos.le d.cutoff t ea hf r U l v)
  rw [cloud_step p h (disjoint_insert_left.mp st.separate).1]
  apply ((Switch.model reps h p B).bound s).trans
  change cloud p h B C ≤ _
  simp only [C,cloud_mul,cloud_sum,localRate]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    d.cost st ea r l ((card_insert_le ..).trans (by simp))
      (insert_subset hi (singleton_subset_iff.mpr hj))) (by norm_num)

lemma Panel.walk (d : Panel U p b h) (st : Stage U A B)
    {f : Option (Scores G) → ℝ} (hf : Test f) (r : Rule) (l : ℕ) :
    let F := ask r l h f
    |cloud p h B (localTest F U h A) - idealTable U h p F| ≤
      ∑ e ∈ A, localRate U l h p b e := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    intro F
    have u : cloud p h B (localTest F U h ∅) = idealTable U h p F := by
      rw [← st.aggregate]
      apply Law.congr
      intro v
      have e : readout U h ∅ v = fun _ => diagonalRead U h v := by
        funext S a i
        simp [readout,diagonalRead,costs,active]
      unfold localTest
      simp [e,compareAt,Switch.model]
    rw [u,sub_self,abs_zero,sum_empty]
  | @insert e A ea ih =>
    intro F
    rw [sum_insert ea]
    exact (abs_sub_le _ _ _).trans (add_le_add (d.one_step st ea hf r l)
      (ih (st.rotate ea)))

lemma Panel.sum_rates (d : Panel U p b h) (l : ℕ) :
    ∑ e ∈ pool U, localRate U l h p b e ≤ budget U p b h * restraint U l h p b := by
  simp only [localRate,← mul_sum]
  rw [sum_comm]
  refine le_trans (b := 408*fee G b p*second (reference G h p) U * restraint U l h p b) ?_ ?_
  · simp only [second, mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    have k := tariff_total d.toWindow.hp (mul_nonneg (sq_nonneg _) (scale_nn ..)) (K := {i,j})
      ((card_insert_le ..).trans (by simp)) (fun z hz =>
        d.mean z ((insert_subset hi (singleton_subset_iff.mpr hj)) hz)) (pool U)
    rw [← mul_sum,← sum_mul]
    unfold fee
    linarith only [mul_le_mul_of_nonneg_right k
      (mul_nonneg (joint_chance (reference G h p) {i,j}).1 (d.restraint_nn l))]
  apply mul_le_mul_of_nonneg_right _ (d.restraint_nn l)
  have v := d.toWindow.positive
  have w : 0 ≤ weightAt U h p := sum_nonneg fun _ _ => (valid_failure d.pos.le _ _).1
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left (budget_sq d.toWindow.hp h U) v,
    mul_nonneg v w,mul_nonneg v (sq_nonneg (weightAt U h p))]

theorem Panel.localized (d : Panel U p b h) {f : Option (Scores G) → ℝ}
    (hf : Test f) (r : Rule) (l : ℕ) :
    let F := ask r l h f
    |draw G p (value U h F) - idealTable U h p F| ≤
      budget U p b h * restraint U l h p b := by
  intro F
  have t : Stage U (pool U) ∅ := ⟨union_empty _,disjoint_empty_right _⟩
  apply le_trans _ (d.sum_rates l)
  have s := d.walk t hf r l
  have x : cloud p h ∅ (localTest F U h (pool U)) = draw G p (value U h F) := by
    unfold localTest value
    simp [cloud,Switch.model,read_pool]
  rw [← x]
  exact s

end Profile
end Bases
