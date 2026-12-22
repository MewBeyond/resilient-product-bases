import Bases.Panel

/-!
# Lower tails after forcing up to four vertices

At most sixteen labels arise entirely inside the forced set. Every other
new product has a sampled partner.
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

def few (r : Rule) (l h : ℕ) (z : Scores G) :=
  flag ((missing h (z r)).card ≤ l)

omit [Group G] in
lemma few_test (r : Rule) (l h : ℕ) : Test (few (G := G) r l h) :=
  Test.flag _

omit [Group G] in
lemma masked_events (r : Rule) (U : Finset G) (h : ℕ) (v : G → ℕ) :
    missing h (diagonalRead U h v r) = missing h v ∩ U := by
  ext i
  by_cases hi : i ∈ U <;> simp [missing,diagonalRead,hi]

lemma small_counts (hp : 0 ≤ p) (r : Rule) (l h : ℕ) (U : Finset G) :
    idealTable U h p (few r l h) ≤ exp (l-3*weightAt U h p/8) := by
  have g (k : ℕ) : flag (k ≤ l) ≤ exp l * (1/2)^k := by
    by_cases x : k ≤ l
    · rw [flag_yes x, one_div_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity),one_mul]
      have z : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      refine (pow_le_pow_left₀ (by norm_num) z k).trans ?_
      rw [← exp_nat_mul,mul_one,exp_le_exp]
      exact_mod_cast x
    · rw [flag_no x]; positivity
  have a := (reference G h p).mono fun S => g (S∩U).card
  rw [Law.mul] at a
  have e : idealTable U h p (few r l h) =
      reference G h p (fun S => flag ((S∩U).card ≤ l)) := by
    simp only [idealTable,reference,Law.map_apply,few,masked_events]
  rw [e]
  refine a.trans ((mul_le_mul_of_nonneg_left (factorial_bound hp h U
    (by norm_num : 0 ≤ (1:ℝ)/2)) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add,weightAt];congr 1;ring

lemma Panel.few (d : Panel U p b h) (st : Stage U A B) (r : Rule) (l : ℕ) :
    cloud p h B (localTest (few r l h) U h A) ≤
      exp (l-3*weightAt U h p/8) + budget U p b h := by
  linarith only [(abs_le.mp (d.compare st (few_test r l h))).2,
    small_counts d.pos.le r l h U]

def crossAt (g : G) (J : Finset G) := J.biUnion (neighbors {g})

omit [Fintype G] in
lemma cross_size (g : G) (J : Finset G) (a : J.card ≤ 4) :
    (crossAt g J).card ≤ 8 := by
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2) fun x _ => ?_).trans ?_)
  · simpa only [card_singleton,mul_one] using neighbor_count {g} x
  · simp only [sum_const,smul_eq_mul]; omega

lemma no_cross (ng : g ∉ inside J) (none : ¬∃ x ∈ crossAt g J, x ∈ S) :
    active (A ∩ reps g) (J ∪ S) = active (A ∩ reps g) S := by
  ext b
  simp only [active,mem_filter,mem_inter]
  refine ⟨fun h => ⟨h.1,?_⟩,fun z => ⟨z.1,z.2.trans subset_union_right⟩⟩
  obtain ⟨x,y,xy,rfl⟩ := reps_iff.mp h.1.2
  have a := mem_union.mp (h.2 (show x ∈ ({x,y} : Finset G) by simp))
  have c := mem_union.mp (h.2 (show y ∈ ({x,y} : Finset G) by simp))
  rcases a with a|a <;> rcases c with c|c
  · exact (ng (xy ▸ inside_prod a c)).elim
  · exact (none ⟨y,mem_biUnion.mpr ⟨x,a,mem_neighbors.mpr (Or.inl (by simp [xy]))⟩,c⟩).elim
  · exact (none ⟨x,mem_biUnion.mpr ⟨y,c,mem_neighbors.mpr (Or.inr (by simp [xy]))⟩,a⟩).elim
  exact insert_subset a (singleton_subset_iff.mpr c)

def crossBill (J : Finset G) (h : ℕ) (A : Edges G) (g : G) (v : G → ℕ) (S : Finset G) :=
  ∑ x ∈ crossAt g J, flag ({x} ⊆ S)*test .matching reps {g} h A v S

lemma cross_positive (J : Finset G) (h : ℕ) (A : Edges G) (g : G) (v : G → ℕ) (S : Finset G) :
    0 ≤ crossBill J h A g v S :=
  sum_nonneg fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)

lemma forced_candidate (t : J.card ≤ 4) (U : Finset G) (r : Rule) (e : Finset G) (l : ℕ)
    (h : ℕ) (A : Edges G) (v : G → ℕ) (S : Finset G) :
    possible r U l h A J v S ≤
      localTest (few r (l+16) h) U h (insert e A) v S + ∑ i ∈ U, crossBill J h A i v S := by
  by_cases a : ∃ g ∈ U, g ∈ below r U h A v S ∧ ∃ x ∈ crossAt g J, x ∈ S
  · obtain ⟨g,gu,y,x,xj,xs⟩ := a
    have u : test .matching reps {g} h A v S = 1 := by
      have c := (below_iff.mp y).2
      have m := lt_of_le_of_lt (Nat.add_le_add_right (lower_rule r A S g) (v g)) c
      simp only [test,short,mem_singleton,forall_eq,Pi.add_apply,flag_yes m]
    apply (flag_le _).trans
    apply le_add_of_nonneg_of_le (flag_nn _)
    refine le_trans ?_ (single_le_sum (f := fun g => crossBill J h A g v S)
      (fun _ _ => cross_positive ..) gu)
    have i := single_le_sum (f := fun x => flag ({x} ⊆ S)*test .matching reps {g} h A v S)
      (fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)) xj
    simpa only [crossBill,flag_yes (singleton_subset_iff.mpr xs),u,mul_one] using i
  refine le_add_of_le_of_nonneg (flag_mono ?_) (sum_nonneg fun _ _ => cross_positive ..)
  intro j
  have i : below r U h (insert e A) v S \ inside J ⊆ below r U h A v (J ∪ S) \ inside J := by
    intro g hg
    obtain ⟨b,c⟩ := mem_sdiff.mp hg
    have y := shrink (subset_insert ..) Subset.rfl le_rfl b
    have p := (below_iff.mp y).1
    refine mem_sdiff.mpr ⟨?_,c⟩
    simpa only [below_iff,costs,no_cross c (fun v => a ⟨g,p,y,v⟩)] using y
  have x := (card_le_card i).trans j
  have m := (card_le_card (inter_subset_right (s₁ := below r U h (insert e A) v S))).trans
    (inside_size J)
  have n := card_sdiff_add_card_inter (below r U h (insert e A) v S) (inside J)
  change (below r U h (insert e A) v S).card ≤ _
  have : J.card^2 ≤ 16 := Nat.pow_le_pow_left t 2
  omega

end Profile
end Bases
