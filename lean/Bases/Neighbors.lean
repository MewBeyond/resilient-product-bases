import Bases.Visits

/-!
# Single and double visits to a neighborhood

Two marked vertices in the same neighborhood cannot represent the target
together. A union bound controls their interaction with the unmarked positions.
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

lemma visit_cap (g x : G) (j : ℕ) :
    visits g (j+1) x ≤ ((j:ℝ)+1) * localP g x * voidP g j := by
  rw [mul_assoc]
  exact (hit_upper j _ (free_nonneg g)).trans
    (mul_le_mul_of_nonneg_left (mark_one (free_anti g) _ _) (by positivity))

lemma SplitGraph.mean_cap (d : SplitGraph g) (j : ℕ) :
    fair G (visits g (j+1)) ≤ ((j:ℝ)+1)*(3/2*unitP G)*voidP g j := by
  have e := (fair G).mono (fun x => visit_cap g x j)
  rw [times,Law.mul,d.mean] at e
  exact e

lemma SplitGraph.crude (d : SplitGraph g) (j : ℕ)
    (s : (j:ℝ)*unitP G ≤ 1/10000) : ∀ x, visits g j x ≤ 1/2000*voidP g j := by
  induction j with
  | zero =>
    intro x
    simp only [visits,hit_zero]
    exact mul_nonneg (by norm_num) (void_nn ..)
  | succ j ih =>
    have e := tiny_pos G
    rw [Nat.cast_succ] at s
    specialize ih (by linarith)
    have a := (fair G).mono ih
    rw [Law.const] at a
    intro x
    rw [d.recursion j]
    refine (visit_cap g x j).trans ?_
    have u : ((j:ℝ)+1) * localP g x ≤ 2/10000 := by
      linarith [mul_le_mul_of_nonneg_left (d.degree x) (by positivity : (0:ℝ) ≤ j+1)]
    linarith [void_nn g j,mul_le_mul_of_nonneg_right u (void_nn g j)]

lemma SplitGraph.ratio (d : SplitGraph g) (j : ℕ)
    (s : (j:ℝ)*unitP G ≤ 1/10000) : voidP g j ≤ 1001/1000 * voidP g (j+1) := by
  have a := (fair G).mono (d.crude j s)
  rw [Law.const] at a
  rw [d.recursion]
  linarith [void_nn g j]

end Draws

end

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

variable (d : SplitGraph g)
include d

lemma single_cost (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) (x : G) :
    localP g x * (999/1000*voidP g j) ≤ iid G j (mark (forbid g x) (freeAt g)) := by
  rw [mean_mark,localP,portion,←times]
  apply (fair G).mono
  intro y
  rw [d.append]
  exact mul_le_mul_of_nonneg_left (by linarith [d.crude j s y,void_nn g j]) (flag_nn _)

lemma visit_lower (j : ℕ) (s : ((j:ℝ)+1)*unitP G ≤ 1/10000) (x : G) :
    99/100*((j:ℝ)+1)*localP g x*voidP g j ≤ visits g (j+1) x := by
  have a := tiny_pos G
  have b := local_nn g x
  have t : (j:ℝ)*unitP G ≤ 1/10000 := by linarith
  have u := single_cost d j t x
  cases j with
  | zero =>
    rw [visits,hit_add,hit_zero,hit_zero, zero_add,sub_zero,Nat.cast_zero]
    linarith [mul_nonneg b (void_nn g 0)]
  | succ j =>
    rw [Nat.cast_succ] at t ⊢
    have m := mark_two (free_anti g) (forbid g x) j
    change _ ≤ localP g x ^ 2 * voidP g j at m
    have v := d.ratio j (by linarith)
    have r : ((j:ℝ)+1)*localP g x ≤ 2/10000 := by
      linarith [mul_le_mul_of_nonneg_left (d.degree x) (by positivity : (0:ℝ) ≤ j+1)]
    have w : ((j:ℝ)+1)*iid G j (mark (forbid g x) (mark (forbid g x) (freeAt g))) ≤
        1/1000*localP g x*voidP g (j+1) := by
      linarith only [mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ j+1),
        mul_le_mul_of_nonneg_right r (mul_nonneg b (void_nn g j)),
        mul_le_mul_of_nonneg_left v b,mul_nonneg b (void_nn g (j+1))]
    refine le_trans ?_ (hit_lower j (forbid g x) (free_nonneg g))
    have f : (0:ℝ) ≤ ↑j+2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left u f,mul_le_mul_of_nonneg_left w f,
      mul_nonneg f (mul_nonneg b (void_nn g (j+1)))]

end Draws

end

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

variable (d : SplitGraph g)
include d

lemma double_insert {u v : G} (e : u ∉ forbid g v) (S : Finset G) :
    freeAt g (insert u S) + freeAt g (insert v S) - freeAt g S ≤
      freeAt g (insert v (insert u S)) := by
  rw [void_insert (d.free v) (insert ..),void_insert (d.free u),void_insert (d.free v),
    disjoint_insert_left]
  have a := free_nonneg g S
  by_cases b : Disjoint S (forbid g v) <;> by_cases c : Disjoint S (forbid g u) <;>
    simp [flag,b,c,e]
  linarith

lemma double_avg {u v : G} (e : u ∉ forbid g v)
    (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) :
    999/1000*voidP g j ≤ iid G j (fun S => freeAt g (insert v (insert u S))) := by
  have a := (iid G j).mono (double_insert d e)
  rw [Law.sub,Law.add,d.append,d.append,← show voidP g j = iid G j (freeAt g) from rfl] at a
  linarith [d.crude j s v,d.crude j s u]

lemma double_cost (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) (x : G) :
    localP g x^2 * (999/1000*voidP g j) ≤
      iid G j (mark (forbid g x) (mark (forbid g x) (freeAt g))) := by
  rw [mean_mark,sq,mul_assoc,localP,portion,←times]
  apply (fair G).mono
  intro u
  by_cases hu : u ∈ forbid g x
  · apply mul_le_mul_of_nonneg_left _ (flag_nn _)
    simp only [mark]
    rw [Law.swap',←times]
    apply (fair G).mono
    intro v
    rw [Law.mul]
    by_cases hv : v ∈ forbid g x
    · exact mul_le_mul_of_nonneg_left
        (double_avg d (d.triangle x u hu v hv) j s) (flag_nn _)
    simp [flag,hv]
  simp [flag,hu]

end Draws

end

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

variable (d : SplitGraph g)
include d

lemma prior_ratio (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) :
    voidP g (j-1) ≤ 1001/1000 * voidP g j := by
  cases j with
  | zero => rw [Nat.zero_sub]; linarith [void_nn g 0]
  | succ i =>
    rw [Nat.cast_succ] at s
    exact d.ratio i (by linarith [tiny_pos G])

lemma third_cost (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) (x : G) :
    (j:ℝ)*iid G (j-1) (mark (forbid g x) (mark (forbid g x) (mark (forbid g x)
      (freeAt g)))) ≤ 1/1000*localP g x^2*voidP g j := by
  have a := mark_three (free_anti g) (forbid g x) (j-1)
  change _ ≤ localP g x ^ 3 * voidP g (j-1) at a
  have b : (j:ℝ)*localP g x ≤ 2/10000 := by
    linarith [mul_le_mul_of_nonneg_left (d.degree x) (Nat.cast_nonneg (α:=ℝ) j)]
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right b (mul_nonneg (sq_nonneg (localP g x)) (void_nn g (j-1))),
    mul_le_mul_of_nonneg_left (prior_ratio d j s) (sq_nonneg (localP g x)),
    mul_nonneg (sq_nonneg (localP g x)) (void_nn g j)]

lemma refined_cap (j : ℕ) (s : (j:ℝ)*unitP G ≤ 1/10000) (x : G) :
    visits g (j+2) x ≤ ((j:ℝ)+2)*iid G (j+1) (mark (forbid g x) (freeAt g)) -
      49/100*((j:ℝ)+2)*(j+1)*(localP g x)^2*voidP g (j+1) := by
  refine (hit_third j (forbid g x) (free_nonneg g)).trans ?_
  have a := double_cost d j s x
  have b := third_cost d j s x
  have u : 0 ≤ ((j:ℝ)+2)*(j+1) := by positivity
  linarith only [mul_le_mul_of_nonneg_left a u,mul_le_mul_of_nonneg_left b u,
    mul_le_mul_of_nonneg_left (void_down g j) (mul_nonneg u (sq_nonneg (localP g x))),
    mul_nonneg u (mul_nonneg (sq_nonneg (localP g x)) (void_nn g j))]

end Draws

end

end Bases
