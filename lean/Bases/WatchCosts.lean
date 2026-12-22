import Bases.Witnesses

/-!
# Variation of a censored test under insertion

After the first insertion we may choose a fresh certificate. This bounds
both orders of the mixed difference independently of the full count.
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

variable {r : Rule} {l m : ℕ} {b : ℝ} {f : Option (Scores G) → ℝ}

def price (m l : ℕ) (p b : ℝ) (S : Finset G) := b*p*taper m S.card*((l:ℝ)+1)

omit [Group G] in
lemma price_nn (d : Room G m p b) (l : ℕ) (S : Finset G) : 0 ≤ price m l p b S :=
  mul_nonneg (mul_nonneg (d.pos.le.trans (switch_room d).1)
    (zero_le_one.trans (taper_one ..))) (by positivity)

omit [Group G] in
lemma price_next (d : Room G m p b) (l : ℕ) (S : Finset G) (x : G) :
    price m l p b (insert x S) ≤ 2*price m l p b S := by
  have m0 : (1:ℝ) ≤ m := by exact_mod_cast d.size_pos
  have a : ((insert x S).card:ℝ) ≤ S.card+1 := by exact_mod_cast card_insert_le x S
  have v : taper m (insert x S).card ≤ 2*taper m S.card := by
    unfold taper
    have q := div_le_div_of_nonneg_right a (by positivity : 0 ≤ (m:ℝ))
    rw [add_div] at q
    linarith [(div_le_one (by linarith : 0 < (m:ℝ))).mpr m0,
      div_nonneg (Nat.cast_nonneg S.card) (Nat.cast_nonneg (α := ℝ) m)]
  unfold price
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v (d.pos.le.trans (switch_room d).1))
    (show 0 ≤ (l:ℝ)+1 by positivity)]

lemma Watch.expose (w : Watch U r l h S K) (d : Room G m p b) (u : screened U p b) :
    ((exposed K S).card:ℝ)/orderR G ≤ price m l p b S := by
  refine (d.contacts (K := K) (fun g q => u g (mem_inter.mp (w.sub q)).1) S).trans ?_
  have a : (K.card:ℝ) ≤ l+1 := by exact_mod_cast w.width
  have z := mul_nonneg (d.pos.le.trans (switch_room d).1)
    (zero_le_one.trans (taper_one m S.card))
  unfold price slopeCap
  linarith only [mul_le_mul_of_nonneg_left a z]

lemma first_abs (d : Room G m p b) (u : screened U p b) (t : Test f)
    (r : Rule) (l h : ℕ) (S : Finset G) :
    fair G (fun x => |instrument U r l h f (insert x S) - instrument U r l h f S|) ≤
      price m l p b S := by
  obtain ⟨K,w⟩ := watch U r l h S
  refine le_trans ?_ (w.expose d u)
  rw [← fair_indicator]
  apply Law.mono
  intro x
  by_cases a : x ∈ exposed K S
  · rw [flag_yes a]; exact (t _).dist (t _)
  rw [w.idle a,sub_self,abs_zero,flag_no a]

lemma Watch.one_direction (w : Watch U r l h S K) (d : Room G m p b)
    (u : screened U p b) (t : Test f) :
    let F := instrument U r l h f
    fair G (fun x => fair G (fun y => flag (x ∈ exposed K S) * |doubleChange F S x y|)) ≤
      3 * (price m l p b S)^2 := by
  intro F
  have q (x : G) : fair G (fun y => |doubleChange F S x y|) ≤ 3*price m l p b S := by
    refine le_trans ((fair G).mono fun y => abs_sub (F (insert y (insert x S))-F (insert x S))
      (F (insert y S)-F S)) ?_
    rw [Law.add]
    refine (add_le_add (first_abs d u t r l h _) (first_abs d u t r l h _)).trans ?_
    linarith only [price_next d l S x]
  simp_rw [Law.mul]
  refine ((fair G).mono fun x => mul_le_mul_of_nonneg_left (q x) (flag_nn (x ∈ exposed K S))).trans ?_
  rw [Law.mulR,fair_indicator]
  linarith only [mul_le_mul_of_nonneg_right (w.expose d u) (price_nn d l S)]

lemma Watch.direct (w : Watch U r l h S K) (d : Room G m p b) :
    fair G (fun x => fair G (fun y => 2*flag (y ∈ neighbors K x))) ≤
      2 * (price m l p b S)^2 := by
  apply Law.upper
  intro x
  have k : ((neighbors K x).card:ℝ) ≤ 2*((l:ℝ)+1) := by
    exact_mod_cast (neighbor_count K x).trans (Nat.mul_le_mul_left _ w.width)
  rw [Law.mul,fair_indicator]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (div_le_div_of_nonneg_right k (order_pos G).le).trans ?_
  rw [price,mul_pow,← div_mul_eq_mul_div]
  have p0 := d.pos.le.trans (switch_room d).1
  exact mul_le_mul ((switch_room d).2.1.trans
    (pow_le_pow_left₀ p0 (le_mul_of_one_le_right p0 (taper_one ..)) 2))
    (by nlinarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity) (sq_nonneg _)

lemma Watch.two_orders (w : Watch U r l h S K) (t : Test f) (x y : G) :
    let X := fun i => flag (i ∈ exposed K S)
    let D := fun a b => |doubleChange (instrument U r l h f) S a b|
    D x y ≤ X x*D x y + X y*D y x + 2*flag (y ∈ neighbors K x) := by
  intro X D
  have n (x : G) : 0 ≤ X x := flag_nn _
  have j (x y : G) : 0 ≤ D x y := abs_nonneg _
  have z : 0 ≤ 2*flag (y ∈ neighbors K x) := mul_nonneg (by norm_num) (flag_nn _)
  by_cases a : x ∈ exposed K S
  · have m : X x = 1 := flag_yes a
    rw [m,one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg (n _) (j ..))) z
  by_cases b : y ∈ exposed K S
  · have m : X y = 1 := flag_yes b
    have r : D y x = D x y := by
      unfold D doubleChange
      rw [insert_comm]
      congr 1;ring
    rw [m,one_mul,r]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (mul_nonneg (n _) (j ..))) z
  by_cases c : y ∈ neighbors K x
  · refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (n _) (j ..))
      (mul_nonneg (n _) (j ..))) ?_
    have h' : Test (instrument U r l h f) := fun _ => t _
    rw [flag_yes c,mul_one]
    exact (abs_sub _ _).trans ((add_le_add
      ((h' (insert y (insert x S))).dist (h' (insert x S)))
      ((h' (insert y S)).dist (h' S))).trans (by norm_num))
  simp only [D,X,w.paired a b c,abs_zero,flag_no b,flag_no c,mul_zero,zero_mul,
    add_zero,le_refl]

lemma second_abs (d : Room G m p b) (u : screened U p b) (t : Test f)
    (r : Rule) (l h : ℕ) (S : Finset G) :
    |difference (difference (instrument U r l h f)) S| ≤
      8 * (price m l p b S)^2 := by
  obtain ⟨K,w⟩ := watch U r l h S
  let Y (x y : G) := flag (x ∈ exposed K S) * |doubleChange (instrument U r l h f) S x y|
  have q : fair G (fun x => fair G (fun y => Y y x)) ≤ 3 * (price m l p b S)^2 :=
    (Law.swap _ _ Y).symm.trans_le (w.one_direction d u t)
  rw [mixed_as_avg]
  refine (fair G).abs.trans (((fair G).mono fun x =>
    (fair G).abs.trans ((fair G).mono (w.two_orders t x))).trans ?_)
  simp only [Law.add]
  exact (add_le_add (add_le_add (w.one_direction d u t) q) (w.direct d)).trans_eq (by ring)

end Profile
end Bases
