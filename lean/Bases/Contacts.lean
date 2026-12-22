import Bases.Repeats
import Bases.Semantics

/-!
# Counting first and mixed insertions for product sets

A mixed difference requires two exposed insertions or a product formed by the
new vertices together. This second possibility contributes even for an empty sample.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

def neighbors (K : Finset G) (x : G) :=
  (K.image fun g => x⁻¹*g) ∪ K.image fun g => g*x⁻¹

def exposed (K S : Finset G) := (K.biUnion roots) ∪ S.biUnion (neighbors K)

def missedBy (K : Finset G) (r : Rule) (h : ℕ) (S : Finset G) :=
  contains K (defects r h S)

omit [Fintype G] in
lemma mem_neighbors : y ∈ neighbors K x ↔ x*y ∈ K ∨ y*x ∈ K := by
  simp [neighbors]

omit [Fintype G] in
lemma neighbor_count (K : Finset G) (x : G) : (neighbors K x).card ≤ 2*K.card :=
  (card_union_le ..).trans ((add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

lemma exposed_insert (K S : Finset G) (x : G) :
    exposed K (insert x S) = exposed K S ∪ neighbors K x := by
  rw [exposed,exposed,biUnion_insert]
  ac_rfl

lemma exposed_count (K S : Finset G) :
    ((exposed K S).card:ℝ) ≤ (∑ i ∈ K, rt i) + S.card*(2*K.card:ℝ) := by
  have a : (exposed K S).card ≤ (∑ i ∈ K, (roots i).card) + S.card*(2*K.card) := by
    refine (card_union_le ..).trans (add_le_add card_biUnion_le ?_)
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => neighbor_count K i).trans_eq ?_)
    rw [sum_const,smul_eq_mul]
  unfold rt
  exact_mod_cast a

lemma unexposed (k : g ∈ K) (e : x ∉ exposed K S) :
    active (reps g) (insert x S) = active (reps g) S := by
  ext E
  rw [active_iff,active_iff]
  constructor
  · rintro ⟨a,ha,b,hb,w,u⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact False.elim (e (mem_union.mpr (Or.inl
        (mem_biUnion.mpr ⟨g,k,mem_roots.mpr w⟩))))
    · exact False.elim (e (mem_union.mpr (Or.inr
        (mem_biUnion.mpr ⟨_,hb,mem_neighbors.mpr (Or.inr (w.symm ▸ k))⟩))))
    · exact False.elim (e (mem_union.mpr (Or.inr
        (mem_biUnion.mpr ⟨_,ha,mem_neighbors.mpr (Or.inl (w.symm ▸ k))⟩))))
    exact ⟨_,ha,_,hb,w,u⟩
  rintro ⟨a,ha,b,hb,q⟩
  exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,q⟩

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

lemma missed_inactive (r : Rule) (h : ℕ) (e : x ∉ exposed K S) :
    missedBy K r h (insert x S) = missedBy K r h S := by
  unfold missedBy contains
  apply congrArg flag
  apply propext
  rw [Finset.subset_iff,Finset.subset_iff]
  refine forall_congr' fun i => forall_congr' fun t => ?_
  simp [defects,missing,unexposed t e]

lemma missed_anti (K : Finset G) (r : Rule) (h : ℕ) :
    Antitone (missedBy K r h) := by
  intro S T t
  exact flag_mono fun w => w.trans (defects_anti r h t)

lemma missed_nn (K : Finset G) (r : Rule) (h : ℕ) (S : Finset G) :
    0 ≤ missedBy K r h S := flag_nn _

lemma first_cost (K : Finset G) (r : Rule) (h : ℕ) (S : Finset G) (x : G) :
    missedBy K r h S - missedBy K r h (insert x S) ≤
    flag (x ∈ exposed K S)*missedBy K r h S := by
  by_cases t : x ∈ exposed K S
  · rw [flag_yes t,one_mul]
    exact sub_le_self _ (missed_nn ..)
  rw [missed_inactive r h t,flag_no t,zero_mul,sub_self]

def doubleChange {α : Type} (f : Finset α → ℝ) (S : Finset α) (x y : α) :=
  f (insert y (insert x S)) - f (insert x S) - (f (insert y S) - f S)

lemma mixed_zero (r : Rule) (h : ℕ) (t : x ∉ exposed K S) (z : y ∉ neighbors K x) :
    doubleChange (missedBy K r h) S x y = 0 := by
  have u : x ∉ exposed K (insert y S) := by
    rw [exposed_insert,mem_union,mem_neighbors]
    rw [mem_neighbors] at z
    tauto
  rw [doubleChange,insert_comm,missed_inactive r h t,missed_inactive r h u,sub_self]

lemma mixed_charge (K : Finset G) (r : Rule) (h : ℕ) (S : Finset G) (x y : G) :
    |doubleChange (missedBy K r h) S x y| ≤
      (flag (x ∈ exposed K S)*flag (y ∈ exposed K S) + flag (y ∈ neighbors K x)) *
        missedBy K r h S := by
  let f := missedBy K r h
  have p : 0 ≤ f S := missed_nn ..
  suffices 1 ≤ flag (x ∈ exposed K S)*flag (y ∈ exposed K S)+flag (y ∈ neighbors K x) ∨
      doubleChange f S x y = 0 by
    rcases this with b|b
    · apply le_trans _ (le_mul_of_one_le_left p b)
      have u : Antitone f := missed_anti ..
      have x1 := u (subset_insert x S)
      have y1 := u (subset_insert y S)
      have y0 : 0 ≤ f (insert y S) := missed_nn ..
      have t := u (subset_insert y (insert x S))
      have a : 0 ≤ f (insert y (insert x S)) := missed_nn ..
      change |doubleChange f S x y| ≤ f S
      rw [doubleChange,abs_le]
      constructor <;> linarith
    change |doubleChange f S x y| ≤ _
    rw [b,abs_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg (flag_nn _) (flag_nn _)) (flag_nn _)) p
  by_cases z : y ∈ neighbors K x
  · exact Or.inl (by rw [flag_yes z];exact le_add_of_nonneg_left (mul_nonneg (flag_nn _) (flag_nn _)))
  by_cases a : x ∈ exposed K S
  · by_cases b : y ∈ exposed K S
    · left; rw [flag_yes a,flag_yes b,flag_no z]; norm_num
    have t : y ∉ exposed K (insert x S) := by simp [exposed_insert,b,z]
    right
    unfold f
    rw [doubleChange,missed_inactive r h t,missed_inactive r h b];ring
  exact Or.inr (mixed_zero r h a z)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

omit [Group G] in
lemma mixed_as_avg (f : Finset G → ℝ) (S : Finset G) [Nonempty G] :
    difference (difference f) S = fair G (fun x => fair G (doubleChange f S x)) := by
  unfold difference oneMore doubleChange
  simp only [Law.sub,Law.const]

lemma one_flip (K : Finset G) (r : Rule) (h : ℕ) (S : Finset G) :
    -difference (missedBy K r h) S ≤
      ((exposed K S).card / orderR G)*missedBy K r h S := by
  have q := (fair G).mono (first_cost K r h S)
  rw [Law.sub,Law.const,Law.mulR,fair_indicator] at q
  rw [difference,oneMore,neg_sub]
  exact q

lemma two_flips (K : Finset G) (r : Rule) (h : ℕ) (S : Finset G) :
    |difference (difference (missedBy K r h)) S| ≤
    (((exposed K S).card/orderR G)^2 + (2*K.card)/orderR G)*missedBy K r h S := by
  let f := missedBy K r h
  let J := exposed K S
  have q (x : G) : |fair G (doubleChange f S x)| ≤
      (flag (x ∈ J)*((J.card:ℝ)/orderR G) + (2*K.card)/orderR G)*f S := by
    apply (fair G).abs.trans
    refine ((fair G).mono (mixed_charge K r h S x)).trans ?_
    rw [Law.mulR,Law.add,Law.mul,fair_indicator,fair_indicator]
    have u : ((neighbors K x).card:ℝ) ≤ 2*K.card := by exact_mod_cast neighbor_count K x
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right u (order_pos _).le)) (missed_nn ..)
  rw [mixed_as_avg]
  refine (fair G).abs.trans (((fair G).mono q).trans_eq ?_)
  rw [Law.mulR,Law.add,Law.const,Law.mulR,fair_indicator,sq]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

structure Room (G : Type) [Fintype G] (m : ℕ) (p B : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/2
  broad : 4 ≤ B
  size : 4 ≤ orderR G
  floor : 1 ≤ scale G p
  exact_m : (m:ℝ) = orderR G*p

def slopeCap (k : ℕ) (p B : ℝ) := B*k*p

namespace Room

variable (e : Room G m p B) (v : K.Nonempty)
include e

omit [Group G] in
lemma chance : Chance p := ⟨e.pos.le,by linarith [e.small]⟩

omit [Group G] in
lemma size_pos : 1 ≤ m := by
  have y : (0:ℝ) < m := by rw [e.exact_m]; have := e.pos;have := e.size;positivity
  exact Nat.cast_pos.mp y

include v

omit [Group G] in
lemma cap_lower : p ≤ slopeCap K.card p B := by
  have a : (1:ℝ) ≤ K.card := by exact_mod_cast v.card_pos
  exact le_mul_of_one_le_left e.pos.le (by nlinarith [e.broad])

omit [Group G] in
lemma connection_bound :
    (2*K.card:ℝ)/orderR G ≤ (slopeCap K.card p B)^2 := by
  have n : 0 < orderR G := by linarith [e.size]
  have a : (1:ℝ) ≤ K.card := by exact_mod_cast v.card_pos
  have h : (2:ℝ)*K.card ≤ (B*K.card)^2 := by
    have q : 2*(K.card:ℝ) ≤ B*K.card := by nlinarith [e.broad]
    nlinarith [pow_le_pow_left₀ (by positivity) q 2]
  rw [div_le_iff₀ n,slopeCap,mul_pow]
  exact h.trans ((le_mul_of_one_le_right (sq_nonneg _) e.floor).trans_eq
    (by unfold scale;ring))

omit v in
lemma contacts (u : ∀ g ∈ K, rt g*p ≤ B*scale G p) (S : Finset G) :
    (exposed K S).card/orderR G ≤ slopeCap K.card p B*taper m S.card := by
  have p₀ := e.pos
  have n := order_pos G
  have z : 0 < (m:ℝ) := by rw [e.exact_m];positivity
  have l : (∑ i ∈ K, rt i) ≤ K.card*(B*(m:ℝ)) := by
    have g (i : G) (h : i ∈ K) : rt i ≤ B*(m:ℝ) := by
      apply le_of_mul_le_mul_right _ p₀
      rw [e.exact_m]
      exact (u i h).trans_eq (by unfold scale;ring)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum g
  rw [div_le_iff₀ n,slopeCap,taper]
  refine (exposed_count K S).trans ?_
  have q : B*K.card*p*(1+(S.card:ℝ)/m)*orderR G = K.card*(B*(m:ℝ))+S.card*(B*K.card) := by
    rw [e.exact_m]
    field_simp
  rw [q]
  exact add_le_add l (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith [e.broad]) (Nat.cast_nonneg K.card)) (Nat.cast_nonneg S.card))

end Room

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

theorem smooth_miss (e : Room G m p B) (v : K.Nonempty)
    (u : ∀ g ∈ K, rt g*p ≤ B*scale G p) (r : Rule) (h : ℕ) :
    Smooth (missedBy K r h) m (slopeCap K.card p B) := by
  let a := slopeCap K.card p B
  have a₀ : 0 ≤ a := e.pos.le.trans (e.cap_lower v)
  have w : 1/orderR G ≤ a^2 := by
    have q : (1:ℝ) ≤ K.card := by exact_mod_cast v.card_pos
    exact (div_le_div_of_nonneg_right (by linarith : (1:ℝ) ≤ 2*K.card)
      (order_pos G).le).trans (e.connection_bound v)
  refine ⟨missed_anti ..,missed_nn K r h,e.size,a₀,w,?_,?_,?_⟩
  · rw [e.exact_m,mul_comm]
    exact mul_le_mul_of_nonneg_right (e.cap_lower v) (order_pos G).le
  · intro S
    exact (one_flip K r h S).trans
      (mul_le_mul_of_nonneg_right (e.contacts u S) (missed_nn ..))
  · intro S
    refine (two_flips K r h S).trans (mul_le_mul_of_nonneg_right ?_ (missed_nn ..))
    have l := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (order_pos _).le) (e.contacts u S) 2
    have z := (e.connection_bound v).trans (pow_le_pow_left₀ a₀
      (le_mul_of_one_le_right a₀ (taper_one m S.card)) 2)
    rw [two_mul (_^2)]
    exact add_le_add l z

end

end Bases
