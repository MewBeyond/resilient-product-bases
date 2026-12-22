import Bases.CoupledReadout

/-!
# Which insertions can move either score?

The number of labels still below the packing cutoff controls the two
insertion differences of every bounded test on the pair of vectors.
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

def susceptible (U : Finset G) (h : ℕ) (S : Finset G) :=
  U ∩ defects .matching h S

def value (U : Finset G) (h : ℕ) (F : Scores G → ℝ) (S : Finset G) :=
  F (measured U h S)

def countLow (U : Finset G) (h : ℕ) (S : Finset G) : ℝ :=
  (susceptible U h S).card

def squareCount (U : Finset G) (h : ℕ) (S : Finset G) :=
  countLow U h S ^ 2

lemma weak_set (U : Finset G) (h : ℕ) :
    Antitone (susceptible U h) :=
  fun _ _ b => inter_subset_inter Subset.rfl (defects_anti _ _ b)

lemma weak_sum (U : Finset G) (h : ℕ) (S : Finset G) :
    countLow U h S = ∑ i ∈ U, missedBy {i} .matching h S := by
  have eq : susceptible U h S = U.filter (fun i => i ∈ defects .matching h S) := by
    ext i
    simp [susceptible]
  simp only [countLow,eq,missedBy,contains,singleton_subset_iff,flag]
  simp
  rw [← eq]
  rfl

lemma square_average (U : Finset G) (h : ℕ) (P : Law (Finset G)) :
    P (squareCount U h) = second (P.map (defects .matching h)) U := by
  unfold squareCount second
  have a (S : Finset G) (i : G) : missedBy {i} .matching h S = bit i (defects .matching h S) := by
    simp only [bit,missedBy,contains,singleton_subset_iff]
  simp only [weak_sum,a,pow_two,sum_mul_sum,Law.sum,joint_pair,Law.map_apply]

lemma count_sq (U : Finset G) (h : ℕ) (S : Finset G) :
    countLow U h S ≤ squareCount U h S := by
  unfold squareCount countLow
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _

lemma square_anti (U : Finset G) (h : ℕ) : Antitone (squareCount U h) := by
  intro S T ht
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (weak_set U h ht))) _

lemma masked {T : Finset G} (st : S ⊆ T) (i : G) (hi : i ∉ susceptible U h S)
    (r : Rule) : measured U h T r i = h := by
  rw [← read_pool]
  by_cases gi : i ∈ U
  · apply full_read (v := 0) (A := pool U) (S := S) _ Subset.rfl st le_rfl
    simp only [susceptible,defects,missing,mem_inter,gi,mem_filter,mem_univ,true_and] at hi
    simpa only [low,costs,inter_eq_right.mpr (reps_sub gi),Pi.zero_apply,Nat.add_zero] using hi
  · simp [readout,gi]

lemma no_exposure {x : G} {T : Finset G} (st : S ⊆ T)
    (a : x ∉ exposed (susceptible U h S) T) :
    measured U h (insert x T) = measured U h T := by
  funext r g
  by_cases e : g ∈ susceptible U h S
  · simp only [measured,unexposed e a]
  · rw [masked (st.trans (subset_insert x _)) g e,masked st g e]

variable {F : Scores G → ℝ}
lemma alone_value (hf : Test F) (U : Finset G) (h : ℕ) (S : Finset G) :
    |value U h F S - F (fun _ _ => h)| ≤ squareCount U h S := by
  rcases (susceptible U h S).eq_empty_or_nonempty with w|w
  · have a : measured U h S = fun _ _ => h := by
      funext r i
      exact masked Subset.rfl _ (by rw [w];simp) _
    simp only [value,a,sub_self,abs_zero]
    exact sq_nonneg _
  refine ((hf _).dist (hf _)).trans (?_ : 1 ≤ countLow U h S) |>.trans (count_sq ..)
  unfold countLow
  exact_mod_cast w.card_pos

lemma first_free (hf : Test F) (U : Finset G) (h : ℕ) (S : Finset G) (x : G) :
    |value U h F (insert x S) - value U h F S| ≤
      flag (x ∈ exposed (susceptible U h S) S) := by
  by_cases e : x ∈ exposed (susceptible U h S) S
  · rw [flag_yes e]
    exact (hf _).dist (hf _)
  · rw [value,no_exposure Subset.rfl e,flag_no e, value, sub_self,abs_zero]

lemma bound_by_union (hf : Test F) (U : Finset G) (h : ℕ) (S : Finset G) (x y : G) :
    |doubleChange (value U h F) S x y| ≤
      2 * (flag (x ∈ exposed (susceptible U h S) S) *
        flag (y ∈ exposed (susceptible U h S) S) + flag (y ∈ neighbors (susceptible U h S) x)) := by
  let K := susceptible U h S
  let V := value U h F
  have a : |doubleChange V S x y| ≤ 2 := by
    have v : Test V := fun _ => hf _
    unfold doubleChange
    linarith only [abs_sub (V (insert y (insert x S))-V (insert x S)) (V (insert y S)-V S),
      (v (insert y (insert x S))).dist (v (insert x S)), (v (insert y S)).dist (v S)]
  by_cases n : y ∈ neighbors K x
  · rw [flag_yes n]
    exact a.trans (by linarith [mul_nonneg (flag_nn (x ∈ exposed K S)) (flag_nn (y ∈ exposed K S))])
  have z : x ∉ neighbors K y := by rw [mem_neighbors] at n ⊢;tauto
  by_cases tx : x ∈ exposed K S
  · by_cases ty : y ∈ exposed K S
    · rw [flag_yes tx,flag_yes ty,flag_no n,one_mul,add_zero,mul_one]
      exact a
    have ty' : y ∉ exposed K (insert x S) := by simp [exposed_insert,ty,n]
    rw [doubleChange,value,value,value,value,no_exposure (subset_insert ..) ty',
      no_exposure Subset.rfl ty,flag_no ty,flag_no n]
    simp
  · have tx' : x ∉ exposed K (insert y S) := by simp [exposed_insert,tx,z]
    rw [doubleChange,insert_comm,value,value,value,value,no_exposure (subset_insert ..) tx',
      no_exposure Subset.rfl tx,flag_no tx,flag_no n]
    simp

lemma first_mean (hf : Test F) (U : Finset G) (h : ℕ) (S : Finset G) :
    |difference (value U h F) S| ≤ (exposed (susceptible U h S) S).card/orderR G := by
  have v := (fair G).bound (first_free hf U h S)
  rw [Law.const,fair_indicator] at v
  exact v

lemma second_mean (hf : Test F) (U : Finset G) (h : ℕ) (S : Finset G) :
    |difference (difference (value U h F)) S| ≤
    2*(((exposed (susceptible U h S) S).card/orderR G)^2 +
      (2*countLow U h S)/orderR G) := by
  let K := susceptible U h S
  let J := exposed K S
  have q (x : G) : |fair G (doubleChange (value U h F) S x)| ≤
      2 * (flag (x ∈ J)*((J.card:ℝ)/orderR G) + (2*K.card)/orderR G) := by
    apply (fair G).abs.trans
    refine ((fair G).mono (bound_by_union hf U h S x)).trans ?_
    rw [Law.mul,Law.add,Law.mul,fair_indicator,fair_indicator]
    have u : ((neighbors K x).card:ℝ) ≤ 2*K.card := by exact_mod_cast neighbor_count K x
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right u (order_pos _).le)) (by norm_num)
  rw [mixed_as_avg]
  refine (fair G).abs.trans (((fair G).mono q).trans_eq ?_)
  rw [Law.mul,Law.add,Law.const,Law.mulR,fair_indicator,sq]
  rfl

variable {m : ℕ} {b : ℝ}

lemma switch_scale (e : Room G m p b) {U : Finset G}
    (u : ∀ g ∈ U, rt g*p ≤ b*scale G p) (h : ℕ) (S : Finset G) :
    (exposed (susceptible U h S) S).card/orderR G ≤
      (b*p*taper m S.card)*countLow U h S := by
  refine (e.contacts (K := susceptible U h S) (fun g hg => u g (mem_inter.mp hg).1) S).trans_eq ?_
  unfold slopeCap countLow
  ring

omit [Group G] in
lemma switch_room (e : Room G m p b) :
    p ≤ b*p ∧ 2/orderR G ≤ (b*p)^2 ∧ (m:ℝ) ≤ b*p*orderR G := by
  have u : 2 ≤ b^2 := by nlinarith [e.broad]
  have t : p ≤ b*p := le_mul_of_one_le_left e.pos.le (by linarith [e.broad])
  refine ⟨t,?_,?_⟩
  · rw [div_le_iff₀ (show 0 < orderR G by linarith [e.size]),mul_pow]
    have h := e.floor
    unfold scale at h
    linarith only [mul_le_mul u h (by norm_num) (by positivity)]
  · rw [e.exact_m,mul_comm]
    exact mul_le_mul_of_nonneg_right t (by linarith [e.size])

lemma switch_hess (e : Room G m p b) {U : Finset G}
    (u : ∀ g ∈ U, rt g*p ≤ b*scale G p) (h : ℕ) (hf : Test F) (S : Finset G) :
    |difference (difference (value U h F)) S| ≤
      4*(b*p*taper m S.card)^2*squareCount U h S := by
  have a := pow_le_pow_left₀ (div_nonneg (by positivity) (order_pos G).le)
    (switch_scale e u h S) 2
  rw [mul_pow] at a
  have z := (switch_room e).2.1.trans
    (pow_le_pow_left₀ (e.pos.le.trans (switch_room e).1)
      (le_mul_of_one_le_right (e.pos.le.trans (switch_room e).1) (taper_one m S.card)) 2)
  have y := mul_le_mul z (count_sq U h S) (show 0 ≤ countLow U h S from Nat.cast_nonneg _)
    (sq_nonneg _)
  rw [div_mul_eq_mul_div] at y
  refine (second_mean hf U h S).trans ?_
  unfold squareCount at *
  linarith

end Profile
end Bases
