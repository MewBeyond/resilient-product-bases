import Bases.Thinning

/-!
# Intersecting dimers in the Bernoulli lower bound

Group intersecting edges in pairs before applying association to the
avoidance events. Each such pair earns a term of order the cube of the bias.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma zeroHit (hy : x ≤ 1/2) :
    exp (-(x+2*x^2)) ≤ 1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

lemma adjacent_gain (hp : 0 ≤ x) (hs : x ≤ 1/16) :
    exp ((-2:ℝ)*x^2+x^3/2) ≤ 1-2*x^2+x^3 := by
  have v : x^3 ≤ x^2 := pow_le_pow_of_le_one hp (by linarith) (by decide)
  have z : 2*x^2 ≤ 1/2 := by nlinarith
  have n : 0 ≤ 2*x^2-x^3 := by nlinarith
  have m : 2*x^2-x^3 ≤ 2*x^2 := sub_le_self _ (by positivity)
  have e := pow_le_pow_left₀ n m 2
  have t := mul_le_mul_of_nonneg_left hs (pow_nonneg hp 3)
  rw [show 1-2*x^2+x^3 = 1-(2*x^2-x^3) by ring]
  refine le_trans (exp_le_exp.mpr ?_) (zeroHit (m.trans z))
  linarith

end

section

variable {α : Type} {A : Edges α} {e f : Finset α} {p : ℝ}

def absent (A : Edges α) (S : Finset α) := flag (∀ e ∈ A, ¬e ⊆ S)

lemma absent_anti (A : Edges α) : Antitone (absent A) := by
  intro S T h
  by_cases x : ∀ e ∈ A, ¬e ⊆ T
  · have y : ∀ e ∈ A, ¬e ⊆ S := fun _ a b => x _ a (b.trans h)
    rw [absent,absent,flag_yes x,flag_yes y]
  rw [absent,flag_no x]
  exact flag_nn _

variable [Fintype α]

def avoids (p : ℝ) (A : Edges α) := draw α p (absent A)

lemma avoids_union (hp : Chance p) (A B : Edges α) :
    avoids p A * avoids p B ≤ avoids p (A∪B) := by
  have a : (draw α p).Associated := harris (fun _ => hp) _
  refine (a.anti (absent_anti A) (absent_anti B)).trans_eq ?_
  apply Law.congr
  intro S
  rw [absent,absent,← flag_and,absent]
  rw [Finset.forall_mem_union]

lemma avoids_one (hp : Chance p) (e : Finset α) :
    avoids p {e} = 1-p^e.card := by
  rw [avoids,← draw_hit hp e,← Law.const (draw α p) 1,← Law.sub]
  apply Law.congr
  intro S
  by_cases v : e ⊆ S <;> simp [absent,v]

lemma avoids_pair (hp : Chance p) (e f : Finset α) :
    avoids p {e,f} = 1-p^e.card-p^f.card+p^(e∪f).card := by
  rw [avoids,← draw_hit hp e,← draw_hit hp f,← draw_hit hp (e∪f),
    ← Law.const (draw α p) 1,← Law.sub,← Law.sub,← Law.add]
  apply Law.congr
  intro S
  by_cases v : e ⊆ S <;> by_cases w : f ⊆ S <;>
    simp [absent,union_subset_iff,v,w]

end

section

variable {α : Type} {A : Edges α} {e f : Finset α} {p : ℝ}

def Dimers (A : Edges α) := ∀ e ∈ A, e.card = 2

variable [Fintype α]

lemma disjoint_size (h : Dimers A) (d : (A : Set (Finset α)).PairwiseDisjoint id) :
    2*(A.card:ℝ) ≤ orderR α := by
  have b := card_le_univ (A.biUnion id)
  simp only [card_biUnion d,id_eq] at b
  rw [sum_congr rfl (g := fun _ => 2) (fun _ t => h _ t),sum_const,
    smul_eq_mul,mul_comm] at b
  unfold orderR
  exact_mod_cast b

lemma avoids_base (hp : Chance p) (hs : p ≤ 1/16) (h : Dimers A) :
    exp (-(A.card:ℝ)*(p^2+2*p^4)) ≤ avoids p A := by
  induction A using Finset.induction_on with
  | empty =>
    apply le_of_eq
    rw [card_empty,Nat.cast_zero,neg_zero,zero_mul,exp_zero]
    exact (Law.fixed _ (fun _ => by simp [absent])).symm
  | @insert e A he ih =>
    have a := ih fun _ x => h _ (mem_insert_of_mem x)
    have b : exp (-(p^2+2*p^4)) ≤ avoids p {e} := by
      rw [avoids_one hp,h _ (mem_insert_self _ _),show p^4=(p^2)^2 by ring]
      exact zeroHit (by nlinarith [hp.1])
    rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,
      show -((A.card:ℝ)+1)*(p^2+2*p^4)= -(p^2+2*p^4)+ -(A.card:ℝ)*(p^2+2*p^4) by ring,exp_add,
      ← singleton_union]
    exact (mul_le_mul b a (exp_pos _).le ((exp_pos _).le.trans b)).trans (avoids_union hp _ _)

lemma avoids_adjacent (hp : Chance p) (hs : p ≤ 1/16)
    (a : e.card = 2) (b : f.card = 2) (d : ¬Disjoint e f) :
    exp (-2*p^2 + p^3/2) ≤ avoids p {e,f} := by
  have n : 0 < (e∩f).card := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (mt disjoint_iff_inter_eq_empty.mpr d))
  have m : (e∪f).card ≤ 3 := by have := card_union_add_card_inter e f; omega
  rw [avoids_pair hp,a,b,show 1-p^2-p^2=1-2*p^2 by ring]
  exact (adjacent_gain hp.1 hs).trans
    (add_le_add le_rfl (pow_le_pow_of_le_one hp.1 hp.2 m))

end

section

variable {α : Type} {A : Edges α} {e f : Finset α} {p : ℝ}

def bonus (n p a : ℝ) := -a*(p^2+2*p^4) + (2*a-n)/8*p^3

variable [Fintype α]

lemma avoids_excess (hp : Chance p) (hs : p ≤ 1/16) (h : Dimers A) :
    exp (bonus (orderR α) p A.card) ≤ avoids p A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases d : (A : Set (Finset α)).PairwiseDisjoint id
    · refine le_trans (exp_le_exp.mpr ?_) (avoids_base hp hs h)
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (disjoint_size h d)) (by norm_num))
        (pow_nonneg hp.1 _))
    unfold Set.PairwiseDisjoint Set.Pairwise at d
    push Not at d
    obtain ⟨e,he,f,hf,n,ne⟩ := d
    have m := mem_erase.mpr ⟨Ne.symm n,show f ∈ A from hf⟩
    let B := (A.erase e).erase f
    have r : B ⊂ A := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset he)
    have b : (A.card:ℝ) = (B.card:ℝ)+1+1 := by
      have v := card_erase_add_one (show e ∈ A from he)
      rw [← v,← card_erase_add_one m]; push_cast; rfl
    have v := ih B r fun _ s => h _ (r.1 s)
    have q := avoids_adjacent hp hs (h _ he) (h _ hf) ne
    have k := (mul_le_mul q v (exp_pos _).le ((exp_pos _).le.trans q)).trans
      (avoids_union hp _ _)
    rw [← exp_add,show ({e,f} : Edges α)∪B = A by
      rw [insert_union,singleton_union,show insert f B = A.erase e from insert_erase m,
        insert_erase he]] at k
    refine le_trans (exp_le_exp.mpr ?_) k
    rw [b]
    unfold bonus
    linarith [pow_nonneg hp.1 4]

lemma avoids_lower (hp : Chance p) (hs : p ≤ 1/64) (h : Dimers A)
    (a : 3*orderR α ≤ 4*A.card) (b : (A.card:ℝ) ≤ orderR α) :
    (1 + orderR α*p^3/32)*exp (-(A.card:ℝ)*p^2) ≤ avoids p A := by
  rw [add_comm 1]
  refine le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le) ?_
  rw [← exp_add]
  refine le_trans (exp_le_exp.mpr ?_) (avoids_excess hp (by linarith) h)
  have m := mul_le_mul_of_nonneg_right a (pow_nonneg hp.1 3)
  have u := mul_le_mul_of_nonneg_right b (pow_nonneg hp.1 4)
  have h₀ : 0 ≤ orderR α := Nat.cast_nonneg _
  have v := mul_le_mul_of_nonneg_left hs (mul_nonneg h₀ (pow_nonneg hp.1 3))
  unfold bonus
  linarith

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma dimers_reps (t : rt g = 0) : Dimers (reps g) := by
  have h : (roots g).card = 0 := by unfold rt at t; exact_mod_cast t
  intro e he
  obtain ⟨x,y,q,rfl⟩ := reps_iff.mp he
  refine card_pair ?_
  rintro rfl
  have hy := mem_roots.mpr q
  rw [card_eq_zero.mp h] at hy
  exact notMem_empty _ hy

lemma loopfree_mean (t : rt g = 0) (p : ℝ) :
    mu p g = (reps g).card*p^2 := by
  rw [mu_sum,sum_congr rfl (g := fun _ => p^2) (fun e he => by rw [dimers_reps t _ he]),
    sum_const,nsmul_eq_mul]

lemma loopfree_size (t : rt g = 0) :
    ((reps g).card:ℝ) = rate g*orderR G := by
  have h := loopfree_mean t 1
  simpa [mu,scale,t] using h.symm

lemma missing_one_label (g : G) (r : Rule) (S : Finset G) :
    g ∈ defects r 1 S ↔ ∀ e ∈ reps g, ¬e ⊆ S := by
  simp only [defects,missing,mem_filter,mem_univ,true_and]
  constructor
  · intro t e h k
    have a := (pool_shape (reps_sub (mem_singleton_self g) h)).1
    exact t.not_ge (score_pos _ (mem_filter.mpr ⟨h,k⟩) a)
  · intro t
    have b : active (reps g) S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e h
      exact t e (mem_filter.mp h).1 (mem_filter.mp h).2
    rw [b,score_empty]
    exact Nat.one_pos

theorem marginal_bonus (hp : Chance p) (hs : p ≤ 1/64) (r : Rule)
    (t : rt g = 0) (c : 3/4 ≤ rate g) :
    (scale G p*p/32)*failure 1 p g ≤
      marg (observed G r 1 p) g - marg (reference G 1 p) g := by
  have a : marg (observed G r 1 p) g = avoids p (reps g) := by
    rw [marg,joint,observed,Law.map_apply]
    apply Law.congr
    intro S
    rw [contains,singleton_subset_iff,missing_one_label,absent]
  have u : 3*orderR G ≤ 4*(reps g).card := by
    rw [loopfree_size t]
    linarith [mul_le_mul_of_nonneg_right c (order_pos G).le]
  have b : ((reps g).card:ℝ) ≤ orderR G := by
    rw [loopfree_size t]
    exact mul_le_of_le_one_left (order_pos _).le (rate_range g).2
  rw [a,reference_marg hp.1,failure,psi_one,loopfree_mean t,← neg_mul,scale]
  linarith [avoids_lower hp hs (dimers_reps t) u b]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

theorem coin_lower (hp : Chance p) (hs : p ≤ 1/64)
    (b : premium p (scale G p) ≤ 1/2) (r : Rule)
    (v : ∀ g ∈ K, rt g = 0 ∧ 3/4 ≤ rate g)
    (l : 1/2 ≤ ∑ g ∈ K, failure 1 p g) (u : ∑ g ∈ K, failure 1 p g ≤ 2) :
    ray/128 * (scale G p*p) ≤ TV (observed G r 1 p) (reference G 1 p) := by
  have n := scale_nn G p
  have m := hp.1
  have w (g : G) (hg : g ∈ K) : mu p g ≤ scale G p := by
    simpa [(v g hg).1] using mu_hi p g
  have d := tuple_truncated hp (by linarith) le_rfl n w r
  have e := d.detect b ray_ok
  have hi : reference G 1 p (fun S => (9:ℝ)^(S∩K).card) ≤ exp 80 := by
    refine (factorial_bound hp.1 1 K (by norm_num : (0:ℝ) ≤ 9)).trans (exp_le_exp.mpr ?_)
    linarith
  have s := sum_le_sum (s := K) fun g t => marginal_bonus hp hs r (v g t).1 (v g t).2
  rw [← mul_sum] at s
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (div_nonneg (mul_nonneg n m) (by norm_num : (0:ℝ) ≤ 32))) ray_pos.le
  have z := mul_le_mul_of_nonneg_left s ray_pos.le
  have q := mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg ray) d.1)
  rw [premium] at q e
  linarith only [q,e,z,y,ray_cost (scale G p*p)]

end

end Bases
