import Bases.Classes
import Bases.ReadTwice

/-!
# A stopped inclusion and exclusion argument

Charge each added coordinate to the increment of a positive weight. Stopping
the recursion at the relative-error cutoff keeps the joint estimates in range.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J H U : Finset ι}
variable {a z : ℝ} {f : Finset ι → ℝ}

def Truncated (P Q : Law (Finset ι)) (a : ℝ) (U : Finset ι) :=
  0 ≤ a ∧ ∀ K ⊆ U, a*4^K.card ≤ 8 →
    |joint P K - joint Q K| ≤ (a*4^K.card/8)*joint Q K

def weight (Q : Law (Finset ι)) (J H : Finset ι) :=
  restrictAvg Q J H (fun S => (9:ℝ)^S.card)

lemma weighted_rec (Q : Law (Finset ι)) (J : Finset ι) {i : ι} (hi : i ∉ H) :
    weight Q J (insert i H) = weight Q J H + 8*weight Q (insert i J) H := by
  unfold weight
  rw [restrict_step]
  have e : restrictAvg Q (insert i J) H (fun S => (9:ℝ)^(insert i S).card) =
      9*restrictAvg Q (insert i J) H (fun S => (9:ℝ)^S.card) := by
    unfold restrictAvg
    rw [← Law.mul]
    exact Q.congr fun S => by
      dsimp only
      rw [card_insert_of_notMem (fun h => hi (mem_inter.mp h).2),pow_succ];ring
  rw [e]
  ring

lemma weight_base (Q : Law (Finset ι)) (J H : Finset ι) : joint Q J ≤ weight Q J H := by
  apply Q.mono
  intro S
  exact le_mul_of_one_le_right (flag_nn _) (one_le_pow₀ (by norm_num))

lemma weight_nn (Q : Law (Finset ι)) (J H : Finset ι) : 0 ≤ weight Q J H :=
  (joint_chance Q J).1.trans (weight_base ..)

lemma restrict_range (P : Law (Finset ι)) (J H : Finset ι) (hf : Test f) :
    0 ≤ restrictAvg P J H f ∧ restrictAvg P J H f ≤ joint P J :=
  ⟨P.lower (fun _ => mul_nonneg (flag_nn _) (hf _).1),
    P.mono (fun _ => mul_le_of_le_one_right (flag_nn _) (hf _).2)⟩

lemma Truncated.stop (d : Truncated P Q a U) (u : J ⊆ U) (H : Finset ι) (hf : Test f)
    (l : 2 ≤ a*4^J.card) (b : a*4^J.card ≤ 8) :
    |restrictAvg P J H f - restrictAvg Q J H f| ≤ a*4^J.card * weight Q J H := by
  have v := (abs_le.mp (d.2 J u b)).2
  have e := mul_le_mul_of_nonneg_right l (joint_chance Q J).1
  have z := mul_le_mul_of_nonneg_left (weight_base Q J H) (by linarith : 0 ≤ a*4^J.card)
  obtain ⟨p,r⟩ := restrict_range P J H hf
  obtain ⟨q,s⟩ := restrict_range Q J H hf
  rw [abs_le]
  constructor <;> linarith [joint_chance Q J|>.1]

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J H U : Finset ι}
variable {a z : ℝ} {f : Finset ι → ℝ}

lemma budget_incr (i : ι) (J : Finset ι) (ha : 0 ≤ a) :
    a*4^(insert i J).card ≤ 4*(a*4^J.card) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (card_insert_le i J)) ha).trans_eq ?_
  rw [pow_succ]
  ring

lemma Truncated.empty (d : Truncated P Q a U) (u : J ⊆ U) (hf : Test f)
    (b : a*4^J.card ≤ 8) :
    |restrictAvg P J ∅ f - restrictAvg Q J ∅ f| ≤ a*4^J.card * weight Q J ∅ := by
  have t := d.2 J u b
  simp only [restrictAvg,inter_empty,Law.mulR,← sub_mul,abs_mul]
  rw [abs_of_nonneg (hf ∅).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hf ∅).2).trans (t.trans ?_)
  have v := mul_nonneg d.1 (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) J.card)
  exact mul_le_mul (by linarith) (weight_base ..) (joint_chance ..).1 v

theorem Truncated.recursion (d : Truncated P Q a U) (u : J ⊆ U) (w : H ⊆ U)
    (hf : Test f) (b : a*4^J.card ≤ 8) :
    |restrictAvg P J H f - restrictAvg Q J H f| ≤ a*4^J.card * weight Q J H := by
  induction H using Finset.induction_on generalizing J f with
  | empty => exact d.empty u hf b
  | @insert i H hi ih =>
    rcases le_total 2 (a*4^J.card) with large|small
    · exact d.stop u _ hf large b
    obtain ⟨iu,wu⟩ := insert_subset_iff.mp w
    have s := insert_subset_iff.mpr ⟨iu,u⟩
    have t := budget_incr i J d.1
    have q : a*4^(insert i J).card ≤ 8 := by linarith
    have h1 := abs_le.mp (ih s wu (hf.comp (insert i)) q)
    have h2 := abs_le.mp (ih s wu hf q)
    have h0 := abs_le.mp (ih u wu hf b)
    have v := mul_le_mul_of_nonneg_right t (weight_nn Q (insert i J) H)
    rw [restrict_step,restrict_step,weighted_rec _ _ hi,abs_le]
    constructor <;> linarith

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma geometric_cost (k : ℕ) : costConst k ≤ 18*(4:ℝ)^k := by
  have v : (k:ℝ) + 1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 k,pow_mul]
  unfold costConst
  nlinarith [pow_le_pow_left₀ (by positivity) v 2]

lemma exp_budget (hx : 0 ≤ x) (b : x ≤ 1/2) : exp x - 1 ≤ 2*x := by
  have h := exp_bound_div_one_sub_of_interval hx (show x < 1 by linarith)
  have e : 1/(1-x) ≤ 2*x+1 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  linarith

def premium (p u : ℝ) := 288*p*u

variable {G : Type} [Group G] [Fintype G] {p u : ℝ} {U : Finset G}

theorem tuple_truncated (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) (hu : 0 ≤ u)
    (t : ∀ g ∈ U, mu p g ≤ u) (r : Rule) :
    Truncated (observed G r h p) (reference G h p) (premium p u) U := by
  have z := hp.1
  refine ⟨by unfold premium; positivity,?_⟩
  intro K s v
  have b := compare_tuple hp hs hh (le_refl K.card) hu (fun _ e => t _ (s e)) r
  refine (b.error (joint_chance _ _).1).trans (mul_le_mul_of_nonneg_right ?_ (joint_chance ..).1)
  have a : costConst K.card*p*u ≤ premium p u*4^K.card/16 := by
    unfold premium
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (geometric_cost K.card) z) hu]
  exact (exp_budget (mul_nonneg (mul_nonneg (costConst_nn _) z) hu) (by linarith)).trans
    (by linarith)

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J H U : Finset ι}
variable {a z : ℝ} {f : Finset ι → ℝ}

lemma Truncated.compare (d : Truncated P Q a U) (h : a ≤ 8) (hf : Test f) :
    |review P U f - review Q U f| ≤ a*Q (fun S => 9^(S∩U).card) := by
  have u := d.recursion (empty_subset U) (Subset.rfl) hf (by simpa)
  simpa [weight,restrictAvg,contains,review] using u

variable [Fintype ι]

lemma review_outside (P : Law (Finset ι)) (U : Finset ι) (hf : Test f) :
    |P f - review P U f| ≤ ∑ i ∈ Uᶜ, marg P i := by
  let g := fun S : Finset ι => 1 - flag (Disjoint S Uᶜ)
  have t : P g = 1-clear P Uᶜ := by rw [show P g = _ from P.sub _ _,Law.const]; rfl
  have y := clear_union P ∅ Uᶜ
  rw [empty_union,clear_empty,abs_sub_comm,← t] at y
  refine le_trans (P.bound (f := f) (g := fun S => f (S∩U)) (h := g) ?_) ((le_abs_self _).trans y)
  intro S
  by_cases e : Disjoint S Uᶜ
  · have v : S ⊆ U := fun i hi => by
      by_contra h
      exact disjoint_left.mp e hi (mem_compl.mpr h)
    simp [g,e,inter_eq_left.mpr v]
  simpa [g,e] using (hf S).dist (hf (S∩U))

lemma Truncated.full (d : Truncated P Q a U) (h : a ≤ 8) {u : ℝ} (hu : 0 ≤ u)
    (v : ∀ i ∈ Uᶜ, marg P i ≤ u) (w : ∀ i ∈ Uᶜ, marg Q i ≤ u) :
    TV P Q ≤ a*Q (fun S => 9^(S∩U).card) + 2*orderR ι*u := by
  have b (R : Law (Finset ι)) (hv : ∀ i ∈ Uᶜ, marg R i ≤ u) :
      ∑ i ∈ Uᶜ, marg R i ≤ orderR ι*u := by
    refine (sum_le_sum hv).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hu
  have n : 0 ≤ Q (fun S => 9^(S∩U).card) := Q.lower fun _ => by positivity
  have := d.1
  have k : 0 ≤ orderR ι := Nat.cast_nonneg _
  apply TV_le (by positivity)
  intro f hf
  exact abs_le.mpr (by
    have r := abs_le.mp (d.compare h hf)
    have s := abs_le.mp ((review_outside P U hf).trans (b P v))
    have t := abs_le.mp ((review_outside Q U hf).trans (b Q w))
    constructor <;> linarith)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

theorem coin_error (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h)
    (hw : costConst 1*p ≤ 1/4) {u : ℝ} (hu : 0 ≤ u) (r : Rule) :
    TV (observed G r h p) (reference G h p) ≤
      premium p u * exp (40 * intensity G h p) + 2*orderR G*exp (h-u/4) := by
  have hv := intensity_nn G h hp.1
  have h1 := order_pos G
  let U : Finset G := univ.filter fun g => mu p g ≤ u
  have d := tuple_truncated hp hs hh hu (U := U) (fun _ e => (mem_filter.mp e).2) r
  have ha := d.1
  by_cases b : premium p u ≤ 8
  · refine (d.full b (exp_pos _).le ?_ ?_).trans (add_le_add ?_ le_rfl)
    · intro i hi
      have q : u ≤ mu p i := le_of_not_ge fun c => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,c⟩)
      exact high_observed hp hs hh (by simp) hw (mem_singleton_self i) q r
    · intro i hi
      have q : u ≤ mu p i := le_of_not_ge fun c => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,c⟩)
      exact (high_reference hp.1 h (mem_singleton_self i) q).trans (exp_le_exp.mpr (by linarith))
    · apply mul_le_mul_of_nonneg_left _ ha
      apply (factorial_bound hp.1 h U (by norm_num : (0:ℝ) ≤ 9)).trans
      rw [show ((9:ℝ)^2-1)/2=40 by norm_num]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => (valid_failure hp.1 _ _).1)
        (by norm_num))
  · have a : 1 ≤ exp (40 * intensity G h p) := one_le_exp_iff.mpr (by positivity)
    apply TV_le (by positivity)
    intro f hf
    exact ((hf.eval _).dist (hf.eval _)).trans
      (le_add_of_le_of_nonneg ((show 1 ≤ premium p u by linarith).trans
        (le_mul_of_one_le_right ha a)) (by positivity))

end

end Bases
