import Bases.Thinning

/-!
# Keeping the nonlinear remainder for the empty-set test

Track only the new weight in the first increment. The second increment then
sees configurations with at least two failures.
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

variable {ι : Type} {P Q : Law (Finset ι)} {J H Z : Finset ι} {a : ℝ}

lemma variation_increment (d : Truncated P Q a Z) (u : J ⊆ Z) (w : H ⊆ Z)
    (b : a*4^J.card ≤ 2) :
    |thinner P Q 1 J H - (joint P J - joint Q J)| ≤
      a*4^J.card * (weight Q J H - joint Q J) := by
  induction H using Finset.induction_on with
  | empty =>
    have y : weight Q J ∅ = joint Q J := by simp [weight,restrictAvg,joint]
    rw [thinner_base,y,sub_self,sub_self,abs_zero,mul_zero]
  | @insert i H hi ih =>
    obtain ⟨v,r⟩ := insert_subset_iff.mp w
    have t := budget_incr i J d.1
    have g : |thinner P Q 1 (insert i J) H| ≤ 8*(a*4^J.card)*weight Q (insert i J) H := by
      refine (d.recursion (insert_subset_iff.mpr ⟨v,u⟩) r
        (tilted_test (show Chance 1 from ⟨zero_le_one,le_rfl⟩)) (by linarith only [t,b])).trans ?_
      have nn := mul_nonneg d.1 (show 0 ≤ (4:ℝ)^J.card by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith only [t,nn]) (Bases.weight_nn ..)
    rw [thinner_step P Q 1 J hi,weighted_rec Q J hi,abs_le]
    constructor <;> linarith only [(abs_le.mp g).1,(abs_le.mp g).2,
      (abs_le.mp (ih r)).1,(abs_le.mp (ih r)).2]

def imbalance (P Q : Law (Finset ι)) (H : Finset ι) :=
  ∑ i ∈ H, (marg P i - marg Q i)

def remainder (Q : Law (Finset ι)) (H : Finset ι) :=
  weight Q ∅ H - 1 - 8 * ∑ i ∈ H, marg Q i

lemma empty_remainder (d : Truncated P Q a Z) (w : H ⊆ Z) (b : a ≤ 1/2) :
    |thinner P Q 1 ∅ H + imbalance P Q H| ≤ a * remainder Q H := by
  unfold remainder imbalance
  induction H using Finset.induction_on with
  | empty =>
    have u (R : Law (Finset ι)) : joint R ∅ = 1 := R.fixed fun _ => flag_yes (empty_subset _)
    simp [thinner_base,u,weight,restrictAvg,contains]
  | @insert i H hi ih =>
    obtain ⟨v,r⟩ := insert_subset_iff.mp w
    have g := variation_increment d (singleton_subset_iff.mpr v) r
      (by rw [card_singleton,pow_one];linarith)
    rw [card_singleton,pow_one] at g
    have e : a*(weight Q {i} H - joint Q {i}) ≥ 0 :=
      mul_nonneg d.1 (sub_nonneg.mpr (weight_base ..))
    rw [thinner_step P Q 1 ∅ hi,weighted_rec Q ∅ hi,sum_insert hi,sum_insert hi,
      insert_empty_eq,abs_le]
    unfold marg at *
    constructor <;> linarith only [e,(abs_le.mp g).1,(abs_le.mp g).2,
      (abs_le.mp (ih r)).1,(abs_le.mp (ih r)).2]

lemma thinning_empty (P Q : Law (Finset ι)) (H : Finset ι) :
    thinner P Q 1 ∅ H =
      P (fun S => flag (S ∩ H = ∅)) - Q (fun S => flag (S ∩ H = ∅)) := by
  have a (S : Finset ι) : tilted 1 S = flag (S = ∅) := by
    by_cases h : S = ∅
    · simp [h,tilted]
    simp [tilted,h,zero_pow (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).ne']
  simp only [thinner,restrictAvg,contains,a,flag_yes (empty_subset _),one_mul]

lemma sum_count (Q : Law (Finset ι)) (U : Finset ι) :
    ∑ i ∈ U, marg Q i = Q (fun S => (↑(S∩U).card:ℝ)) := by
  simp only [marg_bit,← Law.sum]
  apply Law.congr
  intro S
  simp [bit,flag,show S∩U = U.filter (fun i => i ∈ S) by ext x; simp [and_comm]]
  have y := sum_filter (s := U) (fun i => i ∈ S) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at y
  refine Eq.trans ?_ y.symm
  exact sum_congr rfl fun i _ => by by_cases v : i ∈ S <;> simp [v]

def spare (n : ℕ) := (9:ℝ)^n-1-8*n

lemma spare_small {n : ℕ} (h : n ≤ 1) : spare n = 0 := by
  interval_cases n <;> norm_num [spare]

lemma spare_sq (n : ℕ) : spare n ^2 ≤ (81:ℝ)^n-1 := by
  have t : 0 ≤ spare n := by
    unfold spare
    have q := one_add_mul_le_pow (show (-2:ℝ) ≤ 8 by norm_num) n
    norm_num at q
    linarith
  have u : spare n ≤ 9^n-1 := by unfold spare; linarith
  have c := pow_le_pow_left₀ t u 2
  have d : (81:ℝ)^n = (9^n)^2 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  rw [d]
  linarith only [c,one_le_pow₀ (by norm_num : 1 ≤ (9:ℝ)) (n := n)]

lemma extra_moment [Fintype ι] (P : Law (Finset ι)) :
    pairs P = P (fun S => (S.card:ℝ)*(S.card-1:ℝ)) := by
  unfold pairs
  simp only [joint_pair,← Law.sum]
  apply Law.congr
  intro S
  have z (i : ι) : ∑ j ∈ off i, bit i S * bit j S = bit i S * ((S.card:ℝ)-1) := by
    rw [← mul_sum,off,sum_erase_eq_sub (mem_univ i),sum_bits]
    by_cases t : i ∈ S <;> simp [bit,t]
  simp only [z,← sum_mul,sum_bits]

lemma remainder_bound [Fintype ι] (P : Law (Finset ι)) (U : Finset ι) :
    remainder P U ^2 ≤ pairs P * (P (fun S => 81^(S∩U).card) - 1) := by
  let X := fun S : Finset ι => flag (2 ≤ S.card)
  let Y := fun S : Finset ι => spare (S∩U).card
  have c : remainder P U = P (fun S => X S * Y S) := by
    rw [remainder,sum_count]
    simp only [weight,restrictAvg,contains,flag_yes (empty_subset _),one_mul]
    rw [← Law.mul,← P.const 1,← Law.sub,← Law.sub]
    apply P.congr
    intro S
    by_cases t : 2 ≤ S.card
    · rw [show X S = 1 from flag_yes t,one_mul];rfl
    · have s := spare_small (show (S ∩ U).card ≤ 1 from
        (card_le_card inter_subset_left).trans (by omega))
      change spare _ = X S*spare _
      rw [s,mul_zero]
  rw [c]
  apply (P.cs X Y).trans
  refine mul_le_mul ?_ ?_ (P.lower fun _ => sq_nonneg _) (pairs_nn P)
  · rw [extra_moment]
    apply Law.mono
    intro S
    by_cases t : 2 ≤ S.card
    · have z : 2 ≤ (S.card:ℝ) := by exact_mod_cast t
      rw [show X S = 1 from flag_yes t]
      nlinarith
    have v : S.card = 0 ∨ S.card = 1 := by omega
    rcases v with v|v <;> simp [X,v]
  · rw [← P.const 1,← Law.sub]
    exact P.mono fun S => spare_sq _

end Profile
end Bases
