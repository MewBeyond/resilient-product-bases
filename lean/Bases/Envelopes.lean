import Bases.Differences
import Bases.Reference

/-!
# Relative comparison with a loop cutoff

The multiplicative estimate is used up to a cutoff on the expected number of
loops. Above the cutoff, loops alone give an exponentially small absolute bound.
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

lemma pool_cost (hp : 0 ≤ p) (K : Finset G) :
    (∑ e ∈ pool K, p^e.card) ≤ ∑ g ∈ K, mu p g := by
  induction K using Finset.induction_on with
  | empty => simp [pool]
  | @insert g K hg ih =>
    rw [sum_insert hg,mu_sum,show pool (insert g K) = reps g ∪ pool K from biUnion_insert]
    have ht := sum_union_inter (s₁ := reps g) (s₂ := pool K) (f := fun e => p^e.card)
    have hu : 0 ≤ ∑ e ∈ reps g ∩ pool K, p^e.card := sum_nonneg fun _ _ => pow_nonneg hp _
    linarith

def costConst (k : ℕ) : ℝ := 2*(1+8*(k:ℝ))*k

lemma costConst_nn (k : ℕ) : 0 ≤ costConst k := by unfold costConst; positivity

lemma budget (hp : Chance p) {k : ℕ} (hk : K.card ≤ k)
    {u : ℝ} (hu : 0 ≤ u) (hc : ∀ g ∈ K, mu p g ≤ u) :
    2*(∑ e ∈ pool K, Switch.bill p (pool K) e) ≤ costConst k * p * u := by
  have a := Switch.charge (A := pool K) hp (fun _ he => (pool_shape he).1)
    (fun _ he => pool_degree he)
  have b := (pool_cost hp.1 K).trans (sum_le_card_nsmul K (mu p) u hc)
  rw [nsmul_eq_mul] at b
  have c := hp.1
  calc
    _ ≤ 2 * ((1+2*((4*K.card:ℕ):ℝ))*p*(∑ e ∈ pool K, p^e.card)) :=
      mul_le_mul_of_nonneg_left a (by norm_num)
    _ ≤ 2 * ((1+2*((4*k:ℕ):ℝ))*p*((k:ℝ)*u)) := by
      have t := sum_nonneg (s := pool K) (f := fun e => p^e.card) fun _ _ => pow_nonneg c _
      have z := b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hu)
      gcongr
    _ = _ := by unfold costConst; push_cast; ring

lemma compare_tuple (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h)
    {k : ℕ} (hk : K.card ≤ k) {u : ℝ} (hu : 0 ≤ u) (hc : ∀ g ∈ K, mu p g ≤ u)
    (r : Rule) :
    Close (costConst k*p*u) (joint (observed G r h p) K) (joint (reference G h p) K) := by
  apply Close.mono _ (budget hp hk hu hc) (joint_chance ..).1 (joint_chance ..).1
  rw [observed_joint,reference_joint]
  exact Switch.replacement hp hs hh (fun _ he => (pool_shape he).1) Subset.rfl r reps K 0

lemma compare_loops (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h)
    {k : ℕ} (hk : K.card ≤ k) {u : ℝ} (hu : 0 ≤ u) (hc : ∀ g ∈ K, rt g*p ≤ u)
    (r : Rule) :
    Close (costConst k*p*(scale G p+u)) (joint (observed G r h p) K)
      (joint (reference G h p) K) :=
  compare_tuple hp hs hh hk (add_nonneg (scale_nn ..) hu)
    (fun g hg => (mu_hi p g).trans (add_le_add_left (hc g hg) _)) r

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {k : ℕ} {u : ℝ}

lemma high_reference (hp : 0 ≤ p) (h : ℕ) (hg : g ∈ K) (t : u ≤ mu p g) :
    joint (reference G h p) K ≤ exp (h-u/2) := by
  apply (joint_mono _ (singleton_subset_iff.mpr hg)).trans
  rw [← marg,reference_marg hp]
  exact (tail_tilt (mu_nn hp g) h).trans (exp_le_exp.mpr (by linarith))

lemma high_observed (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h)
    (hk : K.card ≤ k) (hw : costConst k*p ≤ 1/4) (hg : g ∈ K) (t : u ≤ mu p g) (r : Rule) :
    joint (observed G r h p) K ≤ exp (h-u/4) := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image K (mu p) ⟨_,hg⟩
  have h0 := mu_nn hp.1 i
  apply (compare_tuple hp hs hh hk h0 hmax r).1.trans
  apply le_trans (mul_le_mul_of_nonneg_left (high_reference hp.1 h hi le_rfl) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith [hmax _ hg,mul_le_mul_of_nonneg_right hw h0]

def slack (k : ℕ) (p u : ℝ) := exp (costConst k*p*u) - 1

lemma slack_nn (hp : 0 ≤ p) (hu : 0 ≤ u) (k : ℕ) : 0 ≤ slack k p u :=
  sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (costConst_nn k) hp) hu))

def Envelope {ι : Type} (P Q : Law (Finset ι)) (k : ℕ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ ∀ K : Finset ι, K.card ≤ k → |joint P K - joint Q K| ≤ a*joint Q K + b

theorem tuple_envelope (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) (hu : 0 ≤ u)
    (hw : costConst k*p ≤ 1/4) (r : Rule) :
    Envelope (observed G r h p) (reference G h p) k (slack k p u) (exp (h-u/4)) := by
  have c := slack_nn hp.1 hu k
  refine ⟨c,(exp_pos _).le,?_⟩
  intro K hk
  by_cases a : ∀ g ∈ K, mu p g ≤ u
  · exact ((compare_tuple hp hs hh hk hu a r).error (joint_chance ..).1).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  push Not at a
  obtain ⟨g,hg,t⟩ := a
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg c (joint_chance ..).1))
  apply abs_sub_le_iff.mpr
  exact ⟨(sub_le_self _ (joint_chance ..).1).trans (high_observed hp hs hh hk hw hg t.le r),
    (sub_le_self _ (joint_chance ..).1).trans
      ((high_reference hp.1 h hg t.le).trans (exp_le_exp.mpr (by linarith)))⟩

end

end Bases
