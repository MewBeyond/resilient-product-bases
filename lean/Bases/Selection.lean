import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Bases.Expectation

/-!
# Independent coordinates with unequal biases

The product formula gives an exact identity for forcing a subset to be present.
The association proof conditions on one independent bit and permits arbitrary biases.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

/-! Subsets with independent, possibly unequal, inclusion probabilities. -/

variable {ι : Type}

def Chance (p : ℝ) := 0 ≤ p ∧ p ≤ 1

def weights (s : Finset ι) (p : ι → ℝ) (t : Finset ι) :=
  (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)

lemma weights_one (s : Finset ι) (p : ι → ℝ) : ∑ t ∈ s.powerset, weights s p t = 1 := by
  unfold weights
  rw [← prod_add]
  simp

lemma weights_nn {p : ι → ℝ} (hp : ∀ i, Chance (p i)) (s t : Finset ι) :
    0 ≤ weights s p t :=
  mul_nonneg (prod_nonneg fun i _ => (hp i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)

def bits (s : Finset ι) (p : ι → ℝ) : Law (Finset ι) :=
  if hp : ∀ i, Chance (p i) then
    Law.mix s.powerset (weights s p) (fun i _ => weights_nn hp s i) (weights_one s p) id
  else Law.point ∅

variable {p : ι → ℝ} {i : ι} {s : Finset ι}

lemma bits_eq (hp : ∀ i, Chance (p i)) (s : Finset ι) (f : Finset ι → ℝ) :
    bits s p f = ∑ t ∈ s.powerset, weights s p t * f t := by
  rw [bits,dif_pos hp]
  rfl

lemma bits_empty (p : ι → ℝ) : bits ∅ p = Law.point ∅ := by
  by_cases h : ∀ i, Chance (p i)
  · ext f; simp [bits_eq h,weights]
  · rw [bits,dif_neg h]

lemma bits_step (hp : ∀ i, Chance (p i)) (hi : i ∉ s) (f : Finset ι → ℝ) :
    bits (insert i s) p f =
      (1 - p i) * bits s p f + p i * bits s p (fun t => f (insert i t)) := by
  simp only [bits_eq hp,sum_powerset_insert hi,mul_sum,weights]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    rw [show insert i s \ t = insert i (s \ t) by ext j; by_cases h : j = i <;> simp [h,hit],
      prod_insert (by simp [hi])]
    ring
  · refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    rw [show insert i s \ insert i t = s \ t by ext j; by_cases h : j = i <;> simp [h,hi],
      prod_insert hit]
    ring

lemma bits_force [Fintype ι] (hp : ∀ i, Chance (p i)) (ht : s ⊆ (univ : Finset ι))
    (f : Finset ι → ℝ) :
    bits univ p (fun t => flag (s ⊆ t) * f t) =
      (∏ j ∈ s, p j) * bits univ p (fun t => f (s ∪ t)) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    have ev (g : Finset ι → ℝ) :
        bits univ p (fun t => flag (a ∈ t) * g t) =
          p a * bits univ p (fun t => g (insert a t)) := by
      rw [← insert_erase (mem_univ a),bits_step hp (notMem_erase _ _),bits_step hp (notMem_erase _ _)]
      have z : bits (univ.erase a) p (fun t => flag (a ∈ t) * g t) = 0 := by
        rw [bits_eq hp]
        exact sum_eq_zero fun t ht => by
          have : a ∉ t := fun h => notMem_erase a univ (mem_powerset.mp ht h)
          simp [this]
      rw [z]
      simp only [mem_insert_self,flag_yes,one_mul,insert_idem]
      ring
    simp_rw [insert_subset_iff,flag_and,mul_assoc]
    rw [ev,prod_insert ha]
    have hs (t : Finset ι) : s ⊆ insert a t ↔ s ⊆ t :=
      ⟨fun e j hj => (mem_insert.mp (e hj)).resolve_left fun eq => ha (eq ▸ hj), fun e => e.trans (subset_insert _ _)⟩
    simp_rw [hs,insert_union]
    rw [mul_assoc]
    exact congrArg (p a * ·) (ih (subset_univ _) (fun t => f (insert a t)))

end

section

variable {ι : Type} {p : ι → ℝ} {r : ℝ}

theorem harris (hp : ∀ i, Chance (p i)) (s : Finset ι) : (bits s p).Associated := by
  induction s using Finset.induction_on with
  | empty => rw [bits_empty]; exact Law.point_assoc _
  | @insert a s ha ih =>
    intro f g hf hg
    rw [bits_step hp ha,bits_step hp ha,bits_step hp ha]
    have h (v : Finset ι → ℝ) (hv : Monotone v) :
        bits s p v ≤ bits s p (fun t => v (insert a t)) :=
      (bits s p).mono fun t => hv (subset_insert ..)
    have h1 := mul_nonneg (mul_nonneg (hp a).1 (sub_nonneg.mpr (hp a).2))
      (mul_nonneg (sub_nonneg.mpr (h f hf)) (sub_nonneg.mpr (h g hg)))
    have h2 := mul_le_mul_of_nonneg_left (ih _ _ hf hg) (sub_nonneg.mpr (hp a).2)
    have hm : Monotone fun t : Finset ι => insert a t := fun _ _ e => insert_subset_insert a e
    have h3 := mul_le_mul_of_nonneg_left
      (ih (fun t => f (insert a t)) (fun t => g (insert a t)) (hf.comp hm) (hg.comp hm)) (hp a).1
    linarith

variable [Fintype ι]

def draw (ι : Type) [Fintype ι] (r : ℝ) : Law (Finset ι) :=
  bits univ (fun _ => r)

lemma force (hr : Chance r) (s : Finset ι) (f : Finset ι → ℝ) :
    draw ι r (fun t => flag (s ⊆ t) * f t) =
      r^s.card * draw ι r (fun t => f (s ∪ t)) := by
  simpa only [prod_const,draw] using bits_force (p := fun _ => r) (fun _ => hr) (subset_univ s) f

lemma draw_hit (hr : Chance r) (s : Finset ι) :
    draw ι r (fun t => flag (s ⊆ t)) = r^s.card := by
  simpa using force hr s (fun _ => 1)

lemma draw_tilt (hr : Chance r) (s : Finset ι) {f : Finset ι → ℝ} (hf : Antitone f) :
    draw ι r (fun t => flag (s ⊆ t) * f t) ≤ r^s.card * draw ι r f := by
  rw [force hr]
  exact mul_le_mul_of_nonneg_left ((draw ι r).mono fun t => hf subset_union_right)
    (pow_nonneg hr.1 _)

lemma flag_union {α : Type} (s : Finset α) (P : α → Prop) :
    flag (∃ a ∈ s, P a) ≤ ∑ a ∈ s, flag (P a) := by
  rw [show (∑ a ∈ s, flag (P a)) = ((s.filter P).card : ℝ) by simp [flag]]
  by_cases h : ∃ a ∈ s, P a
  · obtain ⟨a,ha,hpa⟩ := h
    exact (flag_le _).trans (by exact_mod_cast card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hpa⟩⟩)
  · rw [flag_no h]; positivity

lemma flag_sum {α : Type} (s : Finset α) (P : α → Prop) :
    ∑ a ∈ s, flag (P a) = ((s.filter P).card : ℝ) := by simp [flag]

end

end Bases
