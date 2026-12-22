import Bases.Switch

/-!
# Iteration and the contact budget

Previous Poisson marks act as fixed offsets. The relative bound survives averaging
over them. Each contact involving a loop is charged to a loop.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

namespace Switch

variable {α ι : Type} {p : ℝ} {h : ℕ}
variable {A : Edges α} {e S : Finset α} {r : Rule} {R : ι → Edges α} {K : Finset ι} {v : ι → ℕ}

variable {B : Edges α}

lemma bill_nn (hp : 0 ≤ p) (B : Edges α) (e : Finset α) : 0 ≤ bill p B e :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => pow_nonneg hp _)

variable [Fintype α]

lemma replace_one (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) (he : e.Nonempty)
    (ha : A ⊆ B.erase e) :
    Close (2*bill p B e) (chance r R K h p (insert e A) v)
      (step p h R e (fun y => chance r R K h p A (y+v))) := by
  have hs' := (pow_le_of_le_one hp.1 hp.2 he.card_pos.ne').trans hs
  have lo := mul_le_mul_of_nonneg_right hs' (chance_nn r R K h p A v)
  apply Close.half (bill_nn hp.1 B e) (chance_nn ..) _ _ (local_bound hp hh he ha)
  · linarith [edge_lower (A := A) (r := r) (K := K) (v := v) (R := R) (h := h) hp e]
  · have a := pois_lower (pow_nonneg hp.1 e.card) hh
      (f := fun j => chance r R K h p A (tag R e j + v)) (fun _ => chance_nn ..)
    simp only [tag_zero,zero_add] at a
    unfold step
    rw [Law.map_apply]
    linarith

def model (R : ι → Edges α) (h : ℕ) (p : ℝ) (A : Edges α) : Law (ι → ℕ) :=
  ∑ e ∈ A, step p h R e

theorem replacement (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h)
    (ne : ∀ e ∈ B, e.Nonempty) (ha : A ⊆ B) (r : Rule) (R : ι → Edges α)
    (K : Finset ι) (v : ι → ℕ) :
    Close (2 * ∑ e ∈ A, bill p B e) (chance r R K h p A v)
      (model R h p A (fun y => short K h (y + v))) := by
  induction A using Finset.induction_on generalizing v with
  | empty =>
    have ht (S : Finset α) : costs r R ∅ S = 0 := by ext; simp [costs,active]
    have u : test r R K h ∅ v = fun _ => short K h v := by ext; simp [test,ht]
    simp only [model,sum_empty,mul_zero,chance,u,Law.const]
    change Close 0 _ (short K h (0+v))
    rw [zero_add]
    exact Close.zero _
  | @insert e A he ih =>
    obtain ⟨em,ab⟩ := insert_subset_iff.mp ha
    rw [sum_insert he,mul_add]
    apply (replace_one (r := r) (R := R) (K := K) (v := v) hp hs hh (ne _ em)
      (subset_erase.mpr ⟨ab,he⟩)).trans
    unfold model
    rw [sum_insert he,Law.conv]
    apply Close.avg
    intro y
    simp only [add_comm y,add_assoc]
    simpa only [model,add_comm y] using ih ab (y+v)

end Switch

end

section

namespace Switch

variable {α ι : Type} {p : ℝ} {h : ℕ}
variable {A : Edges α} {e S : Finset α} {r : Rule} {R : ι → Edges α} {K : Finset ι} {v : ι → ℕ}

lemma touch_bound (hp : Chance p) {f : Finset α} (h : f ≠ e) :
    p^(e∪f).card ≤ p*p^e.card + p*p^f.card := by
  by_cases a : e = e ∪ f
  · have j := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨show f ⊆ e ∪ f from subset_union_right, fun k => h (k.trans a.symm)⟩)
    rw [mul_comm p (p^f.card),← pow_succ]
    exact (pow_le_pow_of_le_one hp.1 hp.2 j).trans (le_add_of_nonneg_left
      (mul_nonneg hp.1 (pow_nonneg hp.1 _)))
  · have j := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,a⟩)
    rw [mul_comm p (p^e.card),← pow_succ]
    exact (pow_le_pow_of_le_one hp.1 hp.2 j).trans (le_add_of_nonneg_right
      (mul_nonneg hp.1 (pow_nonneg hp.1 _)))

lemma near_flip (A : Edges α) (f : Finset α → ℝ) :
    ∑ e ∈ A, ∑ i ∈ near (A.erase e) e, f i =
    ∑ e ∈ A, ∑ _i ∈ near (A.erase e) e, f e := by
  have ht (e : Finset α) :
      near (A.erase e) e = A.filter (fun i => i ≠ e ∧ ¬Disjoint e i) := by
    ext i
    simp [near,and_assoc,and_comm]
  simp_rw [ht,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [ne_comm (a := i), disjoint_comm (a := j)]

lemma charge (hp : Chance p) (ha : ∀ e ∈ A, e.Nonempty) {k : ℕ}
    (hk : ∀ e ∈ A, (near A e).card ≤ k) :
    ∑ e ∈ A, bill p A e ≤ (1+2*k)*p*(∑ e ∈ A, p^e.card) := by
  calc
    _ ≤ ∑ e ∈ A, (p*p^e.card +
        ∑ f ∈ near (A.erase e) e, (p*p^e.card+p*p^f.card)) := by
      refine sum_le_sum fun e he => add_le_add ?_ (sum_le_sum fun i hi =>
        touch_bound hp (mem_erase.mp (mem_filter.mp hi).1).1)
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hp.1 hp.2 (ha e he).card_pos.ne') (pow_nonneg hp.1 _)
    _ = ∑ e ∈ A, (1+2*↑(near (A.erase e) e).card)*p*p^e.card := by
      simp_rw [sum_add_distrib]
      rw [near_flip A (fun i => p*p^i.card),← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun e he => ?_
      have h1 := (card_le_card (show near (A.erase e) e ⊆ near A e from
        filter_subset_filter _ (erase_subset _ _))).trans (hk e he)
      have := hp.1
      gcongr

end Switch

end

end Bases
