import Bases.Factors
import Bases.Independence

/-!
# The count on a separate class

Independence of a class and its complement gives convolution at the level of
individual count probabilities, ready for passage to a limit.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {i j : ι} {f : Finset ι → ℝ}

def countAt (P : Law (Finset ι)) (K : Finset ι) (n : ℕ) :=
  P (fun S => flag ((S∩K).card = n))

def numberAt (P : Law (Finset ι)) (n : ℕ) := P (fun S => flag (S.card = n))

variable {K : Finset ι} {d : ℕ}

lemma count_chance (P : Law (Finset ι)) (K : Finset ι) (n : ℕ) :
    Chance (countAt P K n) := (Test.flag _).eval P

lemma count_vanish (P : Law (Finset ι)) (r : K.card ≤ d) {n : ℕ} (e : d+1 ≤ n) :
    countAt P K n = 0 := by
  apply Law.fixed
  intro S
  have a := card_le_card (inter_subset_right (s₁ := S) (s₂ := K))
  exact if_neg (by omega)

lemma count_all (P : Law (Finset ι)) (r : K.card ≤ d) :
    ∑ n ∈ range (d+1), countAt P K n = 1 := by
  unfold countAt
  rw [← Law.sum]
  apply Law.fixed
  intro S
  have a := card_le_card (inter_subset_right (s₁ := S) (s₂ := K))
  rw [sum_eq_single_of_mem (S∩K).card (mem_range.mpr (by omega))]
  · simp [flag]
  · exact fun _ _ e => if_neg (Ne.symm e)

lemma count_zero (P : Law (Finset ι)) (hi : i ∈ K) :
    countAt P K 0 ≤ 1 - marg P i := by
  rw [le_sub_iff_add_le,marg,joint,countAt,← Law.add]
  apply Law.upper
  intro S
  by_cases h : i ∈ S
  · have w := (card_pos.mpr (show (S∩K).Nonempty from ⟨i,mem_inter.mpr ⟨h,hi⟩⟩)).ne'
    simp [flag,w,contains,h]
  simp [contains,h,flag]
  split <;> norm_num

lemma sum_indicators (a b n : ℕ) :
    flag (a+b=n) = ∑ i ∈ range (n+1), flag (a=i)*flag (b=n-i) := by
  by_cases ha : a ≤ n
  · rw [sum_eq_single_of_mem a (mem_range.mpr (by omega))]
    · simp only [flag,if_true,one_mul]
      rw [show a+b=n ↔ b=n-a by omega]
    exact fun i _ h => by simp [flag,Ne.symm h]
  rw [show flag (a+b=n) = 0 by exact if_neg (by omega)]
  symm
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  simp [flag,show a ≠ i by omega]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

omit [Group G] in
lemma card_partition (S K : Finset G) :
    S.card = (S∩K).card + (S∩Kᶜ).card := by
  have t : Disjoint (S∩K) (S∩Kᶜ) := by simp [disjoint_left]; tauto
  rw [← card_union_of_disjoint t,show (S∩K) ∪ (S∩Kᶜ) = S by ext; simp; tauto]

lemma class_factor (p : ℝ) (h : ℕ) (g : G) (n : ℕ) :
    Factor.fold (countAt (reference G h p) (orbit g)) (countAt (reference G h p) (orbit g)ᶜ) n =
    numberAt (reference G h p) n := by
  unfold Factor.fold countAt
  rw [sum_congr rfl (g := fun i => reference G h p (fun S =>
    flag ((S∩orbit g).card = i) * flag ((S∩(orbit g)ᶜ).card = n-i)))
    (fun i _ => (block_law p h (split_orbit g)
    (fun S => flag (S.card = i)) (fun S => flag (S.card = n-i))).symm),← Law.sum]
  apply Law.congr
  intro S
  rw [← sum_indicators,← card_partition]

end

end Bases
