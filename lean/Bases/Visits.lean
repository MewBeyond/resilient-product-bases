import Bases.Matching

/-!
# Three terms of inclusion and exclusion along a word

Mark the sampled positions that hit a forbidden neighborhood. Keep three
terms of inclusion and exclusion before evaluating the independent word sum.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

namespace Draws

variable {ι : Type} [Fintype ι] [Nonempty ι] {B S : Finset ι} {f : Finset ι → ℝ} {j m : ℕ}

def mark (B : Finset ι) (f : Finset ι → ℝ) (S : Finset ι) :=
  fair ι fun x => flag (x ∈ B) * f (insert x S)

def hit (j : ℕ) (B : Finset ι) (f : Finset ι → ℝ) :=
  iid ι j (fun S => flag (¬Disjoint S B)*f S)

lemma mark_comm (B : Finset ι) (f : Finset ι → ℝ) :
    mark B (oneMore f) = oneMore (mark B f) := by
  funext S
  simp only [mark, oneMore, ← Law.mul]
  rw [Law.swap']
  exact (fair ι).congr fun x => (fair ι).congr fun y => by rw [insert_comm]

lemma iid_more (j : ℕ) (f : Finset ι → ℝ) :
    iid ι (j+1) f = iid ι j (oneMore f) := by
  rw [iid_succ]; rfl

lemma hit_zero (B : Finset ι) (f : Finset ι → ℝ) : hit 0 B f = 0 := by
  rw [hit,iid_zero]
  change flag (¬Disjoint ∅ B) * f ∅ = _
  simp

lemma hit_add (B : Finset ι) (j : ℕ) (f : Finset ι → ℝ) :
    hit (j+1) B f = hit j B (oneMore f) + iid ι j (mark B f) - hit j B (mark B f) := by
  rw [hit,iid_more,hit,hit,← Law.add,← Law.sub]
  apply (iid ι j).congr
  intro S
  simp only [oneMore, mark, ← Law.mul, ← Law.add, ← Law.sub]
  apply (fair ι).congr
  intro x
  by_cases u : x ∈ B <;> by_cases v : Disjoint S B <;>
    simp [flag, disjoint_insert_left, u, v]

end Draws

end

section

namespace Draws

variable {ι : Type} [Fintype ι] [Nonempty ι] {B S : Finset ι} {f : Finset ι → ℝ} {j m : ℕ}

lemma positive {α : Type} (P : Law α) {v : α → ℝ} (e : ∀ x, 0 ≤ v x) :
    0 ≤ P v := by simpa only [P.const] using P.mono (f := fun _ => 0) e

lemma mark_nn (B : Finset ι) (e : ∀ S, 0 ≤ f S) : ∀ S, 0 ≤ mark B f S :=
  fun _ => positive _ fun _ => mul_nonneg (flag_nn _) (e _)

lemma more_nn (e : ∀ S, 0 ≤ f S) : ∀ S, 0 ≤ oneMore f S :=
  fun _ => positive _ fun _ => e _

lemma hit_nn (j : ℕ) (B : Finset ι) (e : ∀ S, 0 ≤ f S) : 0 ≤ hit j B f :=
  positive _ fun _ => mul_nonneg (flag_nn _) (e _)

lemma hit_upper (j : ℕ) (B : Finset ι) (e : ∀ S, 0 ≤ f S) :
    hit (j+1) B f ≤ (j+1:ℝ)*iid ι j (mark B f) := by
  induction j generalizing f with
  | zero => simp [hit_add,hit_zero]
  | succ j ih =>
    have a := ih (more_nn e)
    rw [mark_comm,←iid_more] at a
    rw [hit_add B (j+1),Nat.cast_succ]
    linarith [hit_nn (j+1) B (mark_nn B e)]

lemma hit_lower (j : ℕ) (B : Finset ι) (e : ∀ S, 0 ≤ f S) :
    ((j:ℝ)+2)*iid ι (j+1) (mark B f) -
      ((j:ℝ)+2)*(j+1)/2*iid ι j (mark B (mark B f)) ≤ hit (j+2) B f := by
  induction j generalizing f with
  | zero =>
    rw [hit_add B 1,hit_add B 0,hit_add B 0,mark_comm,←iid_more]
    simp only [hit_zero,Nat.cast_zero]
    linarith
  | succ j ih =>
    have a := ih (more_nn e)
    rw [mark_comm,mark_comm,←iid_more,←iid_more] at a
    rw [hit_add B (j+2),Nat.cast_succ]
    have q := hit_upper (j+1) B (mark_nn B e)
    rw [Nat.cast_succ] at q
    linarith

end Draws

end

section

namespace Draws

variable {ι : Type} [Fintype ι] [Nonempty ι] {B S : Finset ι} {f : Finset ι → ℝ} {j m : ℕ}

lemma hit_third (j : ℕ) (B : Finset ι) (e : ∀ S, 0 ≤ f S) :
    hit (j+2) B f ≤ ((j:ℝ)+2)*iid ι (j+1) (mark B f) -
      ((j:ℝ)+2)*(j+1)/2*iid ι j (mark B (mark B f)) +
      ((j:ℝ)+2)*(j+1)*j/6*iid ι (j-1) (mark B (mark B (mark B f))) := by
  induction j generalizing f with
  | zero =>
    rw [hit_add B 1,hit_add B 0,hit_add B 0,mark_comm,←iid_more]
    simp only [hit_zero,Nat.cast_zero]
    linarith
  | succ j ih =>
    have a := ih (more_nn e)
    simp only [mark_comm,←iid_more] at a
    rw [hit_add B (j+2),Nat.cast_succ, Nat.add_sub_cancel]
    have q := hit_lower j B (mark_nn B e)
    cases j with
    | zero =>
      simp only [Nat.cast_zero] at *
      linarith
    | succ j => rw [Nat.add_sub_cancel] at a;linarith

lemma mean_mark (B : Finset ι) (j : ℕ) (f : Finset ι → ℝ) :
    iid ι j (mark B f) = fair ι fun x => flag (x ∈ B)*iid ι j (fun S => f (insert x S)) := by
  simp only [← Law.mul]
  rw [Law.swap']; rfl

end Draws

end

section

namespace Draws

variable {ι : Type} [Fintype ι] [Nonempty ι] {B S : Finset ι} {f : Finset ι → ℝ} {j m : ℕ}

lemma times {α : Type} (P : Law α) (v : α → ℝ) (x : ℝ) :
    P (fun a => v a*x) = P v*x := by
  simp only [mul_comm _ x, Law.mul]

def portion (B : Finset ι) := fair ι fun x => flag (x ∈ B)

lemma portion_nn (B : Finset ι) : 0 ≤ portion B := (fair ι).nn _

lemma portion_formula (B : Finset ι) : portion B = B.card/orderR ι := by
  rw [portion,fair_avg,flag_sum,div_eq_inv_mul]
  congr 3
  ext; simp

lemma mark_le {u : ℝ} (c : Antitone f) (B : Finset ι) (S : Finset ι)
    (hu : 0 ≤ u) (F : Finset ι → ℝ) (b : ∀ S, F S ≤ u*f S) :
    mark B F S ≤ portion B*u*f S := by
  rw [mark, mul_assoc]
  unfold portion
  rw [←times]
  exact (fair ι).mono fun x => mul_le_mul_of_nonneg_left
    ((b _).trans (mul_le_mul_of_nonneg_left (c (subset_insert x S)) hu)) (flag_nn _)

lemma mark_one (c : Antitone f) (B : Finset ι) (j : ℕ) :
    iid ι j (mark B f) ≤ portion B*iid ι j f := by
  rw [← Law.mul]
  exact (iid ι j).mono fun S => by simpa using mark_le (u:=1) c B S zero_le_one f (by simp)

lemma once (c : Antitone f) (B : Finset ι) (S : Finset ι) :
    mark B f S ≤ portion B*f S := by
  simpa using mark_le (u:=1) c B S zero_le_one f (by simp)

lemma twice (c : Antitone f) (B : Finset ι) (S : Finset ι) :
    mark B (mark B f) S ≤ portion B^2*f S := by
  rw [sq]
  exact mark_le c B S (portion_nn B) _ (once c B)

lemma mark_two (c : Antitone f) (B : Finset ι) (j : ℕ) :
    iid ι j (mark B (mark B f)) ≤ portion B^2*iid ι j f := by
  rw [← Law.mul]
  exact (iid ι j).mono (twice c B)

lemma mark_three (c : Antitone f) (B : Finset ι) (j : ℕ) :
    iid ι j (mark B (mark B (mark B f))) ≤ portion B^3*iid ι j f := by
  rw [← Law.mul,show portion B^3 = portion B*portion B^2 by ring]
  exact (iid ι j).mono fun S => mark_le c B S (sq_nonneg _) _ (twice c B)

end Draws

end

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

def unitP (G : Type) [Fintype G] := (orderR G)⁻¹

def localP (g x : G) := portion (forbid g x)

def voidP (g : G) (j : ℕ) := iid G j (freeAt g)

def visits (g : G) (j : ℕ) (x : G) := hit j (forbid g x) (freeAt g)

structure SplitGraph (g : G) : Prop where
  free : ∀ x : G, x*x ≠ g
  triangle : ∀ x : G, ∀ u ∈ forbid g x, ∀ v ∈ forbid g x, u ∉ forbid g v
  degree : ∀ x, localP g x ≤ 2*unitP G
  mean : fair G (localP g) = 3/2 * unitP G
  square : fair G (fun x => (localP g x)^2) = 5/2 * unitP G^2

lemma tiny_pos (G : Type) [Fintype G] [Nonempty G] : 0 < unitP G :=
  inv_pos.mpr (order_pos G)

lemma local_nn (g x : G) : 0 ≤ localP g x := portion_nn _

lemma void_nn (g : G) (j : ℕ) : 0 ≤ voidP g j := positive _ (free_nonneg g)

lemma visit_nn (g x : G) (j : ℕ) : 0 ≤ visits g j x := hit_nn _ _ (free_nonneg g)

lemma void_down (g : G) (j : ℕ) : voidP g (j+1) ≤ voidP g j := by
  rw [voidP, iid_more]
  apply (iid G j).mono
  intro S
  simpa only [Law.const] using (fair G).mono
    (g := fun _ => freeAt g S)
    (f := fun x => freeAt g (insert x S)) (fun x => free_anti g (subset_insert ..))

lemma SplitGraph.append (d : SplitGraph g) (x : G) (j : ℕ) :
    iid G j (fun S => freeAt g (insert x S)) = voidP g j - visits g j x := by
  rw [voidP, visits,hit,←Law.sub]
  apply (iid G j).congr
  intro S
  rw [void_insert (d.free x), flag_not]
  ring

lemma SplitGraph.recursion (d : SplitGraph g) (j : ℕ) :
    voidP g (j+1) = voidP g j - fair G (visits g j) := by
  rw [voidP, iid_more,show oneMore (freeAt g) =
    (fun S => fair G fun x => freeAt g (insert x S)) by rfl,Law.swap']
  simp only [d.append,Law.sub,Law.const]

end Draws

end

end Bases
