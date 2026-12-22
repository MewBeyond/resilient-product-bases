import Mathlib.Data.Fintype.Perm
import Bases.Reference

/-!
# The exact deletion and packing problems

The active supports are exactly the representations with both ends in the sample.
The last example certifies different covering and packing costs in a three-cycle.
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

def represented (S : Finset G) (g : G) := ∃ x ∈ S, ∃ y ∈ S, x*y = g
def full (S : Finset G) := ∀ g, represented S g
def resilient (S : Finset G) (h : ℕ) :=
  ∀ D ⊆ S, D.card < h → full (S \ D)

variable {S D e : Finset G}

lemma active_iff : e ∈ active (reps g) S ↔
    ∃ x ∈ S, ∃ y ∈ S, x*y = g ∧ e = {x,y} := by
  rw [active,mem_filter,reps_iff]
  constructor
  · rintro ⟨⟨x,y,rfl,rfl⟩,t⟩
    exact ⟨x,t (by simp),y,t (by simp),rfl,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl,rfl⟩
    exact ⟨⟨_,_,rfl,rfl⟩,insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩⟩

lemma removed_iff : ¬ represented (S \ D) g ↔ Hits (active (reps g) S) D := by
  constructor
  · intro t e he _ hd
    obtain ⟨x,hx,y,hy,rfl,rfl⟩ := active_iff.mp he
    exact t ⟨x,mem_sdiff.mpr ⟨hx,disjoint_left.mp hd (by simp)⟩,
      y,mem_sdiff.mpr ⟨hy,disjoint_left.mp hd (by simp)⟩,rfl⟩
  · rintro hh ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    obtain ⟨c,d⟩ := mem_sdiff.mp hy
    exact hh _ (active_iff.mpr ⟨_,a,_,c,rfl,rfl⟩) (insert_nonempty ..) (by simp [b,d])

lemma deletion_min (S : Finset G) (g : G) :
    IsLeast {n : ℕ | ∃ D ⊆ S, D.card = n ∧ ¬ represented (S \ D) g}
      (cover (active (reps g) S)) := by
  constructor
  · obtain ⟨D,hd,t⟩ := cover_spec (active (reps g) S)
    have q : Hits (active (reps g) S) (D∩S) := by
      intro e he ne
      obtain ⟨x,hx,u⟩ := not_disjoint_iff.mp (t _ he ne)
      exact not_disjoint_iff.mpr ⟨x,hx,mem_inter.mpr ⟨u,(mem_filter.mp he).2 hx⟩⟩
    exact ⟨_,inter_subset_right,le_antisymm ((card_le_card inter_subset_left).trans_eq hd)
      (cover_le q),removed_iff.mpr q⟩
  · rintro n ⟨D,_,rfl,hh⟩
    exact cover_le (removed_iff.mp hh)

lemma packing_max (S : Finset G) (g : G) :
    IsGreatest {n : ℕ | ∃ A ⊆ active (reps g) S, (A : Set (Finset G)).PairwiseDisjoint id ∧
        A.card = n} (packing (active (reps g) S)) := by
  refine ⟨packing_spec _,?_⟩
  rintro n ⟨A,ha,u,rfl⟩
  exact packing_le ha u

lemma deletion_exact (S : Finset G) (h : ℕ) :
    defects .deletion h S = ∅ ↔ resilient S h := by
  simp only [defects,missing,eq_empty_iff_forall_notMem,mem_filter,mem_univ,
    true_and,not_lt,score]
  constructor
  · intro t D hd hh g
    by_contra e
    exact hh.not_ge ((t g).trans ((deletion_min S g).2 ⟨D,hd,rfl,e⟩))
  · intro t g
    obtain ⟨D,hd,e,u⟩ := (deletion_min S g).1
    rw [← e]
    exact le_of_not_gt fun j => u (t D hd j g)

lemma one_exact (S : Finset G) (r : Rule) : defects r 1 S = ∅ ↔ full S := by
  simp only [defects,missing,eq_empty_iff_forall_notMem,mem_filter,mem_univ,true_and,not_lt]
  refine forall_congr' fun g => ?_
  constructor
  · intro u
    by_contra t
    have e : active (reps g) S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨x,hx,y,hy,v,_⟩ := active_iff.mp hf
      exact t ⟨_,hx,_,hy,v⟩
    rw [e,score_empty] at u
    omega
  · rintro ⟨x,hx,y,hy,v⟩
    exact score_pos r (active_iff.mpr ⟨_,hx,_,hy,v,rfl⟩) (insert_nonempty ..)

end

section

namespace Triangle

variable {α : Type} {a b c : α}

def edges (a b c : α) : Edges α := {{a,b},{b,c},{c,a}}

lemma contains {T : Finset α} (h : Hits (edges a b c) T) : a ∈ T ∨ b ∈ T := by
  have h' := h {a,b} (by simp [edges]) (by simp)
  simpa [or_iff_not_imp_left] using h'

lemma exact_cost (h : a ≠ b) (e : b ≠ c) (d : c ≠ a) :
    cover (edges a b c) = 2 ∧ packing (edges a b c) = 1 := by
  have hits : Hits (edges a b c) {a,b} := by
    intro f hf _
    simp only [edges,mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp
  obtain ⟨D,hd,hD⟩ := cover_spec (edges a b c)
  have low : 1 < D.card := by
    have x := contains hD
    have y := hD {b,c} (by simp [edges]) (by simp)
    have z := hD {c,a} (by simp [edges]) (by simp)
    simp only [disjoint_insert_left,disjoint_singleton_left,not_and,not_not] at y z
    rw [one_lt_card]
    rcases x with ha | hb
    · by_cases hb : b ∈ D
      · exact ⟨a,ha,b,hb,h⟩
      · exact ⟨c,y hb,a,ha,d⟩
    by_cases hc : c ∈ D
    · exact ⟨b,hb,c,hc,e⟩
    exact ⟨a,z hc,b,hb,h⟩
  obtain ⟨S,s,t,u⟩ := packing_spec (edges a b c)
  have up : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    by_contra hh
    have dh : Disjoint v w := t hv hw hh
    have iv := s hv
    have iw := s hw
    simp only [edges,mem_insert,mem_singleton] at iv iw
    rcases iv with rfl | rfl | rfl <;> rcases iw with rfl | rfl | rfl <;> simp at dh
  have high := cover_le hits
  rw [card_pair h] at high
  have one : 1 ≤ packing (edges a b c) :=
    score_pos .matching (e := {a,b}) (by simp [edges]) (by simp)
  omega

def vertices (a b c : α) : Finset α := {a,b,c}

lemma cycle {G : Type} [Group G] [Fintype G] {u v w : G}
    (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u)
    (x : u*v = v*w) (y : u*v = w*u) :
    active (reps (u*v)) (vertices u v w) = edges u v w := by
  ext e
  rw [vertices,active_iff]
  simp only [edges,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i, (rfl|rfl|rfl), j, (rfl|rfl|rfl), h, rfl⟩
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | solve
        | simp [hu,hw,hu.symm,hv.symm] at h
        | rw [x] at h; simp [hv.symm,hw.symm] at h
  · rintro (rfl|rfl|rfl)
    · exact ⟨u,by simp,v,by simp,rfl,rfl⟩
    · exact ⟨v,by simp,w,by simp,x.symm,rfl⟩
    · exact ⟨w,by simp,u,by simp,y.symm,rfl⟩

theorem transpositions :
    let u : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let v : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let w : Equiv.Perm (Fin 3) := Equiv.swap 2 0
    let E := active (reps (u*v)) (vertices u v w)
    cover E = 2 ∧ packing E = 1 := by
  intro u v w E
  have hu : u ≠ v := fun h => (by decide : (1 : Fin 3) ≠ 0) (Equiv.congr_fun h 0)
  have hv : v ≠ w := fun h => (by decide : (2 : Fin 3) ≠ 1) (Equiv.congr_fun h 1)
  have hw : w ≠ u := fun h => (by decide : (0 : Fin 3) ≠ 2) (Equiv.congr_fun h 2)
  have x : u*v = v*w := by ext i; fin_cases i <;> rfl
  have y : u*v = w*u := by ext i; fin_cases i <;> rfl
  have he : E = edges u v w := cycle hu hv hw x y
  rw [he]
  exact exact_cost hu hv hw

end Triangle

end

end Bases
