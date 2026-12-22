import Bases.CoinOverflow

/-!
# Short certificates for changes of the overflow observation

Certify an overflow by any l+1 failed labels. Otherwise retain every deficient
label. If their active supports stay fixed, the observation stays fixed.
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

variable {r : Rule} {l : ℕ} {T : Finset G} {f : Option (Scores G) → ℝ}

def instrument (U : Finset G) (r : Rule) (l h : ℕ) (f : Option (Scores G) → ℝ)
    (S : Finset G) := value U h (ask r l h f) S

lemma mask_read (r : Rule) (h : ℕ) (a : S ⊆ T) (q : i ∉ U ∩ defects r h S) :
    measured U h T r i = h := by
  by_cases u : i ∈ U
  · have n : i ∉ defects r h T := fun k => q (mem_inter.mpr ⟨u,defects_anti r h a k⟩)
    simp only [defects,missing,mem_filter,mem_univ,true_and,not_lt] at n
    simp [measured,u,n]
  simp [measured,u]

lemma same_watched (a : S ⊆ T)
    (u : ∀ i ∈ U ∩ defects r h S, active (reps i) T = active (reps i) S) :
    view r (measured U h S) = view r (measured U h T) := by
  cases r with
  | deletion =>
    funext _ i
    change measured U h S .deletion i = measured U h T .deletion i
    by_cases q : i ∈ U ∩ defects .deletion h S
    · simp only [measured,u i q]
    rw [mask_read .deletion h Subset.rfl q,mask_read .deletion h a q]
  | matching =>
    funext j i
    change measured U h S j i = measured U h T j i
    by_cases q : i ∈ U ∩ defects .matching h S
    · simp only [measured,u i q]
    rw [masked Subset.rfl i q,masked a i q]

lemma extract (r : Rule) (h : ℕ) (S U : Finset G) :
    missing h (measured U h S r) = U ∩ defects r h S := by
  ext g
  by_cases v : g ∈ U <;> simp [missing,measured,defects,v]

/-- A certificate for an observation under further insertions. -/
structure Watch (U : Finset G) (r : Rule) (l h : ℕ) (S K : Finset G) : Prop where
  sub : K ⊆ U ∩ defects r h S
  width : K.card ≤ l+1
  cert : K = U ∩ defects r h S ∨ K.card = l+1

lemma watch (U : Finset G) (r : Rule) (l h : ℕ) (S : Finset G) :
    ∃ K, Watch U r l h S K := by
  rcases le_total (U ∩ defects r h S).card (l+1) with e|e
  · exact ⟨_,Subset.rfl,e,Or.inl rfl⟩
  obtain ⟨K,q,v⟩ := exists_subset_card_eq e
  exact ⟨K,q,v.le,Or.inr v⟩

lemma Watch.certify (u : Watch U r l h S K) (a : S ⊆ T)
    (t : ∀ i ∈ K, active (reps i) T = active (reps i) S) :
    instrument U r l h f T = instrument U r l h f S := by
  have x : K ⊆ U ∩ defects r h T := by
    intro i hi
    simpa only [mem_inter,defects,missing,mem_filter,t i hi] using u.sub hi
  unfold instrument value ask record
  rw [extract,extract]
  rcases u.cert with w|w
  · subst K
    rw [show U ∩ defects r h T = U ∩ defects r h S from
      Subset.antisymm (inter_subset_inter Subset.rfl (defects_anti _ _ a)) x,
      same_watched a t]
  have q : ¬(U ∩ defects r h T).card ≤ l := by have := card_le_card x;omega
  have v : ¬(U ∩ defects r h S).card ≤ l := by have := card_le_card u.sub;omega
  rw [if_neg q,if_neg v]

lemma Watch.idle {x : G} (u : Watch U r l h S K) (t : x ∉ exposed K S) :
    instrument U r l h f (insert x S) = instrument U r l h f S :=
  u.certify (subset_insert ..) (fun _ q => unexposed q t)

lemma Watch.paired {x y : G} (u : Watch U r l h S K)
    (a : x ∉ exposed K S) (b : y ∉ exposed K S) (t : y ∉ neighbors K x) :
    doubleChange (instrument U r l h f) S x y = 0 := by
  have c : y ∉ exposed K (insert x S) := by simp [exposed_insert,b,t]
  rw [doubleChange,u.certify ((subset_insert x S).trans (subset_insert y _))
    (fun _ q => (unexposed q c).trans (unexposed q a)),u.idle a,u.idle b]
  ring

end Profile
end Bases
