import Bases.Expectation

/-!
# Covers, packings and additivity on isolated supports

The two scores are monotone. The switch needs additivity only when the new support
is disjoint from all other active supports, so odd cycles are allowed.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

/-! Vertex covers and disjoint packings. Empty supports are ignored by covers.
All supports used in the product problem are nonempty. -/

abbrev Edges (α : Type) := Finset (Finset α)

variable {α : Type} {A B : Edges α} {e : Finset α}

def Hits (A : Edges α) (D : Finset α) : Prop :=
  ∀ f ∈ A, f.Nonempty → ¬ Disjoint f D

lemma hits_exist (A : Edges α) : ∃ n : ℕ, ∃ D : Finset α, D.card = n ∧ Hits A D := by
  refine ⟨_,A.biUnion id,rfl,?_⟩
  rintro f hf ⟨i,hi⟩
  exact not_disjoint_iff.mpr ⟨i,hi,mem_biUnion.mpr ⟨f,hf,hi⟩⟩

def cover (A : Edges α) := Nat.find (hits_exist A)

lemma cover_spec (A : Edges α) : ∃ D, D.card = cover A ∧ Hits A D :=
  Nat.find_spec (hits_exist A)

lemma cover_le {D : Finset α} (h : Hits A D) : cover A ≤ D.card :=
  Nat.find_min' (hits_exist A) ⟨D,rfl,h⟩

lemma cover_mono (h : A ⊆ B) : cover A ≤ cover B := by
  obtain ⟨D,hd,hD⟩ := cover_spec B
  exact (cover_le (D := D) fun f hf => hD _ (h hf)).trans_eq hd

lemma cover_insert (he : e.Nonempty) (hi : ∀ f ∈ A, Disjoint e f) :
    cover (insert e A) = cover A + 1 := by
  apply le_antisymm
  · obtain ⟨D,hd,hD⟩ := cover_spec A
    obtain ⟨i,hi⟩ := he
    refine (cover_le (D := insert i D) ?_).trans ((card_insert_le ..).trans_eq (by rw [hd]))
    intro f hf hn
    rcases mem_insert.mp hf with rfl|ha
    · exact not_disjoint_iff.mpr ⟨i,hi,mem_insert_self ..⟩
    · exact fun q => hD f ha hn (q.mono_right (subset_insert ..))
  · obtain ⟨D,hd,hD⟩ := cover_spec (insert e A)
    obtain ⟨i,hie,hid⟩ := not_disjoint_iff.mp (hD e (mem_insert_self ..) he)
    rw [← hd,← card_erase_add_one hid]
    apply Nat.add_le_add_right
    apply cover_le
    intro f hf hn
    obtain ⟨j,hj,hjd⟩ := not_disjoint_iff.mp (hD f (mem_insert_of_mem hf) hn)
    exact not_disjoint_iff.mpr ⟨j,hj,mem_erase.mpr ⟨fun t =>
      disjoint_left.mp (hi f hf) hie (t ▸ hj),hjd⟩⟩

def packing (A : Edges α) : ℕ :=
  (A.powerset.filter fun U : Edges α => (U : Set (Finset α)).PairwiseDisjoint id).sup card

lemma packing_spec (A : Edges α) :
    ∃ U ⊆ A, (U : Set (Finset α)).PairwiseDisjoint id ∧ U.card = packing A := by
  unfold packing
  generalize hs : (A.powerset.filter fun U : Edges α => (U : Set (Finset α)).PairwiseDisjoint id) = s
  obtain ⟨U,hu,h⟩ := s.exists_mem_eq_sup (by rw [← hs]; exact ⟨∅,by simp⟩) card
  rw [← hs,mem_filter,mem_powerset] at hu
  exact ⟨U,hu.1,hu.2,h.symm⟩

lemma packing_le (h : A ⊆ B) (q : (A : Set (Finset α)).PairwiseDisjoint id) :
    A.card ≤ packing B := by unfold packing; exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr h,q⟩)

lemma packing_mono (h : A ⊆ B) : packing A ≤ packing B := by
  obtain ⟨U,hu,hv,hw⟩ := packing_spec A
  exact hw.symm.trans_le (packing_le (hu.trans h) hv)

lemma packing_insert (he : e.Nonempty) (hi : ∀ f ∈ A, Disjoint e f) :
    packing (insert e A) = packing A + 1 := by
  apply le_antisymm
  · obtain ⟨U,hu,hv,hw⟩ := packing_spec (insert e A)
    have hb : U.erase e ⊆ A := by
      intro f hf
      exact (mem_insert.mp (hu (mem_of_mem_erase hf))).resolve_left (ne_of_mem_erase hf)
    have h1 := packing_le hb (hv.subset (coe_subset.mpr (erase_subset ..)))
    rw [card_erase_eq_ite] at h1
    split at h1 <;> omega
  · obtain ⟨U,hu,hv,hw⟩ := packing_spec A
    have hn : e ∉ U := fun h => (not_disjoint_iff.mpr (by
      obtain ⟨i,hi⟩ := he; exact ⟨i,hi,hi⟩)) (hi _ (hu h))
    rw [← hw,← card_insert_of_notMem hn]
    apply packing_le (insert_subset_insert e hu)
    rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem (show e ∉ (U : Set (Finset α)) from hn)]
    exact ⟨hv,fun f hf => hi _ (hu hf)⟩

end

section

variable {α ι : Type}

inductive Rule
| deletion
| matching
deriving DecidableEq

def score (r : Rule) (A : Edges α) : ℕ :=
  match r with
  | .deletion => cover A
  | .matching => packing A

lemma score_mono {A B : Edges α} (r : Rule) (h : A ⊆ B) : score r A ≤ score r B := by
  cases r
  · exact cover_mono h
  · exact packing_mono h

lemma score_insert {A : Edges α} {e : Finset α} (r : Rule)
    (he : e.Nonempty) (hi : ∀ f ∈ A, Disjoint e f) :
    score r (insert e A) = score r A + 1 := by
  cases r
  · exact cover_insert he hi
  · exact packing_insert he hi

@[simp] lemma score_empty (r : Rule) : score r (∅ : Edges α) = 0 := by
  cases r
  · exact Nat.eq_zero_of_le_zero (cover_le (D := ∅) (by simp [Hits]))
  · obtain ⟨U,h,_,e⟩ := packing_spec (∅ : Edges α)
    rw [subset_empty.mp h,card_empty] at e
    exact e.symm

lemma score_pos (r : Rule) {A : Edges α} {e : Finset α} (h : e ∈ A) (he : e.Nonempty) :
    1 ≤ score r A := by
  have hm := score_mono r (singleton_subset_iff.mpr h)
  rw [show ({e} : Edges α) = insert e ∅ by rfl,score_insert r he (by simp),score_empty] at hm
  exact hm

def active (A : Edges α) (S : Finset α) := A.filter fun e => e ⊆ S

def costs (r : Rule) (R : ι → Edges α) (A : Edges α) (S : Finset α) : ι → ℕ :=
  fun i => score r (active (A ∩ R i) S)

def tag (R : ι → Edges α) (e : Finset α) (j : ℕ) : ι → ℕ :=
  fun i => if e ∈ R i then j else 0

variable {r : Rule} {R : ι → Edges α} {A B : Edges α} {S T e : Finset α}

lemma costs_mono (h : A ⊆ B) (g : S ⊆ T) : costs r R A S ≤ costs r R B T := by
  intro i
  exact score_mono r fun f u => by
    obtain ⟨hf,hf'⟩ := mem_filter.mp u
    obtain ⟨hh,hg⟩ := mem_inter.mp hf
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨h hh,hg⟩,hf'.trans g⟩

lemma costs_off (r : Rule) (R : ι → Edges α) (A : Edges α) (h : ¬e ⊆ S) :
    costs r R (insert e A) S = costs r R A S := by
  funext i
  unfold costs
  congr 1
  ext f
  by_cases u : f = e <;> simp [u,active,h]

lemma costs_on (r : Rule) (R : ι → Edges α) (he : e.Nonempty) (h : e ⊆ S)
    (iso : ∀ f ∈ A, f ⊆ S → Disjoint e f) :
    costs r R (insert e A) S = costs r R A S + tag R e 1 := by
  funext i
  simp only [Pi.add_apply,costs,tag]
  by_cases ha : e ∈ R i
  · rw [if_pos ha,show active (insert e A ∩ R i) S = insert e (active (A ∩ R i) S) by
      ext f; by_cases u : f = e <;> simp [active,u,h,ha]]
    apply score_insert r he
    intro f hf
    simp only [active,mem_filter,mem_inter] at hf
    exact iso _ hf.1.1 hf.2
  · rw [if_neg ha,add_zero,show insert e A ∩ R i = A ∩ R i by
      ext f; by_cases u : f = e <;> simp [u,ha]]

end

section

namespace Switch

variable {α ι : Type} {p : ℝ} {h : ℕ}
variable {A : Edges α} {e S : Finset α} {r : Rule} {R : ι → Edges α} {K : Finset ι} {v : ι → ℕ}

def short (K : Finset ι) (h : ℕ) (x : ι → ℕ) := flag (∀ i ∈ K, x i < h)

lemma short_le (K : Finset ι) (h : ℕ) : Antitone (short K h) := by
  intro x y hxy
  exact flag_mono fun H i hi => lt_of_le_of_lt (hxy i) (H i hi)

def test (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ)
    (A : Edges α) (v : ι → ℕ) (S : Finset α) := short K h (costs r R A S + v)

lemma test_mono {B : Edges α} {w : ι → ℕ} {T : Finset α}
    (ab : A ⊆ B) (st : S ⊆ T) (vw : v ≤ w) :
    test r R K h B w T ≤ test r R K h A v S :=
  short_le K h (fun i => Nat.add_le_add (costs_mono ab st i) (vw i))

lemma test_anti (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ) (A : Edges α) (v : ι → ℕ) :
    Antitone (test r R K h A v) :=
  fun _ _ h => test_mono Subset.rfl h le_rfl

def near (A : Edges α) (e : Finset α) := A.filter fun f => ¬ Disjoint e f

def forced (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ)
    (A : Edges α) (v : ι → ℕ) (e S : Finset α) :=
  test r R K h (insert e A) v (e ∪ S) - test r R K h A v (e ∪ S)

lemma no_touch (ha : ∀ f ∈ near A e, ¬f \ e ⊆ S) :
    active A (e ∪ S) = active A S ∧ ∀ f ∈ A, f ⊆ e ∪ S → Disjoint e f := by
  have iso (f : Finset α) (hf : f ∈ A) (he : f ⊆ e ∪ S) : Disjoint e f := by
    by_contra hx
    apply ha f (mem_filter.mpr ⟨hf,hx⟩)
    intro i hi
    exact (mem_union.mp (he (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  refine ⟨?_,iso⟩
  ext f
  simp only [active,mem_filter]
  refine ⟨fun ⟨hf,ht⟩ => ⟨hf,?_⟩, fun ⟨hf,ht⟩ => ⟨hf,ht.trans subset_union_right⟩⟩
  intro i hi
  exact (mem_union.mp (ht hi)).resolve_left fun u => disjoint_left.mp (iso f hf ht) u hi

lemma forced_free (he : e.Nonempty) (ha : ∀ f ∈ near A e, ¬ f \ e ⊆ S) :
    forced r R K h A v e S =
      test r R K h A (tag R e 1 + v) S - test r R K h A v S := by
  have hc : costs r R A (e ∪ S) = costs r R A S := by
    funext i
    unfold costs
    exact congrArg _ (no_touch (A := A ∩ R i) fun f hf =>
      ha f (mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩)).1
  unfold forced test
  rw [costs_on _ _ he subset_union_left (no_touch ha).2,hc,add_assoc]

end Switch

end

end Bases
