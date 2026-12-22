import Bases.Simultaneous

/-!
# An overflow observation

Retain up to a prescribed number of deficient coordinates, regardless of
the expected number. The zero budget is the survival experiment.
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

variable {r : Rule} {l : ℕ} {f : Option (Scores G) → ℝ} {J : Finset G}

/-- On the deletion channel we request only deletion scores. On the packing
channel both score rows are available. -/
def view (r : Rule) (z : Scores G) : Scores G :=
  match r with
  | .deletion => fun _ => z .deletion
  | .matching => z

/-- Overflow suppresses the labels and reports no data beyond the cutoff. -/
def record (r : Rule) (l h : ℕ) (z : Scores G) : Option (Scores G) :=
  if (missing h (z r)).card ≤ l then some (view r z) else none

def ask (r : Rule) (l h : ℕ) (f : Option (Scores G) → ℝ) (z : Scores G) :=
  f (record r l h z)

def below (r : Rule) (U : Finset G) (h : ℕ) (A : Edges G) (v : G → ℕ) (S : Finset G) :=
  missing h (readout U h A v S r)

lemma below_iff : g ∈ below r U h A v S ↔ g ∈ U ∧ costs r reps A S g + v g < h := by
  by_cases c : g ∈ U <;> simp [below,missing,readout,c]

lemma shrink {T : Finset G} {w : G → ℕ} (ab : A ⊆ B) (st : S ⊆ T) (vw : v ≤ w) :
    below r U h B w T ⊆ below r U h A v S := by
  intro i hi
  obtain ⟨j,u⟩ := below_iff.mp hi
  exact below_iff.mpr ⟨j, lt_of_le_of_lt (Nat.add_le_add (costs_mono ab st i) (vw _)) u⟩

def inside (J : Finset G) := (J ×ˢ J).image (fun z => z.1*z.2)

omit [Fintype G] in
lemma inside_prod {x y : G} (hx : x ∈ J) (hy : y ∈ J) : x*y ∈ inside J :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

omit [Fintype G] in
lemma inside_size (J : Finset G) : (inside J).card ≤ J.card^2 := by
  rw [sq,← card_product]
  exact card_image_le

lemma not_hit (he : e ⊆ J) (hg : g ∉ inside J) : e ∉ reps g := by
  intro h
  obtain ⟨x,y,rfl,rfl⟩ := reps_iff.mp h
  exact hg (inside_prod (he (by simp)) (he (by simp)))

/-- A necessary event for any of the observations in the replacement step
to carry information. The products of forced vertices are free. -/
def possible (r : Rule) (U : Finset G) (l h : ℕ) (A : Edges G)
    (J : Finset G) (v : G → ℕ) (S : Finset G) :=
  flag ((below r U h A v (J ∪ S) \ inside J).card ≤ l)

lemma possible_mono {w : G → ℕ} {T : Finset G} (ab : A ⊆ B)
    (vw : v ≤ w) (st : S ⊆ T) :
    possible r U l h A J v S ≤ possible r U l h B J w T :=
  flag_mono (fun q => (card_le_card (sdiff_subset_sdiff (shrink ab (union_subset_union
    Subset.rfl st) vw) Subset.rfl)).trans q)

lemma force_more (he : e ⊆ J) {T : Finset G} (st : e ∪ S ⊆ J ∪ T) :
    possible r U l h A e v S ≤ possible r U l h A J v T := by
  refine flag_mono fun b => le_trans (card_le_card ?_) b
  apply sdiff_subset_sdiff (shrink Subset.rfl st le_rfl)
  exact image_subset_image (product_subset_product he he)

lemma forced_low {w : G → ℕ} {T : Finset G} {D : Edges G}
    (st : T ⊆ e ∪ S)
    (dw : ∀ i, e ∉ reps i → D ∩ reps i = A ∩ reps i ∧ w i = v i) :
    below r U h A v (e ∪ S) \ inside e ⊆ below r U h D w T := by
  intro i hi
  obtain ⟨b,c⟩ := mem_sdiff.mp hi
  have t : i ∈ below r U h A v T := shrink Subset.rfl st le_rfl b
  obtain ⟨d,u⟩ := dw i (not_hit Subset.rfl c)
  simpa only [below_iff,costs,d,u] using t

lemma inert (out : ¬(below r U h A v (e ∪ S) \ inside e).card ≤ l)
    {w : G → ℕ} {T : Finset G} {D : Edges G}
    (st : T ⊆ e ∪ S)
    (dw : ∀ i, e ∉ reps i → D ∩ reps i = A ∩ reps i ∧ w i = v i) :
    localTest (ask r l h f) U h D w T = f none := by
  unfold localTest ask record
  rw [← below, if_neg (fun b => out ((card_le_card (forced_low st dw)).trans b))]

lemma active_change (hp : 0 ≤ p) (hh : 1 ≤ h) (he : e.Nonempty) (ea : e ∉ A)
    (hf : Test f) (r : Rule) (U : Finset G) (l : ℕ) (v : G → ℕ) (S : Finset G) :
    let F := ask r l h f
    |(localTest F U h A v S + p^e.card * variationAt F U h A v (e ∪ S) e) -
      step p h reps e (fun y => localTest F U h A (y+v) S)| ≤
      3 * ∑ i ∈ U, ∑ j ∈ U, costAt p h A v e {i,j} S * possible r U l h A e v S := by
  intro F
  by_cases a : (below r U h A v (e ∪ S) \ inside e).card ≤ l
  · simp only [possible,flag_yes a,mul_one]
    exact change_point hp hh he ea (hf.comp _) U v S
  have ins : localTest F U h (insert e A) v (e∪S) = f none := by
    refine inert a Subset.rfl fun i hi => ⟨?_,rfl⟩
    ext x
    by_cases hx : x = e
    · simp [hx,hi]
    simp [hx]
  have z : step p h reps e (fun y => localTest F U h A (y+v) S) = f none := by
    rw [step,Law.map_apply]
    apply Law.fixed
    intro i
    exact inert a subset_union_right (fun _ u => ⟨rfl,by simp [tag,u]⟩)
  have off (T : Finset G) (t : T ⊆ e ∪ S) : localTest F U h A v T = f none :=
    inert a t fun _ _ => ⟨rfl,rfl⟩
  simp only [variationAt,ins,z,off _ Subset.rfl,off S subset_union_right,possible,flag_no a,
    mul_zero,sub_self,abs_zero,add_zero, sum_const_zero,le_refl]

end Profile
end Bases
