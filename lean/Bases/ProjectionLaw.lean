import Bases.Inspect
import Bases.Independence

/-!
# Reading every threshold from the two rows

The row event at any lower level has exactly the desired marginal law.
The product series also describes tests of the full table.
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

variable {s : Scheme} {m k : ℕ} {r : Rule}

def rowEvent (r : Rule) (k : ℕ) (T : Scores G) := missing k (T r)

lemma on_sample (le : k ≤ h) (S : Finset G) :
    rowEvent r k (measured univ h S) = defects r k S := by
  ext g
  simp [rowEvent,measured,missing,defects,not_lt.mpr le]

omit [Group G] in
lemma on_model (le : k ≤ h) (v : G → ℕ) :
    rowEvent r k (diagonalRead univ h v) = missing k v := by
  ext g
  simp [rowEvent,diagonalRead,missing,not_lt.mpr le]

lemma real_law (le : k ≤ h) (s : Scheme) (m : ℕ) (p : ℝ) (r : Rule) :
    (realTable (univ : Finset G) s m h p).map (rowEvent r k) = actual G r s m k p := by
  apply Law.ext
  intro f
  simp only [realTable,Law.map_apply,actual,on_sample le]

theorem ideal_sum (hp : 0 ≤ p) (h : ℕ) {F : Scores G → ℝ} (hf : Test F) :
    HasSum (fun z : Finset G → ℕ =>
      (∏ U, mass (cellMass p U) (z U)) * F (diagonalRead univ h (∑ U, mask U (z U))))
      (idealTable univ h p F) := by
  rw [idealTable,Law.map_apply,coupled_blocks G h hp _ (diagonal_stable univ h F),powerset_univ]
  exact uncapped id (fun U => sum_nonneg fun i _ => pow_nonneg hp _)
    (diagonal_stable univ h F) (fun _ => (hf _).1)

lemma ideal_law (le : k ≤ h) (hp : 0 ≤ p) (r : Rule) :
    (idealTable (univ : Finset G) h p).map (rowEvent r k) = reference G k p := by
  apply Law.ext
  intro f
  rw [Law.map_apply]
  -- Reduce a signed test to the positive and negative parts.
  let a := fun S => max (f S) 0
  let b := fun S => max (-f S) 0
  have nz (t : Finset G → ℝ) (nt : ∀ S, 0 ≤ t S) :
      idealTable univ h p (fun w => t (rowEvent r k w)) = reference G k p t := by
    rw [idealTable,Law.map_apply,coupled_blocks G h hp _
      (diagonal_stable univ h (fun w => t (rowEvent r k w))),powerset_univ]
    have y := uncapped (v := cellMass p) id (fun U => sum_nonneg fun i _ => pow_nonneg hp _)
      (diagonal_stable univ h (fun (w : Scores G) => t (rowEvent r k w))) (fun _ => nt _)
    simp only [on_model le] at y ⊢
    exact y.unique (reference_hasSum hp k t nt)
  have u : f = fun S => a S - b S := by
    funext S
    unfold a b
    grind
  rw [u, Law.sub, Law.sub,nz a (fun _ => le_max_right _ _),nz b (fun _ => le_max_right _ _)]

theorem variation_projection (le : k ≤ h) (hp : 0 ≤ p) (r : Rule) (s : Scheme) (m : ℕ) :
    TV (actual G r s m k p) (reference G k p) ≤
      TV (realTable (univ : Finset G) s m h p) (idealTable univ h p) := by
  rw [← real_law le,← ideal_law le hp r]
  exact TV_map ..

def discrepancy (h : ℕ) (S : Finset G) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ h ∧ defects .deletion k S ≠ defects .matching k S

omit [Fintype G] [Group G] in
def offDiag (T : Scores G) := T .deletion ≠ T .matching

theorem simultaneous_agreement (G : Type) [Group G] [Fintype G]
    (s : Scheme) (m h : ℕ) (p : ℝ) :
    sample G s m p (fun S => flag (discrepancy h S)) ≤
      TV (realTable (univ : Finset G) s m h p) (idealTable univ h p) := by
  have a := (Test.flag offDiag).bound (realTable (univ : Finset G) s m h p) (idealTable univ h p)
  have z : idealTable (univ : Finset G) h p (fun t => flag (offDiag t)) = 0 :=
    by rw [idealTable, Law.map_apply];exact Law.fixed _ fun _ => flag_no (fun q => q rfl)
  rw [z, sub_zero, realTable, Law.map_apply] at a
  refine le_trans ((sample G s m p).mono ?_) ((le_abs_self _).trans a)
  intro S
  apply flag_mono
  rintro ⟨k,_,v,w⟩ x
  exact w ((on_sample v S).symm.trans ((congrArg (missing k) x).trans (on_sample v S)))

end Profile
end Bases
