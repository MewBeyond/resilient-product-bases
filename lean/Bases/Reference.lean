import Bases.Defects
import Bases.Means
import Bases.Projection

/-!
# The coupled reference and its projections

One can project to a single label or a pair before merging cells. In the actual
selection model, failure is a decreasing function of the selected vertices.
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

def coupled (G : Type) [Group G] [Fintype G] (h : ℕ) (p : ℝ) :=
  Switch.model (@reps G _ _) h p (pool univ)

def cellMass (p : ℝ) (U : Finset G) :=
  ∑ e ∈ pool univ with labels e = U, p^e.card

theorem coupled_blocks (G : Type) [Group G] [Fintype G] (h : ℕ) (hp : 0 ≤ p) :
    Agree univ h (coupled G h p)
      (∑ U ∈ (univ : Finset G).powerset, mark h U (cellMass p U)) :=
  agree_group hp _ _ _ _

lemma cellMass_single (p : ℝ) (g : G) : cellMass p {g} = exclusive p g := by
  have t : ((pool univ).filter fun e => labels e = {g}) = solo g := by
    ext e
    rw [mem_filter]
    exact ⟨fun a => solo_iff.mpr a.2,
      fun he => ⟨reps_sub (mem_univ _) (mem_filter.mp he).1,solo_iff.mp he⟩⟩
  rw [cellMass,t]
  exact private_sum ..

lemma cellMass_pair (p : ℝ) (a : y ∈ peers g) : cellMass p {g,y} = common p g := by
  have t : ((pool univ).filter fun e => labels e = {g,y}) = links g y := by
    ext e
    rw [mem_filter]
    constructor
    · rintro ⟨_,h⟩
      rw [links,mem_inter,← mem_labels,← mem_labels,h]
      simp
    · intro he
      exact ⟨reps_sub (mem_univ _) (mem_inter.mp he).1,links_labels (mem_peers.mp a).1.symm he⟩
  rw [cellMass,t]
  exact shared_sum a _

lemma cellMass_other {U : Finset G} (p : ℝ)
    (a : ∀ g, U ≠ {g}) (b : ∀ g y, y ∈ peers g → U ≠ {g,y}) :
    cellMass p U = 0 := by
  apply sum_eq_zero
  intro e he
  obtain ⟨t,rfl⟩ := mem_filter.mp he
  obtain ⟨x,z,u,v⟩ := multiple_labels t
  by_cases k : z = x
  · subst z
    exact (a x (by simpa using u)).elim
  exact (b _ _ (mem_peers.mpr ⟨k,v⟩) u).elim

lemma pool_mono {S : Finset G} (e : K ⊆ S) : pool K ⊆ pool S :=
  fun _ h => by
    obtain ⟨i,hi,t⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,e hi,t⟩

lemma coupled_local (h : ℕ) (p : ℝ) (K : Finset G) :
    Agree K h (coupled G h p) (Switch.model reps h p (pool K)) :=
  agree_omit _ _ _ (pool_mono (subset_univ _)) fun _ _ e _ hi t => e (reps_sub hi t)

lemma coupled_single (hp : 0 ≤ p) (g : G) (h : ℕ) :
    Agree {g} h (coupled G h p) (mark h {g} (mu p g)) := by
  apply (coupled_local _ _ _).trans
  rw [show pool {g} = reps g by simp [pool],mu_sum]
  refine agree_cell hp fun e he i hi => ?_
  obtain rfl := mem_singleton.mp hi
  exact iff_of_true he hi

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

def overlap (p : ℝ) (g y : G) := ∑ e ∈ links g y, p^e.card

lemma overlap_symm (p : ℝ) (g y : G) : overlap p g y = overlap p y g := by
  rw [overlap,links,inter_comm]; rfl

lemma overlap_zero (p : ℝ) (a : y ∉ orbit g) : overlap p g y = 0 := by
  apply sum_eq_zero
  intro e he
  obtain ⟨hg,hy⟩ := mem_inter.mp he
  exact (a (common_orbit hg hy)).elim

lemma overlap_nn (hp : 0 ≤ p) (g y : G) : 0 ≤ overlap p g y :=
  sum_nonneg fun _ _ => pow_nonneg hp _

lemma overlap_le (hp : 0 ≤ p) (g y : G) : overlap p g y ≤ mu p g := by
  rw [mu_sum]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => pow_nonneg hp _

def pairLaw (h : ℕ) (g y : G) (m n u : ℝ) :=
  mark h {g,y} u + (mark h {g} (m-u) + mark h {y} (n-u))

lemma agree_private (hp : 0 ≤ p) (g y : G) (h : ℕ) :
    Agree {g,y} h (Switch.model reps h p (reps g \ links g y))
      (mark h {g} (mu p g - overlap p g y)) := by
  rw [mu_sum,overlap,← sum_sdiff_eq_sub (show links g y ⊆ reps g from inter_subset_left)]
  refine agree_cell hp fun e he i hi => ?_
  obtain ⟨hg,t⟩ := mem_sdiff.mp he
  rw [mem_singleton]
  exact ⟨fun hi' => (mem_insert.mp hi).resolve_right
    (fun b => t (mem_inter.mpr ⟨hg,by rwa [← mem_singleton.mp b]⟩)),by rintro rfl; exact hg⟩

lemma model_partition (p : ℝ) (g y : G) (h : ℕ) :
    Switch.model reps h p (pool {g,y}) = Switch.model reps h p (links g y) +
      (Switch.model reps h p (reps g \ links g y) + Switch.model reps h p (reps y \ links y g)) := by
  have t : pool {g,y} = links g y ∪ ((reps g \ links g y) ∪ (reps y \ links y g)) := by
    ext e
    simp only [pool,mem_biUnion,mem_insert,mem_singleton,links,mem_union,mem_sdiff,mem_inter]
    grind
  have a : Disjoint (links g y) ((reps g \ links g y) ∪ (reps y \ links y g)) := by
    rw [links,links,inter_comm (reps y)]
    exact disjoint_left.mpr fun i hi h => (mem_union.mp h).elim
      (fun e => (mem_sdiff.mp e).2 hi) (fun e => (mem_sdiff.mp e).2 hi)
  have b : Disjoint (reps g \ links g y) (reps y \ links y g) :=
    disjoint_left.mpr fun i hi h => (mem_sdiff.mp hi).2
      (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp h).1⟩)
  unfold Switch.model
  rw [t,sum_union a,sum_union b]

lemma coupled_pair (hp : 0 ≤ p) (g y : G) (h : ℕ) :
    Agree {g,y} h (coupled G h p) (pairLaw h g y (mu p g) (mu p y) (overlap p g y)) := by
  apply (coupled_local h p {g,y}).trans
  rw [model_partition,pairLaw]
  apply Agree.add
  · apply agree_cell hp
    intro e he i hi
    exact iff_of_true (by
      obtain ⟨a,b⟩ := mem_inter.mp he
      rcases mem_insert.mp hi with rfl | t
      · exact a
      · rwa [mem_singleton.mp t]) hi
  apply (agree_private hp g y h).add
  rw [pair_comm,overlap_symm p g]
  exact agree_private hp y g h

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

def reference (G : Type) [Group G] [Fintype G] (h : ℕ) (p : ℝ) : Law (Finset G) :=
  (coupled G h p).map (missing h)

def defects (r : Rule) (h : ℕ) (S : Finset G) :=
  missing h (fun g => score r (active (reps g) S))

def observed (G : Type) [Group G] [Fintype G] (r : Rule) (h : ℕ) (p : ℝ) :=
  (draw G p).map (defects r h)

lemma defects_anti (r : Rule) (h : ℕ) : Antitone (@defects G _ _ r h) := by
  intro S T e
  refine missing_anti h (fun i => score_mono r ?_)
  intro a ha
  obtain ⟨ha,u⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,u.trans e⟩

lemma observed_assoc (G : Type) [Group G] [Fintype G] (r : Rule) (h : ℕ) (hp : Chance p) :
    (observed G r h p).Associated := by
  intro f g hf hg
  exact (harris (fun _ : G => hp) univ).anti (hf.comp_antitone (defects_anti r h))
    (hg.comp_antitone (defects_anti r h))

omit [Group G] [Fintype G] in
lemma step_assoc (r : G → Edges G) (p : ℝ) (h : ℕ) (e : Finset G) :
    (Switch.step p h r e).Associated := by
  apply (Law.chain _).map
  intro a b hab i
  unfold tag
  split
  · exact hab
  · exact le_rfl

lemma coupled_assoc (G : Type) [Group G] [Fintype G] (p : ℝ) (h : ℕ) :
    (coupled G h p).Associated := by
  unfold coupled Switch.model
  apply Law.assoc_sum
  exact fun _ _ => step_assoc _ _ _ _

lemma reference_assoc (G : Type) [Group G] [Fintype G] (p : ℝ) (h : ℕ) :
    (reference G h p).Associated := by
  intro f g hf hg
  exact (coupled_assoc G p h).anti (hf.comp_antitone (missing_anti h))
    (hg.comp_antitone (missing_anti h))

lemma observed_joint (p : ℝ) (r : Rule) (h : ℕ) (K : Finset G) :
    joint (observed G r h p) K = Switch.chance r reps K h p (pool K) 0 := by
  rw [joint,observed,Law.map_apply,Switch.chance]
  refine (draw G p).congr fun S => ?_
  rw [defects,short_missing,Switch.test,add_zero]
  apply Stable.short
  intro i hi
  rw [costs,inter_eq_right.mpr (reps_sub hi)]

lemma reference_joint (p : ℝ) (h : ℕ) (K : Finset G) :
    joint (reference G h p) K =
      Switch.model reps h p (pool K) (fun y => Switch.short K h (y+0)) := by
  rw [reference,joint_map]
  simp only [add_zero]
  exact coupled_local _ _ _ _ (Stable.short _ _)

lemma reference_marg (hp : 0 ≤ p) (h : ℕ) (g : G) :
    marg (reference G h p) g = failure h p g := by
  rw [marg,reference,joint_map,coupled_single hp g h _ (Stable.short _ _)]
  simp only [mark,Law.map_apply,Switch.short,mem_singleton,forall_eq,mask,if_true]
  exact pois_low (mu_nn hp _) le_rfl

end

end Bases
