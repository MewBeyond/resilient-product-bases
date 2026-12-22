import Bases.Divergence

/-!
# Safety events and factorization over classes

The block product follows from disjoint pools of supports. Safety on a whole
class is a joint event in the coupled model.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

def clear (P : Law (Finset ι)) (K : Finset ι) :=
  P (fun S => flag (Disjoint S K))

lemma clear_empty (P : Law (Finset ι)) : clear P ∅ = 1 := by simp [clear]

lemma clear_univ [Fintype ι] (P : Law (Finset ι)) : clear P univ = survive P := by
  exact P.congr fun S => congrArg flag (by simp [disjoint_right,eq_empty_iff_forall_notMem])

lemma clear_ok (P : Law (Finset ι)) (K : Finset ι) : Chance (clear P K) := (Test.flag _).eval _

lemma clear_change (P Q : Law (Finset ι)) (K : Finset ι) :
    |clear P K-clear Q K| ≤ TV P Q := (Test.flag _).bound _ _

lemma clear_add (P : Law (Finset ι)) (i : ι) (K : Finset ι) :
    clear P K - marg P i ≤ clear P (insert i K) := by
  rw [marg_bit,clear,clear,← Law.sub]
  apply P.mono
  intro S
  by_cases e : i ∈ S
  · simpa [bit,e,disjoint_insert_right,sub_nonpos] using flag_le (Disjoint S K)
  · simp [bit,e,disjoint_insert_right]

lemma clear_union (P : Law (Finset ι)) (K H : Finset ι) :
    |clear P (K∪H)-clear P K| ≤ ∑ i ∈ H, marg P i := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert i H hi ih =>
    rw [sum_insert hi,union_insert]
    apply (abs_sub_le _ (clear P (K∪H)) _).trans
    apply add_le_add _ ih
    have t : clear P (insert i (K∪H)) ≤ clear P (K∪H) :=
      P.mono fun _ => flag_mono fun h => disjoint_of_subset_right (subset_insert ..) h
    rw [abs_of_nonpos (sub_nonpos.mpr t)]
    linarith [clear_add P i (K∪H)]

def safe (K : Finset ι) (h : ℕ) (x : ι → ℕ) := flag (∀ i ∈ K, h ≤ x i)

lemma safe_stable (K : Finset ι) (h : ℕ) : Stable K h (safe K h) := by
  intro x y e
  apply congrArg flag
  exact propext (forall_congr' fun i => forall_congr' fun hi => by have := e i hi; omega)

lemma clear_map [Fintype ι] (P : Law (ι → ℕ)) (h : ℕ) (K : Finset ι) :
    clear (P.map (missing h)) K = P (safe K h) := by
  rw [clear,Law.map_apply]
  refine P.congr fun S => congrArg flag ?_
  simp [disjoint_right,missing]

lemma safe_union (x : ι → ℕ) (h : ℕ) (K H : Finset ι) :
    safe (K∪H) h x = safe K h x * safe H h x := by
  unfold safe
  rw [← flag_and]
  exact congrArg flag (propext forall_mem_union)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {J : Finset G}

lemma reference_clear (K : Finset G) (p : ℝ) (h : ℕ) :
    clear (reference G h p) K = Switch.model reps h p (pool K) (safe K h) := by
  rw [reference,clear_map]
  exact coupled_local h p K _ (safe_stable K h)

lemma pool_disjoint (e : ∀ g ∈ K, ∀ y ∈ J, y ∉ orbit g) : Disjoint (pool K) (pool J) := by
  apply disjoint_left.mpr
  intro s hs h'
  obtain ⟨g,hg,tg⟩ := mem_biUnion.mp hs
  obtain ⟨y,hy,ty⟩ := mem_biUnion.mp h'
  exact e g hg y hy (common_orbit tg ty)

lemma support_congr {f t : (G → ℕ) → ℝ} {A : Edges G}
    (e : Disjoint A (pool K)) (a : ∀ x, (∀ i ∈ K, x i = 0) → f x = t x) :
    Switch.model reps h p A f = Switch.model reps h p A t := by
  induction A using Finset.induction_on generalizing f t with
  | empty =>
    rw [Switch.model,sum_empty]
    exact a 0 (fun _ _ => rfl)
  | @insert v A hv ih =>
    obtain ⟨h1,h2⟩ := disjoint_insert_left.mp e
    unfold Switch.model
    rw [sum_insert hv,Law.conv,Law.conv,Switch.step,Law.map_apply,Law.map_apply]
    refine Law.congr _ fun j => ih h2 (f := fun x => f (tag reps v j + x))
      (t := fun x => t (tag reps v j + x)) ?_
    intro x hx
    refine a _ fun i hi => ?_
    have h3 : v ∉ reps i := fun q => h1 (reps_sub hi q)
    simp [tag,h3,hx i hi]

omit [Group G] [Fintype G] in
lemma safe_translate {y : G → ℕ} (e : ∀ i ∈ K, y i = 0) (x : G → ℕ) (h : ℕ) :
    safe K h (x+y) = safe K h x := by
  apply congrArg flag
  exact propext (forall_congr' fun i => forall_congr' fun hi => by simp [e i hi])

lemma block_independence (p : ℝ) (h : ℕ) (e : Disjoint (pool K) (pool J)) :
    clear (reference G h p) (K∪J) =
      clear (reference G h p) K * clear (reference G h p) J := by
  rw [reference_clear,reference_clear,reference_clear,
    show pool (K∪J) = pool K ∪ pool J by
      ext a; simp only [pool,mem_biUnion,mem_union]; grind]
  unfold Switch.model
  rw [sum_union e,Law.conv,← Law.mulR]
  apply support_congr e
  intro x hx
  rw [← Law.mul]
  apply support_congr e.symm
  intro y hy
  rw [safe_union,safe_translate hy,add_comm x,safe_translate hx]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

def classes (G : Type) [Group G] [Fintype G] := univ.image (@orbit G _ _)

lemma classes_cover (G : Type) [Group G] [Fintype G] :
    (classes G).biUnion id = (univ : Finset G) := by
  refine eq_univ_of_forall fun g => ?_
  exact mem_biUnion.mpr ⟨orbit g,mem_image_of_mem _ (mem_univ g),self_orbit g⟩

lemma classes_unique (a : K ∈ classes G) (t : g ∈ K) : K = orbit g := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  exact (orbit_eq t).symm

lemma class_product (p : ℝ) (h : ℕ) {S : Finset (Finset G)} (e : S ⊆ classes G) :
    clear (reference G h p) (S.biUnion id) =
      ∏ B ∈ S, clear (reference G h p) B := by
  induction S using Finset.induction_on with
  | empty => simp [clear_empty]
  | @insert B S hB ih =>
    obtain ⟨hb,hs⟩ := insert_subset_iff.mp e
    rw [biUnion_insert,id_eq,prod_insert hB,← ih hs]
    apply block_independence
    apply pool_disjoint
    intro g hg y hy t
    obtain ⟨C,hc,hy⟩ := mem_biUnion.mp hy
    have eq : B = C := (classes_unique hb hg).trans
      ((orbit_eq t).symm.trans (classes_unique (hs hc) hy).symm)
    exact hB (eq.symm ▸ hc)

theorem conjugacy_product (G : Type) [Group G] [Fintype G] (p : ℝ) (h : ℕ) :
    survive (reference G h p) =
      ∏ B ∈ classes G, coupled G h p (safe B h) := by
  have e := class_product p h (show classes G ⊆ classes G from Subset.rfl)
  rw [classes_cover,clear_univ] at e
  simpa only [reference,clear_map] using e

end

end Bases
