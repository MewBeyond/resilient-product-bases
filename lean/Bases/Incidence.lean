import Bases.SupportCost

/-!
# Product supports and conjugacy classes

A support is an unordered set of vertices. The two orientations may give
different products. Those products are conjugate.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

def reps (g : G) : Edges G := univ.image (fun x => {x, x⁻¹*g})
def pool (K : Finset G) : Edges G := K.biUnion reps

variable {g x y : G} {K : Finset G} {e : Finset G}

lemma reps_iff : e ∈ reps g ↔ ∃ u v : G, u*v = g ∧ e = {u,v} := by
  simp only [reps,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,_,mul_inv_cancel_left ..,rfl⟩
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨u,by rw [inv_mul_cancel_left]⟩

omit [Fintype G] [Group G] in
lemma pair_match {a b c d : G} (he : ({a,b} : Finset G) = {c,d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h (z : G) : z = a ∨ z = b ↔ z = c ∨ z = d := by
    simpa using Finset.ext_iff.mp he z
  have := (h a).mp (.inl rfl)
  have := (h b).mp (.inr rfl)
  have := (h c).mpr (.inl rfl)
  have := (h d).mpr (.inr rfl)
  grind

lemma reps_pair : ({x,y} : Finset G) ∈ reps g ↔ x*y = g ∨ y*x = g := by
  rw [reps_iff]
  constructor
  · rintro ⟨u,v,rfl,h⟩
    rcases pair_match h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (h|h)
    · exact ⟨_,_,h,rfl⟩
    · exact ⟨_,_,h,pair_comm ..⟩

lemma reps_sub (hg : g ∈ K) : reps g ⊆ pool K :=
  subset_biUnion_of_mem _ hg

lemma pool_shape (he : e ∈ pool K) : e.Nonempty ∧ e.card ≤ 2 := by
  obtain ⟨g,_,t⟩ := mem_biUnion.mp he
  obtain ⟨x,y,_,rfl⟩ := reps_iff.mp t
  exact ⟨insert_nonempty ..,card_le_two⟩

def incident (g x : G) : Edges G := {{x,x⁻¹*g},{x,g*x⁻¹}}

lemma incident_mem (he : e ∈ reps g) (hx : x ∈ e) : e ∈ incident g x := by
  obtain ⟨u,v,rfl,rfl⟩ := reps_iff.mp he
  rcases mem_insert.mp hx with rfl | ht
  · rw [incident,inv_mul_cancel_left]
    exact mem_insert_self ..
  · obtain rfl := mem_singleton.mp ht
    rw [incident,mul_inv_cancel_right]
    exact mem_insert.mpr (.inr (mem_singleton.mpr (pair_comm ..)))

lemma pool_degree (he : e ∈ pool K) : (Switch.near (pool K) e).card ≤ 4*K.card := by
  have hb : Switch.near (pool K) e ⊆ K.biUnion (fun g => e.biUnion (incident g)) := by
    intro f hf
    obtain ⟨ht,nd⟩ := mem_filter.mp hf
    obtain ⟨x,hx,hf⟩ := not_disjoint_iff.mp nd
    obtain ⟨g,hg,hh⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨x,hx,incident_mem hh hf⟩⟩
  rw [mul_comm]
  apply (card_le_card hb).trans
  refine card_biUnion_le_card_mul _ _ _ fun g _ => ?_
  have := (pool_shape he).2
  exact (card_biUnion_le_card_mul e (incident g) 2 fun _ _ => card_le_two).trans (by omega)

end

section

variable {G : Type} [Group G] [Fintype G]

def central (g : G) := univ.filter fun x => g*x = x*g
def roots (g : G) := univ.filter fun x => x*x = g
def orbit (g : G) := univ.image (fun x => x⁻¹*g*x)
def conjugators (g y : G) := univ.filter (fun x => x⁻¹*g*x = y)

variable {g y z x : G}

@[simp] lemma mem_central : x ∈ central g ↔ g*x = x*g := by simp [central]
@[simp] lemma mem_roots : x ∈ roots g ↔ x*x = g := by simp [roots]
lemma mem_orbit : y ∈ orbit g ↔ ∃ x, x⁻¹*g*x = y := by simp [orbit]
lemma mem_conjugators : x ∈ conjugators g y ↔ x⁻¹*g*x = y := by simp [conjugators]

lemma self_orbit (g : G) : g ∈ orbit g := mem_orbit.mpr ⟨1, by simp⟩
lemma self_central (g : G) : 1 ∈ central g := mem_central.mpr (by simp)
lemma central_pos (g : G) : 0 < (central g).card := card_pos.mpr ⟨_,self_central g⟩
lemma orbit_pos (g : G) : 0 < (orbit g).card := card_pos.mpr ⟨_,self_orbit g⟩
lemma roots_le (g : G) : (roots g).card ≤ (central g).card := by
  apply card_le_card
  intro x hx
  rw [mem_central,← mem_roots.mp hx,mul_assoc]

lemma sum_roots : ∑ g : G, (roots g).card = Fintype.card G := by
  exact (card_eq_sum_card_fiberwise (f := fun x : G => x*x) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)).symm.trans card_univ

lemma orbit_symm (h : y ∈ orbit g) : g ∈ orbit y := by
  obtain ⟨x,rfl⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨x⁻¹,by group⟩

lemma orbit_trans (a : y ∈ orbit g) (b : z ∈ orbit y) : z ∈ orbit g := by
  obtain ⟨v,rfl⟩ := mem_orbit.mp b
  obtain ⟨u,rfl⟩ := mem_orbit.mp a
  exact mem_orbit.mpr ⟨u*v,by group⟩

lemma orbit_eq (h : y ∈ orbit g) : orbit y = orbit g := by
  ext z
  exact ⟨orbit_trans h,orbit_trans (orbit_symm h)⟩

lemma conjugators_card (h : y ∈ orbit g) : (conjugators g y).card = (central g).card := by
  obtain ⟨u,rfl⟩ := mem_orbit.mp h
  refine card_bij' (fun x _ => x*u⁻¹) (fun x _ => x*u) ?_ ?_ (by intros; group) (by intros; group)
  · intro x hx
    rw [mem_central]
    have t := mem_conjugators.mp hx
    calc
      _ = x * (x⁻¹*g*x) * u⁻¹ := by group
      _ = _ := by rw [t]; group
  · intro x hx
    rw [mem_conjugators]
    calc
      _ = (x*u)⁻¹*(g*x)*u := by group
      _ = _ := by rw [mem_central.mp hx]; group

lemma orbit_mul (g : G) : (orbit g).card * (central g).card = Fintype.card G := by
  have e := card_eq_sum_card_fiberwise (s := univ) (t := orbit g)
    (f := fun x => x⁻¹*g*x) fun x _ => mem_orbit.mpr ⟨x,rfl⟩
  rw [card_univ] at e
  rw [e,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hy => (conjugators_card hy).symm

lemma central_const (h : y ∈ orbit g) : (central y).card = (central g).card := by
  apply Nat.eq_of_mul_eq_mul_left (orbit_pos y)
  rw [orbit_mul,orbit_eq h,orbit_mul]

lemma roots_const (h : y ∈ orbit g) : (roots y).card = (roots g).card := by
  obtain ⟨u,rfl⟩ := mem_orbit.mp h
  refine card_bij' (fun x _ => u*x*u⁻¹) (fun x _ => u⁻¹*x*u) ?_ ?_ (by intros; group) (by intros; group)
  · intro x hx
    rw [mem_roots]
    calc
      _ = u*(x*x)*u⁻¹ := by group
      _ = _ := by rw [mem_roots.mp hx]; group
  · intro x hx
    rw [mem_roots]
    calc
      _ = u⁻¹*(x*x)*u := by group
      _ = _ := by rw [mem_roots.mp hx]

end

section

variable {G : Type} [Group G] [Fintype G]

def labels (e : Finset G) := univ.filter fun g => e ∈ reps g
def links (g y : G) := reps g ∩ reps y
def solo (g : G) := (reps g).filter fun e => labels e = {g}

variable {g y z x : G} {e : Finset G}

@[simp] lemma mem_labels : g ∈ labels e ↔ e ∈ reps g := by simp [labels]

lemma labels_pair (x y : G) : labels {x,y} = {x*y,y*x} := by
  ext g
  simp [reps_pair,eq_comm]

lemma links_pair (hy : g ≠ y) : e ∈ links g y ↔ ∃ u v, u*v = g ∧ v*u = y ∧ e = {u,v} := by
  constructor
  · intro h
    obtain ⟨h,t⟩ := mem_inter.mp h
    obtain ⟨x,y,rfl,rfl⟩ := reps_iff.mp h
    exact ⟨x,y,rfl,(reps_pair.mp t).resolve_left hy,rfl⟩
  · rintro ⟨u,v,rfl,rfl,rfl⟩
    exact mem_inter.mpr ⟨reps_pair.mpr (.inl rfl),reps_pair.mpr (.inr rfl)⟩

lemma links_labels (hy : g ≠ y) (he : e ∈ links g y) : labels e = {g,y} := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := (links_pair hy).mp he
  exact labels_pair _ _

lemma links_size (hy : g ≠ y) (he : e ∈ links g y) : e.card = 2 := by
  obtain ⟨u,v,rfl,rfl,rfl⟩ := (links_pair hy).mp he
  exact card_pair (by rintro rfl; exact hy rfl)

lemma links_card_eq (hy : g ≠ y) : (links g y).card = (conjugators g y).card := by
  symm
  apply card_bij (fun u _ => {u,u⁻¹*g})
  · intro u hu
    exact (links_pair hy).mpr ⟨_,_,mul_inv_cancel_left ..,mem_conjugators.mp hu,rfl⟩
  · intro u hu v _ h
    rcases pair_match h with ⟨h,_⟩ | ⟨hu',hv⟩
    · exact h
    · have hh := mem_conjugators.mp hu
      rw [hv,hu',mul_inv_cancel_left] at hh
      exact (hy hh).elim
  · intro e he
    obtain ⟨u,v,rfl,rfl,rfl⟩ := (links_pair hy).mp he
    exact ⟨u,mem_conjugators.mpr (by rw [inv_mul_cancel_left]),by rw [inv_mul_cancel_left]⟩

lemma product_conjugate (x y : G) : y*x ∈ orbit (x*y) :=
  mem_orbit.mpr ⟨x,by rw [inv_mul_cancel_left]⟩

lemma common_orbit (a : e ∈ reps g) (b : e ∈ reps y) : y ∈ orbit g := by
  obtain ⟨u,v,rfl,rfl⟩ := reps_iff.mp a
  rcases reps_pair.mp b with rfl|rfl
  · exact self_orbit _
  · exact product_conjugate ..

end

end Bases
