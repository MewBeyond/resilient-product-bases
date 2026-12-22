import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Bases.Incidence
import Bases.Poisson

/-!
# Loops, private pairs and the marginal parameter

The private intensity includes all loops. Distinct conjugate labels receive
one common contribution for each element of the corresponding transporter.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable {g x y : G} {e : Finset G}

lemma solo_iff : e ∈ solo g ↔ labels e = {g} := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [← mem_labels,h]
  exact mem_singleton_self _

lemma solo_pair : {x,y} ∈ solo g ↔ x*y = g ∧ y*x = g := by
  rw [solo_iff,labels_pair]
  constructor
  · intro h
    have f := pair_match (h.trans (show ({g} : Finset G) = {g,g} by simp))
    exact f.elim id id
  rintro ⟨h,t⟩
  simp [h,t]

lemma center_pair (g : G) (hx : x ∈ central g) : {x,x⁻¹*g} ∈ solo g := by
  rw [solo_pair,mul_inv_cancel_left, mul_assoc,mem_central.mp hx,inv_mul_cancel_left]
  simp

lemma center_fiber (he : e ∈ solo g) :
    ((central g).filter fun x => ({x,x⁻¹*g} : Finset G) = e) = e := by
  obtain ⟨a,b,h,rfl⟩ := reps_iff.mp (mem_filter.mp he).1
  obtain ⟨ha,hb⟩ := solo_pair.mp he
  ext z
  rw [mem_filter]
  constructor
  · rintro ⟨_,hz⟩
    rw [← hz]
    exact mem_insert_self ..
  · intro hz
    rcases mem_insert.mp hz with rfl | t
    · exact ⟨mem_central.mpr (calc
        _ = z*(b*z) := by rw [← ha,mul_assoc]
        _ = _ := by rw [hb]), by rw [← ha,inv_mul_cancel_left]⟩
    · obtain rfl := mem_singleton.mp t
      exact ⟨mem_central.mpr (calc
        _ = z*(a*z) := by rw [← hb,mul_assoc]
        _ = _ := by rw [ha]), by rw [← hb,inv_mul_cancel_left,pair_comm]⟩

lemma private_row (he : e ∈ solo g) (p : ℝ) :
    (∑ x ∈ e, if x ∈ roots g then p else p^2/2) = p^e.card := by
  obtain ⟨a,b,rfl,rfl⟩ := reps_iff.mp (mem_filter.mp he).1
  by_cases t : a = b
  · subst b
    simp
  · rw [sum_pair t,card_pair t]
    simp [t,Ne.symm t]

lemma private_sum (g : G) (p : ℝ) :
    ∑ e ∈ solo g, p^e.card = (roots g).card*p +
       ((central g).card - ((roots g).card : ℝ)) * p^2/2 := by
  let f (x : G) := if x ∈ roots g then p else p^2/2
  calc
    _ = ∑ e ∈ solo g, ∑ x ∈ (central g).filter (fun x => ({x,x⁻¹*g} : Finset G) = e), f x := by
      refine sum_congr rfl fun e he => ?_
      rw [center_fiber he]
      exact (private_row he p).symm
    _ = ∑ x ∈ central g, f x := sum_fiberwise_of_maps_to (fun _ hx => center_pair g hx) f
    _ = _ := by
      have sub : roots g ⊆ central g := by
        intro x hx
        rw [mem_central,← mem_roots.mp hx,mul_assoc]
      have h (x : G) : f x = p^2/2 + (if x ∈ roots g then p-p^2/2 else 0) := by
        unfold f; split <;> ring
      simp_rw [h,sum_add_distrib,← sum_filter]
      rw [show ((central g).filter (fun x => x ∈ roots g)) = roots g by
        ext x; exact mem_filter.trans ⟨And.right,fun hx => ⟨sub hx,hx⟩⟩]
      simp only [sum_const,nsmul_eq_mul]
      ring

end

section

variable {G : Type} [Group G] [Fintype G]

def peers (g : G) := (orbit g).erase g

variable {g y : G} {e : Finset G}

lemma mem_peers : y ∈ peers g ↔ y ≠ g ∧ y ∈ orbit g := mem_erase
lemma peers_card (g : G) : ((peers g).card : ℝ) = (orbit g).card - (1 : ℝ) := by
  rw [peers,card_erase_of_mem (self_orbit g),Nat.cast_sub (orbit_pos _),Nat.cast_one]

lemma reps_decompose (g : G) :
    reps g = solo g ∪ (peers g).biUnion (links g) := by
  ext e
  constructor
  · intro he
    obtain ⟨u,v,rfl,rfl⟩ := reps_iff.mp he
    apply mem_union.mpr
    by_cases t : v*u = u*v
    · exact .inl (solo_pair.mpr ⟨rfl,t⟩)
    exact .inr <| mem_biUnion.mpr ⟨v*u,mem_peers.mpr ⟨t,product_conjugate ..⟩,
      (links_pair (Ne.symm t)).mpr ⟨_,_,rfl,rfl,rfl⟩⟩
  · intro he
    rcases mem_union.mp he with a|b
    · exact (mem_filter.mp a).1
    obtain ⟨y,_,h⟩ := mem_biUnion.mp b
    exact (mem_inter.mp h).1

lemma sum_reps {M : Type} [AddCommMonoid M] (g : G) (w : Finset G → M) :
    ∑ e ∈ reps g, w e = (∑ e ∈ solo g, w e) + ∑ y ∈ peers g, ∑ e ∈ links g y, w e := by
  have h (y : G) (hy : y ∈ peers g) {e : Finset G} (he : e ∈ links g y) :
      labels e = {g,y} := links_labels (mem_peers.mp hy).1.symm he
  have t : Disjoint (solo g) ((peers g).biUnion (links g)) := by
    apply disjoint_left.mpr
    intro e he hv
    obtain ⟨y,hy,ht⟩ := mem_biUnion.mp hv
    have u := mem_labels.mpr (mem_inter.mp ht).2
    rw [solo_iff.mp he,mem_singleton] at u
    exact (mem_peers.mp hy).1 u
  have s : (↑(peers g) : Set G).PairwiseDisjoint (links g) := by
    intro y hy z hz ne
    apply disjoint_left.mpr
    intro e he hz'
    have u := mem_labels.mpr (mem_inter.mp hz').2
    rw [h y hy he,mem_insert,mem_singleton] at u
    exact ne (u.resolve_left (mem_peers.mp hz).1).symm
  rw [reps_decompose g,sum_union t,sum_biUnion s]

lemma shared_sum (hy : y ∈ peers g) (p : ℝ) :
    ∑ e ∈ links g y, p^e.card = (central g).card * p^2 := by
  obtain ⟨t,h⟩ := mem_peers.mp hy
  rw [sum_congr rfl (g := fun _ => p^2) (fun _ he => by rw [links_size t.symm he]),
    sum_const,nsmul_eq_mul,links_card_eq t.symm,conjugators_card h]

lemma multiple_labels (he : e ∈ pool (univ : Finset G)) :
    ∃ g y, labels e = {g,y} ∧ y ∈ orbit g := by
  obtain ⟨g,_,h⟩ := mem_biUnion.mp he
  obtain ⟨u,v,rfl,rfl⟩ := reps_iff.mp h
  exact ⟨_,_,labels_pair ..,product_conjugate ..⟩

end

section

variable {G : Type} [Group G] [Fintype G]

def orderR (G : Type) [Fintype G] : ℝ := Fintype.card G
def scale (G : Type) [Fintype G] (p : ℝ) := orderR G * p^2
def logN (G : Type) [Fintype G] := log (orderR G)

lemma order_pos (G : Type) [Fintype G] [Nonempty G] : 0 < orderR G :=
  Nat.cast_pos.mpr Fintype.card_pos
lemma order_one (G : Type) [Fintype G] [Nonempty G] : 1 ≤ orderR G := by
  have e : 1 ≤ Fintype.card G := Fintype.card_pos
  unfold orderR; exact_mod_cast e

def cent (g : G) : ℝ := (central g).card
def cl (g : G) : ℝ := (orbit g).card
def rt (g : G) : ℝ := (roots g).card
def rate (g : G) := 1 - 1/(2*cl g)
def common (p : ℝ) (g : G) := cent g * p^2
def exclusive (p : ℝ) (g : G) := rt g*p + (cent g-rt g)*p^2/2
def mu (p : ℝ) (g : G) := rate g * scale G p + rt g*(p-p^2/2)
def failure (h : ℕ) (p : ℝ) (g : G) := psi h (mu p g)
def intensity (G : Type) [Fintype G] [Group G] (h : ℕ) (p : ℝ) :=
  ∑ g : G, failure h p g

lemma cl_one (g : G) : 1 ≤ cl g := by
  unfold cl
  exact_mod_cast (show 1 ≤ _ from orbit_pos g)
lemma cl_pos (g : G) : 0 < cl g := lt_of_lt_of_le one_pos (cl_one g)
lemma cent_pos (g : G) : 0 < cent g := Nat.cast_pos.mpr (central_pos g)
lemma rt_nn (g : G) : 0 ≤ rt g := Nat.cast_nonneg _
lemma rt_cent (g : G) : rt g ≤ cent g := Nat.cast_le.mpr (roots_le g)
lemma sum_rt : (∑ g : G, rt g) = orderR G := by
  simp only [rt,← Nat.cast_sum,sum_roots,orderR]
lemma cl_cent (g : G) : cl g * cent g = orderR G := by
  simp [cl,cent,← Nat.cast_mul,orbit_mul,orderR]
lemma rate_order (g : G) : rate g * orderR G = orderR G - cent g/2 := by
  rw [← cl_cent g,rate]
  have := cl_pos g
  field_simp

lemma mu_sum (p : ℝ) (g : G) :
    mu p g = ∑ e ∈ reps g, p^e.card := by
  rw [sum_reps,private_sum,sum_congr (s₁ := peers g) rfl (g := fun _ => common p g)
    fun _ hy => shared_sum hy p,sum_const,nsmul_eq_mul,peers_card]
  unfold mu scale
  rw [← mul_assoc,rate_order,← cl_cent g]
  change _ = rt g*p + (cent g-rt g)*p^2/2 + (cl g-1)*(cent g*p^2)
  ring

lemma mu_decomp (p : ℝ) (g : G) :
    mu p g = exclusive p g + (cl g-1)*common p g := by
  unfold mu scale
  rw [← mul_assoc,rate_order,← cl_cent g]
  unfold exclusive common
  ring

lemma mu_orbit {g y : G} (h : y ∈ orbit g) (p : ℝ) : mu p y = mu p g := by
  simp only [mu,rt,rate,cl,orbit_eq h,roots_const h]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma rate_range (g : G) : 1/2 ≤ rate g ∧ rate g ≤ 1 := by
  unfold rate
  have hc := cl_one g
  have he : 1/(2*cl g) ≤ 1/2 := by
    gcongr
    linarith
  have ht : 0 ≤ 1/(2*cl g) := by have := cl_pos g; positivity
  constructor <;> linarith

lemma common_nn (p : ℝ) (g : G) : 0 ≤ common p g :=
  mul_nonneg (cent_pos _).le (sq_nonneg _)

lemma scale_nn (G : Type) [Fintype G] [Nonempty G] (p : ℝ) : 0 ≤ scale G p :=
  mul_nonneg (order_pos G).le (sq_nonneg _)

lemma exclusive_lo (p : ℝ) (g : G) : rt g*p ≤ exclusive p g :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr (rt_cent _)) (sq_nonneg _))
    (by norm_num))

lemma mu_rt (p : ℝ) (g : G) : rt g*p ≤ mu p g := by
  rw [mu_decomp]
  exact (exclusive_lo p g).trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (cl_one g)) (common_nn ..)))

lemma mu_nn (hp : 0 ≤ p) (g : G) : 0 ≤ mu p g :=
  (mul_nonneg (rt_nn g) hp).trans (mu_rt p g)

lemma mu_hi (p : ℝ) (g : G) : mu p g ≤ scale G p + rt g*p :=
  add_le_add (mul_le_of_le_one_left (scale_nn ..) (rate_range g).2)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))) (rt_nn _))

lemma mu_lo (hp : Chance p) (g : G) : rate g * scale G p ≤ mu p g := by
  have := hp.1
  exact le_add_of_nonneg_right (mul_nonneg (rt_nn _) (by nlinarith [hp.2]))

lemma mu_half (hp : Chance p) (g : G) : scale G p / 2 ≤ mu p g := by
  apply le_trans _ (mu_lo hp g)
  rw [div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_right (rate_range g).1 (scale_nn ..)

lemma common_row (hp : 0 ≤ p) (g : G) : (cl g-1)*common p g ≤ mu p g := by
  rw [mu_decomp]
  exact le_add_of_nonneg_left ((mul_nonneg (rt_nn _) hp).trans (exclusive_lo p g))

lemma common_ratio (hp : Chance p) (hy : y ∈ peers g) : common p g ≤ 2/3*mu p g := by
  have a : 1 ≤ (peers g).card := card_pos.mpr ⟨_,hy⟩
  have b : 1 ≤ ((peers g).card : ℝ) := by exact_mod_cast a
  rw [peers_card] at b
  change 1 ≤ cl g-1 at b
  have lo : common p g/2 ≤ exclusive p g := by
    unfold common exclusive
    have r := rt_nn g
    have hc : p ≤ 1 := by exact hp.2
    nlinarith [mul_nonneg r (show 0 ≤ p-p^2/2 by nlinarith [hp.1])]
  rw [mu_decomp]
  linarith [mul_le_mul_of_nonneg_right b (common_nn p g)]

lemma valid_failure (hp : 0 ≤ p) (h : ℕ) (g : G) : Chance (failure h p g) :=
  psi_chance (mu_nn hp g) h

lemma intensity_nn (G : Type) [Fintype G] [Group G] (h : ℕ) (hp : 0 ≤ p) :
    0 ≤ intensity G h p := sum_nonneg fun _ _ => (valid_failure hp _ _).1

end

end Bases
