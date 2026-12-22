import Bases.Binary

/-!
# Counting the missed values of a cubic

Count the off-diagonal points of the norm conic. The zero fibre is exceptional,
and every other nontrivial fibre contributes six ordered collisions.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

def CubeOK (F : Type) [Fintype F] := Fintype.card F % 3 = 2

omit [Field F] [CharP F 2] in
lemma odd_binary {m : ℕ} (h : Fintype.card F = 2^m) (j : Odd m) : CubeOK F := by
  obtain ⟨d,rfl⟩ := j
  unfold CubeOK
  rw [h,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

omit [CharP F 2] in
lemma no_three (h : CubeOK F) (a : F) (e : a^3=1) : a=1 := by
  have he : Fintype.card F = 3*(Fintype.card F/3)+2 := by
    unfold CubeOK at h
    omega
  have t := FiniteField.pow_card a
  rw [he,pow_add,pow_mul,e,one_pow,one_mul,sq] at t
  have ha : a ≠ 0 := by rintro rfl; simp at e
  exact mul_left_cancel₀ ha (by rw [mul_one,t])

omit [CharP F 2] in
lemma cube_injective (h : CubeOK F) : Function.Injective (fun t : F => t^3) := by
  intro x y e
  change x^3=y^3 at e
  by_cases t : y=0
  · simpa [t] using e
  have a : (x/y)^3=1 := by rw [div_pow,e,div_self (pow_ne_zero _ t)]
  exact (div_eq_one_iff_eq t).mp (no_three h _ a)

omit [CharP F 2] in
lemma cube_counts (h : CubeOK F) (y : F) : (values 0 y).card = 1 := by
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective (cube_injective h) y
  refine card_eq_one.mpr ⟨x,?_⟩
  ext u
  change x^3=y at hx
  simp only [values,mem_filter,mem_univ,true_and,zero_mul,add_zero,mem_singleton,← hx]
  exact ⟨fun k => cube_injective h k,fun k => congrArg (·^3) k⟩

lemma norm_unit (h : CubeOK F) (a : F) : a^2 + a + 1 ≠ 0 := by
  intro e
  have t := no_three h a (by linear_combination (a-1)*e)
  rw [t,one_pow,CharTwo.add_self_eq_zero,zero_add] at e
  exact one_ne_zero e

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

omit [Fintype F] in
lemma norm_diagonal (x : F) : x^2+x*x+x^2 = 1 ↔ x=1 := by
  rw [← sq,CharTwo.add_self_eq_zero,zero_add]
  exact ⟨fun k => square_injective F (show x^2 = 1^2 by rw [k,one_pow]),fun h => by rw [h,one_pow]⟩

omit [Fintype F] in
lemma norm_vertical (x : F) : x^2+x*0+0^2 = 1 ↔ x=1 := by
  simpa [sq,CharTwo.add_self_eq_zero] using norm_diagonal x

def circle (F : Type) [Field F] [Fintype F] :=
  univ.filter fun p : F × F => p.1^2+p.1*p.2+p.2^2=1

lemma circle_nonzero (h : CubeOK F) :
    ((circle F).filter fun p => p.2 ≠ 0).card = Fintype.card F := by
  have e (p : F × F) (hp : p ∈ (circle F).filter fun p => p.2 ≠ 0) :
      ((p.1/p.2)^2+(p.1/p.2)+1)*p.2^2=1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have := (mem_filter.mp h1).2
    field_simp; linear_combination this
  rw [← card_univ]
  refine card_bij (fun p _ => p.1/p.2) (fun _ _ => mem_univ _) ?_ ?_
  · intro p hp q hq t
    dsimp only at t
    obtain ⟨_,w⟩ := mem_filter.mp hq
    have a := e p hp
    rw [t] at a
    have b := square_injective F (mul_left_cancel₀ (norm_unit h (q.1/q.2)) (a.trans (e q hq).symm))
    refine Prod.ext ?_ b
    rw [b] at t
    exact (div_left_inj' w).mp t
  intro x _
  let y := unsquare (x^2+x+1)⁻¹
  have a : (x^2+x+1)*y^2 = 1 := by
    rw [show y^2 = _ from unsquare_spec _,mul_inv_cancel₀ (norm_unit h _)]
  have b : y ≠ 0 := by intro t; rw [t] at a; simp at a
  refine ⟨(x*y,y),?_,mul_div_cancel_right₀ _ b⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,show (x*y)^2+x*y*y+y^2=1 by
    linear_combination a⟩,b⟩

lemma circle_count (h : CubeOK F) : (circle F).card = Fintype.card F + 1 := by
  have e : ((circle F).filter fun p => ¬ p.2 ≠ 0) = {(1,0)} := by
    ext ⟨x,y⟩
    simp only [mem_filter,circle,mem_univ,true_and,not_not,mem_singleton,Prod.mk.injEq]
    by_cases t : y=0
    · simp only [t,norm_vertical]
    simp [t]
  rw [← filter_card_add_filter_neg_card_eq_card (fun p => p.2 ≠ 0),e,card_singleton,circle_nonzero h]

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

omit [Fintype F] in
lemma collision (x y : F) : x^3+x=y^3+y ↔ x=y ∨ x^2+x*y+y^2=1 := by
  rw [← sub_eq_zero,show x^3+x-(y^3+y)=(x-y)*(x^2+x*y+y^2+1) by ring,
    mul_eq_zero,sub_eq_zero,CharTwo.add_eq_zero]

lemma zero_fibre : values (1:F) 0 = {0,1} := by
  ext x
  simp only [values,mem_filter,mem_univ,true_and,one_mul]
  rw [
    show x^3+x = x*(x^2+1) by ring,mul_eq_zero,CharTwo.add_eq_zero,mem_insert,mem_singleton]
  simpa only [← sq,CharTwo.add_self_eq_zero,zero_add] using
    (or_congr_right (a := x=0) (norm_diagonal x))

lemma cubic_triple (hz : z ≠ 0) (hu : u ∈ values 1 z) (hv : v ∈ values 1 z)
    (h : u ≠ v) : (values 1 z).card = 3 := by
  have a : u^3+u=z := by simpa [values] using hu
  have b : v^3+v=z := by simpa [values] using hv
  have f := ((collision _ _).mp (a.trans b.symm)).resolve_left h
  have c : u ≠ 0 := by rintro rfl; simp [Ne.symm hz] at a
  have d : v ≠ 0 := by rintro rfl; simp [Ne.symm hz] at b
  refine card_eq_three.mpr ⟨u,v,u+v,h,by simpa using d,by simpa using c,?_⟩
  ext x
  simp only [values,mem_filter,mem_univ,true_and,one_mul,mem_insert,mem_singleton]
  rw [← a,collision,← sub_eq_zero (a := x^2+_+_),
    show x^2+x*u+u^2-1 = (x-v)*(x-(u+v)) by
      have t := CharTwo.add_self_eq_zero v
      linear_combination f + (x-u-v)*t + x*(CharTwo.add_self_eq_zero u),
    mul_eq_zero,sub_eq_zero,sub_eq_zero]

lemma value_sizes (hz : z ≠ 0) :
    (values 1 z).card = 0 ∨ (values 1 z).card = 1 ∨ (values 1 z).card = 3 := by
  by_cases e : (values 1 z).card ≤ 1
  · omega
  obtain ⟨u,hu,v,hv,t⟩ := one_lt_card.mp (not_le.mp e)
  exact Or.inr (Or.inr (cubic_triple hz hu hv t))

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

def missingValues (e : F) := univ.filter fun z => (values e z).card=0

omit [CharP F 2] in
lemma fibre_first (e : F) : ∑ z, (values e z).card = Fintype.card F := by
  simpa [values] using sum_card_fiberwise_eq_card_filter univ univ (fun x : F => x^3+e*x)

lemma fibre_second (h : CubeOK F) :
    ∑ z : F, (values 1 z).card^2 = 2*Fintype.card F := by
  let M := (univ : Finset F).diag ∪ circle F
  have e : (univ : Finset F).diag ∩ circle F = {(1,1)} := by
    ext ⟨x,y⟩
    simp only [mem_inter,mem_diag,circle,mem_filter,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    by_cases t : x=y
    · simp [t,norm_diagonal]
    exact iff_of_false (fun a => t a.1) (fun a => t (a.1.trans a.2.symm))
  have a : M.card = 2*Fintype.card F := by
    have u := card_union_add_card_inter (univ : Finset F).diag (circle F)
    rw [e,card_singleton,diag_card,card_univ,circle_count h] at u
    change M.card + 1 = _ at u
    omega
  have r := sum_card_fiberwise_eq_card_filter M univ (fun p : F×F => p.1^3+p.1)
  simp only [mem_univ,filter_true] at r
  rw [← a,← r]
  refine sum_congr rfl fun z _ => ?_
  have t : (M.filter fun p => p.1^3+p.1=z) = values 1 z ×ˢ values 1 z := by
    ext ⟨x,y⟩
    simp only [M,circle,mem_filter,mem_union,mem_diag,mem_univ,true_and,mem_product,values,one_mul,
      ← collision]
    exact ⟨fun j => ⟨j.2,j.1.symm.trans j.2⟩,fun j => ⟨j.1.trans j.2.symm,j.1⟩⟩
  rw [t,card_product,sq]

theorem cubic_defect (h : CubeOK F) :
    3*(missingValues (1:F)).card = Fintype.card F+1 := by
  have e (z : F) : (values 1 z).card^2 + 3 + (if z=0 then 1 else 0) =
      4*(values 1 z).card+3*(if (values 1 z).card=0 then 1 else 0) := by
    by_cases r : z=0
    · norm_num [r,zero_fibre]
    rcases value_sizes r with t|t|t <;> norm_num [t,r]
  have v := sum_congr (s₁ := univ) rfl (fun z _ => e z)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,fibre_second h,
    fibre_first,sum_const,card_univ,nsmul_eq_mul,← card_filter (fun z : F => (values 1 z).card=0)] at v
  simp only [mem_univ,sum_ite_eq',if_true,Nat.cast_id] at v
  unfold missingValues
  omega

end

end Bases
