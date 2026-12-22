import Mathlib.FieldTheory.Finite.GaloisField
import Bases.Means

/-!
# The binary cocycle and its centralizers

The square root is the inverse Frobenius. Its additivity supplies the second
cocycle term, which never enters the commutation test.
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

lemma square_injective (F : Type) [Field F] [CharP F 2] :
    Function.Injective (fun a : F => a^2) := by
  intro a b h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id fun e => by rw [e,CharTwo.neg_eq]

def unsquare (x : F) : F := (Finite.surjective_of_injective (square_injective F) x).choose

lemma unsquare_spec (x : F) : (unsquare x)^2 = x :=
  (Finite.surjective_of_injective (square_injective F) x).choose_spec

lemma unsquare_sq (x : F) : unsquare (x^2) = x :=
  square_injective F (unsquare_spec _)

lemma unsquare_zero : unsquare (0 : F) = 0 := by simpa using unsquare_sq (0:F)

lemma unsquare_power (h : Even (Fintype.card F)) (x : F) :
    unsquare x = x^(Fintype.card F/2) := by
  apply square_injective F
  change (unsquare x)^2 = (x^(Fintype.card F/2))^2
  rw [unsquare_spec,← pow_mul,Nat.div_mul_cancel h.two_dvd,FiniteField.pow_card]

lemma unsquare_add (x y : F) : unsquare (x+y) = unsquare x+unsquare y := by
  apply square_injective F
  change unsquare (x+y)^2 = (unsquare x+unsquare y)^2
  rw [add_pow_char _ _ 2,unsquare_spec,unsquare_spec,unsquare_spec]

def twist (e u v : F) := u^2*v + e*unsquare (u*v)

lemma twist_assoc (e u v w : F) :
    twist e u v + twist e (u+v) w = twist e v w + twist e u (v+w) := by
  unfold twist
  rw [add_pow_char _ _ 2,add_mul u v,mul_add u v,unsquare_add,unsquare_add]
  ring

lemma twist_sq (e u : F) : twist e u u = u^3+e*u := by
  rw [twist,← sq,unsquare_sq]
  ring

lemma twist_symm (e u v : F) : twist e u v = twist e v u ↔ u=0 ∨ v=0 ∨ v=u := by
  rw [twist,twist,mul_comm v u,add_left_inj,← sub_eq_zero,
    show u^2*v - v^2*u = u*(v*(u-v)) by ring,mul_eq_zero,mul_eq_zero,sub_eq_zero,eq_comm (a := u) (b := v)]

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

structure PairGroup (e : F) where
  u : F
  v : F

namespace PairGroup

def coords (e : F) : (F × F) ≃ PairGroup e where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.u,x.v)
  left_inv _ := rfl
  right_inv _ := rfl

instance finite : Fintype (PairGroup e) := Fintype.ofEquiv _ (coords e)

instance : One (PairGroup e) := ⟨⟨0,0⟩⟩
instance : Mul (PairGroup e) :=
  ⟨fun g h => ⟨g.u+h.u,g.v+h.v+twist e g.u h.u⟩⟩
instance : Inv (PairGroup e) := ⟨fun g => ⟨g.u,g.v+twist e g.u g.u⟩⟩

lemma mul_law (x y : PairGroup e) :
    x*y = ⟨x.u+y.u,x.v+y.v+twist e x.u y.u⟩ := rfl
omit [CharP F 2] [Fintype F] in
lemma unit_law : (1 : PairGroup e) = ⟨0,0⟩ := rfl
lemma inv_law (g : PairGroup e) : g⁻¹ = ⟨g.u,g.v+twist e g.u g.u⟩ := rfl

instance group : Group (PairGroup e) where
  mul_assoc g h k := by
    simp only [mul_law,mk.injEq,add_assoc,true_and]
    linear_combination twist_assoc e g.u h.u k.u
  one_mul g := by simp [mul_law,unit_law,twist,unsquare_zero]
  mul_one g := by simp [mul_law,unit_law,twist,unsquare_zero]
  inv_mul_cancel g := by
    simp only [mul_law,unit_law,inv_law,mk.injEq,CharTwo.add_self_eq_zero,true_and]
    rw [add_right_comm g.v,CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]

omit [Field F] [CharP F 2] in
lemma order (e : F) : orderR (PairGroup e) = orderR F ^ 2 := by
  rw [orderR,← Fintype.card_congr (coords e),Fintype.card_prod,Nat.cast_mul,orderR,sq]

omit [Field F] [CharP F 2] in
lemma sum_all {R : Type} [AddCommMonoid R] (f : PairGroup e → R) :
    ∑ g, f g = ∑ u : F, ∑ v : F, f ⟨u,v⟩ := by
  rw [← Equiv.sum_comp (coords e) f,Fintype.sum_prod_type]
  rfl

lemma square (g : PairGroup e) :
    g*g = ⟨0,g.u^3 + e*g.u⟩ := by
  rw [mul_law,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add,twist_sq]

lemma cent_iff (x y : PairGroup e) : x*y = y*x ↔ x.u=0 ∨ y.u=0 ∨ y.u=x.u := by
  rw [mul_law,mul_law,mk.injEq,add_comm y.u,add_comm y.v,eq_self,true_and,add_right_inj,twist_symm]

end PairGroup

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

def values (e z : F) := univ.filter fun u => u^3+e*u=z

namespace PairGroup

omit [Field F] [CharP F 2] in
lemma second_free (P : F → Prop) [DecidablePred P] :
    (univ.filter fun g : PairGroup e => P g.u).card =
      (univ.filter P).card * Fintype.card F := by
  rw [card_filter,sum_all,card_filter,sum_mul]
  exact sum_congr rfl fun x _ => by by_cases t : P x <;> simp [t]

lemma centrals (g : PairGroup e) :
    cent g = if g.u=0 then orderR F^2 else 2*orderR F := by
  unfold cent
  have h : central g = univ.filter (fun y => g.u=0 ∨ y.u=0 ∨ y.u=g.u) := by
    ext; simp only [central,mem_filter,cent_iff]
  rw [h,second_free (e := e) (fun v => g.u=0 ∨ v=0 ∨ v=g.u)]
  by_cases t : g.u=0
  · simp [t,orderR,sq]
  have k : (univ.filter fun v : F => g.u=0 ∨ v=0 ∨ v=g.u) = {0,g.u} := by
    ext; simp [t]
  rw [if_neg t,k,card_pair (Ne.symm t),Nat.cast_mul,Nat.cast_ofNat]
  rfl

lemma root_count (g : PairGroup e) :
    rt g = if g.u=0 then (values e g.v).card*orderR F else 0 := by
  have a : roots g = univ.filter (fun y : PairGroup e => 0=g.u ∧ y.u^3+e*y.u=g.v) := by
    ext y; cases g; simp only [roots,mem_filter,square,mk.injEq]
  rw [rt,a,second_free (e := e) (fun v => 0=g.u ∧ v^3+e*v=g.v)]
  by_cases t : g.u=0
  · simp [t,values,orderR]
  simp [t,(Ne.symm t)]

lemma ratios (g : PairGroup e) :
    rate g = if g.u=0 then 1/2 else 1-1/orderR F := by
  apply mul_right_cancel₀ (order_pos (PairGroup e)).ne'
  rw [rate_order,order,centrals]
  have := order_pos F
  split <;> field_simp
  ring

lemma same_multiset (a b : F) : ∃ f : PairGroup a ≃ PairGroup b, ∀ g, cent (f g)=cent g := by
  refine ⟨(coords a).symm.trans (coords b),fun g => ?_⟩
  rw [centrals,centrals]
  rfl

end PairGroup

end

end Bases
