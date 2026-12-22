import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Bases.Cyclic
import Bases.Isolation

/-!
# Semidirect products and square multipliers

Describe a group by an action on an additive carrier. For the first witness
the odd-order multiplier subgroup makes squaring a bijection on the whole group.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

structure Action (M V : Type) [Group M] [AddCommGroup V] where
  act : M → V → V
  ident : ∀ x, act 1 x = x
  comp : ∀ a b x, act (a*b) x = act a (act b x)
  add : ∀ a x y, act a (x+y) = act a x + act a y

variable {M V : Type} [Group M] [AddCommGroup V]

structure Motion (s : Action M V) where
  a : M
  v : V

lemma Action.zero (s : Action M V) (a : M) : s.act a 0 = 0 := by
  have := s.add a 0 0
  rw [add_zero] at this
  exact (left_eq_add.mp this)

namespace Motion

variable {s : Action M V}

def coords (s : Action M V) : M × V ≃ Motion s where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.a,x.v)
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype M] [Fintype V] : Fintype (Motion s) := Fintype.ofEquiv _ (coords s)

instance : One (Motion s) := ⟨⟨1,0⟩⟩
instance : Mul (Motion s) := ⟨fun x y => ⟨x.a*y.a,x.v+s.act x.a y.v⟩⟩
instance : Inv (Motion s) := ⟨fun x => ⟨x.a⁻¹,-s.act x.a⁻¹ x.v⟩⟩

lemma unit : (1 : Motion s) = ⟨1,0⟩ := rfl
lemma product (x y : Motion s) : x*y = ⟨x.a*y.a,x.v+s.act x.a y.v⟩ := rfl
lemma flip (x : Motion s) : x⁻¹ = ⟨x.a⁻¹,-s.act x.a⁻¹ x.v⟩ := rfl

instance : Group (Motion s) where
  mul_assoc a b c := by simp [product,mul_assoc,add_assoc,s.add,s.comp]
  one_mul a := by simp [product,unit,s.ident]
  mul_one a := by simp [product,unit,s.zero]
  inv_mul_cancel a := by simp [product,unit,flip]

lemma card [Fintype M] [Fintype V] (s : Action M V) :
    Fintype.card (Motion s) = Fintype.card M * Fintype.card V :=
  (Fintype.card_congr (coords s).symm).trans (Fintype.card_prod ..)

lemma order [Fintype M] [Fintype V] (s : Action M V) :
    orderR (Motion s) = orderR M*orderR V := by
  rw [orderR,card,Nat.cast_mul,orderR,orderR]

lemma commute {g y : Motion s} (h : g*y=y*g) :
    g.v+s.act g.a y.v = y.v+s.act y.a g.v := congrArg v h

end Motion

end

section

variable {F : Type} [Field F] [Fintype F]

def ThreeModFour (F : Type) [Fintype F] := Fintype.card F % 4 = 3

lemma prime_power_ok (k : ℕ) : ThreeModFour (fq 3 k) := by
  rw [ThreeModFour,fq_card,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

omit [Field F] in
lemma large_field (h : ThreeModFour F) : 3 ≤ orderR F := by
  unfold ThreeModFour at h
  have : 3 ≤ Fintype.card F := by omega
  unfold orderR
  exact_mod_cast this

lemma char_odd (h : ThreeModFour F) : ringChar F ≠ 2 := by
  unfold ThreeModFour at h
  rw [Ne,FiniteField.even_card_iff_char_two]
  omega

lemma not_square (h : ThreeModFour F) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one (char_odd h),← ZMod.natCast_mod]
  unfold ThreeModFour at h
  rw [h]
  decide

lemma minus_one_ne (h : ThreeModFour F) : (-1:F) ≠ 1 := by
  have u := not_square h
  intro he
  rw [he,map_one] at u
  norm_num at u

def quadraticUnits (F : Type) [Field F] [Fintype F] : Subgroup Fˣ where
  carrier := {a | quadraticChar F a = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [Units.val_mul,map_mul,ha,hb,one_mul]
  inv_mem' {a} h := by
    simp only [Set.mem_setOf_eq] at *
    have t : quadraticChar F (↑a * (↑a⁻¹:F)) = 1 := by rw [Units.mul_inv,map_one]
    rwa [map_mul,h,one_mul] at t

lemma multiplier_square (u : Fˣ) : u ∈ quadraticUnits F ↔ IsSquare (u:F) :=
  quadraticChar_one_iff_isSquare (Units.ne_zero _)

lemma signs_oppose (h : ThreeModFour F) (a : Fˣ) :
    (quadraticChar F (↑(-a):F) = 1 ↔ ¬ quadraticChar F (a:F) = 1) := by
  rw [Units.val_neg,← neg_one_mul,map_mul,not_square h]
  rcases quadraticChar_dichotomy a.ne_zero with t|t <;> norm_num [t]

lemma squares_filter (P : Fˣ → Prop) [DecidablePred P] (e : P = fun u : Fˣ => quadraticChar F (u:F)=1) :
    Fintype.card (quadraticUnits F) = (univ.filter P).card := by
  subst P
  exact @Fintype.card_subtype _ _ (fun u : Fˣ => quadraticChar F (u:F)=1) (inferInstanceAs (Fintype (quadraticUnits F))) _

lemma squares_size (h : ThreeModFour F) :
    2*Fintype.card (quadraticUnits F) = Fintype.card F - 1 := by
  let P : Fˣ → Prop := fun u => quadraticChar F (u:F) = 1
  have a : Fintype.card (quadraticUnits F) = (univ.filter P).card :=
    squares_filter P rfl
  have b : (univ.filter P).card = (univ.filter (fun x => ¬ P x)).card := by
    refine card_bij' (fun a _ => -a) (fun a _ => -a) ?_ ?_
      (fun a _ => neg_neg _) (fun a _ => neg_neg _)
    · intro a ha
      simp only [mem_filter,mem_univ,true_and,P,signs_oppose h,not_not] at ha ⊢
      exact ha
    · intro a ha
      simp only [mem_filter,mem_univ,true_and,P,signs_oppose h] at ha ⊢
      exact ha
  have t := filter_card_add_filter_neg_card_eq_card (s := univ) P
  rw [card_univ,Fintype.card_units] at t
  omega

lemma squares_odd (h : ThreeModFour F) : Odd (Fintype.card (quadraticUnits F)) := by
  have c := squares_size h
  unfold ThreeModFour at h
  rw [Nat.odd_iff]
  omega

lemma signs_count (h : ThreeModFour F) :
    2*(univ.filter (fun u : Fˣ => quadraticChar F (u:F) = 1)).card =
      Fintype.card (Fˣ) := by
  rw [Fintype.card_units,← squares_size h]
  rw [squares_filter (fun u : Fˣ => quadraticChar F (u:F)=1) rfl]

end

section

variable {F : Type} [Field F] [Fintype F]

lemma central_inj {G X : Type} [Group G] [Fintype G] [Fintype X] (g : G) (f : G → X)
    (t : ∀ x y : G, g*x = x*g → g*y = y*g → f x=f y → x=y) : cent g ≤ orderR X := by
  rw [cent,orderR,Nat.cast_le,← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  exact fun x hx y hy h => t _ _ (mem_central.mp hx) (mem_central.mp hy) h

def affineAction (F : Type) [Field F] [Fintype F] : Action (quadraticUnits F) F where
  act a x := (a.val:F)*x
  ident _ := one_mul _
  comp _ _ _ := mul_assoc ..
  add _ _ _ := mul_add ..

abbrev AffineSquare (F : Type) [Field F] [Fintype F] := Motion (affineAction F)

lemma affine_order (h : ThreeModFour F) :
    orderR (AffineSquare F) = (orderR F-1)/2*orderR F := by
  have r : 2*Fintype.card (quadraticUnits F)+1 = Fintype.card F := by
    rw [squares_size h]
    exact Nat.sub_add_cancel Fintype.card_pos
  rw [Motion.order]
  suffices a : orderR (quadraticUnits F) = (orderR F-1)/2 by rw [a]
  have a : 2*orderR (quadraticUnits F)+1 = orderR F := by unfold orderR;exact_mod_cast r
  linarith

lemma affine_odd (h : ThreeModFour F) : Odd (Fintype.card (AffineSquare F)) := by
  rw [Motion.card]
  exact (squares_odd h).mul (Nat.odd_iff.mpr (by unfold ThreeModFour at h;omega))

lemma affine_eq {g x : AffineSquare F} (e : g*x=x*g) :
    g.v + (g.a.val:F)*x.v = x.v + (x.a.val:F)*g.v := Motion.commute e

lemma affine_bound (h : ThreeModFour F) (g : AffineSquare F) (hg : g ≠ 1) :
    cent g ≤ orderR F := by
  have p : (g.a.val:F) = 1 → g.a=1 := fun t => Subtype.ext (Units.ext t)
  by_cases u : (g.a.val:F)=1
  · have t : g.v ≠ 0 := by
      intro e; apply hg
      rw [Motion.unit,← p u,← e]
    apply central_inj g Motion.v
    intro x y a b c
    have m := affine_eq a
    have n := affine_eq b
    have z : x.a=y.a := Subtype.ext (Units.ext (mul_right_cancel₀ t
      (by rw [c] at m; exact add_left_cancel (m.symm.trans n))))
    exact (Motion.mk.injEq ..).mpr ⟨z,c⟩
  apply le_trans (central_inj g Motion.a ?_)
  · have := large_field h
    have v := affine_order h
    rw [Motion.order] at v
    linarith [mul_right_cancel₀ (order_pos F).ne' v]
  intro x y a b c
  have m := affine_eq a
  rw [c] at m
  have z : x.v=y.v := mul_left_cancel₀ (sub_ne_zero.mpr u)
    (by linear_combination m - affine_eq b)
  exact (Motion.mk.injEq ..).mpr ⟨c,z⟩

lemma orbit_unity (G : Type) [Group G] [Fintype G] : orbit (1:G) = {1} := by
  ext x; simp [mem_orbit,eq_comm]

theorem affine_iso (h : ThreeModFour F) :
    Isolated (orderR F) 1 (1:AffineSquare F) := by
  have p := large_field h
  constructor
  · exact order_pos F
  · rw [affine_order h]
    have r : (orderR F)^2 ≤ (orderR F)^4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  · rw [orbit_unity,card_singleton]
  · exact odd_roots (affine_odd h) _
  · exact fun t => (t rfl).elim
  intro y hy
  have u : y ≠ 1 := fun v => mem_compl.mp hy (mem_insert.mpr (Or.inl v))
  rw [affine_order h]
  nlinarith [mul_le_mul_of_nonneg_left (affine_bound h y u) (order_pos F).le]

end

end Bases
