import Bases.Motions

/-!
# The signed action on the group of order three

The sign on the cyclic coordinate depends on the multiplier. At multiplier
minus one it creates many square roots of the identity.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {F : Type} [Field F] [Fintype F]

abbrev Plane (F : Type) := Fin 3 → F
abbrev BaseSpace (F : Type) := Plane F × ZMod 3

def parityUnit (a : Fˣ) : ZMod 3 := (quadraticChar F (a:F) : ℤ)

lemma parity_sign (a : Fˣ) :
    parityUnit a = 1 ↔ quadraticChar F (a:F) = 1 := by
  rcases quadraticChar_dichotomy a.ne_zero with h|h
  · simp [parityUnit,h]
  rw [parityUnit,h,Int.cast_neg,Int.cast_one]
  decide

lemma parity_neg (h : ThreeModFour F) : parityUnit (-1:Fˣ) = -1 := by
  rw [parityUnit,Units.val_neg,Units.val_one,not_square h,Int.cast_neg,Int.cast_one]

lemma parity_one : parityUnit (1:Fˣ) = 1 := by
  rw [parity_sign,Units.val_one,map_one]

def signedAction (F : Type) [Field F] [Fintype F] : Action Fˣ (BaseSpace F) where
  act a x := (fun i => (a:F)*x.1 i,parityUnit a*x.2)
  ident x := by simp [parity_one]
  comp a b x := by simp only [Units.val_mul,parityUnit,map_mul,Int.cast_mul,mul_assoc]
  add a x y := by simp [mul_add,Pi.add_def]

abbrev Signed (F : Type) [Field F] [Fintype F] := Motion (signedAction F)

namespace Signed

def vec (x : Signed F) := x.v.1
def z (x : Signed F) := x.v.2

def atZ (F : Type) [Field F] [Fintype F] (z : ZMod 3) : Signed F := ⟨1,0,z⟩

lemma mul_first (x y : Signed F) : (x*y).a = x.a*y.a := rfl
lemma mul_vector (x y : Signed F) (i : Fin 3) :
    vec (x*y) i = vec x i + (x.a:F)*vec y i := rfl
lemma mul_z (x y : Signed F) : z (x*y) = z x + parityUnit x.a*z y := rfl

lemma ext {x y : Signed F} (ha : x.a=y.a) (hv : vec x=vec y) (hz : z x=z y) : x=y :=
  (Motion.mk.injEq ..).mpr ⟨ha,Prod.ext hv hz⟩

lemma at_zero : atZ F 0 = 1 := rfl

lemma at_inj (F : Type) [Field F] [Fintype F] : Function.Injective (atZ F) :=
  fun _ _ t => congrArg z t

omit [Field F] in
lemma vector_size : Fintype.card (Plane F) = Fintype.card F ^ 3 := by
  rw [Fintype.card_fun,Fintype.card_fin]

omit [Field F] in
lemma base_size : orderR (BaseSpace F) = 3*orderR F^3 := by
  rw [orderR,Fintype.card_prod,vector_size,ZMod.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,orderR]
  ring

lemma order : orderR (Signed F) = (orderR F-1)*(3*orderR F^3) := by
  rw [Motion.order,base_size,orderR,Fintype.card_units,Nat.cast_sub Fintype.card_pos,
    Nat.cast_one,orderR]

end Signed

end

section

variable {F : Type} [Field F] [Fintype F]

namespace Signed

lemma move_iff (x : Signed F) (t u : ZMod 3) :
    x⁻¹ * atZ F t * x = atZ F u ↔ t=parityUnit x.a*u := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  constructor
  · intro a
    have b := congrArg z a
    rw [mul_z,mul_z] at b
    change t+parityUnit (1:Fˣ)*z x = z x+parityUnit x.a*u at b
    rw [parity_one,one_mul,add_comm (z x)] at b
    exact add_right_cancel b
  intro e
  apply ext
  · change (1:Fˣ)*x.a=x.a*1
    rw [one_mul,mul_one]
  · funext i;rw [mul_vector,mul_vector]
    change 0+((1:Fˣ):F)*_=_+(x.a:F)*0
    simp
  · rw [mul_z,mul_z]
    change t+parityUnit (1:Fˣ)*z x = z x+parityUnit x.a*u
    rw [parity_one,one_mul,e,add_comm]

theorem exceptional_pair (h : ThreeModFour F) :
    orbit (atZ F 1) = {atZ F 1,atZ F (-1)} := by
  ext y
  rw [mem_orbit,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    rcases quadraticChar_dichotomy x.a.ne_zero with t|t
    · exact Or.inl ((move_iff x _ _).mpr (by rw [(parity_sign _).mpr t,mul_one]))
    · apply Or.inr
      rw [move_iff,parityUnit,t,Int.cast_neg,Int.cast_one,neg_mul_neg,one_mul]
  rintro (rfl|rfl)
  · exact ⟨1,by simp⟩
  refine ⟨⟨-1,0⟩,(move_iff _ _ _).mpr ?_⟩
  change 1=parityUnit (-1:Fˣ)*(-1)
  rw [parity_neg h,neg_mul_neg,one_mul]

lemma exceptional_length (h : ThreeModFour F) :
    (orbit (atZ F 1)).card = 2 := by
  rw [exceptional_pair h,card_pair (fun e => (by decide : (1:ZMod 3) ≠ -1) (at_inj F e))]

lemma residual_not_pure (h : ThreeModFour F) {g : Signed F}
    (t : g ∈ residueSet (atZ F 1)) (ha : g.a=1) : vec g ≠ 0 := by
  intro b
  have u : g=atZ F (z g) := ext ha b rfl
  apply mem_compl.mp t
  rw [u,exceptional_pair h,← at_zero,mem_insert,mem_insert,mem_singleton]
  rcases (show ∀ a : ZMod 3, a=0 ∨ a=1 ∨ a= -1 by decide) (z g) with e|e|e <;>
    simp only [e] <;> tauto

end Signed

end

section

variable {F : Type} [Field F] [Fintype F]

namespace Signed

lemma double_nonzero (h : ThreeModFour F) (a : F) (ha : a+a=0) : a=0 := by
  have k : (1:F)+1 ≠ 0 := by
    intro t
    exact minus_one_ne h (eq_neg_of_add_eq_zero_left t).symm
  exact (mul_eq_zero.mp (show a*(1+1)=0 by rw [mul_add,mul_one,ha])).resolve_right k

lemma classify (h : ThreeModFour F) (x : Signed F) (t : ZMod 3) :
    x*x = atZ F t ↔ (x.a=1 ∧ vec x=0 ∧ z x+z x=t) ∨ (x.a= -1 ∧ t=0) := by
  constructor
  · intro e
    have a : (x.a:F)^2=(1:F)^2 := by
      have p : x.a*x.a = 1 := congrArg Motion.a e
      rw [sq,← Units.val_mul,p,Units.val_one,one_pow]
    have u := congrArg z e
    rw [mul_z] at u
    change z x+parityUnit x.a*z x=t at u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with b|b
    · have ha : x.a=1 := Units.ext b
      rw [ha,parity_one,one_mul] at u
      refine Or.inl ⟨ha,?_,u⟩
      funext i
      have c := congrFun (congrArg vec e) i
      rw [mul_vector,b,one_mul] at c
      exact double_nonzero h _ c
    have ha : x.a= -1 := Units.ext b
    rw [ha,parity_neg h,neg_one_mul,add_neg_cancel] at u
    exact Or.inr ⟨ha,u.symm⟩
  rintro (⟨a,b,c⟩|⟨a,rfl⟩)
  · apply ext
    · rw [mul_first,a,mul_one];rfl
    · funext i;rw [mul_vector,b];simp [vec,atZ]
    · rw [mul_z,a,parity_one,one_mul,c];rfl
  apply ext
  · rw [mul_first,a,neg_mul_neg,one_mul];rfl
  · funext i;rw [mul_vector,a,Units.val_neg,Units.val_one,neg_one_mul,add_neg_cancel];rfl
  · rw [mul_z,a,parity_neg h,neg_one_mul,add_neg_cancel];rfl

lemma nonzero_root (h : ThreeModFour F) (t : ZMod 3) (ht : t ≠ 0) :
    roots (atZ F t) = {atZ F (-t)} := by
  ext x
  rw [mem_roots,classify h,mem_singleton]
  have k := (show ∀ a b : ZMod 3, a+a=b ↔ a= -b by decide) (z x) t
  constructor
  · rintro (⟨a,b,c⟩|v)
    · exact ext a b (k.mp c)
    exact (ht v.2).elim
  rintro rfl
  exact Or.inl ⟨rfl,rfl,k.mpr rfl⟩

end Signed

end

section

variable {F : Type} [Field F] [Fintype F]

namespace Signed

lemma minus_count : (univ.filter fun x : Signed F => x.a = -1).card =
    Fintype.card (BaseSpace F) := by
  rw [← card_univ]
  refine card_bij' (fun x _ => x.v) (fun y _ => ⟨-1,y⟩) (fun _ _ => mem_univ _)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_ (fun _ _ => rfl)
  intro x hx
  have a := (mem_filter.mp hx).2
  exact (Motion.mk.injEq ..).mpr ⟨a.symm,rfl⟩

lemma unity_roots (h : ThreeModFour F) : roots (1:Signed F) =
    insert 1 (univ.filter fun x : Signed F => x.a = -1) := by
  ext x
  rw [mem_roots,← at_zero,classify h,mem_insert]
  simp only [mem_filter,mem_univ,true_and,and_true]
  exact or_congr (show _ ↔ x = atZ F 0 from
    ⟨fun he => ext he.1 he.2.1
     ((show ∀ a : ZMod 3, a+a=0 → a=0 by decide) (z x) he.2.2),
     fun he => by rw [he];exact ⟨rfl,rfl,zero_add _⟩⟩) Iff.rfl

theorem id_count (h : ThreeModFour F) : rt (1:Signed F) = 1+3*orderR F^3 := by
  have t : (1:Signed F) ∉ univ.filter fun x : Signed F => x.a = -1 := by
    intro k
    have a : (1:Fˣ) = -1 := (mem_filter.mp k).2
    exact minus_one_ne h (congrArg Units.val a.symm)
  rw [rt,unity_roots h,card_insert_of_notMem t,minus_count,Nat.cast_add,Nat.cast_one]
  change orderR (BaseSpace F)+1=_
  rw [base_size,add_comm]

theorem mark_count (h : ThreeModFour F) : rt (atZ F 1) = 1 := by
  rw [rt,nonzero_root h _ one_ne_zero,card_singleton,Nat.cast_one]

end Signed

end

section

variable {F : Type} [Field F] [Fintype F]

namespace Signed

lemma commuting {g x : Signed F} (e : g*x=x*g) (i : Fin 3) :
    vec g i+(g.a:F)*vec x i=vec x i+(x.a:F)*vec g i := by
  rw [← mul_vector,← mul_vector,e]

lemma translation_bound (g : Signed F) (ha : g.a=1) (t : vec g ≠ 0) :
    cent g ≤ 3*orderR F^3 := by
  rw [← base_size]
  apply central_inj g Motion.v
  obtain ⟨i,hi⟩ := Function.ne_iff.mp t
  have p : vec g i ≠ 0 := hi
  intro x y e u c
  have r := commuting e i
  have s := commuting u i
  rw [ha,Units.val_one,one_mul,add_comm,show vec x=vec y from congrArg Prod.fst c] at r
  rw [ha,Units.val_one,one_mul,add_comm] at s
  have f : x.a=y.a := Units.ext (mul_right_cancel₀ p (add_left_cancel (r.symm.trans s)))
  exact (Motion.mk.injEq ..).mpr ⟨f,c⟩

lemma scalar_bound (g : Signed F) (ha : g.a ≠ 1) :
    cent g ≤ 3*(orderR F-1) := by
  have k : (g.a:F) ≠ 1 := fun e => ha (Units.ext e)
  have e : orderR (Fˣ × ZMod 3) = 3*(orderR F-1) := by
    rw [orderR,Fintype.card_prod,Fintype.card_units,ZMod.card,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_sub Fintype.card_pos,Nat.cast_one,orderR,mul_comm]
  rw [← e]
  apply central_inj g (fun x => (x.a,z x))
  intro x y u v w
  obtain ⟨a,b⟩ := Prod.mk.inj w
  refine ext a ?_ b
  funext i
  have d := commuting u i
  rw [a] at d
  exact mul_left_cancel₀ (sub_ne_zero.mpr k) (by linear_combination d - commuting v i)

lemma signed_bound (h : ThreeModFour F) {g : Signed F} (t : g ∈ residueSet (atZ F 1)) :
    cent g ≤ 3*orderR F^3 := by
  by_cases a : g.a=1
  · exact translation_bound g a (residual_not_pure h t a)
  apply (scalar_bound g a).trans
  have u : orderR F ≤ orderR F^3 := le_self_pow₀ (order_one _) (by decide)
  linarith

theorem signed_iso (h : ThreeModFour F) : Isolated (orderR F) 2 (atZ F 1) := by
  have p := large_field h
  constructor
  · exact order_pos F
  · rw [order]
    linarith [pow_nonneg (order_pos F).le 3]
  · exact exceptional_length h
  · exact mark_count h
  · intro _;rw [id_count h];linarith
  intro y hy
  rw [order]
  have t := mul_le_mul_of_nonneg_left (signed_bound h hy) (order_pos F).le
  linarith [pow_nonneg (order_pos F).le 3,mul_le_mul_of_nonneg_right p (pow_nonneg (order_pos F).le 3)]

end Signed

end

end Bases
