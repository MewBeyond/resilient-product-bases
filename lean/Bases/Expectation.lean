import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.MoveAdd
import Mathlib.Tactic.Positivity

/-!
# Finite probability laws and convolution

The inductive witness for a law permits only points and finite positive mixtures.
It supplies the induction principle for iterated expectations. Addition of laws is convolution.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

/-! Positive finite mixtures, represented by their expectations. -/

variable {α β γ ι : Type}

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma flag_yes {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] lemma flag_no {P : Prop} (h : ¬P) : flag P = 0 := if_neg h
lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases a : P
  · rw [flag_yes a, flag_yes (h a)]
  · rw [flag_no a]; exact flag_nn Q
lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [h, flag]
lemma flag_not (P : Prop) : flag (¬ P) = 1 - flag P := by
  by_cases h : P <;> simp [h,flag]

inductive Mixture (α : Type) : ((α → ℝ) → ℝ) → Prop
| point (x : α) : Mixture α (fun f => f x)
| mix {ι : Type} (s : Finset ι) (w : ι → ℝ) (hn : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (m : ι → (α → ℝ) → ℝ)
    (hm : ∀ i ∈ s, Mixture α (m i)) :
    Mixture α (fun f => ∑ i ∈ s, w i * m i f)

structure Law (α : Type) where
  avg : (α → ℝ) → ℝ
  valid : Mixture α avg

namespace Law

instance : CoeFun (Law α) (fun _ => (α → ℝ) → ℝ) := ⟨avg⟩

@[ext] lemma ext {P Q : Law α} (e : ∀ f, P f = Q f) : P = Q := by
  cases P; cases Q
  congr
  exact funext e

def point (x : α) : Law α := ⟨fun f => f x, .point x⟩

def mix (s : Finset ι) (w : ι → ℝ) (hn : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) (X : ι → α) : Law α :=
  ⟨_,.mix s w hn hs _ fun i _ => .point (X i)⟩

variable (P : Law α)

lemma mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : P f ≤ P g := by
  have a := P.valid
  generalize P.avg = m at a ⊢
  induction a with
  | point x => exact h x
  | mix s w hn _ m _ ih => exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih i hi) (hn i hi)

@[simp] lemma const (x : ℝ) : P (fun _ => x) = x := by
  have a := P.valid
  generalize P.avg = m at a ⊢
  induction a with
  | point => rfl
  | mix s w _ hs m _ ih =>
    exact (sum_congr rfl fun i hi => congrArg (w i * ·) (ih i hi)).trans (by rw [← sum_mul, hs, one_mul])

lemma add (f g : α → ℝ) : P (fun x => f x + g x) = P f + P g := by
  have a := P.valid
  generalize P.avg = m at a ⊢
  induction a with
  | point => rfl
  | mix s w _ _ m _ ih =>
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [ih i hi, mul_add]

lemma mul (c : ℝ) (f : α → ℝ) : P (fun x => c * f x) = c * P f := by
  have a := P.valid
  generalize P.avg = m at a ⊢
  induction a with
  | point => rfl
  | mix s w _ _ m _ ih =>
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [ih i hi, mul_left_comm]

lemma sum (s : Finset ι) (f : ι → α → ℝ) :
    P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi, add, ih]

end Law

end

section

namespace Law

variable {α β γ ι : Type}

variable (P : Law α)

lemma sub (f g : α → ℝ) : P (fun x => f x - g x) = P f - P g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (P.add f (fun x => (-1) * g x)).trans (congrArg (P f + ·) (P.mul (-1) g))

lemma mulR (f : α → ℝ) (c : ℝ) : P (fun x => f x * c) = P f * c := by
  simpa only [mul_comm c] using P.mul c f

lemma congr {f g : α → ℝ} (h : ∀ x, f x = g x) : P f = P g := congrArg P.avg (funext h)

lemma upper {f : α → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : P f ≤ b :=
  (P.mono h).trans_eq (P.const b)

lemma lower {f : α → ℝ} {b : ℝ} (h : ∀ x, b ≤ f x) : b ≤ P f :=
  (P.const b).symm.trans_le (P.mono h)

lemma nn (f : α → Prop) : 0 ≤ P (fun x => flag (f x)) := P.lower fun x => flag_nn (f x)
lemma le (f : α → Prop) : P (fun x => flag (f x)) ≤ 1 := P.upper fun x => flag_le (f x)

lemma abs {f : α → ℝ} : |P f| ≤ P (fun x => |f x|) := by
  refine abs_le.mpr ⟨?_,P.mono fun x => le_abs_self _⟩
  have := P.mono (f := fun x => (-1) * |f x|) (g := f) fun x => by
    simpa only [neg_one_mul] using neg_abs_le (f x)
  rwa [mul,neg_one_mul] at this

lemma bound {f g h : α → ℝ} (e : ∀ x, |f x - g x| ≤ h x) : |P f - P g| ≤ P h := by
  rw [← P.sub]
  exact P.abs.trans (P.mono e)

lemma swap (Q : Law β) (f : α → β → ℝ) :
    P (fun x => Q (f x)) = Q (fun y => P (fun x => f x y)) := by
  have a := P.valid
  generalize P.avg = m at a ⊢
  induction a with
  | point => rfl
  | mix s w _ _ m _ ih =>
    rw [Q.sum]
    exact sum_congr rfl fun i hi => by rw [ih i hi, Q.mul]

def bind (K : α → Law β) : Law β where
  avg f := P (fun x => K x f)
  valid := by
    have a := P.valid
    generalize P.avg = m at a ⊢
    induction a with
    | point x => exact (K x).valid
    | mix s w hn hs m _ ih =>
      exact .mix s w hn hs (fun i f => m i (fun x => K x f)) ih

def map (g : α → β) : Law β := P.bind (fun x => point (g x))

@[simp] lemma point_apply (x : α) (f : α → ℝ) : point x f = f x := rfl
@[simp] lemma map_apply (g : α → β) (f : β → ℝ) : P.map g f = P (fun x => f (g x)) := rfl
@[simp] lemma bind_apply (K : α → Law β) (f : β → ℝ) :
    P.bind K f = P (fun x => K x f) := rfl

lemma add_const (f : α → ℝ) (c : ℝ) : P (fun x => f x + c) = P f + c := by
  rw [add,const]

lemma sub_const (f : α → ℝ) (c : ℝ) : P (fun x => f x - c) = P f - c := by
  rw [sub,const]

lemma swap' (Q : Law β) (f : α → β → ℝ) :
    P (fun x => Q (fun y => f x y)) = Q (fun y => P (fun x => f x y)) := P.swap Q f

end Law

end

section

namespace Law

variable {α β γ ι : Type}

section
variable [AddCommMonoid α]

instance : Zero (Law α) := ⟨point 0⟩
instance : Add (Law α) := ⟨fun P Q => P.bind fun x => Q.map (x + ·)⟩

@[simp] lemma zero_avg (f : α → ℝ) : (0 : Law α) f = f 0 := rfl
lemma conv (P Q : Law α) (f : α → ℝ) :
    (P + Q) f = P (fun x => Q (fun y => f (x+y))) := rfl

instance : AddCommMonoid (Law α) where
  add_assoc P Q R := by ext f; simp only [conv,add_assoc]
  add_comm P Q := by ext f; rw [conv,conv,P.swap']; simp only [add_comm]
  zero_add P := by ext f; simp only [conv,zero_avg,zero_add]
  add_zero P := by ext f; simp only [conv,zero_avg,add_zero]
  nsmul := nsmulRec

lemma push_add [AddCommMonoid β] (g : α →+ β) (P Q : Law α) :
    (P + Q).map g = P.map g + Q.map g := by
  ext f
  simp only [conv,map_apply,map_add]

lemma push_sum [AddCommMonoid β] (g : α →+ β) (s : Finset ι) (P : ι → Law α) :
    (∑ i ∈ s, P i).map g = ∑ i ∈ s, (P i).map g := by
  induction s using Finset.induction_on with
  | empty => ext f; simp
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,push_add,ih]

end

def Associated [Preorder α] (P : Law α) : Prop :=
  ∀ (f g : α → ℝ), Monotone f → Monotone g →
    P f * P g ≤ P (fun x => f x * g x)

lemma point_assoc [Preorder α] (a : α) : (point a).Associated :=
  fun _ _ _ _ => le_rfl

lemma chain [LinearOrder α] (P : Law α) : P.Associated := by
  intro f g hf hg
  have h : P (fun x => f x * P g + g x * P f) ≤
      P (fun x => f x * g x + P (fun y => g y * f y)) := by
    refine P.mono fun x => ?_
    rw [← P.mul, ← P.mul, ← P.add, ← P.const (f x * g x), ← P.add]
    refine P.mono fun y => ?_
    rcases le_total x y with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
  rw [P.add,P.mulR,P.mulR,P.add_const] at h
  have he : P (fun y => g y * f y) = P (fun y => f y * g y) := P.congr fun y => mul_comm _ _
  linarith

lemma Associated.anti [Preorder α] {P : Law α} (h : P.Associated)
    {f g : α → ℝ} (hf : Antitone f) (hg : Antitone g) :
    P f * P g ≤ P (fun x => f x * g x) := by
  have t := h (fun x => (-1)*f x) (fun x => (-1)*g x)
    (fun x y e => by simpa only [neg_one_mul, neg_le_neg_iff] using hf e)
    (fun x y e => by simpa only [neg_one_mul, neg_le_neg_iff] using hg e)
  rw [P.mul,P.mul] at t
  simpa only [neg_one_mul,neg_mul_neg] using t

lemma Associated.map [Preorder α] [Preorder β] {P : Law α}
    (h : P.Associated) {g : α → β} (hg : Monotone g) : (P.map g).Associated :=
  fun _ _ hf hv => h _ _ (hf.comp hg) (hv.comp hg)

lemma Associated.pair [Preorder α] [Preorder β] [Preorder γ]
    {P : Law α} {Q : Law β} (a : P.Associated) (b : Q.Associated)
    {k : α → β → γ} (u : ∀ y, Monotone fun x => k x y)
    (v : ∀ x, Monotone (k x)) :
    (P.bind fun x => Q.map (k x)).Associated := by
  intro f g hf hg
  have t (j : γ → ℝ) (hj : Monotone j) :
      Monotone fun x => Q (fun y => j (k x y)) :=
    fun _ _ e => Q.mono fun y => hj (u y e)
  exact (a _ _ (t f hf) (t g hg)).trans
    (P.mono fun x => b _ _ (hf.comp (v x)) (hg.comp (v x)))

lemma assoc_sum [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    {s : Finset ι} {X : ι → Law α} (h : ∀ i ∈ s, (X i).Associated) :
    (∑ i ∈ s, X i).Associated := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact point_assoc _
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).pair (ih fun i hi => h _ (mem_insert_of_mem hi))
      (k := (· + ·)) (fun _ _ _ e => add_le_add e le_rfl) (fun _ _ _ e => add_le_add le_rfl e)

end Law

end

end Bases
