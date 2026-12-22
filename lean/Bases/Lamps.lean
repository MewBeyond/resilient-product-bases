import Bases.Elementary
import Bases.Transitions

/-!
# A pair in a prescribed finite orbit

Rotation permutes the binary lamps. A single lit lamp has a full orbit under
rotation and odd total parity, so it has no square root.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

abbrev RingOfLamps (j : ℕ) := Cycle j → ZMod 2

def rotation (j : ℕ) : Action (Cycle j) (RingOfLamps j) where
  act a x i := x (a*i)
  ident f := by funext i; simp
  comp a b f := by funext i; simp [mul_assoc,mul_comm a b,mul_left_comm]
  add a f g := rfl

abbrev Lamp (j : ℕ) := Motion (rotation j)

namespace Lamp

variable {j : ℕ} [NeZero j]

def bulb (j : ℕ) : RingOfLamps j := fun x => if x = 1 then 1 else 0

def lamp (j : ℕ) : Lamp j := ⟨1,bulb j⟩

lemma parity (x : Lamp j) : (∑ i, (x*x).v i) = 0 := by
  change (∑ i, (x.v i + x.v (x.a*i))) = 0
  rw [sum_add_distrib, show (∑ i, x.v (x.a*i)) = ∑ i, x.v i from
    Equiv.sum_comp (Equiv.mulLeft x.a) x.v,CharTwo.add_self_eq_zero]

lemma impossible (x : Lamp j) : x*x ≠ lamp j := by
  intro h
  have t := parity x
  rw [h] at t
  simp [lamp,bulb] at t

omit [NeZero j] in
lemma commute (x : Lamp j) : lamp j*x=x*lamp j ↔ x.a = 1 := by
  constructor
  · intro e
    have q := Motion.commute e
    change bulb j+(rotation j).act 1 x.v = x.v+(rotation j).act x.a (bulb j) at q
    rw [Action.ident,add_comm] at q
    have u := congrFun (add_left_cancel q) 1
    by_contra b
    simp [rotation,bulb,b] at u
  intro e
  simp only [lamp,Motion.product,e,Action.ident,add_comm (bulb j)]

lemma central_lamps (j : ℕ) [NeZero j] :
    cent (lamp j) = orderR (RingOfLamps j) := by
  have a : central (lamp j) = (univ : Finset (RingOfLamps j)).image
      (fun v => (⟨1,v⟩ : Lamp j)) := by
    ext ⟨x,v⟩
    simp only [mem_central,commute,mem_image,mem_univ,true_and,Motion.mk.injEq]
    simp [eq_comm]
  rw [cent,a,card_image_of_injective,card_univ]; rfl
  exact fun _ _ e => congrArg Motion.v e

lemma lamp_size (j : ℕ) [NeZero j] : cl (lamp j) = j := by
  have q := cl_cent (lamp j)
  rw [central_lamps,Motion.order,show orderR (Cycle j) = (j:ℝ) by rw [orderR,Cycle.size]] at q
  exact mul_right_cancel₀ (order_pos _).ne' q

end Lamp

end

section

variable {H W : Type} [Group H] [Fintype H] [Group W] [Fintype W]

lemma slice_cent (g : H) (w : W) : cent (g,w) = cent g*cent w := by
  have u : central (g,w) = central g ×ˢ central w := by
    ext ⟨x,y⟩
    simp [mem_central]
  rw [cent,u,card_product,Nat.cast_mul]
  rfl

lemma slice_cl (H : Type) [Group H] [Fintype H] (w : W) : cl ((1:H),w) = cl w := by
  have v : cent (1:H) = orderR H := by
    have q := cl_cent (1:H)
    rwa [cl,orbit_unity,card_singleton,Nat.cast_one,one_mul] at q
  apply mul_right_cancel₀ (cent_pos ((1:H),w)).ne'
  rw [cl_cent,pair_order,slice_cent,v,mul_left_comm (cl w), cl_cent]

def fiber (H W : Type) [Group H] [Fintype W] : Finset (H × W) :=
  {1} ×ˢ univ

lemma slice_control (g : H × W) (e : g ∉ fiber H W) {q : ℝ}
    (t : Isolated q 1 (1:H)) : q*cent g ≤ 6*orderR (H × W) := by
  obtain ⟨x,y⟩ := g
  have z : x ∈ residueSet (1:H) := by
    simp [fiber] at e
    simp [residueSet,orbit_unity,Ne.symm e]
  have h : cent y ≤ orderR W := Nat.cast_le.mpr (card_le_univ _)
  rw [slice_cent, pair_order,←mul_assoc,←mul_assoc]
  exact mul_le_mul (t.small x z) h (cent_pos y).le (by have := order_pos H; positivity)

lemma fiber_budget {p q : ℝ} (hp : Chance p) (h : ℕ) (W : Type) [Group W] [Fintype W]
    (a : Isolated q 1 (1:H)) :
    intensity (H × W) h p ≤ orderR W +
      exp (3*(scale (H × W) p/q)) * bulk (logN (H × W)) h (scale (H × W) p) := by
  let d := 3*(scale (H × W) p/q)
  have pa := a.positive
  have n := scale_nn (H × W) p
  rw [intensity, ←sum_add_sum_compl (fiber H W)]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ 1 (fun i _ => (valid_failure hp.1 _ i).2)).trans ?_
    simp [fiber,orderR]
  rw [bulk,logN,exp_log (order_pos _),mul_left_comm]
  refine (sum_le_card_nsmul _ _ (exp d*psi h (scale (H × W) p)) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      (mul_nonneg (exp_pos _).le (psi_nn n h))
  intro y e
  apply small_class_error _ n (mu_nn hp.1 y) (by unfold d; positivity)
  apply le_trans _ (add_le_add_right (mu_lo hp y) _)
  unfold d
  rw [scale,← mul_assoc,rate_order]
  field_simp
  linarith [mul_le_mul_of_nonneg_right (slice_control y (mem_compl.mp e) a) (sq_nonneg p)]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} [NeZero j]

def necklace (j : ℕ) [NeZero j] (i : ℕ) := host ((affine i).G × Lamp j)

def lit (j : ℕ) [NeZero j] (i : ℕ) : (necklace j i).G := ((1:(affine i).G),Lamp.lamp j)

lemma lit_cl (j : ℕ) [NeZero j] (i : ℕ) : cl (lit j i) = j :=
  (slice_cl (affine i).G (Lamp.lamp j)).trans (Lamp.lamp_size j)

lemma lit_zero (j : ℕ) [NeZero j] (i : ℕ) : rt (lit j i) = 0 :=
  rootless fun x h => Lamp.impossible x.2 (congrArg Prod.snd h)

lemma necklace_size (j : ℕ) [NeZero j] (i : ℕ) :
    (necklace j i).n = (affine i).n * orderR (Lamp j) := pair_order

lemma necklace_large (j : ℕ) [NeZero j] : Tendsto (fun i => (necklace j i).n) atTop atTop := by
  simp only [necklace_size]
  exact affine_witness.large.atTop_mul_const (order_pos _)

lemma necklace_log (j : ℕ) [NeZero j] :
    Null atTop (fun i => (necklace j i).L/tri i) := by
  have t := affine_witness.weight
  have v := nadd ((tendsto_const_nhds (x := log (3*orderR (Lamp j)))).div_atTop t)
    (nconst 4 (log_power_div t 1))
  apply nbound v
  filter_upwards [eventually_pos t] with i hi
  refine ⟨div_nonneg (necklace j i).L_nn hi.le,?_⟩
  have b : (necklace j i).n ≤ 3*orderR (Lamp j)*(tri i)^4 := by
    rw [necklace_size,mul_right_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_right (affine_witness.exceptional i).size (order_pos _).le
  have h := order_pos (Lamp j)
  have r := log_le_log (necklace j i).n_pos b
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at r
  rw [pow_one,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right r hi.le

end

end Bases
