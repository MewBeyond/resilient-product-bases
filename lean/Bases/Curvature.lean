import Bases.Slices

/-!
# First and second differences under independent insertions

Express two uniform insertions in terms of adjacent slice differences. Near the
top of the size range use monotonicity to avoid dividing by a small probability.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

def taper (m j : ℕ) : ℝ := 1+(j:ℝ)/m

lemma taper_mono (m : ℕ) : Monotone (taper m) :=
  fun _ _ h => add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

lemma taper_one (m j : ℕ) : 1 ≤ taper m j := le_add_of_nonneg_right (by positivity)

lemma draw_square (h : Chance p) (s : (m:ℝ) = orderR ι*p) :
    draw ι p (fun S => (S.card:ℝ)^2) ≤ (m:ℝ)*(m+1) := by
  simp_rw [sq]
  rw [draw_gradient h (fun S => (S.card:ℝ))]
  have t (i : ι) : draw ι p (fun S => ((insert i S).card:ℝ)) ≤ m+1 := by
    rw [s,← draw_total _ h, total_card,← Law.const (draw ι p) 1,← Law.add]
    exact Law.mono _ fun S => by exact_mod_cast card_insert_le i S
  have a := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (t i) h.1
  rw [sum_const,nsmul_eq_mul,card_univ,← orderR,← mul_assoc,← s] at a
  exact a

lemma draw_taper (h : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m) :
    draw ι p (fun S => taper m S.card^2) ≤ 5 := by
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have b : 0 < (m:ℝ) := by linarith
  have v (j : ℕ) : taper m j^2 = (1 + (2/(m:ℝ))*j) + (1/(m:ℝ)^2)*(j:ℝ)^2 := by
    unfold taper
    ring
  simp_rw [v]
  rw [Law.add,Law.add,Law.const,Law.mul,Law.mul,← total_card,draw_total _ h,← s,
    div_mul_cancel₀ _ b.ne']
  have z := draw_square h s
  have w : 1/(m:ℝ)^2*draw ι p (fun S => (S.card:ℝ)^2) ≤ 2 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma weighted_draw (h : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m)
    (hf : Antitone f) (hn : ∀ S, 0 ≤ f S) :
    draw ι p (fun S => taper m S.card^2 * turn f S.card) ≤ 5 * draw ι p f := by
  let g := fun S : Finset ι => -(1:ℝ)*taper m S.card^2
  have a : Antitone g := fun S T e => mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (zero_le_one.trans (taper_one ..))
      (taper_mono _ (card_le_card e)) _) (by norm_num)
  have z : Antitone (fun S : Finset ι => turn f S.card) :=
    fun _ T e => turn_anti hf (card_le_card e) (card_le_univ T)
  have w : (draw ι p).Associated := harris (fun _ => h) univ
  have v := w.anti a z
  unfold g at v
  simp only [mul_assoc,Law.mul,turn_card (coin_sym _ h)] at v
  linarith [mul_le_mul_of_nonneg_right (draw_taper h s hm) ((draw ι p).lower hn)]

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

lemma turn_last (f : Finset ι → ℝ) (h : Fintype.card ι ≤ j) : turn f j = f univ := by
  rcases h.eq_or_lt with e|e
  · apply fixed_avg e.ge
    intro S a
    rw [eq_of_subset_of_card_le (subset_univ S) (by rw [card_univ,a,e])]
  simp only [turn,fixed,dif_neg e.not_ge]
  rfl

lemma turn_down (hf : Antitone f) (j : ℕ) : turn f (j+1) ≤ turn f j := by
  rcases lt_or_ge j (Fintype.card ι) with e|e
  · exact turn_anti hf (by omega) e
  rw [turn_last _ (by omega),turn_last _ e]

lemma unit_curvature (hf : Antitone f) (hn : ∀ S, 0 ≤ f S) (j : ℕ) :
    |stepD (stepD (turn f)) j| ≤ turn f j := by
  unfold stepD
  rw [abs_le]
  constructor <;> linarith [turn_down hf j,turn_down hf (j+1),turn_nn hn (j+2)]

variable [Nonempty ι]

structure Smooth (f : Finset ι → ℝ) (m : ℕ) (a : ℝ) : Prop where
  anti : Antitone f
  nn : ∀ S, 0 ≤ f S
  size : 4 ≤ orderR ι
  positive : 0 ≤ a
  scale : 1/orderR ι ≤ a^2
  large : (m:ℝ) ≤ a*orderR ι
  grad : ∀ S, -difference f S ≤ (a*taper m S.card)*f S
  hess : ∀ S, |difference (difference f) S| ≤ 2*(a*taper m S.card)^2*f S

omit [Nonempty ι] in
lemma turn_absolute {a : ℝ} {g : Finset ι → ℝ} (h : j ≤ Fintype.card ι)
    (v : ∀ S, S.card = j → |g S| ≤ a*f S) :
    |turn g j| ≤ a*turn f j := by
  have r := fixed_bound (f := fun S => |g S|) (g := fun S => a*f S) h v
  rw [turn,turn,Law.mul] at r
  have b := Law.bound (fixed ι j) (f := g) (g := fun _ => 0) (h := fun S => |g S|)
    (fun _ => by simp)
  rw [Law.const,sub_zero] at b
  exact b.trans r

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

variable [Nonempty ι]

namespace Smooth

variable (e : Smooth f m a)
include e

lemma large_index (hm : 1 ≤ m) (hi : orderR ι/2 ≤ (j:ℝ)+1) :
    1/4 ≤ a*taper m j := by
  have y : 0 < (m:ℝ) := by exact_mod_cast hm
  have u := order_pos ι
  have t : orderR ι/4 ≤ j := by linarith [e.size]
  rw [taper,mul_add,mul_one]
  apply le_add_of_nonneg_of_le e.positive
  rw [← mul_div_assoc,le_div_iff₀ y]
  linarith [e.large,mul_le_mul_of_nonneg_left t e.positive]

lemma small_index (hi : (j:ℝ)+1 ≤ orderR ι/2) :
    |stepD (stepD (turn f)) j| ≤ 16*a^2*taper m j^2 * turn f j := by
  have u := order_pos ι
  have h : j+1 ≤ Fintype.card ι := by
    have v : (j:ℝ)+1 ≤ orderR ι := by linarith
    unfold orderR at v
    exact_mod_cast v
  have t : |turn (difference (difference f)) j| ≤ 2*(a*taper m j)^2 * turn f j :=
    turn_absolute (by omega) fun S hs => by rw [← hs];exact e.hess S
  rw [turn_mixed _ h] at t
  have k : 1/2 ≤ 1 - ((j:ℝ)+1)/orderR ι := by
    linarith [(div_le_iff₀ u).mpr (show (j:ℝ)+1 ≤ 1/2*orderR ι by linarith)]
  have b : 1/2 ≤ 1 - (j:ℝ)/orderR ι := by
    linarith [(div_le_iff₀ u).mpr (show (j:ℝ) ≤ 1/2*orderR ι by linarith)]
  have l := turn_nn e.nn j
  have w : |stepD (turn f) j*(1-(j:ℝ)/orderR ι)/orderR ι| ≤ (a*taper m j)^2*turn f j := by
    rw [abs_div,abs_mul,abs_of_pos u,abs_of_nonneg (by linarith : 0 ≤ 1-(j:ℝ)/orderR ι)]
    have c : |stepD (turn f) j| ≤ turn f j := by
      rw [stepD,abs_le]
      constructor <;> linarith [turn_down e.anti j,turn_nn e.nn (j+1)]
    have g : a ≤ a*taper m j := le_mul_of_one_le_right e.positive (taper_one m j)
    rw [div_eq_mul_one_div]
    rw [mul_comm _ (turn f j)]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _)
        (sub_le_self _ (by positivity))).trans c)
      (e.scale.trans (pow_le_pow_left₀ e.positive g 2)) (by positivity) l
  have y := mul_le_mul_of_nonneg_left (mul_le_mul b k (by norm_num) (by linarith))
    (abs_nonneg (stepD (stepD (turn f)) j))
  let D := stepD (stepD (turn f)) j
  let d := stepD (turn f) j
  let q := 1 - (j:ℝ)/orderR ι
  let r := 1 - ((j:ℝ)+1)/orderR ι
  have z := abs_sub_le (D*(q*r)) (d*q/orderR ι) 0
  simp only [sub_zero] at z
  rw [abs_mul D,abs_of_nonneg (show 0 ≤ q*r from mul_nonneg (by unfold q;linarith)
    (by unfold r;linarith))] at z
  unfold D d q r at z
  linarith [mul_nonneg (sq_nonneg (a*taper m j)) l]

end Smooth

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

variable [Nonempty ι]

namespace Smooth

variable (e : Smooth f m a)
include e

lemma curvature (hm : 1 ≤ m) (j : ℕ) :
    |stepD (stepD (turn f)) j| ≤ 16*a^2*taper m j^2 * turn f j := by
  rcases le_total ((j:ℝ)+1) (orderR ι/2) with h|h
  · exact e.small_index h
  apply (unit_curvature e.anti e.nn j).trans
  apply le_mul_of_one_le_left (turn_nn e.nn _)
  linarith [pow_le_pow_left₀ (by norm_num) (e.large_index hm h) 2]

theorem fixed_error (hp : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m) :
    |turn f m - draw ι p f| ≤ 80*m*a^2*draw ι p f := by
  have r := draw_taylor hp s (turn f)
  rw [turn_card (coin_sym _ hp) f,abs_sub_comm] at r
  apply r.trans
  have g := (draw ι p).mono fun S => e.curvature hm S.card
  simp_rw [mul_assoc (16*a^2),Law.mul] at g
  have y := g.trans (mul_le_mul_of_nonneg_left (weighted_draw hp s hm e.anti e.nn)
    (show 0 ≤ 16*a^2 by positivity))
  exact (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg m)).trans_eq (by ring)

lemma fixed_step (hj : j ≤ m) (hs : (m:ℝ) ≤ orderR ι/2) (hm : 1 ≤ m) :
    (1-4*a)*turn f j ≤ turn f (j+1) := by
  have x := order_pos ι
  have c : (j:ℝ) ≤ m := by exact_mod_cast hj
  have w : j ≤ Fintype.card ι := by
    have k : (j:ℝ) ≤ orderR ι := by linarith
    unfold orderR at k
    exact_mod_cast k
  have v : turn (fun S => 0-difference f S) j ≤ turn (fun S => (a*taper m j)*f S) j := by
    refine fixed_bound w fun S b => ?_
    rw [zero_sub,← b]
    exact e.grad S
  rw [turn_diff,turn_difference _ w,stepD,turn,Law.const] at v
  simp only [turn,Law.mul] at v
  change 0 - ((turn f (j+1)-turn f j) * _) ≤ _ * turn f j at v
  have t : taper m j ≤ 2 := by
    rw [taper]
    have u : 0 < (m:ℝ) := by exact_mod_cast hm
    linarith [(div_le_one u).mpr c]
  have b : (j:ℝ)/orderR ι ≤ 1/2 := (div_le_iff₀ x).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (turn_down e.anti j)),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t e.positive) (turn_nn e.nn j)]

end Smooth

end

end Bases
