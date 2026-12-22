import Bases.Curvature

/-!
# Centered size bounds for tests of either sign

We control differences on a slice by the expected weight on that slice.
The first variation at the target size cancels under binomial averaging.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases
namespace Profile

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p : ℝ}

variable {ι : Type} [Fintype ι] [Nonempty ι] {m i : ℕ} {a c : ℝ}
variable {f W : Finset ι → ℝ}

/-- The test can oscillate. Only its majorant is required to be decreasing. -/
structure Domination {ι : Type} [Fintype ι] [Nonempty ι]
    (f W : Finset ι → ℝ) (m : ℕ) (a c : ℝ) : Prop where
  anti : Antitone W
  nn : ∀ S, 0 ≤ W S
  size : 4 ≤ orderR ι
  positive : 0 ≤ a
  scale : 1/orderR ι ≤ a^2
  broad : (m:ℝ) ≤ a*orderR ι
  center : ∀ S, |f S-c| ≤ W S
  hess : ∀ S, |difference (difference f) S| ≤ 4*(a*taper m S.card)^2*W S

namespace Domination

variable (e : Domination f W m a c)
include e

lemma drift (j : ℕ) : |stepD (turn f) j| ≤ 2 * turn W j := by
  have u (j : ℕ) : |turn f j - c| ≤ turn W j := by
    have h := (fixed ι j).bound (g := fun _ => c) e.center
    rw [Law.const] at h
    exact h
  unfold stepD
  rw [abs_sub_comm]
  linarith only [abs_sub_le (turn f j) c (turn f (j+1)),u j,
    (abs_sub_comm c (turn f (j+1))).trans_le (u _),turn_down e.anti j]

lemma far (hm : 1 ≤ m) (hi : orderR ι/2 ≤ (i:ℝ)+1) :
    |stepD (stepD (turn f)) i| ≤ 64*a^2*taper m i^2 * turn W i := by
  have y : 0 < (m:ℝ) := by exact_mod_cast hm
  have v : 1/4 ≤ a*taper m i := by
    have t : orderR ι/4 ≤ i := by linarith [e.size]
    rw [taper,mul_add,mul_one]
    apply le_add_of_nonneg_of_le e.positive
    rw [← mul_div_assoc,le_div_iff₀ y]
    linarith [e.broad,mul_le_mul_of_nonneg_left t e.positive]
  have z := pow_le_pow_left₀ (by norm_num) v 2
  rw [mul_pow] at z
  change |stepD (turn f) (i+1)-stepD (turn f) i| ≤ _
  linarith only [e.drift (i+1),e.drift i,turn_down e.anti i,
    abs_sub (stepD (turn f) (i+1)) (stepD (turn f) i),
    mul_le_mul_of_nonneg_right z (turn_nn e.nn i)]

lemma interior (hi : (i:ℝ)+1 ≤ orderR ι/2) :
    |stepD (stepD (turn f)) i| ≤ 64*a^2*taper m i^2 * turn W i := by
  have u := order_pos ι
  have h : i+1 ≤ Fintype.card ι := by
    have v : (i:ℝ)+1 ≤ orderR ι := by linarith
    unfold orderR at v
    exact_mod_cast v
  have t : |turn (difference (difference f)) i| ≤ 4*(a*taper m i)^2 * turn W i :=
    turn_absolute (by omega) fun S hs => by rw [← hs];exact e.hess S
  rw [turn_mixed _ h] at t
  have k : 1/2 ≤ 1 - ((i:ℝ)+1)/orderR ι := by
    linarith [(div_le_iff₀ u).mpr (show (i:ℝ)+1 ≤ 1/2*orderR ι by linarith)]
  have b : 1/2 ≤ 1 - (i:ℝ)/orderR ι := by
    linarith [(div_le_iff₀ u).mpr (show (i:ℝ) ≤ 1/2*orderR ι by linarith)]
  have l := turn_nn e.nn i
  have w : |stepD (turn f) i*(1-(i:ℝ)/orderR ι)/orderR ι| ≤ (a*taper m i)^2*(2*turn W i) := by
    rw [abs_div,abs_mul,abs_of_pos u,abs_of_nonneg (by linarith : 0 ≤ 1-(i:ℝ)/orderR ι)]
    have g : a ≤ a*taper m i := le_mul_of_one_le_right e.positive (taper_one m i)
    rw [div_eq_mul_one_div,mul_comm _ (2*turn W i)]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _)
        (sub_le_self _ (by positivity))).trans (e.drift i))
      (e.scale.trans (pow_le_pow_left₀ e.positive g 2)) (by positivity) (by positivity)
  have y := mul_le_mul_of_nonneg_left (mul_le_mul b k (by norm_num) (by linarith))
    (abs_nonneg (stepD (stepD (turn f)) i))
  let D := stepD (stepD (turn f)) i
  let d := stepD (turn f) i
  let q := 1 - (i:ℝ)/orderR ι
  let r := 1 - ((i:ℝ)+1)/orderR ι
  have z := abs_sub_le (D*(q*r)) (d*q/orderR ι) 0
  simp only [sub_zero] at z
  rw [abs_mul D,abs_of_nonneg (show 0 ≤ q*r from mul_nonneg (by unfold q;linarith)
    (by unfold r;linarith))] at z
  unfold D d q r at z
  linarith [mul_nonneg (sq_nonneg (a*taper m i)) l]

theorem fixed_error (hp : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m) :
    |turn f m - draw ι p f| ≤ 320*m*a^2*draw ι p W := by
  have b (j : ℕ) : |stepD (stepD (turn f)) j| ≤ 64*a^2*taper m j^2 * turn W j :=
    (le_total _ _).elim e.interior (e.far hm)
  have r := draw_taylor hp s (turn f)
  rw [turn_card (coin_sym _ hp) f,abs_sub_comm] at r
  apply r.trans
  have g := (draw ι p).mono fun S => b S.card
  simp_rw [mul_assoc (64*a^2),Law.mul] at g
  have y := g.trans (mul_le_mul_of_nonneg_left (weighted_draw hp s hm e.anti e.nn)
    (show 0 ≤ 64*a^2 by positivity))
  exact (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg m)).trans_eq (by ring)

end Domination

end Profile
end Bases
