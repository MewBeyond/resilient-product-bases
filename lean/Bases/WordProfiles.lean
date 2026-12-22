import Bases.Exposure
import Bases.WeightedSlices

/-!
# A common-sample bound for fixed subsets and words

A second difference handles the binomial size. For repeated draws we
sum the first differences and use the exponential cost of duplicates.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases
namespace Profile

set_option autoImplicit false
set_option maxHeartbeats 650000

open Switch
variable {G : Type} [Group G] [Fintype G]
variable {p : ℝ} {h : ℕ} {A B : Edges G} {S e U K : Finset G}
variable {v : G → ℕ} {i j g : G}

variable {m k : ℕ} {b : ℝ} {F : Scores G → ℝ}

lemma profile_fixed (d : Room G m p b) (u : ∀ g ∈ U, rt g*p ≤ b*scale G p)
    (h : ℕ) (hf : Test F) :
    |fixed G m (value U h F) - draw G p (value U h F)| ≤
      320*m*(b*p)^2*second (observed G .matching h p) U := by
  obtain ⟨a,q,c⟩ := switch_room d
  have e : Domination (value U h F) (squareCount U h) m (b*p) (F (fun _ _ => h)) :=
    ⟨square_anti ..,fun _ => sq_nonneg _,d.size,d.pos.le.trans a,
      (div_le_div_of_nonneg_right (by norm_num) (order_pos G).le).trans q,
      c,alone_value hf U h, switch_hess d u h hf⟩
  have v := e.fixed_error d.chance d.exact_m d.size_pos
  rw [square_average] at v
  exact v

lemma draw_loss (d : Room G m p b) (u : ∀ g ∈ U, rt g*p ≤ b*scale G p)
    (h : ℕ) (hf : Test F) (j : ℕ) (hj : j ≤ m) :
    |stepD (turn (value U h F)) j| ≤ 4*(b*p)*turn (countLow U h) j := by
  have x := order_pos G
  have c : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hs : (m:ℝ) ≤ orderR G/2 := by
    rw [d.exact_m]
    linarith [mul_le_mul_of_nonneg_left d.small x.le]
  have w : j ≤ Fintype.card G := by
    have g : (j:ℝ) ≤ orderR G := by linarith
    unfold orderR at g
    exact_mod_cast g
  have v : |turn (difference (value U h F)) j| ≤ b*p*taper m j*turn (countLow U h) j :=
    turn_absolute w fun S hs => by rw [← hs];exact (first_mean hf ..).trans (switch_scale d u h S)
  rw [turn_difference _ w,abs_mul] at v
  have t : taper m j ≤ 2 := by
    rw [taper]
    have v : 0 < (m:ℝ) := by exact_mod_cast d.size_pos
    linarith [(div_le_one v).mpr c]
  have lo : 1/2 ≤ |1-(j:ℝ)/orderR G| :=
    le_trans (by linarith [(div_le_iff₀ x).mpr (by linarith : (j:ℝ) ≤ 1/2*orderR G)])
      (le_abs_self _)
  have z := turn_nn (f := countLow U h) (fun _ => Nat.cast_nonneg _) j
  have m1 := mul_le_mul_of_nonneg_left t (d.pos.le.trans (switch_room d).1)
  linarith only [v,mul_le_mul_of_nonneg_right m1 z,
    mul_le_mul_of_nonneg_left lo (abs_nonneg (stepD (turn (value U h F)) j))]

lemma late (d : Room G m p b) (u : ∀ g ∈ U, rt g*p ≤ b*scale G p)
    (a : b*p ≤ 1/16) (h : ℕ) (kj : k ≤ m) :
    turn (countLow U h) k ≤ exp (8*(b*p)*((m:ℝ)-k))*turn (countLow U h) m := by
  have hs : (m:ℝ) ≤ orderR G/2 := by
    rw [d.exact_m]
    linarith [mul_le_mul_of_nonneg_left d.small (order_pos G).le]
  have q : countLow U h = (fun S => ∑ i ∈ U, missedBy {i} .matching h S) :=
    funext (weak_sum U h)
  rw [q,turn,turn,Law.sum,Law.sum,mul_sum]
  apply sum_le_sum
  intro g hg
  have e : Smooth (missedBy {g} .matching h) m (b*p) := by
    simpa only [slopeCap,card_singleton,Nat.cast_one,mul_one] using
      smooth_miss d (singleton_nonempty g) (fun i hi => u i (singleton_subset_iff.mpr hg hi))
        .matching h
  exact e.lose d.size_pos hs a kj

lemma shift_cost (d : Room G m p b) (u : ∀ g ∈ U, rt g*p ≤ b*scale G p)
    (a : b*p ≤ 1/16) (h : ℕ) (hf : Test F) (kj : k ≤ m) :
    |turn (value U h F) k - turn (value U h F) m| ≤
      (exp (8*(b*p)*((m:ℝ)-k))-1)*turn (countLow U h) m := by
  induction kj using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    have bp := d.pos.le.trans (switch_room d).1
    have c := draw_loss d u h hf j hj.le
    rw [stepD,abs_sub_comm] at c
    refine (abs_sub_le _ (turn (value U h F) (j+1)) _).trans ?_
    have v := late d u a h hj.le
    have z : exp (8*(b*p)*((m:ℝ)-(j+1:ℕ))) ≤
        exp (8*(b*p)*((m:ℝ)-j))*(1-4*(b*p)) := by
      rw [Nat.cast_add,Nat.cast_one,show 8*(b*p)*((m:ℝ)-(j+1)) =
        8*(b*p)*((m:ℝ)-j) + -(8*(b*p)) by ring,exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine (linear_mass (by positivity)).trans ?_
      nlinarith
    have w := turn_nn (f := countLow U h) (fun _ => Nat.cast_nonneg _) m
    linarith only [ih,c,mul_le_mul_of_nonneg_left v (show 0 ≤ 4*(b*p) by positivity),
      mul_le_mul_of_nonneg_right z w]

lemma profile_words (d : Room G m p b) (u : ∀ g ∈ U, rt g*p ≤ b*scale G p)
    (a : b*p ≤ 1/16) (b0 : m*(b*p)^2 ≤ 1/128) (h : ℕ) (hf : Test F) :
    |iid G m (value U h F) - fixed G m (value U h F)| ≤
      32*(m*(b*p)^2)*second ((fixed G m).map (defects .matching h)) U := by
  have bp := d.pos.le.trans (switch_room d).1
  let V := value U h F
  let W := countLow U h
  have z : 0 ≤ 8*(b*p) := by positivity
  have c : exp (8*(b*p))-1 ≤ 16*(b*p) := by linarith [exp_budget z (by linarith)]
  have k := (cost_repeats z d.exact_m).trans (exp_le_exp.mpr
    (show (m:ℝ)*((exp (8*(b*p))-1)*p) ≤ 16*m*(b*p)^2 by
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul c (switch_room d).1 d.pos.le
        (by positivity)) (Nat.cast_nonneg m)]))
  have g := exp_budget (show 0 ≤ 16*m*(b*p)^2 by positivity) (by linarith)
  have t := iid_le (ι := G) m (fun S hs => shift_cost d u a h hf hs)
  rw [Law.mulR,Law.sub,Law.const] at t
  change |iid G m V - turn V m| ≤ _
  rw [← turn_card (iid_sym G m) V,← (iid G m).const (turn V m),← Law.sub]
  refine (iid G m).abs.trans (t.trans ?_)
  have w : turn W m ≤ second ((fixed G m).map (defects .matching h)) U := by
    rw [← square_average]
    exact (fixed G m).mono (count_sq U h)
  refine (mul_le_mul_of_nonneg_right ?_ (turn_nn (f := W) (fun _ => Nat.cast_nonneg _) m)).trans
    (mul_le_mul_of_nonneg_left w (by positivity))
  linarith only [k,g]

end Profile
end Bases
