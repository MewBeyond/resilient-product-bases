import Bases.Stopped

/-!
# A bounded test detecting errors of either sign

The linear part of the generating-function difference is the signed marginal
error. The stopped bound controls the remainder uniformly down to small arguments.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J H U : Finset ι}
variable {a z : ℝ} {f : Finset ι → ℝ}

def tilted (z : ℝ) (S : Finset ι) := (1-z)^S.card

lemma tilted_test (h : Chance z) : Test (@tilted ι z) :=
  fun _ => ⟨pow_nonneg (sub_nonneg.mpr h.2) _,pow_le_one₀
    (sub_nonneg.mpr h.2) (sub_le_self _ h.1)⟩

def thinner (P Q : Law (Finset ι)) (z : ℝ) (J U : Finset ι) :=
  restrictAvg P J U (tilted z) - restrictAvg Q J U (tilted z)

lemma tilt_step (P : Law (Finset ι)) (z : ℝ) (J : Finset ι) {i : ι} (hi : i ∉ H) :
    restrictAvg P J (insert i H) (tilted z) =
    restrictAvg P J H (tilted z) - z*restrictAvg P (insert i J) H (tilted z) := by
  rw [restrict_step]
  have e : restrictAvg P (insert i J) H (fun S => tilted z (insert i S)) =
      (1-z)*restrictAvg P (insert i J) H (tilted z) := by
    unfold restrictAvg
    rw [← Law.mul]
    apply P.congr
    intro S
    dsimp only [tilted]
    rw [card_insert_of_notMem (fun h => hi (mem_inter.mp h).2),pow_succ]
    ring
  rw [e]
  ring

lemma thinner_step (P Q : Law (Finset ι)) (z : ℝ) (J : Finset ι) {i : ι} (hi : i ∉ H) :
    thinner P Q z J (insert i H) =
      thinner P Q z J H - z*thinner P Q z (insert i J) H := by
  unfold thinner
  rw [tilt_step _ _ _ hi,tilt_step _ _ _ hi]
  ring

lemma thinner_base (P Q : Law (Finset ι)) (z : ℝ) (J : Finset ι) :
    thinner P Q z J ∅ = joint P J - joint Q J := by
  simp [thinner,restrictAvg,tilted,joint]

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J H U : Finset ι}
variable {a z : ℝ} {f : Finset ι → ℝ}

lemma Truncated.first (d : Truncated P Q a U) (u : J ⊆ U) (w : H ⊆ U)
    (b : a*4^J.card ≤ 2) (hz : Chance z) :
    |thinner P Q z J H - (joint P J - joint Q J)| ≤ z*(a*4^J.card)*weight Q J H := by
  induction H using Finset.induction_on with
  | empty =>
    rw [thinner_base,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg hz.1 (mul_nonneg d.1 (by positivity))) (weight_nn ..)
  | @insert i H hi ih =>
    obtain ⟨v,r⟩ := insert_subset_iff.mp w
    have t := budget_incr i J d.1
    have a₀ : 0 ≤ a*4^(insert i J).card := mul_nonneg d.1 (by positivity)
    have g := d.recursion (insert_subset_iff.mpr ⟨v,u⟩) r (tilted_test hz)
      (by linarith only [t,b])
    have e : |z*thinner P Q z (insert i J) H| ≤ z*(8*(a*4^J.card)*weight Q (insert i J) H) := by
      rw [abs_mul,abs_of_nonneg hz.1]
      exact mul_le_mul_of_nonneg_left (g.trans
        (mul_le_mul_of_nonneg_right (by linarith only [t,a₀]) (weight_nn ..))) hz.1
    rw [thinner_step P Q z J hi,weighted_rec Q J hi,abs_le]
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,
      (abs_le.mp (ih r)).1,(abs_le.mp (ih r)).2]

lemma Truncated.second (d : Truncated P Q a U) (w : H ⊆ U)
    (b : a ≤ 1/2) (hz : Chance z) :
    |thinner P Q z ∅ H + z * ∑ i ∈ H, (marg P i - marg Q i)| ≤ z^2*a*weight Q ∅ H := by
  induction H using Finset.induction_on with
  | empty =>
    have u (R : Law (Finset ι)) : joint R ∅ = 1 := R.fixed fun _ => flag_yes (empty_subset _)
    simp [thinner_base,u]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) d.1) (weight_nn ..)
  | @insert i H hi ih =>
    obtain ⟨v,r⟩ := insert_subset_iff.mp w
    have g := d.first (singleton_subset_iff.mpr v) r (by rw [card_singleton,pow_one];linarith) hz
    rw [card_singleton,pow_one] at g
    have e : |z*(thinner P Q z {i} H - (marg P i - marg Q i))| ≤
        z*(z*(a*8)*weight Q {i} H) := by
      rw [abs_mul,abs_of_nonneg hz.1]
      refine mul_le_mul_of_nonneg_left (g.trans ?_) hz.1
      have := d.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith) hz.1) (weight_nn ..)
    rw [thinner_step P Q z ∅ hi,weighted_rec Q ∅ hi,sum_insert hi,insert_empty_eq,abs_le]
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,
      (abs_le.mp (ih r)).1,(abs_le.mp (ih r)).2]

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J H U : Finset ι}
variable {a z : ℝ} {f : Finset ι → ℝ}

lemma Truncated.detect (d : Truncated P Q a U) (b : a ≤ 1/2) (hz : Chance z) :
    z*(∑ i ∈ U, (marg P i - marg Q i)) ≤ TV P Q + z^2*a*Q (fun S => 9^(S∩U).card) := by
  have e := d.second (Subset.rfl) b hz
  have k : |thinner P Q z ∅ U| ≤ TV P Q := by
    simpa [thinner,restrictAvg,contains] using
      ((tilted_test hz).comp (fun S : Finset ι => S∩U)).bound P Q
  have w : weight Q ∅ U = Q (fun S => 9^(S∩U).card) := by
    simp [weight,restrictAvg,contains]
  rw [w] at e
  linarith [(abs_le.mp e).2,(abs_le.mp k).1]

def ray := exp (-80)/36864

lemma ray_pos : 0 < ray := by unfold ray; positivity
lemma ray_ok : Chance ray := by
  have t : exp (-80) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  exact ⟨ray_pos.le,by unfold ray; linarith⟩

lemma ray_cost (t : ℝ) : ray^2 * (288*t) * exp 80 = ray/128*t := by
  have h : ray*exp 80 = 1/36864 := by
    unfold ray
    rw [div_mul_eq_mul_div,← exp_add,neg_add_cancel,exp_zero]
  linarith [congrArg (fun u => ray*t*u) h]

end

end Bases
