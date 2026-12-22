import Bases.PairedSteps

/-!
# Scalar estimates for a prefix of inspected labels

The switch error is quadratic in the mean times a lower-tail cost. Stop
when the fourth power of the mean pays the reciprocal switching fee.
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

variable {l : ℕ} {b : ℝ} {x y w ε : ℝ}

/-- When the mean is well above the budget, four powers suffice. -/
def high (l : ℕ) (w : ℝ) := 128*((l:ℝ)+1) ≤ w

def cut (l : ℕ) (w ε : ℝ) := high l w ∧ 1 ≤ ε*w^4

def modest (l : ℕ) (w ε : ℝ) :=
  w ≤ 256*((l:ℝ)+1) ∨ high l w ∧ ε*w^4 ≤ 16

lemma high.decay (u : high l w) :
    w^4 * exp ((l:ℝ)+16-3*w/8) ≤ 6144 := by
  have c : (l:ℝ)+16-3*w/8 ≤ -(w/4) := by unfold high at u; linarith
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr c) (by positivity)).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have q := Real.pow_div_factorial_le_exp (w/4) (by unfold high at u; linarith) 4
  norm_num [Nat.factorial] at q
  linarith only [q]

lemma cut.tail (k : cut l w ε) (v : 0 ≤ ε) :
    exp ((l:ℝ) - 3*w/8) ≤ 6144*ε := by
  refine (exp_le_exp.mpr (by linarith : (l:ℝ) - 3*w/8 ≤ (l:ℝ)+16-3*w/8)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left k.1.decay v,
    mul_le_mul_of_nonneg_right k.2 (exp_pos ((l:ℝ)+16-3*w/8)).le]

lemma modest_of_previous (x0 : 0 ≤ x) (d : x ≤ y+1)
    (ny : ¬ cut l y ε) : modest l x ε := by
  by_cases w : x ≤ 256*((l:ℝ)+1)
  · exact Or.inl w
  have hy : high l y := by unfold high; linarith
  have v : ε*y^4 < 1 := lt_of_not_ge fun a => ny ⟨hy,a⟩
  refine Or.inr ⟨by unfold high; linarith,?_⟩
  rcases le_total ε 0 with t|t
  · exact (mul_nonpos_of_nonpos_of_nonneg t (by positivity)).trans (by norm_num)
  have a := pow_le_pow_left₀ x0 (by linarith : x ≤ 2*y) 4
  linarith only [v,mul_le_mul_of_nonneg_left a t]

lemma small_budget (hw : 0 ≤ w) (he : 0 ≤ ε) (v : w ≤ 256*((l:ℝ)+1)) :
    2000*ε*(w+w^2) ≤ 400000000*ε*((l:ℝ)+1)^2 := by
  have h : (l:ℝ)+1 ≤ ((l:ℝ)+1)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left v he,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw v 2) he,
    mul_le_mul_of_nonneg_left h he,mul_nonneg he (sq_nonneg ((l:ℝ)+1))]

lemma medium_budget (he : 0 ≤ ε) (py : 0 ≤ p) (hp : p ≤ ε) (u : high l w)
    (h : ε*w^4 ≤ 16) :
    let a := 2000*ε*(w+w^2)
    a*(exp ((l:ℝ)+16-3*w/8)+a+32*p*w) ≤ 400000000*ε*((l:ℝ)+1)^2 := by
  have hy : 1 ≤ w := by unfold high at u; linarith
  have w2 : w ≤ w^2 := by nlinarith
  have s : 0 ≤ w := by linarith
  have a : 2000*ε*(w+w^2) ≤ 4000*ε*w^2 :=
    by linarith only [mul_le_mul_of_nonneg_left w2 he]
  have b : 2000*ε*(w+w^2)+32*p*w ≤ 4032*ε*w^2 := by
    linarith only [a, mul_le_mul hp w2 s he]
  have e : w^2 * exp ((l:ℝ)+16-3*w/8) ≤ 6144 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by decide : 2 ≤ 4))
      (exp_pos _).le).trans u.decay
  intro a'
  refine (mul_le_mul a (show exp ((l:ℝ)+16-3*w/8)+a'+32*p*w ≤
    exp ((l:ℝ)+16-3*w/8)+4032*ε*w^2 by unfold a'; linarith only [b])
    (by unfold a'; positivity) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h he,mul_le_mul_of_nonneg_left e he,
    mul_le_mul_of_nonneg_left (show 1 ≤ ((l:ℝ)+1)^2 by nlinarith [Nat.cast_nonneg (α := ℝ) l]) he,he]

lemma weight_nn (U : Finset G) (h : ℕ) (hp : 0 ≤ p) : 0 ≤ weightAt U h p :=
  sum_nonneg fun _ _ => (valid_failure hp _ _).1

lemma choose_panel (U : Finset G) (l h : ℕ) (hp : 0 ≤ p) (ε : ℝ) :
    ∃ V ⊆ U, modest l (weightAt V h p) ε ∧ (V = U ∨ cut l (weightAt V h p) ε) := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨∅,Subset.rfl,Or.inl (by simp [weightAt];positivity),Or.inl rfl⟩
  | @insert g U hg ih =>
    obtain ⟨V,u,t,y⟩ := ih
    by_cases e : cut l (weightAt V h p) ε
    · exact ⟨V,u.trans (subset_insert ..),t,Or.inr e⟩
    obtain rfl := y.resolve_right e
    refine ⟨_,Subset.rfl,modest_of_previous (weight_nn _ h hp) ?_ e,Or.inl rfl⟩
    unfold weightAt
    rw [sum_insert hg,add_comm]
    exact add_le_add le_rfl (valid_failure hp h g).2

lemma Panel.inflated (d : Panel U p b h) : p ≤ fee G b p := by
  have y : 1 ≤ b^2 := by nlinarith [d.broad]
  exact (le_mul_of_one_le_left d.pos.le d.floor).trans
    (le_mul_of_one_le_left (mul_nonneg (scale_nn ..) d.pos.le) y)

lemma Panel.starts (d : Panel U p b h) {F : Scores G → ℝ} (t : Test F) :
    |draw G p (value U h F) - idealTable U h p F| ≤ budget U p b h := by
  have s := d.compare (show Stage U (pool U) ∅ from ⟨union_empty _,disjoint_empty_right _⟩) t
  unfold localTest at s
  simp [cloud,Switch.model,read_pool] at s
  exact s

theorem Panel.prefix_estimate (d : Panel U p b h) (z : modest l (weightAt U h p) (fee G b p))
    {f : Option (Scores G) → ℝ} (t : Test f) (r : Rule) :
    let F := ask r l h f
    |draw G p (value U h F) - idealTable U h p F| ≤ 400000000*fee G b p*((l:ℝ)+1)^2 := by
  intro F
  rcases z with z|⟨y,z⟩
  · exact (d.starts (t.comp (record r l h))).trans
      (small_budget (weight_nn _ h d.pos.le) d.toWindow.positive z)
  exact (d.localized t r l).trans (medium_budget d.toWindow.positive d.pos.le d.inflated y z)

end Profile
end Bases
