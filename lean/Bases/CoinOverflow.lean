import Bases.OverflowBudget

/-!
# Removing the dependence on the full mean

If an initial inspection set can already certify overflow with high probability,
only that inspection set needs the sharper replacement bound.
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

variable {r : Rule} {l : ℕ} {b : ℝ} {V : Finset G} {f : Option (Scores G) → ℝ}

omit [Group G] in
lemma ask_dist (t : Test f) (r : Rule) (l h : ℕ) (z : Scores G) :
    |ask r l h f z - f none| ≤ few r l h z := by
  unfold ask record few
  split
  next a => rw [flag_yes a]; exact (t _).dist (t _)
  next a => rw [flag_no a,sub_self,abs_zero]

omit [Group G] in
lemma ask_few (r : Rule) (l h : ℕ) :
    ask r l h (fun v => flag (v ≠ none)) = few (G := G) r l h := by
  funext z
  unfold ask record few
  split <;> rename_i a <;> simp [a]

lemma few_nested (a : V ⊆ U) (r : Rule) (l h : ℕ) (S : Finset G) :
    few r l h (measured U h S) ≤ few r l h (measured V h S) := by
  refine flag_mono fun q => le_trans (card_le_card ?_) q
  intro i hi
  by_cases e : i ∈ V
  · simpa only [missing,measured,if_pos e,if_pos (a e),mem_filter] using hi
  simp [missing,measured,e] at hi

omit [Group G] in
lemma few_model (a : V ⊆ U) (r : Rule) (l h : ℕ) (v : G → ℕ) :
    few r l h (diagonalRead U h v) ≤ few r l h (diagonalRead V h v) := by
  simp only [few,masked_events]
  exact flag_mono fun q => le_trans (card_le_card (inter_subset_inter Subset.rfl a)) q

lemma Panel.cut_at (d : Panel U p b h) (a : V ⊆ U)
    (z : modest l (weightAt V h p) (fee G b p)) (k : cut l (weightAt V h p) (fee G b p))
    (t : Test f) (r : Rule) :
    let F := ask r l h f
    |draw G p (value U h F) - idealTable U h p F| ≤ 401000000*fee G b p*((l:ℝ)+1)^2 := by
  intro F
  have c : Panel V p b h := ⟨d.toWindow,fun i y => d.valid i (a y)⟩
  have u := c.prefix_estimate z (Test.flag (fun v => v ≠ none)) r
  simp only [ask_few] at u
  have y := (small_counts d.pos.le r l h V).trans (k.tail d.toWindow.positive)
  have b₁ : |draw G p (value U h F) - f none| ≤ draw G p (value V h (Profile.few r l h)) := by
    have w := (draw G p).bound (f := value U h F) (g := fun _ => f none)
      (fun S => (ask_dist t r l h _).trans (few_nested a r l h S))
    rw [Law.const] at w
    exact w
  have b₂ : |f none - idealTable U h p F| ≤ idealTable V h p (Profile.few r l h) := by
    rw [abs_sub_comm,idealTable,idealTable,Law.map_apply,Law.map_apply]
    have w := (coupled G h p).bound (f := fun v => F (diagonalRead U h v)) (g := fun _ => f none)
      (fun v => (ask_dist t r l h _).trans (few_model a r l h v))
    rw [Law.const] at w
    exact w
  refine (abs_sub_le _ (f none) _).trans ?_
  have g : 1 ≤ ((l:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
  linarith only [(abs_le.mp u).2,y,b₁,b₂,mul_le_mul_of_nonneg_left g d.toWindow.positive,
    d.toWindow.positive]

theorem Panel.coin_censored (d : Panel U p b h) (t : Test f) (r : Rule) (l : ℕ) :
    let F := ask r l h f
    |draw G p (value U h F) - idealTable U h p F| ≤ 401000000*fee G b p*((l:ℝ)+1)^2 := by
  obtain ⟨V,a,z,y⟩ := choose_panel U l h d.pos.le (fee G b p)
  rcases y with rfl|k
  · intro F
    linarith only [d.prefix_estimate z t r,mul_nonneg d.toWindow.positive
      (sq_nonneg ((l:ℝ)+1))]
  exact d.cut_at a z k t r

end Profile
end Bases
