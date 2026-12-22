import Bases.WatchCosts

/-!
# Conditioning and draws with replacement for the censored observation

The deterministic certificate gives a constant majorant in the second
difference and a uniform drift bound up to the sample size.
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

variable {r : Rule} {l m k : ℕ} {b : ℝ} {f : Option (Scores G) → ℝ}

lemma censored_fixed (d : Room G m p b) (u : screened U p b) (t : Test f)
    (r : Rule) (l h : ℕ) :
    let F := instrument U r l h f
    |fixed G m F - draw G p F| ≤ 640*(m*(b*p)^2)*((l:ℝ)+1)^2 := by
  intro F
  obtain ⟨a,q,c⟩ := switch_room d
  let M := 2*((l:ℝ)+1)^2
  have e : Domination F (fun _ => M) m (b*p) (f none) := by
    refine ⟨antitone_const,fun _ => by unfold M; positivity,d.size,d.pos.le.trans a,
      (div_le_div_of_nonneg_right (by norm_num) (order_pos G).le).trans q,c,?_,?_⟩
    · exact fun S => ((t (record r l h (measured U h S))).dist (t none)).trans
        (by unfold M; nlinarith [Nat.cast_nonneg (α := ℝ) l])
    · exact fun S => (second_abs d u t r l h S).trans_eq (by unfold price M;ring)
  have v := e.fixed_error d.chance d.exact_m d.size_pos
  rw [Law.const] at v
  exact v.trans_eq (by unfold M; ring)

lemma censored_step (d : Room G m p b) (u : screened U p b) (t : Test f)
    (r : Rule) (l h : ℕ) (j : ℕ) (hj : j ≤ m) :
    |stepD (turn (instrument U r l h f)) j| ≤ 4*(b*p)*((l:ℝ)+1) := by
  have x := order_pos G
  have c : (j:ℝ) ≤ m := by exact_mod_cast hj
  have hs : (m:ℝ) ≤ orderR G/2 := by
    rw [d.exact_m]
    linarith [mul_le_mul_of_nonneg_left d.small x.le]
  have w : j ≤ Fintype.card G := by
    have g : (j:ℝ) ≤ orderR G := by linarith
    unfold orderR at g
    exact_mod_cast g
  let F := instrument U r l h f
  have v : |turn (difference F) j| ≤ b*p*taper m j*((l:ℝ)+1) * turn (fun _ : Finset G => 1) j := by
    apply turn_absolute w
    intro S uS
    have a := (fair G).bound (f := fun x => F (insert x S)) (g := fun _ => F S)
      (fun _ => le_rfl)
    rw [Law.const] at a
    rw [mul_one,← uS]
    exact a.trans (first_abs d u t r l h S)
  rw [turn_difference _ w,abs_mul,turn,Law.const,mul_one] at v
  have z : taper m j ≤ 2 := by
    rw [taper]
    have y : 0 < (m:ℝ) := by exact_mod_cast d.size_pos
    linarith [(div_le_one y).mpr c]
  have lo : 1/2 ≤ |1-(j:ℝ)/orderR G| :=
    le_trans (by linarith [(div_le_iff₀ x).mpr (by linarith : (j:ℝ) ≤ 1/2*orderR G)])
      (le_abs_self _)
  have m1 := mul_le_mul_of_nonneg_left z (d.pos.le.trans (switch_room d).1)
  change |stepD (turn F) j| ≤ _
  linarith only [v,mul_le_mul_of_nonneg_right m1 (show 0 ≤ (l:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left lo (abs_nonneg (stepD (turn F) j))]

lemma repeat_mean (G : Type) [Fintype G] [Nonempty G] (a : (m:ℝ) = orderR G*p) :
    iid G m (fun S => (m:ℝ)-S.card) ≤ m*p := by
  suffices v : ∀ j ≤ m, iid G j (fun S => (j:ℝ)-S.card) ≤ j*p from v _ le_rfl
  intro j
  induction j with
  | zero => intro; simp [iid_zero,Law.point]
  | succ j ih =>
    intro u
    rw [iid_succ,Law.bind_apply]
    simp_rw [Law.map_apply,Law.sub,Law.const,repeat_cost,Nat.cast_succ]
    rw [add_mul,one_mul]
    have n := ih (by omega)
    refine le_trans ?_ (add_le_add n (le_refl p))
    rw [← (iid G j).const p,← Law.add, ← (iid G j).const ((j:ℝ)+1), ← Law.sub]
    refine iid_le (ι := G) j fun S hS => ?_
    have c : (S.card:ℝ)/orderR G ≤ p := by
      rw [div_le_iff₀ (order_pos _),mul_comm,← a]
      exact_mod_cast (show S.card ≤ m by omega)
    rw [div_eq_inv_mul] at c
    linarith

lemma delay (d : Room G m p b) (u : screened U p b) (t : Test f)
    (r : Rule) (l h : ℕ) (kj : k ≤ m) :
    let F := turn (instrument U r l h f)
    |F k - F m| ≤ 4*(b*p)*((l:ℝ)+1)*((m:ℝ)-k) := by
  intro F
  induction kj using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    have y := censored_step d u t r l h j hj.le
    rw [stepD,abs_sub_comm] at y
    refine (abs_sub_le _ (F (j+1)) _).trans ?_
    rw [Nat.cast_succ] at ih
    change |F j - F (j+1)| ≤ _ at y
    linarith only [y,ih]

lemma censored_word (d : Room G m p b) (u : screened U p b) (t : Test f)
    (r : Rule) (l h : ℕ) :
    let F := instrument U r l h f
    |iid G m F - fixed G m F| ≤ 4*(m*(b*p)^2)*((l:ℝ)+1)^2 := by
  intro F
  have bp := d.pos.le.trans (switch_room d).1
  have g := iid_le (ι := G) m (fun S a => delay d u t r l h a)
  rw [Law.mul] at g
  change |iid G m F - turn F m| ≤ _
  rw [← turn_card (iid_sym G m) F,← (iid G m).const (turn F m),← Law.sub]
  have a := mul_le_mul_of_nonneg_left (repeat_mean G d.exact_m)
    (by positivity : 0 ≤ 4*(b*p)*((l:ℝ)+1))
  refine (iid G m).abs.trans (g.trans (a.trans ?_))
  linarith only [mul_le_mul_of_nonneg_right (switch_room d).1
    (show 0 ≤ m*(b*p)*((l:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left (show (l:ℝ)+1 ≤ ((l:ℝ)+1)^2 by nlinarith)
      (show 0 ≤ (m:ℝ)*(b*p)^2 by positivity)]

end Profile
end Bases
