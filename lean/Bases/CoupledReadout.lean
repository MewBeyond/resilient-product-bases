import Bases.PairCharge

/-!
# Iteration over the unsaturated coordinates

The error budget grows by the sum of pair charges. Only one- and two-label
projections of the intermediate experiment enter the induction.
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

def diagonalRead (U : Finset G) (h : ℕ) (v : G → ℕ) : Scores G :=
  fun _ g => if g ∈ U then min h (v g) else h

def compareAt (F : Scores G → ℝ) (U : Finset G) (p : ℝ) (h : ℕ)
    (A : Edges G) (v : G → ℕ) :=
  Switch.model reps h p A (fun y => F (diagonalRead U h (y+v)))

def penalty (U : Finset G) (p : ℝ) (h : ℕ) (A : Edges G) (v : G → ℕ) :=
  12 * ∑ i ∈ U, ∑ j ∈ U, (∑ e ∈ A, tariff p e {i,j}) * forecast p h A v {i,j}

lemma penalty_step (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) {w : ℝ} (hw : 0 ≤ w)
    (hz : 68*p*w ≤ 1/2) (hu : ∀ g ∈ U, mu p g ≤ w)
    (ne : e.Nonempty) (ea : e ∉ A) (v : G → ℕ) :
    3 * (∑ i ∈ U, ∑ j ∈ U, tariff p e {i,j} * chance .matching reps {i,j} h p A v) +
      step p h reps e (fun y => penalty U p h A (y+v)) ≤ penalty U p h (insert e A) v := by
  simp only [penalty,Law.mul,Law.sum,mul_sum,sum_insert ea,← forecast_step ea,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have b := hybrid hp hs hh hw hz (K := {i,j})
    ((card_insert_le ..).trans (by simp)) (fun k hk =>
        hu k ((insert_subset hi (singleton_subset_iff.mpr hj)) hk)) A v
  have a := forecast_minor hp hs hh ne ea v {i,j}
  linarith only [mul_le_mul_of_nonneg_left b (tariff_nn hp.1 e {i,j}),
    mul_le_mul_of_nonneg_left a (tariff_nn hp.1 e {i,j})]

lemma compare_step (F : Scores G → ℝ) (U : Finset G) (h : ℕ) (p : ℝ) (v : G → ℕ)
    (ea : e ∉ A) :
    compareAt F U p h (insert e A) v = step p h reps e (fun y => compareAt F U p h A (y+v)) := by
  unfold compareAt Switch.model
  rw [sum_insert ea,Law.conv]
  apply Law.congr
  intro x
  apply Law.congr
  intro y
  rw [add_comm x,add_assoc]

theorem iterate (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) {w : ℝ} (hw : 0 ≤ w)
    (hz : 68*p*w ≤ 1/2) (hu : ∀ g ∈ U, mu p g ≤ w)
    (ne : ∀ e ∈ A, e.Nonempty) {F : Scores G → ℝ} (hf : Test F) (v : G → ℕ) :
    |draw G p (localTest F U h A v)-compareAt F U p h A v| ≤ penalty U p h A v := by
  induction A using Finset.induction_on generalizing v with
  | empty =>
    have t : localTest F U h ∅ v = fun _ => F (diagonalRead U h v) := by
      funext S
      apply congrArg F
      funext r i
      simp [readout,diagonalRead,costs,active]
    simp [t,compareAt,Switch.model,penalty]
  | @insert e A ea ih =>
    have u := ne e (mem_insert_self ..)
    have a := coin_local hp hh u ea hf U v
    have r := (step p h reps e).bound fun y =>
      ih (fun f hf => ne f (mem_insert_of_mem hf)) (y+v)
    rw [compare_step F U h p v ea]
    exact (abs_sub_le ..).trans ((add_le_add a r).trans (penalty_step hp hs hh hw hz hu u ea v))

def measured (U : Finset G) (h : ℕ) (S : Finset G) : Scores G :=
  fun r g => if g ∈ U then min h (score r (active (reps g) S)) else h

lemma read_pool (U : Finset G) (h : ℕ) (S : Finset G) :
    readout U h (pool U) 0 S = measured U h S := by
  funext r i
  by_cases e : i ∈ U
  · simp [readout,measured,e,costs,inter_eq_right.mpr (reps_sub e)]
  · simp [readout,measured,e]

omit [Group G] [Fintype G] in
lemma diagonal_stable (U : Finset G) (h : ℕ) (F : Scores G → ℝ) :
    Stable U h (fun y => F (diagonalRead U h y)) := by
  intro x y xy
  apply congrArg F
  funext _ i
  by_cases h : i ∈ U
  · simp only [diagonalRead,if_pos h,xy i h]
  · simp only [diagonalRead,if_neg h]

def second (P : Law (Finset G)) (U : Finset G) :=
  ∑ i ∈ U, ∑ j ∈ U, joint P {i,j}

omit [Group G] [Fintype G] in
lemma second_nn (P : Law (Finset G)) (U : Finset G) : 0 ≤ second P U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (joint_chance ..).1

def weightAt (U : Finset G) (h : ℕ) (p : ℝ) := ∑ i ∈ U, failure h p i

lemma budget_sq (hp : Chance p) (h : ℕ) (U : Finset G) :
    second (reference G h p) U ≤ 7/3*weightAt U h p + (weightAt U h p)^2 := by
  let P := reference G h p
  have y (i j : G) : joint P {i,j} = cov P i j + failure h p i*failure h p j := by
    simp only [P,cov,reference_marg hp.1,sub_add_cancel]
  have r (i : G) : ∑ j ∈ U, cov P i j ≤ (7:ℝ)/3 * failure h p i := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun j _ _ => cov_nn (reference_assoc G p h) i j))
    rw [full_cov]
    simp only [reference_marg hp.1]
    linarith [row_bound hp h i,sq_nonneg (failure h p i)]
  change (∑ i ∈ U, ∑ j ∈ U, joint P {i,j}) ≤ _
  simp only [y,sum_add_distrib,weightAt,sq,sum_mul_sum]
  rw [mul_sum]
  exact add_le_add (sum_le_sum fun i _ => r i) le_rfl

theorem coin_profiles (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) {w : ℝ}
    (hw : 0 ≤ w) (hz : 68*p*w ≤ 1/2) (hu : ∀ g ∈ U, mu p g ≤ w)
    {F : Scores G → ℝ} (hf : Test F) :
    |draw G p (fun S => F (measured U h S)) - coupled G h p (fun y => F (diagonalRead U h y))| ≤
      408*p*w*second (reference G h p) U := by
  have t := iterate hp hs hh hw hz hu (A := pool U) (fun _ a => (pool_shape a).1) hf 0
  unfold localTest compareAt at t
  rw [coupled_local h p U _ (diagonal_stable U h F)]
  simp only [read_pool,add_zero] at t
  refine t.trans ?_
  simp only [penalty,second,mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have u : ({i,j} : Finset G) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
  have v := tariff_total hp hw (K := {i,j}) ((card_insert_le ..).trans (by simp))
    (fun g hg => hu g (u hg)) (pool U)
  have t : forecast p h (pool U) 0 {i,j} = joint (reference G h p) {i,j} := by
    unfold reference forecast
    rw [joint_map, (coupled_local h p U).weaken u _ (Stable.short {i,j} h)]
    simp
  rw [t,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [v]) (joint_chance ..).1

end Profile
end Bases
