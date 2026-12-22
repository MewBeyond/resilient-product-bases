import Bases.Mixed
import Bases.ReadTwice

/-!
# Uniform estimates along a replacement sequence

Preserve the joint score bound at every split of the supports. In the
omitted trial we need only the first two packing probabilities.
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

variable {b : ℝ} {F : Scores G → ℝ}

structure Panel (U : Finset G) (p b : ℝ) (h : ℕ) : Prop extends Window G p b h where
  valid : screened U p b

def budget (U : Finset G) (p b : ℝ) (h : ℕ) :=
  2000*fee G b p*(weightAt U h p + weightAt U h p^2)

namespace Panel
variable (d : Panel U p b h)
include d

lemma mean (i : G) (hi : i ∈ U) : mu p i ≤ b^2*scale G p := by
  have x : 1+b ≤ b^2 := by nlinarith [d.broad]
  apply (mu_hi p i).trans
  linarith only [d.valid i hi,mul_le_mul_of_nonneg_right x (scale_nn G p)]

lemma thin : 68*p*(b^2*scale G p) ≤ 1/2 := by
  have s := d.tiny
  unfold fee at s
  linarith only [s]

lemma compare (st : Stage U A B) (u : Test F) :
    |cloud p h B (localTest F U h A) - idealTable U h p F| ≤ budget U p b h := by
  have z (v : G → ℕ) := iterate d.toWindow.hp d.toWindow.half d.cutoff
    (mul_nonneg (sq_nonneg _) (scale_nn ..)) d.thin d.mean
    (A := A) (fun _ a => (pool_shape (st.within a)).1) u v
  rw [← st.aggregate]
  apply le_trans ((Switch.model reps h p B).bound z)
  unfold penalty
  simp only [ Law.mul, Law.sum]
  refine le_trans (b := 408*fee G b p*second (reference G h p) U) ?_ ?_
  · simp only [second,mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have y : ({i,j} : Finset G) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
    rw [st.predict y,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (joint_chance ..).1
    have t := tariff_total d.toWindow.hp (mul_nonneg (sq_nonneg _) (scale_nn ..)) (K := {i,j})
      ((card_insert_le ..).trans (by simp)) (fun k hk => d.mean k (y hk)) A
    unfold fee
    linarith only [t]
  have v := d.toWindow.positive
  have w : 0 ≤ weightAt U h p := sum_nonneg fun _ _ => (valid_failure d.pos.le _ _).1
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left (budget_sq d.toWindow.hp h U) v,
    mul_nonneg v w,mul_nonneg v (sq_nonneg (weightAt U h p))]

lemma pair (st : Stage U (insert e A) B) (ea : e ∉ A) (n : K.card ≤ 2) (k : K ⊆ U) :
    cloud p h B (test .matching reps K h A) ≤ 4*joint (reference G h p) K := by
  have ne := (pool_shape (st.within (mem_insert_self ..))).1
  rw [← st.predict k,← Law.mul]
  apply Law.mono
  intro v
  have c := hybrid d.toWindow.hp d.toWindow.half d.cutoff
    (mul_nonneg (sq_nonneg _) (scale_nn ..)) d.thin n (fun i hi => d.mean i (k hi)) A v
  have s := forecast_minor d.toWindow.hp d.toWindow.half d.cutoff ne ea v K
  change chance .matching reps K h p A v ≤ _
  linarith only [c,s]

end Panel

end Profile
end Bases
