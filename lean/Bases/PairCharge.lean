import Bases.Profiles

/-!
# Switching a support for an arbitrary bounded test

A contact can matter only if one of the switched labels and one of the
touched labels have not reached the threshold. We evaluate those two
labels in the partly replaced experiment.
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

lemma cost_estimate (hp : Chance p) (e K : Finset G) (A : Edges G) (v : G → ℕ) (h : ℕ) :
    draw G p (costAt p h A v e K) ≤
      tariff p e K * chance .matching reps K h p A v := by
  by_cases a : e ∈ pool K
  · let T := test .matching reps K h A v
    let I := near ((pool K).erase e) e
    have u (f : Finset G) : p^(e∪f).card = p^e.card*p^(f \ e).card := by
      rw [← pow_add,← card_union_of_disjoint (show Disjoint e (f \ e) from
        disjoint_left.mpr fun i hi hf => (mem_sdiff.mp hf).2 hi),union_sdiff_self_eq_union]
    have g : draw G p (fun S => (∑ f ∈ I, flag (f \ e ⊆ S)) * T S) ≤
        (∑ f ∈ I, p^(f \ e).card) * draw G p T := by
      simp only [sum_mul,Law.sum]
      exact sum_le_sum fun _ _ => draw_tilt hp _ (test_anti ..)
    have m := mul_le_mul_of_nonneg_left g (pow_nonneg hp.1 e.card)
    change draw G p (fun S => costAt p h A v e K S) ≤ _
    simp only [costAt,tariff,if_pos a,chance,bill,u,← mul_sum,add_mul,mul_assoc,Law.add,Law.mul]
    exact add_le_add le_rfl (by simpa only [mul_assoc] using m)
  · simp only [show costAt p h A v e K = fun _ => 0 by funext S; simp [costAt,a],
      Law.const,tariff,if_neg a,zero_mul,le_refl]

lemma insert_test (hp : Chance p) (U : Finset G) (h : ℕ) (A : Edges G)
    (v : G → ℕ) (e : Finset G) (F : Scores G → ℝ) :
    draw G p (localTest F U h (insert e A) v) =
      draw G p (fun S => localTest F U h A v S+p^e.card*variationAt F U h A v (e ∪ S) e) := by
  rw [Law.add,Law.mul,← force hp e (fun S => variationAt F U h A v S e),← Law.add]
  apply Law.congr
  intro S
  unfold variationAt localTest readout
  by_cases he : e ⊆ S
  · rw [flag_yes he,one_mul,add_sub_cancel]
  · simp only [flag_no he,zero_mul,add_zero,costs_off _ _ _ he]

lemma coin_local (hp : Chance p) (hh : 1 ≤ h) (he : e.Nonempty) (ea : e ∉ A)
    {F : Scores G → ℝ} (hf : Test F) (U : Finset G) (v : G → ℕ) :
    |draw G p (localTest F U h (insert e A) v) -
      step p h reps e (fun y => draw G p (localTest F U h A (y+v)))| ≤
      3 * ∑ i ∈ U, ∑ j ∈ U, tariff p e {i,j} * chance .matching reps {i,j} h p A v := by
  have a := (draw G p).bound (change_point hp.1 hh he ea hf U v)
  simp only [Law.mul,Law.sum] at a
  rw [insert_test hp, Law.swap]
  exact a.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    sum_le_sum fun j _ => cost_estimate hp e {i,j} A v h) (by norm_num))

variable {w : ℝ}

def forecast (p : ℝ) (h : ℕ) (A : Edges G) (v : G → ℕ) (K : Finset G) :=
  Switch.model reps h p A (fun y => short K h (y+v))

lemma forecast_nn (p : ℝ) (h : ℕ) (A : Edges G) (v : G → ℕ) (K : Finset G) :
    0 ≤ forecast p h A v K := Law.lower _ fun _ => flag_nn _

lemma forecast_step (he : e ∉ A) (p : ℝ) (h : ℕ) (v : G → ℕ) (K : Finset G) :
    forecast p h (insert e A) v K =
      step p h reps e (fun y => forecast p h A (y+v) K) := by
  unfold forecast Switch.model
  rw [sum_insert he,Law.conv]
  apply Law.congr
  intro x
  apply Law.congr
  intro y
  rw [add_comm x,add_assoc]

lemma forecast_minor (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h)
    (ne : e.Nonempty) (he : e ∉ A) (v : G → ℕ) (K : Finset G) :
    forecast p h A v K ≤ 2*forecast p h (insert e A) v K := by
  have f := (pow_le_of_le_one hp.1 hp.2 ne.card_pos.ne').trans hs
  have a := pois_lower (pow_nonneg hp.1 e.card) hh
    (f := fun j => forecast p h A (tag reps e j + v) K)
    (fun _ => forecast_nn ..)
  simp only [tag_zero,zero_add] at a
  rw [forecast_step he,step,Law.map_apply]
  linarith only [a,mul_le_mul_of_nonneg_right f (forecast_nn p h A v K)]

lemma hybrid (hp : Chance p) (hs : p ≤ 1/2) (hh : 1 ≤ h) (hw : 0 ≤ w)
    (hz : 68*p*w ≤ 1/2) (hk : K.card ≤ 2) (hK : ∀ g ∈ K, mu p g ≤ w)
    (A : Edges G) (v : G → ℕ) :
    chance .matching reps K h p A v ≤ 2*forecast p h A v K := by
  have s : A ∩ pool K ⊆ pool K := inter_subset_right
  have t := replacement hp hs hh (fun _ u => (pool_shape u).1) s .matching reps K v
  have q : chance .matching reps K h p (A ∩ pool K) v =
      chance .matching reps K h p A v := by
    apply Law.congr
    intro S
    apply (Stable.short K h).shift v
    intro g hg
    have z : A ∩ pool K ∩ reps g = A ∩ reps g := by
      rw [inter_assoc,inter_eq_right.mpr (reps_sub hg)]
    simp only [costs,z]
  have b := (agree_omit (K := K) reps h p (inter_subset_left (s₁ := A) (s₂ := pool K))
    (fun _ u a _ i j => a (mem_inter.mpr ⟨u,reps_sub i j⟩))) _ ((Stable.short K h).shift v)
  have r := t.1
  rw [q,← b] at r
  refine r.trans (mul_le_mul_of_nonneg_right ?_ (forecast_nn ..))
  have k := (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => bill_nn hp.1 (pool K) _))
    (show (0:ℝ) ≤ 2 by norm_num)).trans (budget hp hk hw hK)
  norm_num [costConst] at k
  exact (exp_le_exp.mpr (k.trans hz)).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

lemma tariff_total (hp : Chance p) (hw : 0 ≤ w) (hk : K.card ≤ 2)
    (hK : ∀ g ∈ K, mu p g ≤ w) (A : Edges G) :
    ∑ e ∈ A, tariff p e K ≤ 34*p*w := by
  simp only [tariff,sum_ite_mem]
  have b := budget hp hk hw hK
  norm_num [costConst] at b
  refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun _ _ _ => bill_nn hp.1 (pool K) _)) ?_
  linarith

end Profile
end Bases
