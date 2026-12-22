import Bases.Barrier

/-!
# An isolated class against a light background

Bound the mean on the ordinary labels by comparison with the bulk. Separate
the designated orbit before applying light-label estimates.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

def residueSet (g : G) := (insert 1 (orbit g))ᶜ

structure Isolated (q : ℝ) (j : ℕ) (g : G) : Prop where
  positive : 0 < q
  size : orderR G ≤ 3*q^4
  length : (orbit g).card = j
  root : rt g = 1
  identity : g ≠ 1 → 3*q^3 ≤ rt (1 : G)
  small : ∀ y ∈ residueSet g, q*cent y ≤ 6*orderR G

lemma small_class_error {x y d : ℝ} (hh : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : x ≤ y+d) : psi hh y ≤ exp d * psi hh x := by
  rcases le_total x y with t|t
  · exact (psi_anti hx t hh).trans (le_mul_of_one_le_left (psi_nn hx _) (one_le_exp_iff.mpr hd))
  have a := mul_le_mul_of_nonneg_left (psi_log_lower hy t hh) (exp_pos d).le
  rw [← mul_assoc,← exp_add] at a
  exact (le_mul_of_one_le_left (psi_nn hy _) (one_le_exp_iff.mpr (by linarith))).trans a

namespace Isolated

variable {q : ℝ} {j : ℕ} (e : Isolated q j g)
include e

lemma card_cl : cl g = j := by rw [cl,e.length]
lemma missing : ((residueSet g)ᶜ.card:ℝ) ≤ j+1 := by
  rw [residueSet,compl_compl,← Nat.cast_one (R := ℝ),← Nat.cast_add,← e.length]
  exact Nat.cast_le.mpr (card_insert_le ..)

lemma failure_bound (hp : Chance p) (h : ℕ) (t : y ∈ residueSet g) :
    failure h p y ≤ exp (3*(scale G p/q))*psi h (scale G p) := by
  have k := e.positive
  have b := scale_nn G p
  apply small_class_error _ b (mu_nn hp.1 y) (by positivity)
  apply le_trans _ (add_le_add_right (mu_lo hp y) _)
  rw [scale,← mul_assoc,rate_order]
  field_simp
  linarith [mul_le_mul_of_nonneg_right (e.small y t) (sq_nonneg p)]

lemma cost_id (hn : g ≠ 1) (hp : 0 ≤ p) (hx : 1 ≤ scale G p) :
    q ≤ mu p (1:G) := by
  have k := e.positive
  apply le_trans _ (mu_rt p _)
  have a := mul_le_mul_of_nonneg_right e.size (sq_nonneg p)
  have u : 1 ≤ 3*q^2*p := by
    nlinarith [show 1 ≤ 3*q^4*p^2 from hx.trans a,mul_nonneg (sq_nonneg q) hp]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left u k.le])
    (mul_le_mul_of_nonneg_right (e.identity hn) hp)

end Isolated

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma subset_lower (hp : Chance p) (h : ℕ) (U : Finset G) :
    ((U.card:ℝ)-orderR G*p)*psi h (scale G p) ≤ ∑ y ∈ U, failure h p y := by
  have a : ∑ y ∈ U, rt y ≤ orderR G := by
    rw [← sum_rt (G := G)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => rt_nn g
  have t := sum_le_sum (s := U) (fun g _ => reference_lower (h := h) hp.1 g)
  rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul] at t
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right a hp.1) _) (psi_nn (scale_nn ..) _)) t

variable {q : ℝ} {j : ℕ} (e : Isolated q j g)
include e

lemma Isolated.bulk_lower (hp : Chance p) (h : ℕ) :
    (1-((j:ℝ)+1)/orderR G-p)*(orderR G*psi h (scale G p)) ≤
    ∑ y ∈ residueSet g, failure h p y := by
  have hn := order_pos G
  apply le_trans _ (subset_lower hp _ _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (psi_nn (scale_nn ..) _)
  have ht : ((residueSet g)ᶜ.card:ℝ)+(residueSet g).card = orderR G := by
    rw [← Nat.cast_add,card_compl_add_card,orderR]
  rw [sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
  linarith [e.missing]

lemma Isolated.bulk_upper (hp : Chance p) (h : ℕ) :
    ∑ y ∈ residueSet g, failure h p y ≤
    exp (3*(scale G p/q))*(orderR G*psi h (scale G p)) := by
  apply (sum_le_sum (fun _ => e.failure_bound hp h)).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (psi_nn (scale_nn ..) _))
    (exp_pos _).le

lemma Isolated.mean_upper (hp : Chance p) (h : ℕ) :
    intensity G h p ≤ (∑ y ∈ residueSet g, failure h p y) + (j+1 : ℝ) := by
  rw [intensity,← sum_add_sum_compl (residueSet g)]
  apply add_le_add le_rfl
  have t := sum_le_sum (s := (residueSet g)ᶜ) (fun y _ => (valid_failure hp.1 h y).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  exact t.trans e.missing

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma clear_orbit (p : ℝ) (g : G) (h : ℕ) :
    clear (reference G h p) (orbit g ∪ residueSet g) =
    clear (reference G h p) (orbit g) * clear (reference G h p) (residueSet g) := by
  apply block_independence
  apply pool_disjoint
  intro z hz y hy
  rw [orbit_eq hz]
  exact fun e => (mem_compl.mp hy) (mem_insert_of_mem e)

lemma Isolated.orbit_error {q : ℝ} {j : ℕ} (e : Isolated q j g)
    (hp : Chance p) (hx : 1 ≤ scale G p) (h : ℕ) :
    |survive (reference G h p) -
      clear (reference G h p) (orbit g) * clear (reference G h p) (residueSet g)| ≤
    exp (h-q/2) := by
  have a : ∀ y : G, y ∈ orbit g ∪ residueSet g ↔ y ∈ orbit g ∨ (y≠1 ∧ y ∉ orbit g) :=
    fun _ => by simp [residueSet]
  rw [← clear_orbit,← clear_univ]
  by_cases t : g = 1
  · subst g
    rw [show orbit (1:G) ∪ residueSet (1:G) = univ by
      ext y; rw [a,iff_true_intro (mem_univ _),iff_true]
      by_cases r : y=1
      · exact Or.inl (r.symm ▸ self_orbit _)
      tauto,sub_self,abs_zero]
    exact (exp_pos _).le
  have v : (orbit g ∪ residueSet g) ∪ {1} = univ := by
    ext y; rw [mem_union,a,mem_singleton,iff_true_intro (mem_univ _),iff_true];tauto
  rw [← v]
  apply (clear_union ..).trans
  rw [sum_singleton,reference_marg hp.1,failure]
  exact (tail_tilt (mu_nn hp.1 _) _).trans
    (exp_le_exp.mpr (by linarith [e.cost_id t hp.1 hx]))

end

end Bases
