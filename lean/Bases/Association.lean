import Bases.Defects

/-!
# Replacing coordinates of an associated law

The slice difference of a bounded test need not be increasing. Adding either
sign of it to twice the remaining cardinality gives two increasing tests.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

def tally (K S : Finset ι) := ((S ∩ K).card : ℝ)
def correlation (P : Law (Finset ι)) (i : ι) (f : Finset ι → ℝ) :=
  P (fun S => bit i S * f S) - marg P i * P f

lemma tally_sum (K S : Finset ι) : tally K S = ∑ j ∈ K, bit j S := by
  have e : S ∩ K = K.filter (fun j => j ∈ S) := by ext; simp [and_comm]
  rw [tally,e]
  have t (i : ι) : bit i S = if i ∈ S then (1:ℝ) else 0 := by simp [bit,flag]
  simp [t,← e,inter_comm]

lemma tally_cov (P : Law (Finset ι)) (i : ι) (K : Finset ι) :
    correlation P i (tally K) = ∑ j ∈ K, cov P i j := by
  have u : tally K = fun S => ∑ j ∈ K, bit j S := funext (tally_sum K)
  unfold correlation
  rw [u]
  simp_rw [mul_sum,Law.sum,cov,joint_pair,marg_bit,sum_sub_distrib]
  rw [mul_sum]

lemma corr_sign (hp : P.Associated) (i : ι) (hf : Monotone f) : 0 ≤ correlation P i f := by
  rw [correlation,marg_bit]
  exact sub_nonneg.mpr (hp _ _ (bit_mono i) hf)

lemma tally_perturb (K : Finset ι) (hf : ∀ S, |f S| ≤ 1) :
    Monotone (fun S => 2 * tally K S + f (S ∩ K)) := by
  intro S T e
  have ab : S ∩ K ⊆ T ∩ K := inter_subset_inter e Subset.rfl
  rcases eq_or_ne (S ∩ K) (T ∩ K) with h|h
  · simp [tally,h]
  have a := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ab,h⟩)
  have v : ((S ∩ K).card:ℝ)+1 ≤ (T ∩ K).card := by exact_mod_cast a
  unfold tally
  linarith [(abs_le.mp (hf (S∩K))).2,(abs_le.mp (hf (T∩K))).1]

lemma incident_error [Fintype ι] (hp : P.Associated) (hi : i ∉ K) (hf : ∀ S, |f S| ≤ 1) :
    |correlation P i (fun S => f (S∩K))| ≤ 2*row P i := by
  have a := corr_sign hp i (tally_perturb K hf)
  have b := corr_sign hp i (tally_perturb K (f := fun S => -f S) (fun S => by rw [abs_neg]; exact hf S))
  have c : correlation P i (tally K) ≤ row P i := by
    rw [tally_cov]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_off.mpr (by rintro rfl; exact hi h))
      (fun _ _ _ => cov_nn hp _ _)
  simp only [correlation,mul_add,Law.add,mul_left_comm (bit i _) 2,Law.mul,mul_neg] at a b c ⊢
  have t (g : Finset ι → ℝ) : P (fun S => -g S) = -P g := by
    simpa using P.mul (-1) g
  rw [t,t] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

def review (P : Law (Finset ι)) (K : Finset ι) (f : Finset ι → ℝ) :=
  P (fun S => f (S∩K))

def blend (i : ι) (p : ℝ) (f : Finset ι → ℝ) (S : Finset ι) :=
  p*f (insert i S) + (1-p)*f S

lemma blend_test (hf : Test f) (hp : Chance p) (i : ι) : Test (blend i p f) :=
  fun _ => hp.affine (hf _) (hf _)

lemma insert_test (S K : Finset ι) (f : Finset ι → ℝ) (i : ι) :
    f (S∩insert i K) = f (S∩K) + bit i S * (f (insert i (S∩K)) - f (S∩K)) := by
  by_cases t : i ∈ S
  · have a : S ∩ insert i K = insert i (S∩K) := by
      ext j
      by_cases hj : j = i <;> simp [hj,t]
    simp [a,bit,t]
  have a : S ∩ insert i K = S∩K := by
    ext j
    by_cases hj : j = i <;> simp [hj,t]
  simp [a,bit,t]

lemma peel [Fintype ι] (hp : P.Associated) (hi : i ∉ K) (hf : Test f) (p : ℝ) :
    |review P (insert i K) f - review P K (blend i p f)| ≤
    2*row P i + |marg P i-p| := by
  let F := fun S => f (insert i S) - f S
  have a : ∀ S, |F S| ≤ 1 := fun _ => (hf _).dist (hf _)
  have b := incident_error hp hi a
  have c : |P (fun S => F (S∩K))| ≤ 1 := P.abs.trans (P.upper fun S => a _)
  have u : review P (insert i K) f - review P K (blend i p f) =
      correlation P i (fun S => F (S ∩ K)) + (marg P i - p)*P (fun S => F (S∩K)) := by
    have d (S : Finset ι) : blend i p f S = f S + p*F S := by unfold blend F; ring
    unfold review correlation
    simp_rw [insert_test,d,Law.add,Law.mul]
    unfold F
    ring
  rw [u]
  apply (abs_add_le ..).trans
  exact add_le_add b (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) c)

lemma peel_compare [Fintype ι] (hp : P.Associated) (hq : Q.Associated)
    (hi : i ∉ K) (hf : Test f) :
    |review P (insert i K) f - review Q (insert i K) f| ≤
    |review P K (blend i (marg Q i) f) - review Q K (blend i (marg Q i) f)| +
    (2*row P i + 2*row Q i + |marg P i - marg Q i|) := by
  have t := abs_le.mp (peel hp hi hf (marg Q i))
  have s := peel hq hi hf (marg Q i)
  rw [sub_self,abs_zero,add_zero] at s
  generalize blend i (marg Q i) f = u at *
  have e := abs_le.mp (le_refl |review P K u - review Q K u|)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp s).2],by linarith [(abs_le.mp s).1]⟩

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

def drift (P Q : Law (Finset ι)) (K : Finset ι) := ∑ i ∈ K, |marg P i - marg Q i|
def discrepancy [Fintype ι] (P Q : Law (Finset ι)) (U : Finset ι) :=
  2*spanRows P U + 2*spanRows Q U + drift P Q U

lemma drift_nn (P Q : Law (Finset ι)) (U : Finset ι) : 0 ≤ drift P Q U :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma drift_sub (P Q : Law (Finset ι)) (h : U ⊆ K) : drift P Q U ≤ drift P Q K :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

variable [Fintype ι]

lemma discrepancy_nn (hp : P.Associated) (hq : Q.Associated) (U : Finset ι) :
    0 ≤ discrepancy P Q U :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (span_nn hp U))
    (mul_nonneg (by norm_num) (span_nn hq U))) (drift_nn ..)

lemma compare_light (hp : P.Associated) (hq : Q.Associated) (e : Disjoint U H)
    (t : ∀ f, Test f → |review P H f - review Q H f| ≤ a)
    (hf : Test f) :
    |review P (U ∪ H) f - review Q (U ∪ H) f| ≤ a + discrepancy P Q U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simpa [discrepancy,spanRows,drift] using t f hf
  | @insert i U hi ih =>
    rw [disjoint_insert_left] at e
    have u : i ∉ U ∪ H := by simp [hi,e.1]
    have w := ih e.2 (blend_test hf (marg_chance Q i) i)
    rw [insert_union]
    apply (peel_compare hp hq u hf).trans
    unfold discrepancy spanRows drift at *
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    linarith

lemma TV_split (hp : P.Associated) (hq : Q.Associated) (e : Disjoint U H) (s : U ∪ H = univ)
    (ha : 0 ≤ a) (t : ∀ f, Test f → |review P H f - review Q H f| ≤ a) :
    TV P Q ≤ a + discrepancy P Q U := by
  apply TV_le (add_nonneg ha (discrepancy_nn hp hq _))
  intro f hf
  have q := compare_light hp hq e t hf
  rw [s] at q
  simpa [review] using q

lemma TV_direct (hp : P.Associated) (hq : Q.Associated) :
    TV P Q ≤ discrepancy P Q univ := by
  rw [← zero_add (discrepancy ..)]
  refine TV_split hp hq (H := ∅) (by simp) (by simp) le_rfl ?_
  intro f _
  simp [review]

end

end Bases
