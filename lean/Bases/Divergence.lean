import Bases.Trimming

/-!
# Second moments and vanishing survival

The empty-set indicator is controlled by the squared displacement of the count
from its mean. This estimate only needs first and second moments.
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

def survive (P : Law (Finset ι)) := P (fun S => flag (S = ∅))

lemma survive_chance (P : Law (Finset ι)) : Chance (survive P) :=
  (Test.flag _).eval P

lemma survive_change (P Q : Law (Finset ι)) : |survive P-survive Q| ≤ TV P Q :=
  (Test.flag _).bound P Q

lemma cov_diag (P : Law (Finset ι)) (i : ι) :
    cov P i i = marg P i - marg P i^2 := by
  simp [cov,marg,sq]

variable [Fintype ι]

lemma full_cov (P : Law (Finset ι)) (i : ι) :
    ∑ j, cov P i j = row P i + (marg P i - marg P i^2) := by
  rw [← cov_diag,row,off,sum_erase_add _ _ (mem_univ i)]

lemma variance_identity (P : Law (Finset ι)) :
    P (fun S => ((S.card:ℝ)-total P)^2) = ∑ i, ∑ j, cov P i j := by
  have h (i : ι) : ∑ j, cov P i j =
      P (fun S => bit i S * S.card) - marg P i*total P := by
    rw [← tally_cov,correlation]
    unfold tally
    simp only [inter_univ,← total_card]
  simp_rw [h,sum_sub_distrib,← Law.sum,← sum_mul,sum_bits]
  change _ = P (fun S => (S.card:ℝ)*S.card) - total P * total P
  simp_rw [sub_sq,Law.add,Law.sub,Law.const,Law.mulR (f := fun S : Finset ι => 2 * S.card),
    Law.mul _ 2,← total_card,sq]
  ring

lemma variance_bound (P : Law (Finset ι)) :
    P (fun S => ((S.card:ℝ)-total P)^2) ≤ spanRows P univ + total P := by
  simp_rw [variance_identity, full_cov, sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _))

lemma survive_var (P : Law (Finset ι)) :
    survive P * total P^2 ≤ spanRows P univ + total P := by
  apply le_trans _ (variance_bound P)
  rw [survive,← Law.mulR]
  apply P.mono
  intro S
  by_cases t : S = ∅
  · simp [t]
  · rw [flag_no t,zero_mul]
    exact sq_nonneg _

lemma sample_var (P : Law (Finset ι)) {x : ℝ} (hx : 0 ≤ x) :
    P (fun S => flag (x ≤ |(S.card:ℝ)-total P|)) * x^2 ≤ spanRows P univ + total P := by
  apply le_trans _ (variance_bound P)
  rw [← Law.mulR]
  apply P.mono
  intro S
  by_cases t : x ≤ |(S.card:ℝ)-total P|
  · rw [flag_yes t,one_mul]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hx]; exact t)
  · rw [flag_no t,zero_mul]
    exact sq_nonneg _

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

variable [Fintype ι] [Nonempty ι]

lemma large_void (e : Envelope P Q 2 a b) (w : price ι a b ≤ 1/4)
    (u : spanRows Q univ ≤ 4/3 * total Q) (h : 1 ≤ total Q) :
    survive P ≤ 16/total Q + 96*price ι a b := by
  have t : 0 < total Q := by linarith
  have v := price_nn e
  have z : (1+total Q)^2 ≤ 4*(total Q)^2 := by nlinarith
  have k := (total_price e).trans (mul_le_mul_of_nonneg_right w (by positivity))
  obtain ⟨hl,hr⟩ := abs_le.mp k
  have r := (transfer_price e (by linarith) u).trans
    (mul_le_mul_of_nonneg_left z (by positivity))
  have d := (survive_var P).trans ((add_le_add_right (transfer_bound e univ) _))
  have p : total Q/2 ≤ total P := by linarith
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p 2) (survive_chance P).1
  apply le_of_mul_le_mul_right _ (show 0 < (total Q)^2 by positivity)
  rw [add_mul,show 16/total Q*(total Q)^2 = 16*total Q by field_simp]
  linarith

omit [Nonempty ι] in
lemma reference_void (u : spanRows Q univ ≤ 4/3 * total Q) (h : 0 < total Q) :
    survive Q ≤ 3/total Q := by
  rw [le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ h
  linarith [survive_var Q]

end

end Bases
