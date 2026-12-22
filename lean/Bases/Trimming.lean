import Bases.Association
import Bases.DoubleTail
import Bases.Envelopes

/-!
# The light and heavy coordinate argument

Peel off low-covariance coordinates, compare the residual finite table by
inclusion and exclusion, and transport pair errors using an ordered row sum.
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

def restrictAvg (P : Law (Finset ι)) (J H : Finset ι) (f : Finset ι → ℝ) :=
  P (fun S => contains J S * f (S∩H))

lemma restrict_step (P : Law (Finset ι)) (J H : Finset ι) (i : ι) (f : Finset ι → ℝ) :
    restrictAvg P J (insert i H) f = restrictAvg P J H f +
    (restrictAvg P (insert i J) H (fun T => f (insert i T)) - restrictAvg P (insert i J) H f) := by
  unfold restrictAvg
  rw [← Law.sub,← Law.add]
  apply P.congr
  intro S
  have e : contains (insert i J) S = contains J S * bit i S := by
    rw [contains,contains,bit,← flag_and,insert_subset_iff,and_comm]
  rw [e,insert_test S H f i]
  ring

lemma heavy_step {k : ℕ} (e : ∀ K, K.card ≤ k → |joint P K - joint Q K| ≤ a)
    (hk : H.card + J.card ≤ k) (hf : Test f) :
    |restrictAvg P J H f - restrictAvg Q J H f| ≤ 3^H.card * a := by
  induction H using Finset.induction_on generalizing J f with
  | empty =>
    have h := e J (by simpa using hk)
    simp only [restrictAvg,inter_empty,Law.mulR,card_empty,pow_zero,one_mul,← sub_mul,abs_mul]
    rw [abs_of_nonneg (hf ∅).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf ∅).2).trans h
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi] at hk ⊢
    have s : H.card + (insert i J).card ≤ k := by
      have := card_insert_le i J
      omega
    have h0 := ih (J := J) (by omega) hf
    have h1 := ih s (hf.comp (insert i))
    have h2 := ih s hf
    rw [restrict_step,restrict_step,pow_succ]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h0).1,(abs_le.mp h1).1,(abs_le.mp h2).2],
      by linarith [(abs_le.mp h0).2,(abs_le.mp h1).2,(abs_le.mp h2).1]⟩

lemma heavy_compare {k : ℕ} (e : Envelope P Q k a b) (hk : H.card ≤ k) (hf : Test f) :
    |review P H f - review Q H f| ≤ 3^k*(a+b) := by
  have et (K : Finset ι) (hh : K.card ≤ k) : |joint P K - joint Q K| ≤ a+b :=
    (e.2.2 K hh).trans (add_le_add_right (mul_le_of_le_one_right e.1
      (joint_chance Q K).2) _)
  have w := heavy_step (H := H) (J := ∅) et (by simpa) hf
  have t : 3^H.card*(a+b) ≤ 3^k*(a+b) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (add_nonneg e.1 e.2.1)
  simpa [review,restrictAvg,contains] using w.trans t

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

lemma marg_error {k : ℕ} (e : Envelope P Q k a b) (hk : 1 ≤ k) (i : ι) :
    |marg P i - marg Q i| ≤ a*marg Q i+b := e.2.2 {i} (by simpa)

lemma total_error [Fintype ι] (P Q : Law (Finset ι)) :
    |total P-total Q| ≤ drift P Q univ := by
  rw [total,total,← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

lemma drift_env [Fintype ι] {k : ℕ} (e : Envelope P Q k a b) (hk : 1 ≤ k) :
    drift P Q univ ≤ a*total Q+orderR ι*b := by
  refine (sum_le_sum (s := univ) fun i _ => marg_error e hk i).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  exact le_rfl

lemma pair_error (e : Envelope P Q 2 a b) (i j : ι) :
    cov P i j ≤ cov Q i j +
    (a*joint Q {i,j} + b + |marg P i-marg Q i| *marg Q j +
      marg P i*|marg P j-marg Q j|) := by
  have t := (abs_le.mp (e.2.2 {i,j} card_le_two)).2
  have u := mul_le_mul_of_nonneg_right (neg_le_abs (marg P i-marg Q i)) (marg_chance Q j).1
  have v := mul_le_mul_of_nonneg_left (neg_le_abs (marg P j-marg Q j)) (marg_chance P i).1
  unfold cov
  linarith

variable [Fintype ι]

lemma row_error (e : Envelope P Q 2 a b) (i : ι) :
    row P i ≤ row Q i + (a*(∑ j ∈ off i,joint Q {i,j}) + orderR ι*b +
      |marg P i-marg Q i| *total Q + marg P i*drift P Q univ) := by
  apply (sum_le_sum (s := off i) (fun j _ => pair_error e i j)).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold row total drift orderR
  apply add_le_add le_rfl
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) e.2.1
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (marg_chance ..).1)) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (drift_sub _ _ (subset_univ _)) (marg_chance ..).1

def loss (Q : Law (Finset ι)) (a b : ℝ) := a*total Q+orderR ι*b
def transfer (Q : Law (Finset ι)) (a b : ℝ) :=
  a*pairs Q + orderR ι^2*b + loss Q a b * (2*total Q + loss Q a b)

lemma loss_nn (Q : Law (Finset ι)) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ loss Q a b :=
  add_nonneg (mul_nonneg ha (total_nn _)) (mul_nonneg (Nat.cast_nonneg _) hb)

lemma transfer_nn (Q : Law (Finset ι)) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ transfer Q a b := by
  have := total_nn Q
  have := pairs_nn Q
  have := loss_nn Q ha hb
  unfold transfer
  positivity

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

variable [Fintype ι]

lemma loss_bound (e : Envelope P Q 2 a b) :
    total P ≤ total Q + loss Q a b := by
  have t : |total P-total Q| ≤ loss Q a b := (total_error ..).trans
    (drift_env e (by decide))
  linarith [(abs_le.mp t).2]

lemma transfer_bound (e : Envelope P Q 2 a b) (U : Finset ι) :
    spanRows P U ≤ spanRows Q U + transfer Q a b := by
  let w (i : ι) := a*(∑ j ∈ off i,joint Q {i,j}) + orderR ι*b +
      |marg P i-marg Q i| *total Q + marg P i*drift P Q univ
  have h (i : ι) : 0 ≤ w i :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg e.1
      (sum_nonneg fun _ _ => (joint_chance ..).1)) (mul_nonneg (Nat.cast_nonneg _) e.2.1))
      (mul_nonneg (abs_nonneg _) (total_nn _))) (mul_nonneg (marg_chance ..).1 (drift_nn ..))
  apply (sum_le_sum (s := U) fun i _ => row_error e i).trans
  change (∑ i ∈ U, (row Q i + w i)) ≤ _
  rw [sum_add_distrib]
  refine add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)).trans ?_)
  simp only [w,sum_add_distrib,← mul_sum,← sum_mul,sum_const,card_univ,nsmul_eq_mul]
  change a*pairs Q + orderR ι*(orderR ι*b) + drift P Q univ*total Q +
      total P*drift P Q univ ≤ _
  have t : drift P Q univ ≤ loss Q a b := drift_env e (by decide)
  unfold transfer
  linarith [mul_le_mul_of_nonneg_right t (total_nn Q),
    mul_le_mul (loss_bound e) t (drift_nn ..)
      (add_nonneg (total_nn Q) (loss_nn Q e.1 e.2.1))]

def penalty (Q : Law (Finset ι)) (a b : ℝ) := 2*transfer Q a b + loss Q a b

lemma discrepancy_bound (e : Envelope P Q 2 a b) (U : Finset ι) :
    discrepancy P Q U ≤ 4*spanRows Q U + penalty Q a b := by
  have h : drift P Q U ≤ loss Q a b :=
    (drift_sub _ _ (subset_univ _)).trans (drift_env e (by decide))
  unfold discrepancy penalty
  linarith [transfer_bound e U]

lemma labelled_bound (hp : P.Associated) (hq : Q.Associated)
    (e : Envelope P Q 2 a b) {k : ℕ} {c d : ℝ} (ek : Envelope P Q k c d)
    (t : H.card ≤ k) :
    TV P Q ≤ 3^k*(c+d) + (4*spanRows Q (univ \ H) + penalty Q a b) := by
  have u : Disjoint (univ \ H) H := disjoint_left.mpr fun _ t h => (mem_sdiff.mp t).2 h
  exact (TV_split hp hq u (sdiff_union_of_subset (subset_univ _))
    (mul_nonneg (by positivity) (add_nonneg ek.1 ek.2.1)) (fun _ hf => heavy_compare ek t hf)).trans
      (add_le_add le_rfl (discrepancy_bound e _))

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

variable [Fintype ι] {v : ι → ℝ}

lemma bits_joint (hv : ∀ i, Chance (v i)) (K : Finset ι) :
    joint (bits univ v) K = ∏ i ∈ K, v i := by
  simpa [joint,contains] using bits_force hv (subset_univ K) (fun _ => 1)

lemma bits_marg (hv : ∀ i, Chance (v i)) (i : ι) :
    marg (bits univ v) i = v i := by simp [marg, bits_joint hv]

lemma bits_row (hv : ∀ i, Chance (v i)) (i : ι) :
    row (bits univ v) i = 0 := by
  apply sum_eq_zero
  intro j hj
  rw [cov,bits_joint hv,prod_pair (mem_off.mp hj).symm,bits_marg hv,bits_marg hv,sub_self]

def separate (Q : Law (Finset ι)) := bits univ (marg Q)

lemma separate_bound (hq : Q.Associated) : TV Q (separate Q) ≤ 2*spanRows Q univ := by
  refine (TV_direct hq (harris (marg_chance Q) univ)).trans ?_
  simp [discrepancy,spanRows,bits_row (marg_chance Q),drift,bits_marg (marg_chance Q)]

def heavy (Q : Law (Finset ι)) (b : ℝ) := univ.filter fun i => b < marg Q i

lemma heavy_bound (Q : Law (Finset ι)) (hb : 0 < b) {k : ℕ} (h : total Q ≤ k*b) :
    (heavy Q b).card ≤ k := by
  have u := sum_le_sum (s := heavy Q b) (f := fun _ => b) (g := marg Q)
    (fun _ hi => (mem_filter.mp hi).2.le)
  rw [sum_const,nsmul_eq_mul] at u
  have t : (heavy Q b).card * b ≤ total Q :=
    u.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (marg_chance ..).1)
  exact Nat.cast_le (α := ℝ) |>.mp (le_of_mul_le_mul_right (t.trans h) hb)

lemma span_bound (ha : 0 ≤ a) (h : ∀ i ∈ U, row Q i ≤ a*marg Q i) :
    spanRows Q U ≤ a * total Q := by
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => (marg_chance ..).1)) ha

lemma span_light (ha : 0 ≤ a) (h : ∀ i, marg Q i ≤ b → row Q i ≤ a*marg Q i) :
    spanRows Q (univ \ heavy Q b) ≤ a * total Q := by
  apply span_bound ha
  intro i hi
  exact h i (not_lt.mp (fun t => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,t⟩)))

lemma span_reference (p : ℝ) (hp : Chance p) (G : Type) [Group G] [Fintype G] (h : ℕ) :
    spanRows (reference G h p) univ ≤ 4/3 * total (reference G h p) := by
  apply span_bound (by norm_num)
  intro g _
  rw [reference_marg hp.1]
  exact row_bound hp _ _

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

variable [Fintype ι] [Nonempty ι]

def price (ι : Type) [Fintype ι] (a b : ℝ) := a + orderR ι^2*b

omit [Nonempty ι] in
lemma price_nn (e : Envelope P Q 2 a b) : 0 ≤ price ι a b :=
  add_nonneg e.1 (mul_nonneg (sq_nonneg _) e.2.1)

lemma price_ge (e : Envelope P Q 2 a b) :
    a ≤ price ι a b ∧ orderR ι*b ≤ price ι a b ∧ orderR ι^2*b ≤ price ι a b := by
  have t := order_one ι
  have u : orderR ι^2*b ≤ price ι a b := le_add_of_nonneg_left e.1
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) e.2.1),
    (mul_le_mul_of_nonneg_right (by nlinarith : orderR ι ≤ orderR ι^2) e.2.1).trans u,u⟩

lemma loss_price (e : Envelope P Q 2 a b) : loss Q a b ≤ price ι a b * (1+total Q) := by
  obtain ⟨u,v,_⟩ := price_ge e
  unfold loss
  linarith [mul_le_mul_of_nonneg_right u (total_nn Q)]

lemma total_price (e : Envelope P Q 2 a b) : |total P-total Q| ≤ price ι a b*(1+total Q) :=
  (total_error ..).trans ((drift_env e (by decide)).trans (loss_price e))

lemma transfer_price (e : Envelope P Q 2 a b) (w : price ι a b ≤ 1)
    (u : spanRows Q univ ≤ 4/3 * total Q) :
    transfer Q a b ≤ 6*price ι a b*(1+total Q)^2 := by
  have t := total_nn Q
  have v := price_nn e
  have h := loss_price e
  have k := loss_nn Q e.1 e.2.1
  have y : (1:ℝ) ≤ (1+total Q)^2 := by nlinarith
  have z : loss Q a b ≤ 1+total Q := h.trans
    (mul_le_of_le_one_left (by positivity) w)
  have s : pairs Q ≤ 2*(1+total Q)^2 := by nlinarith [pairs_le Q]
  have l := mul_le_mul h (by linarith : 2*total Q+loss Q a b ≤ 3*(1+total Q))
    (by positivity) (by positivity)
  have m := mul_le_mul (price_ge e).1 s (pairs_nn Q) v
  have r := (price_ge e).2.2.trans (le_mul_of_one_le_right v y)
  unfold transfer
  linarith

lemma penalty_price (e : Envelope P Q 2 a b) (w : price ι a b ≤ 1)
    (u : spanRows Q univ ≤ 4/3 * total Q) :
    penalty Q a b ≤ 13*price ι a b*(1+total Q)^2 := by
  have v := price_nn e
  have h := (loss_price e).trans (mul_le_mul_of_nonneg_left
    (show 1+total Q ≤ (1+total Q)^2 by nlinarith [total_nn Q]) v)
  unfold penalty
  linarith [transfer_price e w u]

end

end Bases
