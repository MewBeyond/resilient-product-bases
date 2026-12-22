import Bases.Curvature
import Bases.Stopped

/-!
# Exponential moments of repeated draws

The current image has at most as many elements as positions exposed. This
bounds the conditional repeat probability and hence an exponential moment.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

variable [Nonempty ι]

lemma fair_indicator (S : Finset ι) :
    fair ι (fun x => flag (x ∈ S)) = (S.card:ℝ)/orderR ι := by
  rw [fair_avg,flag_sum,div_eq_inv_mul]
  congr 3
  ext; simp

lemma repeat_exp (S : Finset ι) (j : ℕ) (a : ℝ) :
    fair ι (fun x => exp (a*(((j+1:ℕ):ℝ)-(insert x S).card))) =
    exp (a*((j:ℝ)-S.card))*(1+(exp a-1)*((S.card:ℝ)/orderR ι)) := by
  rw [← fair_indicator,← Law.mul,← Law.const (fair ι) 1,← Law.add,← Law.mul]
  apply Law.congr
  intro x
  by_cases r : x ∈ S
  · rw [card_insert_of_mem r,flag_yes r,Nat.cast_succ,
      show a*((j:ℝ)+1-S.card) = a*(j-S.card)+a by ring,exp_add,Law.const]
    ring
  rw [card_insert_of_notMem r,flag_no r,Nat.cast_succ,Nat.cast_succ]
  simp

lemma cost_repeats (ha : 0 ≤ a) (s : (m:ℝ) = orderR ι*p) :
    iid ι m (fun S => exp (a*((m:ℝ)-S.card))) ≤ exp (m*((exp a-1)*p)) := by
  suffices h : ∀ j ≤ m, iid ι j (fun S => exp (a*((j:ℝ)-S.card))) ≤ exp (j*((exp a-1)*p))
    from h _ le_rfl
  intro j v
  induction j with
  | zero =>
    rw [iid_zero]
    change exp (a*((0:ℕ)-((∅ : Finset ι).card:ℝ))) ≤ _
    simp
  | succ j ih =>
    rw [iid_succ,Law.bind_apply]
    simp_rw [Law.map_apply,repeat_exp]
    rw [Nat.cast_succ,add_mul,one_mul,exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le)
    rw [← Law.mulR]
    refine iid_le _ fun S hS => mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have c : (S.card:ℝ)/orderR ι ≤ p := by
      rw [div_le_iff₀ (order_pos _),mul_comm,← s]
      exact_mod_cast (show S.card ≤ m by omega)
    rw [add_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr
      (one_le_exp_iff.mpr ha))) le_rfl).trans (add_one_le_exp _)

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

variable [Nonempty ι]

namespace Smooth

variable (e : Smooth f m a)
include e

lemma lose (hm : 1 ≤ m) (hs : (m:ℝ) ≤ orderR ι/2) (ha : a ≤ 1/16) (r : j ≤ m) :
    turn f j ≤ exp (8*a*((m:ℝ)-j))*turn f m := by
  have y : exp (-(8*a)) ≤ 1-4*a := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
    nlinarith [e.positive]
  have h : exp (-(8*a))*exp (8*a) = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  suffices t : ∀ k, j ≤ k → k ≤ m → turn f j ≤ exp (8*a*((k:ℝ)-j))*turn f k from
    t _ r le_rfl
  intro k jk
  induction k,jk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    intro s
    have u := (mul_le_mul_of_nonneg_right y (turn_nn e.nn k)).trans
      (e.fixed_step (by omega) hs hm)
    have q := mul_le_mul_of_nonneg_left u (exp_pos (8*a)).le
    rw [← mul_assoc,mul_comm _ (exp (-(8*a))),h,one_mul] at q
    rw [Nat.cast_succ,show 8*a*((k:ℝ)+1-j)=8*a*((k:ℝ)-j)+8*a by ring,exp_add,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left q (exp_pos _).le)

lemma repeats_price (hp : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m)
    (hs : p ≤ 1/2) (ha : a ≤ 1/16) (r : p ≤ a) :
    iid ι m f ≤ exp (16*m*a^2)*turn f m := by
  have b : (m:ℝ) ≤ orderR ι/2 := by
    rw [s]
    linarith [mul_le_mul_of_nonneg_left hs (order_pos ι).le]
  have a₀ := e.positive
  rw [← turn_card (iid_sym ι m) f]
  have k : 0 ≤ 8*a := by positivity
  have c : exp (8*a)-1 ≤ 16*a := by linarith [exp_budget k (by linarith)]
  have d : exp (m*((exp (8*a)-1)*p)) ≤ exp (16*m*a^2) := by
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul c r hp.1 (by positivity)) (Nat.cast_nonneg m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((cost_repeats k s).trans d) (turn_nn e.nn m))
  rw [← Law.mulR]
  exact iid_le _ fun _ h => e.lose hm b ha h

end Smooth

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

variable [Nonempty ι]

namespace Smooth

variable (e : Smooth f m a)
include e

omit e in
lemma uniform_iid (h : Antitone f) (t : m ≤ Fintype.card ι) :
    fixed ι m f ≤ iid ι m f := by
  rw [← turn_card (iid_sym _ m) f,← Law.const (iid ι m) (fixed ι m f)]
  exact iid_le _ fun _ h' => turn_anti h h' t

theorem sample_error (hp : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m)
    (hs : p ≤ 1/2) (ha : a ≤ 1/16) (r : p ≤ a) (h : m*a^2 ≤ 1/128) (u : Scheme) :
    |sample ι u m p f - draw ι p f| ≤ 144*(m*a^2)*draw ι p f := by
  have z : m ≤ Fintype.card ι := by
    have t : (m:ℝ) ≤ orderR ι := s.trans_le (mul_le_of_le_one_right (order_pos _).le hp.2)
    unfold orderR at t
    exact_mod_cast t
  have n := (draw ι p).lower e.nn
  have v : 0 ≤ (m:ℝ)*a^2 := by positivity
  have w := e.fixed_error hp s hm
  have y := e.repeats_price hp s hm hs ha r
  have lo : fixed ι m f ≤ iid ι m f := uniform_iid e.anti z
  have t : turn f m ≤ 2*draw ι p f := by
    linarith [(abs_le.mp w).2,mul_le_mul_of_nonneg_right h n]
  have b := exp_budget (show 0 ≤ 16*m*a^2 by positivity) (by linarith)
  have x := mul_le_mul_of_nonneg_right b (turn_nn e.nn m)
  have q := mul_le_mul_of_nonneg_left t v
  have k := mul_nonneg v n
  change turn f m ≤ _ at lo
  cases u with
  | coin => simp only [sample,sub_self,abs_zero]; positivity
  | uniform =>
    change |turn f m - _| ≤ _
    linarith
  | repeatDraw =>
    rw [sample,abs_le]
    constructor <;> linarith [(abs_le.mp w).1,(abs_le.mp w).2]

end Smooth

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

variable [Nonempty ι]

omit [Nonempty ι] in
lemma floor_compare (hp : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m)
    (hf : Test f) (t : Antitone f) (u : (m:ℝ)/2 ≤ j) (v : j ≤ Fintype.card ι) :
    turn f j ≤ 2*draw ι (p/4) f := by
  have h : Chance (p/4) := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have b : 0 < (m:ℝ) := by exact_mod_cast hm
  have k : 0 ≤ turn f j := turn_nn (fun _ => (hf _).1) _
  have y (T : Finset ι) :
      (m:ℝ)*turn f j ≤ (m:ℝ)*turn f T.card + 2*T.card*turn f j := by
    rcases le_total T.card j with q|q
    · exact (mul_le_mul_of_nonneg_left (turn_anti t q v) b.le).trans
        (le_add_of_nonneg_right (by positivity))
    have l : (m:ℝ) ≤ 2*T.card := by linarith [show (j:ℝ) ≤ T.card by exact_mod_cast q]
    exact (mul_le_mul_of_nonneg_right l k).trans
      (le_add_of_nonneg_left (mul_nonneg b.le (turn_nn (fun _ => (hf _).1) _)))
  have w := (draw ι (p/4)).lower y
  rw [Law.add,Law.mul,Law.mulR,Law.mul,turn_card (coin_sym _ h) f,← total_card,draw_total _ h] at w
  rw [show orderR ι*(p/4) = (m:ℝ)/4 by rw [s];ring] at w
  apply le_of_mul_le_mul_left _ b
  linarith

lemma sparse_iid (hp : Chance p) (s : (m:ℝ) = orderR ι*p) (hm : 1 ≤ m)
    (hs : p ≤ 1/8) (hf : Test f) (t : Antitone f) :
    iid ι m f ≤ 2*draw ι (p/4) f + exp (-((m:ℝ)/8)) := by
  let c := exp (-((m:ℝ)/4))
  have v : 0 ≤ 2 * draw ι (p/4) f :=
    mul_nonneg (by norm_num) ((draw ..).lower fun S => (hf S).1)
  have b : m ≤ Fintype.card ι := by
    have a := s.trans_le (mul_le_of_le_one_right (order_pos ι).le hp.2)
    unfold orderR at a
    exact_mod_cast a
  have n := cost_repeats (by norm_num : (0:ℝ) ≤ 1/2) s
  have d := mul_le_mul_of_nonneg_left n (show 0 ≤ c from (exp_pos _).le)
  have y : c*exp (m*((exp (1/2)-1)*p)) ≤ exp (-((m:ℝ)/8)) := by
    unfold c
    rw [← exp_add,exp_le_exp]
    have z := exp_budget (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
    have w : (exp (1/2)-1)*p ≤ 1/8 := by nlinarith [hp.1]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg m)]
  refine le_trans ?_ (add_le_add le_rfl (d.trans y))
  rw [← Law.mul (iid ι m) c,← Law.const (iid ι m) (2*draw ι (p/4) f),← Law.add,← turn_card (iid_sym ι m) f]
  apply iid_le
  intro S a
  rcases le_total ((m:ℝ)/2) (S.card:ℝ) with e|e
  · exact (floor_compare hp s hm hf t e (card_le_univ S)).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (exp_pos _).le))
  refine ((hf.eval (fixed ι S.card)).2).trans (le_add_of_nonneg_of_le v ?_)
  unfold c
  rw [← exp_add,one_le_exp_iff]
  linarith

end

end Bases
