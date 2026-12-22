import Bases.Regimes

/-!
# Stability of marginal sums under perturbation

Retain the singleton estimates only where changing the sampling parameter
has a small effect on the Poisson mean. Loops control all other labels.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def Proximity (l : Filter ι) (T : ι → Play) (q : ι → ℝ) :=
  ∀ᶠ i in l, (T i).low ≤ q i ∧ q i ≤ (T i).high

namespace Regime
variable (e : Regime l T)
include e

lemma near_p : Proximity l T fun i => (T i).p :=
  e.has_bracket.mono fun _ a => ⟨a.shift.2.1,a.shift.2.2.1⟩

lemma near_lo : Proximity l T fun i => (T i).low :=
  e.has_bracket.mono fun _ a => ⟨le_rfl,a.pair.2.2⟩

lemma near_hi : Proximity l T fun i => (T i).high :=
  e.has_bracket.mono fun _ a => ⟨a.pair.2.2,le_rfl⟩

end Regime

namespace Proximity
variable {q : ι → ℝ} (u : Proximity l T q) (e : Regime l T)
include u e

lemma small : ∀ᶠ i in l, 0 ≤ q i ∧ q i ≤ 2*(T i).p := by
  filter_upwards [u,e.has_bracket] with i a b
  exact ⟨b.pair.1.1.trans a.1,a.2.trans b.shift.2.2.2⟩

lemma valid : ∀ᶠ i in l, Chance (q i) := by
  filter_upwards [u,e.has_bracket] with i a b
  exact ⟨b.pair.1.1.trans a.1,a.2.trans b.pair.2.1.2⟩

lemma null : Null l q := nbound (nconst 2 e.prob_null) (u.small e)

lemma relative_limit (k : ℕ) : Null l (fun i => (T i).relative (q i) k) := by
  have t : Null l (fun i => q i*(T i).u k) := by
    refine nbound (nconst 2 (e.budget_limit k)) ?_
    filter_upwards [u.small e] with i hi
    rw [← mul_assoc]
    exact ⟨mul_nonneg hi.1 ((T i).u_nn _),mul_le_mul_of_nonneg_right hi.2 ((T i).u_nn _)⟩
  simpa only [Play.relative,slack,mul_assoc,exp_zero,sub_self] using
    ((nconst (costConst k) t).rexp.sub_const 1)

lemma envelope (k : ℕ) (r : Rule) :
    ∀ᶠ i in l, Envelope (observed (T i).G r (T i).h (q i))
      (reference (T i).G (T i).h (q i)) k ((T i).relative (q i) k) ((T i).residue k) := by
  filter_upwards [u.valid e,e.allowance,(u.null e).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (nconst (costConst k) (u.null e)).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
    with i a b c t
  exact tuple_envelope a c b ((T i).u_nn k) t r

lemma budget_gap : ∀ᶠ i in l, |intensity (T i).G (T i).h (q i) - (T i).lam| ≤
    (exp (32*(T i).d*(T i).u 2)-1)*(T i).lam + (T i).n*(T i).residue 2 := by
  filter_upwards [u,e.has_bracket] with i a b
  set t := T i
  let J := intensity t.G t.h
  have j : J t.high ≤ J (q i) := intensity_anti (b.pair.1.1.trans a.1) a.2 t.h _
  have k : J (q i) ≤ J t.low := intensity_anti b.pair.1.1 a.1 t.h _
  have v : J t.high ≤ t.lam := intensity_anti b.valid.1 b.shift.2.2.1 t.h _
  have w : t.lam ≤ J t.low := intensity_anti b.pair.1.1 b.shift.2.1 t.h _
  have m : J t.low ≤ exp (32*t.d*t.u 2)*J t.high + t.n*t.residue 2 := by
    apply (mean_bracket b t.G t.h (t.u 2)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [t.u_nn 2])) t.n_pos.le)
  have g := mul_le_mul_of_nonneg_left v (exp_pos (32*t.d*t.u 2)).le
  change |J (q i)-t.lam| ≤ _
  apply abs_le.mpr
  have z := mul_le_mul_of_nonneg_right (sub_nonneg.mpr (one_le_exp_iff.mpr
    (show 0 ≤ 32*t.d*t.u 2 by have := b.rad; have := t.u_nn 2; positivity)))
    (sub_nonneg.mpr v)
  constructor <;> linarith

end Proximity

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Proximity

variable {q : ι → ℝ} (u : Proximity l T q) (e : Regime l T)
include u e

lemma price_limit : Null l (fun i => price (T i).G ((T i).relative (q i) 2) ((T i).residue 2)) :=
  nadd (u.relative_limit e 2) (e.residue_limit 2)

lemma intensity_shift (a : BoundedMean l T) :
    Null l (fun i => intensity (T i).G (T i).h (q i) - (T i).lam) := by
  have t : Null l (fun i => exp (32*(T i).d*(T i).u 2)-1) := by
    simpa using (e.multiplier 2).sub_const 1
  exact squeeze_abs (u.budget_gap e) (nadd (Limited.null_mul a t) (e.residue_one 2))

lemma stable_Q (a : BoundedMean l T) :
    Null l (fun i => total (reference (T i).G (T i).h (q i)) - (T i).lam) := by
  apply (u.intensity_shift e a).congr'
  filter_upwards [u.valid e] with i hi
  rw [reference_total hi.1]

lemma limited_Q (a : BoundedMean l T) :
    Limited l (fun i => total (reference (T i).G (T i).h (q i))) := by
  simpa only [sub_add_cancel] using (limited_lim (u.stable_Q e a)).plus a

lemma stable_O (a : BoundedMean l T) (r : Rule) :
    Null l (fun i => total (observed (T i).G r (T i).h (q i)) - (T i).lam) := by
  have v := u.stable_Q e a
  have t := ((limited_const 1).plus (u.limited_Q e a)).null_mul (u.price_limit e)
  have m : Null l (fun i => total (observed (T i).G r (T i).h (q i)) -
      total (reference (T i).G (T i).h (q i))) :=
    squeeze_abs ((u.envelope e 2 r).mono fun _ h => total_price h) t
  simpa only [sub_add_sub_cancel] using nadd m v

lemma growing_Q (a : GrowingMean l T) :
    Tendsto (fun i => total (reference (T i).G (T i).h (q i))) l atTop := by
  have m := (e.multiplier 2).eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 3/2))
  have t := (e.residue_one 2).eventually (ge_mem_nhds one_pos)
  have g : Tendsto (fun i => (T i).lam/2 - 1) l atTop :=
    by simpa only [sub_eq_add_neg] using
      ((Filter.Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 2) a).atTop_add
        (tendsto_const_nhds (x := (-1:ℝ))))
  apply tendsto_atTop_mono' _ _ g
  filter_upwards [m,t,u.valid e,u.budget_gap e,e.prob] with i h w v b p
  have nn : 0 ≤ (T i).lam := intensity_nn _ _ p.1
  rw [reference_total v.1]
  have f := mul_le_mul_of_nonneg_right h nn
  linarith [(abs_le.mp b).1]

end Proximity

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Proximity

variable {q : ι → ℝ} (u : Proximity l T q) (e : Regime l T)
include u e

lemma observed_vanish (a : GrowingMean l T) (r : Rule) :
    Null l (fun i => survive (observed (T i).G r (T i).h (q i))) := by
  have m := u.growing_Q e a
  have h := u.price_limit e
  refine nbound (nadd ((tendsto_const_nhds (x := 16)).div_atTop m) (nconst 96 h)) ?_
  filter_upwards [u.envelope e 2 r,h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    u.valid e,m.eventually (eventually_ge_atTop 1)] with i v b p t
  exact ⟨(survive_chance _).1,large_void v b (span_reference _ p _ _) t⟩

lemma vanishing_reference (a : GrowingMean l T) :
    Null l (fun i => survive (reference (T i).G (T i).h (q i))) := by
  have m := u.growing_Q e a
  refine nbound ((tendsto_const_nhds (x := 3)).div_atTop m) ?_
  filter_upwards [u.valid e,eventually_pos m] with i v t
  exact ⟨(survive_chance _).1,reference_void (span_reference _ v _ _) t⟩

lemma penalty_limit (a : BoundedMean l T) :
    Null l (fun i => penalty (reference (T i).G (T i).h (q i))
      ((T i).relative (q i) 2) ((T i).residue 2)) := by
  have h := u.price_limit e
  have t := (limited_const 1).plus (u.limited_Q e a)
  have v := (t.times t).null_mul (nconst 13 h)
  refine nbound v ?_
  filter_upwards [u.envelope e 2 .deletion,h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),
    u.valid e] with i c b p
  rw [← sq]
  refine ⟨?_,penalty_price c b (span_reference _ p _ _)⟩
  exact add_nonneg (mul_nonneg (by norm_num) (transfer_nn _ c.1 c.2.1)) (loss_nn _ c.1 c.2.1)

end Proximity

end

end Bases
