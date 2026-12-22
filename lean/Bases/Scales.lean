import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Bases.Expectation

/-!
# Asymptotic scales and exponential decay

The estimates use a common filter, so one may restrict to a subsequence or an
ultrafilter without introducing a new growth assumption.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

lemma to_sqrt (hu : Tendsto u l atTop) : Tendsto (fun i => √(u i)) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hu.eventually (eventually_ge_atTop (b^2))] with i hi
  exact (le_abs_self b).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hi)

lemma eventually_pos (hu : Tendsto u l atTop) : ∀ᶠ i in l, 0 < u i :=
  hu.eventually (eventually_gt_atTop _)

lemma squeeze_abs (e : ∀ᶠ i in l, |u i| ≤ v i) (a : Tendsto v l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  simpa using tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := u) (by
    simpa using a.neg : Tendsto (fun i => -v i) l (𝓝 0)) a
    (e.mono fun _ h => (abs_le.mp h).1) (e.mono fun _ h => (abs_le.mp h).2)

lemma tendsto_shift (h : Tendsto u l (𝓝 x))
    (e : ∀ᶠ i in l, |u i - v i| ≤ w i) (a : Tendsto w l (𝓝 0)) :
    Tendsto v l (𝓝 x) := by
  have t := squeeze_abs (u := fun i => u i-v i) e a
  simpa using h.sub t

lemma log_sqrt (hx : 0 < x) : log (√x) = log x / 2 := by
  have t := log_pow (√x) 2
  rw [sq_sqrt hx.le] at t
  norm_num at t
  linarith

lemma scaled_small (hu : Tendsto u l atTop)
    (hv : Tendsto (fun i => v i/√(u i)) l (𝓝 z)) :
    Tendsto (fun i => v i/u i) l (𝓝 0) := by
  refine (hv.div_atTop (to_sqrt hu)).congr' ?_
  filter_upwards [eventually_pos hu] with i hi
  rw [div_div,← sq,sq_sqrt hi.le]

lemma scale_ratio (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => (v i-u i)/√(u i)) l (𝓝 z)) :
    Tendsto (fun i => v i/u i) l (𝓝 1) := by
  have e := (scaled_small (v := fun i => v i-u i) hu h).add_const 1
  rw [zero_add] at e
  refine e.congr' ?_
  filter_upwards [eventually_pos hu] with i hi
  rw [sub_div,div_self hi.ne',sub_add_cancel]

lemma ratio_grows (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => v i/u i) l (𝓝 z)) (hz : 0 < z) : Tendsto v l atTop := by
  refine (hu.atTop_mul_pos hz h).congr' ?_
  filter_upwards [eventually_pos hu] with i hi
  rw [mul_div_cancel₀ _ hi.ne']

lemma swap_scale (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => (v i-u i)/√(u i)) l (𝓝 z)) :
    Tendsto (fun i => (u i-v i)/√(v i)) l (𝓝 (-z)) := by
  have t := (scale_ratio hu h).sqrt
  rw [sqrt_one] at t
  have e := h.neg.div t one_ne_zero
  rw [div_one] at e
  refine e.congr' ?_
  filter_upwards [eventually_pos hu,eventually_pos (ratio_grows hu (scale_ratio hu h) one_pos)] with i hi vi
  rw [Pi.div_apply,sqrt_div vi.le,← neg_div,neg_sub,div_div_div_cancel_right₀
    (sqrt_pos.mpr hi).ne']

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

abbrev Null (l : Filter ι) (u : ι → ℝ) := Tendsto u l (𝓝 0)

def Limited (l : Filter ι) (u : ι → ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, |u i| ≤ c

lemma limited_of_nonneg (hu : ∀ᶠ i in l, 0 ≤ u i) (h : ∀ᶠ i in l, u i ≤ c) :
    Limited l u := by
  refine ⟨max 1 c,by positivity,?_⟩
  filter_upwards [hu,h] with i a b
  rw [abs_of_nonneg a]; exact b.trans (le_max_right ..)

lemma limited_const (c : ℝ) : Limited l (fun _ => c) :=
  ⟨|c|+1, by positivity,.of_forall fun _ => by linarith⟩

lemma limited_lim (h : Tendsto u l (𝓝 x)) : Limited l u :=
  ⟨|x|+1,by positivity,h.abs.eventually (ge_mem_nhds (by linarith))⟩

lemma Limited.weaken (h : Limited l u) {l' : Filter ι} (e : l' ≤ l) : Limited l' u := by
  obtain ⟨c,hc,q⟩ := h
  exact ⟨_,hc,q.filter_mono e⟩

lemma Limited.plus (a : Limited l u) (b : Limited l v) : Limited l (fun i => u i+v i) := by
  obtain ⟨c,hc,t⟩ := a
  obtain ⟨d,hd,s⟩ := b
  exact ⟨c+d,by positivity,(t.and s).mono fun _ h => (abs_add_le ..).trans (add_le_add h.1 h.2)⟩

lemma Limited.times (a : Limited l u) (b : Limited l v) : Limited l (fun i => u i*v i) := by
  obtain ⟨c,hc,t⟩ := a
  obtain ⟨d,hd,s⟩ := b
  refine ⟨c*d,by positivity,?_⟩
  filter_upwards [t,s] with i hi ti
  rw [abs_mul]
  exact mul_le_mul hi ti (abs_nonneg _) hc.le

lemma Limited.down (h : Limited l v) (e : ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ v i) :
    Limited l u := by
  obtain ⟨c,hc,t⟩ := h
  exact ⟨c,hc,(t.and e).mono fun _ a => by
    rw [abs_of_nonneg a.2.1];exact a.2.2.trans ((le_abs_self _).trans a.1)⟩

lemma nadd (a : Null l u) (b : Null l v) : Null l (fun i => u i+v i) := by
  simpa only [zero_add] using a.add b

lemma nsub (a : Null l u) (b : Null l v) : Null l (fun i => u i-v i) := by
  simpa only [sub_zero] using a.sub b

lemma nconst (c : ℝ) (a : Null l u) : Null l (fun i => c*u i) := by
  simpa only [mul_zero] using a.const_mul c

lemma Limited.mul_null (h : Limited l u) (a : Null l v) : Null l (fun i => u i*v i) := by
  obtain ⟨c,_,e⟩ := h
  apply squeeze_abs _ (nconst c (by simpa using a.abs : Null l (fun i => |v i|)))
  filter_upwards [e] with i hi
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

lemma Limited.null_mul (h : Limited l v) (a : Null l u) : Null l (fun i => u i*v i) := by
  simpa only [mul_comm] using h.mul_null a

lemma nbound (hv : Null l v) (e : ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ v i) : Null l u :=
  squeeze_zero' (e.mono fun _ a => a.1) (e.mono fun _ a => a.2) hv

lemma nsquare (h : Null l (fun i => u i^2)) : Null l u := by
  refine squeeze_abs (v := fun i => √(u i^2)) ?_ ?_
  · exact .of_forall fun i => (sqrt_sq_eq_abs _).symm.le
  simpa only [sqrt_zero] using h.sqrt

lemma via_diff (h : Null l (fun i => u i-v i)) (e : Tendsto v l (𝓝 x)) :
    Tendsto u l (𝓝 x) := by simpa using h.add e

lemma via_abs (h : Null l (fun i => |u i-v i|)) (e : Tendsto v l (𝓝 x)) :
    Tendsto u l (𝓝 x) := via_diff (squeeze_abs (.of_forall fun _ => le_rfl) h) e

lemma log_power_div (hu : Tendsto u l atTop) (k : ℕ) :
    Null l (fun i => (log (u i))^k / u i) := by
  simpa only [Function.comp_def,one_mul,add_zero] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp hu

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

lemma log_root_null (hu : Tendsto u l atTop) : Null l (fun i => log (u i)/√(u i)) := by
  apply nsquare
  refine (log_power_div hu 2).congr' ?_
  filter_upwards [eventually_pos hu] with i hi
  rw [div_pow,sq_sqrt hi.le]

lemma div_trial (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => v i/√(u i)) l atTop) (a b : ℝ) :
    Tendsto (fun i => v i-a*√(u i)-(b+log (u i)/2)) l atTop := by
  have t : Tendsto (fun i => (v i-a*√(u i)-(b+log (u i)/2))/√(u i)) l atTop := by
    have r := ((tendsto_const_nhds (x := b)).div_atTop (to_sqrt hu)).add
      ((log_root_null hu).div_const 2)
    apply ((h.atTop_add (tendsto_const_nhds (x := -a))).atTop_add r.neg).congr'
    filter_upwards [eventually_pos hu] with i hi
    have := sqrt_pos.mpr hi
    field_simp;ring
  apply (t.atTop_mul_atTop₀ (to_sqrt hu)).congr'
  filter_upwards [eventually_pos hu] with i hi
  exact div_mul_cancel₀ _ (sqrt_pos.mpr hi).ne'

lemma root_dominates (hu : Tendsto u l atTop) {c : ℝ} (hc : 0 < c)
    (e : ∀ᶠ i in l, c*u i ≤ v i) :
    Tendsto (fun i => v i/√(u i)) l atTop := by
  apply tendsto_atTop_mono' _ _ ((to_sqrt hu).const_mul_atTop hc)
  filter_upwards [e,eventually_pos hu] with i he hi
  rw [le_div_iff₀ (sqrt_pos.mpr hi),mul_assoc,← sq,sq_sqrt hi.le]
  exact he

lemma divided_limit (h : Tendsto (fun i => v i/u i) l (𝓝 x)) (hu : Tendsto u l atTop)
    (hx : 0 < x) : Tendsto (fun i => v i/√(u i)) l atTop := by
  apply root_dominates hu (show 0 < x/2 by positivity)
  filter_upwards [eventually_pos hu,h.eventually (le_mem_nhds (show x/2 < x by linarith))]
    with i hi he
  exact (le_div_iff₀ hi).mp he

end

end Bases
