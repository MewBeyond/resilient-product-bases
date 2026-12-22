import Bases.Regimes
import Bases.Thinning
import Bases.Tuples

/-!
# Quantitative comparison on the entire power set

Sum the stopped comparison over the retained labels. The discarded coordinates
cost their marginal sum. A small fixed thinning parameter detects sharp examples.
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

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

variable {s : Scheme}

theorem sample_truncation (hp : 0 < p) (hs : p ≤ 1/2) (hB : 4 ≤ B)
    (hn : 4 ≤ orderR G) (hx : 1 ≤ scale G p) (mat : Matches G s m p)
    (hh : 1 ≤ h) (u : ∀ g ∈ K, rt g*p ≤ B*scale G p) (r : Rule) :
    Truncated (actual G r s m h p) (reference G h p) (totalPrice B p (scale G p)) K := by
  have x := scale_nn G p
  refine ⟨by unfold totalPrice; positivity,?_⟩
  intro J j v
  have t := price_geo hp.le x J.card B
  have b : listPrice J.card B p (scale G p) ≤ 1/512 := by linarith
  exact (sample_tuple hp hs hB hn hx mat hh (fun g e => u g (j e)) b r).trans
    (mul_le_mul_of_nonneg_right (by linarith only [t]) (joint_chance ..).1)

theorem all_error (hp : 0 < p) (hs : p ≤ 1/100) (hB : 4 ≤ B)
    (hn : 4 ≤ orderR G) (hx : 1 ≤ scale G p) (mat : Matches G s m p)
    (hh : 1 ≤ h) (small : totalPrice B p (scale G p) ≤ 8) (r : Rule) :
    TV (actual G r s m h p) (reference G h p) ≤
    totalPrice B p (scale G p)*exp (40*intensity G h p) +
      6*orderR G*exp (h-B*scale G p/16) := by
  let z := B*scale G p
  have z₀ : 0 ≤ z := mul_nonneg (by linarith) (scale_nn ..)
  let U := univ.filter (fun g : G => rt g*p ≤ z)
  have a := sample_truncation hp (by linarith) hB hn hx mat hh (K := U)
    (fun _ t => (mem_filter.mp t).2) r
  have b (g : G) (v : g ∈ Uᶜ) : z ≤ rt g*p :=
    le_of_not_ge fun c => mem_compl.mp v (mem_filter.mpr ⟨mem_univ _,c⟩)
  refine (a.full small (by positivity : 0 ≤ 3*exp (h-z/16)) ?_ ?_).trans
    (add_le_add ?_ (le_of_eq (by unfold z;ring)))
  · exact fun g v => many_roots mat hp hs hh z₀ (b g v) r
  · intro g v
    have e := high_reference hp.le h (mem_singleton_self g) ((b g v).trans (mu_rt p g))
    exact e.trans ((exp_le_exp.mpr (by linarith : (h:ℝ)-z/2 ≤ h-z/16)).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))
  · apply mul_le_mul_of_nonneg_left _ a.1
    refine (factorial_bound hp.le h U (by norm_num : (0:ℝ) ≤ 9)).trans ?_
    rw [show ((9:ℝ)^2-1)/2=40 by norm_num]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ => (valid_failure hp.le _ _).1)
      (by norm_num))

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma inverse_short : ∀ᶠ i in l, 1/(T i).n ≤ (T i).p := by
  filter_upwards [e.prob,e.scale_grow.eventually (eventually_ge_atTop 1)] with i p s
  rw [div_le_iff₀ (T i).n_pos,mul_comm]
  exact s.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [p.1,p.2] : (T i).p^2 ≤ (T i).p) (T i).n_pos.le)

theorem coin_rate (a : BoundedMean l T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ r : Rule, TV ((T i).O r) (T i).Q ≤
      C*((T i).L*(T i).p) := by
  obtain ⟨M,_,k⟩ := a
  obtain ⟨_,_,A,_,_,hA,f⟩ := e.conditions
  refine ⟨288*(4*(A+2))*exp (40*M)+2,by positivity,?_⟩
  filter_upwards [k,f,e.prob,e.inverse_short,e.log_grow.eventually (eventually_ge_atTop 1),
    e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100))]
    with i m d p a h small r
  let t := T i
  let u := 4*((t.h:ℝ)+2*t.L)
  have v := t.L_nn
  have y : 0 ≤ u := by unfold u; positivity
  have w : costConst 1*t.p ≤ 1/4 := by norm_num [costConst]; unfold t; linarith
  have z := coin_error (G := t.G) p (by linarith) d.2.2.2.2.2.1 w y r
  have q : exp (t.h-u/4) = 1/(t.n*t.n) := by
    rw [show (t.h:ℝ)-u/4 = -(t.L+t.L) by unfold u;ring,exp_neg,exp_add,t.L_exp,one_div]
  have s : 2*t.n*(1/(t.n*t.n)) = 2*(1/t.n) := by have := t.n_pos; field_simp
  have q' : 2*orderR t.G*exp (t.h-u/4) = 2*(1/t.n) := by rw [q];exact s
  change TV (observed t.G r t.h t.p) (reference t.G t.h t.p) ≤
    _*(t.L*t.p)
  rw [q'] at z
  have hi : premium t.p u ≤ 288*t.p*(4*(A+2)*t.L) := by
    exact mul_le_mul_of_nonneg_left (by unfold u t; linarith [d.2.2.2.2.2.2])
      (mul_nonneg (by norm_num) p.1)
  have ha : exp (40*intensity t.G t.h t.p) ≤ exp (40*M) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self (T i).lam).trans m) (by norm_num))
  have hb : 0 ≤ premium t.p u := mul_nonneg (mul_nonneg (by norm_num) p.1) y
  have w' : 1/t.n ≤ t.L*t.p := a.trans (le_mul_of_one_le_left p.1 h)
  linarith only [w',z,mul_le_mul hi ha (exp_pos _).le (hb.trans hi)]

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma xp_null : Null l (fun i => (T i).x*(T i).p) := by
  obtain ⟨_,C,_,_,_,_,q⟩ := e.conditions
  refine nbound (nconst C (e.small_log 1)) ?_
  filter_upwards [e.prob,q] with i hp w
  rw [pow_one]
  exact ⟨mul_nonneg (T i).x_nn hp.1,(mul_le_mul_of_nonneg_right
    w.2.2.2.2.1 hp.1).trans_eq (by ring)⟩

lemma price_null (B : ℝ) : Null l (fun i => totalPrice B (T i).p (T i).x) :=
  nconst _ e.xp_null

theorem labelled_rate (a : BoundedMean l T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ r : Rule, TV ((T i).D r) (T i).Q ≤
      C*((T i).x*(T i).p) := by
  obtain ⟨M,_,k⟩ := a
  obtain ⟨c,_,A,hc,_,hA,t⟩ := e.conditions
  let B := 4+16*(A+2)/c
  have b : 4 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨4096*B^2*exp (40*M)+6,by positivity,?_⟩
  filter_upwards [k,t,e.prob,e.inverse_short,e.large.eventually (eventually_ge_atTop 4),
    e.scale_grow.eventually (eventually_ge_atTop 1),
    e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    (e.price_null B).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<8))] with i m w p h n v s u r
  let y := T i
  have z := all_error w.2.1 s b n v w.1 w.2.2.2.2.2.1 u r
  have a₀ : 0 ≤ totalPrice B y.p y.x := by
    have : 0 ≤ y.p := p.1
    have := y.x_nn
    unfold totalPrice
    positivity
  have q : (y.h:ℝ)-B*y.x/16 ≤ -(y.L+y.L) := by
    have o : (16*(A+2)/c)*(c*y.L) = 16*(A+2)*y.L := by field_simp
    have h₀ : c*y.L ≤ y.x := w.2.2.2.1
    have h₁ : (y.h:ℝ) ≤ A*y.L := w.2.2.2.2.2.2
    have h₂ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 16*(A+2)/c)
    unfold B
    linarith [y.x_nn]
  have t' : exp (y.h-B*y.x/16) ≤ 1/(y.n*y.n) := by
    have t := exp_le_exp.mpr q
    rwa [exp_neg,exp_add,y.L_exp,← one_div] at t
  have s' : 6*y.n*exp (y.h-B*y.x/16) ≤ 6*(y.x*y.p) := calc
    _ ≤ 6*y.n*(1/(y.n*y.n)) := mul_le_mul_of_nonneg_left t'
      (mul_nonneg (by norm_num) y.n_pos.le)
    _ = 6*(1/y.n) := by have := y.n_pos; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (le_mul_of_one_le_left p.1 v)) (by norm_num)
  apply z.trans
  rw [show (4096 * B^2 * exp (40*M) + 6) * ((T i).x * (T i).p) =
    totalPrice B y.p y.x * exp (40*M) + 6*(y.x*y.p) by unfold totalPrice y;ring]
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self y.lam).trans m) (by norm_num))) a₀) s'

end Regime

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

variable {s : Scheme}

def dimRay := exp (-80)/16777216

lemma dimRay_pos : 0 < dimRay := by unfold dimRay; positivity
lemma dimRay_ok : Chance dimRay := by
  have t : exp (-80) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  exact ⟨dimRay_pos.le,by unfold dimRay; linarith⟩

lemma dimRay_cost (t : ℝ) : dimRay^2 * (65536*t) * exp 80 = dimRay/256*t := by
  have h : dimRay*exp 80 = 1/16777216 := by
    unfold dimRay
    rw [div_mul_eq_mul_div,← exp_add,neg_add_cancel,exp_zero]
  linarith [congrArg (fun u => dimRay*t*u) h]

lemma sample_detector (hp : 0 < p) (hs : p ≤ 1/2)
    (hn : 4 ≤ orderR G) (hx : 1 ≤ scale G p) (mat : Matches G s m p)
    (u : ∀ g ∈ K, rt g = 0) (v : ∑ g ∈ K, failure 1 p g ≤ 2)
    (w : totalPrice 4 p (scale G p) ≤ 1/2)
    (t : scale G p*p/128 ≤
      |∑ g ∈ K, (marg (actual G r s m 1 p) g - marg (reference G 1 p) g)|) :
    dimRay/256*(scale G p*p) ≤ TV (actual G r s m 1 p) (reference G 1 p) := by
  let P := actual G r s m 1 p
  let Q := reference G 1 p
  have d := sample_truncation hp hs (le_refl 4) hn hx mat (le_refl 1) (K := K)
    (fun g l => by rw [u g l,zero_mul];linarith) r
  have e := d.second (Subset.rfl) w dimRay_ok
  have k : |thinner P Q dimRay ∅ K| ≤ TV P Q := by
    simpa [thinner,restrictAvg,contains] using
      ((tilted_test dimRay_ok).comp (fun S : Finset G => S∩K)).bound P Q
  have y : weight Q ∅ K ≤ exp 80 := by
    have l := factorial_bound hp.le 1 K (by norm_num : (0:ℝ) ≤ 9)
    have b : ((9:ℝ)^2-1)/2*(∑ g ∈ K, failure 1 p g) ≤ 80 := by linarith
    simpa [weight,restrictAvg,contains,Q] using l.trans (exp_le_exp.mpr b)
  have b := e.trans (mul_le_mul_of_nonneg_left y (mul_nonneg (sq_nonneg _) d.1))
  rw [show totalPrice 4 p (scale G p) = 65536*(scale G p*p) by unfold totalPrice; ring,
    dimRay_cost] at b
  have ht := mul_le_mul_of_nonneg_left t dimRay_pos.le
  rw [← abs_of_pos dimRay_pos,← abs_mul,abs_of_pos dimRay_pos] at ht
  rcases le_abs.mp ht with h|h <;>
    linarith only [h,(abs_le.mp k).1,(abs_le.mp k).2,(abs_le.mp b).1,(abs_le.mp b).2]

end

end Bases
