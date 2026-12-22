import Bases.Exceptional
import Bases.PairTest

/-!
# Count and product obstructions in the windows

The one-label witness separates the count from Poisson by a void event.
The two-label witness separates the full table from independent coordinates.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ}

namespace Spot

variable (e : Spot l T q j g t b)
include e

lemma limiting_intensity [l.IsCountablyGenerated] (hj : 1 ≤ j) :
    Tendsto (fun i => (T i).lam) l (𝓝 (b+(j:ℝ)*(1-Phi t))) := by
  apply via_diff _ (e.ordinary_total.add ((e.critical_fail hj).const_mul (j:ℝ)))
  refine squeeze_abs ?_ e.identity_cost
  filter_upwards [e.prob,e.scale_grow.eventually (eventually_ge_atTop 1)] with i hi he
  have k := e.exceptional i
  let u := (T i).h
  let p := (T i).p
  have r : ∑ y ∈ orbit (g i), failure u p y = j * failure u p (g i) := by
    rw [sum_congr rfl (g := fun _ => failure u p (g i))
      (fun _ hv => by rw [failure,failure,mu_orbit hv]),sum_const,nsmul_eq_mul,k.length]
  rw [Play.lam,intensity,← sum_add_sum_compl (insert 1 (orbit (g i))),residueSet]
  have t' : (j:ℝ) * failure (T i).h (T i).p (g i) = _ := r.symm
  change |(∑ y ∈ insert 1 (orbit (g i)), failure u p y) + _ - (_+_)| ≤ _
  rw [t']
  by_cases c : 1 ∈ orbit (g i)
  · rw [insert_eq_of_mem c,add_comm,sub_self,abs_zero]
    exact (exp_pos _).le
  rw [sum_insert c,add_assoc,add_comm (∑ y ∈ orbit (g i), _),add_sub_cancel_right]
  rw [abs_of_nonneg (valid_failure hi.1 _ _).1]
  apply le_trans (tail_tilt (mu_nn hi.1 _) _)
  have v := k.cost_id (show g i ≠ 1 by rintro t;apply c;rw [t];exact self_orbit _) hi.1 he
  exact exp_le_exp.mpr (by unfold u;linarith)

lemma independent_gap [l.IsCountablyGenerated] (f : j=2) (r : Rule) :
    Tendsto (fun i => TV ((T i).D r) (T i).B) l (𝓝 (2*(Phi2 t-(Phi t)^2))) := by
  have w := e.incident_sum e.bounded (e.screened e.ordinary_light)
  have u := (e.critical_fail (by omega)).const_sub 1
  rw [sub_sub_cancel] at u
  apply via_diff _ (((e.class_two f).sub (u.pow 2)).const_mul 2)
  refine squeeze_abs ?_ (nadd (e.labelled e.bounded r) (nconst 2 w))
  exact e.prob.mono fun i hp => pair_distance hp.1 _ (g i) ((e.exceptional i).length.trans f) _

lemma singleton_independence (f : j=1) (r : Rule) :
    Null l (fun i => TV ((T i).D r) (T i).B) := by
  apply e.bernoulli_TV e.bounded
  intro ε hε
  filter_upwards [e.ordinary_light (ε/2) (by positivity)] with i hi
  intro y hy
  have u : y ∈ residueSet (g i) := by
    rw [residueSet,mem_compl,mem_insert]
    rintro (rfl|h)
    · rw [cl,orbit_unity,card_singleton,Nat.cast_one] at hy
      norm_num at hy
    rw [cl,orbit_eq h,(e.exceptional i).length,f] at hy
    norm_num at hy
  exact (hi y u).trans_lt (by linarith)

end Spot

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ}

namespace Spot

variable (e : Spot l T q j g t b)
include e

lemma count_obstruction [l.IsCountablyGenerated] (a : j=1) (r : Rule) :
    ∃ x : ℝ, 0 < x ∧ ∀ᶠ i in l, x ≤ countTV ((T i).D r) (T i).lam := by
  have h := (e.limiting_intensity (by omega)).neg.rexp
  rw [a,Nat.cast_one,one_mul,neg_add,exp_add] at h
  have t' := e.at_one a r
  have d := h.sub t'
  have q := Phi_lt_one t
  have u : 0 < exp (-b)*exp (-(1-Phi t))-Phi t*exp (-b) := by
    have y := add_one_lt_exp (show -(1-Phi t) ≠ 0 by linarith)
    nlinarith [exp_pos (-b)]
  refine ⟨_,half_pos u,?_⟩
  filter_upwards [d.eventually (le_mem_nhds (half_lt_self u)),e.nonneg] with i hi he
  apply hi.trans
  have k := (abs_le.mp (void_poisson ((T i).D r) he)).1
  linarith

lemma single_count_gap [l.IsCountablyGenerated] (a : j=1) (r : Rule) :
    Tendsto (fun i => exp (-(T i).lam) - survive ((T i).D r)) l
      (𝓝 (exp (-b)*(exp (-(1-Phi t))-Phi t))) := by
  have h := (e.limiting_intensity (by omega)).neg.rexp
  rw [a,Nat.cast_one,one_mul,neg_add,exp_add] at h
  simpa only [mul_sub,mul_comm (Phi t)] using h.sub (e.at_one a r)

lemma exact_distance [l.IsCountablyGenerated] (f : j=2) (v : t=0) (r : Rule) :
    Tendsto (fun i => TV ((T i).D r) (T i).B) l (𝓝 (arcsin (2/3)/π)) := by
  have k := e.independent_gap f r
  rw [v,critical_quadrant.1,Phi_zero] at k
  convert k using 2
  ring

end Spot

end

end Bases
