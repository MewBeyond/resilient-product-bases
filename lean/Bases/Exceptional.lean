import Bases.Flank
import Bases.Isolation

/-!
# Survival and mean of an isolated class

Isolate the designated class. The identity outside it is accounted for
separately. This distinguishes an exceptional label from a pair.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

structure Spot (l : Filter ι) (T : ι → Play) (q : ι → ℝ) (j : ℕ)
    (g : ∀ i, (T i).G) (t b : ℝ) : Prop extends Phase l T (stretch j) t b where
  field : Tendsto q l atTop
  exceptional : ∀ i, Isolated (q i) j (g i)

namespace Spot

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ} (e : Spot l T q j g t b)
include e

lemma field_log : Null l (fun i => (T i).L/q i) := by
  have v := nadd ((tendsto_const_nhds (x := log 3)).div_atTop e.field)
    (nconst 4 (log_power_div e.field 1))
  apply nbound v
  filter_upwards [eventually_pos e.field] with i hi
  refine ⟨div_nonneg (T i).L_nn hi.le,?_⟩
  have r := log_le_log (T i).n_pos (e.exceptional i).size
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at r
  rw [pow_one,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right r hi.le

lemma field_scale : Null l (fun i => (T i).x/q i) := by
  obtain ⟨_,C,_,_,_,_,h⟩ := e.conditions
  apply nbound (nconst C e.field_log)
  filter_upwards [eventually_pos e.field,h] with i hi he
  rw [← mul_div_assoc]
  exact ⟨div_nonneg (T i).x_nn hi.le,div_le_div_of_nonneg_right he.2.2.2.2.1 hi.le⟩

lemma identity_cost : Null l (fun i => exp ((T i).h-q i/2)) := by
  obtain ⟨_,_,A,_,_,_,h⟩ := e.conditions
  apply nbound (tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (e.field.atTop_div_const (by norm_num : (0:ℝ)<4))))
  filter_upwards [h,eventually_pos e.field,
    (nconst A e.field_log).eventually (ge_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with i t hi he
  rw [← mul_div_assoc,div_le_iff₀ hi] at he
  dsimp only [Function.comp_def]
  exact ⟨(exp_pos _).le,exp_le_exp.mpr (by linarith [t.2.2.2.2.2.2])⟩

end Spot

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ}

namespace Spot

variable (e : Spot l T q j g t b)
include e

lemma ordinary_total :
    Tendsto (fun i => ∑ y ∈ residueSet (g i), failure (T i).h (T i).p y) l (𝓝 b) := by
  have r := (((tendsto_const_nhds (x := ((j:ℝ)+1))).div_atTop e.large).const_sub 1).sub e.prob_null
  have u := r.mul e.mass
  have v := (nconst 3 e.field_scale).rexp.mul e.mass
  rw [sub_zero,sub_zero,one_mul] at u
  rw [exp_zero,one_mul] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' u v
    (e.prob.mono fun i hp => (e.exceptional i).bulk_lower hp _)
    (e.prob.mono fun i hp => (e.exceptional i).bulk_upper hp _)

lemma bounded : BoundedMean l T :=
  (limited_lim (e.ordinary_total.add_const ((j:ℝ)+1))).down
    (e.prob.mono fun i hp => ⟨intensity_nn _ _ hp.1,(e.exceptional i).mean_upper hp _⟩)

lemma ordinary_light : LightOn l T (fun i => residueSet (g i)) := by
  have w : Null l (fun i => psi (T i).h (T i).x) :=
    (e.mass.div_atTop e.large).congr fun i => mul_div_cancel_left₀ _ (T i).n_pos.ne'
  have h := (limited_lim (nconst 3 e.field_scale).rexp).mul_null w
  intro ε he
  filter_upwards [e.prob,h.eventually (ge_mem_nhds he)] with i hp hi
  exact fun y t => ((e.exceptional i).failure_bound hp _ t).trans hi

lemma ordinary_void :
    Tendsto (fun i => clear (T i).Q (residueSet (g i))) l (𝓝 (exp (-b))) :=
  via_diff (e.window_limit e.bounded e.ordinary_light) e.ordinary_total.neg.rexp

lemma resolve {f : ℝ} (h : Tendsto (fun i => clear (T i).Q (orbit (g i))) l (𝓝 f))
    (r : Rule) :
    Tendsto (fun i => survive ((T i).D r)) l (𝓝 (f*exp (-b))) := by
  have v := e.survival r
  simp_rw [← Play.surv_Q] at v
  apply via_diff v
  refine via_diff (squeeze_abs ?_ e.identity_cost) (h.mul e.ordinary_void)
  filter_upwards [e.prob,e.scale_grow.eventually (eventually_ge_atTop 1)] with i hp hx
  exact (e.exceptional i).orbit_error hp hx _

end Spot

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ}

namespace Spot

variable (e : Spot l T q j g t b)
include e

lemma mean_form (i : ι) :
    mu (T i).p (g i) = (T i).x / stretch j + ((T i).p-(T i).p^2/2) := by
  rw [mu,(e.exceptional i).root,one_mul,stretch,div_inv_eq_mul,mul_comm _ (1-1/_),
    rate,(e.exceptional i).card_cl]
  rfl

lemma mean_edge (hj : 1 ≤ j) :
    Tendsto (fun i => (mu (T i).p (g i)-(T i).h)/√((T i).h:ℝ)) l (𝓝 t) := by
  have u := divide_flank (zero_lt_one.trans (stretch_gt hj)) e.edge
  have v := e.prob_null.sub ((e.prob_null.pow 2).div_const 2)
  norm_num at v
  have r := u.add (small_noise e.grows v)
  rw [add_zero] at r
  exact r.congr fun _ => by rw [e.mean_form]; ring

lemma critical_fail [l.IsCountablyGenerated] (hj : 1 ≤ j) :
    Tendsto (fun i => failure (T i).h (T i).p (g i)) l (𝓝 (1-Phi t)) :=
  normal_fail e.grows (e.mean_edge hj)

lemma class_one [l.IsCountablyGenerated] (f : j = 1) :
    Tendsto (fun i => clear (T i).Q (orbit (g i))) l (𝓝 (Phi t)) := by
  apply (normal_pass e.grows (e.mean_edge (le_of_eq f.symm))).congr'
  filter_upwards [e.prob] with i hp
  have a := (e.exceptional i).length.trans f
  obtain ⟨x,hx⟩ := card_eq_one.mp a
  have b := self_orbit (g i)
  rw [hx,mem_singleton] at b
  subst x
  rw [hx,Play.Q,clear_one hp.1,failure]

lemma common_scale (f : j = 2) :
    Tendsto (fun i => common (T i).p (g i)/((T i).h:ℝ)) l (𝓝 (2/3)) := by
  have u := (normalized_ratio e.grows e.edge).div_const 2
  rw [f,stretch_two,show (4:ℝ)/3/2=2/3 by norm_num] at u
  apply u.congr
  intro i
  have r := cl_cent (g i)
  rw [(e.exceptional i).card_cl,f,Nat.cast_ofNat] at r
  rw [Play.x,scale,common,← r]
  ring

end Spot

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ}

namespace Spot

variable (e : Spot l T q j g t b)
include e

lemma orbit_pair (f : j=2) (i : ι) :
    ∃ y ∈ peers (g i), orbit (g i) = {g i,y} := by
  have t := self_orbit (g i)
  have h : (peers (g i)).card = 1 := by
    rw [peers,card_erase_of_mem t,(e.exceptional i).length,f]
  obtain ⟨y,hy⟩ := card_eq_one.mp h
  refine ⟨y,hy.symm ▸ mem_singleton_self _,?_⟩
  rw [← hy,peers,insert_erase t]

lemma class_two [l.IsCountablyGenerated] (f : j = 2) :
    Tendsto (fun i => clear (T i).Q (orbit (g i))) l (𝓝 (Phi2 t)) := by
  have r := pair_limit e.grows (e.mean_edge (by omega)) (e.common_scale f)
  refine r.congr' ?_
  filter_upwards [e.prob] with i hp
  obtain ⟨y,hy,k⟩ := e.orbit_pair f i
  rw [k,Play.Q,clear_two hp.1 hy]

lemma at_one [l.IsCountablyGenerated] (f : j = 1) (r : Rule) :
    Tendsto (fun i => survive ((T i).D r)) l (𝓝 (Phi t*exp (-b))) :=
  e.resolve (e.class_one f) r

lemma at_two [l.IsCountablyGenerated] (f : j = 2) (r : Rule) :
    Tendsto (fun i => survive ((T i).D r)) l (𝓝 (Phi2 t*exp (-b))) :=
  e.resolve (e.class_two f) r

end Spot

end

end Bases
