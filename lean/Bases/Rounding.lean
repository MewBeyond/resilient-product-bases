import Bases.Centers
import Bases.Regimes

/-!
# Real targets and integer sample sizes

A nominal target for the scale determines a real bias or an integer sample
size. For the latter, all reference laws use the realized ratio of size to order.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

def Play.run (t : Play) (s : Scheme) (x : ℝ) (m h : ℕ) : Play where
  G := t.G
  p := if s = .coin then pick t.G x else m/t.n
  h := h
  s := s
  m := m

def Play.auto (t : Play) (s : Scheme) (x : ℝ) (h : ℕ) :=
  t.run s x ⌊√(t.n*x)⌋₊ h

variable (t : Play) (s : Scheme) {x : ℝ} {m h : ℕ}

lemma Play.order_run : (t.run s x m h).n = t.n := rfl
lemma Play.prob_run :
    0 ≤ (t.run s x m h).p ∧
    (s = .coin ∨ (m:ℝ) = t.n * (t.run s x m h).p) := by
  simp only [run]
  by_cases e : s = .coin
  · rw [if_pos e]
    refine ⟨?_, Or.inl e⟩
    exact pick_nn ..
  · rw [if_neg e]
    refine ⟨?_, Or.inr (mul_div_cancel₀ _ t.n_pos.ne').symm⟩
    exact div_nonneg (Nat.cast_nonneg _) t.n_pos.le

lemma Play.rounding (hx : 0 ≤ x) (he : |(m:ℝ)-√(t.n*x)| ≤ 1) :
    |(t.run s x m h).x-x| ≤ 2*pick t.G x + 1/t.n := by
  have hn := t.n_pos
  have hp := pick_nn t.G x
  by_cases e : s = .coin
  · simp only [run,Play.x,if_pos e,pick_exact _ hx,sub_self,abs_zero]
    positivity
  have iden : (t.run s x m h).x = m^2/t.n := by
    simp only [run,Play.x,if_neg e]
    change t.n*((m:ℝ)/t.n)^2 = _
    field_simp
  have sq : t.n*pick t.G x = √(t.n*x) := by
    rw [pick,show orderR t.G = t.n by rfl,sqrt_div hx,sqrt_mul hn.le]
    have := sqrt_pos.mpr hn
    field_simp
    rw [sq_sqrt hn.le];ring
  have lo : |(m:ℝ)^2-t.n*x| ≤ 2*√(t.n*x)+1 := by
    rw [show (m:ℝ)^2-t.n*x = ((m:ℝ)-√(t.n*x))*((m:ℝ)+√(t.n*x)) by
      nlinarith [sq_sqrt (mul_nonneg hn.le hx)],abs_mul,
      abs_of_nonneg (show 0 ≤ (m:ℝ)+√(t.n*x) by positivity)]
    exact (mul_le_of_le_one_left (by positivity) he).trans (by linarith [(abs_le.mp he).2])
  rw [iden,div_sub' hn.ne',abs_div,abs_of_pos hn,div_le_iff₀ hn]
  rw [← sq] at lo
  field_simp
  linarith

lemma floor_dist {z : ℝ} (h : 0 ≤ z) : |(⌊z⌋₊:ℝ)-z| ≤ 1 :=
  abs_le.mpr (by constructor <;> linarith [Nat.floor_le h,Nat.lt_floor_add_one z])

lemma ceil_dist {z : ℝ} (h : 0 ≤ z) : |(⌈z⌉₊:ℝ)-z| ≤ 1 :=
  abs_le.mpr (by constructor <;> linarith [Nat.le_ceil z,Nat.ceil_lt_add_one h])

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {x : ι → ℝ} {m h : ι → ℕ} {s : Scheme}

structure Setup (l : Filter ι) (T : ι → Play) (x : ι → ℝ) (h : ι → ℕ) : Prop where
  large : Tendsto (fun i => (T i).n) l atTop
  bounds : ∃ c C A : ℝ, 0 < c ∧ c < C ∧ 0 < A ∧
    ∀ᶠ i in l, c*(T i).L ≤ x i ∧ x i ≤ C*(T i).L ∧ 1 ≤ h i ∧ (h i:ℝ) ≤ A*(T i).L

def NearSize (l : Filter ι) (T : ι → Play) (x : ι → ℝ) (m : ι → ℕ) :=
  ∀ᶠ i in l, |(m i:ℝ)-√((T i).n*x i)| ≤ 1

lemma setup_ratio {a : ℝ} (large : Tendsto (fun i => (T i).n) l atTop)
    (ha : 0 < a) (hx : Tendsto (fun i => x i/(T i).L) l (𝓝 a))
    (hh : Limited l (fun i => (h i:ℝ)/(T i).L)) (hn : ∀ᶠ i in l, 1 ≤ h i) :
    Setup l T x h := by
  obtain ⟨A,hA,t⟩ := hh
  refine ⟨large,a/2,a+1,A,by positivity,by linarith,hA,?_⟩
  filter_upwards [eventually_pos (tendsto_log_atTop.comp large),
    hx.eventually (le_mem_nhds (show a/2 < a by linarith)),
    hx.eventually (ge_mem_nhds (show a < a+1 by linarith)),t,hn] with i hi h1 h2 h3 h4
  have hp : 0 < (T i).L := hi
  exact ⟨(le_div_iff₀ hp).mp h1,(div_le_iff₀ hp).mp h2,h4,
    (div_le_iff₀ hp).mp ((le_abs_self _).trans h3)⟩

namespace Setup
variable (e : Setup l T x h)
include e

lemma logs : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp e.large

lemma scale_null : Null l (fun i => x i/(T i).n) := by
  obtain ⟨c,C,_,hc,_,_,ht⟩ := e.bounds
  apply nbound (nconst C (log_power_div e.large 1))
  filter_upwards [ht] with i hi
  rw [pow_one,← mul_div_assoc]
  exact ⟨div_nonneg ((mul_nonneg hc.le (T i).L_nn).trans hi.1) (T i).n_pos.le,
    div_le_div_of_nonneg_right hi.2.1 (T i).n_pos.le⟩

lemma error (s : Scheme) (a : NearSize l T x m) :
    Null l (fun i => ((T i).run s (x i) (m i) (h i)).x-x i) := by
  obtain ⟨c,_,_,hc,_,_,ht⟩ := e.bounds
  have t := e.scale_null.sqrt
  rw [sqrt_zero] at t
  refine squeeze_abs ?_ (nadd (nconst 2 t) (tendsto_const_nhds.div_atTop
    (a := (1:ℝ)) e.large))
  filter_upwards [a,ht] with i hi v
  exact Play.rounding _ _ ((mul_nonneg hc.le (T i).L_nn).trans v.1) hi

end Setup

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {x : ι → ℝ} {m h : ι → ℕ}

lemma Play.fits_run (t : Play) (s : Scheme) {x c C A : ℝ} {h m : ℕ}
    (he : 0 < (t.run s x m h).x) (hn : (t.run s x m h).x < t.n)
    (lo : c*t.L ≤ (t.run s x m h).x) (hi : (t.run s x m h).x ≤ C*t.L)
    (hh : 1 ≤ h) (ha : (h:ℝ) ≤ A*t.L) : (t.run s x m h).Fits c C A := by
  let z := (t.run s x m h).p
  obtain ⟨hp,e⟩ := t.prob_run s (x := x) (m := m) (h := h)
  change 0 < t.n*z^2 at he
  change t.n*z^2 < t.n at hn
  have u := t.n_pos
  have v : 0 < z := hp.lt_of_ne (fun f => by rw [show z = 0 from f.symm] at he; simp at he)
  have a : z < 1 := by
    by_contra! t'
    exact hn.not_ge (le_mul_of_one_le_right u.le (by nlinarith))
  refine ⟨?_,v,a,lo,hi,hh,ha⟩
  rcases e with r|r
  · exact Or.inl r
  refine Or.inr ⟨?_,r⟩
  have m1 : (m:ℝ) ≤ orderR t.G := r.trans_le (mul_le_of_le_one_right u.le a.le)
  unfold orderR at m1
  exact_mod_cast m1

lemma Setup.regime (e : Setup l T x h) (s : Scheme) (a : NearSize l T x m) :
    Regime l (fun i => (T i).run s (x i) (m i) (h i)) := by
  obtain ⟨c,C,A,hc,hC,hA,ht⟩ := e.bounds
  refine ⟨e.large,c/2,C+1,A,by positivity,by linarith,hA,?_⟩
  let u := fun i => ((T i).run s (x i) (m i) (h i)).x
  have v : Null l (fun i => (u i-x i)/(T i).L) := (e.error s a).div_atTop e.logs
  have b : Null l (fun i => u i/(T i).n) := by
    simpa only [sub_div,sub_add_cancel] using nadd ((e.error s a).div_atTop e.large) e.scale_null
  filter_upwards [ht,eventually_pos e.logs,v.eventually (le_mem_nhds (show -c/2 < 0 by linarith)),
    v.eventually (ge_mem_nhds zero_lt_one), b.eventually (gt_mem_nhds zero_lt_one)] with i t hi vl vh vs
  have v1 := (le_div_iff₀ hi).mp vl
  have v2 := (div_le_iff₀ hi).mp vh
  exact Play.fits_run (T i) s (by change 0 < u i; nlinarith [t.1])
    ((div_lt_one (T i).n_pos).mp vs) (by change _ ≤ u i; linarith [t.1])
    (by change u i ≤ _; linarith [t.2.1]) t.2.2.1 t.2.2.2

lemma Setup.auto (e : Setup l T x h) (s : Scheme) :
    Regime l (fun i => (T i).auto s (x i) (h i)) ∧
      Null l (fun i => ((T i).auto s (x i) (h i)).x - x i) :=
  ⟨e.regime s (.of_forall fun _ => floor_dist (sqrt_nonneg _)),
    e.error s (.of_forall fun _ => floor_dist (sqrt_nonneg _))⟩

end

end Bases
