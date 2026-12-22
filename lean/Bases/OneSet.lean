import Bases.Expansion
import Bases.Light
import Bases.Rounding
import Bases.Semantics

/-!
# The one-set threshold and its window

At level one both scores give the same event. The proof includes the upper
and lower integer roundings in the original question on independent draws.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma on_curve (h : ∀ᶠ i in l, (T i).h = 1) :
    ∀ᶠ i in l, (T i).lam = curve (T i).G (T i).x ∧ (T i).x ≤ (T i).n := by
  filter_upwards [e.prob,h] with i hi he
  refine ⟨?_,mul_le_of_le_one_right (T i).n_pos.le (by nlinarith [hi.1,hi.2])⟩
  rw [Play.lam,he,curve,Play.x,reselect _ hi.1]

theorem below_unit (h : ∀ᶠ i in l, (T i).h = 1)
    (t : Tendsto (fun i => bCenter (T i).G-(T i).x) l atTop) (r : Rule) :
    Null l (fun i => survive ((T i).D r)) := by
  apply e.growth_survival _ r
  apply tendsto_atTop_mono' _ _ (tendsto_exp_atTop.comp
    (t.atTop_div_const (by norm_num : (0:ℝ)<2)))
  filter_upwards [e.on_curve h,eventually_pos t] with i hi he
  rw [hi.1]
  exact (curve_slope _).left (bc _) (T i).x_nn (sub_pos.mp he).le

theorem above_unit (h : ∀ᶠ i in l, (T i).h = 1)
    (t : Tendsto (fun i => (T i).x-bCenter (T i).G) l atTop) (r : Rule) :
    Tendsto (fun i => survive ((T i).D r)) l (𝓝 1) := by
  have v : Null l (fun i => (T i).lam) := by
    apply nbound (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (t.atTop_div_const (by norm_num : (0:ℝ)<2))))
    filter_upwards [e.on_curve h,eventually_pos t,e.prob] with i hi he hp
    refine ⟨intensity_nn _ _ hp.1,?_⟩
    dsimp only [Function.comp_def]
    rw [hi.1,← neg_div,neg_sub]
    exact (curve_slope _).right (bc _) hi.2 (sub_pos.mp he).le
  apply via_diff (unit_law e h r)
  simpa using Tendsto.rexp v.neg

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable (large : Tendsto (fun i => (T i).n) l atTop)
include large

variable {a : ℝ} {m : ι → ℕ}

lemma width_setup (ha : 0 < a) :
    Setup l T (fun i => a^2*yCenter (T i).G) (fun _ => 1) := by
  refine ⟨large,a^2,2*a^2,1,by positivity,by nlinarith,one_pos,?_⟩
  filter_upwards [(tendsto_log_atTop.comp large).eventually (eventually_ge_atTop 1)] with i hi
  obtain ⟨v,u⟩ := y_range (T i).G
  change (1:ℝ) ≤ (T i).L at hi
  refine ⟨mul_le_mul_of_nonneg_left v (sq_nonneg _),?_,le_rfl,by simpa⟩
  rw [mul_comm 2 (a^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left u (sq_nonneg _)

omit large in
lemma width_size (ha : 0 < a) (e : ∀ i, |(m i:ℝ)-a*threshold (T i).G| ≤ 1) :
    NearSize l T (fun i => a^2*yCenter (T i).G) m := by
  apply Filter.Eventually.of_forall
  intro i
  have k : (T i).n * (a^2*yCenter (T i).G) = a^2*(orderR (T i).G * yCenter (T i).G) :=
    mul_left_comm ..
  rw [k,sqrt_mul (sq_nonneg _),sqrt_sq ha.le]
  exact e i

lemma below_fraction (ha : 0 < a) (hb : a < 1)
    (e : ∀ i, |(m i:ℝ)-a*threshold (T i).G| ≤ 1) (s : Scheme) :
    Null l (fun i => survive (((T i).run s (a^2*yCenter (T i).G) (m i) 1).D .deletion)) := by
  have d := width_setup large ha
  have b := width_size (l := l) ha e
  apply (d.regime s b).below_unit (.of_forall fun _ => rfl)
  have r := nadd (gap_small large) ((d.error s b).div_atTop d.logs)
  apply tendsto_atTop_mono' _ _ (d.logs.const_mul_atTop (show 0 < (1-a^2)/2 by nlinarith))
  filter_upwards [eventually_pos d.logs,r.eventually (ge_mem_nhds (show 0 < (1-a^2)/2 by
    nlinarith))] with i hi ht
  rw [← add_div,div_le_iff₀ hi] at ht
  unfold gap at ht
  change _ ≤ bCenter (T i).G - _
  have hl : (T i).L ≤ yCenter (T i).G := (y_range _).1
  linarith [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 1-a^2 by nlinarith)]

lemma above_fraction (ha : 1 < a)
    (e : ∀ i, |(m i:ℝ)-a*threshold (T i).G| ≤ 1) (s : Scheme) :
    Tendsto (fun i => survive (((T i).run s (a^2*yCenter (T i).G) (m i) 1).D .deletion))
      l (𝓝 1) := by
  have pos := zero_lt_one.trans ha
  have d := width_setup large pos
  have b := width_size (l := l) pos e
  apply (d.regime s b).above_unit (.of_forall fun _ => rfl)
  have r := (d.error s b).div_atTop d.logs
  apply tendsto_atTop_mono' _ _ (d.logs.const_mul_atTop (show 0 < (a^2-1)/2 by nlinarith))
  filter_upwards [eventually_pos d.logs,r.eventually (le_mem_nhds (show (1-a^2)/2 < 0 by
    nlinarith))] with i hi ht
  rw [le_div_iff₀ hi] at ht
  change _ ≤ _ - bCenter (T i).G
  have hl : (T i).L ≤ yCenter (T i).G := (y_range _).1
  linarith [center_order (T i).G,mul_le_mul_of_nonneg_left hl (show 0 ≤ a^2-1 by nlinarith)]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable (large : Tendsto (fun i => (T i).n) l atTop)
include large

def allDraws (G : Type) [Group G] [Fintype G] (m : ℕ) :=
  iid G m (fun S => flag (full S))

omit large in
lemma allDraws_eq (t : Play) (m : ℕ) (x : ℝ) :
    survive ((t.run .repeatDraw x m 1).D .deletion) = allDraws t.G m := by
  change ((iid t.G m).map (defects .deletion 1)) (fun S => flag (S=∅)) = _
  simp only [Law.map_apply,one_exact,allDraws]

theorem one_set_question {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => allDraws (T i).G ⌈(1+ε)*threshold (T i).G⌉₊) l (𝓝 1) ∧
    Null l (fun i => allDraws (T i).G ⌊(1-ε)*threshold (T i).G⌋₊) := by
  constructor
  · exact (above_fraction large (a := 1+ε) (by linarith)
      (m := fun i => ⌈(1+ε)*threshold (T i).G⌉₊)
      (fun _ => ceil_dist (mul_nonneg (by positivity) (threshold_nn _))) .repeatDraw).congr
        fun _ => allDraws_eq ..
  rcases lt_or_ge ε 1 with h|h
  · exact (below_fraction large (sub_pos.mpr h) (by linarith)
      (m := fun i => ⌊(1-ε)*threshold (T i).G⌋₊)
      (fun _ => floor_dist (mul_nonneg (by linarith) (threshold_nn _))) .repeatDraw).congr
        fun _ => allDraws_eq ..
  apply tendsto_const_nhds.congr
  intro i
  have t : ¬ full (∅ : Finset (T i).G) := by
    intro u
    obtain ⟨_,v,_⟩ := u 1
    exact notMem_empty _ v
  rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (threshold_nn _))]
  change 0 = flag (full (∅ : Finset (T i).G))
  simp [flag,t]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def host (G : Type) [Group G] [Fintype G] : Play where
  G := G
  p := 0
  h := 1
  s := .coin
  m := 0

def coverAt (t : Play) (s : Scheme) (x : ℝ) := survive ((t.auto s x 1).D .deletion)

lemma cover_window {b z : ℝ} (large : Tendsto (fun i => (T i).n) l atTop) (s : Scheme)
    (law : ∀ x : ι → ℝ, (∀ᶠ i in l, 0 ≤ x i ∧ x i ≤ (T i).n) →
      Tendsto (fun i => x i-(T i).L) l (𝓝 z) →
      Tendsto (fun i => curve (T i).G (x i)) l (𝓝 b)) :
    Tendsto (fun i => coverAt (T i) s ((T i).L+z)) l (𝓝 (exp (-b))) := by
  let R := fun i => (T i).auto s ((T i).L+z) 1
  have g : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  have t : Setup l T (fun i => (T i).L+z) (fun _ => 1) := by
    apply setup_ratio large one_pos _ (limited_lim (tendsto_const_nhds.div_atTop g))
      (.of_forall fun _ => le_rfl)
    have h := ((tendsto_const_nhds (x := z)).div_atTop g).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_pos g] with i hi
    rw [add_div,div_self hi.ne']
  obtain ⟨a,d⟩ := t.auto s
  have he := a.on_curve (.of_forall fun _ => rfl)
  have u : Tendsto (fun i => (R i).x-(T i).L) l (𝓝 z) := by
    have h := d.add_const z
    rw [zero_add] at h
    exact h.congr fun _ => by rw [← sub_sub,sub_add_cancel]
  have r : Tendsto (fun i => (R i).lam) l (𝓝 b) :=
    (law _ (he.mono fun i h => ⟨(R i).x_nn,h.2⟩) u).congr' (he.mono fun _ h => h.1.symm)
  exact via_diff (unit_law a (.of_forall fun _ => rfl) .deletion) r.neg.rexp

end

end Bases
