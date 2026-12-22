import Bases.Bulk
import Bases.Rounding

/-!
# The critical and upper windows

The critical scaling retains both a Poisson bulk and a normal fluctuation.
Above the critical slope the bulk disappears.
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

variable {H : ι → ℕ} {L X : ι → ℝ}

def Critical (l : Filter ι) (L : ι → ℝ) (H : ι → ℕ) (a β : ℝ) :=
  Tendsto (fun i => ((H i:ℝ)-barrier a*L i)/√(L i)) l (𝓝 β)

def normalShift (a β : ℝ) :=
  -(cost a * β)/(a*tiltSlope a*√(barrier a))

variable {β : ℝ}

lemma critical_ratio (h : Critical l L H a β) (t : Tendsto L l atTop) :
    Tendsto (fun i => (H i:ℝ)/L i) l (𝓝 (barrier a)) :=
  normalized_ratio t h

lemma critical_cost (ha : 1 < a) (h : Critical l L H a β) (t : Tendsto L l atTop) :
    Tendsto (fun i => residual a (L i) (H i)) l
      (𝓝 (-(cost a*β)/√(barrier a))) := by
  have k := (critical_ratio h t).sqrt
  have p := cost_pos ha
  have b := sqrt_pos.mpr (barrier_pos ha)
  unfold Critical at h
  apply (((h.const_mul (cost a)).neg).div k b.ne').congr'
  filter_upwards [eventually_pos t] with i hi
  have v : (0:ℝ) ≤ H i := Nat.cast_nonneg _
  rw [Pi.div_apply,residual,sqrt_div v,← mul_div_assoc,← neg_div,div_div_div_cancel_right₀
    (sqrt_pos.mpr hi).ne',barrier]
  field_simp
  ring

lemma critical_trial (ha : 1 < a) (h : Critical l L H a β) (t : Tendsto L l atTop)
    (v : Tendsto (fun i => X i-bulkRoot (L i) (H i)) l (𝓝 (y/tiltSlope a))) :
    Tendsto (fun i => bulk (L i) (H i) (X i)) l (𝓝 (exp (-y))) ∧
    Tendsto (fun i => (X i-a*H i)/√(H i:ℝ)) l (𝓝 (a*normalShift a β)) := by
  have g := ratio_grows t (critical_ratio h t) (barrier_pos ha)
  have e := bulk_window ha g ((eventually_pos t).mono fun _ hi => hi.le) (critical_cost ha h t) v
  have k := zero_lt_one.trans ha
  have u : (-(cost a*β)/√(barrier a))/tiltSlope a = a*normalShift a β := by
    rw [normalShift]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  rw [u] at e
  exact e

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

structure Phase (l : Filter ι) (T : ι → Play) (a t b : ℝ) : Prop extends Regime l T where
  grows : Tendsto (fun i => ((T i).h:ℝ)) l atTop
  edge : Tendsto (fun i => ((T i).x-a*(T i).h)/√((T i).h:ℝ)) l (𝓝 (a*t))
  bulkMean : Tendsto (fun i => bulk (T i).L (T i).h (T i).x) l (𝓝 b)

variable {a t b A : ℝ} {H : ι → ℕ} {X : ι → ℝ}

def experiments (T : ι → Play) (H : ι → ℕ) (X : ι → ℝ) (s : Scheme) :=
  fun i => (T i).auto s (X i) (H i)

lemma to_setup (ha : 1 < a) (hA : 0 < A) (large : Tendsto (fun i => (T i).n) l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(T i).L) l (𝓝 A))
    (v : Tendsto (fun i => (X i-a*H i)/√(H i:ℝ)) l (𝓝 b)) : Setup l T X H := by
  have y := zero_lt_one.trans ha
  have g := ratio_grows (tendsto_log_atTop.comp large) h hA
  refine setup_ratio large (mul_pos y hA) ?_ (limited_lim h)
    ((eventually_pos g).mono fun i hi => (Nat.cast_pos.mp hi : 0 < H i))
  refine ((normalized_ratio g v).mul h).congr' ?_
  filter_upwards [eventually_pos g] with i hi
  rw [← mul_div_assoc,div_mul_cancel₀ _ hi.ne']

def criticalX (L : ℝ) (h : ℕ) (a z : ℝ) := bulkRoot L h+z/tiltSlope a
def superX (h : ℕ) (a t : ℝ) := a*(h+t*√(h:ℝ))

lemma phase_critical {β : ℝ} (ha : 1 < a) (large : Tendsto (fun i => (T i).n) l atTop)
    (h : Critical l (fun i => (T i).L) H a β) (s : Scheme) (z : ℝ) :
    Phase l (experiments T H (fun i => criticalX (T i).L (H i) a z) s) a
      (normalShift a β) (exp (-z)) := by
  have g : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  have u := critical_ratio h g
  have p := barrier_pos ha
  let x := fun i => criticalX (T i).L (H i) a z
  have v : Tendsto (fun i => x i-bulkRoot (T i).L (H i)) l (𝓝 (z/tiltSlope a)) := by
    simpa only [x,criticalX,add_sub_cancel_left] using
      (tendsto_const_nhds (x := z/tiltSlope a) (f := l))
  obtain ⟨r,d⟩ := (to_setup ha p large u (critical_trial ha h g v).2).auto s
  have c := d.add v
  simp only [sub_add_sub_cancel,zero_add] at c
  have k := critical_trial ha h g c
  exact ⟨r,ratio_grows g u p,k.2,k.1⟩

lemma phase_super (ha : 1 < a) (hA : barrier a < A)
    (large : Tendsto (fun i => (T i).n) l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(T i).L) l (𝓝 A)) (s : Scheme) (t : ℝ) :
    Phase l (experiments T H (fun i => superX (H i) a t) s) a t 0 := by
  have k := (barrier_pos ha).trans hA
  have g : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
  have u := ratio_grows g h k
  have v : Tendsto (fun i => (superX (H i) a t-a*H i)/√(H i:ℝ)) l (𝓝 (a*t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_pos u] with i hi
    have := sqrt_pos.mpr hi
    rw [superX]
    field_simp;ring
  obtain ⟨r,d⟩ := (to_setup ha k large h v).auto s
  have b := offset_shift u v d
  refine ⟨r,u,b,bulk_super ha u (z := A⁻¹) ?_ ?_ (normalized_ratio u b)⟩
  · simpa only [inv_div] using h.inv₀ k.ne'
  · have t := (inv_lt_inv₀ k (barrier_pos ha)).mpr hA
    simpa only [barrier,inv_inv] using t

lemma Phase.mass {T : ι → Play} (e : Phase l T a t b) :
    Tendsto (fun i => (T i).n * psi (T i).h (T i).x) l (𝓝 b) := by
  simpa only [bulk,Play.L_exp] using e.bulkMean

lemma Phase.square_scale {T : ι → Play} (e : Phase l T a t b) (ha : 1 < a) :
    Tendsto (fun i => (T i).x/a/((T i).h:ℝ)) l (𝓝 1) := by
  have u := (normalized_ratio e.grows e.edge).div_const a
  rw [div_self (zero_lt_one.trans ha).ne'] at u
  exact u.congr fun _ => div_right_comm ..

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {H : ι → ℕ} {L X : ι → ℝ}

def canonicalH (a β L : ℝ) := ⌊barrier a*L + β*√L⌋₊
def fixedH (A L : ℝ) := ⌊A*L⌋₊

lemma integer_critical (ha : 1 < a) (t : Tendsto L l atTop) (β : ℝ) :
    Critical l L (fun i => canonicalH a β (L i)) a β := by
  have p := barrier_pos ha
  have g := ((to_sqrt t).const_mul_atTop p).atTop_add (tendsto_const_nhds (x := β))
  have v : Null l (fun i => 1/√(L i)) := tendsto_const_nhds.div_atTop (to_sqrt t)
  apply via_diff _ (tendsto_const_nhds (x := β))
  apply squeeze_abs _ v
  filter_upwards [eventually_pos t,eventually_pos g] with i hi he
  have r := sqrt_pos.mpr hi
  have h := mul_pos he r
  rw [add_mul,mul_assoc,← sq,sq_sqrt hi.le] at h
  rw [canonicalH,div_sub' r.ne',abs_div,abs_of_pos r]
  apply div_le_div_of_nonneg_right _ r.le
  convert floor_dist h.le using 2
  ring

lemma integer_super (t : Tendsto L l atTop) {A : ℝ} (ha : 0 < A) :
    Tendsto (fun i => (fixedH A (L i):ℝ)/L i) l (𝓝 A) := by
  apply via_diff _ (tendsto_const_nhds (x := A))
  apply squeeze_abs _ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop t)
  filter_upwards [eventually_pos t] with i hi
  rw [fixedH,div_sub' hi.ne',abs_div,abs_of_pos hi,mul_comm (L i) A]
  exact div_le_div_of_nonneg_right (floor_dist (mul_pos ha hi).le) hi.le

end

end Bases
