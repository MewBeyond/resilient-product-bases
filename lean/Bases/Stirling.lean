import Mathlib.Analysis.SpecialFunctions.Stirling
import Bases.Differences
import Bases.Scales

/-!
# Stirling estimates for point masses

Keep the prefactor in the point mass. Two inequalities for a truncated second
moment give a sharp tail-to-mass ratio even when the level moves.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def dev (t x : ℝ) := x-t-t*log (x/t)

lemma stirling_mass (hx : 0 < x) (hi : 0 < i) :
    mass x i = exp (-dev i x) / (√(2*i) * Stirling.stirlingSeq i) := by
  have u : (0:ℝ) < i := by exact_mod_cast hi
  have t : exp (-dev i x) = exp (-x) * exp 1^i * (x/i)^i := by
    unfold dev
    rw [show -(x-i-i*log (x/i)) = -x+i*1+i*log (x/i) by ring,exp_add,exp_add,
      exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  rw [t,Stirling.stirlingSeq,mass,div_pow,div_pow]
  have v : (0:ℝ) < √(2*i) := by positivity
  field_simp

lemma dev_log_bound (h : |x| < 1) :
    |x^2/2 - (x - log (1+x))| ≤ |x|^3/(1-|x|) := by
  have t := abs_log_sub_add_sum_range_le (x := -x) (by simpa) 2
  norm_num [Finset.sum_range_succ] at t
  convert t using 2
  ring

lemma dev_remainder (ha : 0 < a) (t : |(x-a)/a| < 1) :
    |((x-a)/√a)^2 / 2 - dev a x| ≤
      ((x-a)/√a)^2 * |(x-a)/a| / (1-|(x-a)/a|) := by
  have e : 1+(x-a)/a=x/a := by field_simp;ring
  have u : ((x-a)/√a)^2 = a*((x-a)/a)^2 := by rw [div_pow,sq_sqrt ha.le];field_simp
  have z : a*(x-a)/a=x-a := by field_simp
  have d := mul_le_mul_of_nonneg_left (dev_log_bound t) ha.le
  rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha] at d
  rw [mul_sub,← mul_div_assoc,← u,e,mul_sub a,← mul_div_assoc,z,← mul_div_assoc,
    pow_succ _ 2,← mul_assoc,sq_abs,← u] at d
  exact d

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma tail_sandwich (hx : 0 ≤ x) (h : ℕ) :
    (x-h)*psi h x ≤ (h:ℝ)*mass x h ∧
      (h:ℝ)*(x-h)*mass x h ≤ ((x-h)^2+x)*psi h x := by
  constructor
  · have t := tail_count_bound hx h
    rw [psi_step] at t
    linarith
  have v : 0 ≤ ∑ i ∈ range (h+1), mass x i*((i:ℝ)-(h:ℝ))^2 :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nn hx _) (sq_nonneg _)
  rw [psi_variance,psi_step] at v
  linarith

lemma mass_psi (h : ℕ) (hx : 0 < x) : (h:ℝ)*mass x h ≤ x*psi h x := by
  have t := mul_nonneg hx.le (psi_nn hx.le (h-1))
  rw [last_shift] at t
  linarith

lemma point_ratio (hh : 0 < h) (hx : (h:ℝ) < x) :
    x/h-1 ≤ mass x h / psi h x ∧
    mass x h/psi h x ≤ x/h-1 + (x/h)/(x-h) := by
  have a : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have p := psi_pos (a.trans hx).le hh
  have e := sub_pos.mpr hx
  obtain ⟨u,v⟩ := tail_sandwich (a.trans hx).le h
  constructor
  · rw [le_div_iff₀ p]
    field_simp
    linarith
  rw [div_le_iff₀ p]
  field_simp
  linarith

lemma tail_power (hh : 0 < h) (hx : (h:ℝ) < x) :
    psi h x ≤ x/(x-h)^2 := by
  have a := (Nat.cast_pos (α := ℝ)).mpr hh
  have p := a.trans hx
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr hx) 2),psi,sum_mul]
  refine le_trans (b := ∑ i ∈ range h, mass x i*((i:ℝ)-x)^2) ?_ ?_
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (mass_nn p.le _)
    have : (i:ℝ) ≤ h := by exact_mod_cast (mem_range.mp hi).le
    nlinarith
  simpa using psi_square_bound p.le h x

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def cost (a : ℝ) := a-1-log a
def tiltSlope (a : ℝ) := 1-1/a
def barrier (a : ℝ) := (cost a)⁻¹

lemma cost_pos (ha : 1 < a) : 0 < cost a :=
  sub_pos.mpr (log_lt_sub_one_of_pos (zero_lt_one.trans ha) ha.ne')

lemma tiltSlope_pos (ha : 1 < a) : 0 < tiltSlope a :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans ha)).mpr ha)

lemma barrier_pos (ha : 1 < a) : 0 < barrier a := inv_pos.mpr (cost_pos ha)

lemma cost_split (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    dev y x = y*cost a+tiltSlope a*(x-a*y)+dev y (x/a) := by
  unfold dev cost tiltSlope
  rw [log_div hx.ne' hy.ne',log_div (div_pos hx ha).ne' hy.ne',log_div hx.ne' ha.ne']
  field_simp;ring

lemma cost_scale (hy : 0 < y) : dev y (a*y) = y*cost a := by
  rw [dev,cost,mul_div_cancel_right₀ _ hy.ne'];ring

lemma cost_lower (hh : 0 < h) (ha : 0 < a) :
    -((h:ℝ)*cost a) - (log a + log (h:ℝ)/2 + 1) ≤ log (psi h (a*h)) := by
  have i : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have t := mass_psi h (mul_pos ha i)
  have z : mass (a*h) h ≤ a*psi h (a*h) := by
    exact le_of_mul_le_mul_left (by linarith : (h:ℝ)*mass (a*h) h ≤ h*(a*psi h (a*h))) i
  have s : Stirling.stirlingSeq h ≤ Stirling.stirlingSeq 1 := by
    cases h with
    | zero => contradiction
    | succ n => exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  have b : mass (a*h) h ≥ exp (-((h:ℝ)*cost a))/(√(h:ℝ)*exp 1) := by
    rw [stirling_mass (by positivity) hh,cost_scale i]
    have hv : 0 < Stirling.stirlingSeq h := lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hh.ne')
    apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have v := mul_le_mul_of_nonneg_left s (show 0 ≤ √2*√(h:ℝ) by positivity)
    rw [Stirling.stirlingSeq_one,mul_assoc _ _ (_ / _),mul_left_comm _ _ (_ / _),mul_div_cancel₀ _ (by positivity)] at v
    linarith
  have d := log_le_log (by positivity) (b.trans z)
  rw [log_div (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_sqrt i,log_exp,log_mul ha.ne' (psi_pos (mul_pos ha i).le hh).ne'] at d
  linarith

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {H : ι → ℕ} {L X : ι → ℝ}

def logK (a : ℝ) := log ((a-1)*√(2*π))
def logError (h : ℕ) (x : ℝ) := log (psi h x) + dev h x + log h/2

lemma psi_mass_limit (ha : 1 < a) (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (hx : Tendsto (fun i => X i/H i) l (𝓝 a)) :
    Tendsto (fun i => mass (X i) (H i)/psi (H i) (X i)) l (𝓝 (a-1)) := by
  have h := hx.sub_const 1
  have y : Tendsto (fun i => X i-H i) l atTop := by
    refine (hh.atTop_mul_pos (sub_pos.mpr ha) h).congr' ?_
    filter_upwards [eventually_pos hh] with i hi
    rw [mul_sub,mul_div_cancel₀ _ hi.ne',mul_one]
  have t := h.add (hx.div_atTop y)
  rw [add_zero] at t
  have b := (eventually_pos hh).and (eventually_pos y)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h t
    (b.mono fun _ hi => (point_ratio (Nat.cast_pos.mp hi.1) (sub_pos.mp hi.2)).1)
    (b.mono fun _ hi => (point_ratio (Nat.cast_pos.mp hi.1) (sub_pos.mp hi.2)).2)

lemma logError_formula (hx : 0 < x) (hh : 0 < h) :
    logError h x = -log (mass x h/psi h x * (√2*Stirling.stirlingSeq h)) := by
  have a : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have b : 0 < Stirling.stirlingSeq h :=
    lt_of_lt_of_le (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hh.ne')
  rw [logError,log_mul (div_pos (mass_pos hx _) (psi_pos hx.le hh)).ne' (by positivity),
    log_div (mass_pos hx _).ne' (psi_pos hx.le hh).ne',stirling_mass hx hh,
    log_div (by positivity) (by positivity),log_exp,
    log_mul (by positivity) b.ne',log_mul (by positivity) b.ne',log_sqrt (by positivity),
    log_sqrt (by positivity),log_mul (by positivity) a.ne']
  ring

lemma precise_tail (ha : 1 < a) (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (hx : Tendsto (fun i => X i/H i) l (𝓝 a)) :
    Tendsto (fun i => logError (H i) (X i)) l (𝓝 (-logK a)) := by
  have h := psi_mass_limit ha hh hx
  have t := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_natCast_atTop_iff.mp hh)
  have a1 := sub_pos.mpr ha
  have u := ((h.mul (t.const_mul (√2))).log (by positivity)).neg
  rw [← sqrt_mul zero_le_two] at u
  refine u.congr' ?_
  filter_upwards [eventually_pos hh,
    eventually_pos (ratio_grows hh hx (zero_lt_one.trans ha))] with i hi he
  exact (logError_formula he (Nat.cast_pos.mp hi)).symm

end

end Bases
