import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Bases.Scales

/-!
# Errors smaller than all inverse powers

Rapid decay is relative to a specified scale. The differentiable change-of-variable
formula also records the coefficient of the next term.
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

variable {s : ι → ℝ}

def Rapid (l : Filter ι) (s u : ι → ℝ) := ∀ k : ℕ, Null l fun i => u i * s i^k

namespace Rapid

lemma null (h : Rapid l s u) : Null l u := by simpa using h 0
lemma small (h : Rapid l s u) : Limited l u := limited_lim h.null

lemma congr (h : Rapid l s u) (e : ∀ᶠ i in l, u i = v i) : Rapid l s v :=
  fun k => (h k).congr' (e.mono fun _ hi => by simp only [hi])

lemma add (a : Rapid l s u) (b : Rapid l s v) : Rapid l s (fun i => u i+v i) := by
  intro k
  simp only [add_mul]
  exact nadd (a k) (b k)

lemma sub (a : Rapid l s u) (b : Rapid l s v) : Rapid l s (fun i => u i-v i) := by
  intro k
  simp only [sub_mul]
  exact nsub (a k) (b k)

lemma left (a : Rapid l s v) (b : Limited l u) : Rapid l s (fun i => u i*v i) := by
  intro k
  simp only [mul_assoc]
  exact b.mul_null (a k)

lemma right (a : Rapid l s u) (b : Limited l v) : Rapid l s (fun i => u i*v i) :=
  (a.left b).congr (.of_forall fun _ => mul_comm ..)

lemma scale (a : Rapid l s v) (x : ℝ) : Rapid l s (fun i => x*v i) := a.left (limited_const _)

lemma power (a : Rapid l s u) (k : ℕ) : Rapid l s (fun i => u i*s i^k) := by
  intro n
  simpa only [pow_add,mul_assoc] using a (k+n)
lemma times (a : Rapid l s u) : Rapid l s (fun i => u i*s i) := by simpa using a.power 1

lemma abs (a : Rapid l s u) : Rapid l s (fun i => |u i|) := by
  intro k
  refine squeeze_abs ?_ (show Null l _ from ?_ : Null l fun i => |u i*s i^k|)
  · exact .of_forall fun _ => by rw [abs_mul,abs_abs,abs_mul]
  simpa using (a k).abs

lemma below (h : Rapid l s v) (e : ∀ᶠ i in l, |u i| ≤ v i) : Rapid l s u := by
  intro k
  apply squeeze_abs _ (by simpa using (h k).abs : Null l fun i => |v i*s i^k|)
  filter_upwards [e] with i hi
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hi.trans (le_abs_self _)) (abs_nonneg _)

lemma down (h : Rapid l s v) (e : ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ v i) : Rapid l s u :=
  h.below (e.mono fun _ hi => (abs_of_nonneg hi.1).trans_le hi.2)

lemma from_square (h : Rapid l s (fun i => u i^2)) : Rapid l s u := by
  intro k
  apply nsquare
  simpa only [mul_pow,pow_mul] using h (k*2)

lemma resize (h : Rapid l s u) (hs : Tendsto s l atTop)
    (hv : Tendsto (fun i => v i/s i) l (𝓝 x)) : Rapid l v u := by
  intro k
  refine ((limited_lim (hv.pow k)).null_mul (h k)).congr' ?_
  filter_upwards [eventually_pos hs] with i hi
  rw [div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero k hi.ne')]

end Rapid

lemma rapid_exp (h : Tendsto u l atTop) : Rapid l u (fun i => exp (-u i)) := by
  intro k
  simpa only [Function.comp_def,log_exp,exp_neg,div_eq_inv_mul] using
    log_power_div (tendsto_exp_atTop.comp h) k

lemma rapid_log (h : Tendsto u l atTop) : Rapid l (fun i => log (u i)) (fun i => (u i)⁻¹) := by
  intro k
  simpa only [div_eq_inv_mul] using log_power_div h k

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {f : ℝ → ℝ} {s : ι → ℝ}

lemma delta_method (h : Tendsto u l (𝓝 x)) (d : HasDerivAt f y x)
    (e : Tendsto (fun i => v i*(u i-x)) l (𝓝 z)) :
    Tendsto (fun i => v i*(f (u i)-f x)) l (𝓝 (z*y)) := by
  have g := (continuousAt_dslope_same.mpr d.differentiableAt).tendsto.comp h
  rw [dslope_same,d.deriv] at g
  refine (e.mul g).congr (fun i => ?_)
  simpa only [Function.comp_apply,smul_eq_mul,mul_assoc] using
    congrArg (v i * ·) (sub_smul_dslope f x (u i))

lemma log_delta (h : Tendsto u l (𝓝 1)) (e : Tendsto (fun i => v i*(u i-1)) l (𝓝 z)) :
    Tendsto (fun i => v i*log (u i)) l (𝓝 z) := by
  simpa only [log_one,sub_zero,inv_one,mul_one] using delta_method h (hasDerivAt_log one_ne_zero) e

lemma Rapid.exp_sub (h : Rapid l s u) : Rapid l s (fun i => exp (u i)-1) := by
  apply (h.abs.scale 2).below
  have t := h.null.abs
  rw [abs_zero] at t
  exact (t.eventually (ge_mem_nhds zero_lt_one)).mono (fun _ => abs_exp_sub_one_le)

lemma Rapid.near (h : Rapid l s (fun i => u i-1)) : Tendsto u l (𝓝 1) :=
  via_diff h.null tendsto_const_nhds

lemma Rapid.log (h : Rapid l s (fun i => u i-1)) : Rapid l s (fun i => Real.log (u i)) := by
  intro k
  simpa only [mul_comm] using log_delta (v := fun i => s i^k) h.near
    (by simpa only [mul_comm] using h k : Null l fun i => s i^k*(u i-1))

lemma Rapid.sqrt_one (h : Rapid l s (fun i => u i-1)) :
    Rapid l s (fun i => √(u i)-1) := by
  apply h.abs.below
  filter_upwards [h.near.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have t := sq_sqrt hi.le
  rw [show u i - 1 = (√(u i)-1)*(√(u i)+1) by nlinarith,abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_abs_self _)

lemma Rapid.inv_one (h : Rapid l s (fun i => u i-1)) :
    Rapid l s (fun i => (u i)⁻¹-1) := by
  refine (h.right (limited_lim (h.near.inv₀ one_ne_zero).neg)).congr ?_
  filter_upwards [h.near.eventually (lt_mem_nhds zero_lt_one)] with i hi
  field_simp; ring

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {s : ι → ℝ}

lemma Rapid.product (h : Rapid l s (fun i => u i-1))
    (a : Rapid l s (fun i => v i-1)) : Rapid l s (fun i => u i*v i-1) := by
  refine ((h.right (limited_lim a.near)).add a).congr ?_
  exact .of_forall fun _ => by ring

lemma Rapid.factor (h : Rapid l s u) (hg : Tendsto s l atTop)
    (a : Limited l (fun i => v i/s i)) : Rapid l s (fun i => u i*v i) := by
  refine (h.times.right a).congr ?_
  filter_upwards [eventually_pos hg] with i hi
  rw [mul_assoc,mul_div_cancel₀ _ hi.ne']

lemma Rapid.log_scale (h : Rapid l s u) (hg : Tendsto s l atTop) :
    Rapid l (fun i => Real.log (s i)) u :=
  h.resize hg (x := 0) (by simpa using log_power_div hg 1)

lemma Rapid.mul_log (h : Rapid l s u) (hg : Tendsto s l atTop)
    (a : Limited l (fun i => v i/s i)) : Rapid l (fun i => Real.log (s i)) (fun i => u i*v i) :=
  (h.factor hg a).log_scale hg

lemma Rapid.flip (h : Rapid l s u) : Rapid l s (fun i => (1-u i)-1) := by
  refine (h.scale (-1)).congr (.of_forall fun _ => by ring)

lemma Rapid.upper_approx (slope : ∀ᶠ i in l, |u i| ≤ 2*|Real.log (v i)|)
    (h : Rapid l s (fun i => v i-1)) : Rapid l s u :=
  (h.log.abs.scale 2).below slope

lemma inv_grow {f : ι → ℝ} (h : ∀ᶠ i in l, 0 < f i) (e : Null l (fun i => (f i)⁻¹)) :
    Tendsto f l atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [h,e.eventually (ge_mem_nhds (show 0 < (|x|+1)⁻¹ by positivity))] with i hi hv
  exact (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans
    ((inv_le_inv₀ hi (by positivity)).mp hv))

lemma near_ratio (h : Tendsto u l atTop) (e : Limited l (fun i => v i-u i)) :
    Rapid l (fun i => log (u i)) (fun i => v i/u i-1) := by
  refine ((rapid_log h).left e).congr ?_
  filter_upwards [eventually_pos h] with i hi
  rw [← div_eq_mul_inv,sub_div,div_self hi.ne']

end

end Bases
