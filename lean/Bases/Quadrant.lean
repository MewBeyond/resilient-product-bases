import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Bases.Normal

/-!
# The correlated Gaussian quadrant at zero

At the origin the common-factor representation is a one-variable integral.
Differentiating in its slope yields the arcsine formula and the strict inequality.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def radial (b z : ℝ) := exp (-((1+b^2)/2)*z^2)
def wedge (b z : ℝ) := bell z * Phi (b*z)^2
def slope (b z : ℝ) := π⁻¹ * (z * radial b z * Phi (b*z))

lemma bell_pair (b z : ℝ) : bell z * bell (b*z) = radial b z / (2*π) := by
  unfold bell radial
  rw [div_mul_div_comm,← exp_add,← sq,sq_sqrt (by positivity)]
  congr 2
  ring

lemma bell_linear (b z : ℝ) :
    HasDerivAt (fun x => Phi (x*z)) (bell (b*z)*z) b := by
  simpa only [Function.comp_def,one_mul] using
    (Phi_deriv ((fun y => y*z) b)).comp b ((hasDerivAt_id' b).mul_const z)

lemma wedge_diff (b z : ℝ) : HasDerivAt (fun x => wedge x z) (slope b z) b := by
  refine (((bell_linear b z).pow 2).const_mul (bell z)).congr_deriv ?_
  norm_num [slope]
  rw [show radial b z = bell z * bell (b*z) * (2*π) by
    rw [bell_pair,div_mul_cancel₀ _ (by positivity)]]
  field_simp

lemma wedge_int (b : ℝ) : Integrable (wedge b) volume :=
  bell_test (f := fun z => Phi (b*z)^2)
    (fun _ => ⟨sq_nonneg _,pow_le_one₀ (Phi_range _).1 (Phi_range _).2⟩)
    ((Phi_cont.comp (continuous_const.mul continuous_id')).pow 2).measurable

lemma slope_dom (b z : ℝ) :
    ‖slope b z‖ ≤ π⁻¹ * ‖z*exp (-(1/2:ℝ)*z^2)‖ := by
  have h : radial b z ≤ exp (-(1/2:ℝ)*z^2) := by
    unfold radial
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg z)]
  simp only [Real.norm_eq_abs,slope,abs_mul,abs_of_pos (inv_pos.mpr pi_pos),
    abs_of_pos (exp_pos _),abs_of_pos (show 0 < radial b z from exp_pos _),
    abs_of_nonneg (Phi_range _).1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (exp_pos _).le)
    (Phi_range _).2).trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))

lemma wedge_deriv (b : ℝ) : Integrable (slope b) volume ∧
    HasDerivAt (fun x => bivar 0 x) (∫ z, slope b z) b := by
  have hs : Continuous (slope b) :=
    continuous_const.mul <| (continuous_id'.mul (by unfold radial; fun_prop)).mul
      (Phi_cont.comp (continuous_const.mul continuous_id'))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wedge) (F' := slope)
    (x₀ := b) zero_lt_one (.of_forall fun i => (wedge_int i).aestronglyMeasurable)
    (wedge_int b) hs.aestronglyMeasurable
    (.of_forall fun z x _ => slope_dom x z)
    ((integrable_mul_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).norm.const_mul π⁻¹)
    (.of_forall fun z x _ => wedge_diff x z)
  simpa only [bivar,zero_add,wedge] using h

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma radial_diff (b z : ℝ) :
    HasDerivAt (radial b) ((-(1+b^2))*(z*radial b z)) z := by
  apply ((((hasDerivAt_id' z).pow 2).const_mul (-((1+b^2)/2))).exp).congr_deriv
  norm_num [radial]
  ring

lemma radial_int (b : ℝ) : Integrable (radial b) volume :=
  integrable_exp_neg_mul_sq (by positivity)

lemma radial_bell (b z : ℝ) :
    bell (b*z)*radial b z = exp (-((1+2*b^2)/2)*z^2)/√(2*π) := by
  rw [bell,radial,div_mul_eq_mul_div,← exp_add]
  congr 2
  ring

lemma radial_value (b : ℝ) : (∫ z, bell (b*z)*radial b z) = 1/√(1+2*b^2) := by
  simp_rw [radial_bell]
  rw [integral_div,integral_gaussian,show π/((1+2*b^2)/2) = (2*π)/(1+2*b^2) by field_simp,
    sqrt_div (by positivity)]
  field_simp

lemma slope_integral (b : ℝ) : (∫ z, slope b z) = b/(π*(1+b^2)*√(1+2*b^2)) := by
  let u := fun z => Phi (b*z)
  let u' := fun z => b*bell (b*z)
  let v' := fun z => -(1+b^2)*(z*radial b z)
  have hu (z : ℝ) : HasDerivAt u (u' z) z := by
    unfold u u'
    have t := (Phi_deriv ((fun y => b*y) z)).comp z ((hasDerivAt_id' z).const_mul b)
    simpa only [Function.comp_def,mul_one,mul_comm (bell _)] using t
  have a : ∀ z, u z*v' z = (-(1+b^2)*π)*slope b z := by
    intro z
    unfold slope u v'
    field_simp
  have ha : Integrable (u*v') volume := by
    rw [show u*v' = fun z => (-(1+b^2)*π)*slope b z from funext a]
    exact (wedge_deriv b).1.const_mul _
  have hu' : ∀ z, u' z * radial b z = b*(bell (b*z)*radial b z) :=
    fun _ => mul_assoc ..
  have hb : Integrable (u'*radial b) volume := by
    rw [show u'*radial b = fun z => b*(bell (b*z)*radial b z) from funext hu']
    simp_rw [radial_bell]
    exact ((integrable_exp_neg_mul_sq (by positivity)).div_const _).const_mul _
  have hc : Integrable (u*radial b) volume := by
    have t : Continuous u := Phi_cont.comp (continuous_const.mul continuous_id')
    apply (radial_int b).mono' (t.aestronglyMeasurable.mul (radial_int b).aestronglyMeasurable)
    refine .of_forall fun z => ?_
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u z * radial b z from
      mul_nonneg (Phi_range _).1 (exp_pos _).le)]
    exact mul_le_of_le_one_left (exp_pos _).le (Phi_range _).2
  have i := integral_mul_deriv_eq_deriv_mul_of_integrable hu (radial_diff b) ha hb hc
  change (∫ z, u z * v' z) = -(∫ z, u' z * radial b z) at i
  simp_rw [a,hu',integral_const_mul,radial_value] at i
  have he : 0 < 1+b^2 := by positivity
  field_simp at i ⊢
  linarith

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def corrParam (b : ℝ) := b^2/(1+b^2)
def arcTerm (b : ℝ) := arcsin (corrParam b)/(2*π)

lemma param_deriv (b : ℝ) : HasDerivAt corrParam (2*b/(1+b^2)^2) b := by
  have h := (hasDerivAt_id' b).pow 2
  have t : 0 < 1+b^2 := by positivity
  refine (h.div (h.const_add 1) t.ne').congr_deriv ?_
  norm_num
  ring

lemma arc_diff (b : ℝ) : HasDerivAt arcTerm (b/(π*(1+b^2)*√(1+2*b^2))) b := by
  have t : 0 < 1+b^2 := by positivity
  have h₁ : 0 ≤ corrParam b := div_nonneg (sq_nonneg _) t.le
  have h₂ : corrParam b < 1 := (div_lt_one t).mpr (by linarith)
  have h := (hasDerivAt_arcsin (show corrParam b ≠ -1 by linarith) h₂.ne).comp b (param_deriv b)
  refine (h.div_const (2*π)).congr_deriv ?_
  have e : 1-(corrParam b)^2 = (1+2*b^2)/(1+b^2)^2 := by
    unfold corrParam; field_simp; ring
  rw [e,sqrt_div (by positivity),sqrt_sq t.le]
  field_simp

lemma wedge_zero : bivar 0 0 = 1/4 := by
  simp only [bivar,zero_mul,zero_add,Phi_zero,integral_mul_const,bell_one]
  norm_num

theorem arcsine_law (b : ℝ) : bivar 0 b = 1/4 + arcsin (b^2/(1+b^2))/(2*π) := by
  have t (x : ℝ) : HasDerivAt (fun x => bivar 0 x - arcTerm x) 0 x := by
    apply ((wedge_deriv x).2.sub (arc_diff x)).congr_deriv
    rw [slope_integral,sub_self]
  have e := is_const_of_deriv_eq_zero (f := fun x => bivar 0 x - arcTerm x)
    (fun x => (t x).differentiableAt) (fun x => (t x).deriv) b 0
  rw [wedge_zero,show arcTerm 0 = 0 by simp [arcTerm,corrParam]] at e
  unfold arcTerm corrParam at e
  linarith

def Phi2 (t : ℝ) := bivar (√3*t) (√2)

theorem critical_quadrant : Phi2 0 = 1/4 + arcsin (2/3)/(2*π) ∧ 1/4 < Phi2 0 := by
  rw [Phi2,mul_zero,arcsine_law,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      show (1+2:ℝ) = 3 by norm_num]
  have : 0 < arcsin (2/3) := arcsin_pos.mpr (by norm_num)
  exact ⟨rfl,lt_add_of_pos_right _ (by positivity)⟩

end

end Bases
