import Mathlib.Analysis.Calculus.ParametricIntegral
import Bases.Normal

/-!
# The derivative along a curve of fixed thresholds

Scale the intercept with the slope to keep both marginal thresholds fixed.
An integration by parts converts the derivative to a positive Gaussian integral.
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

namespace GaussianFlow

variable {t r : ℝ}

def stretchBy (b : ℝ) := √(1+b^2)
def height (t b z : ℝ) := stretchBy b*t + b*z
def offset (t b : ℝ) := b/stretchBy b*t
def density (t b z : ℝ) := bell z*Phi (height t b z)^2
def velocity (t b z : ℝ) :=
  2*Phi (height t b z)*((offset t b+z)*(bell z*bell (height t b z)))

lemma stretchBy_pos (b : ℝ) : 0 < stretchBy b := by unfold stretchBy; positivity
lemma stretchBy_sq (b : ℝ) : (stretchBy b)^2 = 1+b^2 := sq_sqrt (by positivity)

lemma offset_bound (t b : ℝ) : |offset t b| ≤ |t| := by
  rw [offset,abs_mul,abs_div,abs_of_pos (stretchBy_pos b)]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [div_le_one (stretchBy_pos b)]
  nlinarith [stretchBy_sq b,stretchBy_pos b,sq_abs b]

lemma stretchBy_diff (b : ℝ) : HasDerivAt stretchBy (b/stretchBy b) b := by
  have h := ((hasDerivAt_id' b).pow 2).const_add 1
  refine (h.sqrt (show 1+b^2 ≠ 0 by positivity)).congr_deriv ?_
  norm_num [stretchBy]
  ring

lemma density_diff (t b z : ℝ) :
    HasDerivAt (fun y => density t y z) (velocity t b z) b := by
  have a : HasDerivAt (fun y => height t y z) (offset t b+z) b := by
    simpa only [one_mul] using ((stretchBy_diff b).mul_const t).add ((hasDerivAt_id' b).mul_const z)
  refine ((((Phi_deriv _).comp b a).pow 2).const_mul (bell z)).congr_deriv ?_
  simp [velocity]
  ring

lemma height_cont (t b : ℝ) : Continuous (height t b) := by unfold height; fun_prop

lemma density_integrable (t b : ℝ) : Integrable (density t b) volume :=
  bell_test (f := fun z => Phi (height t b z)^2)
    (fun _ => ⟨sq_nonneg _,pow_le_one₀ (Phi_range _).1 (Phi_range _).2⟩)
    ((Phi_cont.comp (height_cont t b)).pow 2).measurable

end GaussianFlow

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

namespace GaussianFlow

variable {t r : ℝ}

lemma velocity_bound (t b z : ℝ) :
    ‖velocity t b z‖ ≤ (2*(√(2*π))⁻¹)*(|t| *bell z+‖z*bell z‖) := by
  have u := Phi_range (height t b z)
  have v := bell_pos (height t b z)
  have y := bell_pos z
  rw [Real.norm_eq_abs,Real.norm_eq_abs,velocity,abs_mul,abs_mul,abs_mul,abs_mul _ (bell _),
    abs_mul _ (bell _),abs_of_pos y,abs_of_pos v,abs_of_nonneg u.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have f : |offset t b+z| ≤ |t|+|z| := (abs_add_le ..).trans
    (add_le_add_right (offset_bound t b) _)
  calc
    _ ≤ 2*1*((|t|+|z|)*(bell z*(√(2*π))⁻¹)) := by
      gcongr
      · exact u.2
      · exact bell_dom _
    _ = _ := by ring

lemma velocity_diff (t b : ℝ) :
    HasDerivAt (fun x => bivar (stretchBy x*t) x) (∫ z, velocity t b z) b := by
  have h := height_cont t b
  have v : Continuous (velocity t b) := (continuous_const.mul (Phi_cont.comp h)).mul
    ((continuous_const.add continuous_id').mul (bell_cont.mul (bell_cont.comp h)))
  have z : Integrable (fun x => x*bell x) volume := by
    simpa only [bell,←mul_div_assoc] using
      ((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const √(2*π))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := density t) (F' := velocity t)
    (x₀ := b) zero_lt_one (.of_forall fun i => (density_integrable t i).aestronglyMeasurable)
    (density_integrable t b) v.aestronglyMeasurable
    (.of_forall fun z x _ => velocity_bound t x z)
    (((bell_int.const_mul |t|).add z.norm).const_mul _)
    (.of_forall fun z x _ => density_diff t x z)).2

end GaussianFlow

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

namespace GaussianFlow

variable {t r : ℝ}

lemma bell_der (z : ℝ) : HasDerivAt bell (-z*bell z) z := by
  have e := (((hasDerivAt_id' z).pow 2).const_mul (-(1/2:ℝ))).exp
  refine (e.div_const √(2*π)).congr_deriv ?_
  simp [bell]
  ring

def uv (t b z : ℝ) := bell z*bell (height t b z)
def drift (t b z : ℝ) := -(1+b^2)*((offset t b+z)*uv t b z)

lemma height_der (t b z : ℝ) : HasDerivAt (height t b) b z := by
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul b).const_add (stretchBy b*t))

lemma drift_der (t b z : ℝ) : HasDerivAt (uv t b) (drift t b z) z := by
  refine ((bell_der z).mul ((bell_der _).comp z (height_der t b z))).congr_deriv ?_
  have o : (1+b^2)*offset t b+z*(1+b^2)=z+b*height t b z := by
    have e := stretchBy_pos b
    unfold offset height
    rw [←stretchBy_sq]
    field_simp
    linarith [congrArg (fun a => z*a) (stretchBy_sq b)]
  simp only [drift,uv,Function.comp_apply]
  linarith only [congrArg (fun a => a*(bell z*bell (height t b z))) o]

lemma gauss_l1 : Integrable (fun z => z*bell z) volume := by
  simpa only [bell,←mul_div_assoc] using
    ((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).div_const √(2*π))

lemma withBell {f : ℝ → ℝ} (a : Integrable f volume) (t b : ℝ) :
    Integrable (fun z => f z * bell (height t b z)) volume := by
  simp_rw [mul_comm (f _)]
  apply a.bdd_mul (bell_cont.comp (height_cont t b)).aestronglyMeasurable
  refine ⟨(√(2*π))⁻¹,fun z => ?_⟩
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (bell_pos _)]
  exact bell_dom _

lemma withPhi {f : ℝ → ℝ} (a : Integrable f volume) (t b : ℝ) :
    Integrable (fun z => Phi (height t b z) * f z) volume := by
  apply a.bdd_mul (Phi_cont.comp (height_cont t b)).aestronglyMeasurable
  refine ⟨1,fun z => ?_⟩
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Phi_range _).1]
  exact (Phi_range _).2

end GaussianFlow

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

namespace GaussianFlow

variable {t r : ℝ}

lemma drift_int (t b : ℝ) : Integrable (drift t b) volume := by
  have a := (bell_int.const_mul (offset t b)).add gauss_l1
  have z := (withBell a t b).const_mul (-(1+b^2))
  simpa only [Pi.add_apply,←add_mul,drift,mul_assoc] using z

lemma velocity_eval (t b : ℝ) : (∫ z, velocity t b z) =
    (2*b/(1+b^2)) * ∫ z, uv t b z*bell (height t b z) := by
  let u := fun z => Phi (height t b z)
  let u' := fun z => bell (height t b z)*b
  have hu (z : ℝ) : HasDerivAt u (u' z) z := (Phi_deriv _).comp z (height_der t b z)
  have a : Integrable (u*drift t b) volume := withPhi (drift_int t b) _ _
  have r (z : ℝ) : u z * drift t b z = (-(1+b^2)/2)*velocity t b z := by
    unfold u drift velocity uv;ring
  have s (z : ℝ) : u' z * uv t b z = b*(uv t b z * bell (height t b z)) := by
    unfold u';ring
  have c : Integrable (u'*uv t b) volume := by
    rw [show u'*uv t b = _ from funext s]
    exact (withBell (withBell bell_int t b) t b).const_mul _
  have v : Integrable (u*uv t b) volume := withPhi (withBell bell_int t b) _ _
  have d := integral_mul_deriv_eq_deriv_mul_of_integrable hu (drift_der t b) a c v
  change (∫ z, u z*drift t b z) = -(∫ z, u' z*uv t b z) at d
  simp_rw [r,s,integral_const_mul] at d
  field_simp
  linarith

end GaussianFlow

end

end Bases
