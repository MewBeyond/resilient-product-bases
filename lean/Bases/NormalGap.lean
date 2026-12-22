import Bases.Diagonal
import Bases.Quadrant

/-!
# The sharp Gaussian covariance bound

Completing the square leaves a positive factor times an exponential in minus
the squared threshold. Comparison of derivatives orders the covariance curves.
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

def drop (t b : ℝ) := exp (-(stretchBy b*t)^2/(1+2*b^2))
def shift (t b : ℝ) := 2*stretchBy b*t*b/(1+2*b^2)

lemma translated (t b z : ℝ) : uv t b z * bell (height t b z) =
    drop t b * (1/(2*π)*(bell (b*(z+shift t b))*radial b (z+shift t b))) := by
  have r : 0 < 1+2*b^2 := by positivity
  rw [uv]
  simp only [bell,height,drop,radial,div_mul_eq_mul_div,
    mul_div_assoc',← exp_add]
  field_simp
  rw [sq_sqrt (by positivity : 0 ≤ 2*π)]
  rw [mul_right_comm _ _ π,mul_assoc (2*π),←exp_add]
  congr 2
  unfold shift
  field_simp
  ring

lemma plackett (t b : ℝ) :
    HasDerivAt (fun x => bivar (stretchBy x*t) x)
    (drop t b * (b/(π*(1+b^2)*√(1+2*b^2)))) b := by
  apply (velocity_diff t b).congr_deriv
  rw [velocity_eval]
  simp_rw [translated]
  rw [integral_const_mul,integral_const_mul,
    integral_add_right_eq_self (fun z => bell (b*z)*radial b z),radial_value]
  field_simp

lemma drop_le (t b : ℝ) : drop t b ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

end GaussianFlow

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

namespace GaussianFlow

variable {t r : ℝ}

lemma drop_mono (t : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : drop t a ≤ drop t b := by
  simp only [drop,exp_le_exp,mul_pow,stretchBy_sq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (sq_nonneg t)]

lemma base_value (t : ℝ) : bivar (stretchBy 0*t) 0 = Phi t^2 := by
  simp [bivar,stretchBy,integral_mul_const,bell_one]

lemma coefficient {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a/(π*(1+a^2)*√(1+2*a^2)) := by positivity

lemma flow_compare (t c b : ℝ) (hb : 0 ≤ b) (u : ∀ a ∈ Set.Icc 0 b, drop t a ≤ c) :
    bivar (stretchBy b*t) b - Phi t^2 ≤ c*arcTerm b := by
  let f := fun a => bivar (stretchBy a*t) a - c*arcTerm a
  have h (a : ℝ) := (plackett t a).sub ((arc_diff a).const_mul c)
  have d : Differentiable ℝ f := fun a => (h a).differentiableAt
  have q : AntitoneOn f (Set.Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) b) d.continuous.continuousOn d.differentiableOn
    intro a ha
    have w := interior_subset ha
    exact (h a).deriv.trans_le (sub_nonpos.mpr (mul_le_mul_of_nonneg_right (u a w) (coefficient w.1)))
  have z := q (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb
  simp only [f,base_value,show arcTerm 0 = 0 by simp [arcTerm,corrParam],mul_zero,sub_zero] at z
  linarith

theorem gaussian_ceiling (t : ℝ) (h : 0 ≤ b) :
    bivar (stretchBy b*t) b - Phi t^2 ≤ arcTerm b := by
  simpa only [one_mul] using flow_compare t 1 b h (fun _ _ => drop_le ..)

end GaussianFlow

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

namespace GaussianFlow

variable {t r : ℝ}

lemma flow_order (h : x^2 ≤ y^2) (hb : 0 ≤ b) :
    bivar (stretchBy b*y) b - Phi y^2 ≤ bivar (stretchBy b*x) b - Phi x^2 := by
  let f := fun a => bivar (stretchBy a*x) a - bivar (stretchBy a*y) a
  have s (a : ℝ) := (plackett x a).sub (plackett y a)
  have d : Differentiable ℝ f := fun a => (s a).differentiableAt
  have q : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) d.continuous.continuousOn d.differentiableOn
    intro a ha
    have u : drop y a ≤ drop x a := by
      simp only [drop,exp_le_exp,mul_pow]
      exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left h (sq_nonneg _)))
        (by positivity)
    exact le_trans (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right u (coefficient (Set.mem_Ici.mp (interior_subset ha))))) (s a).deriv.ge
  have z := q (Set.mem_Ici.mpr le_rfl) hb hb
  simp only [f,base_value] at z
  linarith

def slopeOf (r : ℝ) := √(r/(1-r))
def gap (r t : ℝ) := bivar (stretchBy (slopeOf r)*t) (slopeOf r) - Phi t^2
def ceiling (r t : ℝ) := gap r (max 0 t)

lemma centered (hr : 0 < r) (h : r < 1) :
    ceiling r 0 = arcsin r/(2*π) := by
  have s : 0 < 1-r := by linarith
  have k : (slopeOf r)^2 = r/(1-r) := sq_sqrt (by positivity)
  rw [ceiling,max_self,gap,mul_zero,arcsine_law,k,Phi_zero,
    show r/(1-r)/(1+r/(1-r))=r by field_simp; ring]
  ring

lemma ceiling_nn (r t : ℝ) : 0 ≤ ceiling r t := by
  let x := max 0 t
  have e : MonotoneOn (fun a => bivar (stretchBy a*x) a) (Set.Ici 0) := by
    have d : Differentiable ℝ (fun a => bivar (stretchBy a*x) a) :=
      fun a => (plackett x a).differentiableAt
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) d.continuous.continuousOn d.differentiableOn
    intro a ha
    rw [(plackett x a).deriv]
    exact mul_nonneg (exp_pos _).le (coefficient (Set.mem_Ici.mp (interior_subset ha)))
  have p : 0 ≤ slopeOf r := sqrt_nonneg _
  exact sub_nonneg.mpr ((base_value x).symm.le.trans (e (Set.mem_Ici.mpr le_rfl) p p))

end GaussianFlow

end

end Bases
