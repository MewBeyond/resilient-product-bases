import Bases.Spread
import Bases.Stirling

/-!
# The local and weak Poisson limits

The local limit follows from Stirling. The resulting integral limits also apply
to moving tests converging at every point outside a null set.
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

lemma dev_limit (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => (v i-u i)/√(u i)) l (𝓝 z)) :
    Tendsto (fun i => dev (u i) (v i)) l (𝓝 (z^2/2)) := by
  have s := (scaled_small (v := fun i => v i-u i) hu h).abs
  rw [abs_zero] at s
  have w := ((h.pow 2).mul s).div ((tendsto_const_nhds (x := 1)).sub s) (by norm_num)
  simp only [mul_zero,zero_div] at w
  refine tendsto_shift ((h.pow 2).div_const 2) ?_ w
  filter_upwards [eventually_pos hu,s.eventually (gt_mem_nhds one_pos)] with i hi ht
  exact dev_remainder hi ht

lemma local_normal (hr : Tendsto r l atTop) (hu : Tendsto u l atTop)
    (h : Tendsto (fun i => (u i-r i)/√(r i)) l (𝓝 z)) :
    Tendsto (fun i => √(r i)*mass (u i) (r i)) l (𝓝 (bell z)) := by
  have g := dev_limit (tendsto_natCast_atTop_atTop.comp hr) h
  have d := (tendsto_const_nhds (x := √2)).mul (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hr)
  change Tendsto (fun i => √2 * Stirling.stirlingSeq (r i)) l _ at d
  have f := g.neg.rexp.div d (by positivity)
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show -(z^2/2) = -(1/2:ℝ)*z^2 by ring] at f
  refine f.congr' ?_
  filter_upwards [eventually_pos hu,hr.eventually (eventually_gt_atTop 0)] with i hi ht
  dsimp
  rw [stirling_mass hi ht,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have t : (0:ℝ) < r i := by exact_mod_cast ht
  rw [mul_assoc,mul_comm (√(r i)) _,← mul_assoc]
  field_simp

lemma index_scale (hu : Tendsto u l atTop) (z : ℝ) :
    Tendsto (fun i => ((indexP (u i) z : ℝ)-u i)/√(u i)) l (𝓝 z) := by
  have g := ratio_grows (v := fun i => u i+√(u i)*z) hu
    (scale_ratio hu (z := z) (by
      apply (tendsto_const_nhds (x := z)).congr'
      filter_upwards [eventually_pos hu] with i hi
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (sqrt_pos.mpr hi).ne'])) one_pos
  refine tendsto_shift tendsto_const_nhds ?_
    (tendsto_const_nhds.div_atTop (to_sqrt hu) (a := (1 : ℝ)))
  filter_upwards [eventually_pos hu,eventually_pos g] with i hi a
  have ht := sqrt_pos.mpr hi
  have b := Nat.floor_le a.le
  have c := Nat.lt_floor_add_one (u i+√(u i)*z)
  unfold indexP
  nth_rw 1 [← mul_div_cancel_right₀ z ht.ne']
  rw [← sub_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℝ}

omit [l.IsCountablyGenerated] in
lemma density_normal (hu : Tendsto u l atTop) (z : ℝ) :
    Tendsto (fun i => densityP (u i) z) l (𝓝 (bell z)) := by
  let r := fun i => indexP (u i) z
  have h := index_scale hu z
  have t := scale_ratio (v := fun i => (r i:ℝ)) hu h
  have a := ratio_grows hu t one_pos
  have hr := (tendsto_natCast_atTop_iff (R := ℝ) (f := r)).mp a
  have f := local_normal hr hu (swap_scale hu h)
  rw [bell_neg] at f
  have e := f.div t.sqrt (by simp)
  rw [sqrt_one,div_one] at e
  refine e.congr' ?_
  filter_upwards [eventually_pos hu,eventually_pos a] with i hi vi
  have c : 0 ≤ u i+√(u i)*z := by
    by_contra! b
    have w : r i = 0 := Nat.floor_of_nonpos b.le
    simp [w] at vi
  rw [Pi.div_apply,sqrt_div vi.le,densityP,spread,if_pos c,mul_one]
  change _ = _ * mass _ (r i)
  field_simp

lemma normal_tests (hu : Tendsto u l atTop) {f : ι → ℕ → ℝ} {g : ℝ → ℝ}
    (ht : ∀ᶠ i in l, Test (f i)) (hg : Test g)
    (h : ∀ᵐ z ∂volume, Tendsto (fun j => f j (indexP (u j) z)) l (𝓝 (g z))) :
    Tendsto (fun j => expectation (u j) (f j)) l (𝓝 (∫ z, bell z * g z)) :=
  spread_limit hu (density_normal hu) ht hg h

lemma psi_average (hx : 0 ≤ x) (h : ℕ) :
    expectation x (fun i => flag (i < h)) = psi h x := by
  have t := capped_hasSum (h := h) hx (fun i => flag (i < h)) (by
    intro i hi; simp [not_lt.mpr hi])
  exact t.tsum_eq.trans (pois_low hx le_rfl)

lemma normal_lower (hu : Tendsto u l atTop) {r : ι → ℕ}
    (hr : Tendsto (fun i => ((r i:ℝ)-u i)/√(u i)) l (𝓝 a)) :
    Tendsto (fun i => psi (r i) (u i)) l (𝓝 (Phi a)) := by
  have h := normal_tests (f := fun i k => flag (k < r i)) (g := fun z => flag (z ≤ a)) hu
    (.of_forall fun _ => Test.flag _) (Test.flag _)
  have h₁ : ∀ᵐ z ∂volume, Tendsto (fun i => flag (indexP (u i) z < r i)) l (𝓝 (flag (z ≤ a))) := by
    have a0 : ∀ᵐ z : ℝ ∂volume, z ≠ a := by rw [ae_iff]; simp
    filter_upwards [a0] with z hz
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with e|e
    · filter_upwards [eventually_pos hu,(index_scale hu z).eventually_lt hr e] with i hi ht
      have t : indexP (u i) z < r i :=
        by
          have j := (div_lt_div_iff_of_pos_right (sqrt_pos.mpr hi)).mp ht
          exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)
      rw [flag_yes t,flag_yes e.le]
    · filter_upwards [eventually_pos hu,hr.eventually_lt (index_scale hu z) e] with i hi ht
      have t : r i < indexP (u i) z :=
        by
          have j := (div_lt_div_iff_of_pos_right (sqrt_pos.mpr hi)).mp ht
          exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)
      rw [flag_no t.asymm,flag_no e.not_ge]
  have eq : (∫ z, bell z * flag (z ≤ a)) = Phi a := by
    rw [Phi,← integral_indicator measurableSet_Iic]
    simp [flag,Set.indicator]
  rw [← eq]
  refine (h h₁).congr' ?_
  filter_upwards [eventually_pos hu] with i hi
  exact psi_average hi.le _

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma Phi_flip (x : ℝ) : Phi (-x) = 1-Phi x := by
  have u := intervalIntegral.integral_Iic_add_Ioi (b := x) bell_int.integrableOn bell_int.integrableOn
  have v := integral_comp_neg_Iic (-x) bell
  simp only [neg_neg,bell_neg] at v
  rw [Phi,Phi,v,← bell_one]
  exact by linarith

@[simp] lemma Phi_zero : Phi 0 = 1/2 := by
  have t := Phi_flip 0
  rw [neg_zero] at t
  linarith

lemma Phi_deriv (x : ℝ) : HasDerivAt Phi (bell x) x := by
  have h : Phi = fun t => Phi 0 + ∫ z in (0:ℝ)..t, bell z := by
    ext t
    rw [← intervalIntegral.integral_Iic_sub_Iic bell_int.integrableOn bell_int.integrableOn]
    unfold Phi;ring
  have v := intervalIntegral.integral_hasDerivAt_right
    (bell_cont.intervalIntegrable 0 x) (bell_cont.stronglyMeasurableAtFilter _ _) bell_cont.continuousAt
  exact h.symm ▸ v.const_add (Phi 0)

lemma Phi_cont : Continuous Phi := continuous_iff_continuousAt.mpr fun x =>
  (Phi_deriv x).continuousAt

lemma Phi_strict : StrictMono Phi := strictMono_of_deriv_pos fun x => by
  rw [(Phi_deriv x).deriv]
  exact bell_pos _

lemma Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (Phi_range (x-1)).1 (Phi_strict (by linarith))

lemma Phi_lt_one (x : ℝ) : Phi x < 1 := by
  have h := Phi_pos (-x)
  rw [Phi_flip] at h
  linarith

def bivar (a b : ℝ) := ∫ z, bell z * (Phi (a+b*z))^2

lemma bivar_ok (a b : ℝ) : Chance (bivar a b) := by
  let f (z : ℝ) := Phi (a+b*z)^2
  have u : Continuous f := Phi_cont.comp (show Continuous fun z => a+b*z by fun_prop) |>.pow 2
  have e : Test f := fun z => ⟨sq_nonneg _, pow_le_one₀ (Phi_range _).1 (Phi_range _).2⟩
  refine ⟨integral_nonneg fun z => mul_nonneg (bell_pos _).le (e z).1,?_⟩
  exact (integral_mono (bell_test e u.measurable) bell_int
    (fun z => mul_le_of_le_one_right (bell_pos z).le (e z).2)).trans_eq bell_one

end

end Bases
