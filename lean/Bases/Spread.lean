import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Bases.Variation

/-!
# A normal density and spread-out Poisson masses

Replace each atom by a constant density on a cell of width one standardization
step. On bounded sets dominated convergence applies. The tail budget uses total mass.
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

def bell (x : ℝ) := exp (-(1/2:ℝ) * x^2) / √(2*π)
def Phi (t : ℝ) := ∫ z in Set.Iic t, bell z

lemma bell_pos (x : ℝ) : 0 < bell x := by unfold bell; positivity

lemma bell_neg (x : ℝ) : bell (-x) = bell x := by simp [bell]

lemma bell_cont : Continuous bell := by unfold bell; fun_prop

lemma bell_int : Integrable bell volume :=
  (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).div_const _

lemma bell_one : ∫ z, bell z = 1 := by
  unfold bell
  rw [integral_div,integral_gaussian,show π/(1/2)=2*π by ring,div_self (by positivity)]

lemma Phi_range (x : ℝ) : Chance (Phi x) := by
  constructor
  · exact integral_nonneg fun z => (bell_pos z).le
  · exact (setIntegral_le_integral bell_int
      (Eventually.of_forall fun z => (bell_pos z).le)).trans_eq bell_one

lemma bell_dom (z : ℝ) : bell z ≤ (√(2*π))⁻¹ := by
  rw [bell,← one_div]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
    (sqrt_nonneg _)

lemma bell_test {f : ℝ → ℝ} (hf : Test f) (hf' : Measurable f) :
    Integrable (fun z => bell z * f z) volume := by
  apply bell_int.mono' (bell_cont.measurable.mul hf').aestronglyMeasurable
  exact .of_forall fun z => by
    simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bell_pos z).le (hf z).1)]
    exact mul_le_of_le_one_right (bell_pos z).le (hf z).2

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def indexP (x z : ℝ) := ⌊x+√x*z⌋₊
def intervalP (x : ℝ) (i : ℕ) := Set.Ico (((i:ℝ)-x)/√x) ((i+1-x)/√x)
def slab (x : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  (intervalP x i).indicator (fun _ => √x * (mass x i * f i))
def spread (x : ℝ) (f : ℕ → ℝ) (z : ℝ) :=
  if 0 ≤ x+√x*z then √x * (mass x (indexP x z) * f (indexP x z)) else 0

lemma intervalP_iff (hx : 0 < x) :
    z ∈ intervalP x i ↔ 0 ≤ x+√x*z ∧ indexP x z = i := by
  have t := sqrt_pos.mpr hx
  rw [intervalP,Set.mem_Ico,div_le_iff₀ t,lt_div_iff₀ t]
  unfold indexP
  constructor
  · rintro ⟨u,v⟩
    have h : 0 ≤ x+√x*z := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact ⟨h,(Nat.floor_eq_iff h).mpr ⟨by linarith,by linarith⟩⟩
  · rintro ⟨u,v⟩
    obtain ⟨l,r⟩ := (Nat.floor_eq_iff u).mp v
    constructor <;> linarith

lemma spread_tsum (hx : 0 < x) (f : ℕ → ℝ) (z : ℝ) :
    ∑' i, slab x f i z = spread x f z := by
  rw [tsum_eq_single (indexP x z)]
  · simp [slab,spread,Set.indicator,intervalP_iff hx]
  · intro i hi
    exact Set.indicator_of_notMem (fun h => hi ((intervalP_iff hx).mp h).2.symm) _

lemma slab_int (x : ℝ) (f : ℕ → ℝ) (i : ℕ) : Integrable (slab x f i) volume := by
  unfold slab intervalP
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [volume_Ico]; exact ENNReal.ofReal_ne_top)

lemma slab_avg (hx : 0 < x) (f : ℕ → ℝ) (i : ℕ) :
    (∫ z, slab x f i z) = mass x i * f i := by
  unfold slab intervalP
  have t := sqrt_pos.mpr hx
  rw [integral_indicator_const _ measurableSet_Ico,volume_real_Ico,
    ← sub_div,show ((i:ℝ)+1-x)-(i-x)=1 by ring,max_eq_left (by positivity),smul_eq_mul]
  field_simp

lemma slab_nn {f : ℕ → ℝ} (hx : 0 ≤ x) (hf : Test f) (i : ℕ) (z : ℝ) :
    0 ≤ slab x f i z :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (sqrt_nonneg _)
    (mul_nonneg (mass_nn hx _) (hf _).1)) _

lemma spread_integral {f : ℕ → ℝ} (hx : 0 < x) (hf : Test f) :
    (∫ z, spread x f z) = expectation x f := by
  have s : Summable fun i => ∫ z, ‖slab x f i z‖ := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (slab_nn hx.le hf _ _),slab_avg hx]
    exact (exp_sum hx.le hf).summable
  have e := integral_tsum_of_summable_integral_norm (slab_int x f) s
  simp_rw [slab_avg hx,spread_tsum hx] at e
  exact e.symm

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def densityP (x : ℝ) := spread x (fun _ => 1)

lemma unit_test {ι : Type} : Test (fun _ : ι => 1) := fun _ => ⟨zero_le_one,le_rfl⟩

lemma spread_int {f : ℕ → ℝ} (hx : 0 < x) (hf : Test f) :
    Integrable (spread x f) volume := by
  by_cases t : ∃ i, 0 < f i
  · obtain ⟨i,hi⟩ := t
    have h : 0 < expectation x f :=
      (exp_sum hx.le hf).summable.tsum_pos
        (fun j => mul_nonneg (mass_nn hx.le j) (hf j).1) i (mul_pos (mass_pos hx _) hi)
    by_contra a
    exact h.ne' ((spread_integral hx hf).symm.trans (integral_undef a))
  push Not at t
  have e : spread x f = fun _ => 0 := by
    funext z
    simp [spread,show ∀ i, f i = 0 from fun i => (t i).antisymm (hf i).1]
  rw [e]
  exact integrable_zero _ _ _

lemma densityP_int (hx : 0 < x) : Integrable (densityP x) volume := spread_int hx unit_test

lemma densityP_unit (hx : 0 < x) : ∫ z, densityP x z = 1 := by
  rw [densityP,spread_integral hx unit_test,expectation]
  simp only [mul_one]
  exact (mass_sum x).tsum_eq

lemma spread_bounds {f : ℕ → ℝ} (hx : 0 ≤ x) (hf : Test f) (z : ℝ) :
    0 ≤ spread x f z ∧ spread x f z ≤ densityP x z := by
  unfold densityP spread
  split
  · exact ⟨mul_nonneg (sqrt_nonneg _) (mul_nonneg (mass_nn hx _) (hf _).1),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf _).2 (mass_nn hx _)) (sqrt_nonneg _)⟩
  · exact ⟨le_rfl,le_rfl⟩

lemma spread_eq (x : ℝ) (g : ℕ → ℝ) (z : ℝ) :
    spread x g z = densityP x z * g (indexP x z) := by
  unfold densityP spread
  split <;> ring

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℝ}

lemma bell_squeeze {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hI : ∀ᶠ j in l, Integrable (f j) volume)
    (hN : ∀ᶠ j in l, ∀ z, 0 ≤ f j z)
    (h : ∀ᵐ z ∂volume, Tendsto (fun j => f j z) l (𝓝 (g z)))
    (hg : ∀ z, g z ≤ bell z) :
    Tendsto (fun j => ∫ z, min (f j z) (bell z)) l (𝓝 (∫ z, g z)) := by
  apply tendsto_integral_filter_of_dominated_convergence bell _ _ bell_int
  · filter_upwards [h] with z hz
    simpa only [min_eq_left (hg z)] using hz.min (tendsto_const_nhds (x := bell z))
  · filter_upwards [hI] with j hj
    exact (hj.inf bell_int).aestronglyMeasurable
  · filter_upwards [hN] with j hj
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hj z) (bell_pos z).le)]
    exact min_le_right ..

lemma spread_trap {f : ℕ → ℝ} (hx : 0 < x) (hf : Test f) :
    (∫ z, min (spread x f z) (bell z)) ≤ expectation x f ∧
    expectation x f ≤ (∫ z, min (spread x f z) (bell z)) +
      (1 - ∫ z, min (densityP x z) (bell z)) := by
  have a := spread_int hx hf
  have b := densityP_int hx
  rw [← spread_integral hx hf]
  have d : Integrable (fun z => min (spread x f z) (bell z)) volume := a.inf bell_int
  have t : Integrable (fun z => min (densityP x z) (bell z)) volume := b.inf bell_int
  constructor
  · exact integral_mono d a fun _ => min_le_left ..
  rw [← densityP_unit hx,← integral_sub b t,← integral_add d (b.sub' t)]
  refine integral_mono a (d.add (b.sub' t)) fun z => ?_
  have e := (spread_bounds hx.le hf z).2
  dsimp
  rcases le_total (spread x f z) (bell z) with r|r
  · rw [min_eq_left r]
    linarith [min_le_left (densityP x z) (bell z)]
  · rw [min_eq_right r,min_eq_right (r.trans e)]
    linarith

lemma spread_limit (hu : Tendsto u l atTop)
    (localP : ∀ z, Tendsto (fun j => densityP (u j) z) l (𝓝 (bell z)))
    {f : ι → ℕ → ℝ} {g : ℝ → ℝ}
    (ht : ∀ᶠ i in l, Test (f i)) (hg : Test g)
    (h : ∀ᵐ z ∂volume, Tendsto (fun j => f j (indexP (u j) z)) l (𝓝 (g z))) :
    Tendsto (fun j => expectation (u j) (f j)) l (𝓝 (∫ z, bell z * g z)) := by
  have pos := hu.eventually (eventually_gt_atTop 0)
  have A := bell_squeeze (f := fun i => spread (u i) (f i))
    (g := fun z => bell z * g z)
    ((pos.and ht).mono fun _ e => spread_int e.1 e.2)
    ((pos.and ht).mono fun _ e z => (spread_bounds e.1.le e.2 z).1)
    (h.mono fun z hz => by simp_rw [spread_eq];exact (localP z).mul hz)
    (fun z => mul_le_of_le_one_right (bell_pos z).le (hg z).2)
  have B := bell_squeeze (f := fun i => densityP (u i)) (g := bell)
    (pos.mono fun _ hi => densityP_int hi)
    (pos.mono fun _ hi z => (spread_bounds hi.le unit_test z).1)
    (.of_forall localP) (fun _ => le_rfl)
  rw [bell_one] at B
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' A
    (by simpa using A.add ((tendsto_const_nhds (x := 1)).sub B))
    ((pos.and ht).mono fun _ e => (spread_trap e.1 e.2).1)
    ((pos.and ht).mono fun _ e => (spread_trap e.1 e.2).2)

end

end Bases
