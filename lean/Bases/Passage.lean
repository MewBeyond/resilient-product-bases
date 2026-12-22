import Bases.Classes
import Bases.Quadrant

/-!
# From shared Poisson counts to normal survival

Condition on the common Poisson mark. Its standardized fluctuations change
both conditional thresholds by the same amount.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma safe_flag (m v : ℕ) : flag (m ≤ v) = 1 - flag (v < m) := by
  rw [← flag_not,not_lt]

lemma safe_adjoin (a h i : ℕ) : flag (h ≤ i+a) = 1 - flag (a < h-i) := by
  rw [← flag_not]
  exact congrArg flag (propext (by omega))

lemma clear_one (hp : 0 ≤ p) (h : ℕ) (g : G) :
    clear (reference G h p) {g} = 1 - failure h p g := by
  rw [← reference_marg hp h g,clear,marg_bit]
  have t (S : Finset G) : flag (Disjoint S {g}) = 1 - bit g S := by
    simp [disjoint_right,bit,← flag_not]
  simp_rw [t,Law.sub,Law.const]

def doublePass (h : ℕ) (v : ℝ) (i : ℕ) := (1 - psi (h-i) v)^2

lemma double_test {v : ℝ} (hv : 0 ≤ v) (h : ℕ) : Test (doublePass h v) := by
  intro i
  have t := psi_chance hv (h-i)
  exact ⟨sq_nonneg _,pow_le_one₀ (sub_nonneg.mpr t.2) (sub_le_self _ t.1)⟩

omit [Fintype G] [Group G] in
lemma pass_formula {m u : ℝ} (hu : 0 ≤ u) (hm : u ≤ m) (t : g ≠ y) (h : ℕ) :
    pairLaw h g y m m u (safe {g,y} h) = expectation u (doublePass h (m-u)) := by
  let f (i a : ℕ) := 1 - flag (a < h-i)
  have v (i j k : ℕ) :
      safe {g,y} h (mask {g,y} i + (mask {g} j + mask {y} k)) = f i j*f i k := by
    simp only [safe,mem_insert,mem_singleton]
    simp [mask,t,t.symm,flag_and,safe_adjoin,f]
  have e (i : ℕ) : pois h (m-u) (f i) = 1 - psi (h-i) (m-u) := by
    unfold f
    rw [Law.sub,Law.const,pois_low (sub_nonneg.mpr hm) (Nat.sub_le _ _)]
  simp only [pairLaw,mark,Law.conv,Law.map_apply]
  simp_rw [v,Law.mul,Law.mulR,e,← sq]
  exact (capped_hasSum hu (doublePass h (m-u))
    (h := h) (fun i hi => by simp [doublePass,Nat.sub_eq_zero_of_le hi])).tsum_eq.symm

lemma clear_two (hp : 0 ≤ p) (a : y ∈ peers g) (h : ℕ) :
    clear (reference G h p) {g,y} =
      expectation (common p g) (doublePass h (mu p g-common p g)) := by
  rw [reference,clear_map,coupled_pair hp _ _ _ _ (safe_stable _ _),mu_orbit (mem_peers.mp a).2]
  have e : overlap p g y = common p g := shared_sum a p
  rw [e]
  exact pass_formula (common_nn p g) (e ▸ overlap_le hp g y) (mem_peers.mp a).1.symm h

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℝ}

variable {r k' : ι → ℕ} {m' v : ι → ℝ}

lemma normal_upper (hu : Tendsto u l atTop)
    (e : Tendsto (fun i => (u i-r i)/√(u i)) l (𝓝 a)) :
    Tendsto (fun i => 1-psi (r i) (u i)) l (𝓝 (Phi a)) := by
  have t : Tendsto (fun i => ((r i:ℝ)-u i)/√(u i)) l (𝓝 (-a)) := by
    simp_rw [← neg_sub (u _) (_:ℝ),neg_div]
    exact e.neg
  simpa [Phi_flip] using (normal_lower hu t).const_sub 1

lemma normal_offset (hu : Tendsto u l atTop)
    (e : Tendsto (fun i => (u i-((r i:ℝ)-k' i))/√(u i)) l (𝓝 a)) :
    Tendsto (fun i => 1-psi (r i-k' i) (u i)) l (𝓝 (Phi a)) := by
  apply normal_upper hu
  have t := e.neg
  simp only [← neg_div,neg_sub] at t
  have g := ratio_grows hu (scale_ratio (v := fun i => (r i:ℝ)-k' i) hu t) one_pos
  refine e.congr' ?_
  filter_upwards [eventually_pos g] with i hi
  rw [Nat.cast_sub (Nat.cast_le.mp (sub_pos.mp hi).le)]

lemma normal_common (hu : Tendsto u l atTop)
    (hv : Tendsto (fun i => m' i-u i) l atTop)
    (ha : Tendsto (fun i => (m' i-r i)/√(m' i-u i)) l (𝓝 a))
    (hb : Tendsto (fun i => √(u i)/√(m' i-u i)) l (𝓝 b)) :
    Tendsto (fun i => expectation (u i) (doublePass (r i) (m' i-u i))) l (𝓝 (bivar a b)) := by
  have t (z : ℝ) :
      Tendsto (fun i => ((m' i-u i)-((r i:ℝ)-indexP (u i) z))/√(m' i-u i)) l
        (𝓝 (a+b*z)) := by
    refine (ha.add (hb.mul (index_scale hu z))).congr' ?_
    filter_upwards [eventually_pos hu,eventually_pos hv] with i h v
    field_simp
    ring
  exact normal_tests (f := fun i => doublePass (r i) (m' i-u i))
    (g := fun z => Phi (a+b*z)^2) hu
    ((eventually_pos hv).mono fun i e => double_test e.le _)
    (fun z => ⟨sq_nonneg _,pow_le_one₀ (Phi_range _).1 (Phi_range _).2⟩)
    (.of_forall fun z => (normal_offset (k' := fun i => indexP (u i) z) hv (t z)).pow 2)

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma bell_diff (z : ℝ) : HasDerivAt bell (-(z*bell z)) z := by
  refine (((((hasDerivAt_id' z).pow 2).const_mul (-(1/2:ℝ))).exp).div_const
    (√(2*π))).congr_deriv ?_
  norm_num [bell]
  ring

lemma bell_first : Integrable (fun z => z*bell z) volume := by
  simp_rw [bell,← mul_div_assoc]
  exact (integrable_mul_exp_neg_mul_sq (by norm_num)).div_const _

lemma bell_second : Integrable (fun z => z^2*bell z) volume := by
  simp_rw [bell,← mul_div_assoc]
  have v := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (-1:ℝ) < ((2:ℕ):ℝ))
  simp only [rpow_natCast] at v
  exact v.div_const _

lemma bell_centered : ∫ z, z*bell z = 0 := by
  have h := integral_neg_eq_self (fun z => z*bell z) volume
  simp only [bell_neg,neg_mul,integral_neg] at h
  linarith

lemma bell_variance : ∫ z, z^2*bell z = 1 := by
  have a : Integrable (fun z => z * (-(z*bell z))) volume := by
    simpa only [mul_neg,← mul_assoc,← sq] using bell_second.neg
  have t := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => x)
    (u' := fun _ => 1) (v := bell) (v' := fun z => -(z*bell z)) (hasDerivAt_id' ·)
    bell_diff a (bell_int.const_mul 1) bell_first
  simp only [mul_neg,← mul_assoc,← sq,integral_neg,one_mul,bell_one,neg_inj] at t
  exact t

def gauss (f : ℝ → ℝ) := ∫ z, f z * bell z

lemma gauss_const (c : ℝ) : gauss (fun _ => c) = c := by
  rw [gauss,integral_const_mul,bell_one,mul_one]

lemma gauss_mul (f : ℝ → ℝ) (c : ℝ) : gauss (fun z => c * f z) = c * gauss f := by
  simp only [gauss,mul_assoc,integral_const_mul]

lemma gauss_poly (a b c : ℝ) : gauss (fun z => a*z^2+b*z+c) = a+c := by
  unfold gauss
  simp only [add_mul,mul_assoc]
  have h : Integrable (fun z => a*(z^2*bell z) + b*(z*bell z)) volume :=
    (bell_second.const_mul a).add (bell_first.const_mul b)
  rw [integral_add h
      (bell_int.const_mul c),
    integral_add (bell_second.const_mul a) (bell_first.const_mul b),integral_const_mul,
    integral_const_mul,integral_const_mul,bell_one,bell_centered,bell_variance]
  ring

end

section

open MeasureTheory
open scoped ENNReal

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def mixNormal (z x : ℝ) := (x-√2*z)/√3

lemma normal_pair_first (z : ℝ) :
    gauss (mixNormal z) = -√2*z / √3 := by
  convert gauss_poly 0 (1/√3) (-√2*z/√3) using 1
  · congr 1; ext x; unfold mixNormal;ring
  · ring

lemma normal_pair_second (z : ℝ) :
    gauss (fun x => mixNormal z x ^ 2) = 1/3 + (2/3)*z^2 := by
  convert gauss_poly (1/3) (-2*√2*z/3) ((2/3)*z^2) using 1
  congr 1
  ext x
  unfold mixNormal
  rw [div_pow,sq_sqrt (by norm_num),sub_sq,mul_pow,sq_sqrt (by norm_num)]
  ring

lemma normal_standard :
    (gauss fun z => gauss (mixNormal z)) = 0 ∧
    (gauss fun z => gauss (fun x => mixNormal z x ^ 2)) = 1 := by
  simp_rw [normal_pair_first,normal_pair_second]
  constructor
  · convert gauss_poly 0 (-√2/√3) 0 using 1
    · congr 1; ext; ring
    · ring
  · convert gauss_poly (2/3) 0 (1/3) using 1
    · congr 1; ext; ring
    · norm_num

theorem normal_covariance :
    (gauss fun z => gauss fun x => gauss fun y => mixNormal z x * mixNormal z y) = 2/3 := by
  have t (z x : ℝ) : (gauss fun y => mixNormal z x * mixNormal z y) =
      mixNormal z x * gauss (mixNormal z) := gauss_mul ..
  have u (z : ℝ) : (gauss fun x => mixNormal z x * gauss (mixNormal z)) = (2/3)*z^2 := by
    simp_rw [mul_comm _ (gauss _),gauss_mul,normal_pair_first]
    rw [← sq,div_pow,sq_sqrt (by norm_num),mul_pow,neg_sq,sq_sqrt (by norm_num)]
    ring
  simp_rw [t,u,gauss_mul]
  rw [show gauss (fun z => z^2) = 1 from bell_variance,mul_one]

lemma mix_cdf (z t : ℝ) :
    (gauss fun x => flag (mixNormal z x ≤ t)) = Phi (√3*t+√2*z) := by
  rw [gauss,Phi,← integral_indicator measurableSet_Iic]
  have i (x : ℝ) : mixNormal z x ≤ t ↔ x ≤ √3*t+√2*z := by
    rw [mixNormal,div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  simp [Set.indicator,i,flag]

theorem normal_pair_cdf (t : ℝ) :
    (gauss fun z => gauss fun x => gauss fun y =>
      flag (mixNormal z x ≤ t ∧ mixNormal z y ≤ t)) = Phi2 t := by
  have u (z : ℝ) : (gauss fun x => gauss fun y =>
      flag (mixNormal z x ≤ t ∧ mixNormal z y ≤ t)) = Phi (√3*t+√2*z)^2 := by
    simp_rw [flag_and,gauss_mul,mix_cdf]
    simp_rw [mul_comm _ (Phi _),gauss_mul,mix_cdf,sq]
  simp_rw [u]
  unfold Phi2 bivar gauss
  simp only [mul_comm (bell _)]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma cutoff_floor (b : ℝ) :
    Tendsto (fun x => psi (indexP x b) x) atTop (𝓝 (Phi b)) :=
  normal_lower tendsto_id (index_scale tendsto_id b)

lemma below_floor {x b : ℝ} (hx : 0 ≤ x) (e : psi h x < psi (indexP x (-b)) x) :
    b*√x ≤ x-h := by
  by_contra! t
  have a : indexP x (-b) ≤ h := Nat.floor_le_of_le (by linarith)
  exact e.not_ge (psi_mono hx a)

lemma light_given (hp : Chance p) (hh : 1 ≤ h) {b ε : ℝ} (hb : 0 ≤ b) (he : 0 < ε)
    (t : 22 ≤ ε*b^2) (hm : 0 < mu p g)
    (u : failure h p g < psi (indexP (mu p g) (-b)) (mu p g)) :
    row (reference G h p) g ≤ ε * marg (reference G h p) g := by
  obtain _|a := h
  · omega
  rw [reference_marg hp.1]
  have d := below_floor hm.le u
  rw [Nat.cast_succ] at d
  have n : 0 ≤ b * √(mu p g) := mul_nonneg hb (sqrt_nonneg _)
  have ha : (a:ℝ) ≤ mu p g := by linarith
  have hq := pow_le_pow_left₀ n (show b*√(mu p g) ≤ mu p g-a by linarith) 2
  rw [mul_pow,sq_sqrt hm.le] at hq
  have h1 : 22 * mu p g ≤ ε*(mu p g-a)^2 := by
    linarith [mul_le_mul_of_nonneg_left hq he.le,mul_le_mul_of_nonneg_right t hm.le]
  apply le_of_mul_le_mul_left _ (show 0 < (mu p g-a)^2 by
    exact sq_pos_of_pos (by linarith))
  exact (row_decay hp ha).trans (by
    linarith [mul_le_mul_of_nonneg_right h1 (valid_failure hp.1 (a+1) g).1])

theorem light_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧
      ∀ (G : Type) [Group G] [Fintype G] (p : ℝ) (h : ℕ), Chance p → 1 ≤ h → R ≤ scale G p →
      ∀ g, marg (reference G h p) g ≤ δ → row (reference G h p) g ≤ ε*marg (reference G h p) g := by
  let b := √(22/ε)
  have a := Phi_pos (-b)
  obtain ⟨w,hw⟩ := eventually_atTop.mp ((cutoff_floor (-b)).eventually
    (lt_mem_nhds (show Phi (-b)/2 < Phi (-b) by linarith)))
  refine ⟨Phi (-b)/2, 2*max 1 w, by linarith,by positivity,?_⟩
  intro G _ _ p h hp hh ht g hg
  have h1 := mu_half hp g
  have h2 := le_max_left (1:ℝ) w
  rw [reference_marg hp.1] at hg
  exact light_given hp hh (sqrt_nonneg _) he (by
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ he.ne'])
    (by linarith) (hg.trans_lt (hw _ (by linarith [le_max_right (1:ℝ) w])))

end

end Bases
