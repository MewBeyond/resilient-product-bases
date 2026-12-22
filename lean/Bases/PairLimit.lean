import Bases.Flank
import Bases.Heavy
import Bases.NormalGap

/-!
# Nondegenerate pairs and their Gaussian limits

Positive covariance confines the standardized threshold to a compact set.
This is the range where the shared-count normal limit determines the pair.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def excessPair (h : ℕ) (m u : ℝ) := sharedTail h m m u - psi h m^2

lemma excessPair_complement (h : ℕ) (hu : 0 ≤ y) (hy : y ≤ x) :
    excessPair h x y = expectation y (doublePass h (x-y)) - (1-psi h x)^2 := by
  let f := fun i : ℕ => psi (h-i) (x-y)
  have z (i : ℕ) (hi : h ≤ i) : f i = 0 := by simp [f,Nat.sub_eq_zero_of_le hi]
  have d : expectation y (doublePass h (x-y)) = pois h y (doublePass h (x-y)) := by
    refine (capped_hasSum hu _ (h := h) ?_).tsum_eq
    intro i hi
    simp [doublePass,Nat.sub_eq_zero_of_le hi]
  have a : pois h y f = psi h x := by
    rw [pois_short hu le_rfl z]
    simpa only [add_sub_cancel] using (psi_add hu (sub_nonneg.mpr hy) h).symm
  have b : pois h y (fun i => f i*f i) = sharedTail h x x y := by
    rw [pois_short hu le_rfl (fun i u => by rw [z i u,zero_mul])]
    rfl
  have c : doublePass h (x-y) = fun i => 1-2*f i+f i*f i := by
    funext i;unfold f doublePass;ring
  rw [d,c,Law.add,Law.sub,Law.const,Law.mul,a,b,excessPair]
  ring

lemma excessPair_mono (h : ℕ) (x : ℝ) (hu : 0 ≤ y) (hv : y ≤ z) :
    excessPair h x y ≤ excessPair h x z := by
  have k := convex_origin (shared_convex h x) hu hv
  rw [sharedTail_zero,←sq] at k
  have t : 0 ≤ excessPair h x z :=
    (mul_nonneg (hu.trans hv) (sq_nonneg _)).trans (shared_lower x h (hu.trans hv))
  rcases (hu.trans hv).eq_or_lt with e|e
  · rw [show y=z by linarith]
  exact le_of_mul_le_mul_left (k.trans (mul_le_mul_of_nonneg_right hv t)) e

lemma excessPair_marginal (hu : 0 ≤ y) (hy : y ≤ x) (h : ℕ) :
    excessPair h x y ≤ psi h x ∧ excessPair h x y ≤ 1-psi h x := by
  unfold excessPair
  constructor <;> linarith [shared_marginal h hu hy,sq_nonneg (psi h x),sq_nonneg (1-psi h x)]

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma prior_length (hx : 0 ≤ x) (h : ℕ) :
    x * prior x h ≤ √x := by
  have q := shared_lower x h hx
  have y : x * prior x h^2 ≤ 1 := by
    linarith [shared_marginal h hx (le_refl x),psi_le hx h,sq_nonneg (psi h x)]
  exact le_sqrt_of_sq_le (by linarith [mul_le_mul_of_nonneg_left y hx])

lemma scaled_width (hx : 0 < x) (hb : 0 < b) (u : b ≤ psi h x) (v : b ≤ 1-psi h x) :
    (x-h)/√x ∈ Set.Icc (-(1/b)) (1/b) := by
  have q := tangent_prior hx.le h 0
  rw [psi_zero] at q
  have r := prior_right hx.le h
  have e := prior_length hx.le h
  have z := sqrt_pos.mpr hx
  refine ⟨?_,?_⟩
  · rw [le_div_iff₀ z]
    field_simp
    rcases le_total x (h:ℝ) with t|t
    · linarith [mul_le_mul_of_nonpos_left v (sub_nonpos.mpr t)]
    linarith [mul_nonneg (sub_nonneg.mpr t) hb.le]
  rw [div_le_div_iff₀ z hb]
  rcases le_total x (h:ℝ) with t|t
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t) hb.le]
  linarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr t),
    mul_nonneg hx.le (prior_nn 0 hx.le)]

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

open GaussianFlow

lemma stretchBy_ratio (a : 0 < y) (b : y < 1) :
    stretchBy (slopeOf y) = 1/√(1-y) := by
  have d : 0 < 1-y := by linarith
  rw [stretchBy,slopeOf,sq_sqrt (by positivity),show 1+y/(1-y)=1/(1-y) by field_simp; ring,
    sqrt_div zero_le_one,sqrt_one]

theorem pair_asymptotic [l.IsCountablyGenerated] (a : 0 < y) (b : y < 1)
    (h : Tendsto u l atTop)
    (fl : Tendsto (fun i => (u i-(r i:ℝ))/√(u i)) l (𝓝 x))
    (rat : Tendsto (fun i => v i/u i) l (𝓝 y)) :
    Tendsto (fun i => excessPair (r i) (u i) (v i)) l (𝓝 (GaussianFlow.gap y x)) := by
  have d : 0 < 1-y := by linarith
  have t : Tendsto (fun i => (u i-v i)/u i) l (𝓝 (1-y)) := by
    refine (rat.const_sub 1).congr' ?_
    filter_upwards [eventually_pos h] with i hi
    rw [sub_div,div_self hi.ne']
  have j := ratio_grows h rat a
  have k := ratio_grows h t d
  have tr := scaled_roots ((eventually_pos k).mono fun _ hi => hi.le) t
  have s : Tendsto (fun i => (u i-(r i:ℝ))/√(u i-v i)) l
      (𝓝 (stretchBy (slopeOf y)*x)) := by
    rw [stretchBy_ratio a b,one_div,inv_mul_eq_div]
    refine (fl.div tr (sqrt_pos.mpr d).ne').congr' ?_
    filter_upwards [eventually_pos h] with i hi
    rw [Pi.div_apply,div_div_div_cancel_right₀ (sqrt_pos.mpr hi).ne']
  have q : Tendsto (fun i => √(v i)/√(u i-v i)) l (𝓝 (slopeOf y)) := by
    apply scaled_roots ((eventually_pos j).mono fun _ hi => hi.le)
    refine (rat.div t d.ne').congr' ?_
    filter_upwards [eventually_pos h] with i hi
    rw [Pi.div_apply,div_div_div_cancel_right₀ hi.ne']
  refine ((normal_common j k s q).sub ((normal_upper h fl).pow 2)).congr' ?_
  filter_upwards [eventually_pos j,eventually_pos k] with i vi di
  exact (excessPair_complement _ vi.le (sub_pos.mp di).le).symm

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

open GaussianFlow

lemma uniform_shape (hy : 0 < y) (h1 : y < 1) (t : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
      ∀ m : ℝ, R ≤ m → ∀ h : ℕ, (0 < t → psi h m ≤ 1-Phi t + δ) →
        excessPair h m (y*m) ≤ GaussianFlow.ceiling y t + ε := by
  by_contra! h
  have d : ∀ i : ℕ, ∃ m : ℝ, ↑i + 1 ≤ m ∧ ∃ k : ℕ,
      (0 < t → psi k m ≤ 1-Phi t + ((i:ℝ)+1)⁻¹) ∧
      GaussianFlow.ceiling y t + ε < excessPair k m (y*m) :=
    fun i => h ((i:ℝ)+1) ((i:ℝ)+1)⁻¹ (by positivity) (by positivity)
  choose U u H bound vio using d
  have l : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu := tendsto_atTop_mono u l
  have w (i : ℕ) : (U i-H i)/√(U i) ∈ Set.Icc (-(1/ε)) (1/ε) := by
    have a : 0 < U i := lt_of_lt_of_le (by positivity) (u i)
    have b := excessPair_marginal (mul_pos hy a).le (mul_le_of_le_one_left a.le h1.le) (H i)
    exact scaled_width a he (by linarith [ceiling_nn y t,vio i,b.1])
      (by linarith [ceiling_nn y t,vio i,b.2])
  obtain ⟨v,_,f,st,c⟩ := isCompact_Icc.tendsto_subseq w
  have q := st.tendsto_atTop
  have af : Tendsto (U ∘ f) atTop atTop := hu.comp q
  have qf : Tendsto (fun i => (U (f i)-(H (f i):ℝ))/√(U (f i))) atTop (𝓝 v) := c
  have z : Tendsto (fun i => y*U (f i)/U (f i)) atTop (𝓝 y) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_pos af] with i hi
    exact (mul_div_cancel_right₀ y hi.ne').symm
  have a := pair_asymptotic hy h1 (u := U ∘ f) (r := H ∘ f)
    (v := fun i => y*U (f i)) af qf z
  have p : GaussianFlow.ceiling y t + ε ≤ GaussianFlow.gap y v :=
    ge_of_tendsto a (.of_forall fun i => (vio (f i)).le)
  have b : (max 0 t)^2 ≤ v^2 := by
    rcases le_or_gt t 0 with e|e
    · rw [max_eq_left e,zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
    rw [max_eq_right e.le]
    have u1 := normal_upper (r := H ∘ f) af qf
    have u2 := (l.comp q).inv_tendsto_atTop
    have q1 : Phi t-0 ≤ Phi v :=
      le_of_tendsto_of_tendsto (u2.const_sub (Phi t)) u1 (.of_forall fun i => by
        simp only [Pi.inv_apply,Function.comp_apply]
        linarith [bound (f i) e])
    rw [sub_zero] at q1
    exact pow_le_pow_left₀ e.le (Phi_strict.le_iff_le.mp q1) 2
  have g : GaussianFlow.gap y v ≤ GaussianFlow.ceiling y t := flow_order b (sqrt_nonneg _)
  linarith

end

end Bases
