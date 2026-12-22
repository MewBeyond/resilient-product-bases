import Bases.Cyclic

/-!
# Rounding the cyclic factor at the saddle

Choose the cyclic factor on the odd lattice. The rounding error is rapidly
small on the logarithmic scale relevant to the upper envelope.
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

def W (q : ℝ) := saddleRoot (baseLog q)
def model (q : ℝ) := idealD (baseLog q) (W q)
def oddSize (q : ℝ) := 2*⌊(model q-1)/2⌋₊+1

lemma size_odd (q : ℝ) : Odd (oddSize q) := ⟨_,rfl⟩
instance size_nonzero (q : ℝ) : NeZero (oddSize q) := ⟨(size_odd q).pos.ne'⟩

def fineScale (q : ι → ℝ) := fun i => log (baseLog (q i))

lemma base_grow (hu : Tendsto u l atTop) :
    Tendsto (fun i => baseLog (u i)) l atTop :=
  (tendsto_log_atTop.comp hu).const_mul_atTop (by norm_num : (0:ℝ)<2)

lemma W_grow (hu : Tendsto u l atTop) : Tendsto (fun i => W (u i)) l atTop :=
  saddle_grow.comp (base_grow hu)

lemma fine_grow (hu : Tendsto u l atTop) : Tendsto (fineScale u) l atTop :=
  tendsto_log_atTop.comp (base_grow hu)

lemma model_inv (hu : Tendsto u l atTop) :
    Rapid l (fineScale u) (fun i => (model (u i))⁻¹) := by
  have t : Limited l (fun i => W (u i)/fineScale u i) := limited_lim (saddle_div (base_grow hu))
  have b : Rapid l (fineScale u) (fun i => (baseLog (u i))⁻¹) := rapid_log (base_grow hu)
  refine ((b.factor (fine_grow hu) t).factor (fine_grow hu) t).congr (.of_forall fun i => ?_)
  rw [model,idealD,inv_div,div_eq_inv_mul,sq,mul_assoc]

lemma model_grow (hu : Tendsto u l atTop) : Tendsto (fun i => model (u i)) l atTop := by
  apply inv_grow _ (model_inv hu).null
  filter_upwards [eventually_pos (base_grow hu),eventually_pos (W_grow hu)] with i hi he
  unfold model idealD
  positivity

structure Tall (l : Filter ι) (q d : ι → ℝ) : Prop where
  pos : ∀ i, 0 < q i
  grows : Tendsto q l atTop
  d_one : ∀ i, 1 ≤ d i
  near : Limited l (fun i => d i-model (q i))

lemma tall_size (hu : Tendsto u l atTop) (hp : ∀ i, 0 < u i) :
    Tall l u (fun i => oddSize (u i)) := by
  refine ⟨hp,hu,fun _ => ?_,2,by norm_num,?_⟩
  · exact_mod_cast (show 1 ≤ oddSize _ from (size_odd _).pos)
  filter_upwards [(model_grow hu).eventually (eventually_ge_atTop 1)] with i hi
  have e := floor_dist (show 0 ≤ (model (u i)-1)/2 by linarith)
  unfold oddSize
  push_cast
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2])

end

section

variable {ι : Type*} {l : Filter ι} {q d : ι → ℝ}

namespace Tall

variable (a : Tall l q d)
include a

lemma dpos (i : ι) : 0 < d i := zero_lt_one.trans_le (a.d_one i)

lemma accurate : Rapid l (fineScale q) (fun i => d i/model (q i)-1) := by
  refine ((model_inv a.grows).left a.near).congr ?_
  filter_upwards [eventually_pos (model_grow a.grows)] with i hi
  rw [← div_eq_mul_inv,sub_div,div_self hi.ne']

lemma d_grow : Tendsto d l atTop :=
  ratio_grows (model_grow a.grows) a.accurate.near one_pos

lemma inverse : Rapid l (fineScale q) (fun i => (d i)⁻¹) := by
  refine ((model_inv a.grows).right (limited_lim (a.accurate.near.inv₀ one_ne_zero))).congr ?_
  filter_upwards [eventually_pos (model_grow a.grows)] with i hi
  have := a.dpos i
  field_simp

lemma asymptotic_size :
    Tendsto (fun i => d i / (4*baseLog (q i) / (log (baseLog (q i)))^2)) l (𝓝 1) := by
  have h := (a.accurate.near).div ((saddle_ratio (base_grow a.grows) 0).pow 2) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_pos (base_grow a.grows),eventually_pos (W_grow a.grows),
    eventually_pos (fine_grow a.grows)] with i hi he hg
  unfold model idealD
  unfold fineScale at hg
  change d i / (baseLog (q i)/W (q i)^2) / (2*W (q i)/log (baseLog (q i)))^2 = _
  field_simp
  ring

lemma small_log : Limited l (fun i => log (d i) / fineScale q i) := by
  apply limited_of_nonneg (c := 2)
  · filter_upwards [eventually_pos (fine_grow a.grows)] with i hi
    exact div_nonneg (log_nonneg (a.d_one _)) hi.le
  filter_upwards [a.accurate.near.eventually (ge_mem_nhds (show (1:ℝ)<2 by norm_num)),
    (W_grow a.grows).eventually (eventually_ge_atTop 1),eventually_pos (fine_grow a.grows),
    (base_grow a.grows).eventually (eventually_ge_atTop 2)] with i hi he hg hb
  have hp : 0 < model (q i) := by
    unfold model idealD
    have hw : 0 < W (q i) := by linarith
    have ht : 0 < baseLog (q i) := by linarith
    positivity
  rw [div_le_iff₀ hg,show fineScale q i = log (baseLog (q i)) by rfl]
  have v := (div_le_iff₀ hp).mp hi
  have u : model (q i) ≤ baseLog (q i) := by
    unfold model idealD
    exact div_le_self (by linarith) (by nlinarith)
  have z := log_le_log (a.dpos i) (show d i ≤ baseLog (q i)^2 by nlinarith)
  rw [log_pow,Nat.cast_ofNat] at z
  exact z

end Tall

end

section

variable {ι : Type*} {l : Filter ι} {q d : ι → ℝ}

namespace Tall

variable (a : Tall l q d)
include a

lemma d_tiny : Rapid l (fineScale q) (fun i => log (d i)/baseLog (q i)) := by
  refine ((rapid_log (base_grow a.grows)).factor (fine_grow a.grows) a.small_log).congr ?_
  exact .of_forall fun _ => (div_eq_inv_mul ..).symm

lemma q_tiny : Rapid l (fineScale q) (fun i => (q i)⁻¹) := by
  have h : Tendsto (fun i => baseLog (q i)/log (q i)) l (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_pos (tendsto_log_atTop.comp a.grows)] with i hi
    exact (mul_div_cancel_right₀ _ hi.ne').symm
  exact ((rapid_log a.grows).resize (tendsto_log_atTop.comp a.grows) h).log_scale (base_grow a.grows)

lemma small {x : ι → ℝ} (hx : Limited l (fun i => x i/baseLog (q i))) :
    Rapid l (fineScale q) (fun i => x i/q i) := by
  have h : Limited l (fun i => x i/log (q i)) := by
    obtain ⟨b,hb,v⟩ := hx
    refine ⟨b*2,by positivity,?_⟩
    filter_upwards [v] with i hi
    rw [show x i/log (q i) = x i/baseLog (q i)*2 by rw [baseLog];ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right hi zero_le_two
  have f : Tendsto (fun i => fineScale q i / log (q i)) l (𝓝 0) := by
    have j := nconst 2 (log_power_div (base_grow a.grows) 1)
    simp only [pow_one] at j
    refine j.congr fun i => ?_
    dsimp only [fineScale,baseLog];ring
  exact (((rapid_log a.grows).factor (tendsto_log_atTop.comp a.grows) h).resize
    (tendsto_log_atTop.comp a.grows) f).congr (.of_forall fun _ => (div_eq_inv_mul ..).symm)

lemma size_ratio :
    Rapid l (fineScale q) (fun i => (baseLog (q i)+log (d i))/baseLog (q i)-1) := by
  refine a.d_tiny.congr ?_
  filter_upwards [eventually_pos (base_grow a.grows)] with i hi
  rw [add_div,div_self hi.ne'];ring

lemma y_ratio :
    Rapid l (fineScale q) (fun i => idealY (q i) (d i)/baseLog (q i)-1) := by
  refine (a.d_tiny.scale 2).congr ?_
  filter_upwards [eventually_pos (base_grow a.grows)] with i hi
  rw [idealY,add_div,div_self hi.ne'];ring

lemma b_ratio :
    Rapid l (fineScale q) (fun i => idealB (q i) (d i) (W (q i))/baseLog (q i)-1) := by
  have t : Tendsto (fun i => offsetB (W (q i))) l (𝓝 0) := by
    have r := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (W_grow a.grows)
    have u := r.const_add 1
    rw [add_zero] at u
    have v := u.log one_ne_zero
    rw [log_one] at v
    refine v.congr' ?_
    filter_upwards [eventually_pos (W_grow a.grows)] with i hi
    rw [offsetB,add_div,div_self hi.ne']
  refine (a.size_ratio.add ((rapid_log (base_grow a.grows)).left (limited_lim t))).congr ?_
  exact .of_forall fun i => by rw [idealB,← div_eq_mul_inv,add_div];ring

end Tall

end

end Bases
