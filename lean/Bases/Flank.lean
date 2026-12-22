import Bases.Barrier

/-!
# Marginal bounds at criticality

Compare every label above a prescribed class size to the smallest possible
mean and pass that tail through the one-dimensional normal limit.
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

variable {H : ι → ℕ} {L X : ι → ℝ}

lemma at_flank (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (e : Tendsto (fun i => (u i-(H i:ℝ))/√(H i:ℝ)) l (𝓝 x)) :
    Tendsto u l atTop ∧ Tendsto (fun i => (u i-H i)/√(u i)) l (𝓝 x) := by
  have t := swap_scale hh e
  have v := t.neg
  simp only [← neg_div,neg_sub,neg_neg] at v
  exact ⟨ratio_grows hh (scale_ratio hh e) one_pos,v⟩

lemma divide_flank (ha : 0 < a)
    (e : Tendsto (fun i => (X i-a*H i)/√(H i:ℝ)) l (𝓝 (a*x))) :
    Tendsto (fun i => (X i/a-H i)/√(H i:ℝ)) l (𝓝 x) := by
  have t := e.div_const a
  rw [mul_div_cancel_left₀ _ ha.ne'] at t
  refine t.congr fun i => ?_
  rw [div_right_comm,sub_div,mul_div_cancel_left₀ _ ha.ne']

lemma normal_pass [l.IsCountablyGenerated] (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (e : Tendsto (fun i => (u i-(H i:ℝ))/√(H i:ℝ)) l (𝓝 x)) :
    Tendsto (fun i => 1-psi (H i) (u i)) l (𝓝 (Phi x)) := by
  obtain ⟨u,v⟩ := at_flank hh e
  exact normal_upper u v

lemma small_noise (hu : Tendsto u l atTop) (h : Null l v) :
    Null l (fun i => v i/√(u i)) := h.div_atTop (to_sqrt hu)

lemma normal_fail [l.IsCountablyGenerated] (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (e : Tendsto (fun i => (u i-(H i:ℝ))/√(H i:ℝ)) l (𝓝 x)) :
    Tendsto (fun i => psi (H i) (u i)) l (𝓝 (1-Phi x)) := by
  simpa only [sub_sub_cancel] using (normal_pass hh e).const_sub 1

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {H : ι → ℕ} {L X : ι → ℝ}

lemma scaled_roots (hu : ∀ᶠ i in l, 0 ≤ u i)
    (h : Tendsto (fun i => u i/v i) l (𝓝 x)) :
    Tendsto (fun i => √(u i)/√(v i)) l (𝓝 (√x)) := by
  apply h.sqrt.congr'
  filter_upwards [hu] with i hi
  rw [sqrt_div hi]

lemma pair_limit [l.IsCountablyGenerated] (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (e : Tendsto (fun i => (u i-(H i:ℝ))/√(H i:ℝ)) l (𝓝 x))
    (r : Tendsto (fun i => v i/(H i:ℝ)) l (𝓝 (2/3))) :
    Tendsto (fun i => expectation (v i) (doublePass (H i) (u i-v i))) l (𝓝 (Phi2 x)) := by
  have s := scale_ratio hh e
  have t : Tendsto (fun i => (u i - v i)/H i) l (𝓝 (1/3)) := by
    simp only [sub_div]
    simpa only [show (1:ℝ)-2/3=1/3 by norm_num] using s.sub r
  have a := ratio_grows hh r (by norm_num)
  have b := ratio_grows hh t (by norm_num)
  apply normal_common a b
  · have k := scaled_roots ((eventually_pos b).mono fun _ hi => hi.le) t
    have h := e.div k (by positivity)
    rw [sqrt_div zero_le_one,sqrt_one,one_div,div_inv_eq_mul,mul_comm] at h
    apply h.congr'
    filter_upwards [eventually_pos hh] with i hi
    rw [Pi.div_apply,div_div_div_cancel_right₀ (sqrt_pos.mpr hi).ne']
  · apply scaled_roots ((eventually_pos a).mono fun _ hi => hi.le)
    have q := r.div t (by norm_num)
    rw [show (2:ℝ)/3/(1/3) = 2 by norm_num] at q
    apply q.congr'
    filter_upwards [eventually_pos hh] with i hi
    rw [Pi.div_apply,div_div_div_cancel_right₀ hi.ne']

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} {β : ℝ}

theorem critical_upper [l.IsCountablyGenerated] (e : Regime l T) (t : BoundedMean l T)
    (hj : 1 ≤ j)
    (c : Critical l (fun i => (T i).L) (fun i => (T i).h) (stretch j) β)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ g : (T i).G, (j:ℝ) ≤ cl g →
      failure (T i).h (T i).p g < 1-Phi (normalShift (stretch j) β)+ε := by
  obtain ⟨C,hC,u⟩ := t
  let z := -log (2*C+1)
  let a := stretch j
  let x := fun i => criticalX (T i).L (T i).h a z
  have h := stretch_gt hj
  have v : Tendsto (fun i => x i-bulkRoot (T i).L (T i).h) l (𝓝 (z/tiltSlope a)) := by
    simp only [x,criticalX,add_sub_cancel_left]
    exact tendsto_const_nhds
  obtain ⟨m,b⟩ := critical_trial h c e.log_grow v
  rw [show exp (-z) = 2*C+1 by rw [show z = -log (2*C+1) from rfl,neg_neg,exp_log (by positivity)]] at m
  have hh := ratio_grows e.log_grow (critical_ratio c e.log_grow) (barrier_pos h)
  have p := zero_lt_one.trans h
  have k := normal_fail hh (divide_flank p b)
  filter_upwards [e.prob,u,k.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),
    m.eventually (lt_mem_nhds (show 2*C < 2*C+1 by linarith)),
    e.prob_null.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_pos (ratio_grows hh (normalized_ratio hh b) p)] with i hp hu hy hm hl hx
  intro g hg
  have f : x i ≤ (T i).x := by
    by_contra! h1
    have q := psi_anti (T i).x_nn h1.le (T i).h
    rw [bulk,Play.L_exp] at hm
    have r := hm.trans_le (mul_le_mul_of_nonneg_left q (T i).n_pos.le)
    have s : (1-(T i).p)*(T i).n*psi (T i).h (T i).x ≤ C :=
      (aggregate_lower hp.1).trans (((le_abs_self _).trans hu) : (T i).lam ≤ C)
    nlinarith [mul_lt_mul_of_pos_left r (show 0 < 1-(T i).p by linarith)]
  apply lt_of_le_of_lt _ hy
  exact psi_anti (div_nonneg hx.le p.le)
    ((div_le_div_of_nonneg_right f p.le).trans (class_mu hp g hj hg)) _

end

end Bases
