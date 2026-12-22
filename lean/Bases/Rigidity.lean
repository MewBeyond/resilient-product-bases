import Bases.Ceiling

/-!
# A nonzero marginal forces the sharing ratio

A nonzero critical marginal recovers the normal offset. The lower bound
on the sampling scale then forces the largest possible shared fraction.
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

lemma normal_inverse (hu : Tendsto u l atTop)
    (a : Tendsto (fun i => psi (r i) (u i)) l (𝓝 (1-Phi x))) :
    Tendsto (fun i => (u i-r i)/√(u i)) l (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨w,h1,h2⟩ := exists_between hy
    have b := (cutoff_floor (-w)).comp hu
    rw [Phi_flip] at b
    have d := a.eventually_lt b (by linarith [Phi_strict h2])
    filter_upwards [eventually_pos hu,d] with i hi hd
    apply lt_of_lt_of_le h1
    exact (le_div_iff₀ (sqrt_pos.mpr hi)).mpr (below_floor hi.le hd)
  intro y hy
  have b := (cutoff_floor (-y)).comp hu
  rw [Phi_flip] at b
  have d := b.eventually_lt a (by linarith [Phi_strict hy])
  filter_upwards [eventually_pos hu,d] with i hi hd
  have t : indexP (u i) (-y) < r i := lt_of_not_ge
    (fun h => hd.not_ge (psi_mono hi.le h))
  rw [div_lt_iff₀ (sqrt_pos.mpr hi)]
  have k : u i + √(u i)*(-y) < r i := Nat.lt_of_floor_lt t
  linarith

lemma normal_parameter [l.NeBot] (hu : Tendsto u l atTop) (hx : 0 < x) (hy : x < 1)
    (a : Tendsto (fun i => psi (r i) (u i)) l (𝓝 x)) :
    ∃ t, x=1-Phi t := by
  let d := min x (1-x)/2
  have s : 0 < d := half_pos (lt_min hx (sub_pos.mpr hy))
  have m : d < x := lt_of_lt_of_le (half_lt_self (lt_min hx (sub_pos.mpr hy))) (min_le_left ..)
  have n : d < 1-x := lt_of_lt_of_le (half_lt_self (lt_min hx (sub_pos.mpr hy))) (min_le_right ..)
  let b := 1/d+1
  have b0 : 0 < b := by unfold b; positivity
  have e := (eventually_pos hu).and ((a.eventually (le_mem_nhds m)).and
    ((a.const_sub 1).eventually (le_mem_nhds n)))
  have lower : Phi (-b) ≤ x := by
    by_contra! h
    obtain ⟨i,⟨hi,h1,h2⟩,t⟩ := (e.and (a.eventually_lt ((cutoff_floor (-b)).comp hu) h)).exists
    have v := (scaled_width hi s h1 h2).2
    have z := (le_div_iff₀ (sqrt_pos.mpr hi)).mpr (below_floor hi.le t)
    unfold b at z
    linarith
  have upper : x ≤ Phi b := by
    by_contra! h
    obtain ⟨i,⟨hi,h1,h2⟩,t⟩ := (e.and (((cutoff_floor b).comp hu).eventually_lt a h)).exists
    have v := (scaled_width hi s h1 h2).1
    have q : indexP (u i) b < r i := lt_of_not_ge (fun h => t.not_ge (psi_mono hi.le h))
    have k := Nat.lt_of_floor_lt q
    rw [le_div_iff₀ (sqrt_pos.mpr hi)] at v
    unfold b at k
    linarith [sqrt_pos.mpr hi]
  obtain ⟨t,_,h⟩ := intermediate_value_Icc (show -b ≤ b by linarith)
    Phi_cont.continuousOn (Set.mem_Icc.mpr ⟨lower,upper⟩)
  exact ⟨-t,by rw [Phi_flip,h];ring⟩

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {a β : ℝ}

lemma critical_floor (e : Regime l T) (b : BoundedMean l T) (ha : 1 < a)
    (c : Critical l (fun i => (T i).L) (fun i => (T i).h) a β) :
    ∃ X : ι → ℝ, (∀ᶠ i in l, X i ≤ (T i).x) ∧
      Tendsto (fun i => X i/(T i).h) l (𝓝 a) := by
  obtain ⟨C,hC,r⟩ := b
  let z := -log (2*C+1)
  let x := fun i => criticalX (T i).L (T i).h a z
  have v : Tendsto (fun i => x i-bulkRoot (T i).L (T i).h) l (𝓝 (z/tiltSlope a)) := by
    simp only [x,criticalX,add_sub_cancel_left]
    exact tendsto_const_nhds
  obtain ⟨m,u⟩ := critical_trial ha c e.log_grow v
  rw [show exp (-z) = 2*C+1 by rw [show z = -log (2*C+1) from rfl,neg_neg,exp_log (by positivity)]] at m
  have hh := ratio_grows e.log_grow (critical_ratio c e.log_grow) (barrier_pos ha)
  refine ⟨x,?_, normalized_ratio hh u⟩
  filter_upwards [e.prob,r,m.eventually (lt_mem_nhds (show 2*C < 2*C+1 by linarith)),
    e.prob_null.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hp hu hm hl
  by_contra! h1
  have q := psi_anti (T i).x_nn h1.le (T i).h
  rw [bulk,Play.L_exp] at hm
  have j := hm.trans_le (mul_le_mul_of_nonneg_left q (T i).n_pos.le)
  have s : (1-(T i).p)*(T i).n*psi (T i).h (T i).x ≤ C :=
    (aggregate_lower hp.1).trans (((le_abs_self _).trans hu) : (T i).lam ≤ C)
  nlinarith [mul_lt_mul_of_pos_left j (show 0 < 1-(T i).p by linarith)]

lemma Regime.mu_grow (e : Regime l T) (g : ∀ i, (T i).G) :
    Tendsto (fun i => mu (T i).p (g i)) l atTop :=
  tendsto_atTop_mono' l (e.prob.mono fun i hp => mu_half hp (g i))
    (e.scale_grow.atTop_div_const (by norm_num : (0:ℝ)<2))

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} {β t : ℝ} {g : ∀ i, (T i).G}

lemma share_stretch (hj : 2 ≤ j) : 2*(stretch j-1) = shareCap j := by
  have n : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have a : 0 < (j:ℝ) := by linarith
  have b : 0 < 2*(j:ℝ)-1 := by linarith
  unfold shareCap stretch
  rw [show (1:ℝ)-1/(2*j) = (2*j-1)/(2*j:ℝ) by field_simp]
  field_simp;ring

lemma common_reserve {G : Type} [Group G] [Fintype G] {p : ℝ} (hp : Chance p) (g : G) :
    2*(scale G p - mu p g) ≤ common p g := by
  linarith only [mu_lo hp g,common_exact p g, common_product p g]

lemma share_limit (e : Regime l T) (b : BoundedMean l T) (hj : 2 ≤ j)
    (c : Critical l (fun i => (T i).L) (fun i => (T i).h) (stretch j) β)
    (h : ∀ᶠ i in l, (j:ℝ) ≤ cl (g i))
    (f : Tendsto (fun i => failure (T i).h (T i).p (g i)) l (𝓝 (1-Phi t))) :
    Tendsto (fun i => common (T i).p (g i)/mu (T i).p (g i)) l (𝓝 (shareCap j)) := by
  let u := fun i => mu (T i).p (g i)
  have v := e.mu_grow g
  have w := normal_inverse (r := fun i => (T i).h) v f
  have s : Tendsto (fun i => (T i).h/u i) l (𝓝 1) := by
    refine normalized_ratio (z := -t) v ?_
    simpa only [←neg_div,neg_sub,one_mul] using w.neg
  obtain ⟨X,k,y⟩ := critical_floor e b (stretch_gt (show 1 ≤ j by omega)) c
  have q : Tendsto (fun i => 2*(X i/u i - 1)) l (𝓝 (shareCap j)) := by
    have a := (y.mul s).sub_const 1
    rw [mul_one] at a
    rw [← share_stretch hj]
    refine (a.const_mul 2).congr' ?_
    filter_upwards [e.allowance] with i hi
    have n : 0 < ((T i).h:ℝ) := Nat.cast_pos.mpr hi
    rw [div_mul_div_cancel₀ n.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' q tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_pos v,e.prob,k] with i hi hp hk
    rw [mul_sub,←mul_div_assoc,le_div_iff₀ hi,sub_mul,div_mul_cancel₀ _ hi.ne']
    change X i ≤ scale (T i).G _ at hk
    linarith only [hk,common_reserve hp (g i)]
  filter_upwards [eventually_pos v,e.prob,h] with i hi hp hk
  exact (div_le_iff₀ hi).mpr (class_fraction hp hj hk)

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} {β t : ℝ} {g y : ∀ i, (T i).G}

lemma orbit_locked (e : Regime l T) (hj : 2 ≤ j) (h : ∀ᶠ i in l, (j:ℝ) ≤ cl (g i))
    (z : Tendsto (fun i => common (T i).p (g i)/mu (T i).p (g i)) l (𝓝 (shareCap j))) :
    ∀ᶠ i in l, cl (g i) = j := by
  have w : shareCap (j+1) < shareCap j := by
    unfold shareCap
    have n : (2:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_succ]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  filter_upwards [z.eventually (lt_mem_nhds w),h,eventually_pos (e.mu_grow g),e.prob]
    with i c a u hp
  by_contra d
  have r : ((j+1:ℕ):ℝ) ≤ cl (g i) := by
    have q : (j:ℝ) < cl (g i) := lt_of_le_of_ne a (Ne.symm d)
    rw [cl] at q ⊢
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp q)
  exact (div_le_iff₀ u).mpr (class_fraction hp (by omega) r) |>.not_gt c

lemma critical_pairs [l.IsCountablyGenerated] (e : Regime l T) (b : BoundedMean l T)
    (hj : 2 ≤ j) (c : Critical l (fun i => (T i).L) (fun i => (T i).h) (stretch j) β)
    (h : ∀ᶠ i in l, (j:ℝ) ≤ cl (g i)) (a : ∀ᶠ i in l, y i ∈ peers (g i))
    (f : Tendsto (fun i => failure (T i).h (T i).p (g i)) l (𝓝 (1-Phi t))) (r : Rule) :
    (∀ᶠ i in l, cl (g i) = j) ∧
    Tendsto (fun i => cov ((T i).D r) (g i) (y i)) l (𝓝 (GaussianFlow.gap (shareCap j) t)) := by
  have u := share_limit e b hj c h f
  refine ⟨orbit_locked e hj h u,?_⟩
  have v := e.mu_grow g
  obtain ⟨d,q⟩ := share_domain hj
  have w := pair_asymptotic d q v (normal_inverse (r := fun i => (T i).h) v f) u
  have k : Tendsto (fun i => cov (T i).Q (g i) (y i)) l
      (𝓝 (GaussianFlow.gap (shareCap j) t)) := by
    apply w.congr'
    filter_upwards [e.prob,a] with i hp hy
    exact (coupled_peers hp.1 hy (T i).h).symm
  refine via_diff ?_ k
  rw [Null,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [e.covariance_small he] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi _ _ _

end

end Bases
