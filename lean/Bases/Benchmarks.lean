import Bases.CoinPeak

/-!
# Reducing sharpness to a signed marginal error

A witness needs a signed marginal discrepancy on a screened block with
bounded intensity. A common argument turns that into a lower bound for variation.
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

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

structure CoreLabels (K : Finset G) (a : ℝ) : Prop where
  half : 1/2 ≤ a
  tiny : Kᶜ.card ≤ 2
  free : ∀ y ∈ K, rt y = 0
  same : ∀ y ∈ K, rate y = a

lemma CoreLabels.compare (v : CoreLabels K a) (hp : Chance p) :
    |exp (logN G-a*scale G p) - ∑ y ∈ K, failure 1 p y| ≤ 2*exp (-(scale G p/2)) ∧
    |exp (logN G-a*scale G p) - intensity G 1 p| ≤ 2*exp (-(scale G p/2)) := by
  let Y := exp (logN G-a*scale G p)
  let b := exp (-(scale G p/2))
  have w : Y - (∑ y ∈ K, failure 1 p y) = Kᶜ.card * exp (-(a*scale G p)) := by
    have e : ∀ y ∈ K, failure 1 p y = exp (-(a*scale G p)) := by
      intro y hy
      simp [failure,psi_one,mu,v.free y hy,v.same y hy]
    dsimp [Y]
    rw [Finset.sum_congr rfl e,sum_const,nsmul_eq_mul,sub_eq_add_neg (logN G),exp_add,
      logN,exp_log (order_pos G)]
    unfold orderR
    conv_lhs => lhs; lhs; rw [←card_compl_add_card K, Nat.cast_add]
    ring
  have u : (Kᶜ.card : ℝ) ≤ 2 := by exact_mod_cast v.tiny
  have h : exp (-(a*scale G p)) ≤ b := by
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right v.half (scale_nn G p)]
  have l : |Y - ∑ y ∈ K, failure 1 p y| ≤ 2*b := by
    rw [w, abs_of_nonneg (by positivity)]
    exact mul_le_mul u h (exp_pos _).le (by norm_num)
  refine ⟨l,?_⟩
  change |Y - ∑ y : G, failure 1 p y| ≤ 2*b
  rw [←sum_add_sum_compl K]
  have j := sum_le_card_nsmul Kᶜ (failure 1 p) b (by
    intro g _
    rw [failure, psi_one]
    apply exp_le_exp.mpr
    linarith [mu_lo hp g,mul_le_mul_of_nonneg_right (rate_range g).1 (scale_nn G p)])
  rw [nsmul_eq_mul] at j
  apply abs_le.mpr
  constructor
  · linarith [j.trans (mul_le_mul_of_nonneg_right u (exp_pos _).le),
      show 0 ≤ Y - ∑ y ∈ K, failure 1 p y by rw [w]; positivity]
  · linarith [(abs_le.mp l).2, sum_nonneg (s := Kᶜ) (fun i _ => (valid_failure hp.1 1 i).1)]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def Optimal (l : Filter ι) (T : ι → Play) : Prop :=
  Regime l T ∧ Tendsto (fun i => (T i).lam) l (𝓝 1) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l, ∀ r : Rule,
    c*((T i).x*(T i).p) ≤ TV ((T i).D r) (T i).Q ∧
    TV ((T i).D r) (T i).Q ≤ C*((T i).x*(T i).p)

lemma peak_optimal : Optimal atTop peak := by
  simpa only [Optimal,peak_scale] using coin_optimal

def Play.bench (T : Play) (s : Scheme) (a : ℝ) := T.auto s (T.L/a) 1

variable {a : ℝ} {K : ∀ i, Finset (T i).G} {s : Scheme}

lemma bench_regime (large : Tendsto (fun i => (T i).n) l atTop) (ha : 0 < a) (s : Scheme) :
    Regime l (fun i => (T i).bench s a) ∧
    Tendsto (fun i => exp ((T i).L - a*((T i).bench s a).x)) l (𝓝 1) := by
  have b : Setup l T (fun i => (T i).L/a) (fun _ => 1) := by
    refine ⟨large,1/a,1/a+1,1,by positivity,by linarith,one_pos,?_⟩
    have w : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
    filter_upwards [w.eventually (eventually_ge_atTop 1)] with i hi
    refine ⟨le_of_eq (by ring),?_,le_rfl,by simpa⟩
    rw [add_mul,one_mul,show 1/a*(T i).L=(T i).L/a by ring]
    linarith
  have d := b.auto s
  refine ⟨d.1,?_⟩
  have z := (nconst (-a) d.2).rexp
  rw [exp_zero] at z
  refine z.congr (fun i => congrArg exp ?_)
  dsimp [Play.bench]
  rw [mul_sub,neg_mul,neg_mul,mul_div_cancel₀ _ ha.ne']
  ring

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {a : ℝ} {K : ∀ i, Finset (T i).G} {s : Scheme}

lemma bench_optimal (large : Tendsto (fun i => (T i).n) l atTop) (ha : 0 < a)
    (core : ∀ i, CoreLabels (K i) a)
    (dev : ∀ i m p, Matches (T i).G s m p → 0 < p → p ≤ 1/10000 →
      32 ≤ scale (T i).G p → scale (T i).G p*p ≤ 1 →
      1/2 ≤ ∑ g ∈ K i, failure 1 p g → ∀ r : Rule, scale (T i).G p*p/128 ≤
      |∑ g ∈ K i, (marg (actual (T i).G r s m 1 p) g - marg (reference (T i).G 1 p) g)|) :
    Optimal l (fun i => (T i).bench s a) := by
  let U i := (T i).bench s a
  obtain ⟨e,q⟩ := bench_regime large ha s
  have u : Null l (fun i => 2*exp (-((U i).x/2))) :=
    nconst 2 (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (e.scale_grow.atTop_div_const (by norm_num : (0:ℝ) < 2))))
  have l1 : Tendsto (fun i => ∑ g ∈ K i, failure 1 (U i).p g) l (𝓝 1) :=
    tendsto_shift q (e.prob.mono fun i hp => ((core i).compare hp).1) u
  have l2 : Tendsto (fun i => (U i).lam) l (𝓝 1) :=
    tendsto_shift q (e.prob.mono fun i hp => ((core i).compare hp).2) u
  have b : BoundedMean l U := limited_of_nonneg e.nonneg
    (l2.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)))
  obtain ⟨C,hC,up⟩ := e.labelled_rate b
  refine ⟨e,l2,dimRay/256,C,by exact div_pos dimRay_pos (by norm_num),hC,?_⟩
  obtain ⟨c,D,A,_,_,_,fits⟩ := e.conditions
  filter_upwards [up,fits,large.eventually (eventually_ge_atTop 4),
    e.scale_grow.eventually (eventually_ge_atTop 32),
    e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000)),
    e.xp_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (e.price_null 4).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    l1.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    l1.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with i hi f n x p sm t lo top r
  have w := dev i _ _ f.1 f.2.1 p x sm lo r
  exact ⟨sample_detector f.2.1 (p.trans (by norm_num)) n (le_trans (by norm_num) x)
    f.1 (core i).free top t w,hi r⟩

end

end Bases
