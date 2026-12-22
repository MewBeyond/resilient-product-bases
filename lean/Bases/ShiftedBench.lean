import Bases.SurvivalBias

/-!
# Shifted benchmarks at a small fixed positive mean

The shift is held fixed as the order grows. All assertions keep the integer
rounding in the two sampling schemes of prescribed length.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases
namespace Profile

set_option autoImplicit false
set_option maxHeartbeats 650000

open Switch
variable {G : Type} [Group G] [Fintype G]
variable {p : ℝ} {h : ℕ} {A B : Edges G} {S e U K : Finset G}
variable {v : G → ℕ} {i j g : G}

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {a : ℝ} {s : Scheme}

def shiftPlay (s : Scheme) (a : ℝ) (t : Play) :=
  t.auto s ((t.L - log smallMean)/a) 1

lemma smallMean_pos : 0 < smallMean := by norm_num [smallMean]

lemma shifted_regime (large : Tendsto (fun i => (T i).n) l atTop)
    (ha : 0 < a) (s : Scheme) :
    Regime l (fun i => shiftPlay s a (T i)) ∧
    Tendsto (fun i => exp ((T i).L-a*(shiftPlay s a (T i)).x)) l (𝓝 smallMean) := by
  have v : log smallMean ≤ 0 := log_nonpos smallMean_pos.le (by norm_num [smallMean])
  have z : Setup l T (fun i => ((T i).L-log smallMean)/a) (fun _ => 1) := by
    refine ⟨large,1/a,2/a,1,by positivity,by gcongr; norm_num,one_pos,?_⟩
    have w : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp large
    filter_upwards [w.eventually (eventually_ge_atTop 1),
      w.eventually (eventually_ge_atTop (-log smallMean))] with i hi u
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) ha.le,
      div_le_div_of_nonneg_right (by linarith) ha.le,le_rfl,by simpa⟩
  obtain ⟨e,w⟩ := z.auto s
  refine ⟨e,?_⟩
  have q := ((nconst (-a) w).const_add (log smallMean)).rexp
  rw [add_zero,exp_log smallMean_pos] at q
  refine q.congr (fun i => congrArg exp ?_)
  dsimp [shiftPlay]
  rw [mul_sub,neg_mul,neg_mul,mul_div_cancel₀ _ ha.ne']
  ring

def Biased (s : Scheme) (l : Filter ι) (T : ι → Play) :=
  Regime l T ∧ (∀ i, (T i).h = 1 ∧ (T i).s = s) ∧
  Tendsto (fun i => (T i).lam) l (𝓝 smallMean) ∧
  ∀ᶠ i in l, ∀ r : Rule, smallMean/256*((T i).x*(T i).p) ≤ direction s *
    ((T i).classValue-survive ((T i).D r))

theorem bias_template (large : Tendsto (fun i => (T i).n) l atTop)
    (ha : 0 < a) (ub : a ≤ 1)
    (K : ∀ i, Finset (T i).G) (core : ∀ i, CoreLabels (K i) a)
    (gain : ∀ i m p, Matches (T i).G s m p → Scarce (T i).G (K i) p → Gain (K i) s m p) :
    Biased s l (fun i => shiftPlay s a (T i)) := by
  let U i := shiftPlay s a (T i)
  obtain ⟨e,q⟩ := shifted_regime large ha s
  have u : Null l (fun i => 2*exp (-((U i).x/2))) :=
    nconst 2 (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (e.scale_grow.atTop_div_const (by norm_num : (0:ℝ) < 2))))
  have l1 : Tendsto (fun i => weightAt (K i) 1 (U i).p) l (𝓝 smallMean) :=
    tendsto_shift q (e.prob.mono fun i hp => ((core i).compare hp).1) u
  have l2 : Tendsto (fun i => (U i).lam) l (𝓝 smallMean) :=
    tendsto_shift q (e.prob.mono fun i hp => ((core i).compare hp).2) u
  refine ⟨e,fun _ => ⟨rfl,rfl⟩,l2,?_⟩
  obtain ⟨c,D,A,_,_,_,fits⟩ := e.conditions
  filter_upwards [fits,large.eventually (eventually_ge_atTop 4),
    e.scale_grow.eventually (eventually_ge_atTop (10^32)),
    e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000)),
    e.xp_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10^8)),
    l1.eventually (le_mem_nhds (by linarith [smallMean_pos] : smallMean/2 < smallMean)),
    l2.eventually (ge_mem_nhds (by linarith [smallMean_pos] : smallMean < 2*smallMean)),
    q.eventually (ge_mem_nhds (by norm_num [smallMean] : smallMean < 1))]
      with i f n v p t lo top m r
  have y : (T i).L ≤ (U i).x := by
    rw [exp_le_one_iff] at m
    exact (sub_nonpos.mp m).trans (mul_le_of_le_one_left (U i).x_nn ub)
  have d : Scarce (T i).G (K i) (U i).p := ⟨f.2.1,p,n,v,y,t,lo,top⟩
  rw [← Play.surv_Q]
  exact d.bias f.1 (core i) (gain i _ _ f.1 d) r

lemma heis_up : Tendsto (fun k => (host (Heis k)).n) atTop atTop := by
  have a := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  refine (a.const_mul_atTop (by norm_num : (0:ℝ) < 2)).congr ?_
  intro k
  exact (Heis.order k).symm

lemma bill_le (hp : 0 ≤ p) (g : G) :
    scale G p*p/64*failure 1 p g ≤ scale G p*p/32*failure 1 p g :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_nonneg (scale_nn ..) hp)
    (by norm_num) (by norm_num)) (valid_failure hp _ _).1

lemma gain_coin (d : Scarce G K p) (m : ℕ) (u : CoreLabels K (3/4)) :
    Gain K .coin m p := by
  intro g hg r
  rw [show direction .coin = 1 by rfl,one_mul,coin_actual]
  exact (bill_le d.pos.le g).trans (marginal_bonus d.chance (by linarith [d.sml]) r
    (u.free g hg) (u.same g hg).ge)

lemma gain_fixed {ι : Type} [CommGroup ι] [Fintype ι] {U : Finset ι} {m : ℕ}
    (q : Matches ι .uniform m p) (d : Scarce ι U p) (u : ∀ i ∈ U, ∀ x : ι, x*x ≠ i) :
    Gain U .uniform m p := by
  intro g v r
  rw [show direction .uniform = -1 by rfl,neg_one_mul,neg_sub]
  exact (bill_le d.pos.le g).trans (fixed_marginal_gap (G := ι) d.pos d.chance.2
    (q.resolve_left (by decide)).2 (by linarith [d.large]) (by linarith [d.price]) (u g v) r)

lemma gain_word {m : ℕ} (q : Matches G .repeatDraw m p) (d : Scarce G K p)
    (u : CoreLabels K (3/4)) (c : ∀ g ∈ K, Draws.SplitGraph g) : Gain K .repeatDraw m p := by
  intro g v r
  rw [show direction .repeatDraw = 1 by rfl,one_mul]
  exact Draws.word_marginal_gap (c g v) d.pos d.sml (q.resolve_left (by decide)).2
    (by linarith [d.large]) (u.same g v) r

theorem signed_examples (s : Scheme) : ∃ T : ℕ → Play, Biased s atTop T := by
  cases s with
  | coin =>
    refine ⟨_,bias_template heis_up (by norm_num : (0:ℝ)<3/4)
      (by norm_num) Heis.active Heis.core ?_⟩
    exact fun k m _ _ d => gain_coin d m (Heis.core k)
  | uniform =>
    have u : Tendsto (fun k => (host (Cube k)).n) atTop atTop := by
      refine (fq_grow 2).congr fun i => ?_
      exact congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (Multiplicative.ofAdd (α := fq 2 i)))
    refine ⟨_,bias_template u (by norm_num : (0:ℝ)<1/2) (by norm_num)
      cubeLabels cube_core ?_⟩
    exact fun k _ _ q d => gain_fixed (ι := Cube k) q d (cube_free k)
  | repeatDraw =>
    refine ⟨_,bias_template heis_up (by norm_num : (0:ℝ)<3/4)
      (by norm_num) Heis.active Heis.core ?_⟩
    exact fun k _ _ q d => gain_word q d (Heis.core k) (fun _ h => Heis.graph h)

end Profile
end Bases
