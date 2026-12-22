import Bases.Raising
import Bases.Rigidity

/-!
# The complete critical locus for pairs

A high sampling scale realizes the zero point. The converse and the lamp
construction characterize all remaining marginal and covariance limits.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} {β f : ℝ} {g y : ∀ i, (T i).G}

lemma null_pair {r : Rule}
    (t : Null l (fun i => marg ((T i).D r) (g i))) (y : ∀ i, (T i).G) :
    Null l (fun i => cov ((T i).D r) (g i) (y i)) := by
  refine tendsto_shift (u := fun _ => 0) tendsto_const_nhds ?_ t
  filter_upwards with i
  let P := (T i).D r
  let v := g i
  let w := y i
  have u : joint P {v,w} ≤ marg P v := joint_mono P (singleton_subset_iff.mpr (mem_insert_self ..))
  have b := mul_le_of_le_one_right (marg_chance P v).1 (marg_chance P w).2
  change |0-cov P v w| ≤ marg P v
  unfold cov
  exact abs_le.mpr (by constructor <;> linarith [(joint_chance P {v,w}).1, mul_nonneg (marg_chance P v).1 (marg_chance P w).1])

theorem critical_locus [l.IsCountablyGenerated] [l.NeBot] (e : Regime l T)
    (b : BoundedMean l T) (hj : 2 ≤ j)
    (c : Critical l (fun i => (T i).L) (fun i => (T i).h) (stretch j) β)
    (h : ∀ᶠ i in l, (j:ℝ) ≤ cl (g i)) (a : ∀ᶠ i in l, y i ∈ peers (g i))
    (r : Rule) (v : Tendsto (fun i => marg ((T i).D r) (g i)) l (𝓝 f)) :
    (f = 0 ∧ Null l (fun i => cov ((T i).D r) (g i) (y i))) ∨
    ∃ t, normalShift (stretch j) β ≤ t ∧ f = 1-Phi t ∧ (∀ᶠ i in l, cl (g i) = j) ∧
      Tendsto (fun i => cov ((T i).D r) (g i) (y i)) l (𝓝 (GaussianFlow.gap (shareCap j) t)) := by
  have q := ge_of_tendsto v (.of_forall fun i => (marg_chance _ _).1)
  rcases q.eq_or_lt with d|d
  · subst f; exact Or.inl ⟨rfl,null_pair v y⟩
  right
  have w : Tendsto (fun i => failure (T i).h (T i).p (g i)) l (𝓝 f) := by
    refine tendsto_shift v ?_ (e.labelled b r)
    filter_upwards [e.prob] with i hi
    rw [←reference_marg hi.1]
    exact Test.bound (f := contains {g i}) (fun S => ⟨flag_nn _,flag_le _⟩) _ _
  have u : f ≤ 1-Phi (normalShift (stretch j) β) := by
    apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto w
    filter_upwards [h,critical_upper e b (show 1 ≤ j by omega) c he] with i i1 i2
    exact (i2 _ i1).le
  obtain ⟨t,ht⟩ := normal_parameter (r := fun i => (T i).h) (e.mu_grow g) d
    (by linarith [Phi_pos (normalShift (stretch j) β)] : f<1) w
  rw [ht] at w
  exact ⟨t,Phi_strict.le_iff_le.mp (by linarith),ht,critical_pairs e b hj c h a w r⟩

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} {β a : ℝ} {H : ι → ℕ}

def flood (T : ι → Play) (H : ι → ℕ) (s : Scheme) :=
  experiments T H (fun i => 4*H i + 12*(T i).L) s

lemma flood_result (ha : 1 < a) (p : Tendsto (fun i => (T i).n) l atTop)
    (h : Critical l (fun i => (T i).L) H a β) (s : Scheme) :
    let U := flood T H s
    Regime l U ∧ BoundedMean l U ∧ ∀ r : Rule, ∀ g : ∀ i, (U i).G,
      Null l (fun i => marg ((U i).D r) (g i)) := by
  intro U
  have g : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp p
  have z := barrier_pos ha
  have v := critical_ratio h g
  have n := ratio_grows g v z
  let X := fun i => 4*(H i:ℝ) + 12*(T i).L
  have q : Tendsto (fun i => X i/(T i).L) l (𝓝 (4*barrier a+12)) := by
    refine ((v.const_mul 4).add_const 12).congr' ?_
    filter_upwards [eventually_pos g] with i hi
    dsimp [X]
    field_simp
  have k := setup_ratio p (by positivity) q (limited_lim v)
    ((eventually_pos n).mono fun _ hi => Nat.cast_pos.mp hi)
  obtain ⟨e,d⟩ := k.auto s
  change Regime l U at e
  have w : ∀ᶠ i in l, ∀ x : (U i).G, failure (U i).h (U i).p x ≤ exp (-((U i).L+(U i).L)) := by
    filter_upwards [d.eventually (le_mem_nhds (by norm_num : (-1:ℝ)<0)), e.prob,
      g.eventually (eventually_ge_atTop 1)] with i hi hp l x
    rw [←reference_marg hp.1]
    refine (high_reference hp.1 _ (mem_singleton_self x) (mu_half hp x)).trans (exp_le_exp.mpr ?_)
    change -1 ≤ (U i).x - (4*(U i).h+12*(U i).L) at hi
    change 1 ≤ (U i).L at l
    change ((U i).h:ℝ)-(U i).x/2/2 ≤ _
    linarith
  have f : BoundedMean l U := by
    refine limited_of_nonneg e.nonneg (c := 1) ?_
    filter_upwards [w] with i hi
    refine (sum_le_card_nsmul univ _ _ (fun x _ => hi x)).trans ?_
    rw [nsmul_eq_mul,card_univ,exp_neg,exp_add,(U i).L_exp]
    change (U i).n * _ ≤ _
    rw [←div_eq_mul_inv,div_le_iff₀ (mul_pos (U i).n_pos (U i).n_pos)]
    exact by nlinarith [(U i).n_pos,show 1 ≤ (U i).n from order_one _]
  refine ⟨e,f,fun r g' => ?_⟩
  have m : Null l (fun i => failure (U i).h (U i).p (g' i)) := by
    have d' := tendsto_neg_atTop_atBot.comp (g.atTop_add_atTop g)
    exact nbound (tendsto_exp_atBot.comp d') ((w.and e.prob).mono
      fun i hi => ⟨(valid_failure hi.2.1 _ _).1,hi.1 _⟩)
  refine tendsto_shift m ?_ (e.labelled f r)
  filter_upwards [e.prob] with i hi
  rw [abs_sub_comm,←reference_marg hi.1]
  exact Test.bound (f := contains {g' i}) (fun S => ⟨flag_nn _,flag_le _⟩) _ _

end

section

def Attained (s : Scheme) (r : Rule) (j : ℕ) (β f z : ℝ) :=
  ∃ T : ℕ → Play, ∃ g y : ∀ i, (T i).G,
    Regime atTop T ∧ BoundedMean atTop T ∧
    (∀ i, (T i).s = s) ∧ Critical atTop (fun i => (T i).L) (fun i => (T i).h) (stretch j) β ∧
    (∀ᶠ i in atTop, (j:ℝ) ≤ cl (g i) ∧ y i ∈ peers (g i)) ∧
    Tendsto (fun i => marg ((T i).D r) (g i)) atTop (𝓝 f) ∧
    Tendsto (fun i => cov ((T i).D r) (g i) (y i)) atTop (𝓝 z)

theorem pair_locus (s : Scheme) (r : Rule) {j : ℕ} (hj : 2 ≤ j) (β f z : ℝ) :
    Attained s r j β f z ↔
      (f = 0 ∧ z = 0) ∨ ∃ t, normalShift (stretch j) β ≤ t ∧ f = 1-Phi t ∧
        z = GaussianFlow.gap (shareCap j) t := by
  constructor
  · rintro ⟨T,g,y,e,b,_,h,k,p,q⟩
    rcases critical_locus e b hj h (g := g) (y := y) (k.mono fun _ t => t.1)
      (k.mono fun _ t => t.2) r p with ⟨u,v⟩|⟨t,a,u,_,v⟩
    · exact Or.inl ⟨u,tendsto_nhds_unique q v⟩
    exact Or.inr ⟨t,a,u,tendsto_nhds_unique q v⟩
  haveI : NeZero j := ⟨by omega⟩
  let H := fun i => canonicalH (stretch j) β (necklace j i).L
  have a := stretch_gt (show 1 ≤ j by omega)
  have h : Critical atTop (fun i => (necklace j i).L) H (stretch j) β :=
    integer_critical a (tendsto_log_atTop.comp (necklace_large j)) β
  rintro (⟨rfl,rfl⟩|⟨t,u,rfl,rfl⟩)
  · have k := flood_result a (necklace_large j) h s
    choose y v using lit_peer hj
    exact ⟨flood (necklace j) H s,lit j,y,k.1,k.2.1,fun _ => rfl,h,
      .of_forall fun i => ⟨(lit_cl j i).ge,v i⟩,
      k.2.2 r (lit j),null_pair (T := flood (necklace j) H s) (g:=lit j) (k.2.2 r (lit j)) y⟩
  obtain ⟨e,b,y,k,p⟩ := lamp_profile hj s h u
  exact ⟨lampRun j H s β t,lit j,y,e,b,fun _ => rfl,h,.of_forall fun i =>
    ⟨(lit_cl j i).ge,k i⟩,p r⟩

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g y : ∀ i, (T i).G} {f z : ℝ}

lemma Regime.marginal_iff (e : Regime l T) (b : BoundedMean l T) (r : Rule) :
    Tendsto (fun i => marg ((T i).D r) (g i)) l (𝓝 f) ↔
    Tendsto (fun i => failure (T i).h (T i).p (g i)) l (𝓝 f) := by
  have w : ∀ᶠ i in l, |marg ((T i).D r) (g i) - failure (T i).h (T i).p (g i)| ≤
      TV ((T i).D r) (T i).Q := by
    filter_upwards [e.prob] with i hp
    rw [←reference_marg hp.1]
    exact Test.bound (f := contains {g i}) (fun S => ⟨flag_nn _,flag_le _⟩) _ _
  constructor
  · exact fun t => tendsto_shift t w (e.labelled b r)
  exact fun t => tendsto_shift t (w.mono fun i a => (abs_sub_comm ..).trans_le a) (e.labelled b r)

lemma Regime.peer_table (e : Regime l T) (b : BoundedMean l T) (r : Rule)
    (a : ∀ᶠ i in l, y i ∈ peers (g i))
    (p : Tendsto (fun i => marg ((T i).D r) (g i)) l (𝓝 f))
    (q : Tendsto (fun i => cov ((T i).D r) (g i) (y i)) l (𝓝 z)) :
    Tendsto (fun i => marg ((T i).D r) (y i)) l (𝓝 f) ∧
    Tendsto (fun i => joint ((T i).D r) {g i,y i}) l (𝓝 (z+f^2)) := by
  have m := (e.marginal_iff b r).mp p
  have d : Tendsto (fun i => marg ((T i).D r) (y i)) l (𝓝 f) := by
    apply (e.marginal_iff b r).mpr
    refine m.congr' (a.mono fun i hi => ?_)
    simp only [failure,mu_orbit (mem_peers.mp hi).2]
  refine ⟨d,?_⟩
  rw [sq]
  simpa only [cov,sub_add_cancel] using q.add (p.mul d)

end

end Bases
