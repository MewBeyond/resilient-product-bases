import Bases.Ceiling
import Bases.Lamps

/-!
# Attaining the critical covariance curve

Move the bulk crossing upward on the square-root scale to realize every
admissible finite normal offset on the selected orbit.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def raisedX (a β t L : ℝ) (h : ℕ) :=
  bulkRoot L h+a*(t-normalShift a β)*√(h:ℝ)
def raised (T : ι → Play) (H : ι → ℕ) (s : Scheme) (a β t : ℝ) :=
  experiments T H (fun i => raisedX a β t (T i).L (H i)) s

structure AtHeight (l : Filter ι) (T : ι → Play) (a t : ℝ) : Prop extends Regime l T where
  grows : Tendsto (fun i => ((T i).h:ℝ)) l atTop
  edge : Tendsto (fun i => ((T i).x-a*(T i).h)/√((T i).h:ℝ)) l (𝓝 (a*t))
  bulkCap : ∀ᶠ i in l, bulk (T i).L (T i).h (T i).x ≤ 2

variable {a β t : ℝ} {H : ι → ℕ}

lemma raised_edge (ha : 1 < a) (p : Tendsto (fun i => (T i).n) l atTop)
    (h : Critical l (fun i => (T i).L) H a β) (s : Scheme)
    (le : normalShift a β ≤ t) : AtHeight l (raised T H s a β t) a t := by
  have g : Tendsto (fun i => (T i).L) l atTop := tendsto_log_atTop.comp p
  have u := critical_ratio h g
  have q := barrier_pos ha
  have hh := ratio_grows g u q
  let x := fun i => raisedX a β t (T i).L (H i)
  have b := (critical_trial ha h g (y := 0)
    (X := fun i => bulkRoot (T i).L (H i)) (by simp; exact tendsto_const_nhds)).2
  have i : Tendsto (fun i => (x i-a*H i)/√(H i:ℝ)) l (𝓝 (a*t)) := by
    rw [show a*t=a*normalShift a β + a*(t-normalShift a β) by ring]
    refine (b.add_const (a*(t-normalShift a β))).congr' ?_
    filter_upwards [eventually_pos hh] with i hi
    have := sqrt_pos.mpr hi
    unfold x raisedX
    field_simp
    ring
  obtain ⟨r,d⟩ := (to_setup ha q p u i).auto s
  refine ⟨r,hh,offset_shift hh i d,?_⟩
  have l1 : Tendsto (fun i => exp (x i - ((T i).auto s (x i) (H i)).x)) l (𝓝 1) := by
    simpa only [neg_sub,neg_zero,exp_zero] using d.neg.rexp
  filter_upwards [l1.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    eventually_pos hh] with i hi hhi
  let z := ((T i).auto s (x i) (H i)).x
  obtain ⟨a0,a1⟩ := bulk_root_exists (T i).L_nn (Nat.cast_pos.mp hhi : 0 < H i)
  have q : bulkRoot (T i).L (H i) ≤ x i := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (zero_lt_one.trans ha).le (sub_nonneg.mpr le)) (sqrt_nonneg _))
  change bulk (T i).L (H i) z ≤ 2
  have n : 0 ≤ z := Play.x_nn _
  have r0 := bulk_strict (T i).L (Nat.cast_pos.mp hhi : 0 < H i)
  rcases le_total z (bulkRoot (T i).L (H i)) with l|l
  · have v : exp (bulkRoot (T i).L (H i) - z) ≤ 2 :=
      (exp_le_exp.mpr (sub_le_sub q le_rfl)).trans hi
    rw [bulk]
    apply (mul_le_mul_of_nonneg_left (small_class_error (H i) a0 n (sub_nonneg.mpr l) (by linarith)) (exp_pos (T i).L).le).trans
    rw [mul_left_comm, ← bulk, a1,mul_one]
    exact v
  exact (r0.antitoneOn a0 n l).trans (by linarith)

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {a t : ℝ} {j : ℕ} [NeZero j]
variable {s : Scheme} {h : ℕ → ℕ} {x : ℕ → ℝ}

lemma necklace_mean
    (e : AtHeight atTop (experiments (necklace j) h x s) a t) :
    BoundedMean atTop (experiments (necklace j) h x s) := by
  let Y := experiments (necklace j) h x s
  have u : Null atTop (fun i => (Y i).x/tri i) := by
    obtain ⟨_,C,_,_,_,_,f⟩ := e.conditions
    apply nbound (nconst C (necklace_log j))
    filter_upwards [eventually_pos affine_witness.weight,f] with i hi he
    rw [← mul_div_assoc]
    exact ⟨div_nonneg (Y i).x_nn hi.le,div_le_div_of_nonneg_right he.2.2.2.2.1 hi.le⟩
  have v : Tendsto (fun i => exp (3*((Y i).x/tri i))) atTop (𝓝 1) := by
    simpa only [exp_zero] using (nconst 3 u).rexp
  exact limited_of_nonneg e.nonneg (c := orderR (Lamp j) + 2*2) (by
    filter_upwards [e.prob,e.bulkCap,v.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))]
      with i hp b w
    refine (fiber_budget hp _ (Lamp j) (affine_witness.exceptional i)).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left b (exp_pos _).le |>.trans
      (mul_le_mul_of_nonneg_right w (by norm_num))) _)

omit [NeZero j] in
lemma failure_at_height [l.IsCountablyGenerated] (hj : 1 ≤ j)
    (e : AtHeight l T (stretch j) t) (g : ∀ i, (T i).G)
    (c : ∀ i, cl (g i) = j) (z : ∀ i, rt (g i) = 0) :
    Tendsto (fun i => failure (T i).h (T i).p (g i)) l (𝓝 (1-Phi t)) := by
  have f (i : ι) : mu (T i).p (g i) = (T i).x/stretch j := by
    rw [mu,z,zero_mul,add_zero,rate,c,stretch,div_inv_eq_mul,mul_comm]
    rfl
  change Tendsto (fun i => psi (T i).h (mu (T i).p (g i))) _ _
  simp only [f]
  exact normal_fail e.grows (divide_flank (zero_lt_one.trans (stretch_gt hj)) e.edge)

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {j : ℕ} {t : ℝ}

lemma covariance_at_height [l.IsCountablyGenerated] (hj : 2 ≤ j)
    (e : AtHeight l T (stretch j) t) (g y : ∀ i, (T i).G)
    (c : ∀ i, cl (g i) = j) (z : ∀ i, rt (g i) = 0)
    (w : ∀ i, y i ∈ peers (g i)) (r : Rule) :
    Tendsto (fun i => cov ((T i).D r) (g i) (y i)) l (𝓝 (GaussianFlow.gap (shareCap j) t)) := by
  let u i := mu (T i).p (g i)
  have f (i : ι) : u i = (T i).x/stretch j := by
    unfold u
    rw [mu,z,zero_mul,add_zero,rate,c,stretch,div_inv_eq_mul,mul_comm]
    rfl
  have h := zero_lt_one.trans (stretch_gt (show 1 ≤ j by omega))
  have a : Tendsto (fun i => (u i-(T i).h)/√((T i).h:ℝ)) l (𝓝 t) := by
    simp only [f]
    exact divide_flank h e.edge
  have b := at_flank e.grows a
  have v : Tendsto (fun i => common (T i).p (g i)/u i) l (𝓝 (shareCap j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_pos b.1] with i hi
    have d := common_exact (T i).p (g i)
    rw [c] at d
    have j' : 2 ≤ (j:ℝ) := by exact_mod_cast hj
    have m : 0 < 2*(j:ℝ)-1 := by linarith
    rw [shareCap,div_eq_div_iff m.ne' hi.ne']
    unfold u mu
    rw [z,zero_mul,add_zero]
    linarith
  obtain ⟨d,q⟩ := share_domain hj
  have k : Tendsto (fun i => cov (T i).Q (g i) (y i)) l
      (𝓝 (GaussianFlow.gap (shareCap j) t)) :=
    (pair_asymptotic d q b.1 b.2 v).congr' (e.prob.mono
      fun i hp => (coupled_peers hp.1 (w i) (T i).h).symm)
  have j' : Null l (fun i => cov ((T i).D r) (g i) (y i) - cov (T i).Q (g i) (y i)) := by
    rw [Null,Metric.tendsto_nhds]
    intro ε he
    filter_upwards [e.toRegime.covariance_small he] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi _ _ _
  exact via_diff j' k

end

section

variable {j : ℕ} [NeZero j] {β t : ℝ} {H : ℕ → ℕ}

lemma lit_peer (hj : 2 ≤ j) (i : ℕ) : (peers (lit j i)).Nonempty := by
  have a : 0 < ((peers (lit j i)).card:ℝ) := by
    rw [peers_card,← cl,lit_cl]
    have u : 2 ≤ (j:ℝ) := by exact_mod_cast hj
    linarith
  exact card_pos.mp (Nat.cast_pos.mp a)

def lampRun (j : ℕ) [NeZero j] (H : ℕ → ℕ) (s : Scheme) (β t : ℝ) :=
  raised (necklace j) H s (stretch j) β t

theorem lamp_profile (hj : 2 ≤ j) (s : Scheme)
    (h : Critical atTop (fun i => (necklace j i).L) H (stretch j) β)
    (ht : normalShift (stretch j) β ≤ t) :
    let U := lampRun j H s β t
    Regime atTop U ∧ BoundedMean atTop U ∧
    ∃ y : ∀ i, (necklace j i).G, (∀ i, y i ∈ peers (lit j i)) ∧ ∀ r : Rule,
      Tendsto (fun i => marg ((U i).D r) (lit j i)) atTop (𝓝 (1-Phi t)) ∧
      Tendsto (fun i => cov ((U i).D r) (lit j i) (y i)) atTop
        (𝓝 (GaussianFlow.gap (shareCap j) t)) := by
  intro U
  have a := stretch_gt (show 1 ≤ j by omega)
  have v : AtHeight atTop U (stretch j) t := raised_edge a (necklace_large j) h s ht
  have b : BoundedMean atTop U := necklace_mean (j:=j) v
  choose y hy using lit_peer hj
  refine ⟨v.toRegime,b,y,hy,fun r => ⟨?_,?_⟩⟩
  · refine tendsto_shift (failure_at_height (show 1 ≤ j by omega) v (lit j) (lit_cl j) (lit_zero j))
      ?_ (v.labelled b r)
    filter_upwards [v.prob] with i hp
    rw [abs_sub_comm,← reference_marg hp.1]
    exact Test.bound (f := contains {lit j i}) (fun S => ⟨flag_nn _,flag_le _⟩)
      ((U i).D r) (U i).Q
  exact covariance_at_height hj v (lit j) y (lit_cl j) (lit_zero j) hy r

end

end Bases
