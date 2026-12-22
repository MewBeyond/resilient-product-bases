import Bases.Survival

/-!
# Light labels and the universal comparison theorem

The covariance estimate is uniform on any collection whose largest marginal
tends to zero. Central coordinates already have zero off-diagonal covariance.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

def screen (P : Law (Finset ι)) (K : Finset ι) :=
  P.map (fun S => S ∩ K)

lemma screen_assoc (hp : P.Associated) (K : Finset ι) : (screen P K).Associated :=
  hp.map (fun _ _ h => inter_subset_inter h Subset.rfl)

lemma screen_marg (P : Law (Finset ι)) (K : Finset ι) (i : ι) :
    marg (screen P K) i = if i ∈ K then marg P i else 0 := by
  rw [marg_bit,marg_bit,screen,Law.map_apply]
  by_cases h : i ∈ K
  · rw [if_pos h]; exact P.congr fun _ => by simp [bit,h]
  rw [if_neg h]
  exact P.fixed fun _ => by simp [bit,h]

lemma screen_cov (P : Law (Finset ι)) (K : Finset ι) (i j : ι) :
    cov (screen P K) i j = if i ∈ K ∧ j ∈ K then cov P i j else 0 := by
  rw [cov,joint_pair,screen_marg,screen_marg,cov,joint_pair,screen,Law.map_apply]
  by_cases a : i ∈ K <;> by_cases b : j ∈ K <;> simp [a,b,bit]

lemma screen_clear (P : Law (Finset ι)) (K : Finset ι) : survive (screen P K) = clear P K := by
  rw [survive,screen,Law.map_apply,clear]
  exact P.congr fun _ => congrArg flag (propext disjoint_iff_inter_eq_empty.symm)

variable [Fintype ι]

lemma screen_total (P : Law (Finset ι)) (K : Finset ι) :
    total (screen P K) = ∑ i ∈ K, marg P i := by
  simp_rw [total,screen_marg,← sum_filter]
  simp

lemma screen_span (hp : P.Associated) (K : Finset ι) :
    spanRows (screen P K) univ ≤ spanRows P K := by
  have e : K = univ.filter fun i => i ∈ K := by simp
  unfold spanRows
  conv_rhs => rw [e, sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases a : i ∈ K
  · rw [if_pos a]
    refine sum_le_sum fun j _ => ?_
    rw [screen_cov]
    split
    · exact le_rfl
    · exact cov_nn hp _ _
  · simp [row,screen_cov,a]

lemma window_void (hp : P.Associated) (K : Finset ι) :
    |clear P K - exp (-(∑ i ∈ K, marg P i))| ≤
      2*spanRows P K + ∑ i ∈ K, marg P i^2 := by
  rw [← screen_clear,← screen_total]
  apply (void_poisson _ (total_nn _)).trans
  apply (poisson_comparison _ _).trans
  apply add_le_add
  · exact (separate_bound (screen_assoc hp K)).trans
      (mul_le_mul_of_nonneg_left (screen_span hp K) (by norm_num))
  · simp_rw [screen_marg,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter]
    simp

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def LightOn (l : Filter ι) (T : ι → Play) (U : ∀ i, Finset (T i).G) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ g ∈ U i, failure (T i).h (T i).p g ≤ ε

def LightRows (l : Filter ι) (T : ι → Play) (U : ∀ i, Finset (T i).G) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ g ∈ U i, row (T i).Q g ≤ ε*marg (T i).Q g

lemma LightAt.all (a : LightAt l T 1) : LightOn l T (fun _ => univ) := by
  intro ε h
  filter_upwards [a ε h] with i hi
  exact fun g _ => (hi _ (by simpa using cl_one g)).le

namespace Regime
variable (e : Regime l T) {U : ∀ i, Finset (T i).G}
include e

lemma screened (t : LightOn l T U) : LightRows l T U := by
  intro ε h
  obtain ⟨δ,hd,u⟩ := e.diffuse h
  filter_upwards [e.prob,t δ hd,u] with i p hi j
  exact fun g hg => j g (by rw [Play.Q,reference_marg p.1];exact hi g hg)

lemma noncentral (a : LightAt l T 2) : LightRows l T (fun _ => univ) := by
  intro ε he
  obtain ⟨δ,hd,u⟩ := e.diffuse he
  filter_upwards [e.prob,a δ hd,u] with i p hi j
  intro g _
  by_cases h : cl g = 1
  · unfold Play.Q
    rw [row_central p.1 _ h]
    exact mul_nonneg he.le (marg_chance ..).1
  · have t : (2:ℕ) ≤ (orbit g).card := by
      have c : (orbit g).card ≠ 1 := by
        intro q
        exact h (by simp [cl,q])
      have := orbit_pos g
      omega
    have ht : ((2:ℕ):ℝ) ≤ cl g := Nat.cast_le.mpr t
    exact j g (by rw [Play.Q,reference_marg p.1];exact (hi g ht).le)

lemma selected_small (a : BoundedMean l T)
    {F : ∀ i, (T i).G → ℝ}
    (n : ∀ i g, 0 ≤ F i g)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ g ∈ U i, F i g ≤ ε*marg (T i).Q g) :
    Null l (fun i => ∑ g ∈ U i, F i g) := by
  obtain ⟨m,hm,u⟩ := e.reference_bound a
  apply small_nn (fun _ => sum_nonneg fun _ _ => n _ _)
  intro ε he
  have t : 0 < ε/m := by positivity
  filter_upwards [u,h _ t] with i b c
  apply (sum_le_sum c).trans
  rw [← mul_sum]
  have d : (∑ g ∈ U i, marg (T i).Q g) ≤ total (T i).Q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (marg_chance ..).1
  exact (mul_le_mul_of_nonneg_left (d.trans b) t.le).trans_eq (div_mul_cancel₀ _ hm.ne')

lemma incident_sum (a : BoundedMean l T) (t : LightRows l T U) :
    Null l (fun i => spanRows (T i).Q (U i)) :=
  e.selected_small (F := fun i => row (T i).Q) a
    (fun _ _ => row_nn (reference_assoc _ _ _) _) t

lemma square_sum (a : BoundedMean l T) (t : LightOn l T U) :
    Null l (fun i => ∑ g ∈ U i, marg (T i).Q g ^ 2) := by
  apply e.selected_small a (fun _ _ => sq_nonneg _)
  intro ε h
  filter_upwards [e.prob,t ε h] with i p u
  intro g hg
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (by rw [Play.Q,reference_marg p.1]; exact u g hg) (marg_chance ..).1

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma window_limit (a : BoundedMean l T) {U : ∀ i, Finset (T i).G} (t : LightOn l T U) :
    Null l (fun i => clear (T i).Q (U i) -
      exp (-(∑ g ∈ U i, failure (T i).h (T i).p g))) := by
  refine squeeze_abs ?_ (nadd (nconst 2 (e.incident_sum a (e.screened t))) (e.square_sum a t))
  filter_upwards [e.prob] with i p
  have h : ∀ g, marg (T i).Q g = failure (T i).h (T i).p g := reference_marg p.1 _
  simp_rw [← h]
  exact window_void (reference_assoc _ _ _) _

lemma separate_TV (a : BoundedMean l T) (t : LightRows l T (fun _ => univ)) (r : Rule) :
    Null l (fun i => TV ((T i).D r) (separate (T i).Q)) := by
  refine nbound (nadd (e.labelled a r) (nconst 2 (e.incident_sum a t))) ?_
  exact .of_forall fun i => ⟨TV_nn ..,(TV_triangle _ (T i).Q _).trans
    (add_le_add le_rfl (separate_bound (reference_assoc _ _ _)))⟩

lemma bernoulli_TV (a : BoundedMean l T) (t : LightAt l T 2) (r : Rule) :
    Null l (fun i => TV ((T i).D r) (T i).B) := by
  refine (e.separate_TV a (e.noncentral t) r).congr' ?_
  filter_upwards [e.prob] with i p
  rw [separate,show marg (T i).Q = failure (T i).h (T i).p from funext (reference_marg p.1 _)]
  rfl

lemma poisson_TV (a : BoundedMean l T) (t : LightAt l T 1) (r : Rule) :
    Null l (fun i => countTV ((T i).D r) (T i).lam) := by
  have b := e.separate_TV a (e.screened t.all) r
  refine nbound (nadd b (e.square_sum a t.all)) ?_
  filter_upwards [e.prob] with i p
  have h : (T i).lam = total (T i).Q := (reference_total p.1 _ _).symm
  rw [h]
  exact ⟨countTV_nn _ (total_nn _),poisson_comparison _ _⟩

lemma poisson_void (a : BoundedMean l T) (t : LightAt l T 1) (r : Rule) :
    Null l (fun i => survive ((T i).D r) - exp (-(T i).lam)) := by
  exact squeeze_abs (e.nonneg.mono fun _ h => void_poisson _ h) (e.poisson_TV a t r)

omit e in
lemma max_light (h : Null l (fun i => (T i).top)) (j : ℕ) : LightAt l T j := by
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds he)] with i hi
  exact fun g _ => lt_of_le_of_lt (le_sup' (failure (T i).h (T i).p) (mem_univ g)) hi

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

theorem universal_defect_law (e : Regime l T) (r : Rule) :
    (BoundedMean l T →
      Null l (fun i => TV ((T i).D r) (T i).Q) ∧
      (Null l (fun i => (T i).top) →
        Null l (fun i => TV ((T i).D r) (T i).B) ∧
        Null l (fun i => countTV ((T i).D r) (T i).lam))) ∧
    (GrowingMean l T → Null l (fun i => survive ((T i).D r))) ∧
    Null l (fun i => survive ((T i).D r) - (T i).classValue) :=
  ⟨fun a => ⟨e.labelled a r,fun b =>
    ⟨e.bernoulli_TV a (Regime.max_light b 2) r,e.poisson_TV a (Regime.max_light b 1) r⟩⟩,
    fun a => e.growth_survival a r,e.survival r⟩

lemma Regime.void_light (e : Regime l T)
    (a : ∀ {v : Filter ι}, v ≤ l → BoundedMean v T → LightAt v T 1) (r : Rule) :
    Null l (fun i => survive ((T i).D r) - exp (-(T i).lam)) := by
  apply e.split
  · exact fun h s t => s.poisson_void t (a h t) r
  · intro v _ s t
    have z := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
    exact nsub (s.growth_survival t r) z

lemma Regime.unit_light (e : Regime l T) (h : ∀ᶠ i in l, (T i).h = 1) :
    LightAt l T 1 := by
  have v := tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (e.scale_grow.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  intro ε he
  filter_upwards [e.prob,h,v.eventually (gt_mem_nhds he)] with i t hi hε
  intro g _
  rw [failure,hi,psi_one]
  exact lt_of_le_of_lt (exp_le_exp.mpr (neg_le_neg (mu_half t g))) hε

theorem unit_law (e : Regime l T) (h : ∀ᶠ i in l, (T i).h = 1) (r : Rule) :
    Null l (fun i => survive ((T i).D r) - exp (-(T i).lam)) :=
  e.void_light (fun a _ => (e.weaken a).unit_light (h.filter_mono a)) r

end

end Bases
