import Bases.Exceptional
import Bases.Heavy

/-!
# Characterization of independent approximation

Only noncentral classes can contribute covariance. A single pair retains a
positive covariance if its marginal stays away from both endpoints.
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

lemma orbit_spend (hp : 0 ≤ p) (h : ℕ) (g : G) :
    cl g * failure h p g ≤ intensity G h p := by
  have a : ∑ y ∈ orbit g, failure h p y = cl g * failure h p g := by
    rw [sum_congr rfl (g := fun _ => failure h p g)
      (fun y hy => by rw [failure,mu_orbit hy];rfl),sum_const,nsmul_eq_mul]
    rfl
  rw [← a]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => (valid_failure hp _ _).1)

lemma row_deterministic (hp : Chance p) (h : ℕ) (g : G) :
    row (reference G h p) g ≤ intensity G h p * (1-failure h p g) := by
  have a := valid_failure hp.1 h g
  rw [row_peer_sum hp.1]
  calc
    _ ≤ ∑ _y ∈ peers g, failure h p g*(1-failure h p g) := by
      refine sum_le_sum fun y hy => ?_
      rw [coupled_peers hp.1 hy]
      have u : common p g ≤ mu p g := by linarith [common_ratio hp hy,mu_nn hp.1 g]
      have t := shared_marginal h (common_nn p g) u
      unfold failure
      linarith
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,peers_card,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr a.2)
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ one_pos.le) a.1).trans (orbit_spend hp.1 h g)

lemma cl_nontrivial (e : cl g ≠ 1) : 2 ≤ cl g := by
  have a := cl_one g
  unfold cl at *
  norm_cast at *
  omega

lemma peer_witness (e : 2 ≤ cl g) : (peers g).Nonempty := by
  apply card_pos.mp
  have b := peers_card g
  unfold cl at e
  have u : (0:ℝ) < (peers g).card := by linarith
  exact_mod_cast u

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

def Polarized (l : Filter ι) (T : ι → Play) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ g : (T i).G, 2 ≤ cl g →
    failure (T i).h (T i).p g < δ ∨ 1-failure (T i).h (T i).p g < δ

namespace Regime

variable (e : Regime l T)
include e

lemma polarized_rows (a : BoundedMean l T) (t : Polarized l T) :
    LightRows l T (fun _ => univ) := by
  intro ε he
  obtain ⟨M,hm,b⟩ := a
  obtain ⟨δ,R,hd,_,f⟩ := light_uniform he
  have m : 0 < min δ (min (1/2) (ε/2/M)) := by positivity
  filter_upwards [e.prob,e.allowance,e.scale_grow.eventually (eventually_ge_atTop R),
    t _ m,b] with i p h x gk b
  intro g _
  by_cases q : cl g = 1
  · rw [Play.Q,row_central p.1 _ q]
    exact mul_nonneg he.le (marg_chance _ _).1
  rcases gk g (cl_nontrivial q) with l|r
  · apply f _ _ _ p h x
    rw [reference_marg p.1]
    exact l.le.trans (min_le_left ..)
  rw [Play.Q,reference_marg p.1]
  refine (row_deterministic p _ _).trans ?_
  obtain ⟨u,v⟩ := lt_min_iff.mp (lt_min_iff.mp r).2
  have y := (lt_div_iff₀ hm).mp v
  have z : intensity (T i).G (T i).h (T i).p ≤ M := (le_abs_self (T i).lam).trans b
  linarith [mul_le_mul_of_nonneg_right z (sub_nonneg.mpr (valid_failure p.1 (T i).h g).2),
    mul_lt_mul_of_pos_left u he]

lemma polarized_TV (a : BoundedMean l T) (t : Polarized l T) (r : Rule) :
    Null l (fun i => TV ((T i).D r) (T i).B) := by
  refine (e.separate_TV a (e.polarized_rows a t) r).congr' ?_
  filter_upwards [e.prob] with i p
  rw [separate,show marg (T i).Q = failure (T i).h (T i).p from funext (reference_marg p.1 _)]
  rfl

end Regime

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {i j : ι} {f : Finset ι → ℝ}

lemma covariance_lower_TV (P Q : Law (Finset ι)) (e : cov Q i j = 0) :
    cov P i j ≤ 3*TV P Q := by
  have u (K : Finset ι) : |joint P K-joint Q K| ≤ TV P Q :=
    (Test.flag (fun S : Finset ι => K ⊆ S)).bound P Q
  have h (k : ι) : marg Q k - marg P k ≤ TV P Q := by
    simpa [marg] using (neg_le.mp (abs_le.mp (u {k})).1)
  have a := mul_le_mul_of_nonneg_right (h i) (marg_chance Q j).1
  have b := mul_le_mul_of_nonneg_right (h j) (marg_chance P i).1
  have c := mul_le_mul_of_nonneg_left (marg_chance Q j).2 (TV_nn P Q)
  have d := mul_le_mul_of_nonneg_left (marg_chance P i).2 (TV_nn P Q)
  unfold cov at e ⊢
  linarith [(abs_le.mp (u {i,j})).2]

def Decoupled (P : Law (Finset ι)) := ∀ i j, i ≠ j → cov P i j = 0

lemma reference_bits [Fintype ι] {f : ι → ℝ} (h : ∀ i, Chance (f i)) :
    Decoupled (bits univ f) := by
  intro i j ne
  rw [cov,bits_marg h,bits_marg h,bits_joint h,prod_pair ne,sub_self]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {δ M R : ℝ}

lemma fraction_lower (hp : Chance p) (hd : 0 < δ) (hm : intensity G h p ≤ M)
    (f : δ ≤ failure h p g) (bound : 2*((h:ℝ)-log δ) ≤ R*scale G p) (hr : 0 < R) :
    δ*mu p g ≤ R*M*common p g := by
  have v := (log_le_iff_le_exp hd).mpr (f.trans (tail_tilt (mu_nn hp.1 _) h))
  have z : mu p g ≤ R*scale G p := by linarith
  have s := (mul_le_mul_of_nonneg_left f (cl_pos g).le).trans
    ((orbit_spend hp.1 h g).trans hm)
  have q : cl g * common p g = scale G p := by rw [common,← mul_assoc,cl_cent]; rfl
  calc
    _ ≤ δ*(R*scale G p) := mul_le_mul_of_nonneg_left z hd.le
    _ = R*(cl g*δ)*common p g := by rw [← q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s hr.le) (common_nn ..)

lemma heavy_barrier (hp : Chance p) (hd : 0 < δ) (hm : intensity G h p ≤ M)
    (f : δ ≤ failure h p g) (bound : 2*((h:ℝ)-log δ) ≤ R*scale G p)
    (hr : 0 < R) (m : 0 < M) (a : (δ*(bell 0/2))^2 ≤ mu p g*prior (mu p g) h^2)
    {P : Law (Finset G)} (c : Decoupled P) (e : 2 ≤ cl g) :
    δ*(δ*(bell 0/2))^2/(R*M*3) ≤ TV (reference G h p) P := by
  obtain ⟨y,hy⟩ := peer_witness e
  have v := covariance_lower_TV (reference G h p) P (c _ _ (Ne.symm (mem_peers.mp hy).1))
  rw [coupled_peers hp.1 hy] at v
  have s := (shared_lower (mu p g) h (common_nn p g)).trans v
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left a hd.le
    _ = δ*mu p g * prior (mu p g) h^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (fraction_lower hp hd hm f bound hr) (sq_nonneg _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left s (mul_pos hr m).le]

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma must_polarize (a : BoundedMean l T) (r : Rule)
    {P : ∀ i, Law (Finset (T i).G)} (u : ∀ᶠ i in l, Decoupled (P i))
    (t : Null l (fun i => TV ((T i).D r) (P i))) : Polarized l T := by
  intro δ hd
  obtain ⟨M,m,k⟩ := a
  obtain ⟨c,C,A,hc,_,ha,b⟩ := e.conditions
  let R := 2*(A+1)/c
  have hr : 0 < R := by unfold R; positivity
  have f : Null l (fun i => TV (T i).Q (P i)) := by
    refine nbound (nadd (e.labelled ⟨M,m,k⟩ r) t) (.of_forall fun i => ⟨TV_nn ..,?_⟩)
    rw [TV_symm ((T i).D r) (T i).Q]
    exact TV_triangle ..
  have hv : 0 < δ*(δ*(bell 0/2))^2/(R*M*3) := by have := bell_pos 0; positivity
  obtain ⟨v,d⟩ := eventually_atTop.1 (heavy_quadratic hd)
  filter_upwards [k,e.prob,u,b,e.scale_grow.eventually (eventually_ge_atTop (2*v)),
    e.log_grow.eventually (eventually_ge_atTop (-log δ)),f.eventually (gt_mem_nhds hv)]
    with i ki p ui bi xv li fi
  intro g g2
  by_contra! z
  have w : v ≤ mu (T i).p g := by
    have s : (T i).x/2 ≤ mu (T i).p g := mu_half p g
    linarith
  obtain ⟨_,_,_,low,_,_,high⟩ := bi
  have y : 2*((T i).h-log δ) ≤ R*(T i).x := calc
    _ ≤ 2*(A+1)*(T i).L := by linarith
    _ = R*(c*(T i).L) := by unfold R; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left low hr.le
  exact fi.not_ge (heavy_barrier p hd ((le_abs_self _).trans ki) z.1 y hr m
    (d _ w _ z.1 z.2) ui g2)

theorem independent_iff (a : BoundedMean l T) (r : Rule) :
    Null l (fun i => TV ((T i).D r) (T i).B) ↔ Polarized l T := by
  refine ⟨?_,fun t => e.polarized_TV a t r⟩
  apply e.must_polarize a
  exact e.prob.mono fun _ p => reference_bits (valid_failure p.1 _)

end Regime

end

end Bases
