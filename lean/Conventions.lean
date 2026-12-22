import Bases.Censored
import Bases.Locus
import Bases.Obstructions
import Bases.Optimal
import Bases.PoissonCriterion
import Bases.Positive
import Bases.Sharpness
import Bases.ShiftedBench

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

/-!
# Resilient product bases in finite groups

All results are unconditional. Let $G$ range over arbitrary finite groups of order $n\to\infty$ and put $L=\log n$. Fix $0<c<C<\infty$ and $A>0$. Take $S$ by independent inclusion with probability $p$, as a uniform $m$-subset, or as the set of distinct outcomes of $m$ independent uniform draws. In the last two schemes set $p=m/n$. Assume $0<p<1$, $cL\le x=np^2\le CL$ and an integer $1\le h\le AL$. Products use exactly two elements of $S$, possibly equal. A deletion removes a distinct element with all its occurrences. Use either the minimum number of deletions destroying a target or the maximum number of vertex-disjoint representations. A label fails when its score is less than $h$.

For bounded expected failure count $\Lambda$ in the reference model, the joint labelled law of both score vectors capped at $h$ has total variation error $O(xp)$ uniformly. For arbitrary $\Lambda$ the survival formula has absolute error $O(xp)$ uniformly. Both orders are sharp in each scheme. Real window targets $X$ use $p=\sqrt{X/n}$ for independent inclusion and $m=\lfloor\sqrt{nX}\rfloor$ otherwise, unless another rounding is specified.

## Interface

* A play includes a finite group, a scheme, a sample size, a probability and
  an integer threshold. In the independent inclusion scheme the size field
  is ignored. The regime allows initial terms outside the stated range.
* A law acts on real tests. For sets the two variation formulas identify the supremum
  over unit-interval tests with both the event distance and half the absolute
  sum of atom discrepancies. For counts the sum includes the entire tail. Both score vectors take values in a finite box.
  A law on the ambient space of profiles acts by the same test convention.
* The reference law on failure sets uses exact capping at the failure
  threshold. The product series below gives a second description in terms
  of unbounded independent Poisson counts, indexed by sets of labels.
* Every mathematical input is proved in this development or supplied by
  Lean and Mathlib. In particular, no assumption supplies a probability
  comparison, limit theorem or family of groups.
-/

namespace Article

variable {G : Type} [Group G] [Fintype G]

def vulnerable (h : ℕ) (S : Finset G) :=
  univ.filter (fun g => ∃ D ⊆ S, D.card < h ∧ ¬ represented (S \ D) g)

def packs (h : ℕ) (S : Finset G) (g : G) : Prop :=
  ∃ A : Finset (Finset G), h ≤ A.card ∧ (A : Set (Finset G)).PairwiseDisjoint id ∧
    ∀ e ∈ A, ∃ x ∈ S, ∃ y ∈ S, x*y = g ∧ e = {x,y}

theorem deletion_labels (h : ℕ) (S : Finset G) :
    defects .deletion h S = vulnerable h S := by
  ext g
  simp only [defects,missing,score,vulnerable,mem_filter,mem_univ,true_and]
  constructor
  · intro c
    obtain ⟨D,d,e,u⟩ := (deletion_min S g).1
    exact ⟨D,d,e.trans_lt c,u⟩
  rintro ⟨D,d,e,u⟩
  exact lt_of_le_of_lt ((deletion_min S g).2 ⟨D,d,rfl,u⟩) e

theorem packing_labels (h : ℕ) (S : Finset G) :
    defects .matching h S = univ.filter (fun g => ¬ packs h S g) := by
  ext g
  simp only [defects,missing,score,mem_filter,mem_univ,true_and,← not_le]
  apply not_congr
  constructor
  · intro c
    obtain ⟨A,a,d,e⟩ := (packing_max S g).1
    exact ⟨A,c.trans_eq e.symm,d,fun _ u => active_iff.mp (a u)⟩
  rintro ⟨A,a,d,f⟩
  exact a.trans ((packing_max S g).2 ⟨A,fun _ u => active_iff.mpr (f _ u),d,rfl⟩)

theorem sampling_formula (s : Scheme) (m : ℕ) (p : ℝ)
    (u : Matches G s m p) (hp : Chance p) (T : Finset G → ℝ) :
    sample G s m p T = match s with
    | .coin => ∑ S : Finset G, p^S.card * (1-p)^(Fintype.card G-S.card) * T S
    | .uniform => ((Fintype.card G).choose m : ℝ)⁻¹ *
        ∑ S ∈ powersetCard m univ, T S
    | .repeatDraw => ((Fintype.card G:ℝ)^m)⁻¹ * ∑ w : Fin m → G, T (univ.image w) := by
  cases s
  · simp only [sample,draw,bits_eq (fun _ => hp),powerset_univ]
    apply sum_congr rfl
    intro S _
    simp only [weights,prod_const,card_sdiff_of_subset (subset_univ S),card_univ]
  · have h := (u.resolve_left (by decide)).1
    simp only [sample,fixed,dif_pos h,uniformOn_avg,card_powersetCard,card_univ]
  · exact iid_words T m

def cell (p : ℝ) (U : Finset G) :=
  if s : ∃ g, U = {g} then exclusive p s.choose
  else if t : ∃ g, ∃ y ∈ peers g, U = {g,y} then common p t.choose
  else 0

theorem cell_formula (p : ℝ) (U : Finset G) : cellMass p U = cell p U := by
  unfold cell
  split
  next s => exact (congrArg (cellMass p) s.choose_spec).trans (cellMass_single p _)
  next s =>
    split
    next t =>
      obtain ⟨y,hy,e⟩ := t.choose_spec
      exact (congrArg (cellMass p) e).trans (cellMass_pair p hy)
    next t =>
      exact cellMass_other p (fun g e => s ⟨g,e⟩) (fun g y h e => t ⟨g,y,h,e⟩)

theorem reference_formula {p : ℝ} (hp : 0 ≤ p) (h : ℕ) (T : Finset G → ℝ) (u : Test T) :
    HasSum (fun z : Finset G → ℕ =>
      (∏ U, mass (cell p U) (z U)) * T (missing h (∑ U, mask U (z U))))
      (reference G h p T) := by
  simpa only [cell_formula] using reference_hasSum hp h T (fun S => (u S).1)

variable {c C A M : ℝ}

def family (c C A : ℝ) (b : Play → Prop) :=
  comap Play.n atTop ⊓ 𝓟 {t | t.Fits c C A ∧ b t}

lemma uniformity {b u : Play → Prop} (e : ∀ᶠ t in family c C A b, u t) :
    ∃ N : ℝ, ∀ t : Play, N ≤ t.n → t.Fits c C A → b t → u t := by
  obtain ⟨N,d⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp e))
  exact ⟨N,fun t v a h => d _ v t rfl ⟨a,h⟩⟩

lemma uniform_regime (hc : 0 < c) (hC : c < C) (hA : 0 < A) (b : Play → Prop) :
    Regime (family c C A b) id :=
  ⟨tendsto_comap.mono_left inf_le_left,c,C,A,hc,hC,hA,
    eventually_inf_principal.mpr (.of_forall fun _ h => h.1)⟩

/-- One rate constant and one size threshold cover the entire parameter set. -/
theorem uniform_rate (hc : 0 < c) (hC : c < C) (hA : 0 < A) (M : ℝ) :
    ∃ R N : ℝ, 0 < R ∧ ∀ t : Play, N ≤ t.n → t.Fits c C A → t.lam ≤ M →
      ∀ r : Rule, TV (t.D r) t.Q ≤ R * (t.x*t.p) := by
  have e := uniform_regime hc hC hA (fun t => t.lam ≤ M)
  obtain ⟨R,hR,p⟩ := e.labelled_rate (limited_of_nonneg e.nonneg (c := M)
    (eventually_inf_principal.mpr (.of_forall fun _ h => h.2)))
  obtain ⟨N,n⟩ := uniformity p
  exact ⟨R,N,hR,n⟩

theorem uniform_survival (hc : 0 < c) (hC : c < C) (hA : 0 < A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℝ, ∀ t : Play, N ≤ t.n → t.Fits c C A →
      ∀ r : Rule, |survive (t.D r)-t.classValue| < ε := by
  have e := uniform_regime hc hC hA (fun _ => True)
  have h (r : Rule) : ∀ᶠ t in family c C A (fun _ => True),
      |survive (t.D r)-t.classValue| < ε := by
    simpa only [Real.dist_eq,sub_zero,id] using Metric.tendsto_nhds.mp (e.survival r) ε he
  obtain ⟨N,n⟩ := uniformity ((h .deletion).and (h .matching))
  exact ⟨N,fun t u a r => by cases r; exact (n t u a trivial).1; exact (n t u a trivial).2⟩

theorem uniform_tuples (hc : 0 < c) (hC : c < C) (hA : 0 < A) (B : ℝ) (k : ℕ) :
    ∃ R N : ℝ, 0 < R ∧ ∀ t : Play, N ≤ t.n → t.Fits c C A →
      ∀ r : Rule, ∀ K : Finset t.G, K.card ≤ k →
      ((∀ g ∈ K, rt g*t.p ≤ B*t.L) →
        |joint (t.D r) K-joint t.Q K| ≤ R*(t.x*t.p)*joint t.Q K) ∧
      ((∃ g ∈ K, 16*(A+↑(k+3:ℕ))*t.L ≤ rt g*t.p) →
        joint (t.D r) K ≤ 3*(t.n^(k+3))⁻¹ ∧ joint t.Q K ≤ 3*(t.n^(k+3))⁻¹) := by
  let v := family c C A (fun _ => True)
  have e : Regime v id := uniform_regime hc hC hA _
  let b := 4+|B|/c
  have hb : 4 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb
  let R := 512*(b*k)^2+1
  have small : Null v (fun t => listPrice k b t.p t.x) := nconst _ e.xp_null
  have good : ∀ᶠ t in v, t.Fits c C A :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h.1)
  have ready := good.and ((e.large.eventually (eventually_ge_atTop 4)).and
    ((e.scale_grow.eventually (eventually_ge_atTop 1)).and
      ((e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100))).and
        (small.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/512))))))
  obtain ⟨N,n⟩ := uniformity ready
  refine ⟨R,N,by unfold R; positivity,?_⟩
  intro t nt fit r K hk
  obtain ⟨_,un,ux,up,us⟩ := n t nt fit trivial
  change t.p ≤ 1/100 at up
  obtain ⟨mat,hp,_,lower,_,hh,hh'⟩ := fit
  have hbnd : B*t.L ≤ b*t.x := calc
    _ ≤ b*(c*t.L) := by
      have q : (|B|/c)*(c*t.L) = |B| * t.L := by field_simp
      unfold b
      linarith [mul_nonneg hc.le t.L_nn,mul_le_mul_of_nonneg_right (le_abs_self B) t.L_nn]
    _ ≤ b*t.x := mul_le_mul_of_nonneg_left lower hb'.le
  constructor
  · intro f
    have xp := mul_nonneg t.x_nn hp.le
    have hmul : listPrice K.card b t.p t.x ≤ listPrice k b t.p t.x :=
      mul_le_mul_of_nonneg_right (by gcongr) xp
    apply (sample_tuple hp (by linarith) hb un ux mat hh
      (K := K) (fun g u => (f g u).trans hbnd) (hmul.trans us) r).trans
    apply mul_le_mul_of_nonneg_right _ (joint_chance ..).1
    change 512*listPrice K.card b t.p t.x ≤ _
    unfold R
    unfold listPrice at *
    linarith
  · rintro ⟨g,u,f⟩
    have hL := t.L_nn
    obtain ⟨a,d⟩ := joint_screen hp up hh mat u f (by positivity) r
    have h : (t.h:ℝ)-16*(A+↑(k+3:ℕ))*t.L/16 ≤ -(↑(k+3:ℕ)*t.L) := by linarith
    have z := exp_le_exp.mpr h
    rw [exp_neg,exp_nat_mul,t.L_exp] at z
    exact ⟨a.trans (by gcongr),d.trans (by gcongr)⟩

def wordCoverage (G : Type) [Group G] [Fintype G] (m : ℕ) :=
  ((Fintype.card G:ℝ)^m)⁻¹ * ∑ w : Fin m → G,
    flag (∀ g : G, ∃ i j : Fin m, w i * w j = g)

theorem word_identity (m : ℕ) : wordCoverage G m = allDraws G m := by
  rw [wordCoverage,allDraws,iid_words]
  congr 1
  apply sum_congr rfl
  intro w _
  apply congrArg flag
  apply propext
  constructor
  · intro t g
    obtain ⟨i,j,e⟩ := t g
    exact ⟨w i,mem_image_of_mem _ (mem_univ i),w j,mem_image_of_mem _ (mem_univ j),e⟩
  · intro t g
    obtain ⟨a,h,b,k,q⟩ := t g
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp k
    exact ⟨i,j,q⟩

def yadinScale (G : Type) [Group G] [Fintype G] :=
  √(2*Theta G*orderR G*logN G)

theorem scale_identity (G : Type) [Group G] [Fintype G] :
    yadinScale G = threshold G := by
  have d : 2*Theta G*logN G = yCenter G := by
    rcases (logN_range G).1.eq_or_lt with e|h
    · obtain ⟨a,b⟩ := y_range G
      rw [← e,mul_zero]
      linarith
    · exact (yadin_identity h).2.2.1
  apply congrArg Real.sqrt
  rw [← d]
  ring

/-- The original one-set experiment, with equal positions permitted. -/
theorem yadin (F : ℕ → Type) [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    (n : Tendsto (fun i => (Fintype.card (F i):ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => wordCoverage (F i) ⌈(1+ε)*yadinScale (F i)⌉₊) atTop (𝓝 1) ∧
    Tendsto (fun i => wordCoverage (F i) ⌊(1-ε)*yadinScale (F i)⌋₊) atTop (𝓝 0) := by
  simp only [word_identity,scale_identity]
  exact one_set_question (T := fun i => host (F i)) n hε

open Profile

/-- The two capped rows use exactly the same sample and the same marks. -/
theorem table_formula {p : ℝ} (hp : 0 ≤ p) (h : ℕ) {F : Scores G → ℝ} (t : Test F) :
    HasSum (fun z : Finset G → ℕ =>
      (∏ U, mass (cell p U) (z U)) * F (diagonalRead univ h (∑ U, mask U (z U))))
      (idealTable univ h p F) := by
  simpa only [cell_formula] using ideal_sum hp h t

def pairedDistance (t : Play) :=
  TV (realTable (univ : Finset t.G) t.s t.m t.h t.p) (idealTable univ t.h t.p)

/-- The estimates are uniform in all labels and also in the overflow budget.
The first line is on the original sample. The last line is the survival error
against the product over conjugacy classes. -/
theorem inspection_theorem (hc : 0 < c) (hC : c < C) (hA : 0 < A) :
    ∃ N : ℝ, ∀ t : Play, N ≤ t.n → t.Fits c C A →
      sample t.G t.s t.m t.p (fun S => flag (Profile.discrepancy t.h S)) ≤ pairedDistance t ∧
      pairedDistance t ≤ constant c A * (t.x*t.p) * (t.lam + t.lam^2) ∧
      (∀ U : Finset t.G, ∀ r : Rule, ∀ l : ℕ,
        inspection U t.s t.m t.h t.p r l ≤ uniformCost c A*(t.x*t.p)*((l:ℝ)+1)^2) ∧
      (∀ r : Rule, |survive (t.D r) - t.classValue| ≤ uniformCost c A * (t.x*t.p)) := by
  have e := uniform_regime hc hC hA (fun _ => True)
  have v : ∀ᶠ t in family c C A (fun _ => True), t.Fits c C A :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h.1)
  obtain ⟨N,q⟩ := uniformity (prepare hc hA e v)
  refine ⟨N,fun t m b => ?_⟩
  have d := q t m b trivial
  exact ⟨simultaneous_agreement ..,d.paired,d.censored,d.survival_rate⟩

/-- Fixed positive limiting intensity with opposite signs for uniform sets
and for the two independent schemes. -/
theorem sharp_survival (s : Scheme) :
    ∃ T : ℕ → Play, Regime atTop T ∧
      (∀ i, (T i).h = 1 ∧ (T i).s = s) ∧
      Tendsto (fun i => (T i).lam) atTop (𝓝 (1/10^24)) ∧
      ∀ᶠ i in atTop, ∀ r : Rule,
        (1/10^24)/256*((T i).x*(T i).p) ≤ direction s *
          ((T i).classValue-survive ((T i).D r)) :=
  signed_examples s

end Article

end Bases
