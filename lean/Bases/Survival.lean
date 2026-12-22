import Bases.Passage
import Bases.Stability

/-!
# The unrestricted survival formula

Restrict a putative bad subsequence to a bounded or escaping range of means.
Use variation in the first range and the probability of no failures in the second.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma growth_survival (a : GrowingMean l T) (r : Rule) :
    Null l (fun i => survive ((T i).D r)) := by
  have v := nadd (e.near_hi.observed_vanish e a r) (nconst 2 e.risk_limit)
  refine nbound v ?_
  filter_upwards [e.has_bracket,e.selection] with i b m
  exact ⟨(survive_chance _).1,transfer_survive b m r _⟩

lemma growth_reference (a : GrowingMean l T) :
    Null l (fun i => survive (T i).Q) := e.near_p.vanishing_reference e a

lemma decondition (a : BoundedMean l T) (r : Rule) :
    Null l (fun i => TV ((T i).D r) ((T i).O r)) := by
  have t := nsub (e.near_lo.stable_O e a r) (e.near_hi.stable_O e a r)
  simp only [sub_sub_sub_cancel_right] at t
  refine nbound (nadd t (nconst 4 e.risk_limit)) ?_
  filter_upwards [e.has_bracket,e.selection] with i b m
  exact ⟨TV_nn ..,transfer_size b m r _⟩

lemma bounded_total (a : BoundedMean l T) : Limited l (fun i => total (T i).Q) :=
  e.near_p.limited_Q e a

lemma reference_bound (a : BoundedMean l T) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, total (T i).Q ≤ M := by
  obtain ⟨c,hc,q⟩ := e.bounded_total a
  exact ⟨c,hc,q.mono fun _ h => (le_abs_self _).trans h⟩

lemma diffuse {ε : ℝ} (h : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ i in l, ∀ j, marg (T i).Q j ≤ δ → row (T i).Q j ≤ ε*marg (T i).Q j := by
  obtain ⟨d,R,hd,_,hr⟩ := light_uniform h
  refine ⟨d,hd,?_⟩
  filter_upwards [e.prob,e.allowance,e.scale_grow.eventually (eventually_ge_atTop R)]
    with i p t s
  exact hr _ _ _ p t s

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

lemma small_nn {u : ι → ℝ} (hn : ∀ i, 0 ≤ u i)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, u i ≤ ε) : Null l u := by
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun i => hx.trans_le (hn i),?_⟩
  intro ε h
  exact (hs _ (half_pos h)).mono fun _ e => e.trans_lt (half_lt_self h)

lemma Regime.nonneg (e : Regime l T) : ∀ᶠ i in l, 0 ≤ (T i).lam :=
  e.prob.mono fun _ a => intensity_nn _ _ a.1

lemma Regime.split (e : Regime l T) {f : ι → ℝ}
    (a : ∀ {v : Filter ι}, v ≤ l → Regime v T → BoundedMean v T → Null v f)
    (b : ∀ {v : Filter ι}, v ≤ l → Regime v T → GrowingMean v T → Null v f) :
    Null l f := by
  refine tendsto_iff_eventually.mpr ?_
  intro p hp
  by_contra he
  have hf : ∃ᶠ i in l, ¬ p (f i) := by
    intro t
    exact he (t.mono fun _ u => not_not.mp u)
  let v := l ⊓ 𝓟 {i | ¬p (f i)}
  haveI : v.NeBot := frequently_iff_neBot.mp hf
  have hv : v ≤ l := inf_le_left
  have wt : ∀ᶠ i in v, ¬ p (f i) := eventually_inf_principal.mpr (.of_forall fun _ h => h)
  by_cases g : GrowingMean v T
  · obtain ⟨i,u,t⟩ := (wt.and ((b hv (e.weaken hv) g).eventually hp)).exists
    exact u t
  unfold GrowingMean at g
  rw [tendsto_atTop] at g
  push Not at g
  obtain ⟨m,hm⟩ := g
  have h' : ∃ᶠ i in v, (T i).lam < m := by
    intro t
    exact hm (t.mono fun _ u => le_of_not_gt u)
  let w := v ⊓ 𝓟 {i | (T i).lam < m}
  haveI : w.NeBot := frequently_iff_neBot.mp h'
  have hw : w ≤ v := inf_le_left
  have ew := e.weaken (hw.trans hv)
  have hb : BoundedMean w T := limited_of_nonneg ew.nonneg (c := m)
    (eventually_inf_principal.mpr (.of_forall fun i hi => le_of_lt hi))
  obtain ⟨i,u,t⟩ := ((wt.filter_mono hw).and ((a (hw.trans hv) ew hb).eventually hp)).exists
  exact u t

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma bounded_coin (h : BoundedMean l T) (r : Rule) :
    Null l (fun i => TV ((T i).O r) (T i).Q) := by
  obtain ⟨m,hm,b⟩ := e.reference_bound h
  apply small_nn (fun _ => TV_nn ..)
  intro ε he
  have t : 0 < ε/(8*m) := by positivity
  obtain ⟨δ,hδ,u⟩ := e.diffuse t
  obtain ⟨k,hk⟩ := exists_nat_gt (m/δ)
  have km := (div_lt_iff₀ hδ).mp hk
  have v := nadd (nconst (3^k)
    (nadd (e.near_p.relative_limit e k) (e.residue_zero k))) (e.near_p.penalty_limit e h)
  filter_upwards [e.prob,e.near_p.envelope e k r,e.near_p.envelope e 2 r,b,u,
    v.eventually (ge_mem_nhds (half_pos he))] with i p a d m0 s j
  have card := heavy_bound (T i).Q hδ (m0.trans km.le)
  have w := labelled_bound (observed_assoc _ r _ p) (reference_assoc _ _ _) d a card
  have h1 := (span_light t.le s).trans (mul_le_mul_of_nonneg_left m0 t.le)
  rw [show ε/(8*m)*m = ε/8 by field_simp] at h1
  apply w.trans
  unfold Play.Q at h1 ⊢
  linarith only [h1,j]

theorem labelled (h : BoundedMean l T) (r : Rule) :
    Null l (fun i => TV ((T i).D r) (T i).Q) :=
  nbound (nadd (e.decondition h r) (e.bounded_coin h r))
    (.of_forall fun _ => ⟨TV_nn ..,TV_triangle ..⟩)

theorem survival (r : Rule) :
    Null l (fun i => survive ((T i).D r) - (T i).classValue) := by
  simp_rw [← Play.surv_Q]
  exact e.split (fun _ v h => squeeze_abs (.of_forall fun _ => survive_change _ _) (v.labelled h r))
    (fun _ v h => nsub (v.growth_survival h r) (v.growth_reference h))

end Regime

end

end Bases
