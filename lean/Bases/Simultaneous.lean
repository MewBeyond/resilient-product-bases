import Bases.ProjectionLaw
import Bases.Barrier
import Bases.LabelledRate

/-!
# Uniform control for the paired score table

The loop term is absorbed into the mean, even when the mean tends to zero.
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

variable {c C a b : ℝ} {s : Scheme} {m : ℕ}

lemma bulk (d : Window G p b h) :
    orderR G * exp (-scale G p) ≤ 2 * intensity G h p := by
  have u := psi_mono (scale_nn G p) d.cutoff
  rw [psi_one] at u
  have y := aggregate_lower (h := h) (G := G) d.pos.le
  have n := (order_pos G).le
  linarith only [y,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right d.half n) (psi_pos (scale_nn G p) d.cutoff).le,
    mul_le_mul_of_nonneg_left u n]

def slope (c a : ℝ) := 16 + 16*(a+2)/c

def constant (c a : ℝ) := 3000 * (slope c a)^2

lemma slope_ok (hc : 0 < c) (ha : 0 < a) : 4 ≤ slope c a := by
  unfold slope
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)

structure Prepared (t : Play) (c C a : ℝ) : Prop where
  positive : 0 < c
  allowance : 0 < a
  range : t.Fits c C a
  ready : Window t.G t.p (slope c a) t.h

lemma prepare {ι : Type*} {l : Filter ι} {T : ι → Play}
    (hc : 0 < c) (ha : 0 < a) (e : Regime l T)
    (r : ∀ᶠ i in l, (T i).Fits c C a) :
    ∀ᶠ i in l, Prepared (T i) c C a := by
  have u : Null l (fun i => fee (T i).G (slope c a) (T i).p) :=
    nconst _ e.xp_null
  filter_upwards [r,e.prob_null.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/100)),
    e.large.eventually (eventually_ge_atTop 4),
    e.scale_grow.eventually (eventually_ge_atTop 1),
    u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2048))] with i v y n x w
  exact ⟨hc,ha,v,v.2.1,y,slope_ok hc ha,n,v.2.2.2.2.2.1,x,w⟩

namespace Prepared

variable {t : Play} (d : Prepared t c C a)
include d

lemma screen :
    6*t.n*exp (t.h-slope c a*t.x/16) ≤ 6*(1/t.n)*exp (-t.x) := by
  have hc := d.positive
  have ha := d.allowance
  have u : t.h-slope c a*t.x/16 ≤ -(t.L+t.L) + -t.x := by
    have o : (16*(a+2)/c)*(c*t.L) = 16*(a+2)*t.L := by field_simp
    have h₂ := mul_le_mul_of_nonneg_left d.range.2.2.2.1 (by positivity : 0 ≤ 16*(a+2)/c)
    unfold slope
    linarith only [o,h₂,d.range.2.2.2.2.2.2]
  have n := t.n_pos
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr u) (by positivity : 0 ≤ 6*t.n)).trans_eq ?_
  rw [exp_add,exp_neg,exp_add,t.L_exp]
  field_simp

lemma xp : 1/t.n ≤ t.x*t.p := by
  have p := d.ready.hp
  have s : 1 ≤ t.x := d.ready.floor
  have q : 1/t.n ≤ t.p := by
    rw [div_le_iff₀ t.n_pos,mul_comm]
    exact s.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [p.1,p.2] : t.p^2 ≤ t.p) t.n_pos.le)
  exact q.trans (le_mul_of_one_le_left p.1 s)

lemma discarded :
    6*t.n*exp (t.h-slope c a*t.x/16) ≤ 12*(t.x*t.p)*t.lam := by
  have n := t.n_one
  have r : exp (-t.x) ≤ 2*t.lam :=
    (le_mul_of_one_le_left (exp_pos _).le n).trans (bulk d.ready)
  apply d.screen.trans
  have w := mul_le_mul (mul_le_mul_of_nonneg_left d.xp (by norm_num : (0:ℝ) ≤ 6)) r
    (exp_pos _).le (mul_nonneg (by norm_num) (mul_nonneg t.x_nn d.ready.pos.le))
  linarith only [w]

theorem paired :
    TV (realTable (univ : Finset t.G) t.s t.m t.h t.p) (idealTable univ t.h t.p) ≤
      constant c a*(t.x*t.p)*(t.lam + t.lam^2) := by
  have z := d.ready.inspect d.range.1 univ
  refine (z.trans (add_le_add le_rfl d.discarded)).trans ?_
  have m : 0 ≤ t.lam := intensity_nn _ _ d.ready.pos.le
  have u : 0 ≤ t.x*t.p := mul_nonneg t.x_nn d.ready.pos.le
  have b : 1 ≤ (slope c a)^2 := by nlinarith [d.ready.broad]
  change 1112*((slope c a)^2*(t.x*t.p))*(7/3*t.lam+t.lam^2) + _ ≤ _
  unfold constant
  linarith only [mul_le_mul_of_nonneg_right b (mul_nonneg u m),
    mul_nonneg (sq_nonneg (slope c a)) (mul_nonneg u (sq_nonneg t.lam)),mul_nonneg u m]

end Prepared

end Profile
end Bases
