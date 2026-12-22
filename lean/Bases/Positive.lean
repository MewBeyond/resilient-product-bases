import Bases.Heavy
import Bases.PairTest
import Bases.Transitions

/-!
# Strict covariance in the second transition

The covariance inequality for the discrete tail passes to the critical
window and gives a strictly positive quantitative Gaussian gap.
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

variable {H : ι → ℕ} {L X : ι → ℝ}

lemma prior_normal (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (e : Tendsto (fun i => (u i-(H i:ℝ))/√(H i:ℝ)) l (𝓝 x)) :
    Tendsto (fun i => √(H i:ℝ)*prior (u i) (H i)) l (𝓝 (bell x)) := by
  have s := scale_ratio hh e
  have t := ratio_grows hh s one_pos
  have c := local_normal (tendsto_natCast_atTop_iff.mp hh) t e
  have q := c.div s one_ne_zero
  rw [div_one] at q
  refine q.congr' ?_
  filter_upwards [eventually_pos hh,eventually_pos t] with i a b
  dsimp
  field_simp
  rw [prior_mark,mul_comm]

lemma common_influence (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (e : Tendsto (fun i => (u i-(H i:ℝ))/√(H i:ℝ)) l (𝓝 x))
    (r : Tendsto (fun i => v i/(H i:ℝ)) l (𝓝 y)) :
    Tendsto (fun i => v i*prior (u i) (H i)^2) l (𝓝 (y*bell x^2)) := by
  refine (r.mul ((prior_normal hh e).pow 2)).congr' ?_
  filter_upwards [eventually_pos hh] with i a
  rw [mul_pow,sq_sqrt a.le,← mul_assoc,div_mul_cancel₀ _ a.ne']

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b : ℝ}

namespace Spot

variable (e : Spot l T q j g t b)
include e

lemma two_gap [l.NeBot] [l.IsCountablyGenerated] (f : j = 2) :
    2/3*bell t^2 ≤ Phi2 t - (Phi t)^2 := by
  have a := common_influence e.grows (e.mean_edge (by omega)) (e.common_scale f)
  have s := (e.critical_fail (by omega)).const_sub 1
  rw [sub_sub_cancel] at s
  refine le_of_tendsto_of_tendsto a ((e.class_two f).sub (s.pow 2)) ?_
  filter_upwards [e.prob] with i p
  obtain ⟨y,hy,h⟩ := e.orbit_pair f i
  rw [h,Play.Q,← pair_clear_term p.1 _ hy,coupled_peers p.1 hy]
  exact shared_lower _ _ (common_nn ..)

end Spot

theorem normal_gap (t : ℝ) :
    0 < 2/3*bell t^2 ∧ 2/3*bell t^2 ≤ Phi2 t - (Phi t)^2 := by
  have hh : alpha 2 < alpha 2+1 := lt_add_one _
  have a : 0 < alpha 2 := barrier_pos (stretch_gt (by decide))
  have v := integer_super (tendsto_log_atTop.comp signed_witness.large) (add_pos a one_pos)
  exact ⟨by have := bell_pos t; positivity,(signed_witness.super (by decide) hh v .coin t).two_gap rfl⟩

end

end Bases
