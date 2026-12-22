import Bases.Heisenberg

/-!
# Optimal rates in all three schemes

Independent words on the binary extension give the third matching lower
bound. The final statement quantifies over the sampling scheme and both rules.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

namespace Heis

variable {k : ℕ} {g x y : Heis k}

lemma core (k : ℕ) : CoreLabels (active k) (3/4) := by
  refine ⟨by norm_num,?_,fun g t => rootless (graph t).free,?_⟩
  · have u : (active k)ᶜ ⊆ ({⟨0,0,0⟩,⟨0,0,1⟩} : Finset (Heis k)) := by
      rintro ⟨a,b,c⟩ h
      simp [active] at h
      rw [h.1,h.2]
      rcases bit c with t|t <;> simp [t]
    refine (card_le_card u).trans ?_
    exact (card_insert_le ..).trans (by simp)
  intro g hg
  apply mul_right_cancel₀ (order_pos (Heis k)).ne'
  rw [rate_order,half hg]
  ring

def wordTest (k : ℕ) := (host (Heis k)).bench .repeatDraw (3/4)

theorem word_optimal : Optimal atTop wordTest := by
  have a := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)
  have u : Tendsto (fun k => (host (Heis k)).n) atTop atTop := by
    refine (a.const_mul_atTop (by norm_num : (0:ℝ) < 2)).congr ?_
    intro k; exact (order k).symm
  refine bench_optimal (T := fun k => host (Heis k)) (K := active) (s := .repeatDraw)
    u (by norm_num) core ?_
  intro k m p s hp hs t _ lo r
  have hm : (m:ℝ) = orderR (Heis k)*p := (s.resolve_left (by decide)).2
  have x : 0 ≤ scale (Heis k) p*p := mul_nonneg (scale_nn ..) hp.le
  change scale (Heis k) p*p/128 ≤ _
  refine le_trans ?_ (le_abs_self _)
  refine le_trans (b := ∑ g ∈ active k, scale (Heis k) p*p/64*failure 1 p g) ?_ ?_
  · rw [← mul_sum]
    change 1/2 ≤ ∑ g ∈ active k, failure 1 p g at lo
    linarith only [mul_le_mul_of_nonneg_left lo x]
  exact sum_le_sum fun g e => Draws.word_marginal_gap (graph e) hp hs hm t ((core k).same g e) r

end Heis

end

section

/-- One finite group sequence in each sampling scheme saturates the rate, for both rules. -/
theorem all_optimal (s : Scheme) :
    ∃ T : ℕ → Play, (∀ i, (T i).h = 1 ∧ (T i).s = s) ∧ Optimal atTop T := by
  cases s with
  | coin => exact ⟨peak,fun _ => ⟨rfl,rfl⟩,peak_optimal⟩
  | uniform => exact ⟨cubeTest,fun _ => ⟨rfl,rfl⟩,uniform_optimal⟩
  | repeatDraw => exact ⟨Heis.wordTest,fun _ => ⟨rfl,rfl⟩,Heis.word_optimal⟩

end

end Bases
