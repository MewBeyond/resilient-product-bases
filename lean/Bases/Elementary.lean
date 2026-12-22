import Bases.Benchmarks
import Bases.Matching

/-!
# A sharp example on groups of exponent two

Vector spaces over the binary field give the sequence for the uniform law.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

lemma rootless {G : Type} [Group G] [Fintype G] {g : G} (u : ∀ x : G, x*x ≠ g) :
    rt g = 0 := by
  rw [rt, Nat.cast_eq_zero,roots]
  exact card_filter_eq_zero_iff.mpr fun x _ => u x

abbrev Cube (k : ℕ) := Multiplicative (fq 2 k)
def cubeLabels (k : ℕ) := ({1} : Finset (Cube k))ᶜ

lemma cube_free (k : ℕ) (g : Cube k) (v : g ∈ cubeLabels k) (x : Cube k) :
    x*x ≠ g := by
  have z : x*x = 1 := by
    apply Multiplicative.toAdd.injective
    exact CharTwo.add_self_eq_zero x.toAdd
  rw [z]
  exact fun h => mem_compl.mp v (mem_singleton.mpr h.symm)

lemma cube_core (k : ℕ) : CoreLabels (cubeLabels k) (1/2) := by
  refine ⟨le_rfl,by simp [cubeLabels],fun g e => rootless (cube_free k g e),fun g _ => comm_rate g⟩

def cubeTest (k : ℕ) := (host (Cube k)).bench .uniform (1/2)

lemma uniform_deviation {G : Type} [CommGroup G] [Fintype G] (K : Finset G)
    (a : ∀ g ∈ K, ∀ x : G, x*x ≠ g) (m : ℕ) (p : ℝ)
    (s : Matches G .uniform m p) (hp : 0 < p) (hs : p ≤ 1/10000) (t : 32 ≤ scale G p)
    (b : scale G p*p ≤ 1) (lo : 1/2 ≤ ∑ g ∈ K, failure 1 p g) (r : Rule) :
    scale G p*p/128 ≤ |∑ g ∈ K, (marg (actual G r .uniform m 1 p) g -
      marg (reference G 1 p) g)| := by
  have hm := (s.resolve_left (by decide)).2
  have x : 0 ≤ scale G p*p := mul_nonneg (scale_nn ..) hp.le
  refine le_trans ?_ (neg_le_abs _)
  rw [←sum_neg_distrib]
  refine le_trans (b := ∑ g ∈ K, scale G p*p/32*failure 1 p g) ?_ ?_
  · rw [← mul_sum]
    have h := mul_le_mul_of_nonneg_left lo x
    change scale G p*p/128 ≤ _
    linarith
  · apply sum_le_sum
    intro g v
    rw [neg_sub]
    exact fixed_marginal_gap (G := G) hp (by linarith) hm t b (a g v) r

theorem uniform_optimal : Optimal atTop cubeTest := by
  have u : Tendsto (fun k => (host (Cube k)).n) atTop atTop := by
    refine (fq_grow 2).congr fun i => ?_
    exact congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (Multiplicative.ofAdd (α := fq 2 i)))
  refine bench_optimal (T := fun k => host (Cube k)) (K := cubeLabels) (s := .uniform)
    u (by norm_num) cube_core ?_
  intro k m p s hp hs t b lo r
  exact uniform_deviation (cubeLabels k) (cube_free k) m p s hp hs t b lo r

end

end Bases
