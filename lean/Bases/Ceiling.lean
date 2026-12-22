import Bases.Exceptional
import Bases.PairLimit
import Bases.SmallTuples

/-!
# A universal covariance ceiling

The class size bounds the common fraction. Monotonicity in this fraction
and the Gaussian comparison give a sharp bound, including at criticality.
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

def shareCap (j : ℕ) : ℝ := 2/(2*j-1:ℝ)

lemma share_domain {j : ℕ} (hj : 2 ≤ j) : 0 < shareCap j ∧ shareCap j < 1 := by
  have h : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  unfold shareCap
  have a : 0 < 2*(j:ℝ)-1 := by linarith
  exact ⟨by positivity,(div_lt_one a).mpr (by linarith)⟩

lemma common_product (p : ℝ) (g : G) : cl g*common p g = scale G p := by
  rw [common,←mul_assoc,cl_cent,scale]

lemma common_exact (p : ℝ) (g : G) : (2*cl g-1)*common p g = 2*rate g*scale G p := by
  rw [← common_product p g,rate]
  have := cl_pos g
  field_simp

lemma class_fraction {j : ℕ} (hp : Chance p) (hj : 2 ≤ j) (a : (j:ℝ) ≤ cl g) :
    common p g ≤ shareCap j*mu p g := by
  have h : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have b : 0 < 2*(j:ℝ)-1 := by linarith
  rw [shareCap,div_mul_eq_mul_div,le_div_iff₀ b]
  linarith only [mul_le_mul_of_nonneg_right a (common_nn p g),mu_lo hp g,common_exact p g]

lemma class_guard {j : ℕ} (hp : Chance p) (hj : 2 ≤ j) (a : (j:ℝ) ≤ cl g)
    (w : g ≠ y) (h : ℕ) : cov (reference G h p) g y ≤
      excessPair h (mu p g) (shareCap j * mu p g) := by
  by_cases u : y ∈ orbit g
  · rw [coupled_peers hp.1 (mem_peers.mpr ⟨w.symm,u⟩)]
    exact excessPair_mono _ _ (common_nn ..) (class_fraction hp hj a)
  rw [independent_pair hp.1 u]
  have t := mul_nonneg (share_domain hj).1.le (mu_nn hp.1 g)
  exact (mul_nonneg t (sq_nonneg _)).trans (shared_lower _ _ t)

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

variable {j : ℕ} {ε β t : ℝ}

lemma peak_given (hj : 2 ≤ j) (he : 0 < ε)
    (c : 0 < t → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ g : (T i).G, (j:ℝ) ≤ cl g →
      failure (T i).h (T i).p g ≤ 1-Phi t+δ) :
    ∀ᶠ i in l, ∀ (r : Rule) (g y : (T i).G), (j:ℝ) ≤ cl g → g ≠ y →
      cov ((T i).D r) g y ≤ GaussianFlow.ceiling (shareCap j) t + ε := by
  have u := share_domain hj
  obtain ⟨R,δ,_,d,z⟩ := uniform_shape u.1 u.2 t (half_pos he)
  have g : ∀ᶠ i in l, 0 < t → ∀ y : (T i).G, (j:ℝ) ≤ cl y →
      failure (T i).h (T i).p y ≤ 1-Phi t+δ := by
    by_cases a : 0 < t
    · exact (c a _ d).mono fun _ h _ => h
    exact .of_forall fun _ v => False.elim (a v)
  filter_upwards [e.prob,g,e.scale_grow.eventually (eventually_ge_atTop (2*R)),
    e.covariance_small (half_pos he)] with i hp k l q r x y m w
  have u : R ≤ mu (T i).p x := le_trans (show R ≤ (T i).x/2 by linarith) (mu_half hp _)
  have h := (class_guard hp hj m w (T i).h).trans (z _ u (T i).h (fun h => k h x m))
  change cov (T i).Q x y ≤ _ at h
  linarith only [h,(abs_lt.mp (q r x y)).2]

theorem arcsine_ceiling (hj : 2 ≤ j) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ (r : Rule) (g y : (T i).G), (j:ℝ) ≤ cl g → g ≠ y →
      cov ((T i).D r) g y ≤ arcsin (shareCap j)/(2*π) + ε := by
  rw [← GaussianFlow.centered (share_domain hj).1 (share_domain hj).2]
  exact e.peak_given hj he fun h => False.elim (lt_irrefl 0 h)

theorem critical_ceiling [l.IsCountablyGenerated] (hj : 2 ≤ j) (he : 0 < ε)
    (b : BoundedMean l T)
    (c : Critical l (fun i => (T i).L) (fun i => (T i).h) (stretch j) β) :
    ∀ᶠ i in l, ∀ (r : Rule) (g y : (T i).G), (j:ℝ) ≤ cl g → g ≠ y →
      cov ((T i).D r) g y ≤
        GaussianFlow.ceiling (shareCap j) (normalShift (stretch j) β) + ε :=
  e.peak_given hj he fun _ δ hd =>
    (critical_upper e b (show 1 ≤ j by omega) c hd).mono fun _ u _ h => (u _ h).le

end Regime

end

end Bases
