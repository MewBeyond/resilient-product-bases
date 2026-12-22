import Mathlib.Analysis.Complex.Polynomial.Basic
import Bases.Poisson

/-!
# Finite summands of a Poisson variable

A finite summand gives a polynomial factor of the generating function. Evaluating
at a complex root rules out a nonconstant factor. The proof uses absolute convergence.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

namespace Factor

variable {a b : ℕ → ℝ} {x : ℝ} {d : ℕ}

def fold (a b : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (j+1), a i * b (j-i)

def term (a : ℕ → ℝ) (z : ℂ) (n : ℕ) := (a n:ℂ) * z^n

lemma exp_mass (x : ℝ) (z : ℂ) :
    (∑' n, term (mass x) z n) ≠ 0 := by
  have u := (NormedSpace.expSeries_div_hasSum_exp ℂ ((x:ℂ)*z)).mul_left
    (Complex.exp (-x))
  rw [← Complex.exp_eq_exp_ℂ] at u
  have t : HasSum (term (mass x) z) (Complex.exp (-x)*Complex.exp ((x:ℂ)*z)) := by
    apply u.congr_fun
    intro n
    simp [term,mass,mul_pow]
    ring
  rw [t.tsum_eq]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

lemma sum_majorant (f : ∀ n, 0 ≤ b n) (p : 0 < a 0)
    (h : ∀ n, a 0 * b n ≤ mass x n) (z : ℂ) :
    Summable fun n => ‖term b z n‖ := by
  apply ((Real.summable_pow_div_factorial (x*‖z‖)).mul_left
    (exp (-x)/a 0)).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [term,norm_mul,Complex.norm_real,norm_pow,Real.norm_eq_abs,abs_of_nonneg (f n)]
  have hb := (le_div_iff₀ p).mpr ((mul_comm _ _).trans_le (h n))
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg z) n)).trans_eq ?_
  rw [mass,mul_pow]
  ring

lemma product_series (e : ∀ n, fold a b n = mass x n) (z : ℂ)
    (r : Summable fun n => ‖term a z n‖) (s : Summable fun n => ‖term b z n‖) :
    (∑' n, term a z n) ≠ 0 := by
  have v : (∑' n, term a z n)*(∑' n, term b z n) = ∑' n, term (mass x) z n := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm r s]
    apply tsum_congr
    intro n
    rw [term,← e,fold,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [term,term,Complex.ofReal_mul,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le
      (Nat.le_of_lt_succ (mem_range.mp hk))]
  intro t
  rw [t,zero_mul] at v
  exact exp_mass x z v.symm

end Factor

end

section

namespace Factor

variable {a b : ℕ → ℝ} {x : ℝ} {d : ℕ}

open Polynomial

lemma no_roots (u : ∀ n, 0 ≤ a n) (v : ∀ n, 0 ≤ b n)
    (e : ∀ n, fold a b n = mass x n) (t : ∀ n ≥ d, a n = 0) (z : ℂ) :
    ∑ n ∈ range d, term a z n ≠ 0 := by
  have p : 0 < a 0 := by
    refine (u 0).lt_of_ne ?_
    intro r
    have q := e 0
    simp [fold,← r,mass_zero] at q
    exact (exp_pos _).ne q
  have h (n : ℕ) : a 0*b n ≤ mass x n := by
    rw [← e,fold]
    simpa using single_le_sum (f := fun i => a i*b (n-i))
      (fun _ _ => mul_nonneg (u _) (v _)) (mem_range.mpr (Nat.succ_pos n))
  have a₀ (k : ℕ) (e : k ∉ range d) : term a z k = 0 := by
    simp [term,t _ (Nat.le_of_not_lt (mt mem_range.mpr e))]
  have s : Summable fun n => ‖term a z n‖ :=
    summable_of_ne_finset_zero (s := range d) fun n hn => by rw [a₀ n hn,norm_zero]
  have j := product_series e z s (sum_majorant v p h z)
  rwa [tsum_eq_sum a₀] at j

theorem no_finite_factor (u : ∀ n, 0 ≤ a n) (v : ∀ n, 0 ≤ b n)
    (e : ∀ n, fold a b n = mass x n) (t : ∀ n ≥ d+1, a n = 0)
    (s : ∑ n ∈ range (d+1), a n = 1) : a 0 = 1 := by
  let P : Polynomial ℂ := ∑ n ∈ range (d+1), C (a n : ℂ)*X^n
  have w (z : ℂ) : eval z P = ∑ n ∈ range (d+1), term a z n := by
    simp [P,eval_finset_sum,term]
  have r : P.degree ≤ 0 := by
    by_contra! h
    obtain ⟨z,hz⟩ := Complex.exists_root h
    exact no_roots u v e t z ((w z).symm.trans hz)
  have q : eval 0 P = eval 1 P := by
    rw [Polynomial.degree_le_zero_iff.mp r,eval_C,eval_C]
  rw [w,w,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos d))] at q
  · simpa [term,← Complex.ofReal_sum,s] using q
  · intro i _ ne
    simp [term,zero_pow ne]

end Factor

end

end Bases
