import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Bases.Poisson

/-!
# Poisson differentiation and truncated factorial moments

Differentiation telescopes at the last point below the threshold. The truncated
second moment about this point controls the cost of two simultaneous failures.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def prior (x : ℝ) (n : ℕ) := if n = 0 then 0 else mass x (n-1)

@[simp] lemma prior_zero (x : ℝ) : prior x 0 = 0 := by simp [prior]
@[simp] lemma prior_step (x : ℝ) (i : ℕ) : prior x (i+1) = mass x i := by simp [prior]

lemma mass_diff (x : ℝ) (n : ℕ) :
    HasDerivAt (fun z => mass z n) (prior x n - mass x n) x := by
  have ht := (hasDerivAt_id' x).neg.exp
  cases n with
  | zero => simpa using ht
  | succ i =>
    apply ((ht.mul ((hasDerivAt_id' x).pow (i+1))).div_const (↑(i+1).factorial : ℝ)).congr_deriv
    simp only [prior_step,mass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Pi.pow_apply,Pi.neg_apply,Nat.add_sub_cancel]
    have t : (0 : ℝ) < i.factorial := by positivity
    field_simp
    ring

lemma psi_diff (x : ℝ) (h : ℕ) :
    HasDerivAt (psi h) (-prior x h) x := by
  induction h with
  | zero => simpa [show psi 0 = fun _ => 0 by ext; simp] using hasDerivAt_const x (0 : ℝ)
  | succ h ih =>
    rw [show psi (h+1) = fun z => psi h z + mass z h from funext (psi_step _)]
    exact (ih.add (mass_diff x h)).congr_deriv (by rw [prior_step]; ring)

lemma psi_continuous (h : ℕ) : Continuous (psi h) :=
  continuous_iff_continuousAt.mpr fun _ => (psi_diff _ _).continuousAt

lemma prior_tail (x : ℝ) (h : ℕ) : prior x h = psi h x - psi (h-1) x := by
  cases h with
  | zero => simp
  | succ i => simp [psi_step]

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

abbrev Sequence := ℕ → ℝ → ℝ

def delta (f : Sequence) : Sequence := fun i x => f i x - f (i+1) x
def Flow (h : ℕ) (f : Sequence) : Prop :=
  (∀ i x, HasDerivAt (f i) (-delta f i x) x) ∧ (∀ i ≥ h, ∀ x, f i x = 0)
def cutoff (h : ℕ) : Sequence := fun i => psi (h-i)
def energy (h : ℕ) (m : ℝ) (f : Sequence) (x : ℝ) :=
  ∑ i ∈ range h, mass x i * (f i (m-x))^2

lemma cutoff_flow (h : ℕ) : Flow h (cutoff h) := by
  constructor
  · intro i x
    simp only [delta,cutoff,← Nat.sub_sub]
    exact (psi_diff x _).congr_deriv (by rw [prior_tail])
  · intro i hi x
    simp [cutoff,Nat.sub_eq_zero_of_le hi]

lemma Flow.delta {f : Sequence} (e : Flow h f) : Flow h (Bases.delta f) := by
  constructor
  · intro i x
    exact ((e.1 i x).sub (e.1 (i+1) x)).congr_deriv (by unfold Bases.delta; ring)
  · intro i hi x
    rw [Bases.delta,e.2 i hi,e.2 _ (by omega),sub_self]

lemma prior_sum (x : ℝ) {g : ℕ → ℝ} (h : ℕ) (gh : g h = 0) :
    ∑ i ∈ range h, prior x i*g i = ∑ i ∈ range h, mass x i*g (i+1) := by
  cases h with
  | zero => simp
  | succ h =>
    rw [sum_range_succ',sum_range_succ (fun i => mass x i*g (i+1))]
    simp [gh]

lemma energy_diff {f : Sequence} (e : Flow h f) (m x : ℝ) :
    HasDerivAt (energy h m f) (energy h m (delta f) x) x := by
  have u (i : ℕ) : HasDerivAt (fun x => f i (m-x)) (delta f i (m-x)) x := by
    apply ((e.1 i (m-x)).comp x ((hasDerivAt_id' x).const_sub m)).congr_deriv
    ring
  have d (i : ℕ) := (mass_diff x i).mul ((u i).pow 2)
  apply (HasDerivAt.fun_sum (u := range h) (fun i _ => d i)).congr_deriv
  let g := fun i => f i (m-x)^2
  have hi := prior_sum x (g := g) h (by simp [g,e.2 h le_rfl])
  have z := congrArg (fun t : ℝ => t - ∑ i ∈ range h, mass x i*g (i+1)) hi
  dsimp only at z
  rw [sub_self] at z
  change _ = ∑ i ∈ range h, mass x i * (delta f i (m-x))^2
  rw [← add_zero (∑ i ∈ range h, mass x i * (delta f i (m-x))^2),← z,
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [g,delta,Pi.pow_apply,Nat.cast_ofNat]
  ring

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def marked (h : ℕ) (x : ℝ) (t : ℕ → ℝ) (i : ℕ) := mass x i * t (h-i)

lemma lower_shift (h : ℕ) (x : ℝ) (t f : ℕ → ℝ) :
    (∑ i ∈ range h, (marked h x t i * i) * f i) =
      x * ∑ i ∈ range (h-1), marked (h-1) x t i * f (i+1) := by
  cases h with
  | zero => simp
  | succ h =>
    rw [sum_range_succ',mul_sum]
    simp only [Nat.add_sub_cancel,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    refine sum_congr rfl fun i _ => ?_
    simp only [marked,Nat.add_sub_add_right,Nat.cast_succ]
    rw [mul_right_comm (mass x _) _ (_+1),mass_step]
    ring

lemma lower_one (h : ℕ) (x : ℝ) (t : ℕ → ℝ) :
    ∑ i ∈ range h, marked h x t i * i = x * ∑ i ∈ range (h-1), marked (h-1) x t i := by
  simpa only [mul_one] using lower_shift h x t (fun _ => 1)

lemma lower_two (h : ℕ) (x : ℝ) (t : ℕ → ℝ) :
    ∑ i ∈ range h, marked h x t i * i * (i-1:ℝ) =
      x^2 * ∑ i ∈ range (h-2), marked (h-2) x t i := by
  rw [lower_shift h x t (fun i => (i:ℝ)-1)]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,lower_one,← mul_assoc,← sq,
    Nat.sub_sub,one_add_one_eq_two]

lemma lower_square (h : ℕ) (x u : ℝ) (t : ℕ → ℝ) :
    ∑ i ∈ range h, marked h x t i * ((i:ℝ)-u)^2 =
      x^2 * (∑ i ∈ range (h-2), marked (h-2) x t i) +
      (1-2*u) * (x * ∑ i ∈ range (h-1), marked (h-1) x t i) +
      u^2 * ∑ i ∈ range h, marked h x t i := by
  rw [← lower_two h x t,← lower_one h x t,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma last_shift (a : ℕ) (x : ℝ) :
    x * psi (a-1) x = x*psi a x - (a:ℝ)*mass x a := by
  cases a with
  | zero => simp
  | succ a =>
    rw [psi_step,Nat.add_sub_cancel,Nat.cast_succ,mul_comm (_+1) (mass x _),mass_step]
    ring

lemma psi_variance (a : ℕ) (x u : ℝ) :
    (∑ i ∈ range (a+1), mass x i * ((i:ℝ)-u)^2) =
      ((x-u)^2+x)*psi (a+1) x - x*((a:ℝ)+1+x-2*u)*mass x a := by
  have e := lower_square (a+1) x u (fun _ => 1)
  simp only [marked,mul_one,Nat.add_sub_cancel,show a+1-2=a-1 by omega] at e
  change _ = x^2 * psi (a-1) x + (1-2*u)*(x*psi a x) + u^2*psi (a+1) x at e
  rw [e,sq x,mul_assoc x x,last_shift,psi_step]
  ring

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma psi_square_bound (hx : 0 ≤ x) (h : ℕ) (u : ℝ) :
    (∑ i ∈ range h, mass x i * ((i:ℝ)-u)^2) ≤ (x-u)^2+x := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2*u)
  set n := h+a
  have t : 0 ≤ (n:ℝ)+1+x-2*u := by
    rw [show (n:ℝ) = (h:ℝ)+a by exact Nat.cast_add _ _]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show h ≤ n+1 by omega))
    (fun _ _ _ => mul_nonneg (mass_nn hx _) (sq_nonneg _)))
  rw [psi_variance]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg hx t) (mass_nn hx _))).trans
    (mul_le_of_le_one_right (by positivity) (psi_le hx _))

lemma threshold_square (hx : 0 ≤ x) (h : ℕ) {u v : ℝ} (dv : 0 ≤ v)
    (t : ∀ i : ℕ, i < h → (i:ℝ)+v ≤ u) :
    v^2*psi h x ≤ (x-u)^2+x := by
  unfold psi
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (psi_square_bound hx h u)
  intro i hi
  rw [mul_comm,show ((i:ℝ)-u)^2 = (u-i)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dv
    (by linarith [t i (mem_range.mp hi)]) _) (mass_nn hx _)

lemma tail_count_bound (hx : 0 ≤ x) (a : ℕ) : x*psi a x ≤ (a:ℝ)*psi (a+1) x := by
  have e := lower_one (a+1) x (fun _ => 1)
  simp only [Nat.add_sub_cancel,marked,mul_one] at e
  unfold psi
  rw [← e,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    (mass_nn hx _)

lemma conditional_cancel (hx : 0 ≤ x) {a : ℕ} (ha : (a:ℝ) ≤ x) :
    x^2*psi (a-1) x - 2*(a:ℝ)*x*psi a x + (a:ℝ)^2*psi (a+1) x ≤ 0 := by
  have t := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
    (sub_nonpos.mpr (tail_count_bound hx a))
  rw [psi_step] at t
  rw [sq x,mul_assoc x x,last_shift,psi_step]
  linarith

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma mass_tilt (x : ℝ) (j : ℕ) :
    mass x j = exp (-x/2)*2^j*mass (x/2) j := by
  unfold mass
  rw [div_pow,neg_div,← mul_div_assoc,← mul_assoc,mul_right_comm (exp _),
    ← exp_add,show -(x/2) + -(x/2) = -x by ring]
  field_simp

lemma tail_tilt (hx : 0 ≤ x) (h : ℕ) : psi h x ≤ exp (h-x/2) := by
  have y : 0 ≤ x/2 := by positivity
  calc
    _ ≤ exp (h-x/2)*psi h (x/2) := by
      unfold psi
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mass_tilt x i]
      refine mul_le_mul_of_nonneg_right ?_ (mass_nn y i)
      have e : (2:ℝ)^i ≤ exp h := by
        calc
          _ ≤ (exp 1)^i := pow_le_pow_left₀ (by norm_num)
            (by linarith [add_one_le_exp 1]) _
          _ = exp i := by rw [← exp_nat_mul,mul_one]
          _ ≤ exp h := exp_le_exp.mpr (Nat.cast_le.mpr (mem_range.mp hi).le)
      rw [show (h:ℝ)-x/2 = -x/2+h by ring,exp_add]
      exact mul_le_mul_of_nonneg_left e (exp_pos _).le
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le (psi_le y h)

end

end Bases
