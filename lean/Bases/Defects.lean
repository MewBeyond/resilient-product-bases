import Bases.Selection
import Bases.SupportCost

/-!
# Failure events, marginals and test functions

A joint probability refers to containment of a specified set in the random
failure set. Variation tests take values in the unit interval.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {α ι : Type}

def missing [Fintype ι] (h : ℕ) (x : ι → ℕ) : Finset ι := univ.filter (fun i => x i < h)
def contains (K S : Finset ι) : ℝ := flag (K ⊆ S)
def joint (P : Law (Finset ι)) (K : Finset ι) := P (contains K)
def marg (P : Law (Finset ι)) (i : ι) := joint P {i}
def bit (i : ι) (S : Finset ι) := flag (i ∈ S)
def cov (P : Law (Finset ι)) (i j : ι) := joint P {i,j} - marg P i*marg P j

lemma short_missing [Fintype ι] (K : Finset ι) (h : ℕ) (x : ι → ℕ) :
    contains K (missing h x) = Switch.short K h x := by
  unfold contains Switch.short
  apply congrArg flag
  simp [missing,subset_iff]

lemma joint_map [Fintype ι] (h : ℕ) (P : Law (ι → ℕ)) (K : Finset ι) :
    joint (P.map (missing h)) K = P (Switch.short K h) :=
  P.congr (short_missing K h)

lemma marg_bit (P : Law (Finset ι)) (i : ι) : marg P i = P (bit i) :=
  P.congr fun _ => congrArg flag (propext singleton_subset_iff)

lemma joint_pair (P : Law (Finset ι)) (i j : ι) :
    joint P {i,j} = P (fun S => bit i S*bit j S) := by
  refine P.congr fun S => ?_
  rw [bit,bit,← flag_and,contains,insert_subset_iff,singleton_subset_iff]

lemma joint_chance (P : Law (Finset ι)) (K : Finset ι) : Chance (joint P K) :=
  ⟨P.lower fun _ => flag_nn _,P.upper fun _ => flag_le _⟩

lemma marg_chance (P : Law (Finset ι)) (i : ι) : Chance (marg P i) := joint_chance P {i}

lemma joint_mono (P : Law (Finset ι)) {K J : Finset ι} (s : J ⊆ K) :
    joint P K ≤ joint P J :=
  P.mono fun _ => flag_mono fun t => s.trans t

lemma bit_mono (i : ι) : Monotone (bit i) := fun _ _ h => flag_mono fun hi => h hi
lemma bit_chance (i : ι) (S : Finset ι) : Chance (bit i S) := ⟨flag_nn _,flag_le _⟩

lemma cov_nn {P : Law (Finset ι)} (h : P.Associated) (i j : ι) : 0 ≤ cov P i j := by
  rw [cov,joint_pair,marg_bit,marg_bit]
  exact sub_nonneg.mpr (h _ _ (bit_mono _) (bit_mono _))

lemma missing_anti [Fintype ι] (h : ℕ) : Antitone (@missing ι _ h) := by
  intro x y e i hi
  simp only [missing,mem_filter,mem_univ,true_and] at *
  exact lt_of_le_of_lt (e i) hi

end

section

variable {α ι : Type}

variable [Fintype ι]

def off (i : ι) := (univ : Finset ι).erase i
def row (P : Law (Finset ι)) (i : ι) := ∑ j ∈ off i, cov P i j
def total (P : Law (Finset ι)) := ∑ i, marg P i
def spanRows (P : Law (Finset ι)) (U : Finset ι) := ∑ i ∈ U, row P i
def pairs (P : Law (Finset ι)) := ∑ i, ∑ j ∈ off i, joint P {i,j}

@[simp] lemma mem_off {i j : ι} : j ∈ off i ↔ j ≠ i := by simp [off]

lemma row_nn {P : Law (Finset ι)} (h : P.Associated) (i : ι) : 0 ≤ row P i :=
  sum_nonneg fun _ _ => cov_nn h _ _

lemma total_nn (P : Law (Finset ι)) : 0 ≤ total P :=
  sum_nonneg fun _ _ => (marg_chance P _).1

lemma span_nn {P : Law (Finset ι)} (h : P.Associated) (U : Finset ι) :
    0 ≤ spanRows P U := sum_nonneg fun _ _ => row_nn h _

lemma pairs_nn (P : Law (Finset ι)) : 0 ≤ pairs P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => (joint_chance P _).1

lemma sum_bits (S : Finset ι) : ∑ i : ι, bit i S = S.card := by
  have u (i : ι) : bit i S = if i ∈ S then (1:ℝ) else 0 := by simp [bit,flag]
  simp [u]

lemma total_card (P : Law (Finset ι)) : total P = P (fun S => (S.card:ℝ)) := by
  simp_rw [total,marg_bit,← Law.sum,sum_bits]

lemma pairs_le (P : Law (Finset ι)) : pairs P ≤ spanRows P univ + (total P)^2 := by
  rw [pairs,sq,total,sum_mul,spanRows,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [row]
  simp only [cov,sum_sub_distrib]
  have h := sum_le_sum_of_subset_of_nonneg (s := off i) (subset_univ _)
    (f := fun j => marg P i*marg P j)
    (fun j _ _ => mul_nonneg (marg_chance _ _).1 (marg_chance _ _).1)
  rw [← mul_sum,← mul_sum] at h
  rw [← mul_sum]
  linarith

end

section

variable {α ι : Type}

def Test (f : α → ℝ) := ∀ x, Chance (f x)
def variation (u v : (α → ℝ) → ℝ) := ⨆ f : α → ℝ, ⨆ _ : Test f, |u f - v f|
def TV (P Q : Law α) := variation P.avg Q.avg

variable {x y p : ℝ} {f : α → ℝ} {P Q R : Law α}

lemma Chance.dist (hx : Chance x) (hy : Chance y) : |x-y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

lemma Chance.affine (hp : Chance p) (hx : Chance x) (hy : Chance y) : Chance (p*x+(1-p)*y) := by
  have a := hp.1
  have b := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg a hx.1) (mul_nonneg b hy.1),
    by linarith [mul_le_of_le_one_right a hx.2,mul_le_of_le_one_right b hy.2]⟩

lemma Test.eval (hf : Test f) (P : Law α) : Chance (P f) :=
  ⟨P.lower fun i => (hf i).1,P.upper fun i => (hf i).2⟩

lemma Test.flag (f : α → Prop) : Test (fun x => Bases.flag (f x)) :=
  fun _ => ⟨flag_nn _,flag_le _⟩

lemma Test.comp {β : Type} (hf : Test f) (u : β → α) : Test (fun i => f (u i)) :=
  fun i => hf (u i)

lemma variation_le {u v : (α → ℝ) → ℝ} (hx : 0 ≤ x)
    (h : ∀ f, Test f → |u f-v f| ≤ x) : variation u v ≤ x := by
  refine ciSup_le fun f => ?_
  by_cases a : Test f
  · have : Nonempty (Test f) := ⟨a⟩
    exact ciSup_le (fun e => h f e)
  · simp [a,hx]

lemma le_variation {u v : (α → ℝ) → ℝ} (h : ∀ f, Test f → |u f-v f| ≤ 1) (a : Test f) :
    |u f - v f| ≤ variation u v := by
  have b : BddAbove (Set.range fun f : α → ℝ => ⨆ _ : Test f, |u f - v f|) := by
    refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases e : Test t <;> simp [e]
    exact h t e
  exact le_ciSup_of_le b f (by simp [a])

lemma TV_le (hx : 0 ≤ x) (h : ∀ f, Test f → |P f-Q f| ≤ x) : TV P Q ≤ x :=
  variation_le hx h

lemma Test.bound (hf : Test f) (P Q : Law α) : |P f - Q f| ≤ TV P Q :=
  le_variation (fun _ a => (a.eval P).dist (a.eval Q)) hf

lemma TV_nn (P Q : Law α) : 0 ≤ TV P Q :=
  (abs_nonneg _).trans ((Test.flag (fun _ => True)).bound P Q)

lemma TV_one (P Q : Law α) : TV P Q ≤ 1 :=
  TV_le zero_le_one fun _ a => (a.eval P).dist (a.eval Q)

lemma TV_symm (P Q : Law α) : TV P Q = TV Q P := by
  apply le_antisymm <;> apply TV_le (TV_nn _ _) <;> intro f hf <;>
    rw [abs_sub_comm] <;> exact hf.bound _ _

lemma TV_triangle (P Q R : Law α) : TV P R ≤ TV P Q + TV Q R :=
  TV_le (add_nonneg (TV_nn ..) (TV_nn ..)) fun _ hf =>
    (abs_sub_le _ (Q _) _).trans (add_le_add (hf.bound P Q) (hf.bound Q R))

lemma TV_map (P Q : Law α) (k : α → ι) : TV (P.map k) (Q.map k) ≤ TV P Q :=
  TV_le (TV_nn ..) fun _ hf => (hf.comp k).bound P Q

end

end Bases
