import Mathlib.Algebra.QuadraticDiscriminant
import Bases.Reference

/-!
# Exponential moments for labels hit by independent marks

An independent mark appears in at most two factors. Insert the marks by
convolution and apply Cauchy–Schwarz only to those affected factors.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {α ι : Type}

lemma Law.cs (P : Law α) (f g : α → ℝ) :
    P (fun x => f x*g x)^2 ≤ P (fun x => f x^2)*P (fun x => g x^2) := by
  have a (u : ℝ) : 0 ≤ P (fun x => f x^2)*(u*u) +
      2*P (fun x => f x*g x)*u + P (fun x => g x^2) := by
    rw [← Law.mulR,← Law.mul,← Law.mulR,← Law.add,← Law.add]
    apply P.lower
    intro x
    linarith [sq_nonneg (f x*u+g x)]
  have h := discrim_le_zero a
  unfold discrim at h
  linarith

variable [Fintype ι]

def Twice (P : Law (ι → ℕ)) :=
  ∀ f : ι → ℕ → ℝ, (∀ i x, 0 ≤ f i x) →
    P (fun x => ∏ i, f i (x i)) ^ 2 ≤ ∏ i, P (fun x => f i (x i)^2)

lemma Twice.origin : Twice (0 : Law (ι → ℕ)) := by
  intro f _
  change (∏ i, f i 0) ^ 2 ≤ ∏ i, f i 0 ^ 2
  rw [prod_pow]

lemma Twice.add {P Q : Law (ι → ℕ)} (h : Twice P) (r : Twice Q) : Twice (P+Q) := by
  intro f hf
  let d := fun (i : ι) (a : ℕ) => √(Q (fun y => f i (a + y i)^2))
  have z (i : ι) (a : ℕ) : d i a ^2 = Q (fun y => f i (a + y i)^2) :=
    sq_sqrt (Q.lower fun _ => sq_nonneg _)
  rw [Law.conv]
  calc
    _ ≤ P (fun x => ∏ i, d i (x i))^2 := by
      apply pow_le_pow_left₀
      · exact P.lower fun x => Q.lower fun _ => prod_nonneg fun _ _ => hf _ _
      refine P.mono fun x => le_of_sq_le_sq ?_ (prod_nonneg fun _ _ => sqrt_nonneg _)
      rw [← prod_pow]
      simp_rw [z]
      exact r (fun i b => f i (x i+b)) (fun _ _ => hf _ _)
    _ ≤ _ := by
      have u := h d fun _ _ => sqrt_nonneg _
      simp_rw [z] at u
      simpa only [Law.conv,Pi.add_apply] using u

end

section

lemma Twice.pair {ι α : Type} [Fintype ι] (P : Law α) (v : α → ι → ℕ) (i j : ι)
    (h : ∀ k ∉ ({i,j}:Finset ι), ∀ x, v x k = 0) :
    Twice (P.map v) := by
  intro f _
  let A : Finset ι := {i,j}
  have a (x : α) : ∏ k, f k (v x k) =
      (∏ k ∈ A, f k (v x k))*∏ k ∈ Aᶜ, f k 0 := by
    rw [← prod_mul_prod_compl A]
    congr 1
    exact prod_congr rfl fun k e => by rw [h k (mem_compl.mp e)]
  have b : ∏ k, (P.map v) (fun x => f k (x k)^2) =
      (∏ k ∈ A, P (fun x => f k (v x k)^2))*(∏ k ∈ Aᶜ, f k 0)^2 := by
    rw [← prod_mul_prod_compl A,← prod_pow]
    congr 1
    exact prod_congr rfl fun k e => by
      rw [Law.map_apply]
      exact P.fixed fun x => by rw [h k (mem_compl.mp e)]
  rw [b,Law.map_apply]
  simp_rw [a]
  rw [Law.mulR,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases e : i=j
  · subst j
    simpa [A] using P.cs (fun x => f i (v x i)) (fun _ => 1)
  simp only [A,prod_pair e]
  exact P.cs (fun x => f i (v x i)) (fun x => f j (v x j))

variable {G : Type} [Group G] [Fintype G]

lemma reference_twice (G : Type) [Group G] [Fintype G] (p : ℝ) (h : ℕ) :
    Twice (coupled G h p) := by
  unfold coupled Switch.model
  generalize eq : pool (univ : Finset G) = S
  have u : S ⊆ pool (univ : Finset G) := eq.ge
  clear eq
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Twice.origin
  | @insert v S hv ih =>
    rw [sum_insert hv]
    obtain ⟨v₀,v₁⟩ := insert_subset_iff.mp u
    apply Twice.add _ (ih v₁)
    obtain ⟨g,_,q⟩ := mem_biUnion.mp v₀
    obtain ⟨x,y,_,rfl⟩ := reps_iff.mp q
    refine Twice.pair _ _ (x*y) (y*x) ?_
    intro k hk j
    rw [← labels_pair] at hk
    exact if_neg (mt mem_labels.mpr hk)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

theorem factorial_bound (hp : 0 ≤ p) (h : ℕ) (K : Finset G) {z : ℝ} (hz : 0 ≤ z) :
    reference G h p (fun S => z^(S∩K).card) ≤
    exp (((z^2-1)/2) * ∑ g ∈ K, failure h p g) := by
  let f := fun (i : G) (j : ℕ) => if j < h ∧ i ∈ K then z else 1
  have a (x : G → ℕ) : z^(missing h x ∩ K).card = ∏ i, f i (x i) := by
    have m : (univ.filter fun i => x i < h ∧ i ∈ K) = missing h x ∩ K := by
      ext; simp [missing]
    unfold f
    rw [prod_ite,m,prod_const,prod_const_one,mul_one]
  have b (i : G) : coupled G h p (fun x => f i (x i)^2) =
      if i ∈ K then 1+(z^2-1)*failure h p i else 1 := by
    by_cases hi : i ∈ K
    · rw [if_pos hi,← reference_marg hp,marg,joint,reference,Law.map_apply,
        ← Law.mul,← Law.const (coupled G h p) 1,← Law.add]
      apply Law.congr
      intro x
      by_cases hx : x i < h
      · simp [contains,missing,hx,f,hi]
      simp [contains,missing,hx,f,hi]
    simp [f,hi]
  rw [reference,Law.map_apply]
  simp_rw [a]
  apply le_of_sq_le_sq _ (exp_pos _).le
  refine (reference_twice G p h f (by intros;unfold f;split <;> positivity)).trans ?_
  simp_rw [b]
  rw [prod_ite_mem,univ_inter,sq (exp _),← exp_add,show ∀ a b : ℝ, a/2*b+a/2*b=a*b by intros;ring,
    mul_sum,Real.exp_sum]
  refine prod_le_prod ?_ fun i _ => by rw [add_comm];exact add_one_le_exp _
  intro i _
  have u := valid_failure hp h i
  linarith [mul_nonneg (sq_nonneg z) u.1,u.2]

end

end Bases
