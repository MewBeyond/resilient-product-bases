import Bases.Classes

/-!
# Independent blocks and the uncapped product formula

The final product series ranges over all assignments of natural numbers to
cells. Zero-rate cells contribute deterministically zero.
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

variable {J : Finset G}

omit [Group G] in
lemma stable_cut (K : Finset G) (h : ℕ) (f : Finset G → ℝ) :
    Stable K h (fun x => f (missing h x ∩ K)) := by
  intro x y q
  apply congrArg f
  ext i
  simp only [missing,mem_inter,mem_filter,mem_univ,true_and]
  by_cases e : i ∈ K
  · have := q i e
    simp only [e,and_true]
    omega
  simp [e]

omit [Group G] in
lemma cut_translate {y : G → ℕ} (e : ∀ i ∈ K, y i = 0) (x : G → ℕ) (h : ℕ) :
    missing h (x+y) ∩ K = missing h x ∩ K := by
  ext i
  by_cases q : i ∈ K
  · simp [missing,q,e i q]
  simp [q]

lemma law_cut (h : ℕ) (p : ℝ) (K : Finset G) (f : Finset G → ℝ) :
    reference G h p (fun S => f (S∩K)) =
    Switch.model reps h p (pool K) (fun x => f (missing h x ∩ K)) :=
  coupled_local h p K _ (stable_cut _ _ _)

lemma block_law (p : ℝ) (h : ℕ) (e : Disjoint (pool K) (pool J))
    (f g : Finset G → ℝ) :
    reference G h p (fun S => f (S∩K)*g (S∩J)) =
    reference G h p (fun S => f (S∩K)) * reference G h p (fun S => g (S∩J)) := by
  let q := fun S : Finset G => f (S∩K)*g (S∩J)
  have r : reference G h p q = reference G h p (fun S => q (S∩(K∪J))) := by
    apply Law.congr
    intro S
    simp [q,inter_assoc]
  rw [r,law_cut,law_cut,law_cut,
    show pool (K∪J) = pool K ∪ pool J by
      ext a; simp only [pool,mem_biUnion,mem_union]; grind]
  unfold Switch.model
  rw [sum_union e,Law.conv,← Law.mulR]
  apply support_congr e
  intro x hx
  rw [← Law.mul]
  apply support_congr e.symm
  intro y hy
  simp only [q,inter_assoc]
  have a : (K∪J)∩K = K := by ext; simp
  have b : (K∪J)∩J = J := by ext; simp
  rw [a,b,cut_translate hy,add_comm x,cut_translate hx]

lemma split_orbit (g : G) : Disjoint (pool (orbit g)) (pool (orbit g)ᶜ) := by
  apply pool_disjoint
  intro x hx y hy
  rw [orbit_eq hx]
  exact mem_compl.mp hy

end

section

variable {α β ι : Type}

lemma double_sum {F : α × β → ℝ} {w : α → ℝ} {x : ℝ} (nn : 0 ≤ F)
    (row : ∀ i, HasSum (fun j => F (i,j)) (w i)) (total : HasSum w x) : HasSum F x := by
  have eq : (fun i => ∑' j, F (i,j)) = w := funext fun i => (row i).tsum_eq
  have sm : Summable F := (summable_prod_of_nonneg nn).mpr
    ⟨fun i => (row i).summable, eq.symm ▸ total.summable⟩
  exact (sm.hasSum.prod_fiberwise row).unique total ▸ sm.hasSum

variable {J : Finset ι} {h : ℕ} {f : (ι → ℕ) → ℝ}

lemma uncapped_fin {n : ℕ} (K : Fin n → Finset ι) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hf : Stable J h f) (nf : ∀ z, 0 ≤ f z) :
    HasSum (fun z : Fin n → ℕ => (∏ i, mass (v i) (z i)) * f (∑ i, mask (K i) (z i)))
      ((∑ i, mark h (K i) (v i)) f) := by
  induction n generalizing f with
  | zero =>
    convert hasSum_fintype (fun z : Fin 0 → ℕ => (∏ i, mass (v i) (z i)) *
      f (∑ i, mask (K i) (z i))) using 1
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff, Fin.sum_univ_succ,
      Law.conv]
    let tail := ∑ i : Fin n, mark h (K i.succ) (v i.succ)
    let F := fun i => tail (fun y => f (mask (K 0) i+y))
    have out : HasSum (fun i => mass (v 0) i * F i) ((pois h (v 0)) F) := by
      apply capped_hasSum (hv 0)
      intro i hi
      apply tail.congr
      intro y
      apply hf
      intro j _
      simp only [Pi.add_apply]
      apply cap_add
      by_cases hm : j ∈ K 0 <;> simp [mask,hm,hi]
    refine double_sum ?_ ?_ out
    · intro z
      exact mul_nonneg (prod_nonneg fun i _ => mass_nn (hv i) _) (nf _)
    intro i
    have ht := ih (fun j => K j.succ) (v := fun j => v j.succ) (fun j => hv j.succ)
      (hf.shift (mask (K 0) i)) (fun y => nf (y+mask (K 0) i))
    simpa only [F, tail, Function.comp_apply, Fin.prod_univ_succ, Fin.sum_univ_succ,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc, add_comm (mask (K 0) i)]
      using ht.mul_left (mass (v 0) i)

lemma uncapped [Fintype α] (K : α → Finset ι) {v : α → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hf : Stable J h f) (nf : ∀ z, 0 ≤ f z) :
    HasSum (fun z : α → ℕ => (∏ i, mass (v i) (z i)) * f (∑ i, mask (K i) (z i)))
      ((∑ i, mark h (K i) (v i)) f) := by
  let e := (Fintype.equivFin α).symm
  rw [← (e.arrowCongr (Equiv.refl ℕ)).hasSum_iff, ← Equiv.sum_comp e]
  refine (uncapped_fin (K ∘ e) (fun i => hv (e i)) hf nf).congr_fun ?_
  intro z
  simp only [Function.comp_apply]
  rw [← Equiv.prod_comp e (fun i => mass (v i) _), ← Equiv.sum_comp e (fun i => mask (K i) _)]
  simp [Equiv.arrowCongr_apply]

theorem reference_hasSum {G : Type} [Group G] [Fintype G] {p : ℝ}
    (hp : 0 ≤ p) (h : ℕ) (T : Finset G → ℝ) (nt : ∀ S, 0 ≤ T S) :
    HasSum (fun z : Finset G → ℕ =>
      (∏ U, mass (cellMass p U) (z U)) * T (missing h (∑ U, mask U (z U))))
      (reference G h p T) := by
  have st : Stable univ h (fun x => T (missing h x)) := by simpa using stable_cut univ h T
  change HasSum _ (coupled G h p (fun x => T (missing h x)))
  rw [coupled_blocks G h hp _ st, powerset_univ]
  exact uncapped id (fun U => sum_nonneg fun i _ => pow_nonneg hp _) st (fun _ => nt _)

end

end Bases
