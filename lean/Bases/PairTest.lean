import Bases.Motions

/-!
# The exact cost of separating two labels

A two-coordinate table differs from the product table by a checkerboard of
signed covariances. A single event captures the positive part.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {i j : ι} {f : Finset ι → ℝ}

def mixed (f : Finset ι → ℝ) (i j : ι) :=
  f {i,j}+f ∅-f {i}-f {j}

lemma mixed_bound (e : Test f) (i j : ι) : |mixed f i j| ≤ 2 := by
  rw [mixed,abs_le]
  have a := e ∅
  have b := e {i}
  have c := e {j}
  have d := e {i,j}
  unfold Chance at *
  constructor <;> linarith

lemma pair_review (P : Law (Finset ι)) (i j : ι) (f : Finset ι → ℝ) :
    review P {i,j} f = f ∅ + (f {i}-f ∅)*marg P i + (f {j}-f ∅)*marg P j +
      mixed f i j * joint P {i,j} := by
  have point (S : Finset ι) : f (S∩{i,j}) = f ∅ + (f {i}-f ∅)*bit i S +
      (f {j}-f ∅)*bit j S + mixed f i j*(bit i S*bit j S) := by
    have t : S∩{i,j} = (if i ∈ S then {i} else ∅) ∪ (if j ∈ S then {j} else ∅) := by
      ext y
      by_cases r : i ∈ S <;> by_cases u : j ∈ S <;> simp [r,u]
      grind
    rw [t]
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [bit,mixed,a,b,pair_comm j i]
    ring
  unfold review
  simp_rw [point,Law.add,Law.mul,Law.const,← marg_bit,← joint_pair]

lemma cov_clear (P : Law (Finset ι)) (i j : ι) :
    cov P i j = clear P {i,j} - (1-marg P i)*(1-marg P j) := by
  have t (S : Finset ι) : flag (Disjoint S {i,j}) =
      1-bit i S-bit j S+bit i S*bit j S := by
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;>
      simp [disjoint_insert_right,bit,a,b]
  unfold cov clear
  simp_rw [t,Law.add,Law.sub,Law.const,← marg_bit,← joint_pair]
  ring

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {i j : ι} {f : Finset ι → ℝ}

variable [Fintype ι]

lemma pair_split (e : i ≠ j) (P : Law (Finset ι)) (f : Finset ι → ℝ) :
    review P {i,j} f - review (separate P) {i,j} f = mixed f i j * cov P i j := by
  simp only [separate,pair_review,bits_marg (marg_chance P),
    bits_joint (marg_chance P),prod_pair e,cov]
  ring

def sameSide (i j : ι) (S : Finset ι) := flag (i ∈ S ↔ j ∈ S)

lemma pair_lower (P : Law (Finset ι)) (e : i ≠ j) : 2*cov P i j ≤ TV P (separate P) := by
  have h : mixed (sameSide i j) i j = 2 := by norm_num [mixed,sameSide,e,Ne.symm e]
  have t := pair_split e P (sameSide i j)
  rw [h] at t
  rw [← t]
  exact (le_abs_self _).trans
    ((Test.flag (fun S : Finset ι => i ∈ S ∩ {i,j} ↔ j ∈ S ∩ {i,j})).bound ..)

lemma pair_upper (hp : P.Associated) (e : i ≠ j) :
    TV P (separate P) ≤ 2*cov P i j+2*spanRows P ({i,j}ᶜ) := by
  have he := cov_nn hp i j
  have a : ∀ f, Test f → |review P {i,j} f - review (separate P) {i,j} f| ≤ 2*cov P i j := by
    intro f hf
    rw [pair_split e,abs_mul,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (mixed_bound hf ..) he
  have u : (separate P).Associated := harris (marg_chance _) _
  apply (TV_split hp u (U := {i,j}ᶜ) (by simp) (by ext x;rw [mem_union,mem_compl];simp only [mem_univ];tauto) (by positivity) a).trans
  simp [discrepancy,separate,spanRows,bits_row (marg_chance P),drift,bits_marg (marg_chance P)]

lemma pair_separate (hp : P.Associated) (e : i ≠ j) (Q : Law (Finset ι)) :
    |TV Q (separate P) - 2*cov P i j| ≤ TV Q P + 2*spanRows P ({i,j}ᶜ) := by
  have a := TV_triangle P Q (separate P)
  rw [TV_symm P Q] at a
  rw [abs_le]
  constructor
  · linarith [pair_lower P e,span_nn hp ({i,j}ᶜ)]
  · linarith [TV_triangle Q P (separate P),pair_upper hp e]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma central_complement (hp : 0 ≤ p) (h : ℕ) (g : G) :
    spanRows (reference G h p) ((orbit g)ᶜ) =
    spanRows (reference G h p) (residueSet g) := by
  have t : residueSet g = (orbit g)ᶜ.erase 1 := by
    ext x;rw [residueSet,mem_erase,mem_compl,mem_insert,mem_compl];tauto
  have u : cl (1:G)=1 := by rw [cl,orbit_unity,card_singleton,Nat.cast_one]
  rw [t,spanRows,spanRows]
  by_cases e : (1:G) ∈ (orbit g)ᶜ
  · rw [← add_sum_erase _ _ e,row_central hp h u,zero_add]
  rw [erase_eq_of_notMem e]

lemma pair_clear_term (hp : 0 ≤ p) (h : ℕ) (e : y ∈ peers g) :
    cov (reference G h p) g y =
      clear (reference G h p) {g,y} - (1-failure h p g)^2 := by
  have k : failure h p y = failure h p g := by rw [failure,failure,mu_orbit (mem_peers.mp e).2]
  rw [cov_clear,reference_marg hp,reference_marg hp,k,sq]

lemma pair_distance (hp : 0 ≤ p) (h : ℕ) (g : G) (t : (orbit g).card = 2)
    (A : Law (Finset G)) :
    |TV A (bits univ (failure h p)) - 2*(clear (reference G h p) (orbit g) -
      (1-failure h p g)^2)| ≤ TV A (reference G h p) +
        2*spanRows (reference G h p) (residueSet g) := by
  have r : (peers g).card = 1 := by rw [peers,card_erase_of_mem (self_orbit _),t]
  obtain ⟨y,hy⟩ := card_eq_one.mp r
  have e : y ∈ peers g := by rw [hy]; exact mem_singleton_self _
  have f : orbit g = {g,y} := by rw [← hy,peers,insert_erase (self_orbit _)]
  have v := pair_separate (reference_assoc G p h) (mem_peers.mp e).1.symm A
  rw [pair_clear_term hp _ e,← f,central_complement hp,separate,
    show marg (reference G h p) = failure h p from funext (reference_marg hp _)] at v
  exact v

end

end Bases
