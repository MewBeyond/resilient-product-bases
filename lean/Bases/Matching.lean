import Bases.Contacts
import Bases.Dimers

/-!
# Perfect matchings in a uniform subset

A nonidentity target in a group of exponent two gives a perfect matching.
Sampling without replacement changes its avoidance probability in the negative direction.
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

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

def freeAt (g : G) (S : Finset G) := flag (¬represented S g)

lemma void_at (g : G) (r : Rule) (S : Finset G) :
    missedBy {g} r 1 S = freeAt g S := by
  rw [missedBy,contains,singleton_subset_iff,missing_one_label,freeAt]
  apply congrArg flag
  apply propext
  constructor
  · rintro c ⟨a,ha,b,hb,w⟩
    exact c {a,b} (reps_pair.mpr (Or.inl w)) (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩)
  · intro c e he u
    obtain ⟨a,b,w,rfl⟩ := reps_iff.mp he
    exact c ⟨a,u (mem_insert_self a _),b,u (mem_insert_of_mem (mem_singleton_self b)),w⟩

lemma void_identity (g : G) (r : Rule) (P : Law (Finset G)) :
    marg (P.map (defects r 1)) g = P (freeAt g) :=
  P.congr (void_at g r)

omit [Fintype G] in
lemma free_anti (g : G) : Antitone (freeAt g) := by
  rintro S T h
  refine flag_mono ?_
  rintro v ⟨a,ha,b,hb,e⟩
  exact v ⟨a,h ha,b,h hb,e⟩

omit [Fintype G] in
lemma free_nonneg (g : G) (S : Finset G) : 0 ≤ freeAt g S := flag_nn _

def forbid (g x : G) := neighbors {g} x

omit [Fintype G] in
lemma forbid_iff : y ∈ forbid g x ↔ x*y=g ∨ y*x=g := by
  simp [forbid,mem_neighbors]

omit [Fintype G] in
lemma forbid_symm : y ∈ forbid g x ↔ x ∈ forbid g y := by
  rw [forbid_iff,forbid_iff,or_comm]

omit [Fintype G] in
lemma void_insert (e : x*x ≠ g) (S : Finset G) :
    freeAt g (insert x S) = freeAt g S * flag (Disjoint S (forbid g x)) := by
  rw [freeAt,freeAt,← flag_and]
  apply congrArg flag
  apply propext
  rw [disjoint_left]
  constructor
  · intro a
    constructor
    · rintro ⟨i,hi,j,hj,q⟩
      exact a ⟨i,mem_insert_of_mem hi,j,mem_insert_of_mem hj,q⟩
    · intro y hy r
      rcases forbid_iff.mp r with r|r
      · exact a ⟨x,mem_insert_self ..,y,mem_insert_of_mem hy,r⟩
      exact a ⟨y,mem_insert_of_mem hy,x,mem_insert_self ..,r⟩
  rintro ⟨a,b⟩ ⟨i,u,j,v,q⟩
  rw [mem_insert] at u v
  rcases u with rfl|u <;> rcases v with rfl|v
  · exact e q
  · exact b v (forbid_iff.mpr (.inl q))
  · exact b u (forbid_iff.mpr (.inr q))
  exact a ⟨_,u,_,v,q⟩

end

section

variable {G : Type} [CommGroup G] [Fintype G] {g : G} {m j : ℕ} {p : ℝ}

lemma comm_rate (g : G) : rate g = 1/2 := by
  have h : orbit g = {g} := by
    ext x
    rw [mem_orbit,mem_singleton]
    simp [mul_comm _ g,mul_assoc,eq_comm]
  rw [rate,cl,h,card_singleton,Nat.cast_one]
  norm_num

omit [Fintype G] in
lemma matched_free (e : ∀ x : G, x*x ≠ g) (S : Finset G) (x : G) :
    freeAt g (insert x S) =
      freeAt g S * (1 - flag (x ∈ S.image fun u => u⁻¹*g)) := by
  have q : Disjoint S (forbid g x) ↔ x ∉ S.image (fun u => u⁻¹*g) := by
    simp only [disjoint_left,forbid_iff,mem_image]
    constructor
    · rintro a ⟨u,hu,w⟩
      exact a hu (Or.inr (inv_mul_eq_iff_eq_mul.mp w).symm)
    · intro a u hu w
      rw [mul_comm x,or_self] at w
      exact a ⟨u,hu,inv_mul_eq_iff_eq_mul.mpr w.symm⟩
  rw [void_insert (e x),q,flag_not]

lemma oneMore_match (e : ∀ x : G, x*x ≠ g) (S : Finset G) :
    oneMore (freeAt g) S = freeAt g S * (1 - (S.card:ℝ)/orderR G) := by
  unfold oneMore
  simp_rw [matched_free e S]
  rw [Law.mul,Law.sub,Law.const,fair_indicator,card_image_of_injective _ (by
    intro x y h
    exact inv_injective (mul_right_cancel h))]

lemma matching_step (e : ∀ x : G, x*x ≠ g) (v : j ≤ Fintype.card G) :
    turn (freeAt g) (j+1)*(1-j/orderR G) = turn (freeAt g) j*(1-2*(j:ℝ)/orderR G) := by
  have a := oneMore_formula (freeAt g) v
  have b : turn (oneMore (freeAt g)) j = turn (freeAt g) j * (1-j/orderR G) := by
    rw [turn,turn,← Law.mulR]
    rw [fixed,dif_pos v]
    exact uniformOn_congr _ fun S h => by rw [oneMore_match e,(mem_powersetCard.mp h).2]
  rw [b,stepD] at a
  rw [mul_div_assoc]
  linarith

end

section

variable {G : Type} [CommGroup G] [Fintype G] {g : G} {m j : ℕ} {p : ℝ}

def matchBill (n j : ℝ) :=
  -(j*(j-1)/(2*n)) - j*(j-1)*(2*j-1)/(6*n^2)

lemma bill_step (n t : ℝ) : matchBill n (t+1) = matchBill n t + (-(t/n) - (t/n)^2) := by
  unfold matchBill
  ring

lemma match_factor {x : ℝ} (q : 0 ≤ x) (v : x < 1) :
    1-2*x ≤ exp (-x-x^2)*(1-x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x-x^2)) (sub_nonneg.mpr v.le)
  linarith [pow_nonneg q 3]

lemma match_upper (e : ∀ x : G, x*x ≠ g) (v : m ≤ Fintype.card G) :
    turn (freeAt g) m ≤ exp (matchBill (orderR G) m) := by
  induction m with
  | zero =>
    have h : turn (freeAt g) 0 ≤ 1 := Law.upper _ fun _ => flag_le _
    simpa [matchBill] using h
  | succ j ih =>
    have y : (j:ℝ) < orderR G := by unfold orderR;exact_mod_cast v
    have b := (div_lt_one (order_pos _)).mpr y
    have h := matching_step e (show j ≤ Fintype.card G by omega)
    rw [mul_div_assoc] at h
    apply le_of_mul_le_mul_right _ (sub_pos.mpr b)
    rw [h,Nat.cast_succ,bill_step,exp_add,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (match_factor (div_nonneg (Nat.cast_nonneg _) (order_pos G).le) b)
      (turn_nn (free_nonneg _) _)).trans ?_
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (mul_nonneg (exp_pos _).le (sub_nonneg.mpr b.le))

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma bill_saving {p : ℝ} (hx : 0 < x) (hp : 0 < p) (b : p ≤ 1)
    (s : y = x*p) (t : 32 ≤ x*p^2) :
    matchBill x y ≤ -(x*p^2/2)-x*p^3/16 := by
  have u : 32 ≤ y := by
    rw [s]
    linarith [mul_le_mul_of_nonneg_left (show p^2 ≤ p by nlinarith) hx.le]
  have r : y*(y/2)*y ≤ y*(y-1)*(2*y-1) := by
    have n : 0 ≤ y := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) n)
      (by linarith) n (by apply mul_nonneg n;linarith)
  have w : x*p^3/12 ≤ y*(y-1)*(2*y-1)/(6*x^2) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right r (by positivity))
    rw [s]
    field_simp
    linarith
  have a : y*(y-1)/(2*x) = x*p^2/2-p/2 := by rw [s]; field_simp
  rw [matchBill,a]
  linarith [mul_le_mul_of_nonneg_right t hp.le]

lemma gain_small (a₀ : 0 ≤ x) (a₁ : x ≤ 1) :
    x/2*exp y ≤ exp y - exp (y-x) := by
  have t : exp (-x) ≤ 1-x/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact (show 1 ≤ (1-x/2)*(x+1) by nlinarith).trans
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  rw [sub_eq_add_neg y x,exp_add]
  linarith [mul_le_mul_of_nonneg_left t (exp_pos y).le]

end

section

variable {G : Type} [CommGroup G] [Fintype G] {g : G} {m j : ℕ} {p : ℝ}

theorem fixed_marginal_gap (hp : 0 < p) (hc : p ≤ 1)
    (s : (m:ℝ) = orderR G*p) (t : 32 ≤ scale G p) (u : scale G p*p ≤ 1)
    (e : ∀ x : G, x*x ≠ g) (r : Rule) :
    scale G p*p/32 * failure 1 p g ≤ marg (reference G 1 p) g -
      marg (actual G r .uniform m 1 p) g := by
  have h : m ≤ Fintype.card G := by
    have v := s.trans_le (mul_le_of_le_one_right (order_pos G).le hc)
    unfold orderR at v
    exact_mod_cast v
  have v : rt g = 0 := by
    have a : roots g = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => e _ (mem_roots.mp h)
    simp [rt,a]
  have y : failure 1 p g = exp (-(orderR G*p^2/2)) := by
    rw [failure,psi_one,mu,comm_rate,v,scale]
    ring_nf
  have z := (match_upper e h).trans (exp_le_exp.mpr (bill_saving (order_pos G) hp hc s t))
  rw [reference_marg hp.le,y,actual,void_identity,sample]
  have w : scale G p*p = orderR G*p^3 := by unfold scale;ring
  rw [w] at u ⊢
  rw [show orderR G*p^3/32 = orderR G*p^3/16/2 by ring]
  have a := order_pos G
  exact (gain_small (by positivity) (by linarith)).trans (sub_le_sub_left z _)

end

end Bases
