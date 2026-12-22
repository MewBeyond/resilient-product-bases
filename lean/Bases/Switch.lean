import Bases.Poisson
import Bases.SupportCost

/-!
# One support replacement and its relative error

Condition on the new support and compare its decrement with one computed before
forcing its vertices. Both decrements are bounded by the same off-event indicator.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

namespace Switch

variable {α ι : Type} {p : ℝ} {h : ℕ}
variable {A : Edges α} {e S : Finset α} {r : Rule} {R : ι → Edges α} {K : Finset ι} {v : ι → ℕ}

lemma to_force (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ)
    (A : Edges α) (v : ι → ℕ) (e S : Finset α) :
    test r R K h (insert e A) v S - test r R K h A v S =
      flag (e ⊆ S) * (test r R K h (insert e A) v S - test r R K h A v S) := by
  by_cases t : e ⊆ S
  · rw [flag_yes t,one_mul]
  · simp only [test,costs_off _ _ _ t,sub_self,mul_zero]

lemma shift_nn (R : ι → Edges α) (v : ι → ℕ) (e : Finset α) (j : ℕ) :
    v ≤ tag R e j + v := fun _ => Nat.le_add_left ..

lemma shift_error (he : e.Nonempty) :
    |forced r R K h A v e S -
      (test r R K h A (tag R e 1 + v) S - test r R K h A v S)| ≤
      ∑ f ∈ near A e, flag (f \ e ⊆ S) * test r R K h A v S := by
  rw [← sum_mul]
  by_cases ha : ∃ f ∈ near A e, f \ e ⊆ S
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (flag_union (near A e) fun f => f \ e ⊆ S) (flag_nn _))
    rw [flag_yes ha,one_mul]
    have a : test r R K h (insert e A) v (e ∪ S) ≤ test r R K h A v (e ∪ S) :=
      test_mono (subset_insert ..) Subset.rfl le_rfl
    have b : test r R K h A v (e ∪ S) ≤ test r R K h A v S :=
      test_anti _ _ _ _ _ _ subset_union_right
    have c : test r R K h A (tag R e 1 + v) S ≤ test r R K h A v S :=
      test_mono Subset.rfl Subset.rfl (shift_nn R v e 1)
    have d : 0 ≤ test r R K h (insert e A) v (e ∪ S) := flag_nn _
    have j : 0 ≤ test r R K h A (tag R e 1 + v) S := flag_nn _
    unfold forced
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [forced_free he (by simpa only [not_exists,not_and] using ha),sub_self,abs_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => flag_nn _) (flag_nn _)

variable [Fintype α]

def chance (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ)
    (p : ℝ) (A : Edges α) (v : ι → ℕ) := draw α p (test r R K h A v)

lemma switch_exact (hp : Chance p) (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ)
    (A : Edges α) (v : ι → ℕ) (e : Finset α) :
    chance r R K h p (insert e A) v - chance r R K h p A v =
      p^e.card * draw α p (forced r R K h A v e) := by
  unfold chance
  rw [← Law.sub]
  exact ((draw α p).congr (to_force r R K h A v e)).trans (force hp e _)

lemma chance_nn (r : Rule) (R : ι → Edges α) (K : Finset ι) (h : ℕ)
    (p : ℝ) (A : Edges α) (v : ι → ℕ) : 0 ≤ chance r R K h p A v :=
  (draw α p).lower fun _ => flag_nn _

lemma chance_mono {j : ℕ} (le : v ≤ tag R e j + v) :
    chance r R K h p A (tag R e j + v) ≤ chance r R K h p A v :=
  (draw α p).mono fun _ => test_mono Subset.rfl Subset.rfl le

end Switch

end

section

namespace Switch

variable {α ι : Type} {p : ℝ} {h : ℕ}
variable {A : Edges α} {e S : Finset α} {r : Rule} {R : ι → Edges α} {K : Finset ι} {v : ι → ℕ}

variable [Fintype α]

lemma edge_lower (hp : Chance p) (e : Finset α) :
    (1-p^e.card)*chance r R K h p A v ≤ chance r R K h p (insert e A) v := by
  have bound := draw_tilt hp e (test_anti r R K h A v)
  rw [force hp] at bound
  have g := switch_exact hp r R K h A v e
  unfold forced at g
  rw [Law.sub] at g
  have z : 0 ≤ draw α p (fun S => test r R K h (insert e A) v (e ∪ S)) :=
    (draw α p).lower fun _ => flag_nn _
  unfold chance at *
  linarith [mul_nonneg (pow_nonneg hp.1 e.card) z]

lemma pois_lower (hp : 0 ≤ p) (hh : 1 ≤ h) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (1-p)*f 0 ≤ pois h p f := by
  have t := two_masses hp hh hf
  exact le_trans (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg p) (hf 0))
    (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (exp_pos _).le hp) (hf 1))) t)

lemma edge_error (hp : Chance p) (he : e.Nonempty) :
    |chance r R K h p (insert e A) v -
      ((1-p^e.card)*chance r R K h p A v + p^e.card*chance r R K h p A (tag R e 1+v))| ≤
    (∑ f ∈ near A e, p^(e∪f).card) * chance r R K h p A v := by
  have b := (draw α p).bound (f := forced r R K h A v e)
    (g := fun S => test r R K h A (tag R e 1 + v) S - test r R K h A v S)
    fun S => shift_error (S := S) he
  rw [Law.sub,Law.sum] at b
  have bt := b.trans (sum_le_sum fun f (_ : f ∈ near A e) => draw_tilt hp (f \ e) (test_anti r R K h A v))
  rw [← sum_mul] at bt
  have et : ∀ f : Finset α, p^(e ∪ f).card = p^e.card * p^(f \ e).card := by
    intro f
    rw [← pow_add, ← card_union_of_disjoint (show Disjoint e (f \ e) from
      disjoint_left.mpr fun i hi hf => (mem_sdiff.mp hf).2 hi),union_sdiff_self_eq_union]
  simp_rw [et]
  rw [← mul_sum,mul_assoc]
  have g := switch_exact hp r R K h A v e
  have z : chance r R K h p (insert e A) v -
      ((1-p^e.card)*chance r R K h p A v + p^e.card*chance r R K h p A (tag R e 1+v)) =
      p^e.card*(draw α p (forced r R K h A v e) -
        (chance r R K h p A (tag R e 1 + v) - chance r R K h p A v)) := by linarith
  rw [z,abs_mul,abs_of_nonneg (pow_nonneg hp.1 e.card)]
  exact mul_le_mul_of_nonneg_left bt (pow_nonneg hp.1 _)

def bill (p : ℝ) (A : Edges α) (e : Finset α) :=
  (p^e.card)^2 + ∑ f ∈ near (A.erase e) e, p^(e∪f).card

def step (p : ℝ) (h : ℕ) (R : ι → Edges α) (e : Finset α) :=
  (pois h (p^e.card)).map (tag R e)

omit [Fintype α] in
lemma tag_zero (R : ι → Edges α) (e : Finset α) : tag R e 0 = 0 := by
  funext i
  simp [tag]

lemma local_bound (hp : Chance p) (hh : 1 ≤ h) (he : e.Nonempty) {B : Edges α}
    (ha : A ⊆ B.erase e) :
    |chance r R K h p (insert e A) v -
      step p h R e (fun y => chance r R K h p A (y+v))| ≤
      bill p B e * chance r R K h p A v := by
  have a := trial_error (pow_nonneg hp.1 e.card) hh
    (f := fun j => chance r R K h p A (tag R e j + v))
    (fun _ => chance_nn ..) (fun i => chance_mono (shift_nn R v e i))
  simp only [tag_zero,zero_add] at a
  have m : near A e ⊆ near (B.erase e) e := filter_subset_filter _ ha
  have b := (edge_error (r := r) (R := R) (K := K) (h := h) (A := A) (v := v) hp he).trans
    (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg m fun _ _ _ =>
      pow_nonneg hp.1 _) (chance_nn ..))
  unfold step bill
  rw [Law.map_apply,add_mul]
  obtain ⟨u,v⟩ := abs_le.mp a
  obtain ⟨j,k⟩ := abs_le.mp b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Switch

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def Close (t a b : ℝ) := a ≤ exp t * b ∧ b ≤ exp t * a

namespace Close

lemma zero (a : ℝ) : Close 0 a a := by simp [Close]

lemma symm (h : Close x a b) : Close x b a := ⟨h.2,h.1⟩

lemma trans (hab : Close x a b) (hbc : Close y b c) : Close (x+y) a c := by
  unfold Close
  rw [exp_add]
  refine ⟨hab.1.trans ?_,hbc.2.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbc.1 (exp_pos _).le
  · rw [mul_comm (exp x),mul_assoc]
    exact mul_le_mul_of_nonneg_left hab.2 (exp_pos _).le

lemma mono (h : Close x a b) (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) : Close y a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxy) hb),
   h.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxy) ha)⟩

lemma avg {α : Type} (P : Law α) {f g : α → ℝ} (h : ∀ i, Close x (f i) (g i)) :
    Close x (P f) (P g) := by
  unfold Close
  rw [← Law.mul,← Law.mul]
  exact ⟨P.mono fun i => (h i).1,P.mono fun i => (h i).2⟩

lemma half (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : c ≤ 2*a) (hb : c ≤ 2*b)
    (h : |a-b| ≤ x*c) : Close (2*x) a b := by
  refine ⟨?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ b by linarith)
    linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_left hb hx]
  · have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (show 0 ≤ a by linarith)
    linarith [(abs_le.mp h).1,mul_le_mul_of_nonneg_left ha hx]

lemma error (h : Close x a b) (hb : 0 ≤ b) : |a-b| ≤ (exp x-1)*b := by
  have ha : exp (-x)*b ≤ a := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos x)]
    exact h.2
  have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) hb
  have u := mul_le_mul_of_nonneg_right (add_one_le_exp x) hb
  exact abs_le.mpr ⟨by linarith,by linarith [h.1]⟩

end Close

end

end Bases
