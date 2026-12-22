import Bases.Divergence

/-!
# Independent Poisson approximation and total variation

Both the finite labelled distance and the distance to an uncapped Poisson count
equal half the sum of absolute atom errors. The maximizing event is explicit.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

variable {v : ι → ℝ} {g : ℕ → ℝ}

lemma bits_congr (hv : ∀ i, Chance (v i)) {f t : Finset ι → ℝ}
    (e : ∀ S ⊆ K, f S = t S) : bits K v f = bits K v t := by
  rw [bits_eq hv,bits_eq hv]
  exact sum_congr rfl fun S h => congrArg _ (e S (mem_powerset.mp h))

lemma bits_count_step (hv : ∀ i, Chance (v i)) (hi : i ∉ K) (g : ℕ → ℝ) :
    bits (insert i K) v (fun S => g S.card) =
      (1-v i)*bits K v (fun S => g S.card)+v i*bits K v (fun S => g (S.card+1)) := by
  rw [bits_step hv hi]
  congr 2
  exact bits_congr hv fun _ h => by rw [card_insert_of_notMem (fun p => hi (h p))]

lemma count_approx (hv : ∀ i, Chance (v i)) (K : Finset ι) {h : ℕ} (hh : 1 ≤ h)
    (hg : Test g) (e : ∀ i, h ≤ i → g i = g h) :
    |bits K v (fun S => g S.card)-pois h (∑ i ∈ K, v i) g| ≤ ∑ i ∈ K, (v i)^2 := by
  induction K using Finset.induction_on generalizing g with
  | empty => simp [bits_empty,pois_0]
  | @insert i K hi ih =>
    have ht (j : ℕ) := ih (hg.comp (fun n => j+n)) (fun n hn =>
      (e _ (by omega)).trans (e _ (by omega)).symm)
    have hs := sum_nonneg (s := K) (f := v) fun j _ => (hv j).1
    let F := fun j => pois h (∑ i ∈ K, v i) (fun n => g (j+n))
    have d : Test F := fun j => (hg.comp (fun n => j+n)).eval _
    have z := trial_error (hv i).1 hh (f := F) (fun j => (d j).1) (fun j => (d j).2)
    have a := abs_le.mp (ht 0)
    have t := ht 1
    simp only [zero_add] at a
    simp only [add_comm 1] at t
    rw [bits_count_step hv hi,sum_insert hi,sum_insert hi,← splitting (hv i).1 hs g e]
    unfold F at z
    simp only [zero_add,mul_one,add_comm 1] at z
    have c := sub_nonneg.mpr (hv i).2
    obtain ⟨b1,b2⟩ := abs_le.mp t
    obtain ⟨l,u⟩ := abs_le.mp z
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left a.1 c, mul_le_mul_of_nonneg_left b1 (hv i).1]
    · linarith [mul_le_mul_of_nonneg_left a.2 c, mul_le_mul_of_nonneg_left b2 (hv i).1]

end

section

variable {ι : Type} {P Q : Law (Finset ι)} {K J U H : Finset ι}
variable {i j : ι} {f : Finset ι → ℝ} {p a b : ℝ}

def expectation (x : ℝ) (g : ℕ → ℝ) := ∑' i, mass x i * g i
def countTV (P : Law (Finset ι)) (x : ℝ) :=
  variation (fun g => P (fun S => g S.card)) (expectation x)

lemma exp_sum {x : ℝ} {g : ℕ → ℝ} (hx : 0 ≤ x) (hg : Test g) :
    HasSum (fun i => mass x i*g i) (expectation x g) :=
  ((mass_sum x).summable.of_nonneg_of_le
    (fun i => mul_nonneg (mass_nn hx i) (hg i).1)
    (fun i => mul_le_of_le_one_right (mass_nn hx i) (hg i).2)).hasSum

lemma expectation_chance {x : ℝ} {g : ℕ → ℝ} (hx : 0 ≤ x) (hg : Test g) :
    Chance (expectation x g) :=
  ⟨(exp_sum hx hg).nonneg (fun i => mul_nonneg (mass_nn hx _) (hg i).1),
    hasSum_le (fun i => mul_le_of_le_one_right (mass_nn hx i) (hg i).2)
      (exp_sum hx hg) (mass_sum _)⟩

lemma countTV_nn (P : Law (Finset ι)) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ countTV P x :=
  (abs_nonneg _).trans (le_variation (u := fun g => P (fun S => g S.card)) (v := expectation x)
    (fun _ a => ((a.comp card).eval P).dist (expectation_chance hx a)) (Test.flag (fun _ => True)))

lemma poisson_comparison [Fintype ι] (P Q : Law (Finset ι)) :
    countTV P (total Q) ≤ TV P (separate Q) + ∑ i, marg Q i^2 := by
  refine variation_le (add_nonneg (TV_nn ..) (sum_nonneg fun _ _ => sq_nonneg _)) ?_
  intro g hg
  apply (abs_sub_le _ (separate Q (fun S => g S.card)) _).trans
  apply add_le_add ((hg.comp card).bound ..)
  refine le_of_tendsto ((tendsto_const_nhds.sub
    (exp_sum (total_nn Q) hg).tendsto_sum_nat).abs) ?_
  filter_upwards [eventually_gt_atTop (Fintype.card ι)] with h hh
  let f := fun i => if i < h then g i else (0:ℝ)
  have hf : Test f := by
    intro i
    unfold f
    split
    · exact hg i
    · exact ⟨le_rfl,zero_le_one⟩
  have z (i : ℕ) (hi : h ≤ i) : f i = 0 := if_neg (not_lt.mpr hi)
  have t := count_approx (marg_chance Q) univ (h := h) (by omega) hf
    (fun i hi => (z _ hi).trans (z h le_rfl).symm)
  rw [← total,pois_short (total_nn Q) le_rfl z,show (fun S : Finset ι => f S.card) =
      (fun S => g S.card) by
    ext S; exact if_pos ((card_le_univ S).trans_lt hh)] at t
  rw [sum_congr rfl (g := fun i => mass (total Q) i * g i)
    (fun i hi => by rw [show f i = _ from if_pos (mem_range.mp hi)])] at t
  exact t

lemma expectation_void (x : ℝ) :
    expectation x (fun i => flag (i = 0)) = exp (-x) := by
  unfold expectation
  rw [tsum_eq_single 0 (fun i hi => by simp [hi])]
  simp

lemma void_poisson (P : Law (Finset ι)) {x : ℝ} (hx : 0 ≤ x) :
    |survive P - exp (-x)| ≤ countTV P x := by
  have t := le_variation (u := fun g => P (fun S => g S.card)) (v := expectation x)
    (fun _ a => ((a.comp card).eval P).dist (expectation_chance hx a))
    (Test.flag (fun i => i = 0))
  simpa only [expectation_void x,card_eq_zero] using t

end

section

variable {α : Type}

def atomMass (P : Law α) (a : α) := P (fun x => flag (a=x))

lemma discrete_sum (P : Law α) (f : α → ℝ) :
    HasSum (fun a => atomMass P a*f a) (P f) := by
  obtain ⟨p,h⟩ := P
  change HasSum (fun a => p (fun x => flag (a=x))*f a) (p f)
  induction h with
  | point x =>
    exact (hasSum_ite_eq x (f x)).congr_fun fun y => by
      by_cases h : y=x <;> simp [flag,h]
  | mix s w hn hs m hm ih =>
    have v := hasSum_sum (s := s) (fun i hi => (ih i hi).mul_left (w i))
    exact v.congr_fun fun a => by simp only [sum_mul,mul_assoc]

lemma variation_event {u v : (α → ℝ) → ℝ} {p q : α → ℝ}
    (e : ∀ f, Test f → |u f-v f| ≤ 1)
    (a : ∀ f, Test f → HasSum (fun x => p x*f x) (u f))
    (b : ∀ f, Test f → HasSum (fun x => q x*f x) (v f))
    (c : HasSum (fun x => p x-q x) 0) :
    let t := fun x => flag (q x ≤ p x)
    variation u v = u t-v t ∧ HasSum (fun x => |p x-q x|) (2*variation u v) := by
  intro t
  have d (f : α → ℝ) (hf : Test f) : HasSum (fun x => (p x-q x)*f x) (u f-v f) :=
    ((a f hf).sub (b f hf)).congr_fun fun x => sub_mul ..
  have k : Test t := Test.flag _
  have g := d t k
  have value : variation u v = u t-v t := by
    refine le_antisymm ?_ ((le_abs_self _).trans (le_variation e k))
    apply variation_le (g.nonneg (fun x => by
      by_cases h : q x ≤ p x
      · exact mul_nonneg (sub_nonneg.mpr h) (flag_nn _)
      simp [t,h]))
    intro f hf
    apply abs_le.mpr
    constructor
    · rw [neg_le]
      have h : HasSum (fun x => (p x-q x)*(1-f x)) (-(u f-v f)) := by
        rw [← zero_sub (u f-v f)]
        exact ((c.sub (d f hf)).congr_fun (g := fun x => (p x-q x)*(1-f x))
          (fun _ => by ring))
      apply hasSum_le _ h g
      intro x
      by_cases r : q x ≤ p x
      · rw [show t x = 1 from flag_yes r]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (hf x).1) (sub_nonneg.mpr r)
      rw [show t x = 0 from flag_no r,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge r)) (sub_nonneg.mpr (hf x).2)
    apply hasSum_le _ (d f hf) g
    intro x
    by_cases r : q x ≤ p x
    · rw [show t x = 1 from flag_yes r]
      exact mul_le_mul_of_nonneg_left (hf x).2 (sub_nonneg.mpr r)
    rw [show t x = 0 from flag_no r,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge r)) (hf x).1
  refine ⟨value,?_⟩
  rw [value, ←sub_zero (2*(u t-v t))]
  refine ((g.mul_left 2).sub c).congr_fun fun x => ?_
  by_cases h : q x ≤ p x
  · rw [show t x = 1 from flag_yes h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [show t x = 0 from flag_no h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring

end

section

variable {α : Type}

lemma atom_total (P : Law α) : HasSum (atomMass P) 1 := by
  simpa using discrete_sum P (fun _ => 1)

theorem TV_formula (P Q : Law α) :
    let e := fun x => flag (atomMass Q x ≤ atomMass P x)
    TV P Q = P e-Q e ∧
      HasSum (fun x => |atomMass P x-atomMass Q x|) (2*TV P Q) := by
  have c := (atom_total P).sub (atom_total Q)
  rw [sub_self] at c
  exact variation_event (fun _ f => (f.eval P).dist (f.eval Q))
    (fun f _ => discrete_sum P f) (fun f _ => discrete_sum Q f) c

theorem countTV_formula (P : Law (Finset α)) {x : ℝ} (hp : 0 ≤ x) :
    let A := atomMass (P.map card)
    let e := fun m => flag (mass x m ≤ A m)
    countTV P x = P (fun S => e S.card) - expectation x e ∧
      HasSum (fun m => |A m-mass x m|) (2*countTV P x) := by
  have c := (atom_total (P.map card)).sub (mass_sum x)
  rw [sub_self] at c
  exact variation_event (u := (P.map card).avg)
    (fun _ f => (f.eval (P.map card)).dist (expectation_chance hp f))
    (fun f _ => discrete_sum (P.map card) f) (fun _ t => exp_sum hp t) c

end

end Bases
