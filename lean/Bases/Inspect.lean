import Bases.ProfileBound

/-!
# Selecting labels without screening

Off the selected labels both rows display the cap. A union bound controls the
cost of omitting labels with too many loops.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases
namespace Profile

set_option autoImplicit false
set_option maxHeartbeats 650000

open Switch
variable {G : Type} [Group G] [Fintype G]
variable {p : ℝ} {h : ℕ} {A B : Edges G} {S e U K : Finset G}
variable {v : G → ℕ} {i j g : G}

variable {s : Scheme} {m : ℕ} {V : Finset G} {b : ℝ}

/-- Joint observation on the very same subset, for either rule and all levels. -/
def realTable (U : Finset G) (s : Scheme) (m h : ℕ) (p : ℝ) :=
  (sample G s m p).map (measured U h)

/-- A single vector, copied to both rows. -/
def idealTable (U : Finset G) (h : ℕ) (p : ℝ) :=
  (coupled G h p).map (diagonalRead U h)

omit [Group G] in
lemma restrict_error {α : Type} (P : Law α) (D : α → Finset G) (T R : α → Scores G)
    (eq : ∀ a, (¬ ∃ i ∈ U \ V, i ∈ D a) → T a = R a)
    {u : ℝ} (hu : 0 ≤ u) (ht : ∀ i ∈ U \ V, marg (P.map D) i ≤ u) :
    TV (P.map T) (P.map R) ≤ orderR G * u := by
  have n : 0 ≤ orderR G := by unfold orderR; positivity
  apply TV_le (mul_nonneg n hu)
  intro f hf
  simp only [Law.map_apply]
  refine (P.bound (h := fun a => ∑ i ∈ U \ V, bit i (D a)) ?_).trans ?_
  swap
  · rw [P.sum _ (fun i a => bit i (D a))]
    refine (sum_le_sum (g := fun _ => u) (fun i hi => ?_)).trans ?_
    · rw [← Law.map_apply,← marg_bit]
      exact ht i hi
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hu
  intro a
  refine le_trans ?_ (flag_union (U \ V) (fun i => i ∈ D a))
  by_cases hx : ∃ i ∈ U \ V, i ∈ D a
  · rw [flag_yes hx];exact (hf _).dist (hf _)
  rw [eq a hx,sub_self,abs_zero,flag_no hx]

lemma trim_real (sub : V ⊆ U) (a : ¬ ∃ i ∈ U \ V, i ∈ defects .matching h S) :
    measured U h S = measured V h S := by
  funext r i
  by_cases t : i ∈ V
  · simp [measured,t,sub t]
  have q : i ∉ susceptible U h S := fun v =>
    a ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp v).1,t⟩,(mem_inter.mp v).2⟩
  rw [masked Subset.rfl i q r]
  simp [measured,t]

omit [Group G] in
lemma trim_ideal (sub : V ⊆ U) (a : ¬ ∃ i ∈ U \ V, i ∈ missing h v) :
    diagonalRead U h v = diagonalRead V h v := by
  funext r i
  by_cases t : i ∈ V
  · simp [diagonalRead,t,sub t]
  by_cases j : i ∈ U
  · have k : h ≤ v i := le_of_not_gt fun z =>
      a ⟨i,mem_sdiff.mpr ⟨j,t⟩,mem_filter.mpr ⟨mem_univ _,z⟩⟩
    simp [diagonalRead,t,j,k]
  simp [diagonalRead,t,j]

omit [Group G] [Fintype G] in
lemma nested_second (P : Law (Finset G)) (sub : V ⊆ U) :
    second P V ≤ second P U := by
  refine (sum_le_sum (s := V) (fun (i : G) _ => sum_le_sum_of_subset_of_nonneg
    (f := fun j => joint P {i,j}) sub (fun _ _ _ => (joint_chance ..).1))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sum_nonneg
    fun _ _ => (joint_chance ..).1)

lemma Window.select (d : Window G p b h) (q : Matches G s m p) (U : Finset G) :
    ∃ V ⊆ U, screened V p b ∧
      TV (realTable U s m h p) (realTable V s m h p) +
      TV (idealTable V h p) (idealTable U h p) ≤ 6*orderR G*exp (h-b*scale G p/16) := by
  let V := U.filter (fun g => rt g*p ≤ b*scale G p)
  have sub : V ⊆ U := filter_subset _ _
  have valid : screened V p b := fun _ ht => (mem_filter.mp ht).2
  let u := 3*exp (h-b*scale G p/16)
  have hu : 0 ≤ u := by unfold u; positivity
  have high (i) (a : i ∈ U \ V) :
      marg (actual G .matching s m h p) i ≤ u ∧ marg (reference G h p) i ≤ u := by
    obtain ⟨t,f⟩ := mem_sdiff.mp a
    exact joint_screen d.pos d.small d.cutoff q (mem_singleton_self i)
      (le_of_not_ge (fun z => f (mem_filter.mpr ⟨t,z⟩)))
      (mul_nonneg (by linarith [d.broad]) (scale_nn ..)) .matching
  have a : TV (realTable U s m h p) (realTable V s m h p) ≤ orderR G * u :=
    restrict_error _ (defects .matching h) _ _ (fun _ => trim_real sub) hu
      (fun i hi => (high i hi).1)
  have c : TV (idealTable V h p) (idealTable U h p) ≤ orderR G * u := by
    rw [TV_symm]
    exact restrict_error _ (missing h) _ _ (fun _ => trim_ideal sub) hu
      (fun i hi => (high i hi).2)
  exact ⟨V,sub,valid,(add_le_add a c).trans_eq (by unfold u;ring)⟩

theorem Window.inspect (d : Window G p b h) (q : Matches G s m p) (U : Finset G) :
    TV (realTable U s m h p) (idealTable U h p) ≤
      1112*fee G b p*(7/3 * weightAt U h p + weightAt U h p ^ 2) +
        6*orderR G*exp (h-b*scale G p/16) := by
  obtain ⟨V,sub,valid,tail⟩ := d.select q U
  have fg := d.positive
  have v : TV (realTable V s m h p) (idealTable V h p) ≤
      1112*fee G b p*second (reference G h p) V := by
    apply TV_le (mul_nonneg (by positivity) (second_nn ..))
    exact fun _ hf => d.simultaneous valid q hf
  refine (TV_triangle _ (realTable V s m h p) _).trans
    ((add_le_add le_rfl (TV_triangle _ (idealTable V h p) _)).trans ?_)
  linarith only [tail,v,mul_le_mul_of_nonneg_left ((nested_second _ sub).trans (budget_sq d.hp h U)) fg]

end Profile
end Bases
