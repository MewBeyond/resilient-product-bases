import Bases.Overflow

/-!
# Opposite monotonicities in intermediate experiments

A forced configuration has a small lower tail. Conditioning on unsaturated
coordinates can only decrease this probability.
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

variable {r : Rule} {l : ℕ} {b : ℝ}

/-- The supports of a panel split between a common vertex sample and independent marks. -/
structure Stage (U : Finset G) (A B : Edges G) : Prop where
  split : A ∪ B = pool U
  separate : Disjoint A B

lemma Stage.within (v : Stage U A B) : A ⊆ pool U := v.split ▸ subset_union_left

lemma Stage.rotate (c : Stage U (insert e A) B) (ea : e ∉ A) : Stage U A (insert e B) := by
  constructor
  · rw [union_insert,← insert_union,c.split]
  have t := disjoint_insert_left.mp c.separate
  exact disjoint_insert_right.mpr ⟨ea,t.2⟩

def cloud (p : ℝ) (h : ℕ) (B : Edges G) (Y : (G → ℕ) → Finset G → ℝ) :=
  Switch.model reps h p B (fun v => draw G p (Y v))

lemma cloud_mono {x y : (G → ℕ) → Finset G → ℝ} (v : ∀ u S, x u S ≤ y u S) :
    cloud p h B x ≤ cloud p h B y :=
  Law.mono _ fun u => Law.mono _ (v u)

lemma cloud_congr {x y : (G → ℕ) → Finset G → ℝ} (v : ∀ u S, x u S = y u S) :
    cloud p h B x = cloud p h B y :=
  Law.congr _ fun u => Law.congr _ (v u)

lemma cloud_const (p : ℝ) (h : ℕ) (B : Edges G) (c : ℝ) :
    cloud p h B (fun _ _ => c) = c := by simp [cloud]

lemma cloud_mul (p : ℝ) (h : ℕ) (B : Edges G) (c : ℝ) (Y : (G → ℕ) → Finset G → ℝ) :
    cloud p h B (fun v S => c * Y v S) = c * cloud p h B Y := by
  simp only [cloud,Law.mul]

lemma cloud_add (p : ℝ) (h : ℕ) (B : Edges G) (X Y : (G → ℕ) → Finset G → ℝ) :
    cloud p h B (fun v S => X v S + Y v S) = cloud p h B X + cloud p h B Y := by
  simp only [cloud,Law.add]

lemma cloud_sum {ι : Type} (p : ℝ) (h : ℕ) (B : Edges G) (D : Finset ι)
    (Y : ι → (G → ℕ) → Finset G → ℝ) :
    cloud p h B (fun v S => ∑ i ∈ D, Y i v S) = ∑ i ∈ D, cloud p h B (Y i) := by
  simp only [cloud,Law.sum]

lemma cloud_step (p : ℝ) (h : ℕ) {e : Finset G} (he : e ∉ B)
    (Y : (G → ℕ) → Finset G → ℝ) :
    cloud p h (insert e B) Y =
      Switch.model reps h p B (fun v => step p h reps e (fun u => draw G p (Y (u+v)))) := by
  unfold cloud Switch.model
  rw [sum_insert he,Law.conv,Law.swap _ _ (fun u v => draw G p (Y (u+v)))]

lemma cloud_force (hp : Chance p) (h : ℕ) (B : Edges G) (S : Finset G)
    (Y : (G → ℕ) → Finset G → ℝ) :
    cloud p h B (fun v T => flag (S ⊆ T)*Y v T) =
      p ^ S.card * cloud p h B (fun v T => Y v (S ∪ T)) := by
  simp only [cloud,force hp,Law.mul]

lemma reverse_assoc {α : Type} [Preorder α] {P : Law α} (a : P.Associated)
    {f g : α → ℝ} (hf : Antitone f) (hg : Monotone g) :
    P (fun x => f x*g x) ≤ P f * P g := by
  have q := a _ _ (show Monotone (fun x => -1*f x) from
    fun _ _ h => mul_le_mul_of_nonpos_left (hf h) (by norm_num)) hg
  rw [Law.mul,show (fun x => -1*f x*g x) = (fun x => -1*(f x*g x)) by funext;ring,
    Law.mul] at q
  linarith only [q]

lemma cloud_opposed {Y : (G → ℕ) → Finset G → ℝ} (hp : Chance p)
    (A B : Edges G) (K : Finset G) (r : Rule)
    (mono : ∀ ⦃v w S T⦄, v ≤ w → S ⊆ T → Y v S ≤ Y w T) :
    cloud p h B (fun v S => test r reps K h A v S * Y v S) ≤
      cloud p h B (test r reps K h A) * cloud p h B Y := by
  have c : (Switch.model reps h p B).Associated :=
    Law.assoc_sum fun _ _ => step_assoc _ _ _ _
  have a : (draw G p).Associated := harris (fun _ => hp) univ
  unfold cloud
  refine le_trans (Law.mono _ fun v => reverse_assoc a
    (test_anti r reps K h A v) (fun _ _ hi => mono le_rfl hi)) (reverse_assoc c ?_ ?_)
  · exact fun _ _ e => Law.mono _ fun _ => test_mono Subset.rfl Subset.rfl e
  · exact fun _ _ e => Law.mono _ fun _ => mono e Subset.rfl

lemma Stage.aggregate (u : Stage U A B)
    {F : Scores G → ℝ} (p : ℝ) (h : ℕ) :
    Switch.model reps h p B (compareAt F U p h A) =
      idealTable U h p F := by
  rw [idealTable,Law.map_apply,coupled_local h p U _ (diagonal_stable U h F)]
  unfold compareAt Switch.model
  rw [← u.split,sum_union u.separate,Law.conv]
  exact (Law.swap _ _ (fun y z => F (diagonalRead U h (z+y))))

lemma Stage.predict (u : Stage U A B) (t : K ⊆ U) (p : ℝ) (h : ℕ) :
    Switch.model reps h p B (fun v => forecast p h A v K) =
      joint (reference G h p) K := by
  have v : Stable U h (short K h) := fun f g e => Stable.short K h f g
    (fun i hi => e i (t hi))
  rw [reference,joint_map,coupled_local h p U _ v]
  unfold forecast Switch.model
  rw [← u.split,sum_union u.separate,Law.conv]
  exact Law.swap _ _ (fun y z => short K h (z+y))

end Profile
end Bases
