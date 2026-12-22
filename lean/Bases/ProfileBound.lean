import Bases.WordProfiles

/-!
# A second-moment bound for the joint vectors

The finite comparison is local in the inspected labels. Its constant does
not contain the number of levels being inspected.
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

variable {m : ℕ} {b : ℝ} {s : Scheme} {F : Scores G → ℝ}

def fee (G : Type) [Fintype G] (b p : ℝ) := b^2*(scale G p*p)

structure Window (G : Type) [Fintype G] (p b : ℝ) (h : ℕ) : Prop where
  pos : 0 < p
  small : p ≤ 1/100
  broad : 4 ≤ b
  size : 4 ≤ orderR G
  cutoff : 1 ≤ h
  floor : 1 ≤ scale G p
  tiny : fee G b p ≤ 1/2048

def screened (U : Finset G) (p b : ℝ) :=
  ∀ i ∈ U, rt i * p ≤ b * scale G p

namespace Window
variable (d : Window G p b h)
include d

omit [Group G] in
lemma half : p ≤ 1/2 := by linarith [d.small]

omit [Group G] in
lemma hp : Chance p := ⟨d.pos.le,by linarith [d.small]⟩

lemma positive : 0 ≤ fee G b p :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (scale_nn ..) d.pos.le)

lemma basic : p*(scale G p+b*scale G p) ≤ fee G b p := by
  have v : 1+b ≤ b^2 := by nlinarith [d.broad]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_right v (mul_nonneg (scale_nn G p) d.pos.le)]

lemma second_bound (u : screened U p b) (q : Matches G s m p) :
    second (actual G .matching s m h p) U ≤ 2*second (reference G h p) U := by
  simp only [second,mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have ij : ({i,j} : Finset G) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
  have a : (({i,j} : Finset G).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_insert_le i {j}).trans (by simp : ({j} : Finset G).card + 1 ≤ 2)
  have v : listPrice ({i,j} : Finset G).card b p (scale G p) ≤ 1/512 := by
    have t := pow_le_pow_left₀ (Nat.cast_nonneg _) a 2
    have c := mul_le_mul_of_nonneg_right t d.positive
    rw [listPrice,mul_pow]
    have z := d.tiny
    unfold fee at z c
    linarith only [c,z]
  have e := sample_tuple d.pos d.half d.broad d.size d.floor q d.cutoff
    (fun k hk => u k (ij hk)) v .matching
  linarith only [(abs_le.mp e).2,mul_le_mul_of_nonneg_right v
    (joint_chance (reference G h p) {i,j}).1]

lemma coin_bound (u : screened U p b) (hf : Test F) :
    |draw G p (value U h F) - coupled G h p (fun y => F (diagonalRead U h y))| ≤
      408*fee G b p*second (reference G h p) U := by
  have v : 0 ≤ b := by linarith [d.broad]
  apply le_trans (coin_profiles d.hp d.half d.cutoff
    (show 0 ≤ scale G p + b*scale G p from
      add_nonneg (scale_nn ..) (mul_nonneg v (scale_nn ..)))
    (by linarith only [d.basic,d.tiny]) (fun g hg => (mu_hi p g).trans
      (add_le_add le_rfl (u g hg))) hf)
  exact mul_le_mul_of_nonneg_right (by linarith only [d.basic]) (second_nn ..)

lemma size_cost (u : screened U p b) (q : Matches G s m p) (hf : Test F) :
    |sample G s m p (value U h F) - draw G p (value U h F)| ≤
      704*fee G b p*second (reference G h p) U := by
  have fg := d.positive
  have w := second_nn (reference G h p) U
  cases s with
  | coin => simp only [sample,sub_self,abs_zero]; positivity
  | uniform | repeatDraw =>
    have e := q.resolve_left (by decide)
    have k : Room G m p b := ⟨d.pos,d.half,d.broad,d.size,d.floor,e.2⟩
    have z : fee G b p = m*(b*p)^2 := by rw [fee,e.2,scale];ring
    have c := profile_fixed k u h hf
    rw [show 320*(m:ℝ)*(b*p)^2=320*fee G b p by rw [z];ring] at c
    have a := d.second_bound u (show Matches G .coin m p from Or.inl rfl)
    rw [coin_actual] at a
    have t := mul_le_mul_of_nonneg_left a fg
    first
    | change |fixed G m _ - draw G p _| ≤ _
      linarith only [t,c,mul_nonneg fg w]
    | have f : b*p ≤ 1/16 := by
        have r : 1 ≤ (m:ℝ) := by exact_mod_cast k.size_pos
        nlinarith [le_mul_of_one_le_left (sq_nonneg (b*p)) r,d.tiny]
      have y := profile_words k u f (z.ge.trans (d.tiny.trans (by norm_num))) h hf
      rw [← z] at y
      have r := d.second_bound u (show Matches G .uniform m p from Or.inr e)
      change second ((fixed G m).map (defects .matching h)) U ≤ _ at r
      rw [sample]
      refine (abs_sub_le _ (fixed G m (value U h F)) _).trans ?_
      linarith only [t,c,y,mul_le_mul_of_nonneg_left r fg]

theorem simultaneous (u : screened U p b) (q : Matches G s m p) (hf : Test F) :
    |sample G s m p (value U h F) - coupled G h p (fun y => F (diagonalRead U h y))| ≤
      1112*fee G b p*second (reference G h p) U := by
  refine (abs_sub_le _ (draw G p (value U h F)) _).trans ?_
  linarith only [d.coin_bound u hf,d.size_cost u q hf]

end Window

end Profile
end Bases
