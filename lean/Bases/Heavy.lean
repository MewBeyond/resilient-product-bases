import Bases.Normal

/-!
# A tangent inequality for a nondegenerate Poisson tail

A supporting line for the last Poisson mass forces that mass to remain large
when both sides of the threshold carry positive probability.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma prior_mark (h : ℕ) (x : ℝ) :
    x * prior x h = (h:ℝ)*mass x h := by
  cases h with
  | zero => simp [prior]
  | succ j =>
    rw [prior,if_neg (by omega),Nat.succ_sub_one,Nat.cast_succ,mul_comm (_+1),mass_step]

lemma prior_increment (h : ℕ) (x : ℝ) :
    x * prior x (h+1) = x*prior x h + (x-h)*mass x h := by
  rw [prior_mark h,prior,if_neg (by omega),Nat.succ_sub_one]
  ring

lemma prior_nn (h : ℕ) (hx : 0 ≤ x) : 0 ≤ prior x h := by
  unfold prior
  split
  · exact le_rfl
  exact mass_nn hx _

lemma tangent_prior (hx : 0 ≤ x) (h k : ℕ) :
    x*prior x k ≤ x*prior x h + (x-h)*(psi k x-psi h x) := by
  let g := fun j : ℕ => x*prior x j - (x-h)*psi j x
  have t (j : ℕ) : g (j+1) = g j + ((h:ℝ)-j)*mass x j := by
    dsimp only [g]
    rw [prior_increment,psi_step]
    ring
  have e : g k ≤ g h := by
    rcases le_total h k with he|he
    · induction k,he using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        rw [t]
        exact (add_le_of_nonpos_right
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hk)) (mass_nn hx _))).trans ih
    · have u (j : ℕ) (hk : k ≤ j) (hj : j ≤ h) : g k ≤ g j := by
        induction j,hk using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ ih =>
          rw [t]
          exact (ih (by omega)).trans (le_add_of_nonneg_right
            (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (mass_nn hx _)))
      exact u h he le_rfl
  unfold g at e
  linarith

lemma prior_right (hx : 0 ≤ x) (h : ℕ) :
    0 ≤ x*prior x h + (x-h)*(1-psi h x) := by
  apply ge_of_tendsto (((mass_sum x).tendsto_sum_nat.sub_const (psi h x)).const_mul
    (x-(h:ℝ)) |>.const_add (x*prior x h))
  exact .of_forall fun k => (mul_nonneg hx (prior_nn _ hx)).trans (tangent_prior hx h k)

lemma heavy_prior (hx : 0 < x) (a : z ≤ psi h x) (b : z ≤ 1-psi h x)
    (k : ℕ) : z*prior x k ≤ prior x h := by
  have h₀ := tangent_prior hx.le h 0
  rw [psi_zero] at h₀
  have l : (x-h)*psi h x ≤ x*prior x h := by
    linarith [mul_nonneg hx.le (prior_nn 0 hx.le)]
  have r := prior_right hx.le h
  have s := tangent_prior hx.le h k
  rcases le_total (h:ℝ) x with e|e
  · have q := mul_le_mul_of_nonneg_left (psi_le hx.le k) (sub_nonneg.mpr e)
    have t : x*prior x k ≤ x*prior x h + (x-h)*(1-psi h x) := by linarith
    refine (mul_le_mul_of_nonneg_right a (prior_nn k hx.le)).trans ?_
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left t (psi_nn hx.le h),
      mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (psi_le hx.le h))]
  · have q := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (psi_nn hx.le k)
    have t : x*prior x k ≤ x*prior x h - (x-h)*psi h x := by linarith
    refine (mul_le_mul_of_nonneg_right b (prior_nn k hx.le)).trans ?_
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr (psi_le hx.le h)),
      mul_nonneg (psi_nn hx.le h) r]

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma heavy_quadratic {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℕ, δ ≤ psi h x → δ ≤ 1-psi h x →
      (δ*(bell 0/2))^2 ≤ x*prior x h^2 := by
  have s := index_scale (u := fun x : ℝ => x) tendsto_id 0
  have t := tendsto_natCast_atTop_iff.mp (ratio_grows tendsto_id
    (scale_ratio tendsto_id s) one_pos)
  have v := local_normal t tendsto_id (swap_scale tendsto_id s)
  rw [neg_zero] at v
  filter_upwards [v.eventually (lt_mem_nhds (half_lt_self (bell_pos 0))),
    eventually_gt_atTop (0:ℝ)] with x e hx
  intro h ha hb
  have r := heavy_prior hx ha hb (indexP x 0 + 1)
  rw [prior,if_neg (by omega),Nat.add_sub_cancel] at r
  have lo := (Nat.floor_le hx.le : (⌊x⌋₊ : ℝ) ≤ x)
  have hi : (indexP x 0:ℝ) ≤ x := by simpa [indexP] using lo
  have a : δ*(bell 0/2) ≤ √x*prior x h := calc
    _ ≤ δ*(√(indexP x 0)*mass x (indexP x 0)) := mul_le_mul_of_nonneg_left e.le hd.le
    _ = √(indexP x 0)*(δ*mass x (indexP x 0)) := by ring
    _ ≤ _ := mul_le_mul (sqrt_le_sqrt hi) r (mul_nonneg hd.le (mass_nn hx.le _))
      (sqrt_nonneg _)
  have z := pow_le_pow_left₀ (mul_nonneg hd.le (half_pos (bell_pos 0)).le) a 2
  rwa [mul_pow (√x),sq_sqrt hx.le] at z

lemma origin_energy {f : Sequence} (hf : Flow h f) (x : ℝ) :
    energy h x f 0 = f 0 x ^ 2 := by
  cases h with
  | zero => simp [energy,hf.2 0 le_rfl]
  | succ h =>
    unfold energy
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos h))]
    · simp [mass_zero]
    · intro j _ a
      simp [mass,zero_pow a]

lemma shared_lower (x : ℝ) (h : ℕ) (hu : 0 ≤ y) :
    y*prior x h^2 ≤ sharedTail h x x y - psi h x^2 := by
  have a := cutoff_flow h
  have t : energy h x (cutoff h) y = sharedTail h x x y := by
    simp only [sharedTail,energy,cutoff,sq]
  rcases hu.eq_or_lt with e|e
  · rw [← e,sharedTail_zero]
    exact le_of_eq (by ring)
  have r := (energy_convex a x).le_slope_of_hasDerivAt (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hu) e (energy_diff a x 0)
  rw [slope_def_field,t,origin_energy a,origin_energy a.delta,sub_zero,le_div_iff₀ e] at r
  simpa [delta,cutoff,prior_tail,mul_comm y] using r

end

end Bases
