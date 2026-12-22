import Mathlib.Analysis.SpecialFunctions.Exponential
import Bases.Selection

/-!
# Poisson masses, exact capping and splitting

A count stored at the cap includes the entire upper tail. A stable test can use that
single atom in place of the tail, even after several contributions have been added.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def mass (x : ℝ) (j : ℕ) := exp (-x) * x^j / j.factorial

def psi (h : ℕ) (x : ℝ) := ∑ j ∈ range h, mass x j

lemma mass_sum (x : ℝ) : HasSum (mass x) 1 := by
  have t : HasSum (fun i => x^i / (i.factorial:ℝ)) (exp x) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ x
  simpa only [← mul_div_assoc, ← exp_add, neg_add_cancel,exp_zero,mass] using t.mul_left (exp (-x))

lemma mass_nn (hx : 0 ≤ x) (j : ℕ) : 0 ≤ mass x j := by unfold mass; positivity
lemma mass_pos (hx : 0 < x) (j : ℕ) : 0 < mass x j := by unfold mass; positivity
@[simp] lemma mass_zero (x : ℝ) : mass x 0 = exp (-x) := by simp [mass]
@[simp] lemma mass_one (x : ℝ) : mass x 1 = exp (-x) * x := by simp [mass]
@[simp] lemma mass_base (j : ℕ) : mass 0 j = if j = 0 then 1 else 0 := by
  cases j <;> simp [mass]

lemma mass_step (x : ℝ) (j : ℕ) : mass x (j+1) * (j+1 : ℝ) = x * mass x j := by
  rw [mass,mass,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

lemma mass_add (x y : ℝ) (n : ℕ) :
    mass (x+y) n = ∑ j ∈ range (n+1), mass x j * mass y (n-j) := by
  rw [mass,neg_add,exp_add,add_pow,mul_sum,Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (mem_range.mp hj)),mass,mass]
  field_simp

@[simp] lemma psi_zero (x : ℝ) : psi 0 x = 0 := by simp [psi]
@[simp] lemma psi_one (x : ℝ) : psi 1 x = exp (-x) := by simp [psi]
lemma psi_step (h : ℕ) (x : ℝ) : psi (h+1) x = psi h x + mass x h := sum_range_succ _ _

lemma psi_nn (hx : 0 ≤ x) (h : ℕ) : 0 ≤ psi h x :=
  sum_nonneg fun i _ => mass_nn hx i

lemma psi_le (hx : 0 ≤ x) (h : ℕ) : psi h x ≤ 1 :=
  ((mass_sum x).summable.sum_le_tsum _ fun i _ => mass_nn hx i).trans_eq (mass_sum x).tsum_eq

lemma psi_chance (hx : 0 ≤ x) (h : ℕ) : Chance (psi h x) := ⟨psi_nn hx h,psi_le hx h⟩

lemma psi_ge (hx : 0 ≤ x) (hh : 1 ≤ h) : exp (-x) ≤ psi h x := by
  rw [← mass_zero]
  exact single_le_sum (f := mass x) (fun j _ => mass_nn hx j) (mem_range.mpr hh)

lemma psi_pos (hx : 0 ≤ x) (hh : 1 ≤ h) : 0 < psi h x :=
  (exp_pos _).trans_le (psi_ge hx hh)

lemma psi_mono (hx : 0 ≤ x) (hm : m ≤ n) : psi m x ≤ psi n x :=
  sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i _ _ => mass_nn hx i

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

/-! Capped counts. Tests constant above the cap have the ordinary Poisson expectation. -/

def capped (h : ℕ) (x : ℝ) (j : ℕ) := if j = h then 1 - psi h x else mass x j

lemma capped_nn (hx : 0 ≤ x) (h j : ℕ) : 0 ≤ capped h x j := by
  unfold capped; split
  · exact sub_nonneg.mpr (psi_le hx h)
  · exact mass_nn hx j

lemma cap_sum (h : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ range (h+1), capped h x j * f j =
    (∑ j ∈ range h, mass x j * f j) + (1 - psi h x) * f h := by
  rw [sum_range_succ]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [capped,if_neg (mem_range.mp hi).ne]
  · simp [capped]

lemma capped_sum (h : ℕ) (x : ℝ) : ∑ j ∈ range (h+1), capped h x j = 1 := by
  simpa [psi] using cap_sum h x fun _ => 1

def pois (h : ℕ) (x : ℝ) : Law ℕ :=
  if hx : 0 ≤ x then Law.mix (range (h+1)) (capped h x) (fun i _ => capped_nn hx h i)
    (capped_sum h x) id else Law.point 0

lemma pois_eq (hx : 0 ≤ x) (h : ℕ) (f : ℕ → ℝ) :
    pois h x f = (∑ j ∈ range h, mass x j * f j) + (1 - psi h x) * f h := by
  rw [pois,dif_pos hx]
  exact cap_sum h x f

lemma pois_stop (hx : 0 ≤ x) {f : ℕ → ℝ} (he : f h = 0) :
    pois h x f = ∑ j ∈ range h, mass x j * f j := by
  rw [pois_eq hx,he,mul_zero,add_zero]

lemma pois_atom (hx : 0 ≤ x) (hj : j < h) :
    pois h x (fun i => flag (i = j)) = mass x j := by
  rw [pois_stop hx (by exact flag_no hj.ne')]
  simp [flag,mem_range,hj]

lemma flag_range (n : ℕ) : ∑ i ∈ range h, flag (n = i) = flag (n < h) := by
  simp [flag,eq_comm (a := n)]

lemma pois_low (hx : 0 ≤ x) (hm : m ≤ h) :
    pois h x (fun i => flag (i < m)) = psi m x := by
  simp_rw [← flag_range (h := m)]
  rw [Law.sum]
  exact sum_congr rfl fun i hi => pois_atom hx ((mem_range.mp hi).trans_le hm)

lemma test_cap (f : ℕ → ℝ) (hf : ∀ i, h ≤ i → f i = f h) (i : ℕ) :
    f i = f h + ∑ j ∈ range h, (f j - f h) * flag (i = j) := by
  by_cases hi : i < h
  · simp [flag,hi]
  · simp [flag,hi,hf i (not_lt.mp hi)]

lemma same_cap {P Q : Law ℕ} (e : ∀ j < h, P (fun i => flag (i=j)) = Q (fun i => flag (i=j)))
    (f : ℕ → ℝ) (hf : ∀ i, h ≤ i → f i = f h) : P f = Q f := by
  let g := fun i => f h + ∑ j ∈ range h, (f j - f h) * flag (i = j)
  have z : f = g := funext (test_cap _ hf)
  rw [z]
  unfold g
  rw [P.add,Q.add,P.const,Q.const,P.sum,Q.sum]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [P.mul,Q.mul,e i (mem_range.mp hi)])

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma pois_short (hx : 0 ≤ x) (hm : m ≤ h) {f : ℕ → ℝ} (hf : ∀ i, m ≤ i → f i = 0) :
    pois h x f = ∑ i ∈ range m, mass x i * f i := by
  rw [pois_stop hx (hf h hm)]
  symm
  refine sum_subset (range_mono hm) ?_
  intro j _ hj
  rw [hf j (not_lt.mp (mt mem_range.mpr hj)),mul_zero]

lemma pois_cap (hx : 0 ≤ x) (hm : m ≤ h) (f : ℕ → ℝ) (hf : ∀ i, m ≤ i → f i = f m) :
    pois h x f = pois m x f :=
  same_cap (h := m) (fun i hi => by rw [pois_atom hx (hi.trans_le hm),pois_atom hx hi]) f hf

lemma conv_mass (hx : 0 ≤ x) (hy : 0 ≤ y) (hj : j < h) :
    (pois h x + pois h y) (fun i => flag (i = j)) = mass (x+y) j := by
  rw [Law.conv,mass_add,pois_short hx hj]
  · refine sum_congr rfl fun i hi => congrArg _ ?_
    have ht := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp_rw [show ∀ t, i + t = j ↔ t = j-i from fun t => by omega]
    exact pois_atom hy (by omega)
  · intro i hi
    simp_rw [show ∀ t, flag (i+t=j) = 0 from fun t => flag_no (by omega)]
    rw [Law.const]

lemma splitting (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : ℕ → ℝ) (hf : ∀ i, h ≤ i → f i = f h) :
    pois h x (fun i => pois h y fun j => f (i+j)) = pois h (x+y) f :=
  same_cap (h := h) (P := pois h x + pois h y)
    (fun _ hi => (conv_mass hx hy hi).trans (pois_atom (add_nonneg hx hy) hi).symm) f hf

lemma pois_0 (h : ℕ) : pois h 0 = Law.point 0 := by
  ext f
  cases h with
  | zero => simp [pois_eq le_rfl]
  | succ h =>
    have e : psi (h+1) 0 = 1 := by simp [psi]
    simp [pois_eq le_rfl,e]

lemma capped_hasSum (hx : 0 ≤ x) (f : ℕ → ℝ) (hf : ∀ i, h ≤ i → f i = f h) :
    HasSum (fun i => mass x i * f i) (pois h x f) := by
  let g := fun i => mass x i * (f i - f h)
  have hs : HasSum g (∑ i ∈ range h, g i) :=
    hasSum_sum_of_ne_finset_zero (s := range h) fun i hi => by
      simp [g,hf i (not_lt.mp (mt mem_range.mpr hi))]
  have e := hs.add ((mass_sum x).mul_right (f h))
  simp only [g,mul_sub,sub_add_cancel,sum_sub_distrib,← sum_mul,one_mul] at e
  rw [pois_eq hx]
  convert e using 1
  unfold psi
  ring

lemma psi_log_lower (hx : 0 ≤ x) (hy : x ≤ y) (h : ℕ) :
    exp (x-y) * psi h x ≤ psi h y := by
  unfold psi
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold mass
  rw [← mul_div_assoc,← mul_assoc,← exp_add,show x-y + -x = -y by ring]
  gcongr

lemma psi_add (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ℕ) :
    psi h (x+y) = ∑ i ∈ range h, mass x i * psi (h-i) y := by
  rw [← pois_low (add_nonneg hx hy) (le_refl h), ← splitting hx hy _ (by
    intro i hi; simp [not_lt.mpr hi])]
  have e (i : ℕ) :
      pois h y (fun j => flag (i+j < h)) = psi (h-i) y := by
    simp_rw [show ∀ j, i+j<h ↔ j<h-i from fun j => by omega]
    exact pois_low hy (by omega)
  simp_rw [e]
  rw [pois_stop hx (by simp)]

lemma psi_anti (hx : 0 ≤ x) (hy : x ≤ y) (h : ℕ) : psi h y ≤ psi h x := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hy
  rw [psi_add hx hd]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (mass_nn hx i) (psi_le hd _)

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

/-! Replacing a single Poisson by one trial. -/

lemma linear_mass (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2 := by
  have t : exp (-x) * (x+1) ≤ 1 := by
    simpa only [← exp_add, neg_add_cancel, exp_zero] using
      mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
  nlinarith [mul_le_mul_of_nonneg_left (one_sub_le_exp_neg x) hx]

lemma two_masses (hx : 0 ≤ x) (hh : 1 ≤ h) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    exp (-x)*f 0 + exp (-x)*x*f 1 ≤ pois h x f := by
  rcases eq_or_lt_of_le hh with e|e
  · rw [← e,pois_eq hx,psi_one,sum_range_one,mass_zero]
    have hb : exp (-x)*x ≤ 1 - exp (-x) := by
      have t := mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at t
      linarith
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (hf _))
  rw [pois_eq hx]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr (psi_le hx h)) (hf _))
  have a := sum_le_sum_of_subset_of_nonneg (f := fun i => mass x i * f i)
    (range_mono (show 2 ≤ h by omega)) fun i _ _ => mul_nonneg (mass_nn hx _) (hf _)
  simpa [sum_range_succ] using a

lemma trial_error (hx : 0 ≤ x) (hh : 1 ≤ h)
    {f : ℕ → ℝ} {M : ℝ} (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ M) :
    |pois h x f - ((1-x)*f 0 + x*f 1)| ≤ x^2*M := by
  have lo (g : ℕ → ℝ) (ha : ∀ i, 0 ≤ g i) (hb : g 1 ≤ M) :
      (1-x)*g 0 + x*g 1 - x^2*M ≤ pois h x g := by
    refine le_trans ?_ (two_masses hx hh ha)
    have t := one_sub_le_exp_neg x
    linarith [mul_le_mul_of_nonneg_right t (ha 0),
      mul_le_mul_of_nonneg_right t (mul_nonneg hx (ha 1)),
      mul_le_mul_of_nonneg_left hb (sq_nonneg x)]
  have b := lo (fun i => M-f i) (fun i => sub_nonneg.mpr (h₁ i)) (sub_le_self _ (h₀ _))
  rw [Law.sub,Law.const] at b
  exact abs_le.mpr ⟨by linarith [lo f h₀ (h₁ 1)],by linarith⟩

end

end Bases
