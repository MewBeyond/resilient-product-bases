import Bases.Cubic
import Bases.OneSet

/-!
# Equal centralizers and distinct windows

Split off the first coordinate zero before taking limits. Its missed values
survive in the intensity even when the centralizer profiles coincide.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

omit [CharP F 2] in
lemma sum_at_zero {R : Type} [Zero R] [Fintype R] (f : R → ℝ) {z : ℝ}
    (h : ∀ x, x ≠ 0 → f x = z) : ∑ x, f x = f 0 + (orderR R - 1)*z := by
  rw [← add_sum_erase _ _ (mem_univ (0:R))]
  congr 1
  rw [sum_congr rfl (show ∀ x ∈ univ.erase (0:R), f x = z from
    fun x hx => h _ (mem_erase.mp hx).1),sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one,orderR]

lemma binary_profile (e : F) (f : ℝ → ℝ → ℝ) :
    ∑ g : PairGroup e, f (rate g) (rt g) =
      (∑ z, f (1/2) ((values e z).card*orderR F)) +
      (orderR F-1)*(orderR F*f (1-1/orderR F) 0) := by
  rw [PairGroup.sum_all]
  let c := orderR F * (f (1-1/orderR F) 0)
  rw [Bases.sum_at_zero (R := F) (z := c)]
  · simp only [c,PairGroup.ratios,PairGroup.root_count,if_true]
  intro x hx
  simp only [c,PairGroup.ratios,PairGroup.root_count,if_neg hx,sum_const,card_univ,nsmul_eq_mul,orderR]

def rise (p : ℝ) := p-p^2/2

lemma binary_curve (e : F) {x : ℝ} (hx : 0 ≤ x) :
    curve (PairGroup e) x =
      exp (-(x/2))*(∑ z, exp (-((values e z).card*orderR F*rise (pick (PairGroup e) x)))) +
      (orderR F-1)*(orderR F*exp (-((1-1/orderR F)*x))) := by
  rw [curve_formula]
  let p := pick (PairGroup e) x
  have t := binary_profile e (fun a r => exp (-(a*x+r*rise p)))
  simp only [mu,show scale (PairGroup e) p = x from pick_exact _ hx,← show p = pick (PairGroup e) x from rfl]
  unfold rise at *
  rw [t]
  simp only [zero_mul,add_zero,neg_add,exp_add,one_div,inv_mul_eq_div,mul_sum]

omit [CharP F 2] in
lemma missed_zero (h : CubeOK F) : (missingValues (0:F)).card = 0 := by
  simp [missingValues,cube_counts h]

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

def omitted (e : F) := (missingValues e).card / orderR F
def binaryLaw (z q w : ℝ) :=
  exp (-(z/2))*w + (1-q⁻¹)*exp (-z + (2*log q+z)/q)

omit [CharP F 2] in
lemma omitted_error (e : F) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ (∑ z, exp (-((values e z).card*v))) - (missingValues e).card ∧
    (∑ z, exp (-((values e z).card*v))) - (missingValues e).card ≤ orderR F*exp (-v) := by
  have s : (↑(missingValues e).card : ℝ) =
      ∑ z, if (values e z).card=0 then (1:ℝ) else 0 := (sum_boole ..).symm
  rw [s,← sum_sub_distrib]
  have t (z : F) : exp (-((values e z).card*v)) -
      (if (values e z).card=0 then 1 else 0) ∈ Set.Icc 0 (exp (-v)) := by
    split
    · rename_i h
      simp [h,(exp_pos _).le]
    rename_i h
    rw [sub_zero]
    have b : (1:ℝ) ≤ (values e z).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact ⟨(exp_pos _).le,exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hv b))⟩
  refine ⟨sum_nonneg fun z _ => (t z).1,?_⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul,orderR] using
    sum_le_sum (s := univ) (fun z _ => (t z).2)

omit [Field F] [CharP F 2] in
lemma binary_log (e : F) : logN (PairGroup e) = 2*log (orderR F) := by
  rw [logN,PairGroup.order,log_pow,Nat.cast_ofNat]

lemma binary_rise (e : F) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ orderR (PairGroup e)) :
    √x/2 ≤ orderR F * rise (pick (PairGroup e) x) := by
  have hn := order_pos F
  have hp := pick_ok hy
  have a := pick_exact (PairGroup e) hx
  rw [scale,PairGroup.order,← mul_pow] at a
  have b := congrArg Real.sqrt a
  rw [sqrt_sq (mul_nonneg hn.le hp.1)] at b
  rw [← b,rise]
  nlinarith [mul_le_mul_of_nonneg_left (show pick (PairGroup e) x ^ 2 ≤ pick (PairGroup e) x
    by nlinarith [hp.1,hp.2]) hn.le]

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

lemma binary_bound (e : F) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ orderR (PairGroup e)) :
    |curve (PairGroup e) x - binaryLaw (x-logN (PairGroup e)) (orderR F) (omitted e)| ≤
      exp (-((x-logN (PairGroup e))/2))*exp (-(√x/2)) := by
  let q := orderR F
  let z := x-logN (PairGroup e)
  let w := q * rise (pick (PairGroup e) x)
  have a := binary_rise e hx hy
  have b : 0 < q := order_pos F
  have c : z = x-2*log q := by rw [show z = x-logN (PairGroup e) from rfl,binary_log]
  have d : exp (-(z/2)) = exp (-(x/2))*q := by
    rw [show -(z/2) = -(x/2)+log q by linarith,exp_add,exp_log b]
  have r : (1-q⁻¹)*exp (-z+(2*log q+z)/q) = (q-1)*(q*exp (-((1-1/q)*x))) := by
    rw [show -z+(2*log q+z)/q = log q+log q + -((1-1/q)*x) by rw [c];ring,
      exp_add,exp_add,exp_log b]
    field_simp
  have t := omitted_error e (v := w) (le_trans (by positivity) a)
  rw [binary_curve e hx]
  simp_rw [mul_assoc (↑(values e _).card : ℝ)]
  change |exp (-(x/2))*_+(q-1)*(q*_) - (exp (-(z/2))*((missingValues e).card/q) +
    (1-q⁻¹)*exp (-z+(2*log q+z)/q))| ≤ exp (-(z/2))*_
  rw [r,add_sub_add_right_eq_sub,d,mul_assoc _ q,mul_div_cancel₀ _ b.ne',← mul_sub,abs_of_nonneg]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact t.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg a)) b.le)
  · exact mul_nonneg (exp_pos _).le t.1

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

abbrev fq (p : ℕ) [Fact p.Prime] (k : ℕ) := GaloisField p (2*k+3)

scoped instance field_finite (p : ℕ) [Fact p.Prime] (k : ℕ) : Fintype (fq p k) :=
  Fintype.ofFinite _

lemma fq_card (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Fintype.card (fq p k) = p^(2*k+3) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p _ (by omega)

lemma fq_order (p : ℕ) [Fact p.Prime] (k : ℕ) : orderR (fq p k) = (p:ℝ)^(2*k+3) := by
  rw [orderR,fq_card,Nat.cast_pow]

lemma fq_grow (p : ℕ) [pr : Fact p.Prime] :
    Tendsto (fun i => orderR (fq p i)) atTop atTop := by
  have q : 1 < (p:ℝ) := by exact_mod_cast pr.out.one_lt
  simp only [fq_order]
  exact (tendsto_pow_atTop_atTop_of_one_lt q).comp (show Tendsto (fun k : ℕ => 2*k+3)
    atTop atTop from tendsto_atTop_mono (fun i => show i ≤ 2*i+3 by omega) tendsto_id)

lemma binary_good (k : ℕ) : CubeOK (fq 2 k) :=
  odd_binary (fq_card ..) ⟨k+1,by omega⟩

lemma binary_even (k : ℕ) : Even (Fintype.card (fq 2 k)) := by
  rw [fq_card]
  exact Even.pow_of_ne_zero (even_two) (by omega)

lemma binary_mean_limit {q : ι → ℝ} (hq : Tendsto q l atTop) (hv : Tendsto v l (𝓝 z))
    (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => binaryLaw (v i) (q i) (u i)) l (𝓝 (exp (-(z/2))*x+exp (-z))) := by
  have lt : Null l (fun i => (2*log (q i)+v i)/q i) := by
    simpa only [pow_one,add_div,mul_div_assoc] using nadd (nconst 2 (log_power_div hq 1))
      (hv.div_atTop hq)
  have t := (tendsto_inv_atTop_zero.comp hq).const_sub 1
  simpa only [sub_zero,add_zero,one_mul,Function.comp_def] using
    ((hv.div_const 2).neg.rexp.mul hu).add (t.mul (hv.neg.add lt).rexp)

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

def binaryPlay (k : ℕ) (e : fq 2 k) := host (PairGroup e)

lemma binary_size (E : ∀ k, fq 2 k) :
    Tendsto (fun k => (binaryPlay k (E k)).n) atTop atTop := by
  simpa only [binaryPlay,host,Play.n,PairGroup.order] using
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (fq_grow 2)

lemma binary_cover (E : ∀ k, fq 2 k)
    (he : Tendsto (fun k => omitted (E k)) atTop (𝓝 x)) (s : Scheme) (z : ℝ) :
    Tendsto (fun k => coverAt (binaryPlay k (E k)) s ((binaryPlay k (E k)).L+z))
      atTop (𝓝 (exp (-(exp (-(z/2))*x+exp (-z))))) := by
  refine cover_window (binary_size E) s ?_
  intro y hy hz
  have h : Tendsto y atTop atTop := by
    have t := hz.add_atTop (tendsto_log_atTop.comp (binary_size E))
    exact t.congr fun _ => sub_add_cancel ..
  have r := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((to_sqrt h).atTop_div_const (by norm_num : (0:ℝ)<2)))
  refine via_diff ?_ (binary_mean_limit (fq_grow 2) hz he)
  apply squeeze_abs _ ((limited_lim (hz.div_const 2).neg.rexp).mul_null r)
  exact hy.mono fun k t => binary_bound (E k) t.1 t.2

def binaryEvent (s : Scheme) (z : ℝ) (k : ℕ) (e : fq 2 k) :=
  coverAt (binaryPlay k e) s ((binaryPlay k e).L+z)

theorem centralizer_separation (s : Scheme) (z : ℝ) :
    Tendsto (fun k => binaryEvent s z k 0) atTop (𝓝 (exp (-exp (-z)))) ∧
    Tendsto (fun k => binaryEvent s z k 1) atTop (𝓝 (exp (-exp (-z)-exp (-(z/2))/3))) ∧
    exp (-exp (-z)-exp (-(z/2))/3) < exp (-exp (-z)) := by
  have a : Tendsto (fun i => omitted (0 : fq 2 i)) atTop (𝓝 0) := by
    simp [omitted,missed_zero (binary_good _)]
  have b : Tendsto (fun i => omitted (1 : fq 2 i)) atTop (𝓝 (1/3)) := by
    have v := ((tendsto_inv_atTop_zero.comp (fq_grow 2)).const_add 1).div_const 3
    rw [add_zero] at v
    apply v.congr
    intro i
    have he : 3*(missingValues (1:fq 2 i)).card = Fintype.card (fq 2 i) + 1 :=
      cubic_defect (binary_good i)
    have f : 3*((missingValues (1:fq 2 i)).card:ℝ) = orderR (fq 2 i)+1 := by
      unfold orderR;exact_mod_cast he
    have := order_pos (fq 2 i)
    unfold omitted
    dsimp only [Function.comp_def]
    field_simp;linarith
  refine ⟨?_,?_,exp_lt_exp.mpr (sub_lt_self _ (by positivity))⟩
  · simpa only [mul_zero,zero_add] using binary_cover _ a s z
  convert binary_cover _ b s z using 3
  ring

end

end Bases
