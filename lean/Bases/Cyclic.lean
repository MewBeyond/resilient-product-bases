import Bases.Separation

/-!
# A product with an odd cyclic factor

An odd cyclic factor has one square root per element. The two blocks of the
product profile reduce both crossing equations to scalar estimates.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

lemma odd_roots (h : Odd (Fintype.card G)) (g : G) : rt g = 1 := by
  let f := powCoprime (G := G) (n := 2) (Nat.coprime_two_right.mpr
    (by rwa [Nat.card_eq_fintype_card]))
  have t : roots g = {f.symm g} := by
    ext y
    rw [mem_roots,mem_singleton,← f.apply_eq_iff_eq (x := y),f.apply_symm_apply]
    change y*y=g ↔ y^2=g
    rw [sq]
  rw [rt,t,card_singleton,Nat.cast_one]

variable {B : Type} [CommGroup B] [Fintype B]

omit [Group G] [CommGroup B] in
lemma pair_order : orderR (G × B) = orderR G * orderR B := by
  rw [orderR,Fintype.card_prod,Nat.cast_mul,orderR,orderR]

lemma factor_rate (g : G) (b : B) : rate (g,b) = rate g := by
  have a : central (g,b) = central g ×ˢ (univ : Finset B) := by
    ext ⟨x,y⟩
    simp [mem_central,Prod.mk_mul_mk,mul_comm b y]
  have k : cent (g,b) = cent g * orderR B := by
    rw [cent,a,card_product,Nat.cast_mul,cent,orderR,card_univ]
  apply mul_right_cancel₀ (order_pos (G × B)).ne'
  rw [rate_order,pair_order,k,← mul_assoc,rate_order]
  ring

lemma factor_rt (h : Odd (Fintype.card B)) (g : G) (b : B) : rt (g,b) = rt g := by
  have a : roots (g,b) = roots g ×ˢ roots b := by
    ext ⟨x,y⟩
    simp [mem_roots,Prod.mk_mul_mk]
  rw [rt,a,card_product,Nat.cast_mul]
  change rt g * rt b = rt g
  rw [odd_roots h,mul_one]

lemma factor_sum (h : Odd (Fintype.card B)) (f : ℝ → ℝ → ℝ) :
    ∑ g : G × B, f (rate g) (rt g) = orderR B * ∑ g : G, f (rate g) (rt g) := by
  rw [Fintype.sum_prod_type,mul_sum]
  simp only [factor_rate,factor_rt h,sum_const,card_univ,nsmul_eq_mul,orderR]

end

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F]
variable {u v y z a b e : F}

variable {B : Type} [CommGroup B] [Fintype B]

structure ProductProfile (G : Type) [Group G] [Fintype G] (q d : ℝ) : Prop where
  size : orderR G = q^2*d
  shape : ∀ f : ℝ → ℝ → ℝ, ∑ g : G, f (rate g) (rt g) =
    d*(q*f (1/2) q + (q-1)*(q*f (1-1/q) 0))

lemma product_profile (h : CubeOK F) (hb : Odd (Fintype.card B)) :
    ProductProfile (PairGroup (0:F) × B) (orderR F) (orderR B) := by
  constructor
  · rw [pair_order,PairGroup.order]
  intro f
  rw [factor_sum hb,binary_profile]
  simp only [cube_counts h,Nat.cast_one,one_mul,sum_const,card_univ,nsmul_eq_mul,orderR]

abbrev Cycle (m : ℕ) := Multiplicative (ZMod m)

lemma Cycle.size (m : ℕ) [NeZero m] : Fintype.card (Cycle m) = m := by
  exact (Fintype.card_multiplicative (ZMod m)).trans (ZMod.card m)

lemma cyclic_profile (h : CubeOK F) {m : ℕ} [NeZero m] (hm : Odd m) :
    ProductProfile (PairGroup (0:F) × Cycle m) (orderR F) m := by
  rw [← show orderR (Cycle m) = m by rw [orderR,Cycle.size]]
  exact product_profile h (by rwa [Cycle.size])

end

section

variable {G : Type} [Group G] [Fintype G]

def baseLog (q : ℝ) := 2*log q
def idealY (q d : ℝ) := baseLog q+2*log d
def offsetB (w : ℝ) := log ((w+2)/w)
def idealB (q d w : ℝ) := baseLog q+log d+offsetB w
def idealD (L w : ℝ) := L/w^2

namespace ProductProfile
variable {q d w : ℝ} (s : ProductProfile G q d) (hq : 0 < q) (hd : 0 < d)
include s hq hd

lemma log_size : logN G = baseLog q+log d := by
  rw [logN,s.size,log_mul (by positivity) hd.ne',log_pow,Nat.cast_ofNat,baseLog]

lemma uncorrected_value :
    thetaSum G (idealY q d) = 1 + d⁻¹*(1-q⁻¹)*exp (idealY q d/q) := by
  have h : exp (-(1/2*idealY q d)) = (q*d)⁻¹ := by
    rw [show 1/2*idealY q d = log (q*d) by
      rw [idealY,baseLog,log_mul hq.ne' hd.ne'];ring,exp_neg,exp_log (by positivity)]
  have k : exp (-((1-1/q)*idealY q d)) = ((q*d)⁻¹)^2*exp (idealY q d/q) := by
    rw [← h,← exp_nat_mul,← exp_add]
    congr 1;push_cast;ring
  unfold thetaSum
  rw [s.shape (fun a _ => exp (-(a*idealY q d))),h,k]
  field_simp

lemma pay {x : ℝ} (hx : 0 ≤ x) : q*rise (pick G x) = √(x/d)-x/(2*q*d) := by
  have a : x/orderR G = (x/d)/q^2 := by rw [s.size];field_simp
  rw [rise,pick_sq G hx,pick,a,sqrt_div (by positivity),sqrt_sq hq.le]
  field_simp

lemma corrected_value {x : ℝ} (hx : 0 ≤ x) (he : x = idealB q d w) (hw : 0 < w) :
    curve G x = exp ((log d-offsetB w)/2-(√(x/d)-x/(2*q*d))) +
      (w/(w+2))*((1-q⁻¹)*exp (x/q)) := by
  have a : exp (-offsetB w) = w/(w+2) := by
    rw [offsetB,exp_neg,exp_log (by positivity),inv_div]
  have b : exp ((log d-offsetB w)/2-(√(x/d)-x/(2*q*d))) =
      d*(q*exp (-(1/2*x+q*rise (pick G x)))) := by
    rw [s.pay hq hd hx,show (log d-offsetB w)/2-(√(x/d)-x/(2*q*d)) =
      log d+(log q+ -(1/2*x+(√(x/d)-x/(2*q*d)))) by
        rw [he,idealB,baseLog];ring,exp_add,exp_add,exp_log hd,exp_log hq]
  have c : exp (-((1-1/q)*x)) = (q^2*d)⁻¹*(w/(w+2))*exp (x/q) := by
    rw [← a,← exp_log (show 0 < q^2*d by positivity),← exp_neg,← exp_add,← exp_add,
      log_mul (by positivity) hd.ne',log_pow,Nat.cast_ofNat]
    congr 1; rw [he,idealB,baseLog];ring
  rw [curve_formula,b]
  have t := s.shape (fun a r => exp (-(a*x+r*rise (pick G x))))
  simp only [zero_mul,add_zero,c] at t
  simp only [mu,pick_exact _ hx]
  unfold rise at *
  rw [t]
  field_simp

end ProductProfile

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma ideal_log {w L : ℝ} (h : 0 < w) (e : saddle w=L) :
    log (idealD L w) = 2*log 2-offsetB w+2*w-2*log w := by
  have pos : 0 < L := by rw [← e,saddle]; positivity
  rw [idealD,log_div pos.ne' (by positivity),log_pow,Nat.cast_ofNat,← e,saddle_log h,
    log_div h.ne' (by positivity),offsetB,log_div (by positivity) h.ne',
    show (4:ℝ)=2*2 by norm_num,log_mul two_ne_zero two_ne_zero]
  ring

lemma ideal_gap {w L q d : ℝ} (h : 0 < w) (hd : 0 < d) (e : saddle w=L) :
    idealY q d - idealB q d w = limitGap w + log (d/idealD L w) := by
  have pos : 0 < L := by rw [← e,saddle]; positivity
  have t : 0 < idealD L w := by unfold idealD; positivity
  rw [idealY,idealB,log_div hd.ne' t.ne',ideal_log h e,limitGap,offsetB,
    log_div (by positivity) h.ne']
  ring

def shiftPay (L x d w q : ℝ) :=
  log (d/idealD L w)/2-(√(x/d)-w)+x/(2*q*d)

lemma pay_shift {w L d q : ℝ} (h : 0 < w) (hd : 0 < d) (e : saddle w=L) :
    exp ((log d-offsetB w)/2-(√(x/d)-x/(2*q*d))) =
      (2/(w+2))*exp (shiftPay L x d w q) := by
  have pos : 0 < L := by rw [← e,saddle]; positivity
  have t : 0 < idealD L w := by unfold idealD; positivity
  rw [← limit_exp h.le,← exp_add,shiftPay,log_div hd.ne' t.ne',
    ideal_log h e,limitGap,offsetB,log_div (by positivity) h.ne']
  congr 1;ring

lemma gap_continuity {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    |envelope y-envelope x| ≤ (y-x)/x := by
  obtain ⟨a,ha⟩ := saddle_cross hx.le
  obtain ⟨b,hb⟩ := saddle_cross (hx.le.trans hy)
  have r : saddleRoot x ≤ saddleRoot y :=
    (saddle_mono.le_iff_le a b).mp (by rwa [ha,hb])
  have t : 0 < saddleRoot x := lt_of_le_of_ne a (by
    intro h; rw [← h,saddle] at ha;norm_num at ha;linarith)
  have k := t.trans_le r
  have u : 0 ≤ log (saddleRoot y+2)-log (saddleRoot x+2) :=
    sub_nonneg.mpr (log_le_log (by positivity) (by linarith))
  have v := log_le_sub_one_of_pos (show 0 < (saddleRoot y+2)/(saddleRoot x+2) by positivity)
  rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at v
  have e := log_le_log (show 0 < saddleRoot x/(saddleRoot x+2) by positivity)
    (show _ ≤ saddleRoot y/(saddleRoot y+2) by
      rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith)
  have lo := saddle_log t
  have hi := saddle_log k
  rw [ha] at lo
  rw [hb] at hi
  have w := log_le_sub_one_of_pos (div_pos (hx.trans_le hy) hx)
  rw [log_div (hx.trans_le hy).ne' hx.ne'] at w
  rw [sub_div,div_self hx.ne',envelope,envelope,limitGap,limitGap]
  exact abs_le.mpr ⟨by nlinarith,by linarith⟩

end

end Bases
