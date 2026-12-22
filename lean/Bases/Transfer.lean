import Bases.SizeOrder

/-!
# Deduplication and a bracket around the mean

Bracket the random size between two Bernoulli sizes. Deduplication costs at
most the number of colliding pairs of positions.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

variable [Nonempty ι]

lemma iid_le (m : ℕ) {f g : Finset ι → ℝ} (e : ∀ S, S.card ≤ m → f S ≤ g S) :
    iid ι m f ≤ iid ι m g := by
  induction m generalizing f g with
  | zero => exact e ∅ (by simp)
  | succ m ih =>
    rw [iid_succ,Law.bind_apply,Law.bind_apply]
    apply ih
    intro S hs
    rw [Law.map_apply,Law.map_apply]
    apply Law.mono
    intro i
    apply e
    exact (card_insert_le i S).trans (Nat.succ_le_succ hs)

lemma repeat_cost (S : Finset ι) :
    fair ι (fun i => ((insert i S).card:ℝ)) =
      S.card + 1 - (orderR ι)⁻¹*S.card := by
  have u (i : ι) : ((insert i S).card:ℝ) = S.card + 1 - bit i S := by
    by_cases t : i ∈ S
    · simp [bit,t]
    · simp [bit,t,card_insert_of_notMem t]
  simp_rw [u,Law.sub,Law.const]
  rw [fair_avg,sum_bits]

lemma iid_step (ι : Type) [Fintype ι] [Nonempty ι] (m : ℕ) :
    total (iid ι (m+1)) = total (iid ι m) + 1 - (orderR ι)⁻¹ * total (iid ι m) := by
  simp_rw [total_card,iid_succ,Law.bind_apply,Law.map_apply,repeat_cost,Law.sub,Law.add_const,Law.mul]

lemma draws_total (ι : Type) [Fintype ι] [Nonempty ι] (m : ℕ) :
    total (iid ι m) ≤ m ∧
    (m:ℝ)-total (iid ι m) ≤ (orderR ι)⁻¹*m*(m-1:ℝ)/2 := by
  have t := (order_pos ι).le
  induction m with
  | zero => simp [total_card,iid_zero]
  | succ m ih =>
    rw [iid_step,Nat.cast_succ]
    have h := inv_nonneg.mpr t
    constructor
    · linarith [mul_nonneg h (total_nn (iid ι m)),ih.1]
    · linarith [mul_le_mul_of_nonneg_left ih.1 h,ih.2]

lemma repeat_tail (ι : Type) [Fintype ι] [Nonempty ι] (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v * iid ι m (outside (m-v) (m+v)) ≤ (orderR ι)⁻¹*m*(m-1:ℝ)/2 := by
  apply le_trans _ (draws_total ι m).2
  rw [total_card,← Law.mul]
  conv_rhs => rw [← Law.const (iid ι m) (m:ℝ),← Law.sub]
  apply iid_le
  intro S hs
  have u : (S.card:ℝ) ≤ m := Nat.cast_le.mpr hs
  unfold outside flag
  split <;> grind

end

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

def Matches (ι : Type) [Fintype ι] (s : Scheme) (m : ℕ) (p : ℝ) :=
  s = .coin ∨ (m ≤ Fintype.card ι ∧ (m:ℝ) = orderR ι*p)

lemma draw_total (ι : Type) [Fintype ι] (hp : Chance p) :
    total (draw ι p) = orderR ι*p := by
  simp [draw,total,bits_marg (fun _ => hp),orderR]

lemma draw_deviate {t : ℝ} (hp : Chance p) (ht : 0 ≤ t)
    {f : Finset ι → ℝ} (e : ∀ S, f S ≤ flag (t ≤ |(S.card:ℝ)-orderR ι*p|)) :
    draw ι p f * t^2 ≤ orderR ι*p := by
  have d := sample_var (draw ι p) ht
  rw [draw_total _ hp] at d
  have z : spanRows (draw ι p) univ = 0 :=
    sum_eq_zero fun _ _ => bits_row (fun _ => hp) _
  rw [z,zero_add] at d
  exact le_trans (mul_le_mul_of_nonneg_right ((draw ι p).mono e) (sq_nonneg _)) d

variable [Nonempty ι] {s : Scheme}

lemma sample_sym (hp : Chance p) (e : Matches ι s m p) :
    SymmetricLaw (sample ι s m p) := by
  cases s with
  | coin => exact coin_sym _ hp
  | uniform => exact fixed_sym (e.resolve_left (by decide)).1
  | repeatDraw => exact iid_sym _ _

lemma sample_bound (hp : Chance p) (e : Matches ι s m p) {v : ℝ} (hv : 0 < v) :
    sample ι s m p (outside (orderR ι*p-v) (orderR ι*p+v)) ≤
      orderR ι*p/v^2 + orderR ι*p^2/v := by
  have t := order_pos ι
  have u := hp.1
  cases s with
  | coin =>
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    apply (le_div_iff₀ (by positivity)).mpr
    apply draw_deviate hp hv.le
    intro S
    refine flag_mono ?_
    intro h
    rcases h with h|h
    · exact (show v ≤ -((S.card:ℝ)-orderR ι*p) by linarith).trans (neg_le_abs _)
    exact (show v ≤ (S.card:ℝ)-orderR ι*p by linarith).trans (le_abs_self _)
  | uniform =>
    obtain ⟨hm,h⟩ := e.resolve_left (by decide)
    apply le_trans (b := (0:ℝ)) _ (by positivity)
    refine le_of_eq (fixed_avg hm fun S hs => flag_no ?_)
    rw [hs,h]
    push Not
    constructor <;> linarith
  | repeatDraw =>
    have h := (e.resolve_left (by decide)).2
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ hv,mul_comm]
    have y := repeat_tail ι m hv.le
    rw [h] at y
    apply y.trans
    rw [inv_mul_cancel_left₀ t.ne']
    nlinarith [mul_nonneg (mul_nonneg t.le u) u]

end

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

variable [Nonempty ι] {d : ℝ}

def lo (p d : ℝ) := (1-2*d)*p
def hi (p d : ℝ) := (1+2*d)*p
def risk (ι : Type) [Fintype ι] (p d : ℝ) := 2/(d^2*(orderR ι*p)) + p/d

structure Bracket (p d : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/2
  rad : 0 < d
  size : d ≤ 1/4

lemma Bracket.valid (e : Bracket p d) : Chance p := ⟨e.pos.le,by linarith [e.small]⟩
lemma Bracket.shift (e : Bracket p d) :
    p/2 ≤ lo p d ∧ lo p d ≤ p ∧ p ≤ hi p d ∧ hi p d ≤ 2*p := by
  unfold lo hi
  have a := mul_nonneg e.rad.le e.pos.le
  have b := mul_le_mul_of_nonneg_right e.size e.pos.le
  have c := e.pos
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma Bracket.pair (e : Bracket p d) : Chance (lo p d) ∧ Chance (hi p d) ∧ lo p d ≤ hi p d := by
  obtain ⟨a,b,c,f⟩ := e.shift
  exact ⟨⟨by linarith [e.pos],b.trans e.valid.2⟩,⟨e.pos.le.trans c,by linarith [e.small]⟩,
    b.trans c⟩

lemma Bracket.bill (e : Bracket p d) {q : ℝ} (h : q ≤ 2*p)
    {b : ℝ} (t : b * (orderR ι*p*d)^2 ≤ orderR ι*q) :
    b ≤ risk ι p d := by
  have a := order_pos ι
  have c := e.pos
  have s := e.rad
  refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg c.le s.le))
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < orderR ι*p by positivity)
  linarith [mul_le_mul_of_nonneg_left h a.le]

lemma Bracket.bottom (e : Bracket p d) (ι : Type) [Fintype ι] [Nonempty ι] :
    draw ι (lo p d) (tooHigh (orderR ι*p-orderR ι*p*d)) ≤ risk ι p d := by
  have := order_pos ι
  have := e.rad
  have := e.pos
  apply e.bill (q := lo p d) (by linarith [e.shift.2.1])
  apply draw_deviate e.pair.1 (by positivity)
  intro S
  apply flag_mono
  intro h
  apply le_trans _ (le_abs_self _)
  unfold lo
  linarith

lemma Bracket.top (e : Bracket p d) (ι : Type) [Fintype ι] [Nonempty ι] :
    draw ι (hi p d) (tooLow (orderR ι*p+orderR ι*p*d)) ≤ risk ι p d := by
  have := order_pos ι
  have := e.rad
  have := e.pos
  apply e.bill e.shift.2.2.2
  apply draw_deviate e.pair.2.1 (by positivity)
  intro S
  apply flag_mono
  intro h
  apply le_trans _ (neg_le_abs _)
  unfold hi
  linarith

lemma Bracket.middle (e : Bracket p d) {s : Scheme} (a : Matches ι s m p) :
    sample ι s m p (outside (orderR ι*p-orderR ι*p*d) (orderR ι*p+orderR ι*p*d)) ≤ risk ι p d := by
  have := order_pos ι
  have := e.rad
  have := e.pos
  apply le_trans (sample_bound e.valid a (by positivity))
  unfold risk
  apply add_le_add
  · field_simp
    norm_num
  · exact le_of_eq (by field_simp)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

def actual (G : Type) [Group G] [Fintype G] (r : Rule) (s : Scheme) (m h : ℕ) (p : ℝ) :=
  (sample G s m p).map (defects r h)

variable {m : ℕ} {s : Scheme} {d : ℝ}

lemma coin_actual (G : Type) [Group G] [Fintype G] (r : Rule) (m h : ℕ) (p : ℝ) :
    actual G r .coin m h p = observed G r h p := rfl

theorem transfer_size (b : Bracket p d) (a : Matches G s m p) (r : Rule) (h : ℕ) :
    TV (actual G r s m h p) (observed G r h p) ≤
      total (observed G r h (lo p d)) - total (observed G r h (hi p d)) + 4*risk G p d := by
  obtain ⟨hl,hu,t⟩ := b.pair
  apply (size_compare (defects_anti r h) (coin_sym G hl) (coin_sym G hu) (draw_below G hl hu t)
    (sample_sym b.valid a) (coin_sym G b.valid)
    (orderR G*p-orderR G*p*d) (orderR G*p+orderR G*p*d)).trans
  unfold bracketCost observed
  have z := b.middle (ι := G) (m := m) (s := .coin) (Or.inl rfl)
  simp only [sample] at z
  linarith only [z,b.bottom G,b.top G,b.middle a]

theorem transfer_survive (b : Bracket p d) (a : Matches G s m p) (r : Rule) (h : ℕ) :
    survive (actual G r s m h p) ≤ survive (observed G r h (hi p d)) + 2*risk G p d := by
  apply (large_sample (defects_anti r h) (sample_sym b.valid a) (coin_sym G b.pair.2.1)
    (orderR G*p-orderR G*p*d) (orderR G*p+orderR G*p*d)).trans
  unfold observed
  linarith only [b.middle a,b.top G]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma mu_mono {q : ℝ} (a : 0 ≤ p) (b : p ≤ q) (g : G) : mu p g ≤ mu q g := by
  rw [mu_sum,mu_sum]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ a b _

lemma intensity_anti {q : ℝ} (a : 0 ≤ p) (b : p ≤ q) (h : ℕ)
    (G : Type) [Group G] [Fintype G] :
    intensity G h q ≤ intensity G h p :=
  sum_le_sum fun _ _ => psi_anti (mu_nn a _) (mu_mono a b _) _

variable {d u : ℝ}

lemma mono_bracket (b : Bracket p d) {i : ℕ} (hi' : 1 ≤ i) (hi'' : i ≤ 2) :
    (hi p d)^i - (lo p d)^i ≤ 32*d*(lo p d)^i := by
  have hb := b.shift.1
  have ht := b.rad.le
  have hp := b.pos.le
  have hn := b.pair.1.1
  rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
  · rw [pow_one,pow_one,show hi p d - lo p d = 4*d*p by unfold hi lo; ring]
    linarith [mul_le_mul_of_nonneg_left hb ht,mul_nonneg ht hp]
  · rw [show (hi p d)^2 - (lo p d)^2 = 8*d*p^2 by unfold hi lo; ring]
    have e := pow_le_pow_left₀ (div_nonneg hp (by norm_num)) hb 2
    linarith [mul_le_mul_of_nonneg_left e ht]

lemma mu_increment (b : Bracket p d) (g : G) :
    mu (hi p d) g - mu (lo p d) g ≤ 32*d*mu (lo p d) g := by
  rw [mu_sum,mu_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun e he => ?_
  have h := pool_shape (reps_sub (mem_univ g) he)
  exact mono_bracket b h.1.card_pos h.2

lemma shift_growth (b : Bracket p d) (h : ℕ) (g : G) (u : ℝ) :
    failure h (lo p d) g ≤ exp (32*d*u)*failure h (hi p d) g + exp (h-u/2) := by
  have hm := mu_nn b.pair.1.1 g
  by_cases hg : mu (lo p d) g ≤ u
  · apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    have t := psi_log_lower hm (mu_mono b.pair.1.1 b.pair.2.2 g) h
    apply le_trans _ (mul_le_mul_of_nonneg_left t (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    apply le_mul_of_one_le_left (psi_nn hm h)
    apply one_le_exp_iff.mpr
    linarith [mu_increment b g,mul_le_mul_of_nonneg_left hg b.rad.le]
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (valid_failure b.pair.2.1.1 h g).1))
  exact (tail_tilt hm h).trans (exp_le_exp.mpr (by linarith))

lemma mean_bracket (b : Bracket p d) (G : Type) [Group G] [Fintype G] (h : ℕ) (u : ℝ) :
    intensity G h (lo p d) ≤ exp (32*d*u)*intensity G h (hi p d) + orderR G*exp (h-u/2) := by
  apply (sum_le_sum (s := univ) (fun g _ => shift_growth b h g u)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
  exact le_rfl

end

end Bases
