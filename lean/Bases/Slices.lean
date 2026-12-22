import Bases.Transfer

/-!
# Discrete Taylor expansion on uniform subsets

Center at the mean sample size before taking absolute values. A forcing identity
then pays for the second differences at the binomial size.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

def turn (f : Finset ι → ℝ) (j : ℕ) := fixed ι j f

lemma turn_congr (f : Finset ι → ℝ) {j : ℕ} (h : S.card = j) :
    symAvg f S = turn f j := by
  have v : j ≤ Fintype.card ι := h ▸ card_le_univ S
  unfold turn
  rw [← symAvg_eq (fixed_sym v)]
  symm
  apply fixed_avg v
  intro T ht
  obtain ⟨σ,a⟩ := permute_into (h.trans ht.symm).le
  have d := eq_of_subset_of_card_le a (show T.card ≤ (permute σ S).card by rw [permute_card,h,ht])
  rw [← d,symAvg_perm]

lemma turn_card (p : SymmetricLaw P) (f : Finset ι → ℝ) :
    P (fun S => turn f S.card) = P f := by
  rw [← symAvg_eq p f]
  exact P.congr fun _ => (turn_congr f rfl).symm

lemma turn_nn (h : ∀ S, 0 ≤ f S) (j : ℕ) : 0 ≤ turn f j := Law.lower _ h

lemma turn_anti (h : Antitone f) (hj : j ≤ m) (hm : m ≤ Fintype.card ι) :
    turn f m ≤ turn f j := by
  obtain ⟨S,e⟩ := powersetCard_nonempty.mpr
    (show m ≤ (univ : Finset ι).card by simpa)
  obtain ⟨T,v⟩ := powersetCard_nonempty.mpr
    (show j ≤ (univ : Finset ι).card by simpa using hj.trans hm)
  have a := (mem_powersetCard.mp e).2
  have b := (mem_powersetCard.mp v).2
  rw [← turn_congr f a,← turn_congr f b]
  exact order_symAvg h (by omega)

variable [Nonempty ι]

def oneMore (f : Finset ι → ℝ) (S : Finset ι) := fair ι (fun x => f (insert x S))

lemma oneMore_sym (f : Finset ι → ℝ) (S : Finset ι) :
    symAvg (oneMore f) S = oneMore (symAvg f) S := by
  unfold oneMore symAvg
  symm
  rw [Law.swap']
  apply Law.congr
  intro σ
  simpa [permute] using fair_perm (fun x => f (insert x (permute σ S))) σ

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

def stepD (y : ℕ → ℝ) (i : ℕ) := y (i+1)-y i

lemma fixed_bound (t : j ≤ Fintype.card ι) {g : Finset ι → ℝ}
    (s : ∀ S, S.card = j → f S ≤ g S) :
    turn f j ≤ turn g j := by
  rw [turn,turn,fixed,dif_pos t,uniformOn_avg,uniformOn_avg]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun a ha => s a (mem_powersetCard.mp ha).2) (by positivity)

lemma turn_diff (f g : Finset ι → ℝ) (j : ℕ) :
    turn (fun S => f S - g S) j = turn f j - turn g j := Law.sub ..

variable [Nonempty ι]

lemma oneMore_formula (f : Finset ι → ℝ) (h : j ≤ Fintype.card ι) :
    stepD (turn f) j * (1-(j:ℝ)/orderR ι) = turn (oneMore f) j - turn f j := by
  obtain ⟨S,e⟩ := powersetCard_nonempty.mpr (show j ≤ (univ : Finset ι).card by simpa)
  have a := (mem_powersetCard.mp e).2
  have r (x : ι) : symAvg f (insert x S) =
      turn f j + (if x ∈ S then -stepD (turn f) j else 0) + stepD (turn f) j := by
    by_cases t : x ∈ S
    · rw [insert_eq_of_mem t,turn_congr f a,if_pos t]; ring
    rw [turn_congr f (card_insert_of_notMem t),a,if_neg t,stepD];ring
  rw [← turn_congr (oneMore f) a,oneMore_sym,oneMore,Law.congr _ r,
    Law.add,Law.add,Law.const,Law.const,fair_avg,sum_ite_mem,univ_inter,sum_const,
    nsmul_eq_mul,a]
  ring

def difference (f : Finset ι → ℝ) (S : Finset ι) := oneMore f S-f S

lemma turn_difference (f : Finset ι → ℝ) (h : j ≤ Fintype.card ι) :
    turn (difference f) j = stepD (turn f) j * (1-(j:ℝ)/orderR ι) :=
  (turn_diff _ _ _).trans (oneMore_formula _ h).symm

lemma turn_mixed (f : Finset ι → ℝ) (h : j+1 ≤ Fintype.card ι) :
    turn (difference (difference f)) j =
    stepD (stepD (turn f)) j * ((1-(j:ℝ)/orderR ι)*(1-((j:ℝ)+1)/orderR ι)) -
    stepD (turn f) j*(1-(j:ℝ)/orderR ι)/orderR ι := by
  rw [turn_difference _ (by omega),stepD,turn_difference _ h,
    turn_difference _ (by omega),Nat.cast_succ]
  unfold stepD
  ring

end

section

variable {s m i j : ℕ} {y : ℕ → ℝ}

def bend (y : ℕ → ℝ) (j : ℕ) := ∑ t ∈ range j, |stepD (stepD y) t|

lemma bend_incr (y : ℕ → ℝ) (j : ℕ) :
    bend y (j+1) = bend y j + |stepD (stepD y) j| := sum_range_succ _ j

lemma bend_mono (y : ℕ → ℝ) : Monotone (bend y) := monotone_nat_of_le_succ fun j => by
  rw [bend_incr]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma change_deriv (y : ℕ → ℝ) (h : i ≤ j) :
    |stepD y j - stepD y i| ≤ bend y j-bend y i := by
  rw [← sum_Ico_sub (stepD y) h,bend,bend,← sum_Ico_eq_sub _ h]
  exact Finset.abs_sum_le_sum_abs _ _

lemma grid_rem (y : ℕ → ℝ) (h : i ≤ j) (a : ℝ) (b : ∀ k ∈ Ico i j, |stepD y k-a| ≤ bend y j-bend y i) :
    |y j-y i-((j:ℝ)-i)*a| ≤ ((j:ℝ)-i)*(bend y j-bend y i) := by
  have v : ((Ico i j).card:ℝ) = (j:ℝ)-i := by rw [Nat.card_Ico,Nat.cast_sub h]
  have u := (Finset.abs_sum_le_sum_abs (fun k => stepD y k-a) (Ico i j)).trans
    (sum_le_sum b)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,v,
    show ∑ k ∈ Ico i j, stepD y k = _ from sum_Ico_sub y h] at u
  exact u

lemma size_rem (y : ℕ → ℝ) (m s : ℕ) :
    |y s-y m-((s:ℝ)-m)*stepD y m| ≤ ((s:ℝ)-m)*(bend y s-bend y m) := by
  rcases le_total m s with h|h
  · apply grid_rem _ h
    intro k hk
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    exact (change_deriv _ a).trans (sub_le_sub (bend_mono _ b.le) le_rfl)
  · have t := grid_rem y h (stepD y m) (by
      intro k hk
      obtain ⟨a,b⟩ := mem_Ico.mp hk
      rw [abs_sub_comm]
      exact (change_deriv _ b.le).trans (sub_le_sub_left (bend_mono _ a) _))
    rw [← abs_neg,show -(y s-y m-((s:ℝ)-m)*stepD y m) =
      y m-y s-((m:ℝ)-s)*stepD y m by ring]
    exact t.trans_eq (by ring)

end

section

variable {ι : Type} [Fintype ι] {m n j : ℕ} {p a b : ℝ}
variable {S T : Finset ι} {f : Finset ι → ℝ} {P : Law (Finset ι)}

lemma force_one (h : Chance p) (i : ι) (f : Finset ι → ℝ) :
    draw ι p (fun S => bit i S * f S) = p * draw ι p (fun S => f (insert i S)) := by
  simpa [bit] using force h {i} f

lemma draw_gradient (h : Chance p) (f : Finset ι → ℝ) :
    draw ι p (fun S => (S.card:ℝ)*f S) =
    ∑ i, p*draw ι p (fun S => f (insert i S)) := by
  simp_rw [← force_one h _ f]
  rw [← Law.sum]
  exact Law.congr _ fun S => by rw [← sum_mul,sum_bits]

lemma draw_center (h : Chance p) (s : (m:ℝ) = orderR ι*p) (a : ℝ) :
    draw ι p (fun S => ((S.card:ℝ)-m)*a) = 0 := by
  rw [Law.mulR,Law.sub,← total_card,draw_total _ h,Law.const,s,sub_self,zero_mul]

lemma bend_gradient (h : Chance p) (s : (m:ℝ) = orderR ι*p) (y : ℕ → ℝ) :
    draw ι p (fun S => ((S.card:ℝ)-m)*(bend y S.card-bend y m)) ≤
      m*draw ι p (fun S => |stepD (stepD y) S.card|) := by
  simp_rw [mul_sub _ (bend y _) (bend y m)]
  rw [Law.sub,draw_center h s,sub_zero]
  simp_rw [sub_mul _ (m:ℝ)]
  rw [Law.sub,Law.mul,draw_gradient h]
  have t (i : ι) : draw ι p (fun S => bend y (insert i S).card) ≤
      draw ι p (fun S => bend y S.card) + draw ι p (fun S => |stepD (stepD y) S.card|) := by
    rw [← Law.add]
    exact Law.mono _ fun S => by rw [← bend_incr]; exact bend_mono _ (card_insert_le ..)
  have a := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (t i) h.1
  rw [sum_const,nsmul_eq_mul,card_univ,← orderR] at a
  rw [s]
  linarith

theorem draw_taylor (h : Chance p) (s : (m:ℝ) = orderR ι*p) (y : ℕ → ℝ) :
    |draw ι p (fun S => y S.card)-y m| ≤
      m*draw ι p (fun S => |stepD (stepD y) S.card|) := by
  have v := Law.bound (draw ι p) (f := fun S => y S.card) (g := fun S =>
      y m+((S.card:ℝ)-m)*stepD y m) (h := fun S => ((S.card:ℝ)-m)*(bend y S.card-bend y m))
      (fun S => by rw [← sub_sub]; exact size_rem ..)
  rw [Law.add,Law.const,draw_center h s,add_zero] at v
  exact v.trans (bend_gradient h s y)

end

end Bases
