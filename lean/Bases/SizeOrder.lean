import Bases.Divergence
import Bases.Sampling

/-!
# Monotone coupling on the slices

Couple adjacent uniform sizes by a single insertion. For a bounded test of
nested failure sets the change is controlled by the number of changed labels.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

variable {P Q : Law (Finset ι)} {D : Finset ι → Finset ι}

lemma symAvg_test {f : Finset ι → ℝ} (hf : Test f) : Test (symAvg f) :=
  fun _ => (hf.comp _).eval _

lemma order_symAvg {f : Finset ι → ℝ} (hf : Antitone f) (h : S.card ≤ T.card) :
    symAvg f T ≤ symAvg f S := by
  obtain ⟨σ,e⟩ := permute_into h
  rw [← symAvg_perm f S σ]
  exact Law.mono _ fun τ => hf (permute_le τ e)

def expectedDefects (D : Finset ι → Finset ι) (S : Finset ι) :=
  symAvg (fun T => ((D T).card:ℝ)) S

lemma expected_avg (hp : SymmetricLaw P) (D : Finset ι → Finset ι) :
    P (expectedDefects D) = total (P.map D) := by
  unfold expectedDefects
  rw [symAvg_eq hp,total_card,Law.map_apply]

lemma expected_anti (hd : Antitone D) (e : S.card ≤ T.card) :
    expectedDefects D T ≤ expectedDefects D S :=
  order_symAvg (fun _ _ h => Nat.cast_le.mpr (card_le_card (hd h))) e

omit [Fintype ι] in
lemma test_change {f : Finset ι → ℝ} (hf : Test f) (e : S ⊆ T) :
    |f T - f S| ≤ (T.card:ℝ)-S.card := by
  rcases eq_or_ne S T with rfl|t
  · simp
  have u : (S.card:ℝ)+1 ≤ T.card := by
    exact_mod_cast (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e,t⟩))
  exact (hf T).dist (hf S) |>.trans (by linarith)

lemma order_test {f : Finset ι → ℝ} (hf : Test f) (hd : Antitone D) (e : S.card ≤ T.card) :
    |symAvg (f ∘ D) S - symAvg (f ∘ D) T| ≤ expectedDefects D S - expectedDefects D T := by
  obtain ⟨σ,t⟩ := permute_into e
  unfold expectedDefects
  rw [← symAvg_perm (f ∘ D) S σ,← symAvg_perm (fun x => ((D x).card : ℝ)) S σ]
  unfold symAvg
  conv_rhs => rw [← Law.sub]
  exact Law.bound _ fun τ => test_change hf (hd (permute_le τ t))

lemma order_sandwich {f : Finset ι → ℝ} (hf : Test f) (hd : Antitone D)
    {A B : Finset ι} (s : A.card ≤ S.card) (u : S.card ≤ B.card)
    (t : A.card ≤ T.card) (v : T.card ≤ B.card) :
    |symAvg (f ∘ D) S - symAvg (f ∘ D) T| ≤ expectedDefects D A - expectedDefects D B := by
  rcases le_total S.card T.card with a|a
  · exact (order_test hf hd a).trans (sub_le_sub (expected_anti hd s) (expected_anti hd v))
  · rw [abs_sub_comm]
    exact (order_test hf hd a).trans (sub_le_sub (expected_anti hd t) (expected_anti hd u))

lemma ordered_survive (hd : Antitone D) (e : S.card ≤ T.card) :
    symAvg (fun A => flag (D A = ∅)) S ≤ symAvg (fun A => flag (D A = ∅)) T := by
  obtain ⟨σ,t⟩ := permute_into e
  rw [← symAvg_perm _ S σ]
  refine Law.mono _ fun τ => flag_mono fun hu => ?_
  exact subset_empty.mp ((hd (permute_le τ t)).trans (by rw [hu]))

end

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

def Below (P Q : Law (Finset ι)) : Prop :=
  ∀ f g, (∀ S T, S ⊆ T → f S ≤ g T) → P f ≤ Q g

lemma draw_below (ι : Type) [Fintype ι] (hp : Chance p) (hq : Chance q) (t : p ≤ q) :
    Below (draw ι p) (draw ι q) := by
  suffices h : ∀ A : Finset ι, Below (bits A (fun _ => p)) (bits A (fun _ => q)) from h univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro f g e
    rw [bits_empty,bits_empty]
    exact e ∅ ∅ Subset.rfl
  | @insert i A hi ih =>
    intro f g e
    rw [bits_step (fun _ => hp) hi,bits_step (fun _ => hq) hi]
    have a := ih f g e
    have b := ih f (fun T => g (insert i T))
      (fun S T st => e S _ (st.trans (subset_insert ..)))
    have c := ih (fun S => f (insert i S)) (fun T => g (insert i T))
      (fun S T st => e _ _ (insert_subset_insert i st))
    linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hq.2),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr t),mul_le_mul_of_nonneg_left c hp.1]

variable {P Q : Law (Finset ι)}

omit [Fintype ι] in
lemma Below.mono (e : Below P Q) {f : Finset ι → ℝ} (a : Monotone f) :
    P f ≤ Q f := e f f fun _ _ h => a h

omit [Fintype ι] in
lemma Below.diff (e : Below P Q) {w a b : Finset ι → ℝ} {x : ℝ}
    (t : ∀ A B, A ⊆ B → x ≤ w A-w B+a A+b B) :
    x ≤ P w - Q w + P a + Q b := by
  have u := e (fun A => x - w A - a A) (fun B => b B - w B) (by
    intro A B h; linarith [t A B h])
  rw [Law.sub,Law.sub,Law.const,Law.sub] at u
  linarith

omit [Fintype ι] in
lemma Below.flip (e : Below P Q) {f : Finset ι → ℝ} (a : Antitone f) :
    Q f ≤ P f := by
  have t := e.mono (f := fun S => -1*f S) (fun S T h => by simpa using a h)
  rw [Law.mul,Law.mul] at t
  linarith

end

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

def outside (r s : ℝ) (S : Finset ι) := flag ((S.card:ℝ) < r ∨ s < S.card)
def tooHigh (r : ℝ) (S : Finset ι) := flag (r < S.card)
def tooLow (s : ℝ) (S : Finset ι) := flag ((S.card:ℝ) < s)

variable {L H P Q : Law (Finset ι)} {r s : ℝ}
variable {D : Finset ι → Finset ι} {f : Finset ι → ℝ}

lemma bracket_point (hd : Antitone D) (hf : Test f)
    {A B : Finset ι} (h : A ⊆ B) (S T : Finset ι) (r s : ℝ) :
    |symAvg (f ∘ D) S - symAvg (f ∘ D) T| ≤
      expectedDefects D A - expectedDefects D B +
        (tooHigh r A+outside r s S+outside r s T) + tooLow s B := by
  have u := sub_nonneg.mpr (expected_anti hd (card_le_card h))
  have t := symAvg_test (hf.comp D)
  have v := (t S).dist (t T)
  have h₁ : 0 ≤ tooHigh r A := flag_nn _
  have h₂ : 0 ≤ tooLow s B := flag_nn _
  have h₃ : 0 ≤ outside r s S := flag_nn _
  have h₄ : 0 ≤ outside r s T := flag_nn _
  by_cases e : ((A.card:ℝ) ≤ r ∧ s ≤ (B.card:ℝ)) ∧
      (r ≤ S.card ∧ (S.card:ℝ) ≤ s) ∧ (r ≤ T.card ∧ (T.card:ℝ) ≤ s)
  · obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨l,m⟩⟩ := e
    have z := order_sandwich hf hd (Nat.cast_le.mp (a.trans c)) (Nat.cast_le.mp (d.trans b))
      (Nat.cast_le.mp (a.trans l)) (Nat.cast_le.mp (m.trans b))
    linarith
  have w : 1 ≤ tooHigh r A + outside r s S + outside r s T + tooLow s B := by
    by_contra! h'
    have w1 : (A.card:ℝ) ≤ r := le_of_not_gt fun j => by
      have d : tooHigh r A = 1 := flag_yes j
      linarith
    have w2 : s ≤ B.card := le_of_not_gt fun j => by
      have d : tooLow s B = 1 := flag_yes j
      linarith
    have w3 : ¬ ((S.card:ℝ) < r ∨ s < S.card) := fun j => by
      have d : outside r s S = 1 := flag_yes j
      linarith
    have w4 : ¬ ((T.card:ℝ) < r ∨ s < T.card) := fun j => by
      have d : outside r s T = 1 := flag_yes j
      linarith
    push Not at w3 w4
    exact e ⟨⟨w1,w2⟩,w3,w4⟩
  exact v.trans (by linarith)

def bracketCost (L H P Q : Law (Finset ι)) (D : Finset ι → Finset ι) (r s : ℝ) :=
  total (L.map D) - total (H.map D) + L (tooHigh r) + H (tooLow s) +
    P (outside r s) + Q (outside r s)

lemma bracket_bound (hd : Antitone D) (hf : Test f) (hl : SymmetricLaw L)
    (hh : SymmetricLaw H) (hb : Below L H) (hp : SymmetricLaw P) (hq : SymmetricLaw Q) (r s : ℝ) :
    |P (f ∘ D)-Q (f ∘ D)| ≤ bracketCost L H P Q D r s := by
  have t (S T : Finset ι) := hb.diff (w := expectedDefects D)
    (a := fun A => tooHigh r A+outside r s S+outside r s T) (b := tooLow s)
    (fun _ _ h => bracket_point hd hf h S T r s)
  simp only [Law.add_const,expected_avg hl,expected_avg hh] at t
  rw [← symAvg_eq hp (f ∘ D),← symAvg_eq hq (f ∘ D)]
  let F := symAvg (f ∘ D)
  let c := total (L.map D) - total (H.map D) + L (tooHigh r) + H (tooLow s)
  have e (S : Finset ι) : |F S - Q F| ≤ c + outside r s S + Q (outside r s) := by
    rw [← Q.const (F S),← Q.const (c+outside r s S),← Law.add]
    exact Q.bound fun T => by unfold c F;linarith [t S T]
  change |P F-Q F| ≤ c + P (outside r s) + Q (outside r s)
  rw [← P.const (Q F),← P.const c,← P.const (Q (outside r s))]
  rw [← Law.add,← Law.add]
  exact P.bound e

end

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

variable {L H P Q : Law (Finset ι)} {D : Finset ι → Finset ι}

theorem size_compare (hd : Antitone D) (hl : SymmetricLaw L)
    (hh : SymmetricLaw H) (hb : Below L H) (hp : SymmetricLaw P) (hq : SymmetricLaw Q) (r s : ℝ) :
    TV (P.map D) (Q.map D) ≤ bracketCost L H P Q D r s :=
  TV_le ((abs_nonneg _).trans (bracket_bound hd (Test.flag (fun _ => True)) hl hh hb hp hq r s))
    (fun _ hf => bracket_bound hd hf hl hh hb hp hq r s)

lemma large_sample (hd : Antitone D) (hp : SymmetricLaw P) (hh : SymmetricLaw H) (r s : ℝ) :
    survive (P.map D) ≤ survive (H.map D) + P (outside r s) + H (tooLow s) := by
  let f := fun A => flag (D A = ∅)
  let u := symAvg f
  have t := symAvg_test (Test.flag (fun A => D A = ∅))
  have z (S T : Finset ι) : u S ≤ u T + outside r s S + tooLow s T := by
    have a : 0 ≤ outside r s S := flag_nn _
    have b : 0 ≤ tooLow s T := flag_nn _
    have h0 : 0 ≤ u T := (t T).1
    have h1 : u S ≤ 1 := (t S).2
    by_cases h : s < S.card
    · have : outside r s S = 1 := flag_yes (.inr h)
      linarith
    by_cases h' : (T.card:ℝ) < s
    · have : tooLow s T = 1 := flag_yes h'
      linarith
    have : u S ≤ u T := ordered_survive hd (Nat.cast_le.mp ((not_lt.mp h).trans (not_lt.mp h')))
    linarith
  have y (S : Finset ι) : u S ≤ H u + outside r s S + H (tooLow s) := by
    have a := H.lower (z S)
    rwa [Law.add,Law.add_const] at a
  have e := P.mono y
  rw [Law.add,Law.add,Law.const,Law.const] at e
  unfold u at e
  rw [symAvg_eq hp,symAvg_eq hh] at e
  exact e

end

end Bases
