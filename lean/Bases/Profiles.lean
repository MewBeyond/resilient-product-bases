import Bases.Tuples

/-!
# The whole deletion and packing profile

At each label we record the minimum of each score and the cutoff. A single
sample supplies both coordinates. Unsaturated packings locate every coordinate
that can still change after an insertion.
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

omit [Group G] [Fintype G] in
lemma packing_cover (A : Edges G) (hn : ∀ e ∈ A, e.Nonempty) : packing A ≤ cover A := by
  obtain ⟨D, d, b⟩ := cover_spec A
  obtain ⟨U, u, t, a⟩ := packing_spec A
  have choose (e : Finset G) (he : e ∈ U) : ∃ x ∈ e, x ∈ D :=
    not_disjoint_iff.mp (b e (u he) (hn e (u he)))
  let f : {e // e ∈ U} → {x // x ∈ D} := fun e =>
    ⟨(choose e e.property).choose,(choose e e.property).choose_spec.2⟩
  have hf (e : {e // e ∈ U}) : (f e).val ∈ e.val := (choose e e.property).choose_spec.1
  rw [← a,← d]
  apply card_le_card_of_injective (f := f)
  intro i j h
  apply Subtype.ext
  by_contra he
  have q : Disjoint i.val j.val := t i.property j.property he
  exact disjoint_left.mp q (hf i) (by rw [h];exact hf j)

/-- Both scores on the same sample. Coordinates outside the inspection set are filled to h. -/
abbrev Scores (G : Type) := Rule → G → ℕ

def readout (U : Finset G) (h : ℕ) (A : Edges G) (v : G → ℕ) (S : Finset G) : Scores G :=
  fun r g => if g ∈ U then min h (costs r reps A S g + v g) else h

def low (h : ℕ) (A : Edges G) (v : G → ℕ) (S : Finset G) (g : G) : Prop :=
  costs .matching reps A S g + v g < h

lemma lower_rule (r : Rule) (A : Edges G) (S : Finset G) (g : G) :
    costs .matching reps A S g ≤ costs r reps A S g := by
  cases r
  · apply packing_cover
    intro e he
    exact (pool_shape (reps_sub (mem_univ _) (mem_inter.mp (mem_filter.mp he).1).2)).1
  · exact le_rfl

lemma full_read {T : Finset G} {w : G → ℕ} (hg : ¬low h A v S g)
    (ab : A ⊆ B) (st : S ⊆ T) (vw : v ≤ w) (r : Rule) (U : Finset G) :
    readout U h B w T r g = h := by
  have hl : h ≤ costs r reps B T g + w g :=
    (not_lt.mp hg).trans (Nat.add_le_add
      ((lower_rule r A S g).trans (costs_mono ab st g)) (vw _))
  simp [readout, min_eq_left hl]

lemma read_same {w : G → ℕ} {T : Finset G} {r : Rule}
    (he : active (A ∩ reps g) S = active (B ∩ reps g) T) (hv : v g = w g)
    (h : ℕ) (U : Finset G) :
    readout U h A v S r g = readout U h B w T r g := by
  simp only [readout,costs,he,hv]

lemma idle (f : ∀ i ∈ U, low h A v S i → e ∉ reps i)
    {T : Finset G} (st : S ⊆ T) (k : ℕ) :
    readout U h (insert e A) v T = readout U h A v T ∧
    readout U h A (tag reps e k+v) T = readout U h A v T := by
  constructor <;> funext r i
  all_goals
    by_cases j : i ∈ U
    · by_cases a : low h A v S i
      · have b := f i j a
        have c : insert e A ∩ reps i = A ∩ reps i := by
          ext x
          by_cases ex : x = e
          · simp [ex,b]
          · simp [ex]
        simp [readout,costs,c,tag,b]
      · first
        | rw [full_read a (subset_insert ..) st le_rfl,full_read a Subset.rfl st le_rfl]
        | rw [full_read a Subset.rfl st (shift_nn reps v e _),full_read a Subset.rfl st le_rfl]
    · simp [readout,j]

lemma alone (he : e.Nonempty)
    (f : ∀ i ∈ U, low h A v S i → ∀ b ∈ near (A ∩ reps i) e, ¬ b \ e ⊆ S) :
    readout U h (insert e A) v (e ∪ S) = readout U h A (tag reps e 1 + v) S ∧
    readout U h A v (e ∪ S) = readout U h A v S := by
  constructor <;> funext r i
  all_goals
    by_cases j : i ∈ U
    · by_cases a : low h A v S i
      · obtain ⟨s,b⟩ := no_touch (f i j a)
        have z := congrFun (costs_on (A := A ∩ reps i) r reps he
          (show e ⊆ e ∪ S from subset_union_left) b) i
        have l : insert e (A ∩ reps i) ∩ reps i = insert e A ∩ reps i := by
          ext x
          simp only [mem_inter,mem_insert]
          tauto
        simp only [costs,l,Pi.add_apply,inter_assoc,inter_self,s] at z
        simp only [readout,costs,Pi.add_apply,s,z,add_assoc]
      · first
        | rw [full_read a (subset_insert ..) subset_union_right le_rfl,
              full_read a Subset.rfl Subset.rfl (shift_nn reps v e _)]
        | rw [full_read a Subset.rfl subset_union_right le_rfl,
              full_read a Subset.rfl Subset.rfl le_rfl]
    · simp [readout,j]

def tariff (p : ℝ) (e K : Finset G) : ℝ :=
  if e ∈ pool K then bill p (pool K) e else 0

def costAt (p : ℝ) (h : ℕ) (A : Edges G) (v : G → ℕ) (e K S : Finset G) : ℝ :=
  if e ∈ pool K then
    ((p^e.card)^2 + p^e.card *
      ∑ f ∈ near ((pool K).erase e) e, flag (f \ e ⊆ S)) *
      test .matching reps K h A v S
  else 0

lemma cost_nn (hp : 0 ≤ p) (h : ℕ) (A : Edges G) (v : G → ℕ) (e K S : Finset G) :
    0 ≤ costAt p h A v e K S := by
  unfold costAt
  split
  · exact mul_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg hp _) (sum_nonneg fun _ _ => flag_nn _))) (flag_nn _)
  · exact le_rfl

lemma tariff_nn (hp : 0 ≤ p) (e K : Finset G) : 0 ≤ tariff p e K := by
  unfold tariff
  split
  · exact bill_nn hp ..
  · exact le_rfl

lemma charge_pair (hp : 0 ≤ p) (hi : i ∈ U) (hj : j ∈ U) (li : low h A v S i)
    (lj : low h A v S j) (ie : e ∈ reps i) :
    (p^e.card)^2+p^e.card * (∑ f ∈ near ((pool {i,j}).erase e) e, flag (f \ e ⊆ S)) ≤
      ∑ a ∈ U, ∑ b ∈ U, costAt p h A v e {a,b} S := by
  have u : e ∈ pool {i,j} := reps_sub (mem_insert_self ..) ie
  have t : test .matching reps {i,j} h A v S = 1 := by
    unfold test short
    rw [flag_yes]
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact li
    · exact lj
  have y : costAt p h A v e {i,j} S ≤ ∑ a ∈ U, ∑ b ∈ U, costAt p h A v e {a,b} S :=
    (single_le_sum (f := fun b => costAt p h A v e {i,b} S)
      (fun _ _ => cost_nn hp ..) hj).trans
      (single_le_sum (f := fun a => ∑ b ∈ U, costAt p h A v e {a,b} S)
        (fun _ _ => sum_nonneg fun _ _ => cost_nn hp ..) hi)
  refine le_trans ?_ y
  rw [costAt,if_pos u,t,mul_one]

def localTest (F : Scores G → ℝ) (U : Finset G) (h : ℕ)
    (A : Edges G) (v : G → ℕ) (S : Finset G) := F (readout U h A v S)

def variationAt (F : Scores G → ℝ) (U : Finset G) (h : ℕ)
    (A : Edges G) (v : G → ℕ) (S : Finset G) (e : Finset G) :=
  localTest F U h (insert e A) v S - localTest F U h A v S

lemma change_point (hp : 0 ≤ p) (hh : 1 ≤ h) (he : e.Nonempty) (ea : e ∉ A)
    {F : Scores G → ℝ} (hf : Test F) (U : Finset G) (v : G → ℕ) (S : Finset G) :
    |(localTest F U h A v S + p^e.card * variationAt F U h A v (e ∪ S) e) -
      step p h reps e (fun y => localTest F U h A (y+v) S)| ≤
      3 * ∑ i ∈ U, ∑ j ∈ U, costAt p h A v e {i,j} S := by
  let q := p^e.card
  have hq : 0 ≤ q := pow_nonneg hp _
  let z (k : ℕ) := localTest F U h A (tag reps e k + v) S
  have a : z 0 = localTest F U h A v S := by simp only [z,tag_zero,zero_add]
  have b : step p h reps e (fun y => localTest F U h A (y+v) S) = pois h q z := rfl
  have c : Test z := fun _ => hf _
  let t := variationAt F U h A v (e ∪ S) e
  rw [b,← a]
  change |z 0 + q*t - pois h q z| ≤ _
  by_cases is : ∀ i ∈ U, low h A v S i → e ∉ reps i
  · have zc : pois h q z = z 0 := (pois h q).fixed fun i => by
      rw [a]
      unfold z localTest
      rw [(idle is Subset.rfl i).2]
    have tz : t = 0 := by
      unfold t variationAt localTest
      rw [(idle is (subset_union_right (s₁ := e)) 0).1,sub_self]
    rw [zc,tz,mul_zero,add_zero,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_nn hp ..)
  push Not at is
  obtain ⟨i,hi,li,ie⟩ := is
  let M := ∑ i ∈ U, ∑ j ∈ U, costAt p h A v e {i,j} S
  have bq : q^2 ≤ M :=
    (le_add_of_nonneg_right (mul_nonneg hq (sum_nonneg fun _ _ => flag_nn _))).trans
      (charge_pair hp hi hi li li ie)
  have r := trial_error hq hh (f := z) (M := 1) (fun i => (c i).1) (fun i => (c i).2)
  rw [mul_one] at r
  have s : |z 0 + q*t - ((1-q)*z 0 + q*z 1)| ≤ 2*M := by
    by_cases one : ∀ j ∈ U, low h A v S j → ∀ f ∈ near (A ∩ reps j) e, ¬f \ e ⊆ S
    · have te : t = z 1-z 0 := by
        rw [a]
        unfold t variationAt z localTest
        rw [(alone he one).1,(alone he one).2]
      rw [te,show z 0+q*(z 1-z 0)= (1-q)*z 0 + q*z 1 by ring,sub_self,abs_zero]
      linarith [sq_nonneg q]
    push Not at one
    obtain ⟨j,hj,lj,f,mf,fs⟩ := one
    obtain ⟨d,y⟩ := mem_filter.mp mf
    obtain ⟨fa,fj⟩ := mem_inter.mp d
    have fm : f ∈ near ((pool {i,j}).erase e) e :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => ea (eq ▸ fa),reps_sub (by simp) fj⟩,y⟩
    have cost : q ≤ M := by
      have zf : (1:ℝ) ≤ ∑ b ∈ near ((pool {i,j}).erase e) e, flag (b \ e ⊆ S) := by
        simpa only [flag_yes fs] using single_le_sum (f := fun b => flag (b \ e ⊆ S))
          (fun _ _ => flag_nn _) fm
      exact le_trans (b := q^2 + q * ∑ b ∈ near ((pool {i,j}).erase e) e, flag (b \ e ⊆ S))
        (by nlinarith) (charge_pair hp hi hj li lj ie)
    have ht : |t| ≤ 1 := (hf _).dist (hf _)
    have h0 := (c 1).dist (c 0)
    have hc : |t - (z 1 - z 0)| ≤ 2 := by linarith [abs_sub t (z 1-z 0)]
    rw [show z 0 + q*t - ((1-q)*z 0 + q*z 1) = q*(t-(z 1-z 0)) by ring,
      abs_mul, abs_of_nonneg hq]
    nlinarith
  change _ ≤ 3*M
  rw [abs_sub_comm] at r
  linarith [abs_sub_le (z 0+q*t) ((1-q)*z 0+q*z 1) (pois h q z)]

end Profile
end Bases
