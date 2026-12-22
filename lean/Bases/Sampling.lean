import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Finite
import Bases.Means
import Bases.Projection

/-!
# Uniform subsets, repeated draws and their symmetries

Permutation invariance recovers uniformity conditional on size. The word sum
uses the image of the word, so removing a vertex removes all repetitions.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {α : Type}

def uniformOn (S : Finset α) (ne : S.Nonempty) : Law α :=
  Law.mix S (fun _ => (S.card:ℝ)⁻¹) (by intros; positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast ne.card_pos.ne')]) id

lemma uniformOn_avg {S : Finset α} (h : S.Nonempty) (f : α → ℝ) :
    uniformOn S h f = (S.card:ℝ)⁻¹ * ∑ i ∈ S, f i := by
  rw [mul_sum]; rfl

lemma uniformOn_congr {S : Finset α} (h : S.Nonempty) {f g : α → ℝ}
    (e : ∀ i ∈ S, f i = g i) : uniformOn S h f = uniformOn S h g := by
  rw [uniformOn_avg,uniformOn_avg,sum_congr rfl e]

def fair (α : Type) [Fintype α] [Nonempty α] : Law α := uniformOn univ univ_nonempty

lemma fair_avg [Fintype α] [Nonempty α] (f : α → ℝ) :
    fair α f = (orderR α)⁻¹ * ∑ i, f i := by
  rw [fair,uniformOn_avg,card_univ,orderR]

lemma fair_perm [Fintype α] [Nonempty α] (f : α → ℝ) (σ : Equiv.Perm α) :
    fair α (fun x => f (σ x)) = fair α f := by
  rw [fair_avg,fair_avg,Fintype.sum_equiv σ (fun x => f (σ x)) f (fun _ => rfl)]

def permute (σ : Equiv.Perm α) (S : Finset α) := S.map σ.toEmbedding
def SymmetricLaw (P : Law (Finset α)) : Prop :=
  ∀ σ f, P (fun S => f (permute σ S)) = P f

@[simp] lemma permute_id (S : Finset α) : permute 1 S = S := by
  unfold permute
  change S.map (Function.Embedding.refl _) = _
  simp

@[simp] lemma permute_mul (σ τ : Equiv.Perm α) (S : Finset α) :
    permute σ (permute τ S) = permute (σ*τ) S := Finset.map_map ..

@[simp] lemma permute_card (σ : Equiv.Perm α) (S : Finset α) :
    (permute σ S).card = S.card := card_map _

lemma permute_le (σ : Equiv.Perm α) : Monotone (permute σ) :=
  fun _ _ h => map_subset_map.mpr h

variable [Fintype α]

lemma permute_into {S T : Finset α} (h : S.card ≤ T.card) :
    ∃ σ, permute σ S ⊆ T := by
  obtain ⟨V,hv⟩ := powersetCard_nonempty.mpr h
  obtain ⟨sub,e⟩ := mem_powersetCard.mp hv
  let u := equivOfCardEq e.symm
  refine ⟨Equiv.extendSubtype u,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  refine sub ?_
  rw [Equiv.toEmbedding_apply,Equiv.extendSubtype_apply_of_mem u x hx]
  exact (u ⟨x,hx⟩).property

def symAvg (f : Finset α → ℝ) (S : Finset α) := fair (Equiv.Perm α) (fun σ => f (permute σ S))

lemma symAvg_perm (f : Finset α → ℝ) (S : Finset α) (σ : Equiv.Perm α) :
    symAvg f (permute σ S) = symAvg f S := by
  simp only [symAvg,permute_mul]
  exact fair_perm (fun τ => f (permute τ S)) (Equiv.mulRight σ)

lemma symAvg_eq {P : Law (Finset α)} (e : SymmetricLaw P) (f : Finset α → ℝ) :
    P (symAvg f) = P f := by
  unfold symAvg
  rw [Law.swap']
  exact Law.fixed _ (fun σ => e σ f)

end

section

variable {ι : Type} [Fintype ι] {m : ℕ} {p q : ℝ} {S T : Finset ι}

def fixed (ι : Type) [Fintype ι] (m : ℕ) : Law (Finset ι) :=
  if e : m ≤ Fintype.card ι then
    uniformOn (powersetCard m univ) (powersetCard_nonempty.mpr (by simpa))
  else Law.point univ

def iid (ι : Type) [Fintype ι] [Nonempty ι] : ℕ → Law (Finset ι) :=
  Nat.rec (motive := fun _ => Law (Finset ι)) (Law.point ∅)
    (fun _ P => P.bind fun S => (fair ι).map (fun x => insert x S))

lemma iid_zero (ι : Type) [Fintype ι] [Nonempty ι] :
    iid ι 0 = Law.point ∅ := rfl

lemma iid_succ (ι : Type) [Fintype ι] [Nonempty ι] (m : ℕ) :
    iid ι (m+1) = (iid ι m).bind fun S => (fair ι).map (fun x => insert x S) := rfl

inductive Scheme
| coin
| uniform
| repeatDraw
deriving DecidableEq

def sample (ι : Type) [Fintype ι] [Nonempty ι] (s : Scheme) (m : ℕ) (p : ℝ) : Law (Finset ι) :=
  match s with
  | .coin => draw ι p
  | .uniform => fixed ι m
  | .repeatDraw => iid ι m

omit [Fintype ι] in
lemma sym_sum {A : Finset (Finset ι)} (σ : Equiv.Perm ι)
    (u : ∀ τ, ∀ S ∈ A, permute τ S ∈ A) (f : Finset ι → ℝ) :
    ∑ S ∈ A, f (permute σ S) = ∑ S ∈ A, f S := by
  refine sum_bij' (fun S _ => permute σ S) (fun S _ => permute σ⁻¹ S)
    (u σ) (u σ⁻¹) ?_ ?_ (fun _ _ => rfl)
  · intros; simp
  · intros; simp

lemma fixed_avg (hm : m ≤ Fintype.card ι) {x : ℝ} {f : Finset ι → ℝ}
    (h : ∀ S, S.card = m → f S = x) : fixed ι m f = x := by
  rw [fixed,dif_pos hm]
  exact (uniformOn_congr _ (g := fun _ => x) fun _ u => h _ (mem_powersetCard.mp u).2).trans
    (Law.const ..)

lemma fixed_sym (hm : m ≤ Fintype.card ι) : SymmetricLaw (fixed ι m) := by
  intro σ f
  rw [fixed,dif_pos hm,uniformOn_avg,uniformOn_avg]
  congr 1
  apply sym_sum
  intro τ S h
  exact mem_powersetCard.mpr ⟨subset_univ _,by rw [permute_card,(mem_powersetCard.mp h).2]⟩

lemma coin_sym (ι : Type) [Fintype ι] (hp : Chance p) : SymmetricLaw (draw ι p) := by
  intro σ f
  unfold draw
  rw [bits_eq (fun _ => hp),bits_eq (fun _ => hp)]
  let w (S : Finset ι) := weights univ (fun _ => p) S * f S
  refine Eq.trans ?_ (sym_sum σ (fun _ _ _ => mem_powerset.mpr (subset_univ _)) w)
  apply sum_congr rfl
  intro S _
  simp [w,weights,card_sdiff_of_subset (subset_univ _)]

lemma iid_sym (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ) : SymmetricLaw (iid ι n) := by
  induction n with
  | zero =>
    intro σ f
    simp [iid_zero,permute]
  | succ m ih =>
    intro σ f
    simp only [iid_succ,Law.bind_apply,Law.map_apply]
    refine Eq.trans ?_ (ih σ (fun T => fair ι (fun x => f (insert x T))))
    apply Law.congr
    intro S
    simpa [permute] using fair_perm (fun x => f (insert x (permute σ S))) σ

end

section

variable {ι : Type} [Fintype ι] [Nonempty ι] {m : ℕ}

omit [Fintype ι] [Nonempty ι] in
lemma cons_support (x : ι) (f : Fin m → ι) :
    univ.image (Fin.cons (α := fun _ : Fin (m+1) => ι) x f) = insert x (univ.image f) := by
  ext a
  simp only [mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,t⟩
    cases i using Fin.cases with
    | zero => exact Or.inl t.symm
    | succ i => exact Or.inr ⟨i,by simpa using t⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨i.succ,Fin.cons_succ ..⟩

theorem iid_words (f : Finset ι → ℝ) (k : ℕ) :
    iid ι k f = ((Fintype.card ι:ℝ)^k)⁻¹ * ∑ w : Fin k → ι, f (univ.image w) := by
  induction k generalizing f with
  | zero =>
    rw [iid_zero,Law.point_apply]
    simp
  | succ n ih =>
    rw [iid_succ,Law.bind_apply,ih, ←Equiv.sum_comp
      (Fin.consEquiv (fun _ : Fin (n+1) => ι)), Fintype.sum_prod_type]
    simp only [Law.map_apply,fair_avg,Fin.consEquiv,Equiv.coe_fn_mk,cons_support]
    rw [← mul_sum, sum_comm (s := (univ : Finset (Fin n → ι)))
      (t := (univ : Finset ι)),pow_succ,mul_inv_rev,orderR]
    ring

end

end Bases
