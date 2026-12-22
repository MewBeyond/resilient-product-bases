import Bases.Replacement

/-!
# Compression of a marked Poisson process

Stable tests see only specified labels and only counts up to the cap. The laws
can therefore be compressed independently on each fibre of the label map.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {α ι : Type}

def Stable (K : Finset ι) (h : ℕ) (f : (ι → ℕ) → ℝ) : Prop :=
  ∀ x y : ι → ℕ, (∀ i ∈ K, min h (x i) = min h (y i)) → f x = f y

def Agree (K : Finset ι) (h : ℕ) (P Q : Law (ι → ℕ)) : Prop :=
  ∀ f, Stable K h f → P f = Q f

variable {P Q R T : Law (ι → ℕ)} {K J : Finset ι} {h : ℕ} {f : (ι → ℕ) → ℝ}

lemma cap_add {m n : ℕ} (a : min h m = min h n) (k : ℕ) : min h (m+k) = min h (n+k) := by
  omega

lemma Stable.shift (a : Stable K h f) (v : ι → ℕ) : Stable K h (fun x => f (x+v)) :=
  fun _ _ b => a _ _ (fun i hi => cap_add (b i hi) _)

lemma Stable.short (K : Finset ι) (h : ℕ) : Stable K h (Switch.short K h) := by
  intro x y e
  apply congrArg flag
  apply propext
  constructor <;> intro b i hi <;> have := b i hi <;> have := e i hi <;> omega

lemma Agree.symm (a : Agree K h P Q) : Agree K h Q P := fun _ b => (a _ b).symm

lemma Agree.trans (a : Agree K h P Q) (b : Agree K h Q R) : Agree K h P R :=
  fun _ c => (a _ c).trans (b _ c)

lemma Agree.weaken (a : Agree K h P Q) (b : J ⊆ K) : Agree J h P Q :=
  fun f hf => a f (fun _ _ e => hf _ _ fun i hi => e i (b hi))

lemma Agree.add (a : Agree K h P Q) (b : Agree K h R T) :
    Agree K h (P+R) (Q+T) := by
  intro f hf
  rw [Law.conv,Law.conv]
  refine Eq.trans ?_ (Q.congr fun x => b (fun y => f (x+y)) ?_)
  · apply a
    exact fun _ _ e => R.congr fun v => hf.shift v _ _ e
  · simpa only [add_comm x] using hf.shift x

lemma Agree.sum {M N : α → Law (ι → ℕ)} {s : Finset α} (a : ∀ i ∈ s, Agree K h (M i) (N i)) :
    Agree K h (∑ i ∈ s, M i) (∑ i ∈ s, N i) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => by simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (a _ (mem_insert_self ..)).add (ih fun j hj => a _ (mem_insert_of_mem hj))

def mask (K : Finset ι) (j : ℕ) : ι → ℕ := fun i => if i ∈ K then j else 0

def mark (h : ℕ) (K : Finset ι) (z : ℝ) := (pois h z).map (mask K)

@[simp] lemma mark_zero (h : ℕ) (K : Finset ι) : mark h K 0 = 0 := by
  apply Law.ext
  intro f
  rw [mark,pois_0,Law.map_apply,Law.point_apply,show mask K 0 = 0 by ext; simp [mask]]
  rfl

lemma mark_add (K : Finset ι) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    Agree J h (mark h K x + mark h K y) (mark h K (x+y)) := by
  intro f hf
  simp only [mark,Law.conv,Law.map_apply]
  have u (m n : ℕ) : mask K m + mask K n = mask K (m+n) := by
    ext i
    by_cases t : i ∈ K <;> simp [mask,t]
  simp_rw [u]
  refine splitting a b (fun i => f (mask K i)) fun i hi => hf _ _ ?_
  intro j _
  by_cases t : j ∈ K <;> simp [mask,t,hi]

lemma mark_sum (K : Finset ι) {s : Finset α} {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) :
    Agree J h (∑ i ∈ s, mark h K (w i)) (mark h K (∑ i ∈ s, w i)) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => by simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have a : ∀ j ∈ s, 0 ≤ w j := fun j hj => hw j (mem_insert_of_mem hj)
    exact (Agree.add (P := mark h K (w i)) (Q := mark h K (w i)) (fun _ _ => rfl) (ih a)).trans
      (mark_add K (hw _ (mem_insert_self ..)) (sum_nonneg a))

end

section

variable {α ι : Type}

lemma Law.fixed (P : Law α) {f : α → ℝ} {x : ℝ} (h : ∀ i, f i = x) : P f = x :=
  (P.congr (g := fun _ => x) h).trans (P.const x)

variable {R : ι → Edges α} {K : Finset ι} {A B : Edges α} {h : ℕ} {p : ℝ}

def fibre (R : ι → Edges α) (K : Finset ι) (e : Finset α) := K.filter (fun i => e ∈ R i)

lemma agree_cell (hp : 0 ≤ p) {U : Finset ι}
    (ha : ∀ e ∈ A, ∀ i ∈ K, e ∈ R i ↔ i ∈ U) :
    Agree K h (Switch.model R h p A) (mark h U (∑ e ∈ A, p^e.card)) := by
  refine Agree.trans (Q := ∑ e ∈ A, mark h U (p^e.card)) ?_
    (mark_sum U (fun _ _ => pow_nonneg hp _))
  refine Agree.sum fun e he f hf => (pois h (p^e.card)).congr fun j => hf _ _ fun i hi => ?_
  simp [mask,tag,ha e he i hi]

lemma agree_group (hp : 0 ≤ p) (A : Edges α) (R : ι → Edges α) (h : ℕ) (K : Finset ι) :
    Agree K h (Switch.model R h p A)
      (∑ U ∈ K.powerset, mark h U (∑ e ∈ A with fibre R K e = U, p^e.card)) := by
  have t (e : Finset α) (_ : e ∈ A) : fibre R K e ∈ K.powerset :=
    mem_powerset.mpr (filter_subset ..)
  rw [Switch.model,← sum_fiberwise_of_maps_to t]
  apply Agree.sum
  intro U _
  apply agree_cell hp
  intro e he i hi
  rw [← (mem_filter.mp he).2]
  simp [fibre,hi]

lemma agree_omit (R : ι → Edges α) (h : ℕ) (p : ℝ) (s : A ⊆ B)
    (ha : ∀ e ∈ B, e ∉ A → ∀ i ∈ K, e ∉ R i) :
    Agree K h (Switch.model R h p B) (Switch.model R h p A) := by
  have hb : Agree K h (Switch.model R h p (B \ A)) 0 := by
    unfold Switch.model
    rw [← sum_const_zero (s := B \ A) (M := Law (ι → ℕ))]
    apply Agree.sum
    intro e he f hf
    obtain ⟨hb,hn⟩ := mem_sdiff.mp he
    rw [Switch.step,Law.map_apply]
    change _ = f 0
    apply Law.fixed
    intro i
    exact hf _ _ fun j hj => by simp [tag,ha e hb hn j hj]
  have ht := hb.add (T := Switch.model R h p A) (R := Switch.model R h p A)
    (fun _ _ => rfl)
  unfold Switch.model at *
  rwa [zero_add,sum_sdiff s] at ht

end

end Bases
