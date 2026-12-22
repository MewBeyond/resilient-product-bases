import Bases.Exceptional
import Bases.Signed

/-!
# Explicit witnesses to both transitions

The two witnesses share the same window argument. Their designated classes
have different sizes and hence different normal survival functions.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

structure Witness (l : Filter ι) (T : ι → Play) (q : ι → ℝ) (j : ℕ)
    (g : ∀ i, (T i).G) : Prop where
  weight : Tendsto q l atTop
  large : Tendsto (fun i => (T i).n) l atTop
  exceptional : ∀ i, Isolated (q i) j (g i)

def tri (k : ℕ) := orderR (fq 3 k)
def affine (k : ℕ) := host (AffineSquare (fq 3 k))
def signed (k : ℕ) := host (Signed (fq 3 k))
def special (k : ℕ) : (signed k).G := Signed.atZ (fq 3 k) 1

theorem affine_witness : Witness atTop affine tri 1 (fun _ => 1) := by
  refine ⟨fq_grow 3,?_,fun i => affine_iso (prime_power_ok i)⟩
  apply tendsto_atTop_mono (fun k => show tri k ≤ (affine k).n from ?_) (fq_grow 3)
  change orderR (fq 3 k) ≤ orderR (AffineSquare (fq 3 k))
  rw [affine_order (prime_power_ok k)]
  nlinarith [large_field (prime_power_ok k)]

theorem signed_witness : Witness atTop signed tri 2 special := by
  refine ⟨fq_grow 3,?_,fun i => Signed.signed_iso (prime_power_ok i)⟩
  apply tendsto_atTop_mono (fun k => show tri k ≤ (signed k).n from ?_) (fq_grow 3)
  change orderR (fq 3 k) ≤ orderR (Signed (fq 3 k))
  rw [Signed.order]
  have p := large_field (prime_power_ok k)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith))
  linarith [le_self_pow₀ (order_one (fq 3 k)) (show (3:ℕ) ≠ 0 by decide),order_pos (fq 3 k)]

def criticalSeries (T : ι → Play) (H : ι → ℕ) (j : ℕ) (s : Scheme) (z : ℝ) :=
  experiments T H (fun i => criticalX (T i).L (H i) (stretch j) z) s
def superSeries (T : ι → Play) (H : ι → ℕ) (j : ℕ) (s : Scheme) (t : ℝ) :=
  experiments T H (fun i => superX (H i) (stretch j) t) s

def boundary (j : ℕ) (t : ℝ) := if j=1 then Phi t else Phi2 t

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

variable {g : ∀ i, (T i).G} {q : ι → ℝ} {j : ℕ} {t b β A : ℝ} {H : ι → ℕ}

theorem Spot.survival_window [l.IsCountablyGenerated] (e : Spot l T q j g t b)
    (hj : j=1 ∨ j=2) (r : Rule) :
    Tendsto (fun i => survive ((T i).D r)) l (𝓝 (boundary j t * exp (-b))) := by
  rcases hj with h|h
  · rw [boundary,if_pos h];exact e.at_one h r
  rw [boundary,if_neg (by omega)]
  exact e.at_two h r

lemma Witness.critical (w : Witness l T q j g) (hj : 1 ≤ j)
    (c : Critical l (fun i => (T i).L) H (stretch j) β)
    (s : Scheme) (z : ℝ) :
    Spot l (criticalSeries T H j s z) q j g (normalShift (stretch j) β) (exp (-z)) :=
  ⟨phase_critical (stretch_gt hj) w.large c s z,w.weight,w.exceptional⟩

lemma Witness.super (w : Witness l T q j g) (hj : 1 ≤ j) (ha : alpha j < A)
    (u : Tendsto (fun i => (H i:ℝ)/(T i).L) l (𝓝 A)) (s : Scheme) (t : ℝ) :
    Spot l (superSeries T H j s t) q j g t 0 :=
  ⟨phase_super (stretch_gt hj) ha w.large u s t,w.weight,w.exceptional⟩

def Transitions (l : Filter ι) (T : ι → Play) (j : ℕ) : Prop :=
  ∀ (H : ι → ℕ) (s : Scheme) (r : Rule),
    (∀ β : ℝ, Critical l (fun i => (T i).L) H (stretch j) β → ∀ z : ℝ,
      Tendsto (fun i => survive ((criticalSeries T H j s z i).D r)) l
        (𝓝 (boundary j (normalShift (stretch j) β) * exp (-exp (-z))))) ∧
    (∀ A : ℝ, alpha j < A → Tendsto (fun i => (H i:ℝ)/(T i).L) l (𝓝 A) → ∀ t : ℝ,
      Tendsto (fun i => survive ((superSeries T H j s t i).D r)) l (𝓝 (boundary j t)))

theorem Witness.transitions [l.IsCountablyGenerated] (w : Witness l T q j g)
    (hj : j=1 ∨ j=2) : Transitions l T j := by
  intro H s r
  constructor
  · exact fun _ c z => (w.critical (by omega) c s z).survival_window hj r
  intro A ha u t
  simpa only [neg_zero,exp_zero,mul_one] using (w.super (by omega) ha u s t).survival_window hj r

theorem explicit_transitions :
    Transitions atTop affine 1 ∧ Transitions atTop signed 2 ∧
    boundary 2 0 = 1/4 + arcsin (2/3)/(2*π) ∧ 1/4 < boundary 2 0 :=
  ⟨affine_witness.transitions (by decide),signed_witness.transitions (by decide),
    critical_quadrant⟩

end

end Bases
