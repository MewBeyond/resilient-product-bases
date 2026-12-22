import Bases.WordCost

/-!
# Binary Heisenberg groups and forbidden neighborhoods

In the binary central extension a nonzero linear form has balanced fibres.
It yields both the centralizer count and a two-coloring for every ordinary target.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

namespace Draws

variable {g x y : G} {j m : ℕ} {p : ℝ}

omit [Fintype G] in
lemma forbid_pair (g x : G) :
    forbid g x = {x⁻¹*g,g*x⁻¹} := by
  ext y
  rw [forbid_iff,mem_insert,mem_singleton,eq_inv_mul_iff_mul_eq,eq_mul_inv_iff_mul_eq]

lemma local_value (g x : G) :
    localP g x = (2 - flag (g*x = x*g))*unitP G := by
  have a : x⁻¹*g = g*x⁻¹ ↔ g*x=x*g := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]
  rw [localP,portion_formula,forbid_pair,div_eq_mul_inv,unitP]
  by_cases b : g*x=x*g
  · norm_num [a.mpr b,flag,b]
  simp [card_pair (mt a.mp b),flag,b]

lemma local_second (g x : G) :
    localP g x^2 = (4 - 3*flag (g*x = x*g))*unitP G^2 := by
  rw [local_value,mul_pow]
  by_cases h : g*x=x*g <;> norm_num [flag,h]

lemma central_coin (e : cent g = orderR G/2) :
    fair G (fun x => flag (g*x=x*g)) = 1/2 := by
  have h : (∑ x, flag (g*x=x*g)) = cent g := by
    rw [flag_sum, cent,central]
  rw [fair_avg,h,e]
  have n := order_pos G
  field_simp

lemma half_graph (e : cent g = orderR G/2)
    (a : ∀ x : G, x*x ≠ g)
    (b : ∀ x : G, ∀ u ∈ forbid g x, ∀ v ∈ forbid g x, u ∉ forbid g v) : SplitGraph g := by
  refine ⟨a,b,?_,?_,?_⟩
  · intro x
    rw [local_value]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (flag_nn _)) (tiny_pos _).le
  · rw [show localP g = fun x => (2 - flag (g*x = x*g))*unitP G from funext (local_value g)]
    rw [times,Law.sub,Law.const,central_coin e]; ring
  simp only [local_second]
  rw [times,Law.sub,Law.const,Law.mul,central_coin e]
  ring

end Draws

end

section

abbrev BitSpace (k : ℕ) := Fin k → ZMod 2

structure Heis (k : ℕ) where
  u : BitSpace k
  v : BitSpace k
  c : ZMod 2

namespace Heis

variable {k : ℕ}

def coords (k : ℕ) : (BitSpace k × BitSpace k × ZMod 2) ≃ Heis k where
  toFun x := ⟨x.1,x.2.1,x.2.2⟩
  invFun x := (x.u,x.v,x.c)
  left_inv _ := rfl
  right_inv _ := rfl

instance finite : Fintype (Heis k) := Fintype.ofEquiv _ (coords k)
instance : One (Heis k) := ⟨⟨0,0,0⟩⟩
instance : Mul (Heis k) :=
  ⟨fun g h => ⟨g.u+h.u,g.v+h.v,g.c+h.c+g.u ⬝ᵥ h.v⟩⟩
instance : Inv (Heis k) := ⟨fun g => ⟨g.u,g.v,g.c+g.u ⬝ᵥ g.v⟩⟩

lemma mul_law (g h : Heis k) :
    g*h = ⟨g.u+h.u,g.v+h.v,g.c+h.c+g.u ⬝ᵥ h.v⟩ := rfl
lemma unit_law : (1 : Heis k) = ⟨0,0,0⟩ := rfl
lemma inv_law (g : Heis k) : g⁻¹ = ⟨g.u,g.v,g.c+g.u ⬝ᵥ g.v⟩ := rfl

lemma twice (x : BitSpace k) : x+x = 0 := funext fun i => CharTwo.add_self_eq_zero (x i)

instance group : Group (Heis k) where
  mul_assoc g h t := by
    simp only [mul_law,mk.injEq,add_assoc,add_dotProduct,dotProduct_add,true_and]
    abel
  one_mul g := by simp [mul_law,unit_law]
  mul_one g := by simp [mul_law,unit_law]
  inv_mul_cancel g := by
    simp only [mul_law,unit_law,inv_law,mk.injEq,twice,true_and]
    rw [add_right_comm g.c,CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]

lemma order (k : ℕ) : orderR (Heis k) = 2 * 4^k := by
  rw [orderR,←Fintype.card_congr (coords k)]
  simp only [BitSpace,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  ring

end Heis

end

section

namespace Heis

variable {k : ℕ} {g x y : Heis k}

def paired (g x : Heis k) := g.u ⬝ᵥ x.v + x.u ⬝ᵥ g.v

lemma toggle (g x y : Heis k) : paired g (x*y) = paired g x + paired g y := by
  simp only [mul_law,paired,add_dotProduct,dotProduct_add]
  abel

lemma comm (g x : Heis k) : g*x = x*g ↔ paired g x = 0 := by
  simp only [mul_law,mk.injEq,add_comm x.u g.u,add_comm x.v g.v,
    add_comm x.c g.c,eq_self,true_and,add_right_inj,paired]
  constructor
  · intro h; rw [h,CharTwo.add_self_eq_zero]
  intro h
  apply add_right_cancel (b := x.u ⬝ᵥ g.v)
  rw [h,CharTwo.add_self_eq_zero]

lemma bit (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have z := ZMod.val_lt x
  by_cases h : x.val=0
  · exact Or.inl ((ZMod.val_injective 2) h)
  right
  apply ZMod.val_injective 2
  rw [ZMod.val_one]
  omega

lemma coordinate {v : BitSpace k} (h : v ≠ 0) : ∃ i, v i = 1 := by
  by_contra! t
  exact h (funext fun i => (bit (v i)).resolve_right (t i))

def active (k : ℕ) : Finset (Heis k) := univ.filter fun x => x.u ≠ 0 ∨ x.v ≠ 0

lemma partner (v : g ∈ active k) : ∃ y, paired g y = 1 := by
  rcases (mem_filter.mp v).2 with u|u
  · obtain ⟨i,b⟩ := coordinate u
    exact ⟨⟨0,Pi.single i 1,0⟩,by simp [paired,dotProduct_single,b]⟩
  obtain ⟨i,b⟩ := coordinate u
  exact ⟨⟨Pi.single i 1,0,0⟩,by simp [paired,single_dotProduct,b]⟩

end Heis

end

section

namespace Heis

variable {k : ℕ} {g x y : Heis k}

lemma half (h : g ∈ active k) : cent g = orderR (Heis k)/2 := by
  obtain ⟨y,a⟩ := partner h
  let f (x : Heis k) := flag (g*x=x*g)
  have t (x : Heis k) : f (y*x)+f x=1 := by
    simp only [f,comm,toggle,a]
    rcases bit (paired g x) with e|e <;> simp [flag,e,CharTwo.add_self_eq_zero]
  have l : (∑ x, f (y*x)) = ∑ x,f x := Equiv.sum_comp (Equiv.mulLeft y) f
  have b : (∑ x, (f (y*x)+f x)) = orderR (Heis k) := by
    simp [t,orderR]
  rw [sum_add_distrib,l] at b
  have c : (∑ x, f x) = cent g := by
    unfold f
    rw [flag_sum,cent,central]
  rw [c] at b
  linarith

lemma symmetry (g x : Heis k) : paired g x = paired x g := add_comm ..

lemma bipartite {z : Heis k} (a : paired y g = 1) (h : x ∈ forbid g z) :
    paired y x + paired y z = 1 := by
  rcases forbid_iff.mp h with h|h
  · rw [add_comm,←toggle,h,a]
  rw [←toggle,h,a]

lemma graph (h : g ∈ active k) : Draws.SplitGraph g := by
  obtain ⟨y,a⟩ := partner h
  rw [symmetry] at a
  refine Draws.half_graph (half h) ?_ ?_
  · intro x u
    rw [←u,toggle,CharTwo.add_self_eq_zero] at a
    exact zero_ne_one a
  intro x u hu v hv w
  have t := bipartite a hu
  have z := bipartite a hv
  have r := bipartite a w
  have l : paired y u = paired y v := add_right_cancel (t.trans z.symm)
  rw [l,CharTwo.add_self_eq_zero] at r
  exact zero_ne_one r

end Heis

end

end Bases
