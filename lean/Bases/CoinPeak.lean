import Bases.Dimers
import Bases.LabelledRate
import Bases.Separation

/-!
# A sharp Bernoulli example

The first binary family has many labels with no roots and a positive excess
over their Poisson avoidance probabilities. A bounded test preserves this excess.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {F : Type} [Field F] [CharP F 2] [Fintype F] {p : ℝ}

def outer (e : F) := univ.filter (fun g : PairGroup e => g.u ≠ 0)

lemma outer_charge (e : F) (a : scale (PairGroup e) p = logN (PairGroup e)) :
    ∑ g ∈ outer e, failure 1 p g = binaryLaw 0 (orderR F) 0 := by
  let q := orderR F
  have h : 0 < q := order_pos F
  have u : ((outer e).card:ℝ) = (q-1)*q := by
    rw [outer,PairGroup.second_free (e:=e) (fun u => u ≠ 0),filter_ne',card_erase_of_mem (mem_univ 0),card_univ,
      Nat.cast_mul,Nat.cast_sub (Fintype.card_pos),Nat.cast_one]
    rfl
  have v (g : PairGroup e) (hg : g ∈ outer e) :
      failure 1 p g = exp (-((1-1/q)*(2*log q))) := by
    have w := (mem_filter.mp hg).2
    simp [failure,psi_one,mu,a,PairGroup.ratios,PairGroup.root_count,w,binary_log,q]
  rw [sum_congr rfl v,sum_const,nsmul_eq_mul,u]
  change _ = binaryLaw 0 q 0
  rw [binaryLaw,mul_zero,zero_add,add_zero,neg_zero,zero_add,
    show -((1-1/q)*(2*log q)) = 2*log q/q - (log q+log q) by ring,
    exp_sub,exp_add,exp_log h]
  field_simp

lemma binary_lower (e : F) (hp : Chance p) (hs : p ≤ 1/64)
    (b : premium p (logN (PairGroup e)) ≤ 1/2)
    (a : scale (PairGroup e) p = logN (PairGroup e)) (h : 4 ≤ orderR F)
    (l : 1/2 ≤ binaryLaw 0 (orderR F) 0) (u : binaryLaw 0 (orderR F) 0 ≤ 2) (r : Rule) :
    ray/128*(logN (PairGroup e)*p) ≤
    TV (observed (PairGroup e) r 1 p) (reference (PairGroup e) 1 p) := by
  rw [← a] at b ⊢
  rw [← outer_charge e a] at l u
  refine coin_lower hp hs b r ?_ l u
  intro g hg
  have w := (mem_filter.mp hg).2
  rw [PairGroup.root_count,PairGroup.ratios,if_neg w,if_neg w]
  have d : 1/orderR F ≤ 1/4 := by gcongr
  exact ⟨rfl,by linarith⟩

end

section

def peak (k : ℕ) :=
  (binaryPlay k 0).auto .coin (binaryPlay k 0).L 1

lemma peak_scale (k : ℕ) : (peak k).x = (peak k).L :=
  pick_exact (binaryPlay k 0).G (binaryPlay k 0).L_nn

lemma peak_regime : Regime atTop peak := by
  have u := binary_size (fun _ => 0)
  have s : Setup atTop (fun k => binaryPlay k 0)
      (fun k => (binaryPlay k 0).L) (fun _ => 1) := by
    refine ⟨u,1,2,1,one_pos,by norm_num,one_pos,?_⟩
    have v : Tendsto (fun k => (binaryPlay k 0).L) atTop atTop := tendsto_log_atTop.comp u
    filter_upwards [v.eventually (eventually_ge_atTop 1)] with k hk
    norm_num
    constructor <;> linarith
  exact (s.auto .coin).1

lemma peak_bulk :
    Tendsto (fun k => binaryLaw 0 (orderR (fq 2 k)) 0) atTop (𝓝 1) := by
  simpa using binary_mean_limit (fq_grow 2)
    (tendsto_const_nhds (x := 0)) (tendsto_const_nhds (x := 0))

lemma peak_intensity :
    Tendsto (fun k => (peak k).lam) atTop (𝓝 1) := by
  have t : Null atTop (fun k => exp (-(√((peak k).L)/2))) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((to_sqrt peak_regime.log_grow).atTop_div_const (by norm_num :
      (0:ℝ) < 2)))
  apply tendsto_shift peak_bulk _ t
  filter_upwards [peak_regime.on_curve (.of_forall fun _ => rfl)] with k hk
  rw [hk.1,peak_scale]
  have b := binary_bound (0 : fq 2 k) (peak k).L_nn
    ((peak_scale k).symm.le.trans hk.2)
  change |curve (PairGroup (0:fq 2 k)) (peak k).L -
    binaryLaw ((peak k).L-(peak k).L) _ _| ≤ _ at b
  rw [sub_self,omitted,missed_zero (binary_good k)] at b
  rw [show logN (PairGroup (0:fq 2 k)) = (peak k).L by rfl] at b
  norm_num at b
  rw [abs_sub_comm]
  exact b

theorem coin_optimal :
    Regime atTop peak ∧ Tendsto (fun k => (peak k).lam) atTop (𝓝 1) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k in atTop, ∀ r : Rule,
      c*((peak k).L*(peak k).p) ≤ TV ((peak k).D r) (peak k).Q ∧
      TV ((peak k).D r) (peak k).Q ≤ C*((peak k).L*(peak k).p) := by
  have b : BoundedMean atTop peak := limited_of_nonneg peak_regime.nonneg
    (peak_intensity.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)))
  obtain ⟨C,hC,v⟩ := peak_regime.coin_rate b
  refine ⟨peak_regime,peak_intensity,ray/128,C,div_pos ray_pos (by norm_num),hC,?_⟩
  have w : Null atTop (fun k => premium (peak k).p (peak k).L) := by
    simpa only [premium,pow_one,← mul_assoc] using nconst 288 (peak_regime.small_log 1)
  filter_upwards [peak_regime.prob,peak_regime.prob_null.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/64)),
    w.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (fq_grow 2).eventually (eventually_ge_atTop 4),
    peak_bulk.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    peak_bulk.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),v] with k a s d e l u t r
  exact ⟨binary_lower (0:fq 2 k) a s d (peak_scale k) e l u r,t r⟩

end

end Bases
