import Mathlib.Analysis.Convex.Deriv
import Bases.Differences
import Bases.Reference

/-!
# Convexity in the common Poisson parameter

Differentiate with fixed marginal means. The second derivative is a weighted
sum of squares. Interpolate to a fixed sharing fraction before summing a row.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

def sharedTail (h : ℕ) (m n u : ℝ) := ∑ i ∈ range h,
  mass u i * (psi (h-i) (m-u) * psi (h-i) (n-u))

lemma sharedTail_zero (h : ℕ) (m n : ℝ) :
    sharedTail h m n 0 = psi h m * psi h n := by
  cases h with
  | zero => simp [sharedTail]
  | succ h =>
    rw [sharedTail,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp
    · intro i _ ne
      simp [mass_base,ne]

omit [Group G] [Fintype G] in
lemma pairLaw_eval {m n u : ℝ} (hu : 0 ≤ u) (hm : u ≤ m) (hn : u ≤ n)
    (t : g ≠ y) (h : ℕ) :
    pairLaw h g y m n u (Switch.short {g,y} h) = sharedTail h m n u := by
  have e (i j k : ℕ) :
      Switch.short {g,y} h (mask {g,y} i + (mask {g} j + mask {y} k)) =
      flag (j < h-i)*flag (k < h-i) := by
    rw [← flag_and]
    unfold Switch.short
    apply congrArg flag
    simp [mask,t,t.symm]
    omega
  simp only [pairLaw,mark,Law.conv,Law.map_apply]
  simp_rw [e]
  have t' (i : ℕ) :
      pois h (m-u) (fun j => pois h (n-u) (fun k => flag (j < h-i)*flag (k < h-i))) =
        psi (h-i) (m-u) * psi (h-i) (n-u) := by
    simp_rw [Law.mul,Law.mulR,pois_low (sub_nonneg.mpr hn) (Nat.sub_le h i),
      pois_low (sub_nonneg.mpr hm) (Nat.sub_le h i)]
  simp_rw [t']
  exact pois_short hu le_rfl (fun i hi => by simp [Nat.sub_eq_zero_of_le hi])

lemma reference_pair (hp : 0 ≤ p) (t : g ≠ y) (h : ℕ) :
    joint (reference G h p) {g,y} = sharedTail h (mu p g) (mu p y) (overlap p g y) := by
  rw [reference,joint_map,coupled_pair hp _ _ _ _ (Stable.short _ _)]
  exact pairLaw_eval (overlap_nn hp _ _) (overlap_le hp _ _)
    (by rw [overlap_symm]; exact overlap_le hp _ _) t h

lemma independent_pair (hp : 0 ≤ p) (a : y ∉ orbit g) (h : ℕ) :
    cov (reference G h p) g y = 0 := by
  have t : g ≠ y := by rintro rfl; exact a (self_orbit g)
  rw [cov,reference_pair hp t,overlap_zero _ a,sharedTail_zero,
    reference_marg hp,reference_marg hp]
  exact sub_self _

lemma coupled_peers (hp : 0 ≤ p) (a : y ∈ peers g) (h : ℕ) :
    cov (reference G h p) g y =
       sharedTail h (mu p g) (mu p g) (common p g) - (failure h p g)^2 := by
  rw [cov,reference_pair hp (mem_peers.mp a).1.symm,overlap,shared_sum a,
    reference_marg hp,reference_marg hp,failure,failure,
    mu_orbit (mem_peers.mp a).2,sq (psi _ _)]
  rfl

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma energy_convex {f : Sequence} (e : Flow h f) (m : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (energy h m f) := by
  have u : deriv (energy h m f) = energy h m (delta f) :=
    funext fun x => (energy_diff e m x).deriv
  apply convexOn_of_deriv2_nonneg (convex_Ici _)
  · exact fun x _ => (energy_diff e m x).continuousAt.continuousWithinAt
  · exact fun x _ => (energy_diff e m x).differentiableAt.differentiableWithinAt
  · rw [u]
    exact fun x _ => (energy_diff e.delta m x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (energy h m f)) x
    rw [u,(energy_diff e.delta m x).deriv]
    exact sum_nonneg fun i _ => mul_nonneg (mass_nn (interior_subset hx) i) (sq_nonneg _)

lemma shared_convex (h : ℕ) (m : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (sharedTail h m m) := by
  convert energy_convex (cutoff_flow h) m using 1
  ext
  simp only [sharedTail,energy,cutoff,sq]

lemma convex_origin {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (a : 0 ≤ x) (b : x ≤ y) : y * (f x - f 0) ≤ x * (f y - f 0) := by
  rcases (a.trans b).eq_or_lt with e|t
  · rw [show x = 0 by linarith,← e]
  have k : x/y ≤ 1 := (div_le_one t).mpr b
  have h := hf.2 (x := 0) (y := y) (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
    (show y ∈ Set.Ici 0 from t.le) (sub_nonneg.mpr k) (div_nonneg a t.le)
    (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ t.ne'] at h
  field_simp at h
  linarith

lemma covariance_chord (h : ℕ) (m : ℝ) (a : 0 ≤ x) (b : x ≤ y) :
    y * (sharedTail h m m x - psi h m^2) ≤ x * sharedTail h m m y := by
  have k := convex_origin (shared_convex h m) a b
  rw [sharedTail_zero,← sq] at k
  exact k.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) a)

lemma shared_marginal (h : ℕ) {m u : ℝ} (hu : 0 ≤ u) (hm : u ≤ m) :
    sharedTail h m m u ≤ psi h m := by
  have t := psi_add hu (sub_nonneg.mpr hm) h
  rw [add_sub_cancel] at t
  unfold sharedTail
  rw [t]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (psi_nn (sub_nonneg.mpr hm) _) (psi_le (sub_nonneg.mpr hm) _))
    (mass_nn hu _)

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma marked_psi (a : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ i ∈ range a, marked a x (fun k => psi k y) i) = psi a (x+y) :=
  (psi_add hx hy a).symm

lemma shared_variance {r : ℝ} (hr : Chance r) {a : ℕ} (ha : (a:ℝ) ≤ x) :
    (∑ i ∈ range (a+1), marked (a+1) (r*x) (fun k => psi k (x-r*x)) i *
      ((i:ℝ)-r*a)^2) ≤ r*x * psi (a+1) x := by
  have hx := (Nat.cast_nonneg (α := ℝ) a).trans ha
  have hu := mul_nonneg hr.1 hx
  have hv := sub_nonneg.mpr (mul_le_of_le_one_left hx hr.2)
  rw [lower_square,Nat.add_sub_cancel,show a+1-2=a-1 by omega,
    marked_psi _ hu hv,marked_psi _ hu hv,marked_psi _ hu hv,add_sub_cancel]
  have e := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (conditional_cancel hx ha)
  have t := mul_le_mul_of_nonneg_left (psi_mono hx (Nat.le_succ a)) hu
  linarith

lemma shared_decay {r : ℝ} (hr : Chance r) {a : ℕ} (ha : (a:ℝ) ≤ x) :
    ((1-r)*(x-a))^2*sharedTail (a+1) x x (r*x) ≤ x * psi (a+1) x := by
  let v := x-r*x
  let b := (1-r)*(x-a)
  have hx := (Nat.cast_nonneg (α := ℝ) a).trans ha
  have hu := mul_nonneg hr.1 hx
  have hv : 0 ≤ v := sub_nonneg.mpr (mul_le_of_le_one_left hx hr.2)
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ha)
  have e (i : ℕ) : b^2*psi (a+1-i) v ≤ ((i:ℝ)-r*a)^2+v := by
    have ht : (v - (v + r*a - i))^2 = ((i:ℝ)-r*a)^2 := by ring
    rw [← ht]
    apply threshold_square hv _ hb
    intro j hj
    have e : ((i:ℝ)+j) ≤ a := by exact_mod_cast (show i+j ≤ a by omega)
    dsimp [b,v]
    linarith
  let w := marked (a+1) (r*x) (fun k => psi k v)
  calc
    _ ≤ ∑ i ∈ range (a+1), w i * (((i:ℝ)-r*a)^2+v) := by
      rw [sharedTail,mul_sum]
      refine sum_le_sum fun i _ => ?_
      have t := mul_le_mul_of_nonneg_left (e i) (show 0 ≤ w i from
        mul_nonneg (mass_nn hu _) (psi_nn hv _))
      convert t using 1
      unfold w marked v b
      ring
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      have h1 : (∑ i ∈ range (a+1), w i) = psi (a+1) x := by
        rw [show ∑ i ∈ range (a+1), w i = _ from marked_psi (a+1) hu hv]
        rw [show r*x+v=x by unfold v; ring]
      rw [h1]
      refine (add_le_add_right (shared_variance hr ha) _).trans ?_
      unfold v
      exact le_of_eq (by ring)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

lemma reference_total (hp : 0 ≤ p) (G : Type) [Group G] [Fintype G] (h : ℕ) :
    total (reference G h p) = intensity G h p :=
  sum_congr rfl fun _ _ => reference_marg hp _ _

lemma row_peer_sum (hp : 0 ≤ p) (h : ℕ) (g : G) :
    row (reference G h p) g = ∑ y ∈ peers g, cov (reference G h p) g y := by
  symm
  apply sum_subset (fun _ h => mem_off.mpr (mem_peers.mp h).1)
  intro y hy ht
  exact independent_pair hp (fun t => ht (mem_peers.mpr ⟨mem_off.mp hy,t⟩)) h

lemma row_central (hp : 0 ≤ p) (h : ℕ) (e : cl g = 1) : row (reference G h p) g = 0 := by
  have a : (peers g).card = 0 := by
    have u : ((peers g).card : ℝ) = 0 := (peers_card _).trans (sub_eq_zero.mpr e)
    exact_mod_cast u
  rw [row_peer_sum hp,card_eq_zero.mp a,sum_empty]

lemma row_chord (hp : Chance p) (h : ℕ) (g : G) :
    row (reference G h p) g ≤
    4/3 * sharedTail h (mu p g) (mu p g) (3/4*mu p g) := by
  let m := mu p g
  let u := common p g
  let D := sharedTail h m m (3/4*m)
  let C := sharedTail h m m u - psi h m^2
  have hm : 0 ≤ m := mu_nn hp.1 _
  have hd : 0 ≤ D := sum_nonneg fun _ _ => mul_nonneg (mass_nn (by positivity) _)
    (mul_self_nonneg _)
  change _ ≤ 4/3 * D
  rw [row_peer_sum hp.1]
  by_cases ne : (peers g).Nonempty
  · obtain ⟨y,hy⟩ := ne
    have t : u ≤ 3/4*m := le_trans (common_ratio hp hy)
      (mul_le_mul_of_nonneg_right (by norm_num) hm)
    have v : 3/4*m*C ≤ u*D := covariance_chord h m (common_nn p g) t
    have e : ∑ y ∈ peers g, cov (reference G h p) g y = (cl g-1)*C := by
      rw [sum_congr rfl (g := fun _ => C) (fun _ hy => coupled_peers hp.1 hy h),
        sum_const,nsmul_eq_mul,peers_card]
      rfl
    rw [e]
    rcases hm.eq_or_lt with eq|pos
    · have hu : u = 0 := (show 0 ≤ u from common_nn p g).antisymm' (by linarith)
      have : C = 0 := by unfold C; rw [hu,sharedTail_zero,sq,sub_self]
      rw [this,mul_zero]
      positivity
    · apply le_of_mul_le_mul_left _ pos
      have b : (cl g-1)*u ≤ m := common_row hp.1 _
      linarith [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (cl_one g)),
        mul_le_mul_of_nonneg_right b hd]
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    positivity

lemma row_bound (hp : Chance p) (h : ℕ) (g : G) :
    row (reference G h p) g ≤ 4/3 * failure h p g := by
  have hm := mu_nn hp.1 g
  exact (row_chord hp _ _).trans (mul_le_mul_of_nonneg_left
    (shared_marginal _ (by positivity) (by linarith)) (by norm_num))

lemma row_decay (hp : Chance p) {a : ℕ} (ha : (a:ℝ) ≤ mu p g) :
    (mu p g-a)^2 * row (reference G (a+1) p) g ≤ 22 * mu p g * failure (a+1) p g := by
  have t := mul_le_mul_of_nonneg_left (row_chord hp (a+1) g) (sq_nonneg (mu p g-a))
  unfold failure
  linarith [shared_decay (r := 3/4) (by constructor <;> norm_num) ha,
    mul_nonneg (mu_nn hp.1 g) (psi_nn (mu_nn hp.1 g) (a+1))]

end

end Bases
