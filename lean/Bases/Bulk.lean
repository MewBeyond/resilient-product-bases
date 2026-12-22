import Bases.Centers
import Bases.Normal

/-!
# The bulk tail to additive precision

The expansion uses the actual integer threshold. A moving quadratic term and
the tail prefactor together give an error tending to zero in the centering.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {H : ι → ℕ} {L X : ι → ℝ}

def residual (a L h : ℝ) := (L-h*cost a)/√h

def centering (a L h : ℝ) := a*h+(L-h*cost a-log h/2-logK a-
    (residual a L h / (a*tiltSlope a))^2/2)/tiltSlope a

def bulk (L : ℝ) (h : ℕ) (x : ℝ) := exp L * psi h x

lemma normalized_ratio (hh : Tendsto u l atTop)
    (t : Tendsto (fun i => (X i-a*u i)/√(u i)) l (𝓝 z)) :
    Tendsto (fun i => X i/u i) l (𝓝 a) := by
  have v := (scaled_small (v := fun i => X i-a*u i) hh t).add_const a
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [eventually_pos hh] with i hi
  rw [sub_div,mul_div_cancel_right₀ _ hi.ne',sub_add_cancel]

lemma normalized_dev (ha : 0 < a) (hh : Tendsto u l atTop)
    (t : Tendsto (fun i => (X i-a*u i)/√(u i)) l (𝓝 z)) :
    Tendsto (fun i => dev (u i) (X i/a)) l (𝓝 ((z/a)^2/2)) := by
  apply dev_limit hh
  apply (t.div_const a).congr'
  filter_upwards [eventually_pos hh] with i hi
  have := sqrt_pos.mpr hi
  field_simp

lemma center_shift (hh : Tendsto u l atTop)
    (h : Tendsto (fun i => residual a (L i) (u i)) l (𝓝 z)) :
    Tendsto (fun i => (centering a (L i) (u i)-a*u i)/√(u i)) l (𝓝 (z/tiltSlope a)) := by
  have b := ((h.div_const (a*tiltSlope a)).pow 2).div_const 2
  have t := ((h.sub ((log_root_null hh).div_const 2)).sub
    ((tendsto_const_nhds (x := logK a)).div_atTop (to_sqrt hh))).sub (b.div_atTop (to_sqrt hh))
  simp only [zero_div,sub_zero] at t
  refine (t.div_const (tiltSlope a)).congr fun i => ?_
  simp only [centering,residual,div_eq_mul_inv]
  ring

lemma offset_shift (hh : Tendsto u l atTop) (h : Tendsto (fun i => (X i-a*u i)/√(u i)) l (𝓝 z))
    (v : Tendsto (fun i => w i-X i) l (𝓝 y)) :
    Tendsto (fun i => (w i-a*u i)/√(u i)) l (𝓝 z) := by
  have e := h.add (v.div_atTop (to_sqrt hh))
  rw [add_zero] at e
  exact e.congr fun _ => by rw [← add_div]; ring

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {H : ι → ℕ} {L X : ι → ℝ}

lemma bulk_split (hh : 0 < h) (hx : 0 < x) (ha : 1 < a) (L : ℝ) :
    log (bulk L h x) =
      logError h x+logK a + ((residual a L h/(a*tiltSlope a))^2/2-dev h (x/a))
        - tiltSlope a*(x-centering a L h) := by
  have j : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  rw [bulk,log_mul (exp_pos _).ne' (psi_pos hx.le hh).ne',log_exp,logError,
    cost_split (zero_lt_one.trans ha) hx j,centering,mul_sub (tiltSlope a) x (_+_),
    mul_add (tiltSlope a),mul_div_cancel₀ _ (tiltSlope_pos ha).ne']
  ring

lemma bulk_critical (ha : 1 < a) (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (h : Tendsto (fun i => residual a (L i) (H i)) l (𝓝 z))
    (v : Tendsto (fun i => X i-centering a (L i) (H i)) l (𝓝 y)) :
    Tendsto (fun i => bulk (L i) (H i) (X i)) l (𝓝 (exp (-(tiltSlope a*y)))) := by
  have m := offset_shift hh (center_shift hh h) v
  have r := normalized_ratio hh m
  have c := zero_lt_one.trans ha
  have k := precise_tail ha hh r
  have d := normalized_dev c hh m
  have u := ((k.add_const (logK a)).add
    ((((h.div_const (a*tiltSlope a)).pow 2).div_const 2).sub d)).sub (v.const_mul (tiltSlope a))
  rw [div_div z,mul_comm (tiltSlope a) a,sub_self,neg_add_cancel,zero_add,zero_sub] at u
  refine u.rexp.congr' ?_
  filter_upwards [eventually_pos hh,eventually_pos (ratio_grows hh r c)] with i hi he
  rw [← bulk_split (Nat.cast_pos.mp hi) he ha]
  exact exp_log (mul_pos (exp_pos _) (psi_pos he.le (Nat.cast_pos.mp hi)))

lemma bulk_super (ha : 1 < a) (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (h : Tendsto (fun i => L i / H i) l (𝓝 z)) (hz : z < cost a)
    (v : Tendsto (fun i => X i / H i) l (𝓝 a)) :
    Null l (fun i => bulk (L i) (H i) (X i)) := by
  have c := zero_lt_one.trans ha
  have t := precise_tail ha hh v
  have b := log_power_div hh 1
  simp only [pow_one] at b
  have e := (v.sub_const 1).sub (v.log c.ne')
  have j := ((e.sub h).sub (t.div_atTop hh)).add (b.div_const 2)
  rw [sub_zero,zero_div,add_zero] at j
  have g := hh.atTop_mul_pos (sub_pos.mpr hz) j
  refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp g)).congr' ?_
  filter_upwards [eventually_pos hh,eventually_pos (ratio_grows hh v c)] with i hi he
  symm
  rw [← exp_log (show 0 < bulk (L i) (H i) (X i) from
    mul_pos (exp_pos _) (psi_pos he.le (Nat.cast_pos.mp hi)))]
  congr 1
  dsimp only [Function.comp_def]
  rw [bulk,log_mul (exp_pos _).ne' (psi_pos he.le (Nat.cast_pos.mp hi)).ne',log_exp,
    logError,dev]
  field_simp;ring

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

lemma psi_strict (h : ℕ) (hp : 0 < h) : StrictAntiOn (psi h) (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (psi_continuous h).continuousOn
  rw [interior_Ici]
  intro t ht
  rw [(psi_diff t h).deriv,prior,if_neg hp.ne']
  exact neg_neg_of_pos (mass_pos ht _)

def bulkRoot (L : ℝ) (h : ℕ) :=
  if a : ∃ y, 0 ≤ y ∧ bulk L h y = 1 then a.choose else 0

lemma bulk_root_exists (hx : 0 ≤ x) (hh : 0 < h) :
    0 ≤ bulkRoot x h ∧ bulk x h (bulkRoot x h) = 1 := by
  have e : ∃ y, 0 ≤ y ∧ bulk x h y = 1 := by
    have u : Continuous (bulk x h) := continuous_const.mul (psi_continuous h)
    have t : 1 ≤ bulk x h 0 := by
      have a := psi_ge (le_refl (0:ℝ)) hh
      rw [neg_zero,exp_zero] at a
      exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hx) a
    have p : 0 ≤ 2*(x+h) := by positivity
    have v : bulk x h (2*(x+h)) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left (tail_tilt p h) (exp_pos x).le).trans
      rw [← exp_add,exp_le_one_iff]
      linarith
    obtain ⟨y,hy,_,hq⟩ := make_crossing u p t v
    exact ⟨y,hy,hq⟩
  rw [bulkRoot,dif_pos e]
  exact e.choose_spec

lemma bulk_strict (x : ℝ) (hh : 0 < h) : StrictAntiOn (bulk x h) (Set.Ici 0) :=
  fun _ hy _ hz he => mul_lt_mul_of_pos_left (psi_strict h hh hy hz he) (exp_pos x)

theorem bulk_unique (hx : 0 ≤ x) (hh : 0 < h) (hy : 0 ≤ y) (ht : bulk x h y = 1) :
    y = bulkRoot x h := by
  obtain ⟨a,b⟩ := bulk_root_exists hx hh
  exact (bulk_strict x hh).injOn hy a (ht.trans b.symm)

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

variable {ι : Type*} {l : Filter ι} {u v w : ι → ℝ} {r : ι → ℕ}

variable {H : ι → ℕ} {L X : ι → ℝ}

theorem bulk_precision (ha : 1 < a) (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (hl : ∀ᶠ i in l, 0 ≤ L i)
    (h : Tendsto (fun i => residual a (L i) (H i)) l (𝓝 z)) :
    Null l (fun i => bulkRoot (L i) (H i)-centering a (L i) (H i)) := by
  rw [Null,Metric.tendsto_nhds]
  intro ε he
  let m := fun i => centering a (L i) (H i)
  have left := bulk_critical (X := fun i => m i-ε) ha hh h
    (show Tendsto _ _ (𝓝 (-ε)) from tendsto_const_nhds.congr fun _ => by dsimp [m];ring)
  have right := bulk_critical (X := fun i => m i+ε) ha hh h
    (show Tendsto _ _ (𝓝 ε) from tendsto_const_nhds.congr fun _ => by dsimp [m];ring)
  have g : Tendsto m l atTop := ratio_grows hh (normalized_ratio hh (center_shift hh h))
    (zero_lt_one.trans ha)
  have t := tiltSlope_pos ha
  filter_upwards [left.eventually (lt_mem_nhds (one_lt_exp_iff.mpr (by nlinarith))),
    right.eventually (gt_mem_nhds (exp_lt_one_iff.mpr (by nlinarith))),
    g.eventually (eventually_ge_atTop ε),hl,eventually_pos hh] with i h1 h2 hi he' h3
  obtain ⟨u,v⟩ := bulk_root_exists he' (Nat.cast_pos.mp h3)
  have r := bulk_strict (L i) (Nat.cast_pos.mp h3)
  rw [dist_eq,sub_zero,abs_sub_lt_iff]
  have lo : m i-ε < bulkRoot (L i) (H i) :=
    (r.lt_iff_gt u (sub_nonneg.mpr hi)).mp (by rw [v]; exact h1)
  have up : bulkRoot (L i) (H i) < m i+ε :=
    (r.lt_iff_gt (show 0 ≤ m i+ε by linarith) u).mp (by rw [v]; exact h2)
  change _-m i < ε ∧ m i-_ < ε
  constructor <;> linarith

lemma bulk_window (ha : 1 < a) (hh : Tendsto (fun i => (H i:ℝ)) l atTop)
    (hl : ∀ᶠ i in l, 0 ≤ L i)
    (h : Tendsto (fun i => residual a (L i) (H i)) l (𝓝 z))
    (v : Tendsto (fun i => X i-bulkRoot (L i) (H i)) l (𝓝 (y/tiltSlope a))) :
    Tendsto (fun i => bulk (L i) (H i) (X i)) l (𝓝 (exp (-y))) ∧
    Tendsto (fun i => (X i-a*H i)/√(H i:ℝ)) l (𝓝 (z/tiltSlope a)) := by
  have b := bulk_precision ha hh hl h
  have e := v.add b
  simp only [sub_add_sub_cancel,add_zero] at e
  have t := bulk_critical ha hh h e
  rw [mul_div_cancel₀ _ (tiltSlope_pos ha).ne'] at t
  exact ⟨t,offset_shift hh (center_shift hh h) e⟩

end

end Bases
