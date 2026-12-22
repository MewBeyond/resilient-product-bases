import Bases.Contacts

/-!
# Uniform relative errors in all three sampling schemes

The price depends quadratically on the number of labels. The loop cutoff and
the relative bound are uniform in the deletion level.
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

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

lemma missed_test (K : Finset G) (r : Rule) (h : ℕ) :
    Test (missedBy K r h) := Test.flag _

theorem many_roots {s : Scheme} (mat : Matches G s m p)
    (pos : 0 < p) (hs : p ≤ 1/100) (hh : 1 ≤ h)
    {u : ℝ} (hu : 0 ≤ u) (t : u ≤ rt g*p) (r : Rule) :
    marg (actual G r s m h p) g ≤ 3*exp (h-u/16) := by
  have hp : Chance p := ⟨pos.le,by linarith⟩
  have c : costConst 1 = 18 := by norm_num [costConst]
  have v : 0 < exp (h-u/16) := exp_pos _
  by_cases w : s = .coin
  · rw [w]
    have a := high_observed hp (by linarith) hh (by simp) (show costConst 1*p ≤ 1/4 by
      rw [c]; linarith) (mem_singleton_self g) (t.trans (mu_rt p g)) r
    exact a.trans ((exp_le_exp.mpr (by linarith : (h:ℝ)-u/4 ≤ h-u/16)).trans (by linarith))
  obtain ⟨m₁,d⟩ := mat.resolve_left w
  have mp : (0:ℝ) < m := by rw [d]; exact mul_pos (order_pos _) pos
  have m₀ : 1 ≤ m := Nat.cast_pos.mp mp
  have e : sample G s m p (missedBy {g} r h) ≤ iid G m (missedBy {g} r h) := by
    cases s with
    | coin => contradiction
    | uniform => exact Smooth.uniform_iid (missed_anti ..) m₁
    | repeatDraw => exact le_rfl
  have y := e.trans (sparse_iid hp d (by omega) (by linarith)
    (missed_test {g} r h) (missed_anti ..))
  have p₀ : Chance (p/4) := ⟨by linarith [hp.1],by linarith⟩
  have k : u/4 ≤ mu (p/4) g := by linarith [mu_rt (p/4) g]
  have b : draw G (p/4) (missedBy {g} r h) ≤ exp (h-u/16) := by
    have a := high_observed p₀ (by linarith) hh (by simp)
      (show costConst 1*(p/4) ≤ 1/4 by rw [c];linarith) (mem_singleton_self g) k r
    rw [show u/4/4 = u/16 by ring] at a
    exact a
  have z : u ≤ (m:ℝ) := by
    rw [d]
    exact t.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hp.1)
  have r' : exp (-((m:ℝ)/8)) ≤ exp (h-u/16) :=
    exp_le_exp.mpr (by linarith only [z,hu,Nat.cast_nonneg (α := ℝ) h])
  exact y.trans (by linarith)

end

section

variable {x y z a b c : ℝ} {i j k h m n : ℕ}

def listPrice (k : ℕ) (B p x : ℝ) := (B*k)^2*(x*p)

def totalPrice (B p x : ℝ) := 4096*B^2*(x*p)

lemma price_geo (b : 0 ≤ y) (c : 0 ≤ z) (k : ℕ) (B : ℝ) :
    4096 * listPrice k B y z ≤ totalPrice B y z * 4^k := by
  have u : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h := pow_le_pow_left₀ (by positivity) u 2
  rw [← pow_mul,mul_comm k 2,pow_mul,show (2:ℝ)^2=4 by norm_num] at h
  unfold listPrice totalPrice
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 4096*B^2*(z*y) by positivity)]

lemma list_budget {B : ℝ} (hB : 4 ≤ B) (p : 0 ≤ y) (s : 0 ≤ z)
    (hn : 1 ≤ k) : costConst k*y*(z+B*z) ≤ 18*listPrice k B y z := by
  have w : 1 ≤ (k:ℝ) := by exact_mod_cast hn
  have u : costConst k ≤ 18*(k:ℝ)^2 := by unfold costConst; nlinarith
  have t : 1+B ≤ B^2 := by nlinarith
  have a := mul_le_mul u t (by linarith) (by positivity)
  unfold listPrice
  linarith [mul_le_mul_of_nonneg_right a (mul_nonneg s p)]

lemma list_shift (b₀ : 0 ≤ b)
    (x₀ : 0 ≤ x) (cap : x ≤ 1/512)
    (u : Close (18*x) b c) (v : |a-b| ≤ 144*x*b) :
    |a-c| ≤ 512*x*c := by
  have cc : 0 ≤ c := by
    by_contra! q
    exact (mul_neg_of_pos_of_neg (exp_pos _) q).not_ge (b₀.trans u.1)
  have r := exp_budget (show 0 ≤ 18*x by positivity) (by linarith)
  have d := (u.error cc).trans (mul_le_mul_of_nonneg_right r cc)
  have b2 : b ≤ 2*c := by linarith [(abs_le.mp d).2,mul_le_mul_of_nonneg_right cap cc]
  apply (abs_sub_le a b c).trans
  linarith [mul_le_mul_of_nonneg_left b2 x₀,mul_nonneg x₀ cc]

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

variable {s : Scheme}

lemma list_shift_size (hp : 0 < p) (hs : p ≤ 1/2) (hB : 4 ≤ B)
    (hn : 4 ≤ orderR G) (hx : 1 ≤ scale G p) (mat : Matches G s m p)
    (v : K.Nonempty) (u : ∀ g ∈ K, rt g*p ≤ B*scale G p)
    (b : listPrice K.card B p (scale G p) ≤ 1/512) (r : Rule) (h : ℕ) :
    |joint (actual G r s m h p) K - joint (observed G r h p) K| ≤
      144*listPrice K.card B p (scale G p) * joint (observed G r h p) K := by
  rcases mat with w|w
  · rw [w,coin_actual,sub_self,abs_zero]
    have z := scale_nn G p
    exact mul_nonneg (by unfold listPrice;positivity) (joint_chance ..).1
  have e : Room G m p B := ⟨hp,hs,hB,hn,hx,w.2⟩
  have t : listPrice K.card B p (scale G p) = m*(slopeCap K.card p B)^2 := by
    rw [listPrice,slopeCap,scale,w.2];ring
  rw [t] at b ⊢
  have a : 1 ≤ (m:ℝ) := by exact_mod_cast e.size_pos
  have c : slopeCap K.card p B ≤ 1/16 := by
    nlinarith [le_mul_of_one_le_left (sq_nonneg (slopeCap K.card p B)) a]
  exact (smooth_miss e v u r h).sample_error e.chance w.2 e.size_pos hs c
    (e.cap_lower v) (by linarith) s

theorem sample_tuple (hp : 0 < p) (hs : p ≤ 1/2) (hB : 4 ≤ B)
    (hn : 4 ≤ orderR G) (hx : 1 ≤ scale G p) (mat : Matches G s m p)
    (hh : 1 ≤ h) (u : ∀ g ∈ K, rt g*p ≤ B*scale G p)
    (b : listPrice K.card B p (scale G p) ≤ 1/512) (r : Rule) :
    |joint (actual G r s m h p) K - joint (reference G h p) K| ≤
      512*listPrice K.card B p (scale G p) * joint (reference G h p) K := by
  rcases K.eq_empty_or_nonempty with t|v
  · subst K
    have z (R : Law (Finset G)) : joint R ∅ = 1 := R.fixed fun _ => flag_yes (empty_subset _)
    simp [z,listPrice]
  have y := scale_nn G p
  have hy : 0 ≤ B := by linarith
  have w := compare_loops (K := K) ⟨hp.le,by linarith⟩ hs hh le_rfl (mul_nonneg hy y) u r
  exact list_shift (joint_chance ..).1 (by unfold listPrice; positivity) b
    (w.mono (list_budget hB hp.le y v.card_pos) (joint_chance ..).1 (joint_chance ..).1)
    (list_shift_size hp hs hB hn hx mat v u b r h)

end

section

variable {G : Type} [Group G] [Fintype G]

variable {g y : G} {p : ℝ} {h : ℕ} {K : Finset G}

variable {S : Finset G} {x : G} {r : Rule} {m : ℕ} {a B : ℝ}

variable {s : Scheme} {k : ℕ}

lemma joint_screen (hp : 0 < p) (hs : p ≤ 1/100) (hh : 1 ≤ h)
    (mat : Matches G s m p) (hg : g ∈ K) (t : a ≤ rt g*p) (v : 0 ≤ a) (r : Rule) :
    joint (actual G r s m h p) K ≤ 3*exp (h-a/16) ∧
    joint (reference G h p) K ≤ 3*exp (h-a/16) := by
  constructor
  · exact (joint_mono _ (singleton_subset_iff.mpr hg)).trans (many_roots mat hp hs hh v t r)
  have z := high_reference hp.le h hg (t.trans (mu_rt p g))
  exact z.trans ((exp_le_exp.mpr (by linarith : (h:ℝ)-a/2 ≤ h-a/16)).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num)))

theorem joint_window (hp : 0 < p) (hs : p ≤ 1/100) (hh : 1 ≤ h)
    (hn : 4 ≤ orderR G) (hx : 1 ≤ scale G p) (mat : Matches G s m p)
    (v : K.card ≤ k) (b : 4 ≤ B) (u : listPrice k B p (scale G p) ≤ 1/512)
    (r : Rule) :
    |joint (actual G r s m h p) K - joint (reference G h p) K| ≤
      512*listPrice k B p (scale G p)*joint (reference G h p) K +
      3*exp (h-B*scale G p/16) := by
  have d := scale_nn G p
  have y : 0 ≤ B := by linarith
  have a := (joint_chance (reference G h p) K).1
  by_cases L : ∀ g ∈ K, rt g*p ≤ B*scale G p
  · have j : listPrice K.card B p (scale G p) ≤ listPrice k B p (scale G p) := by
      unfold listPrice
      gcongr
    exact (sample_tuple hp (by linarith) b hn hx mat hh L (j.trans u) r).trans
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by gcongr) a) (by positivity))
  push Not at L
  obtain ⟨g,hg,w⟩ := L
  obtain ⟨l,t⟩ := joint_screen hp hs hh mat hg w.le (by positivity) r
  apply le_add_of_nonneg_of_le (by unfold listPrice; positivity)
  have q := (joint_chance (actual G r s m h p) K).1
  exact abs_le.mpr (by constructor <;> linarith)

end

end Bases
