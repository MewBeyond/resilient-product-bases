import Bases.ClassCount
import Bases.Polarization

/-!
# Characterization of Poisson count approximation

A heavy class has bounded size. Pass its count and the complementary count
to limits and use the finite-factor result for the fitted Poisson distribution.
-/

noncomputable section

open Finset Filter Real
open scoped Topology BigOperators Classical

namespace Bases

set_option autoImplicit false
set_option maxHeartbeats 650000

section

variable {ι : Type} {P Q : Law (Finset ι)} {i j : ι} {f : Finset ι → ℝ}

variable {x y : ℝ}

lemma count_probe (P Q : Law (Finset ι)) (hx : 0 ≤ x) {g : ℕ → ℝ} (a : Test g) :
    |P (fun S => g S.card) - expectation x g| ≤ TV P Q + countTV Q x := by
  have t := le_variation (u := fun v => Q (fun S => v S.card)) (v := expectation x)
    (fun _ f => ((f.comp card).eval Q).dist (expectation_chance hx f)) a
  exact (abs_sub_le _ (Q fun S => g S.card) _).trans (add_le_add ((a.comp card).bound P Q) t)

lemma count_probe_at (P Q : Law (Finset ι)) (hx : 0 ≤ x) (k : ℕ) :
    |numberAt P k - mass x k| ≤ TV P Q + countTV Q x := by
  have h := count_probe P Q hx (Test.flag (fun i => i = k))
  unfold expectation at h
  rw [tsum_eq_single k (fun i hi => by simp [hi])] at h
  simpa only [numberAt,flag,if_true,mul_one] using h

def lap (n : ℕ) := exp (-n)

lemma lap_test : Test lap := fun i =>
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by simp)⟩

lemma lap_poisson (x : ℝ) : expectation x lap = exp ((exp (-1)-1)*x) := by
  have e := (mass_sum (x*exp (-1))).mul_left (exp ((exp (-1)-1)*x))
  rw [mul_one] at e
  refine (e.congr_fun ?_).tsum_eq
  intro n
  rw [mass,mass,lap,mul_pow,← exp_nat_mul,
    ← mul_div_assoc,← mul_assoc,← exp_add,show (exp (-1)-1)*x + -(x*exp (-1)) = -x by ring]
  rw [show (n:ℝ)* -1 = -n by ring]
  ring

lemma lap_lower [Fintype ι] {M : ℝ} (a : total P ≤ M) :
    exp (-M) ≤ P (fun S => lap S.card) := by
  rw [total_card] at a
  calc
    _ ≤ exp (-M) * ((M-P (fun S => (S.card:ℝ))) + 1) :=
      le_mul_of_one_le_right (exp_pos _).le (by linarith)
    _ = P (fun S => exp (-M) * ((M-S.card)+1)) := by
      rw [Law.mul,Law.add,Law.sub,Law.const,Law.const]
    _ ≤ _ := by
      apply Law.mono
      intro S
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp (M-S.card)) (exp_pos _).le).trans_eq ?_
      rw [← exp_add,sub_eq_add_neg,neg_add_cancel_left,lap]

lemma mean_bound [Fintype ι] {M : ℝ} (a : total P ≤ M) (hx : 0 ≤ x)
    (u : TV P Q + countTV Q x < exp (-M)/2) :
    x ≤ -log (exp (-M)/2)/(1-exp (-1)) := by
  have h := (abs_le.mp (count_probe P Q hx lap_test)).2
  rw [lap_poisson] at h
  have w : exp (-M)/2 ≤ exp ((exp (-1)-1)*x) := by linarith [lap_lower a]
  apply (le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))).mpr
  linarith [(log_le_iff_le_exp (by positivity)).mpr w]

end

section

variable {ι : Type*} {l : Filter ι} {u : ι → ℝ} {x y : ℝ}

namespace Factor

lemma extract (v : Ultrafilter ι) (h : ∀ᶠ i in (v : Filter ι), u i ∈ Set.Icc x y) :
    ∃ a ∈ Set.Icc x y, Tendsto u (v : Filter ι) (𝓝 a) := by
  have q := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := x) (b := y)) (v.map u)
  rw [Ultrafilter.coe_map,le_principal_iff] at q
  exact q h

variable {p q : ι → ℕ → ℝ} {a b : ℕ → ℝ}

lemma extract_coefficients (v : Ultrafilter ι) (h : ∀ i n, Chance (p i n)) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧
      ∀ n, Tendsto (fun i => p i n) (v : Filter ι) (𝓝 (a n)) := by
  have t (n : ℕ) := extract v (u := fun i => p i n)
    (.of_forall (fun i => (h i n : p i n ∈ Set.Icc 0 1)))
  choose a ha f using t
  exact ⟨a,fun n => (ha n).1,f⟩

lemma factor_pass [l.NeBot] (ha : ∀ n, Tendsto (fun i => p i n) l (𝓝 (a n)))
    (hb : ∀ n, Tendsto (fun i => q i n) l (𝓝 (b n)))
    (hu : Tendsto u l (𝓝 x)) (n : ℕ)
    (e : Null l (fun i => fold (p i) (q i) n - mass (u i) n)) :
    fold a b n = mass x n := by
  have f : Tendsto (fun i => fold (p i) (q i) n) l (𝓝 (fold a b n)) :=
    tendsto_finset_sum _ fun k _ => (ha k).mul (hb (n-k))
  have g : Tendsto (fun i => mass (u i) n) l (𝓝 (mass x n)) :=
    (hu.neg.rexp.mul (hu.pow _)).div_const _
  exact sub_eq_zero.mp (tendsto_nhds_unique (f.sub g) e)

end Factor

end

section

namespace Factor

theorem obstruction {ι : Type*} {l : Filter ι} [l.NeBot] {δ M : ℝ} {d : ℕ}
    {u : ι → ℝ} {p q : ι → ℕ → ℝ}
    (hd : 0 < δ) (h : ∀ᶠ i in l, u i ∈ Set.Icc 0 M)
    (a : ∀ i n, Chance (p i n)) (b : ∀ i n, Chance (q i n))
    (r : ∀ᶠ i in l, p i 0 ≤ 1-δ)
    (t : ∀ᶠ i in l, ∀ n ≥ d+1, p i n = 0)
    (s : ∀ᶠ i in l, ∑ n ∈ range (d+1), p i n = 1)
    (e : ∀ n, Null l (fun i => fold (p i) (q i) n - mass (u i) n)) :
    False := by
  let v := Ultrafilter.of l
  have hv : (v : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨x,_,hu⟩ := extract v (h.filter_mono hv)
  obtain ⟨P,hP,f⟩ := extract_coefficients v a
  obtain ⟨Q,hQ,g⟩ := extract_coefficients v b
  have u (n : ℕ) := factor_pass f g hu n ((e n).mono_left hv)
  have w (n : ℕ) (hn : d+1 ≤ n) : P n = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (f n) tendsto_const_nhds
      ((t.filter_mono hv).mono fun _ y => y n hn)
  have y : ∑ n ∈ range (d+1), P n = 1 :=
    tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finset_sum _ (fun n _ => f n)) tendsto_const_nhds (s.filter_mono hv)
  have g₀ := le_of_tendsto (f 0) (r.filter_mono hv)
  linarith [no_finite_factor hP hQ u w y]

end Factor

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

lemma heavy_count_impossible [l.NeBot] (a : BoundedMean l T) (r : Rule)
    {u : ι → ℝ} (hn : ∀ᶠ i in l, 0 ≤ u i)
    (t : Null l (fun i => countTV ((T i).D r) (u i)))
    {g : ∀ i, (T i).G} {δ : ℝ} (hd : 0 < δ)
    (hv : ∀ᶠ i in l, δ ≤ failure (T i).h (T i).p (g i)) : False := by
  have q : Null l (fun i => TV (T i).Q ((T i).D r) + countTV ((T i).D r) (u i)) :=
    (nadd (e.labelled a r) t).congr' (.of_forall fun _ => by rw [TV_symm])
  obtain ⟨M,_,m⟩ := a
  obtain ⟨d,h⟩ := exists_nat_gt (M/δ)
  have k : ∀ᶠ i in l, (orbit (g i)).card ≤ d := by
    filter_upwards [e.prob,hv,m] with i p v z
    have w : cl (g i) ≤ M/δ := (le_div_iff₀ hd).mpr
      ((mul_le_mul_of_nonneg_left v (cl_pos _).le).trans
        ((orbit_spend p.1 _ _).trans ((le_abs_self _).trans z)))
    have r := (w.trans h.le)
    unfold cl at r
    exact_mod_cast r
  refine Factor.obstruction (u := u) (M := -log (exp (-M)/2)/(1-exp (-1))) (d := d)
    (p := fun i => countAt (T i).Q (orbit (g i)))
    (q := fun i => countAt (T i).Q (orbit (g i))ᶜ) hd ?_
      (fun _ _ => count_chance ..) (fun _ _ => count_chance ..) ?_
      (k.mono fun _ w _ hn => count_vanish _ w hn) (k.mono fun _ w => count_all _ w) ?_
  · filter_upwards [e.prob,m,hn,q.eventually (gt_mem_nhds (half_pos (exp_pos (-M))))]
      with i p hi v f
    exact ⟨v,mean_bound ((reference_total p.1 _ _).trans_le ((le_abs_self _).trans hi)) v f⟩
  · filter_upwards [e.prob,hv] with i p v
    refine (count_zero _ (self_orbit _)).trans (sub_le_sub_left ?_ _)
    rw [Play.Q,reference_marg p.1]
    exact v
  · intro n
    apply squeeze_abs _ q
    filter_upwards [hn] with i v
    rw [Play.Q,class_factor]
    exact count_probe_at _ _ v n

end Regime

end

section

variable {ι : Type*} {l : Filter ι} {T : ι → Play} {M : ℝ}

namespace Regime

variable (e : Regime l T)
include e

theorem must_light (a : BoundedMean l T) (r : Rule)
    {u : ι → ℝ} (hn : ∀ᶠ i in l, 0 ≤ u i)
    (t : Null l (fun i => countTV ((T i).D r) (u i))) : LightAt l T 1 := by
  intro δ hd
  have w (i : ι) := exists_max_image univ
    (failure (T i).h (T i).p : (T i).G → ℝ) univ_nonempty
  choose g _ mx using w
  suffices ∀ᶠ i in l, failure (T i).h (T i).p (g i) < δ from
    this.mono fun i hi y _ => (mx i y (mem_univ y)).trans_lt hi
  by_contra f
  have b := not_eventually.mp f
  let z := l ⊓ 𝓟 {i | ¬failure (T i).h (T i).p (g i) < δ}
  haveI : z.NeBot := frequently_iff_neBot.mp b
  have hz : z ≤ l := inf_le_left
  obtain ⟨M,m,v⟩ := a
  exact (e.weaken hz).heavy_count_impossible ⟨M,m,v.filter_mono hz⟩ r
    (hn.filter_mono hz) (t.mono_left hz) (g := g) hd
    (eventually_inf_principal.mpr (.of_forall fun _ u => le_of_not_gt u))

theorem poisson_iff (a : BoundedMean l T) (r : Rule) :
    Null l (fun i => countTV ((T i).D r) (T i).lam) ↔ LightAt l T 1 :=
  ⟨e.must_light a r e.nonneg,fun t => e.poisson_TV a t r⟩

end Regime

end

end Bases
