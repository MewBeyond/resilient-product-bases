import Bases.CensoredSizes

/-!
# A uniform inspection theorem for all three laws

No relation between the inspection budget and the reference expectation is required.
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

variable {r : Rule} {l m : ℕ} {b : ℝ} {s : Scheme}

def readLaw (P : Law (Scores G)) (r : Rule) (l h : ℕ) := P.map (record r l h)

def inspection (U : Finset G) (s : Scheme) (m h : ℕ) (p : ℝ) (r : Rule) (l : ℕ) :=
  TV (readLaw (realTable U s m h p) r l h) (readLaw (idealTable U h p) r l h)

lemma Panel.transfer (d : Panel U p b h) (q : Matches G s m p) (r : Rule) (l : ℕ) :
    inspection U s m h p r l ≤ 402000000*fee G b p*((l:ℝ)+1)^2 := by
  have w := d.toWindow.positive
  have z := mul_nonneg w (sq_nonneg ((l:ℝ)+1))
  apply TV_le (by positivity)
  intro f t
  let F := instrument U r l h f
  change |sample G s m p F - idealTable U h p (ask r l h f)| ≤ _
  have v := d.coin_censored t r l
  refine (abs_sub_le _ (draw G p F) _).trans ?_
  change |draw G p F - idealTable U h p (ask r l h f)| ≤ _ at v
  cases s with
  | coin =>
    rw [sample,sub_self,abs_zero]
    linarith only [v,z]
  | uniform | repeatDraw =>
    have e := q.resolve_left (by decide)
    have k : Room G m p b := ⟨d.pos,d.toWindow.half,d.broad,d.size,d.floor,e.2⟩
    have c : fee G b p = m*(b*p)^2 := by rw [fee,e.2,scale];ring
    have a : |fixed G m F - draw G p F| ≤ 640*fee G b p*((l:ℝ)+1)^2 := by
      rw [c];exact censored_fixed k d.valid t r l h
    rw [sample]
    first
    | linarith only [a,v,z]
    | have y : |iid G m F - fixed G m F| ≤ 4*fee G b p*((l:ℝ)+1)^2 := by
        rw [c];exact censored_word k d.valid t r l h
      linarith only [abs_sub_le (iid G m F) (fixed G m F) (draw G p F),y,a,v,z]

theorem Window.censored (d : Window G p b h) (q : Matches G s m p) (U : Finset G)
    (r : Rule) (l : ℕ) :
    inspection U s m h p r l ≤
      402000000*fee G b p*((l:ℝ)+1)^2 + 6*orderR G*exp (h-b*scale G p/16) := by
  obtain ⟨V,_,valid,tail⟩ := d.select q U
  have v := Panel.transfer (show Panel V p b h from ⟨d,valid⟩) q r l
  unfold inspection at v ⊢
  refine (TV_triangle _ (readLaw (realTable V s m h p) r l h) _).trans
    ((add_le_add (TV_map ..) ((TV_triangle _ (readLaw (idealTable V h p) r l h) _).trans
      (add_le_add v (TV_map ..)))).trans ?_)
  linarith only [tail]

def uniformCost (c a : ℝ) := 402000000*(slope c a)^2+6

theorem Prepared.censored {c C a : ℝ} {t : Play} (d : Prepared t c C a)
    (U : Finset t.G) (r : Rule) (l : ℕ) :
    inspection U t.s t.m t.h t.p r l ≤ uniformCost c a * (t.x*t.p) * ((l:ℝ)+1)^2 := by
  have u := d.ready.censored d.range.1 U r l
  refine (u.trans (add_le_add le_rfl d.screen)).trans ?_
  have e : exp (-t.x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr t.x_nn)
  have h₁ : 1 ≤ ((l:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have h₂ := mul_le_mul d.xp (e.trans h₁) (exp_pos _).le (mul_nonneg t.x_nn d.ready.pos.le)
  change 402000000*((slope c a)^2*(t.x*t.p))*((l:ℝ)+1)^2 + _ ≤ _
  unfold uniformCost
  linarith only [h₂]

lemma clear_event (U : Finset G) (s : Scheme) (m h : ℕ) (p : ℝ) (r : Rule) :
    |actual G r s m h p (fun S => flag (U ∩ S = ∅)) -
      reference G h p (fun S => flag (U ∩ S = ∅))| ≤ inspection U s m h p r 0 := by
  have y := (Test.flag (fun z => z ≠ none)).bound
    (readLaw (realTable U s m h p) r 0 h) (readLaw (idealTable U h p) r 0 h)
  have t (z : Scores G) : flag (record r 0 h z ≠ none) = few r 0 h z :=
    congrFun (ask_few r 0 h) z
  simp only [readLaw,realTable,idealTable,Law.map_apply,t,few,extract,masked_events,
    Nat.le_zero,card_eq_zero] at y
  simp only [reference,actual,Law.map_apply]
  simpa only [inter_comm U] using y

theorem Prepared.survival_rate {c C a : ℝ} {t : Play} (d : Prepared t c C a) (r : Rule) :
    |survive (t.D r) - t.classValue| ≤ uniformCost c a * (t.x*t.p) := by
  rw [← t.surv_Q]
  have y := (clear_event (univ : Finset t.G) t.s t.m t.h t.p r).trans (d.censored univ r 0)
  simp only [univ_inter,Nat.cast_zero,zero_add,one_pow,mul_one] at y
  exact y

end Profile
end Bases
