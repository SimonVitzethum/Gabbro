module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Walk
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both
public import Core.Lang.M0a.Proofs.Bounds.Program
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.List.TakeWhile

/-
  An accepted program that says of itself that it ends and in how many steps, and its steps on machine A: it takes some,
  and the more are asked for without its end the less likely they are.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- A fold that keeps what it found finds something where some element gives it. -/
theorem foldl_found {α δ : Type} {f : Option α → δ → Option α} (keep : ∀ o d, o ≠ none → f o d ≠ none) {d : δ}
    (hd : ∀ o, f o d ≠ none) : ∀ (l : List δ) (o : Option α), o ≠ none ∨ d ∈ l → l.foldl f o ≠ none
  | [], _, h => h.elim id fun h => absurd h List.not_mem_nil
  | e :: l, o, h => foldl_found keep hd l (f o e) (by
      rcases h with h | h
      · exact .inl (keep o e h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (hd o)
        · exact .inr h)

/-- What is said of ends stands in the header. -/
theorem bound_with {limit parties : Nat} {links questions es : List Nat}
    {b : Bool × Option Nat} {l : HLine} (h : l ∈ boundLines b) :
    l ∈ headerWith limit parties links questions es b :=
  List.mem_append_right _ (List.mem_append_right _ h)

theorem Prog.bound_said {p : Prog} {l : HLine} (h : l ∈ boundLines p.bound) : l.toDecl ∈ declLines p.text := by
  rw [show p.text = coreText (headerWith _ _ _ _ _ _) p.whole from rfl, declLines_core]
  exact List.mem_map_of_mem (bound_with h)

/-- A text with the line says that the context ends. -/
theorem line_terminates {t : String} {c : Ctx} (h : .terminates (headOfText t c) ∈ declLines t) :
    (Decl.ofText t).terminates c = true := List.any_eq_true.mpr ⟨_, h, beq_iff_eq.mpr rfl⟩

/-- A text with such a line says how many steps it expects of the context. -/
theorem line_expected {t : String} {c : Ctx} {n : Nat} (h : .expected (headOfText t c) n ∈ declLines t) :
    ∃ b, (Decl.ofText t).expected c = some b := by
  refine Option.ne_none_iff_exists'.mp (foldl_found (fun o d ho => ?_) (fun o => ?_) _ none (.inr h))
  · cases d with
    | expected c b =>
      dsimp only
      split
      · exact Option.some_ne_none _
      · exact ho
    | _ => exact ho
  · dsimp only
    rw [ite_eq_left rfl]
    exact Option.some_ne_none _

/-- A program that says of itself that it ends says so in its text. -/
theorem Prog.says_end {p : Prog} (h : p.bound.1 = true) : (Decl.ofText p.text).terminates 0 = true := by
  refine line_terminates ?_
  rw [p.head_self]
  refine p.bound_said (l := .more (.terminates 0) trivial) (List.mem_append_left _ ?_)
  rw [h]
  exact .head _

theorem Prog.says_steps {p : Prog} {n : Nat} (h : p.bound.2 = some n) :
    ∃ b, (Decl.ofText p.text).expected 0 = some b := by
  refine line_expected (n := n) ?_
  rw [p.head_self]
  refine p.bound_said (l := .more (.expected 0 n) trivial) (List.mem_append_right _ ?_)
  rw [h]
  exact .head _

/-- A run as a sequence of choices, with pauses behind it. -/
theorem run_walks {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es v) : ∃ f : Nat → Choice,
      (∀ n, CStepOrWait code decl hw (before u f n) (f n).1 (f n).2) ∧ (∀ n, (f n).1 = none ∨ (f n).1 ∈ es) ∧
        ∀ e ∈ es, ∃ n, (f n).1 = e := by
  induction h with
  | refl u =>
    refine ⟨fun _ => (none, u), fun n => .inr ⟨rfl, ?_⟩, fun _ => .inl rfl, fun _ h => absurd h List.not_mem_nil⟩
    cases n <;> rfl
  | @cons u v w e es h _ ih =>
    obtain ⟨f, f1, f2, f3⟩ := ih
    have hb : ∀ n, before u (fun n => Nat.casesOn n (e, v) f) (n + 1) = before v f n := fun n => by
      cases n <;> rfl
    refine ⟨fun n => Nat.casesOn n (e, v) f, fun n => ?_, fun n => ?_, fun d hd => ?_⟩
    · cases n with
      | zero => exact .inl h
      | succ n => rw [hb]; exact f1 n
    · cases n with
      | zero => exact .inr (.head _)
      | succ n => exact (f2 n).imp id (.tail _)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨0, rfl⟩
      · obtain ⟨n, hn⟩ := f3 d hd
        exact ⟨n + 1, hn⟩

/-- **An accepted program that says it ends takes a step of its own on A**, with an adversary of whom nothing is
    asked but what every one keeps. -/
theorem ender_walks : ∃ h, ∃ A : Adversary, stage.rowsHold Prog.ender.text h ∧ h.cpuFaults = false ∧
    A.ValidF h.freshRandom (stage.code Prog.ender.text) (stage.decl Prog.ender.text) h (stage.init Prog.ender.text) ∧
    A.OncePerAskF h.freshRandom (stage.decl Prog.ender.text) (stage.init Prog.ender.text) ∧
    (∀ hs, ReachedF h.freshRandom (stage.decl Prog.ender.text) (stage.init Prog.ender.text) A hs →
      WithinEnvelope (stage.decl Prog.ender.text) (hs.map Prod.fst)) ∧
    ∃ n, ∃ hs, ReachedF h.freshRandom (stage.decl Prog.ender.text) (stage.init Prog.ender.text) A hs ∧
      0 < actsCount 0 (beforeHw hs) ∧ ∀ X : List Choice → ℚ,
        expOfF h.freshRandom (stage.decl Prog.ender.text) (stage.init Prog.ender.text) A X n [] = X hs := by
  have hp := Prog.ender_ok.1
  obtain ⟨h, hr, H⟩ := accepted_calm hp.accepts
  obtain ⟨es, w, sh, v, d, cell, x, rd, u, h1, -, -, h2⟩ := ending_run hp.accepts hr
  generalize Prog.ender = p at hp hr h1 h2 ⊢
  obtain ⟨f, f1, f2, f3⟩ := run_walks h1
  have hd : ∀ q, (stage.decl p.text).random q = [] := hp.headed.random
  have hu : Undrawn h.freshRandom (stage.decl p.text) f := fun n => undrawnA hd _ _
  have quiet : ∀ n, (f n).byHardware = false := fun n => by
    unfold Choice.byHardware
    rcases f2 n with h3 | h3
    · rw [h3]
    · rcases h2 _ h3 with ⟨_, _, _, _, _, _, _, h4⟩ | ⟨_, _, h4⟩ <;> rw [h4]
  obtain ⟨n, hn⟩ := f3 _ (List.mem_append_right _ (.head _))
  refine ⟨h, follow f, hr, H.cpuFaults, follow_valid hu f1, follow_once hu H.fresh, fun hs _ _ _ h3 => ?_, n + 1,
    runOf f (n + 1), follow_reaches hu _, ?_, fun X => follow_expects hu X _⟩
  · exact absurd (h3.symm.trans hp.headed.faults) (by exact nofun)
  · rw [show beforeHw (runOf f (n + 1)) = runOf f (n + 1) from List.takeWhile_eq_self_iff.mpr fun x hx => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      rw [quiet k]; rfl]
    refine List.length_pos_of_mem (a := f n) (List.mem_filter.mpr ⟨?_, ?_⟩)
    · exact List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
    · rw [hn]
      exact decide_eq_true_iff.mpr rfl

/-- **On A an accepted program that says it ends does**: from some number on, so many steps without the end of its
    context are as unlikely as one likes. -/
theorem open_endsA : ∃ p h c, ∃ A : Adversary, stage.accepts p ∧ stage.rowsHold p h ∧
    (stage.decl p).terminates c = true ∧
    A.ValidF h.freshRandom (stage.code p) (stage.decl p) h (stage.init p) ∧
    A.OncePerAskF h.freshRandom (stage.decl p) (stage.init p) ∧
    ∃ hs, ReachedF h.freshRandom (stage.decl p) (stage.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probOfF h.freshRandom (stage.decl p) (stage.init p) A
      (fun hh => StepsWithoutEnd (stage.code p) (stage.decl p) h (stage.init p) c n (beforeHw hh)) k ≤ ε) := by
  obtain ⟨h, A, hr, hf, h1, h2, h3, n, hs, h4, h5, -⟩ := ender_walks
  have ha := Prog.ender_ok.accepts
  have he : (stage.decl Prog.ender.text).terminates 0 = true := Prog.says_end rfl
  have G := ((goal_probGuarantees stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) _ h ha hr hf 0).1.2 A h1 (fun _ => h2)
      h3).2.1
  exact ⟨_, h, 0, A, ha, hr, he, h1, h2, hs, h4, h5, G 0 he⟩

/-- **On A an accepted program that says how many steps it takes takes some, and no more than it says.** -/
theorem open_stepsA : ∃ p h c b, ∃ A : Adversary, stage.accepts p ∧ stage.rowsHold p h ∧
    (stage.decl p).expected c = some b ∧
    A.ValidF h.freshRandom (stage.code p) (stage.decl p) h (stage.init p) ∧
    A.OncePerAskF h.freshRandom (stage.decl p) (stage.init p) ∧
    ∃ hs, ReachedF h.freshRandom (stage.decl p) (stage.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
    ∃ k, 0 < expOfF h.freshRandom (stage.decl p) (stage.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ∧
      expOfF h.freshRandom (stage.decl p) (stage.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ≤ b := by
  obtain ⟨h, A, hr, hf, h1, h2, h3, n, hs, h4, h5, h6⟩ := ender_walks
  have ha := Prog.ender_ok.accepts
  obtain ⟨b, he⟩ : ∃ b, (stage.decl Prog.ender.text).expected 0 = some b := Prog.says_steps rfl
  have G := ((goal_probGuarantees stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) _ h ha hr hf 0).1.2 A h1 (fun _ => h2)
      h3).2.2.1
  refine ⟨_, h, 0, b, A, ha, hr, he, h1, h2, hs, h4, h5, n, ?_, G 0 b he n⟩
  rw [h6]
  exact Nat.cast_pos.mpr h5

end Gabbro.Core.Lang.M0a
