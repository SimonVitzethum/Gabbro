module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Answers.Drawn
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Answers.Once
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Crowd
public import Core.Lang.M0a.Proofs.Image.Taint.Current

/-
  Every answer a step of a run with several threads depends on is the last one to its question of the thread that
  received it: this thread takes one answer to a question in a start, and its number goes to no other thread.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (CrashBetween)
open Gabbro.Core.S.Ledger (Sites Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s : S.SState} {e : S.SEv}
  {i k n : Nat} {tr : S.STrace} {needs : Nat → List Nat} {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}

/-- The answer `a` was taken before step `n`, since the last crash, by a thread that took none to its question since. -/
def Newest (tr : S.STrace) (img : S.SImage) (n : Nat) (a : Nat × Nat) : Prop :=
  ∃ k, (∃ l r, tr.input img a.2 k a.1 l r) ∧ (tr.taint img n).taken k a.1 = some a.2 ∧ a.2 < n ∧
    ¬ CrashBetween tr a.2 n

variable (C : Crowded img tr) (O : Z.Ok img os hw Q) (R : Z.Orders needs) (F : Z.Fresh)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include C O R F h

/-- The answers before every step, and what a step of the run is. -/
theorem Cast.newest (hD : img.decl.durable = none) :
    ∀ n ≤ tr.length, Drawn (Newest tr img n) (tr.taint img n) ∧ (tr.taint img n).now = n := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨drawn_start, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨ih, hnow⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, h1⟩ := Cast.went h hn hq
    have done : Drawn (Newest tr img (n + 1)) (S.Taint.step0 img (tr.taint img n) (V n, e)) →
        Drawn (Newest tr img (n + 1)) (tr.taint img (n + 1)) ∧ (tr.taint img (n + 1)).now = n + 1 := fun h2 => by
      refine ⟨?_, ?_⟩
      · rw [taint_succ hq]
        exact ⟨h2.ans, h2.flag, h2.pcs, h2.buf, h2.mem, h2.shape⟩
      · rw [taint_succ hq]
        exact congrArg (· + 1) hnow
    refine done ?_
    rcases h1 with ⟨rfl, _⟩ | ⟨he, _⟩
    · exact drawn_begin hD
    have hc : ∀ u, tr[n]? ≠ some (u, .crash) := fun u h3 => by
      cases hq.symm.trans h3
      exact he
    -- an answer stays the newest one of its thread, which takes no second one
    have keep : ∀ a, Newest tr img n a → (∀ k, (V n).threads k ≠ none → (¬ ∃ l r, tr.input img n k a.1 l r) →
        (S.Taint.step0 img (tr.taint img n) (V n, e)).taken k a.1 = (tr.taint img n).taken k a.1) →
        Newest tr img (n + 1) a := fun a ⟨k, h2, h3, h4, h5⟩ h6 => by
      obtain ⟨l, r, h2⟩ := h2
      refine ⟨k, ⟨l, r, h2⟩, ?_, Nat.lt_succ_of_lt h4, S.Ledger.no_crash h5 hc⟩
      rw [taint_succ hq]
      exact (h6 k (Cast.heard O R F h n (Nat.le_of_lt hn) _ h4 _ _ _ _ h2 h5).1 fun h7 =>
        h5 (Cast.heard_once O R F h h2 (.inl h7) h4)).trans h3
    have same : (S.Taint.step0 img (tr.taint img n) (V n, e)).taken = (tr.taint img n).taken →
        Drawn (Newest tr img n) (S.Taint.step0 img (tr.taint img n) (V n, e)) →
        Drawn (Newest tr img (n + 1)) (S.Taint.step0 img (tr.taint img n) (V n, e)) := fun h2 h3 =>
      h3.mono fun a ha => keep a ha fun _ _ _ => by rw [h2]
    generalize V (n + 1) = s' at hs
    by_cases hf : Faint e
    · exact same (ih.faint hf).2 (ih.faint hf).1
    cases hs with
    | exec h1 _ _ h2 => exact same exec_taken (ih.exec h1 h2 (C.code _ _ h2))
    | @call k r t ps h1 =>
      cases (show ps = [] from he)
      have new : ∀ {q}, img.io.input (t.reg .rax) t.args = some q →
          ∃ l r, tr.input img n k q l r := fun hi => ⟨_, _, .inl ⟨_, _, _, _, _, hq, rfl, hi, rfl⟩⟩
      refine (ih.mono fun a ha => keep a ha fun k' h2 h3 => ?_).called h1 _ r _ fun q hi => ?_
      · exact called_taken h2 fun ⟨h4, h5⟩ => h3 (h4 ▸ new h5)
      · refine ⟨k, hnow.symm ▸ new hi, ?_, by rw [hnow]; exact Nat.lt_succ_self n, by
          rw [hnow]
          exact nothing_between⟩
        rw [taint_succ hq]
        exact if_pos ⟨rfl, hi⟩
    | miss => exact same rfl ih.missed
    | intr =>
      obtain ⟨_, k', o, μ, ν, t, t', x, h6, h7, h8⟩ := Cast.at_turn O R h hq (by rw [howOf]; exact nofun)
      cases h6.stepped.how
      exact absurd rfl (h6.no_signal F h7)
    | _ => first | exact absurd he hf | exact absurd he id | exact absurd trivial hf

/-- **Every answer an effect depends on is the last to its question of the thread that received it.** -/
theorem Cast.answersCurrent (hD : img.decl.durable = none) : S.AnswersCurrent tr img := by
  intro i k hk q j hm
  cases hq : tr[i]? with
  | none =>
    rw [S.STrace.thread, hq] at hk
    cases hk
  | some x =>
    obtain ⟨s, e⟩ := x
    obtain ⟨h1, _⟩ := Cast.newest C O R F h hD i (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1)
    have goal : ∀ {l : List (Nat × Nat)}, (q, j) ∈ l → Of (Newest tr img i) l →
        ∃ k', tr.thread j = some k' ∧ (tr.taint img i).taken k' q = some j := fun h2 h3 => by
      obtain ⟨k', ⟨_, _, h4⟩, h5, _⟩ := h3 _ h2
      exact ⟨k', input_thread h4, h5⟩
    rw [hq] at hm
    cases e <;> first | (cases hm; done) | refine .inl (goal hm ?_)
    all_goals
      dsimp only
      repeat' first
        | exact h1.pc _
        | exact h1.args _
        | exact h1.ans _ _
        | exact h1.word _
        | exact h1.range _ _
        | exact of_nil
        | exact of_flat fun _ _ => h1.ans _ _
        | refine of_app ?_ ?_
        | split

end Gabbro.Core.Lang.M0a.OnS
