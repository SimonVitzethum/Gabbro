module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Speech
public import Core.Lang.M0a.Proofs.Image.Regions.Spoken

/-
  A thread of a program of several contexts takes one answer to a question in a start (`Cast.heard_once`): its lines
  keep the answers they took (`Cast.heard`), and look for none of them again.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (CrashBetween)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {i j k n q l r : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace} {x : List Exchange}
  {γ γ' : Nat → Tale} {needs : Nat → List Nat}

/-- No line of a context waits for an answer, and none looks for one it has taken. -/
structure Cast.Fresh (Z : Cast) : Prop where
  never : ∀ {c}, Z.mem c → ¬ (Z.img c).waits
  look : ∀ {c t m p S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.take m p) S → S.num p ∉ Lang.M0a.answered [] t

/-- No signal ends a wait: there is none. -/
theorem Cast.Turn.no_signal (F : Z.Fresh) (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hm : Z.mem (γ k).ctx) :
    o ≠ .intr := fun ho => by
  rcases h.tale with ⟨v, _, ha⟩ | ⟨_, h1, _⟩
  · generalize hg : ({ γ k with line := v } : Tale) = g at ha
    rw [show (γ k).ctx = g.ctx by rw [← hg]] at hm
    generalize γ' k = g' at ha
    cases ha with
    | intr _ _ h1 => exact F.never hm h1
    | _ => cases ho
  · cases h1.symm.trans ho

/-- The answer a thread takes is one its lines tell. -/
theorem Cast.Turn.hears (O : Z.Ok img os hw Q) (F : Z.Fresh) (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t')
    (hq : tr[i]? = some (s, e)) (hm : Z.mem (γ k).ctx) (h1 : tr.input img i j q l r) (ht : Z.Tells (γ k) x) :
    j = k ∧ ∃ y w, Z.Tells (γ' k) (x ++ y) ∧ .look q (some w) ∈ y := by
  rcases h1 with ⟨_, n, args, r', ps, h2, _, h4, _⟩ | ⟨_, u, h2, _⟩
  · cases hq.symm.trans h2
    obtain ⟨rfl, b1, b2, b3⟩ := h.called
    rw [O.host.io] at h4
    have h5 : (if n = 0 then some (args.getD 0 0) else if n = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0)
      else none) = some q := h4
    have hn : (n = 0 ∨ n = 9) ∧ args.getD 0 0 = q := by
      split at h5
      · exact ⟨.inl ‹_›, Option.some.inj h5⟩
      · split at h5
        · next hn => exact ⟨.inr hn.1, Option.some.inj h5⟩
        · cases h5
    have ho : o ≠ .miss := fun h6 => by
      have h7 := h.stepped.how
      rw [h6, howOf] at h7
      split at h7 <;> cases h7
    refine ⟨rfl, ?_⟩
    have hc : μ.t.reg .rdi = q := by
      rw [h.sees, ← hn.2, b2]
      rfl
    rcases h.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
    · obtain ⟨y, _, h8⟩ := ht.hush hv
      generalize hg : ({ γ j with line := v } : Tale) = g at ha h8
      rw [show (γ j).ctx = g.ctx by rw [← hg]] at hm
      generalize γ' j = g' at ha
      have no : ∀ {m a k'}, Asks img μ m k' a → k' ≠ 0 → k' ≠ 9 → False := fun h5 h6 h7 =>
        hn.1.elim (fun h8 => h6 (h5.num.symm.trans (b1.trans h8))) fun h8 => h7 (h5.num.symm.trans (b1.trans h8))
      cases ha with
      | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | noted h1 | lock _ h1 | unlock _ h1 =>
        exact absurd b3 h1.code
      | map h4 | noRoom h4 | asked h4 | denied h4 | unmap h4 | send h4 | exit h4 | joined _ _ _ h4
        | started _ _ _ h4 | refused _ _ _ h4 =>
        exact (no h4 (by decide) (by decide)).elim
      | look h4 _ h5 =>
        cases hc.symm.trans h4.arg
        exact ⟨y ++ [_], _, fun hv => by rw [← List.append_assoc]; exact h5.told (h8 h5.source) hv,
          List.mem_append_right _ List.mem_cons_self⟩
      | miss => exact absurd rfl ho
      | wait _ _ h5 | intr _ _ h5 => exact absurd h5 (F.never hm)
    · exact absurd b3 h7.1.2
  · cases hq.symm.trans h2
    cases h.stepped.how
    exact absurd rfl (h.no_signal F hm)

/-- A step that is no crash empties no thread slot. -/
theorem slot_stays (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e) (h : s.threads k ≠ none) :
    s'.threads k ≠ none := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨t', h1, _⟩ := S.Ledger.calm_thread hs he.calm hu
  rw [h1]
  exact nofun

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}
  (O : Z.Ok img os hw Q) (R : Z.Orders needs) (F : Z.Fresh)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

/-- The lines of the threads tell the answers taken since the last crash, each taken by a thread there is. -/
def Retained (Z : Cast) (tr : S.STrace) (img : S.SImage) (n : Nat) (γ : Nat → Tale) (s : S.SState) : Prop :=
  ∀ j < n, ∀ k q l r, tr.input img j k q l r → ¬ CrashBetween tr j n →
    s.threads k ≠ none ∧ ∃ x w, Z.Tells (γ k) x ∧ .look q (some w) ∈ x

include O R F h

/-- **The answers a thread took are in its lines.** -/
theorem Cast.heard : ∀ n ≤ tr.length, Retained Z tr img n (γ n) (V n) := by
  intro n
  induction n with
  | zero => exact fun _ _ hj => absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    refine fun hn j hj k q l r hin hc => ?_
    have ih := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, _⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact absurd ⟨n, V n, hj, Nat.lt_succ_self n, hq⟩ hc
      · rcases hin with ⟨_, _, _, _, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> cases hq.symm.trans h3
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · obtain ⟨h3, x, w, h4, h5⟩ := ih j hj k q l r hin fun ⟨c, u, c1, c2, c3⟩ =>
        hc ⟨c, u, c1, Nat.lt_succ_of_lt c2, c3⟩
      refine ⟨slot_stays hs he h3, ?_⟩
      rcases h2 with ⟨_, h6⟩ | ⟨k', o, μ, ν, t, t', h6⟩
      · rw [h6]
        exact ⟨x, w, h4, h5⟩
      · by_cases hk : k = k'
        · subst hk
          obtain ⟨y, h7, _⟩ := h6.tells hq h4
          exact ⟨x ++ y, w, h7, List.mem_append_left _ h5⟩
        · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp h3
          rw [(h6.others k hk u hu).2]
          exact ⟨x, w, h4, h5⟩
    · have hne : howOf os e ≠ none := fun h3 => by
        rcases hin with ⟨_, _, _, _, _, h4, _⟩ | ⟨_, _, h4, _⟩ <;>
          (cases hq.symm.trans h4; rw [howOf] at h3; cases h3)
      obtain ⟨_, k', o, μ, ν, t, t', x, h6, h7, h8⟩ := Cast.at_turn O R h hq hne
      obtain ⟨rfl, y, w, h9, h10⟩ := h6.hears O F hq h7 hin h8
      exact ⟨slot_stays hs he (by rw [h6.stepped.before]; exact nofun), x ++ y, w, h9, List.mem_append_right _ h10⟩

/-- **A question a thread took an answer to is looked at again only by a start behind a crash.** -/
theorem Cast.heard_once {l r : Nat} (h1 : tr.input img i k q l r)
    (h2 : (∃ l r, tr.input img j k q l r) ∨ tr.missed img j k q) (hij : i < j) : CrashBetween tr i j := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨s, e, hq, he, hk⟩ : ∃ s e, tr[j]? = some (s, e) ∧ howOf os e ≠ none ∧ tr.thread j = some k := by
    rcases h2 with ⟨_, _, ⟨s, n, args, r', ps, h2, _⟩ | ⟨s, u, h2, _⟩⟩ | ⟨s, u, h2, _⟩
    all_goals exact ⟨_, _, h2, (fun h3 => by rw [howOf] at h3; cases h3), by rw [S.STrace.thread, h2]; rfl⟩
  obtain ⟨rfl, k', o, μ, ν, t, t', _, h3, h4, _⟩ := Cast.at_turn O R h hq he
  cases hk.symm.trans (thread_how hq h3.stepped.how)
  obtain ⟨_, x, w, h5, h6⟩ :=
    Cast.heard O R F h j (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hq).1) i hij k q l r h1 hc
  obtain ⟨v, _, y, hv, hs⟩ := h3.looks O hq h2
  obtain ⟨z, _, h7⟩ := h5.hush hv
  cases hs with
  | take =>
    exact F.look h4 (h7 rfl).here (answered_mem (List.mem_append_left _ h6))

end run

end Gabbro.Core.Lang.M0a.OnS
