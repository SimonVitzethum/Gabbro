module

public import Core.Lang.M0a.Proofs.B.Spoken
public import Core.Lang.M0a.Proofs.Decls.Rows

/-
  What the guarantees read of the header of a program: no recovery and no protocol, the memory limit, a domain of its
  own for each party, and the reach of context 0, which holds every link and every question of the text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {p : Prog}

/-- A fold that every line leaves or sets to `v`, and some line sets, ends in `v`. -/
theorem foldl_set {β : Type} {v : β} {f : β → DeclLine → β} : ∀ {l : List DeclLine} {b : β},
    (b = v ∨ ∃ d ∈ l, ∀ b, f b d = v) → (∀ d ∈ l, ∀ b, f b d = b ∨ f b d = v) → l.foldl f b = v
  | [], _, h, _ => h.resolve_right fun ⟨_, h, _⟩ => by cases h
  | d :: l, b, h, hf => by
    refine foldl_set (l := l) ?_ fun e he => hf e (List.mem_cons_of_mem _ he)
    rcases h with h | ⟨e, he, h⟩
    · exact .inl ((hf d List.mem_cons_self b).elim (fun h' => h'.trans h) id)
    · rcases List.mem_cons.mp he with rfl | he
      · exact .inl (h b)
      · exact .inr ⟨e, he, h⟩

section rows

variable {limit parties : Nat} {links questions starts cs : List Nat} {c : Nat} {text : String}
  (cls : Headed limit parties links questions starts text)
include cls

theorem Headed.recover (w : Nat → Nat) : (Decl.ofText text).recover w = true :=
  List.all_eq_true.mpr fun d hd => by
    have := cls d hd
    cases d <;> first | exact this.elim | rfl

theorem Headed.protocol (ch : Nat) : (Decl.ofText text).protocol ch = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl

theorem Headed.memLimit {d lim : Nat} (h : (Decl.ofText text).memLimit d = some lim) : d = 0 ∧ limit = lim := by
  have key : ∀ o, (Decl.ofText text).memLimit d = o → ∀ lim, o = some lim → d = 0 ∧ limit = lim := by
    rintro _ rfl
    refine foldl_or (fun o => ∀ lim, o = some lim → d = 0 ∧ limit = lim) _ _ (fun _ h => by cases h) ?_
    intro b e he hb lim h
    have hs := cls e he
    cases e with
    | memLimit d' m =>
      obtain ⟨rfl, rfl⟩ := hs
      dsimp only at h
      split at h
      · rename_i h'
        cases h
        exact ⟨h'.symm, rfl⟩
      · exact hb _ h
    | _ => exact hb _ h
  exact key _ rfl _ h

end rows

variable (hp : p.Accepted)
include hp

theorem Prog.Accepted.reach : (Decl.ofText p.text).reach 0 = some (p.linkNumbers, p.questionNumbers) :=
  hp.reachOf p.zero_context

/-- While the entry starts no context, only context 0 has a reach. -/
theorem Prog.Accepted.noReach {c : Ctx} (hc : c ≠ 0) : (Decl.ofText p.text).reach c = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun r h => hc (by
    have := hp.reaches h
    rwa [hp.contexts_eq, List.mem_singleton] at this)

theorem Prog.Accepted.partyDomain {c : Ctx} (h : (Decl.ofText p.text).outside c = true) : domainsOfText p.text c ≠ 0 :=
    by
  obtain ⟨h1, h2⟩ := hp.away h
  rwa [h1]

end Gabbro.Core.Lang.M0a
