module

public import Core.Lang.M0a.Proofs.Crew.Log
public import Core.Lang.M0a.Proofs.Run.Ready
public import Core.Lang.M0a.Proofs.Together.First

/-
  The runs of a program of one or several contexts, in the terms of the source (`Prog.Together`), and that machine A has
  just these (`Prog.RunsTogether`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- **A run of all contexts of a program together**: `G` are the exchanges in their order, each with the context that
    does it, and context `c` comes to the end `o c`. -/
structure Prog.Together (p : Prog) (G : List (Ctx × Exchange)) (o : Ctx → Outcome) : Prop where
  /-- Each context does a run of its own first lines and body. -/
  runs : ∀ c ∈ p.contexts, p.RunsAt c (ofCtx c G) (o c)
  own : ∀ e ∈ G, e.1 ∈ p.contexts
  /-- A lock is taken while it is free, shows what was last left in it, and is given back by who holds it. -/
  locks : Shelf.new.Fits G
  /-- Only context `0` and started contexts do anything, and only they come to an end. -/
  begun : ∀ {G1 c x G2}, G = G1 ++ (c, x) :: G2 → c = 0 ∨ ∃ d, (d, .start c true) ∈ G1
  live : ∀ c ∈ p.contexts, (o c).over → c = 0 ∨ ∃ d, (d, .start c true) ∈ G
  /-- Who is waited for is another context that runs, comes to its end and does nothing after the wait. -/
  waited : ∀ {G1 d c G2}, G = G1 ++ (d, .wait c) :: G2 → c ≠ d ∧ (c = 0 ∨ ∃ e, (e, .start c true) ∈ G1) ∧
    (o c).over ∧ ofCtx c G2 = []

/-- **The program and its core text under the model `M` have the same runs of all contexts together**: on every hardware
    on which the selected rows hold, each run of the model without a crash does the exchanges of a run of the program in
    which no context goes wrong and every context that ended came to its end, and each run of the program that fits the
    address space is one of the model in which every context that comes to its end has ended. -/
def Prog.RunsTogether (p : Prog) (M : CodeModel) : Prop :=
  ∀ hw, M.rowsHold p.text hw →
    (∀ es u, ReachesBy (M.step p.text hw) (M.init p.text) es u → (∀ e ∈ es, ¬ Crash e) →
      ∃ G o, GoesAll (M.code p.text) (M.decl p.text) hw es.length (M.init p.text) G u ∧ p.Together G o ∧
        ∀ c ∈ p.contexts, o c ≠ .wrong ∧ (u.ref.ended c = true → (o c).over)) ∧
    ∀ G o, p.Together G o → space hw.pageWords (G.map Prod.snd) ≤ 2 ^ 64 →
      ∃ n u, GoesAll (M.code p.text) (M.decl p.text) hw n (M.init p.text) G u ∧
        ∀ c ∈ p.contexts, (o c).over → u.ref.ended c = true

variable {G H : List (Ctx × Exchange)} {c d : Ctx} {x : Exchange}

theorem ofCtx_self : ofCtx d ((d, x) :: G) = x :: ofCtx d G := List.filterMap_cons_some (if_pos rfl)

theorem ofCtx_skip (h : c ≠ d) : ofCtx c ((d, x) :: G) = ofCtx c G := List.filterMap_cons_none (if_neg h.symm)

theorem mem_ofCtx : x ∈ ofCtx d G ↔ (d, x) ∈ G := by
  refine List.mem_filterMap.trans ⟨fun ⟨e, he, h⟩ => ?_, fun h => ⟨_, h, if_pos rfl⟩⟩
  by_cases hd : e.1 = d
  · rw [if_pos hd] at h
    cases h
    exact hd ▸ he
  · rw [if_neg hd] at h
    cases h

theorem starts_iff : c ∈ startsOf (ofCtx d G) ↔ (d, .start c true) ∈ G := by
  rw [← mem_ofCtx]
  refine List.mem_filterMap.trans ⟨fun ⟨e, he, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  split at h
  · cases h
    exact he
  · cases h

end Gabbro.Core.Lang.M0a
