module

public import Core.Lang.M0a.Proofs.Refuted.Hardware

/-
  Runs of refused texts that break the legs of machine A one by one, each by its first or second instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The run of the first instruction. -/
theorem Solo.one (S : Solo ds ss) {h : Hw} (hh : PlainHw h) {i : Instr} {r : Option Step} {l : Ctl}
    (h1 : refInstr ds.length ss ds.length = some i)
    (h2 : Exec h (State.empty (fun _ => 0) (durableIn ds)) 0 (ctlAt ds.length) 1 [] i r l) :
    ReachesBy (stage.step (refText ds ss) h) (beginAt ds) [some (didEv (beginAt ds) r i.readsArrival)]
      ((beginAt ds).did r l i.readsArrival) :=
  .cons _ (S.act hh rfl rfl rfl h1 h2) (.refl _)

/-- A load through no handle. -/
def loadText : List Stmt := [.load (.num 0) (.num 0) (.num 0) .na 0 1, .stop]

theorem brokenA_0 : BrokenA 0 :=
  brokenA [.budget 0 0] loadText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.load ..), fun h => nomatch (h 0 _ rfl).1.1⟩

theorem brokenA_21 : BrokenA 21 :=
  brokenA [.budget 0 0] loadText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.load ..), fun h => nomatch (h 0 _ rfl)⟩

theorem brokenA_30 : BrokenA 30 :=
  brokenA [.budget 0 0] loadText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.load ..), fun h => nomatch ((h 0 _ rfl).1 S.inside _ rfl).1⟩

theorem brokenA_11 : BrokenA 11 :=
  brokenA [.budget 0 0] loadText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.load ..), fun h => by
      have h : BudgetsMet _ (stage.start (refText _ _)) _ := h
      rw [S.start] at h
      have h1 := h 0 0 (by field S) 0 2 (Nat.zero_le _) fun m _ hm => by
        match m, hm with
        | 0, _ => exact ⟨nofun, nofun⟩
        | 1, _ => exact ⟨nofun, nofun⟩
      exact Nat.not_succ_le_zero _ h1⟩

/-- A store that cites an answer nobody gave. -/
def citeText : List Stmt := [.store (.num 0) (.num 0) (.num 0) .na 0 1 (some (.num 0)), .stop]

theorem brokenA_1 : BrokenA 1 :=
  brokenA [.budget 0 0] citeText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.store ..), fun h => nomatch (h 0 _ rfl).2⟩

theorem brokenA_8 : BrokenA 8 :=
  brokenA [.budget 0 0] citeText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.store ..), fun h => nomatch h 0 _ rfl⟩

/-- A message of label one on a public channel nobody declared, which walks no protocol. -/
def sendText : List Stmt := [.send (.num 0) (.num 0) 1 0 false none, .stop]

theorem brokenA_3 : BrokenA 3 :=
  brokenA [.protocol 0 []] sendText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.send ..), fun h => by
      have h1 : Flows 1 ((stage.decl (refText [.protocol 0 []] sendText)).channelLevel 0) := h 0 _ rfl
      rw [show (stage.decl (refText [.protocol 0 []] sendText)).channelLevel 0 = 0 by
        show ((stage.decl _).channel 0).elim 0 Prod.snd = 0
        rw [show (stage.decl (refText [.protocol 0 []] sendText)).channel 0 = none by
          show channelOfText _ _ = _
          unfold channelOfText
          rw [S.lines]
          rfl]
        rfl] at h1
      cases h1⟩

theorem brokenA_28 : BrokenA 28 :=
  brokenA [.protocol 0 []] sendText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.send ..), fun h => by
      cases (h 0 [] (by field S)).1 with
      | step h1 _ => cases h1⟩

theorem brokenA_29 : BrokenA 29 :=
  brokenA [.protocol 0 []] sendText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.send ..), fun h => by
      have h1 := (h 0 _ rfl).1 (by
        show (_ || deviceCtx _ 0) = false
        rw [S.inside, S.device]
        rfl)
      have h2 : ((stage.decl (refText [.protocol 0 []] sendText)).channel 0).isSome = true := h1
      rw [show (stage.decl (refText [.protocol 0 []] sendText)).channel 0 = none by
        show channelOfText _ _ = _
        unfold channelOfText
        rw [S.lines]
        rfl] at h2
      cases h2⟩

/-- A key operation without a key. -/
def keyText : List Stmt := [.crypto (.num 0) none 0 none, .stop]

theorem brokenA_4 : BrokenA 4 :=
  brokenA [.budget 0 0] keyText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.crypto ..), fun h => by
      obtain ⟨⟨_, h1, _⟩, _⟩ := h.1 0 _ rfl
      cases h1⟩

/-- A lock given back that nobody holds. -/
def unlockText : List Stmt := [.unlock 0, .const (.num 0) 0, .stop]

theorem brokenA_7 : BrokenA 7 :=
  brokenA [.budget 0 0] unlockText false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.unlock ..), fun h => by
      obtain ⟨_, h1⟩ := h 0 _ rfl
      cases h1⟩

theorem brokenA_12 : BrokenA 12 :=
  brokenA [.budget 0 0] [.require 0, .const (.num 0) 0, .stop] false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.require ..), fun h => nomatch h.1 0 _ rfl⟩

theorem brokenA_15 : BrokenA 15 :=
  brokenA [.budget 0 0] [.assert (.num 0), .stop] false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.assert ..), fun h => nomatch h 0 _ rfl⟩

theorem brokenA_23 : BrokenA 23 :=
  brokenA [.budget 0 0] [.spawn (.num 1) (.num 0) 0, .stop] false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.spawn ..), fun h => nomatch h 0 _ rfl⟩

theorem brokenA_25 : BrokenA 25 :=
  brokenA [.budget 0 0] [.share (.num 0) (.num 0), .stop] false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.share ..), fun h => nomatch (h 0 _ rfl).1⟩

theorem brokenA_6 : BrokenA 6 :=
  brokenA [.budget 0 0] [.grant (.num 0) (.num 0) none, .stop] false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.grant ..), fun h => nomatch (h 0 _ rfl).1⟩

theorem brokenA_31 : BrokenA 31 :=
  brokenA [.budget 0 0] [.switchDomain 1, .const (.num 0) 0, .stop] false true rfl fun S =>
    ⟨_, _, S.one (refHw_steady _ _ _) rfl (.switchDomain ..), fun h => by
      have h : SwitchesDeclared _ (stage.start (refText _ _)) _ := h
      rw [S.start] at h
      have h1 : (stage.decl (refText _ _)).switches 0 1 = true := h 0 _ rfl
      rw [show (stage.decl (refText [.budget 0 0] [.switchDomain 1, .const (.num 0) 0, .stop])).switches 0 1 = false by
        field S] at h1
      cases h1⟩

end Gabbro.Core.Lang.M0a
