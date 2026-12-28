module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Refuted.ListA

/-
  Runs of refused texts that break the legs of machine A one by one, each by its second or a later instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- An instruction before the rest of the run. -/
theorem Solo.next (S : Solo ds ss) {h : Hw} (hh : PlainHw h) {u v : CSys} {i : Instr} {r : Option Step} {l : Ctl}
    {es : List (Option CEv)}
    (h1 : u.ref.started 0 = true) (h2 : u.ref.ended 0 = false) (h3 : (u.ctl 0).ctl = [])
    (h4 : refInstr ds.length ss (u.ctl 0).pc = some i)
    (h5 : Exec h u.ref 0 (u.ctl 0) 1 (u.ref.clockTicks h.isolated 0) i r l)
    (h6 : ReachesBy (stage.step (refText ds ss) h) (u.did r l i.readsArrival) es v) :
    ReachesBy (stage.step (refText ds ss) h) u (some (didEv u r i.readsArrival) :: es) v :=
  .cons _ (S.act hh h1 h2 h3 h4 h5) h6

/-- A lock taken and never given back. -/
def lockText : List Stmt := [.lock 0 0, .stop, .const (.num 0) 0, .stop]

theorem brokenA_2 : BrokenA 2 :=
  brokenA [.holdLimit 0 0] lockText false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl .stop (.refl _), fun h => (h 6 _ rfl).2.1 0 0 rfl⟩

theorem brokenA_16 : BrokenA 16 :=
  brokenA [.holdLimit 0 0] lockText false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (.refl _), fun h => by
        have h : BoundsMet _ (stage.start (refText _ _)) _ := h
        rw [S.start] at h
        exact Nat.not_succ_le_zero _ ((h 4 _ rfl).2.1 0 0 0 0 (by field S) rfl).1⟩

/-- The same question twice, before an answer. -/
def askText : List Stmt := [.ask (.num 0), .ask (.num 0), .stop]

theorem brokenA_22 : BrokenA 22 :=
  brokenA [.budget 0 0] askText false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.ask _) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.ask _) (.refl _), fun h => Nat.not_succ_le_zero _ (h 3 _ rfl)⟩

/-- A handle passed to a context that does not run. -/
def passText : List Stmt := [.const (.num 1) 1, .grant (.num 0) (.num 1) none, .stop]

theorem brokenA_18 : BrokenA 18 :=
  brokenA [.budget 0 0] passText false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.const ..) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.grant ..) (.refl _), fun h => by
        have h1 := ((h 2 _ rfl) S.inside).2 (by field S) (by field S)
        cases h1.1⟩

/-- A clock of level one stored through no handle. -/
def tellText : List Stmt := [.clock (.num 0), .store (.num 0) (.num 1) (.num 0) .na 0 1 none, .stop]

/-- The level of the domain `0` is the one the header declares. -/
theorem Solo.level {ss : List Stmt} (S : Solo (fullHead [.level 0 1]) ss) (x : Bool) :
    (refHw (refText (fullHead [.level 0 1]) ss) x).domLevel 0 = 1 := by
  show levelOfText _ _ = _
  unfold levelOfText
  rw [S.lines]
  rfl

theorem tell_breaks {h : Hw} (hh : PlainHw h) (hl : h.domLevel 0 = 1) (S : Solo (fullHead [.level 0 1]) tellText) :
    ∃ es u, ReachesBy (stage.step (refText (fullHead [.level 0 1]) tellText) h) (beginAt (fullHead [.level 0 1])) es u ∧
      ¬ (stage.AList (refText (fullHead [.level 0 1]) tellText) h es).getD 24 True :=
  ⟨_, _, S.next hh rfl rfl rfl rfl (.clock _ _ rfl) <| S.next hh rfl rfl rfl rfl (.store ..) (.refl _), fun h1 => by
    have h1 : Flows (joinLabel (joinLabel (joinLabel (h.domLevel 0) 0) 0) (joinLabel 0 0)) (1 <<< 64) := h1 3 _ rfl rfl
    rw [hl] at h1
    exact Nat.ne_of_beq_eq_false rfl h1⟩

theorem brokenA_24 : BrokenA 24 :=
  brokenA [.level 0 1] tellText false rfl fun S => tell_breaks (refHw_steady _ _) (S.level false) S

/-- Purpose `0` is no tag. -/
theorem notTag_zero : ¬ TagPurpose 0 := nofun

/-- A tag for the purpose `n` released on a channel on which nobody may release. -/
def tagText (n : Nat) : List Stmt := [.mac (.num 1) (.num 0) (.num 0) n, .send (.num 0) (.num 1) 0 0 true none, .stop]

theorem brokenA_27_of {n : Nat} (hn : ¬ TagPurpose n) (ht : testText [.budget 0 0] (tagText n) = true) : BrokenA 27 :=
  brokenA [.budget 0 0] (tagText n) false ht fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.mac ..) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.send ..) (.refl _), fun h => by
        have h1 : (stage.decl (refText (fullHead [.budget 0 0]) (tagText n))).release 0 0 = true :=
          h.1 3 _ rfl (decide_eq_true hn)
        rw [show (stage.decl (refText (fullHead [.budget 0 0]) (tagText n))).release 0 0 = false by field S] at h1
        cases h1⟩

theorem brokenA_27 : BrokenA 27 := brokenA_27_of notTag_zero rfl

/-- A word of label one written and the cell ended without an erasure. -/
def leaveText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 1 0 0 false,
  .store (.num 0) (.num 3) (.num 3) .na 0 1 none, .revoke (.num 0), .stop]

theorem brokenA_5 : BrokenA 5 :=
  brokenA [.budget 0 0] leaveText false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.const ..) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl
        (.allocS _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => rfl) nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.inPool_none rfl)) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.store ..) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.revoke ..) (.refl _), fun h => by
        have h1 := (h 8 _ rfl).1 _ rfl rfl Nat.one_pos 0 0 (.head _) (Nat.le_refl _) Nat.one_pos
        rw [S.inside] at h1
        cases h1⟩

/-- A read-modify-write on device memory. -/
def deviceText : List Stmt := [.const (.num 1) 1, .allocP (.num 0) (.num 2) (.num 1) 0 0 true,
  .rmw .add (.num 3) (.num 0) (.num 4) (.num 4) .na 0 1, .stop]

theorem brokenA_32 : BrokenA 32 :=
  brokenA [.budget 0 0] deviceText false rfl fun S =>
    ⟨_, _, S.next (refHw_steady _ _) rfl rfl rfl rfl (.const ..) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl
        (.allocP _ _ _ _ _ 0 Nat.one_pos rfl nofun nofun (Nat.le_of_ble_eq_true rfl) nofun
          (Hw.offPool_none rfl)) <|
      S.next (refHw_steady _ _) rfl rfl rfl rfl (.rmw _ _ _ _ _ _ _ _ _ rfl) (.refl _), fun h =>
        (h 5 _ rfl).2 (S.device 0) S.inside (.inl rfl) _ rfl rfl⟩

/-- Declarations no crash keeps: the word the text recovers from is zero from the start on. -/
def recoverHead : List DeclLine := [.durable 0 1, .recover [.eq 0 1]]

theorem brokenA_13 : BrokenA 13 :=
  brokenA recoverHead loadText true rfl fun S =>
    ⟨_, _, .cons _ (.env (r := .crash) (.inl rfl) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩) (.refl _), fun h => by
      have h1 := h 0 _ rfl (fun _ => 0) fun _ => .inl rfl
      rw [show (stage.decl (refText (fullHead recoverHead) loadText)).recover (fun _ => 0) = false by
        show (declLines _).all _ = _
        unfold durableOfText
        rw [S.lines]
        rfl] at h1
      cases h1⟩

theorem brokenA_14 : BrokenA 14 :=
  brokenA recoverHead loadText true rfl fun S =>
    ⟨_, _, .cons _ (.env (r := .crash) (.inl rfl) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩) (.refl _), fun h => by
      have h1 := h 0 (.inl rfl) (fun _ => 0) fun _ => .inr (.inl ⟨rfl, fun _ _ hu _ => Nat.not_lt_zero _ hu⟩)
      rw [show (stage.decl (refText (fullHead recoverHead) loadText)).recover (fun _ => 0) = false by
        show (declLines _).all _ = _
        unfold durableOfText
        rw [S.lines]
        rfl] at h1
      cases h1⟩

end Gabbro.Core.Lang.M0a
