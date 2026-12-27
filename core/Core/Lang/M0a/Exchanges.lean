module

public import Core.Lang.M0a.Meaning
public import Core.Trusted.Runs.CodeTransient

/-
  The exchanges of a run of machine A with the outside, in the terms of the source: what context 0, the program, sends,
  the questions it waits for, the memory it asks for, and what its looks for an answer find.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The allocation was granted. -/
def granted : Option Step → Bool
  | some (.alloc ..) | some (.allocFresh ..) => true
  | _ => false

/-- The context was started. -/
def startedBy : Option Step → Bool
  | some (.spawn ..) => true
  | _ => false

/-- The lock with the cell `x` at `b` as its place: context 0 made the cell with the number of the lock as its purpose.
    Lock 0 has no place. -/
def lockOf (s : State) (b : Loc) (x : Ref.Cell) : Option Lock :=
  if x.purpose ≠ 0 ∧ s.creator b x.gen = 0 then some x.purpose else none

/-- What lies in the place of lock `l`, by a handle context `me` holds; nothing where it holds none. -/
def placeWord (s : State) (me : Ctx) (l : Lock) : Option Nat :=
  (s.held me).findSome? fun cap => (s.cells cap.loc).bind fun x =>
    if x.state = .live ∧ lockOf s cap.loc x = some l then some (s.word cap.loc) else none

/-- The lock whose place a handle names, 0 where it names none. -/
def lockAt (s : State) (cap : Cap) : Lock := ((s.cells cap.loc).bind (lockOf s cap.loc)).getD 0

/-- What an instruction of context `me` with the reference step `r` exchanges, in state `s` with the registers `l`. -/
noncomputable def shown (s : State) (l : Ctl) (r : Option Step) (i : Instr) (me : Ctx := 0) : List Exchange :=
  match i with
  | .send _ v _ c _ _ => [.send c (l.reg v)]
  | .ask z => [.ask (l.reg z)]
  | .allocS _ _ w .. => [.room (l.reg w) (granted r)]
  | .take _ p => [.look (l.reg p) ((shownAnswer s me (l.reg p)).map Msg.payload)]
  | .spawn _ c _ => [.start (l.reg c) (startedBy r)]
  | .join c => [.wait (l.reg c)]
  | .mark p => [.mark p]
  | .require p => [.require p]
  | .lock k _ => match r with
    | some (.lockAcquire ..) => [.lock k (placeWord s me k)]
    | _ => []
  | .unlock k => [.unlock k (placeWord s me k)]
  | .share k c => [.hand (lockAt s (l.cap k)) (l.reg c)]
  | .grant k _ _ => [.back (lockAt s (l.cap k))]
  | _ => []

/-- What an event of a run exchanges: only context 0, the program, has exchanges here. -/
noncomputable def seen (code : Code) (u : CSys) : Option CEv → List Exchange
  | some (.act c r ..) => if c = 0 then (code.instr (u.ctl 0).pc).elim [] fun i => shown u.ref (u.ctl 0) r i else []
  | _ => []

/-- The event is a crash, after which the program starts again. -/
def Crash (e : Option CEv) : Prop := e = some (.env .crash) ∨ e = some (.env .crashWarm)

/-- Runs of machine A without a crash, with their length and their exchanges: every step of the program, of the outside
    and of the hardware that is no crash. -/
inductive Goes (code : Code) (decl : Decl) (hw : Hw) : Nat → CSys → List Exchange → CSys → Prop where
  | refl (u : CSys) : Goes code decl hw 0 u [] u
  | step {n : Nat} {u v w : CSys} {e : Option CEv} {tr : List Exchange} : CStep code decl hw u e v → ¬ Crash e →
      Goes code decl hw n v tr w → Goes code decl hw (n + 1) u (seen code u e ++ tr) w

/-- What an event of a run exchanges, whichever context does it, with that context. -/
noncomputable def seenAll (code : Code) (u : CSys) : Option CEv → List (Ctx × Exchange)
  | some (.act c r ..) => ((code.instr (u.ctl c).pc).elim [] fun i => shown u.ref (u.ctl c) r i c).map (c, ·)
  | _ => []

/-- Runs of machine A without a crash, with their length and the exchanges of all contexts in their order: every step of
    the program, of the outside and of the hardware that is no crash. -/
inductive GoesAll (code : Code) (decl : Decl) (hw : Hw) : Nat → CSys → List (Ctx × Exchange) → CSys → Prop where
  | refl (u : CSys) : GoesAll code decl hw 0 u [] u
  | step {n : Nat} {u v w : CSys} {e : Option CEv} {G : List (Ctx × Exchange)} : CStep code decl hw u e v → ¬ Crash e →
      GoesAll code decl hw n v G w → GoesAll code decl hw (n + 1) u (seenAll code u e ++ G) w

end Gabbro.Core.Lang.M0a
