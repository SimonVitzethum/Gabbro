module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286States

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The events of the two race traces (NV:286), read step by step: the durable
  region is preserved by every step, ticks, touches, spawns and ends read as
  themselves, and the visible update a load reads is decided on the explicit
  prefix alone. The per-step values chained here give the event lists of the
  traces in `Race286Evs`.
-/

/-- Every step of A preserves the durable region of the state. -/
theorem apply_durRegion (r : Step) (s : State) :
    (r.apply s).durRegion = s.durRegion := by
  cases r <;> rfl

/-- A tick step reads as itself. -/
theorem readStep_tick (s : State) (evs : List Ev) (c : Ctx) (d : Nat) (rd : Bool) :
    AB.readStep s evs (.tick c d rd) = .tick c d rd := rfl

/-- A touch step reads as itself. -/
theorem readStep_touch (s : State) (evs : List Ev) (c : Ctx) (cell w : Nat) :
    AB.readStep s evs (.touch c cell w) = .touch c cell w := rfl

/-- A spawn step reads as itself. -/
theorem readStep_spawn (s : State) (evs : List Ev) (c c' d : Ctx) :
    AB.readStep s evs (.spawn c c' d) = .spawn c c' d := rfl

/-- An end step reads as itself. -/
theorem readStep_endCtx (s : State) (evs : List Ev) (c : Ctx) :
    AB.readStep s evs (.endCtx c) = .endCtx c := rfl

/-- The events of trace A, read concretely. -/
def r286raceRunEvsA : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0,
    .spawn 0 1 0, .tick 0 1 false, .touch 0 0 0,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0, .tick 1 1 false, .touch 1 0 0,
    .spawn 1 1 0, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .send 1 ⟨0, 0, 1⟩ 0 false none, .tick 1 1 false, .touch 1 0 0,
    .endCtx 1, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 32, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨0, 0, 1⟩ 0 false none, .tick 0 1 false, .touch 0 0 0,
    .endCtx 0, .tick 0 1 false, .touch 0 0 0]

/-- The events of trace B, read concretely. -/
def r286raceRunEvsB : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0,
    .spawn 0 1 0, .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨0, 0, 1⟩ 0 false none, .tick 0 1 false, .touch 0 0 0,
    .endCtx 0, .tick 0 1 false, .touch 0 0 0,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .send 1 ⟨0, 0, 1⟩ 0 false none, .tick 1 1 false, .touch 1 0 0,
    .endCtx 1, .tick 1 1 false, .touch 1 0 0]

theorem r286raceRunEvsA_length : r286raceRunEvsA.length = 44 := rfl

theorem r286raceRunEvsB_length : r286raceRunEvsB.length = 38 := rfl

/-- Before the first load of trace A there is no visible update. -/
theorem vuA1 : visibleUpdate none (r286raceRunEvsA.take 2) 0 = none := rfl

/-- Before the first load of context `1` in trace A there is no visible update. -/
theorem vuA5 : visibleUpdate none (r286raceRunEvsA.take 12) 0 = none := rfl

/-- The load of context `1` in trace A reads the store at index `20`. -/
theorem vuA9 : visibleUpdate none (r286raceRunEvsA.take 23) 0 = some 20 := rfl

/-- The second load of context `0` in trace A reads the store at index `32`. -/
theorem vuA13 : visibleUpdate none (r286raceRunEvsA.take 35) 0 = some 32 := rfl

/-- Before the first load of trace B there is no visible update. -/
theorem vuB1 : visibleUpdate none (r286raceRunEvsB.take 2) 0 = none := rfl

/-- The load of context `0` in trace B reads the store at index `10`. -/
theorem vuB5 : visibleUpdate none (r286raceRunEvsB.take 13) 0 = some 10 := rfl

/-- The loads of context `1` in trace B read the store at index `10`. -/
theorem vuB9 : visibleUpdate none (r286raceRunEvsB.take 24) 0 = some 10 := rfl

/-- The second load of context `1` in trace B reads the store at index `10`. -/
theorem vuB12 : visibleUpdate none (r286raceRunEvsB.take 29) 0 = some 10 := rfl

end Gabbro.Core.Goal.M1.RefNamed
