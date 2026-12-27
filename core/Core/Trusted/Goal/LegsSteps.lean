module
public import Core.Trusted.Goal.Legs
@[expose] public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- A step in `u` reads what others write or others read what it writes: take/pick, an effect that cites an answer, a
    durable store, whatever changes or reads the memory shape (`State.shapeLab`), and the erasure of a revoked cell,
    which whoever may give it back may erase. -/
def readsOthers (code : Code) (u : CSys) : CEv → Bool
  | .act _ (some (.alloc ..)) .. | .act _ (some (.allocFresh ..)) .. | .act _ (some (.allocFail ..)) .. |
      .act _ (some (.free ..)) .. | .act _ (some (.spawnFail ..)) .. | .act _ (some (.quarantine ..)) .. |
      .act _ (some (.revoke ..)) .. | .act _ (some (.protect ..)) .. |
      .act _ (some (.crypto _ _ _ _ (some _) _)) .. | .act _ (some (.access _ _ _ (some _) _)) .. => true
  | .act _ (some (.access _ _ ev none _)) .. => ev.kind.writes && u.ref.inDurable ev.loc
  | .act _ (some (.erase _ via)) .. => u.ref.revoked.contains (via.loc, via.gen)
  | .act c none .. => match code.instr (u.ctl c).pc with
    | some (.take ..) | some (.pick ..) => true
    | _ => false
  | _ => false
/-- A reference step in `s` creates, ends, passes on or accesses the word at `a`: the extent of the cell for a step on
    a whole cell. False for what holds no word (locks, contexts, messages, ticks) and for the hardware's own steps,
    which other legs judge: a fault, a write-back, transient runs, the bare observations of rows 25 and 26. -/
def Step.touchesAt (s : State) (r : Step) (a : Nat) : Bool :=
  let covers (via : Cap) : Bool := match s.cells via.loc with
    | some cell => decide (via.loc ≤ a ∧ a < via.loc + cell.size)
    | none => false
  match r with
  | .alloc _ base size .. | .allocFresh _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .free _ via .. | .erase _ via | .persist _ via | .quarantine _ via _ | .revoke _ via _ | .protect _ via _
    | .grant _ _ via .. | .share _ _ via _ => covers via
  | .access _ _ ev _ _ | .devWrite _ _ ev | .drainDevTo _ _ ev _ => ev.loc == a
  | .crypto _ key nonce .. => covers key || nonce == some a
  | .wrap _ key dest => covers key || dest == a
  | .ctEq _ x y _ _ => x.loc == a || y.loc == a
  | .drainDev l | .undRead l | .undWrite l _ => l == a
  | .resetDev _ => true
  | _ => false
end Gabbro.Core.Goal
