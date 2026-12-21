module
public import Core.Trusted.Goal.Legs
@[expose] public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- A reference step without duration and the indices of other events it names (the ideal run reorders). -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec shp => .alloc c base size label kind purpose 0 layout exec shp
  | .allocFail c size label kind purpose _ layout exec owner shp =>
      .allocFail c size label kind purpose 0 layout exec owner shp
  | .free c via _ shp => .free c via 0 shp
  | .access c via ev a _ => .access c via { ev with rf := none } a 0
  | .crypto c key nonce purpose algo _ => .crypto c key nonce purpose algo 0
  | .ctEq c a b _ => .ctEq c a b 0
  | .tick c _ rd => .tick c 0 rd
  | r => r
/-- An event of a code run without durations and clock values. -/
def CEv.untimed : CEv → CEv
  | .act c r v _ _ _ rd => .act c (r.map Step.untimed) v 0 0 0 rd
  | .spec c pc n _ _ sc ds => .spec c pc n 0 0 sc ds
  | e => e
/-- A step in `u` reads what others write or others read what it writes: take/pick, allocation/release,
    or a durable store. -/
def readsOthers (code : Code) (u : CSys) : CEv → Bool
  | .act _ (some (.alloc ..)) .. | .act _ (some (.allocFresh ..)) .. | .act _ (some (.allocFail ..)) .. |
      .act _ (some (.free ..)) .. => true
  | .act _ (some (.access _ _ ev _ _)) .. => ev.kind.writes && u.ref.inDurable ev.loc
  | .act c none .. => match code.instr (u.ctl c).pc with
    | some (.take ..) | some (.pick ..) => true
    | _ => false
  | _ => false
/-- A reference step creates, ends or accesses the cell or word at `a`. A whole-cell step names only
    its base (`Cap` carries no extent): it touches every `a` from its base up. -/
def Step.touchesAt (r : Step) (a : Nat) : Bool :=
  match r with
  | .alloc _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .allocFresh _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .free _ via _ _ | .erase _ via | .persist _ via | .quarantine _ via shp | .revoke _ via shp | .protect _ via _
    | .grant _ _ via _ _ | .share _ _ via _ => via.loc ≤ a
  | .access _ _ ev _ _ => ev.loc == a
  | .crypto _ key nonce .. => key.loc ≤ a || (match nonce with | some l => l == a | none => false)
  | .wrap _ key dest => key.loc ≤ a || dest == a
  | .ctEq _ x y _ => x.loc == a || y.loc == a
  | .fault l _ => l == a
  | .writeBack l => l == a
  | .endCtx _ shp | .preempt _ _ shp | .spec .. | .switchDomain .. => true
  | _ => false
/-- A reference step of another context writes memory, ends a cell or spawns a context
    (whose domain a probe reads). -/
def Step.writesOrEnds : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes
  | .alloc .. | .allocFresh .. | .free .. | .erase .. | .persist .. | .quarantine .. | .revoke .. | .protect ..
    | .grant .. | .share .. | .crypto .. | .wrap .. | .endCtx _ shp | .preempt .. | .spawn .. => true
  | _ => false
/-- A step `x` changes the state machine A's transient run `e` reads. -/
def probeTouchesA : CEv → CEv → Bool
  | .spec c _ _ cell _ _ _, .act c' (some r) .. => c' == c || Step.writesOrEnds r
  | .spec c _ _ cell _ _ _, .act c' none .. => c' == c
  | .spec c _ _ cell _ _ _, .env r => match r with
    | .recv c' _ => c' == c
    | .grant _ d _ _ _ => d == c
    | .share _ d _ _ => d == c
    | .fault .. | .writeBack _ | .access _ _ _ _ _ | .alloc .. | .allocFresh .. | .crash | .crashWarm => true
    | _ => false
  | .spec _ _ _ cell _ _ _, .spec _ _ _ cell' _ _ _ => cell == cell'
  | .spec c _ _ cell _ _ _, .glitch d .. => d == c
  | .spec c _ _ cell _ _ _, .glitchPc d .. => d == c
  | .spec _ _ _ cell _ _ _, .noise cell' _ => cell == cell'
  | _, _ => true
end Gabbro.Core.Goal
