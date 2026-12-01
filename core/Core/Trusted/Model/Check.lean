module

public import Core.Trusted.Model.Step

/-
  Decisions of the per-step guarantees of `Ref` on the reference states an accepted run reaches. Each
  `…B` mirrors one `…At` of `Properties`/`Properties2` as a Boolean. Where a guarantee speaks about
  every address or every lock, the decision looks only at the finite record of a `Book`: the bases of
  all allocations, the locks ever acquired, and the ranges whose word may differ from its durable image.
  That these records cover everything the guarantee speaks about is an invariant of accepted runs,
  proved in `Trusted/Proofs/Model`; a decision is only ever trusted together with it.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- The finite records an accepted run keeps beside the reference state; `declares` lists which context
    declared which jump target, `started` the contexts started so far. -/
structure Book where
  allocs : List Loc
  lockNames : List Lock
  dirty : List (Loc × Nat)
  declares : List (Ctx × Nat)
  started : List Ctx

/-- The records at the start: nothing allocated, no lock acquired, every word equal to its image, only
    context `0` started. -/
def Book.empty : Book := ⟨[], [], [], [], [0]⟩

/-- The records after a step: an allocation adds its base and range, a lock acquisition its lock, and
    every step that may change a word without its durable image adds that range. -/
def Book.update (k : Book) : Step → Book
  | .alloc _ base size .. => { k with allocs := base :: k.allocs, dirty := (base, size) :: k.dirty }
  | .access _ _ ev _ _ => { k with dirty := (ev.loc, 1) :: k.dirty }
  | .lockAcquire _ l _ => { k with lockNames := l :: k.lockNames }
  | .erase _ via => { k with dirty := (via.loc, 1) :: k.dirty }
  | .takeBack _ via => { k with dirty := (via.loc, 1) :: k.dirty }
  | .declare c t => { k with declares := (c, t) :: k.declares }
  | .spawn _ c' _ => { k with started := c' :: k.started }
  | _ => k

/-- `f` holds of the value of an option that is present. -/
def optB {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some a => f a
  | none => false

/-- `f` holds of the value of an option, if present. -/
def optAllB {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some a => f a
  | none => true

/-- The cell at `l` is live. -/
def liveB (s : State) (l : Loc) : Bool := optB (s.cells l) fun cell => decide (cell.state = .live)

/-- `Usable` decided. -/
def usableB (s : State) (c : Ctx) (cap : Cap) : Bool :=
  decide (cap ∈ s.held c) && optB (s.cells cap.loc) fun cell =>
    decide (cell.state = .live ∧ cap.gen = cell.gen)

/-- `memorySafeAt` decided on the allocations of `k`. -/
def memorySafeB (k : Book) (s : State) : Step → Bool
  | .alloc _ base size .. => k.allocs.all fun b => optAllB (s.cells b) fun cell =>
      decide (cell.state = .live → b + cell.size ≤ base ∨ base + size ≤ b)
  | .access c via ev .. => usableB s c via && optB (s.cells via.loc) fun cell =>
      decide (via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧ (ev.kind.writes = true → via.write = true))
  | .free c via _ => usableB s c via && via.write
  | .quarantine c via => usableB s c via
  | .crypto c key .. => usableB s c key
  | .wrap c key dest => usableB s c key && liveB s dest
  | .erase c via => usableB s c via
  | .revoke c via => usableB s c via
  | .takeBack c via => usableB s c via
  | .persist c via => usableB s c via
  | .protect c via _ => usableB s c via
  | .ctEq _ a b _ => liveB s a && liveB s b
  | _ => true

/-- `NewestAnswer` decided. -/
def newestB (s : State) (a : Msg) : Bool :=
  decide ((s.answered.filter fun m => m.qid = a.qid).getLast? = some a)

/-- `toctouFreeAt` decided. -/
def toctouB (s : State) : Step → Bool
  | .access _ _ _ (some a) _ => newestB s a
  | .send _ _ _ _ (some a) => newestB s a
  | .grant _ _ _ (some a) => newestB s a
  | _ => true

/-- `leakFreeAt` decided. -/
def leakB (s : State) : Step → Bool
  | .endCtx c => (s.held c).all fun cap => optAllB (s.cells cap.loc) fun cell =>
      decide (cap.gen = cell.gen → cell.state ≠ .live)
  | _ => true

/-- `noDownFlowAt` decided. -/
def flowB : Step → Bool
  | .send _ m channel released .. => decide (released = true ∨ m.label ≤ channel)
  | _ => true

/-- `cryptoHygienicAt` decided. -/
def cryptoB (s : State) : Step → Bool
  | .access _ via .. => optAllB (s.cells via.loc) fun cell => decide (cell.kind ≠ .key)
  | .crypto _ key nonce purpose algoFrom _ =>
      optB (s.cells key.loc) (fun cell => decide (cell.kind = .key ∧ cell.purpose = purpose)) &&
      decide (algoFrom = none) &&
      optAllB nonce fun n => optB (s.cells n) (fun cell => decide (cell.kind = .nonce)) &&
        decide ((key.loc, s.word n) ∉ s.noncesSeen)
  | .wrap _ key _ => optB (s.cells key.loc) fun cell => decide (cell.kind = .key)
  | _ => true

/-- `erasureAt` decided on the allocations of `k`. -/
def erasureB (k : Book) (s : State) : Step → Bool
  | .switchDomain c _ => k.allocs.all fun b => optAllB (s.cells b) fun cell =>
      decide (cell.owner = s.dom c → 0 < cell.label → s.word b = 0)
  | _ => true

/-- `confinementAt` decided. -/
def confinementB (s : State) : Step → Bool
  | .grant c _ cap _ => usableB s c cap
  | _ => true

/-- `lockDisciplineAt` decided on the locks of `k`. -/
def lockB (k : Book) (s : State) : Step → Bool
  | .lockAcquire c l rank =>
      (k.lockNames.all fun l' => optAllB (s.locks l') fun h => decide (h.1 = c → h.2 < rank)) &&
      optAllB (s.locks l) fun h => decide (h.1 ≠ c)
  | .lockRelease c l => optB (s.locks l) fun h => decide (h.1 = c)
  | _ => true

/-- `askProvenanceAt` decided. -/
def askB (s : State) : Step → Bool
  | .recv _ m => decide (m.qid ∈ s.asked)
  | .ask _ qid => decide (qid ∉ s.asked)
  | _ => true

/-- `devicePhaseAt` decided. -/
def deviceB (s : State) : Step → Bool
  | .devicePhase c dev _ => (s.held c).any fun cap =>
      optB (s.cells cap.loc) (fun cell => decide (cell.kind = .device)) && decide (cap.loc = dev ∧ cap.write = true)
  | _ => true

/-- `activeOnlyAt` decided. -/
def activeB (s : State) (st : Step) : Bool :=
  match st with
  | .suspend .. | .resume .. | .stopCore .. | .crash => true
  | _ => decide (s.status st.ctx = .running)

/-- Every word of the ranges of `k` equals its durable image. -/
def consistentB (k : Book) (s : State) : Bool :=
  k.dirty.all fun rng => (List.range rng.2).all fun i => decide (s.word (rng.1 + i) = s.durable (rng.1 + i))

/-- `crashConsistentAt` decided on the ranges of `k`. -/
def crashB (k : Book) (s : State) : Step → Bool
  | .crash => consistentB k s && decide (s.unpersisted = [])
  | _ => true

/-- `ctEqDurAt` decided. -/
def ctB (d : Nat) : Step → Bool
  | .ctEq _ _ _ dur => decide (dur = d)
  | _ => true

/-- `barrierCompleteAt` decided. -/
def barrierB (s : State) : Step → Bool
  | .barrier c g => decide (c ∈ s.groupMembers g ∧ s.arrived g c = s.passed g c + 1 ∧
      ∀ c' ∈ s.groupMembers g, s.passed g c + 1 ≤ s.arrived g c')
  | .arrive c g => decide (c ∈ s.groupMembers g ∧ s.arrived g c = s.passed g c)
  | _ => true

/-- `rightsOnlyShrinkAt` decided. -/
def rightsB (s : State) : Step → Bool
  | .protect c via rights =>
      decide (∃ old ∈ s.held c, old.loc = via.loc ∧ old.gen = via.gen ∧ Nat.land rights old.rights = rights)
  | _ => true

/-- `jumpDeclaredAt` decided. -/
def jumpB (s : State) : Step → Bool
  | .jump _ t => decide (t ∈ s.declared)
  | _ => true

/-- `takeBackOrderAt` decided. -/
def takeBackB (s : State) : Step → Bool
  | .takeBack _ via => optAllB (s.cells via.loc) fun cell => decide (0 < cell.label → s.word via.loc = 0)
  | _ => true

/-- No event of `s` conflicts with the event a step adds, one of the two non-atomic. -/
def raceB (s : State) : Step → Bool
  | .access _ _ ev _ _ => s.events.all fun e =>
      !decide (e.loc = ev.loc ∧ e.ctx ≠ ev.ctx ∧ (e.kind.writes = true ∨ ev.kind.writes = true) ∧
        (e.order.atomic = false ∨ ev.order.atomic = false))
  | _ => true

/-- The domain charged by a step stays within its budget. -/
def budgetB (budget : Domain → Option Nat) (s : State) (r : Step) : Bool :=
  optAllB (budget (s.dom r.ctx)) fun b => decide ((Step.apply s r).elapsed (s.dom r.ctx) ≤ b)

/-- All per-step guarantees decided. -/
def guardB (k : Book) (d : Nat) (budget : Domain → Option Nat) (s : State) (r : Step) : Bool :=
  memorySafeB k s r && toctouB s r && leakB s r && flowB r && cryptoB s r && erasureB k s r &&
  confinementB s r && lockB k s r && askB s r && deviceB s r && activeB s r && crashB k s r &&
  ctB d r && barrierB s r && rightsB s r && jumpB s r && takeBackB s r && raceB s r && budgetB budget s r

end Gabbro.Core.Model
