module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Platform.Hardware

/-
  Noninterference over machine B, for every observer level `ℓ` (outside parties of clearance at most `ℓ`
  plus contexts in domains of level at most `ℓ`, together). It sees, with times: non-release sends up to
  `ℓ`, questions, changes to cells it can read (incl. later-read memory), words of such cells read by the
  program, handles passed to its parties, and every value/clock its contexts read. A cell is readable when
  one of its parties holds a handle to it (live cell, gen matching); timing cells shared with it are seen
  through co-resident probing. Noninterference: the observations could have happened with every secret
  (above-`ℓ` label) input zero, including timing. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What the observer sees of the program. -/
inductive Obs where
  | sent (c : Ctx) (channel qid payload : Nat)
  | asked (c : Ctx) (qid : Nat)
  | wrote (c : Ctx) (loc value : Nat)
  | created (c : Ctx) (base size gen : Nat)
  | erased (c : Ctx) (base gen : Nat)
  | ended (c : Ctx) (base gen : Nat)
  | narrowed (c : Ctx) (base gen : Nat)
  | wrapped (c : Ctx) (dest : Nat)
  | gained (d : Ctx) (h : Handle)
  | read (c : Ctx) (loc value : Nat)
  | clock (c : Ctx) (value : Nat)
  /-- A context read the word `loc` of memory an outside party at the level can read too: the party sees
      which of its lines the context touched (Flush+Reload, a coherence probe, the trap of an emulated window). -/
  | touched (c : Ctx) (loc : Nat)
  /-- A context of the program ended (by its own stop or by being forced out): low termination is observed. -/
  | ctxEnded (c : Ctx)
  /-- An undeclared party read register `r` of context `c`, value `v` (row 24): the value an
      observer without the row sees, fed into the observation like `undRead`'s word. -/
  | regRead (c r v : Nat)
  /-- A physical trace saw context `c` at `pc` go to `next` (row 26), at level zero. -/
  | physCF (c pc next : Nat)
  /-- A context of the program sent on a channel above the level: that it did, and where, is public. -/
  | sentAbove (c : Ctx) (channel : Nat)
  deriving DecidableEq

/-- What enters a run from outside the program: an answer, a write of an outside party, a crash or a fault
    of the memory from the hardware or the host, memory an outside party provides (`provided`, at the label
    the party may receive, its clearance) and a handle an outside party gives or shares to the program
    (`handed`, likewise at the party's clearance). Where the provided cell lands and which cell is handed over
    are the party's choice, so a matching run at a level below the party's clearance may not repeat them freely:
    `SecretsZero` pins them to zero there. -/
inductive Input where
  | answer (c : Ctx) (qid label payload : Nat)
  | written (d : Ctx) (loc value : Nat)
  | crash
  | fault (loc value : Nat)
  | provided (d base size gen label : Nat)
  | handed (d r base gen label : Nat) (isGrant : Bool)
  /-- The result of a comparison the program reveals: an input at every level, so what follows from it is no leak. -/
  | told (c : Ctx) (v : Nat)
  deriving DecidableEq

/-- The outside party `d` belongs to the observer at level `ℓ`. -/
def Observer (outside : Ctx → Bool) (clearance : Ctx → Nat) (ℓ d : Nat) : Prop :=
  outside d = true ∧ Flows (clearance d) ℓ

/-- The observer at level `ℓ` can read the cell `(base, gen)`: one of its parties is unconfined, or holds a
    handle to that cell at some event. -/
def Execution.ReadableCell (x : Execution) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (base gen : Nat) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' j, x.Holds d h' j ∧ h'.base = base ∧ h'.gen = gen)

/-- The observer at level `ℓ` can read the location `l`: one of its parties is unconfined, or holds a
    handle at some event to a cell whose pages contain `l` (the protection maps whole pages). -/
def Execution.ReadableLoc (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (l : Nat) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' j a size owner label kind purpose, x.Holds d h' j ∧
      x.Created a h'.base size h'.gen owner label kind purpose ∧ OnPages hw h'.base size l)

/-- The observer at level `ℓ` can read the location `l` at event `i`: one of its parties is unconfined, or holds at
    `i` a handle to a cell whose pages contain `l` (a mapping not taken back: a party keeps reading memory it
    was given after another context freed the cell and the address was used again). -/
def Execution.ReadableLocAt (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (i l : Nat) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' a size owner label kind purpose, x.Holds d h' i ∧
      x.Created a h'.base size h'.gen owner label kind purpose ∧ OnPages hw h'.base size l)

/-- The observer at level `ℓ` can read the location `l` at some event from `i` on, before any update of `l`
    since `i`: what event `i` left in the location is still there to be read when the observer comes to it. -/
def Execution.ReadableLocLaterAt (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (ℓ i l : Nat) : Prop :=
  ∃ j, i ≤ j ∧ x.ReadableLocAt hw outside conf clearance ℓ j l ∧
    ∀ k, i < k → k < j → ¬ x.Updates k l

/-- `lb` is the label of the cell containing location `l` at event `i`: the label of the youngest creation
    before `i` whose cell contains `l` and has not ended before `i`, or zero when there is none (as in
    `CellLabel`). The cell is the one holding the location then, whatever handle an access names. -/
def Execution.LocLabel (x : Execution) (i l lb : Nat) : Prop :=
  (∃ a base size gen owner kind purpose, x.Created a base size gen owner lb kind purpose ∧
      base ≤ l ∧ l < base + size ∧ a < i ∧ ¬ x.CrashBetween a i ∧
      (∀ f, x.Ends f base gen → ¬ (a < f ∧ f < i)) ∧
      ∀ a' base' size' gen' owner' lb' kind' purpose',
        x.Created a' base' size' gen' owner' lb' kind' purpose' → base' ≤ l → l < base' + size' →
        a' < i → ¬ x.CrashBetween a' i → (∀ f, x.Ends f base' gen' → ¬ (a' < f ∧ f < i)) → a' ≤ a) ∨
  ((∀ a base size gen owner lb kind purpose, x.Created a base size gen owner lb kind purpose →
      base ≤ l → l < base + size → a < i → ¬ x.CrashBetween a i →
      (∀ f, x.Ends f base gen → ¬ (a < f ∧ f < i)) → False) ∧
    lb = 0)

/-- The cell containing location `l` at event `i` has a label above `ℓ`. -/
def Execution.LocAbove (x : Execution) (i l ℓ : Nat) : Prop :=
  ∀ lb, x.LocLabel i l lb → ¬ Flows lb ℓ

open Classical in
/-- The time of event `i` in its own domain: the durations of ticks up to its tick charged to its domain
    (`domainAtDet`) when time-partitioned (`isolated`), else the wall time. -/
noncomputable def Execution.timeAt (x : Execution) (wall : List (Ctx × Nat) → Nat) (isolated : Nat → Bool) (i : Nat) :
  Nat :=
  match x.event i with
  | none => 0
  | some e =>
    let m := if e.hasTick then (((List.range x.size).filter fun j => i ≤ j ∧ ((x.event j).bind Ev.tickOf).any fun p =>
      p.1 = e.ctx).head?.map (· + 1)).getD i else i
    if isolated (x.domainAtDet e.ctx i) = false then wall (x.timelineBefore m)
    else (((List.range m).filter fun j => decide (∃ f, x.event j = some f ∧ x.domainAtDet f.ctx j = x.domainAtDet e.ctx
      i)).map x.durAt).sum

open Classical in
/-- What the observer at `ℓ` sees of an event, under the declared releases: a write is seen where the
    observer can then or later (before any update of its location) read its cell or location. -/
noncomputable def Execution.obsOf (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (chan : Nat → Nat) (ℓ i : Nat) : Option Ev → Option Obs
  | some (.send c m ch rel _) =>
    if outside c = false ∧ Flows (chan ch) ℓ then
      some (.sent c ch m.qid (if rel = true ∧ release c ch = true then 0 else m.payload))
    else if outside c = false then some (.sentAbove c ch) else none
  | some (.ask c q) => if outside c = false then some (.asked c q) else none
  | some (.access h e _ _) =>
    if outside e.ctx = false ∧ e.kind.writes = true ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        x.ReadableLocLaterAt hw outside conf clearance ℓ i e.loc) then
      some (.wrote e.ctx e.loc e.value)
    else if outside e.ctx = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        x.ReadableLocLaterAt hw outside conf clearance ℓ i e.loc) then
      some (.touched e.ctx e.loc)
    else none
  | some (.alloc c base size gen _ _ _ _ _ _ _) | some (.allocFresh c base size gen _ _ _ _ _ _ _ _) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ base gen ∨
        ∃ l, base ≤ l ∧ l < base + size ∧
          x.ReadableLocLaterAt hw outside conf clearance ℓ i l) then
      some (.created c base size gen)
    else none
  | some (.erase c h) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        ∃ l, x.Covers h l ∧ x.ReadableLocLaterAt hw outside conf clearance ℓ i l) then
      some (.erased c h.base h.gen)
    else none
  | some (.free c h _ _) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        ∃ l, x.Covers h l ∧ x.ReadableLocLaterAt hw outside conf clearance ℓ i l) then
      some (.ended c h.base h.gen)
    else none
  | some (.quarantine c h shp) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        ∃ l, x.Covers h l ∧ x.ReadableLocLaterAt hw outside conf clearance ℓ i l) then
      some (.ended c h.base h.gen)
    else none
  | some (.revoke c h shp) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        ∃ l, x.Covers h l ∧ x.ReadableLocLaterAt hw outside conf clearance ℓ i l) then
      some (.ended c h.base h.gen)
    else none
  | some (.protect c h _) =>
    if outside c = false ∧ (x.ReadableCell outside conf clearance ℓ h.base h.gen ∨
        ∃ l, x.Covers h l ∧ x.ReadableLocLaterAt hw outside conf clearance ℓ i l) then
      some (.narrowed c h.base h.gen)
    else none
  | some (.wrap c _ dest) =>
    if outside c = false ∧ x.ReadableLoc hw outside conf clearance ℓ dest then some (.wrapped c dest) else none
  | some (.grant c d h _ _) =>
    if outside c = false ∧ Observer outside clearance ℓ d then some (.gained d h) else none
  | some (.share c d h _) =>
    if outside c = false ∧ Observer outside clearance ℓ d then some (.gained d h) else none
  | some (.endCtx c shp) => if outside c = false then some (.ctxEnded c) else none
  | some (.preempt _ c _ shp) => if outside c = false then some (.ctxEnded c) else none
  | some (.undRegRead c r v) => some (.regRead c r v)
  | some (.physObsCF c pc nxt) => if ℓ = 0 then some (.physCF c pc nxt) else none
  | _ => none

open Classical in
/-- What enters the run from the outside at level `ℓ`, for one event: an answer at or below `ℓ`, a write of an
    outside party outside the cells above `ℓ`, memory an outside party provides and a handle it gives or shares
    to the program, each at the party's clearance when that flows to `ℓ`. -/
noncomputable def Execution.inputOf (x : Execution) (outside : Ctx → Bool) (clearance : Ctx → Nat) (ℓ i : Nat) :
    Option Ev → Option Input
  | some (.recv c m) => if Flows m.label ℓ then some (.answer c m.qid m.label m.payload) else none
  | some (.access _ e _ _) =>
    if outside e.ctx = true ∧ e.kind.writes = true ∧ ¬ x.LocAbove i e.loc ℓ then
      some (.written e.ctx e.loc e.value)
    else none
  | some (.alloc c base size gen _ _ _ _ _ _ _) =>
    if outside c = true ∧ Flows (clearance c) ℓ then some (.provided c base size gen (clearance c)) else none
  | some (.allocFresh c base size gen _ _ _ _ _ _ _ _) =>
    if outside c = true ∧ Flows (clearance c) ℓ then some (.provided c base size gen (clearance c)) else none
  | some (.grant c d h _ _) =>
    if outside c = true ∧ outside d = false ∧ Flows (clearance c) ℓ then
      some (.handed c d h.base h.gen (clearance c) true)
    else none
  | some (.share c d h _) =>
    if outside c = true ∧ outside d = false ∧ Flows (clearance c) ℓ then
      some (.handed c d h.base h.gen (clearance c) false)
    else none
  | some .crash => some .crash
  | some .crashWarm => some .crash
  | some (.fault l v) => some (.fault l v)
  | some (.ctEq c _ _ _ _ _ (some v)) => some (.told c v)
  | _ => none

open Classical in
/-- What the contexts of the program in domains of level at most `ℓ` see at event `i`: a value they read and
    a clock they read. -/
noncomputable def Execution.viewOf (x : Execution) (outside : Ctx → Bool) (level : Nat → Nat) (ℓ i : Nat) :
    Option Obs :=
  match x.event i with
  | some (.access _ e _ _) =>
    if outside e.ctx = false ∧ e.kind ≠ .write ∧ ∃ d, x.DomainAt e.ctx i d ∧ Flows (level d) ℓ then
      some (.read e.ctx e.loc e.value)
    else none
  | some (.clockRead c v) =>
    if outside c = false ∧ ∃ d, x.DomainAt c i d ∧ Flows (level d) ℓ then some (.clock c v) else none
  | _ => none

/-- The observations at level `ℓ` with their times, in the order of the events: what the observer outside
    the program sees (`obsOf`) and what arrives at it is timed by the wall clock, while what a context of a
    domain of the observer reads (`viewOf`) is timed in that domain, whose contexts are the observer there. -/
noncomputable def Execution.lowOutputs (x : Execution) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (chan level : Nat → Nat) (isolated : Nat → Bool) (ℓ : Nat) : List (Obs × Nat) :=
  (List.range x.size).flatMap fun i =>
    (x.obsOf hw outside conf clearance release chan ℓ i (x.event i)).toList.map (fun o => (o, x.wallAt hw.wall i)) ++
      (x.viewOf outside level ℓ i).toList.map (fun o => (o, x.timeAt hw.wall isolated i))

/-- The inputs at level `ℓ` with their times, in the order of the events: a matching run must let them
    arrive when they arrived, so it cannot hide a timing leak behind a later input. -/
noncomputable def Execution.lowInputs (x : Execution) (outside : Ctx → Bool) (clearance : Ctx → Nat) (wall : List
  (Ctx × Nat) → Nat) (isolated : Nat → Bool) (ℓ : Nat) :
    List (Input × Nat) :=
  (List.range x.size).filterMap fun i => (x.inputOf outside clearance ℓ i (x.event i)).map fun o => (o, x.wallAt wall i)

/-- Every secret at level `ℓ` is zero: the payload of every answer above `ℓ`, the value of every write of
    an outside party into a cell above `ℓ`, and the choice of every memory an outside party provides and of
    every handle it gives or shares to the program whose clearance is above `ℓ` (their base and generation
    are `0` there, so a matching run does not repeat the party's secret-dependent choice freely). -/
def Execution.SecretsZero (x : Execution) (outside : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat) : Prop :=
  (∀ i c m, x.event i = some (.recv c m) → ¬ Flows m.label ℓ → m.payload = 0) ∧
  (∀ i h e a d, x.event i = some (.access h e a d) → outside e.ctx = true → e.kind.writes = true →
    x.LocAbove i e.loc ℓ → e.value = 0) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp,
    x.event i = some (.alloc c base size gen owner label kind purpose dur ly shp) → outside c = true →
    ¬ Flows (clearance c) ℓ → base = 0 ∧ gen = 0) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp content,
    x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) →
    outside c = true → ¬ Flows (clearance c) ℓ → base = 0 ∧ gen = 0) ∧
  (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → outside c = true → outside d = false →
    ¬ Flows (clearance c) ℓ → h.base = 0 ∧ h.gen = 0) ∧
  ∀ i c d h shp, x.event i = some (.share c d h shp) → outside c = true → outside d = false →
    ¬ Flows (clearance c) ℓ → h.base = 0 ∧ h.gen = 0

/-- An allocation request as the provider sees it: the acting context, the size, the kind, the purpose,
    executability, the owner domain and the layout table. Duration and shape field are not part of it:
    values of the run, not of the request. The cell label is an instruction immediate, hence a request
    field a provider could see; it is excluded here by decision. -/
def AllocRequestId := Ctx × Nat × Nat × Nat × Bool × Nat × List (Option (Nat × Nat))

/-- The allocation requests of `x` in index order, each with its identity (`AllocRequestId`) and its
    outcome: whether the provider granted it and, when it did, the base and generation granted; a
    refusal has base and generation `0`. Grant and refusal of one request carry the same identity:
    A creation of an outside party, which takes no time of the program (`dur = 0`), is no request of it;
    executability is derived from the `CellKind` on both sides (the recorded kind on a grant,
    `CellKind.withExec kind ex` on a refusal), so `exec` outside data-to-code is inert on both. -/
def Execution.allocRequests (x : Execution) :
    List (AllocRequestId × (Bool × Nat × Nat)) :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.alloc c base size gen owner label kind purpose dur ly shp) =>
        if dur = 0 then none else some (((c, size, (match kind with
            | .data => 0 | .key => 1 | .nonce => 2 | .code => 3 | .device => 4), purpose,
          (match kind with | .code => true | _ => false), owner,
          (List.range size).map ly), (true, base, gen)))
    | some (.allocFresh c base size gen owner label kind purpose dur ly shp content) =>
        if dur = 0 then none else some (((c, size, (match kind with
            | .data => 0 | .key => 1 | .nonce => 2 | .code => 3 | .device => 4), purpose,
          (match kind with | .code => true | _ => false), owner,
          (List.range size).map ly), (true, base, gen)))
    | some (.allocFail c size label kind purpose dur ly ex owner shp) =>
        some (((c, size, (match kind with
            | .data => 0 | .key => 1 | .nonce => 2 | .code => 3 | .device => 4), purpose,
          (match kind.withExec ex with | .code => true | _ => false), owner,
          (List.range size).map ly), (false, 0, 0)))
    | _ => none

/-- The starts of contexts `x` asks for, in index order: who asks for whom in which domain, and whether it was made. -/
def Execution.spawnRequests (x : Execution) : List ((Ctx × Nat × Nat) × Bool) :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.spawn c c' d) => some ((c, c', d), true)
    | some (.spawnFail c c' d) => some ((c, c', d), false)
    | _ => none

/-- The weak exchanges of `x`, in index order: who tries each, and whether the hardware let it fail. -/
def Execution.weakExchanges (x : Execution) : List (Ctx × Bool) :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.access _ e _ _) => e.exch.join.map (e.ctx, ·)
    | _ => none

/-- Two histories of requests with their answers: after the same requests the same request has the same answer. -/
def AnswersByHistory {α β : Type} (h h' : List (α × β)) : Prop :=
  ∀ (l l' r r' : List (α × β)) (a b : α × β), h = l ++ a :: r → h' = l' ++ b :: r' →
    (l ++ [a]).map Prod.fst = (l' ++ [b]).map Prod.fst → a.2 = b.2

/-- The provider is a function of the request history: if two runs make the same sequence of request
    identities (all contexts, in index order) up to and including one request, the provider answers
    that request the same in both (grant or refusal, base and generation). An extra request before it
    changes the history sequence, so the answer after such an insertion is not pinned. The same holds of the
    starts of contexts, over the history of starts, and of the weak exchanges the hardware lets fail. -/
def Execution.SameAllocatorChoices (x x' : Execution) : Prop :=
  AnswersByHistory x.allocRequests x'.allocRequests ∧ AnswersByHistory x.spawnRequests x'.spawnRequests ∧
    AnswersByHistory x.weakExchanges x'.weakExchanges

/-- The first `j` events of `x`, with its relations restricted to them. -/
def Execution.truncate (x : Execution) (j : Nat) : Execution := { x with size := j }

open Classical in
/-- What a scheduler sees of `x` over `E`: changes of the contexts that can add an event, with the times the
    observer at `ℓ` sees, as `sharedSeen` counts timing-cell changes; stretches with no change are single entries. -/
noncomputable def Execution.enabledChangesB (x : Execution) (E : Execution → Prop) (outside : Ctx → Bool) (wall : List
  (Ctx × Nat) → Nat) (isolated : Nat → Bool) (level : Nat → Nat) (ℓ : Nat) : List ((Ctx → Prop) × Nat) :=
  changesB ((List.range (x.size + 1)).map fun j => ((fun c => outside c = false ∧ EnabledB E (x.truncate j) c),
    x.obsTime wall isolated level ℓ j))

/-- The comparison results `x` reveals, in order. -/
def Execution.toldBits (x : Execution) : List Nat :=
  (List.range x.size).filterMap fun i => match x.event i with
    | some (.ctEq _ _ _ _ _ _ told) => told
    | _ => none

/-- `E` is noninterferent at `ℓ`: every execution is matched by a secret-free one with the same timed inputs,
    touches, transient starts, observations, shared cells and enabled changes, with no event-count condition;
    every extension of an execution is matched by a secret-free extension of its match, and conversely while the
    match reveals nothing more. The secret-free ones are of `E'`, where the results of revealed comparisons are free
    and, as inputs, the same: the observer learns nothing but them (`E'` is `E` for a program that reveals none). -/
def NoninterferentAt (E E' : Execution → Prop) (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (release : Ctx → Nat → Bool) (chan level : Nat → Nat) (isolated shared : Nat → Bool)
    (wall : List (Ctx × Nat) → Nat) (ℓ : Nat) : Prop :=
  ∀ x, E x → ∃ x', E' x' ∧ x'.SecretsZero outside clearance ℓ ∧ x'.SameAllocatorChoices x ∧
    x'.lowInputs outside clearance wall isolated ℓ = x.lowInputs outside clearance wall
    isolated ℓ ∧ x'.noiseList = x.noiseList ∧
    x'.lowOutputs hw outside conf clearance release chan level isolated ℓ =
      x.lowOutputs hw outside conf clearance release chan level isolated ℓ ∧
    x'.sharedSeen shared wall = x.sharedSeen shared wall ∧ x'.enabledChangesB E' outside wall isolated level ℓ =
      x.enabledChangesB E outside wall isolated level ℓ ∧
    (∀ z, E z → x.Extends z → ∃ z', E' z' ∧ x'.Extends z' ∧ z'.SecretsZero outside clearance ℓ ∧
      z'.SameAllocatorChoices z ∧
      z'.lowInputs outside clearance wall isolated
      ℓ = z.lowInputs outside clearance wall isolated ℓ ∧ z'.noiseList = z.noiseList ∧
      z'.lowOutputs hw outside conf clearance release chan level isolated ℓ =
        z.lowOutputs hw outside conf clearance release chan level isolated ℓ ∧
      z'.sharedSeen shared wall = z.sharedSeen shared wall ∧ z'.enabledChangesB E' outside wall isolated level ℓ =
        z.enabledChangesB E outside wall isolated level ℓ) ∧
    (∀ z', E' z' → x'.Extends z' → z'.toldBits = x'.toldBits → ∃ z, E z ∧ x.Extends z ∧ z'.SameAllocatorChoices z ∧
      z'.lowInputs outside clearance wall isolated ℓ = z.lowInputs outside clearance
      wall isolated ℓ ∧ z'.noiseList = z.noiseList ∧
      z'.lowOutputs hw outside conf clearance release chan level isolated ℓ =
        z.lowOutputs hw outside conf clearance release chan level isolated ℓ ∧
      z'.sharedSeen shared wall = z.sharedSeen shared wall ∧ z'.enabledChangesB E' outside wall isolated level ℓ =
        z.enabledChangesB E outside wall isolated level ℓ)

/-- Releases are declared: every send marked as a release goes on a channel on which its context may release, and
    between two crashes a context reveals the results of at most `reveal c` comparisons. -/
def Execution.ReleasesDeclared (x : Execution) (release : Ctx → Nat → Bool) (reveal : Ctx → Nat) : Prop :=
  (∀ i c m ch a, x.event i = some (.send c m ch true a) → release c ch = true) ∧
  ∀ c i j, (∀ k, i ≤ k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
    ((List.range x.size).countP fun k => decide (i ≤ k ∧ k < j) && (x.event k).any fun e => match e with
      | .ctEq c' _ _ _ _ _ (some _) => c' == c
      | _ => false) ≤ reveal c

end Gabbro.Core.Axiomatic
