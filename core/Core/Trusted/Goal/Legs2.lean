module
public import Core.Trusted.Goal.Legs
public import Core.Trusted.Platform.Start
@[expose] public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The code of program `p`: its elaboration, with declared devices placed by the trusted base. -/
def CodeModel.code (M : CodeModel) (p : String) : Code :=
  Gabbro.Core.LibAB.withDevices (M.elaborate p) (deviceBaseOfText p) (devicesOfText p)
/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p
/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p
/-- The catalogue rows program `p` selects: exactly the rows its text selects (`rowsOfText`), nothing
    added beyond the text's own selection syntax — `declare constTime n` selects row `32 * n + 6`, and a
    text with no `declare os` selects host contract `0` (`osOfText`), the generic contract, by omission.
    What an accepted text must select is stated in `GabbroGoal`: row `7` (`reliableCompute`) always, row
    `18` (`imageIntact`) always, row `19` (`fair`) always, row `3` (`reliable`) without a fault envelope, row `17` (`freshRandom`)
    with a declared random question or guessing bound, rows `5`, `10`, `12`, `15` and `23` (`crypto`)
    with a keyed operation or a key allocation, rows `5`, `12`, `15` with a secret (a label above zero,
    a declared random, privacy or guessing bound, a labelled allocation or a constant-time comparison),
    row `32 * c` for every declared outside party `c`, and rows `13`, `21`, `22` with a declared device
    or outside party, and row `20` (`authenticLink`) with a declared session — so no deployment premise hides outside the text, and the `faults = false`
    hypotheses of the legs follow from the selected rows only without a fault envelope. -/
noncomputable def CodeModel.rowsOf (M : CodeModel) (p : String) : List Nat :=
  rowsOfText p
/-- The selected rows hold of `h`, and its blind host matches the selected host contract. -/
def CodeModel.rowsHold (M : CodeModel) (p : String) (h : Hw) : Prop :=
  (∀ i ∈ M.rowsOf p, (catalogue i).holds h) ∧ h.PlatformOk ∧
    h.blindHost = ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false
/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h
/-- The reference state program `p` starts in: its starting domains and the durable region its text declares. -/
def CodeModel.start (M : CodeModel) (p : String) : State := State.empty (M.initDom p) (durableOfText p)
/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p) (durableOfText p)
/-- Every declared entry is usable: below the device base, distinct, at an instruction, a form start. -/
def CodeModel.EntryBound (M : CodeModel) (p : String) : Prop :=
  (∀ c l, (c, l) ∈ entriesOfText p → (M.decl p).device c = false →
    (M.code p).entry c = addrOfText p l ∧ addrOfText p l < deviceBaseOfText p ∧
      (M.code p).instr (addrOfText p l) ≠ none) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ →
    addrOfText p l₁ ≠ addrOfText p l₂) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).entry c < deviceBaseOfText p) ∧
  (∀ c, (M.decl p).device c = false → (∀ l, (c, l) ∉ entriesOfText p) →
    (M.code p).entry c = addrOfText p (headerLen p)) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).instr ((M.code p).entry c) ≠ none) ∧
  (∀ c l, (c, l) ∈ entriesOfText p → l ∈ M.srules.formStartLines p) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ →
    ((S.formStarts M.srules.template 0 0 (M.srules.forms p)).find? fun f => f.1 == l₁).map Prod.snd ≠
    ((S.formStarts M.srules.template 0 0 (M.srules.forms p)).find? fun f => f.1 == l₂).map Prod.snd)
/-- The executions of B of program `p` under `h`, with its durable region, answers labelled as its text
    declares (payloads words, as in A's `OutsideStep`) and outside writes words. -/
def CodeModel.execsB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.initDom p) x ∧ x.durRegion = durableOfText p ∧
    (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
    (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
    (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
    ∀ i c base size gen owner label kind purpose dur ly shp, x.event i = some (.alloc c base size gen owner label kind
      purpose dur ly shp) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c ∧
    (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c) ∧
    ∀ i c d h shp, x.event i = some (.share c d h shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c
/-- The runs of A of program `p` under hardware choice `h`, each read event by event as an execution. -/
def CodeModel.execsA (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    x = Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p)
/-- The runs of A of program `p` from a free start `⟨s, ctl, fun _ => 0, []⟩`, read event by
    event as executions starting from `s` (its free durable contents seed the reading). -/
def CodeModel.execsAFrom (M : CodeModel) (p : String) (h : Hw) (s : State) (ctl : Ctx → Ctl) :
    Execution → Prop := fun x =>
  ∃ es u, ReachesBy (M.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u ∧
    x = Execution.ofList (AB.readRun s [] (emitted CEv.emit es)) (M.initDom p) (durableOfText p)
/-- An execution of `code` in B whose program contexts start from the given entry controls
    `t0` instead of `TCtl.init`: `ExecutionOf` with `Thread … (t0 c)`. The crash restarts
    inside `Thread` and the durable seed of `ReadValue` still start from the empty start;
    `execsBFrom` below carries that restriction by name. -/
def ExecutionOfFrom (code : Code) (hw : Hw) (outside device : Ctx → Bool) (dom0 : Ctx → Nat)
    (t0 : Ctx → TCtl) (x : Execution) : Prop :=
  x.WellFormed ∧ x.domain0 = dom0 ∧ Runtime x ∧
    (∀ i l v, x.event i = some (.fault l v) → hw.faults = true) ∧
  (∀ i, x.event i = some .crash → hw.crashes = true) ∧ (hw.mca = true → x.MultiCopyAtomic outside) ∧
  (∀ i cell w, x.event i = some (.noise cell w) → hw.outsideTouches cell = true) ∧
  (∀ i l, x.event i = some (.writeBack l) → hw.crashes = true) ∧
  (∀ i l, x.event i = some (.drainDev l) → hw.dmaCoherent = false) ∧
  (∀ i h e, x.event i = some (.devWrite h e) → hw.dmaCoherent = false) ∧
  (∀ c, ∃ evs, x.EventsOf c evs ∧
    (outside c = false → Thread x code hw c (t0 c) evs ∧
      (c ≠ 0 → ∀ p ∈ evs, p.2 ≠ .crash → ∃ s c₀ d, x.event s = some (.spawn c₀ c d) ∧ Hb x s p.1 ∧
        ¬ x.CrashBetween s p.1) ∧
      (∀ j c₀ hs, x.event j = some (.preempt c₀ c hs) → ∀ p ∈ evs, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧ x.event k = some .crash) ∧
      ∀ j c₀ hs, x.event j = some (.preempt c₀ c hs) → ∀ p ∈ evs, p.1 < j →
        (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ ∃ pc r v h, p.2 = .glitch c pc r v h) ∧
    (outside c = true → ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ (∃ h e, p.2 = .access h e none 0 ∧
      (e.kind = .write ∨ e.kind = .read) ∧ e.order = .rlx ∧ e.label = 0 ∧
        (hw.confined c = true → x.Holds c h p.1 ∧ (e.kind = .write → h.write = true) ∧
        ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ r c' h',
          r < p.1 ∧ x.event r = some (.revoke c' h') ∧ h'.base = h.base ∧ h'.gen = h.gen ∧
          ∀ f, r < f → f < p.1 → x.event f ≠ some (.flushDev c h.base h.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∧
          OnPages hw h.base size e.loc ∧
          ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) →
            h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
      (∃ h e, p.2 = .devWrite h e ∧ e.kind = .write ∧ hw.dmaCoherent = false ∧ e.order = .rlx ∧
        e.label = 0 ∧
        (hw.confined c = true → x.Holds c h p.1 ∧ h.write = true ∧
        ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ r c' h',
          r < p.1 ∧ x.event r = some (.revoke c' h') ∧ h'.base = h.base ∧ h'.gen = h.gen ∧
          ∀ f, r < f → f < p.1 → x.event f ≠ some (.flushDev c h.base h.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∧
          OnPages hw h.base size e.loc ∧
          ((∀ r c' h', r < p.1 → x.event r = some (.revoke c' h') → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) →
            h.base ≤ e.loc → e.loc < h.base + size → ly (e.loc - h.base) = some (e.ty, e.width)))) ∨
        p.2 = .crash ∨
      (∃ base size gen owner label purpose,
        p.2 = .alloc c base size gen owner label .data purpose 0 (rawLayout size) label ∧
        (∀ b n, x.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
        0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = ((x.cellsAt p.1 base).elim 0 fun c => c.2.1 + 1)) ∨
      (∃ d h shp, p.2 = .grant c d h none shp ∧ outside d = false ∧ device d = false ∧ x.Holds c h p.1 ∧
        x.LiveAt p.1 h.base h.gen) ∨
      (∃ d h shp, p.2 = .share c d h shp ∧ outside d = false ∧ device d = false ∧ x.Holds c h p.1 ∧
        x.LiveAt p.1 h.base h.gen) ∨
      (∃ c' hs, p.2 = .preempt c c' hs ∧ outside c' = false ∧ hw.noSignals = false) ∨
      (∃ l g, p.2 = .flushDev c l g))) ∧
  x.handoff = canonicalHandoff x.event
/-- The executions of B of program `p` from free entry controls `t0`: `ExecutionOfFrom` with
    its durable region and the `execsB` pinning clauses. The start controls are admissible
    (`AdmissibleTCtl`); the durable seed of a first read is still the zero word, as in
    `ExecutionOf` — the start-image parameter is open work, named here. -/
def CodeModel.execsBFrom (M : CodeModel) (p : String) (h : Hw) (t0 : Ctx → TCtl) :
    Execution → Prop := fun x =>
  ExecutionOfFrom (M.code p) h (M.decl p).outside (M.decl p).device (M.initDom p) t0 x ∧
    x.durRegion = durableOfText p ∧ AdmissibleTCtl (M.code p) t0 ∧
    (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
    (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
    (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
    ∀ i c base size gen owner label kind purpose dur ly shp, x.event i = some (.alloc c base size gen owner label kind
      purpose dur ly shp) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c ∧
    (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c) ∧
    ∀ i c d h shp, x.event i = some (.share c d h shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c
/-- The set of executions `E` of program `p` is noninterferent at observer level `ℓ` under the declared
    outside parties, clearances, releases and domain levels and the confinement of the hardware choice `h`. -/
def CodeModel.Secure (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (E : Execution → Prop) : Prop :=
  NoninterferentAt E h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level
    h.isolated h.outsideTouches h.wall ℓ
/-- The run of A of program `p` along the trace `tr`, read event by event as an execution. -/
def CodeModel.readOf (M : CodeModel) (p : String) (tr : List (Option CEv × CSys)) : Execution :=
  Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p)
    (durableOfText p)
/-- Noninterference over A at `ℓ`: every extension of the given trace is matched by a secret-free
    extension of the secret-free trace (the first direction below); in the converse direction an extension
    of the secret-free trace is answered by an extension of the given trace, which need not itself be
    secret-free, so that direction asks for no `SecretsZero` of the answering trace. -/
def CodeModel.SecureA (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) : Prop :=
  ∀ tr, Trace (M.step p h) (M.init p) tr → ∃ tr', Trace (M.step p h) (M.init p) tr' ∧
    (M.readOf p tr').SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧
    (M.readOf p tr').SameAllocatorChoices (M.readOf p tr) ∧
    (M.readOf p tr').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
      (M.readOf p tr).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ ∧
    noiseOf tr' = noiseOf tr ∧
    (M.readOf p tr').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ =
      (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr ∧
    enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr' = enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr ∧
    (∀ z, Trace (M.step p h) (M.init p) z → (∃ suf, tr ++ suf = z) → ∃ z', Trace (M.step p h) (M.init p) z' ∧ (∃ suf',
      tr' ++ suf' = z') ∧
      (M.readOf p z').SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧
      (M.readOf p z').SameAllocatorChoices (M.readOf p z) ∧
      (M.readOf p z').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
        (M.readOf p z).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ ∧
      noiseOf z' = noiseOf z ∧
      (M.readOf p z').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl
        p).level h.isolated ℓ = (M.readOf p z).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl
        p).release (M.decl p).level h.isolated ℓ ∧
      sharedSeen h z' = sharedSeen h z ∧ enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ z' = enabledChanges (M.code
        p) (M.decl p) h (M.init p) ℓ z) ∧
    (∀ z', Trace (M.step p h) (M.init p) z' → (∃ suf', tr' ++ suf' = z') → ∃ z, Trace (M.step p h) (M.init p) z ∧ (∃
      suf, tr ++ suf = z) ∧ (M.readOf p z').SameAllocatorChoices (M.readOf p z) ∧
      (M.readOf p z').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
        (M.readOf p z).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ ∧
      noiseOf z' = noiseOf z ∧
      (M.readOf p z').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl
        p).level h.isolated ℓ = (M.readOf p z).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl
        p).release (M.decl p).level h.isolated ℓ ∧
      sharedSeen h z' = sharedSeen h z ∧ enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ z' = enabledChanges (M.code
        p) (M.decl p) h (M.init p) ℓ z)
/-- What the observer at `ℓ` sees of an A run: timed observations, shared timing cells, enabled changes, inputs. -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  ((M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level
    h.isolated ℓ, sharedSeen h tr, enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr, (M.readOf p tr).lowInputs
    (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ)
/-- What the observer at `ℓ` sees of a B chain: timed observations, shared timing cells, enabled changes, inputs. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  ((lastExec (M.initDom p) hs).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated ℓ, (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall, enabledChangesB
    (M.execsB p h) (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs, (lastExec (M.initDom p) hs).lowInputs (M.decl
    p).outside (M.decl p).clearance h.wall h.isolated ℓ)
/-- The contexts program `p` declares as devices: their liveness is the device's named assumption. -/
def deviceCtx (p : String) (c : Ctx) : Bool := (devicesOfText p).any fun dv => dv.2.1 == c
/-- The guarantees of the A run taking `es`. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) hw ∧
    RunGuaranteesExtra (M.start p) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } (M.start p)
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside (M.start p) (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) (M.start p) (emitted CEv.emit es)
/-- The guarantees of the A run taking `es`, from a start state `s` other than the model's own
    empty start: every catalogue-conformant start at the text's declared domains and durable
    region, with the durable contents it holds there. -/
def CodeModel.AGuaranteesFrom (M : CodeModel) (p : String) (hw : Hw) (s : State) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) s (emitted CEv.emit es) hw ∧
    RunGuaranteesExtra s (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) s (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } s
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside s (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) s (emitted CEv.emit es)
/-- The guarantees of the B execution `x` of program `p`. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : Prop :=
  Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover (M.decl p).outside ∧ MemoryWithin x (M.decl
    p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x hw (M.decl p).outside (M.decl p).clearance ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release ∧ Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (fun c => (M.decl p).outside c || deviceCtx p c)
      ∧ AskOnce x ∧ SpawnsConfined x (M.decl p).device ∧
    LockRanked x ∧ ErasesOrdered x ∧ CrashScoped x (M.decl p).outside (durableOfText p) ∧
    x.SwitchesDeclared (M.decl p).switches
/-- The legs of A for program `p` along the events `es`, one by one. -/
def CodeModel.AList (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : List Prop :=
  let i := M.start p
  let r := emitted CEv.emit es
  let d := M.decl p
  [MemorySafe i r, ToctouFree i r, LeakFree i r, Gabbro.Core.Ref.NoDownFlow i r, CryptoHygienic i r,
   Gabbro.Core.Ref.Erasure d.outside i r, Confinement i r, Gabbro.Core.Ref.LockDiscipline i r,
   Gabbro.Core.Ref.AskProvenance i r, Gabbro.Core.Ref.ConstTime d.constDuration i r,
   Gabbro.Core.Ref.RaceFree i r, Gabbro.Core.Ref.BudgetsMet d.budget i r, Gabbro.Core.Ref.Required i r,
   Gabbro.Core.Ref.CrashConsistent d i r, CrashImages d i r, ClausesHold i r, BoundsMet d i r, Faithful i r,
   Gabbro.Core.Ref.OutsideCleared d hw i r, DisjointRun i r, LockExclusiveRun r, TypedRun i r, AskOnceRun i r,
   SpawnOnceRun i r, StoresWithinLabelRun i r, SharesConfinedRun i r, ReadsFromRealRun i r,
   ReleasesDeclared d i r, Gabbro.Core.Axiomatic.ProtocolsKept d.protocol r, Gabbro.Core.Ref.ReachKept { d with
     outside := fun c => d.outside c || deviceCtx p c } i r,
   Gabbro.Core.Ref.CrashScoped (durableOfText p) d.outside i r, Gabbro.Core.Ref.SwitchesDeclared d i r]
/-- Legs of A holding by construction: `9, 17, 19, 20, 26` (newest-answer is not among them). -/
def aBuiltIn : List Nat := [9, 17, 19, 20, 26]
/-- Legs of B holding by `ExecutionOf`: `0, 3, 10, 17, 18`. -/
def bBuiltIn : List Nat := [0, 3, 10, 17, 18]
/-- The legs of B for program `p` on the execution `x`, one by one. -/
def CodeModel.BList (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : List Prop :=
  let d := M.decl p
  GuaranteeList x d.constDuration d.budget d.recover d.outside ++
  [MemoryWithin x d.memLimit, StoresWithinLabel x, ClausesKept x,
    Gabbro.Core.Axiomatic.OutsideCleared x hw d.outside d.clearance, SharesConfined x,
    HoldWithin x d.holdLimit, x.ReleasesDeclared d.release, Typed x, x.ProtocolsKept d.protocol,
    x.ReachKept d.reach (fun c => d.outside c || deviceCtx p c), AskOnce x, SpawnsConfined x d.device,
    LockRanked x, ErasesOrdered x,
    Gabbro.Core.Axiomatic.CrashScoped x d.outside (durableOfText p), x.SwitchesDeclared d.switches]
/-- Progress on an infinite run with finitely many faults and crashes. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ (∀ c pc r v cap, label m ≠ some (.glitch c pc r v
    cap)) ∧ label m ≠ some (.env .crash)) →
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → deviceCtx p c = false →
    (state n).ref.ended c = false → ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) (deviceCtx p) (M.decl p).outside state label m c
      ∨
      (state m).ref.ended c = true ∨ ∃ t, n ≤ t ∧ t ≤ m ∧ label t = some (.env .crash))
/-- Every reached, started, unended non-device context waits or synchronises, crash- and fault-free. -/
def CodeModel.Continues (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ es u c, ReachesBy (M.step p h) (M.init p) es u → u.ref.started c = true → (M.decl p).outside c = false →
    deviceCtx p c = false → u.ref.ended c = false → Waiting (M.code p) (deviceCtx p) u c ∨ ∃ es' u' r v d cell w rd t,
      ReachesBy (M.step p h) u es' u' ∧ some (.env .crash) ∉ es' ∧ (∀ l v, some (.env (.fault l v)) ∉ es') ∧
      (∀ c' pc r' v' cap, some (.glitch c' pc r' v' cap) ∉ es') ∧ M.step p h u' (some (.act c (some r) v d cell w rd)) t
        ∧
      r.synchronizes (fun d => (M.decl p).outside d && !deviceCtx p d) = true ∧ r.givesFresh u'.ref
/-- A reference step without duration and the indices of other events it names (the ideal run reorders). -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec shp => .alloc c base size label kind purpose 0 layout exec shp
  | .allocFail c size label kind purpose _ layout exec => .allocFail c size label kind purpose 0 layout exec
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
  | .act _ (some (.alloc ..)) .. | .act _ (some (.allocFail ..)) .. | .act _ (some (.free ..)) .. => true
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
  | .free _ via _ _ | .erase _ via | .persist _ via | .quarantine _ via | .revoke _ via | .protect _ via
    | .grant _ _ via _ _ | .share _ _ via _ => via.loc ≤ a
  | .access _ _ ev _ _ => ev.loc == a
  | .crypto _ key nonce .. => key.loc ≤ a || (match nonce with | some l => l == a | none => false)
  | .wrap _ key dest => key.loc ≤ a || dest == a
  | .ctEq _ x y _ => x.loc == a || y.loc == a
  | .fault l _ => l == a
  | .writeBack l => l == a
  | .endCtx _ | .preempt _ _ | .spec .. | .switchDomain .. => true
  | _ => false
/-- A reference step of another context writes memory, ends a cell or spawns a context
    (whose domain a probe reads). -/
def Step.writesOrEnds : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes
  | .alloc .. | .free .. | .erase .. | .persist .. | .quarantine .. | .revoke .. | .protect ..
    | .grant .. | .share .. | .crypto .. | .wrap .. | .endCtx _ | .preempt .. | .spawn .. => true
  | _ => false
/-- A step `x` changes the state machine A's transient run `e` reads. -/
def probeTouchesA : CEv → CEv → Bool
  | .spec c _ _ cell _ _ _, .act c' (some r) .. => c' == c || Step.writesOrEnds r
  | .spec c _ _ cell _ _ _, .act c' none .. => c' == c
  | .spec c _ _ cell _ _ _, .env r => match r with
    | .recv c' _ => c' == c
    | .grant _ d _ _ _ => d == c
    | .share _ d _ _ => d == c
    | .fault .. | .writeBack _ | .access _ _ _ _ _ | .alloc .. | .crash => true
    | _ => false
  | .spec _ _ _ cell _ _ _, .spec _ _ _ cell' _ _ _ => cell == cell'
  | .spec c _ _ cell _ _ _, .glitch d .. => d == c
  | .spec _ _ _ cell _ _ _, .noise cell' _ => cell == cell'
  | _, _ => true
open Classical in
/-- The index in `lb` of the entry `la[i]` holds, for renumbering a stale read between two equivalent
    states whose bypass lists are permutations of each other. -/
noncomputable def staleIdx (la lb : List (Ctx × Loc × Nat × Bool)) (i : Nat) : Nat :=
  if h : ∃ j, lb[j]? = la[i]? then Classical.choose h else i
/-- A transient choice with its stale index renumbered from bypass list `la` to `lb`. -/
noncomputable def renumberChoice (la lb : List (Ctx × Loc × Nat × Bool)) : TChoice → TChoice
  | .stale i => .stale (staleIdx la lb i)
  | .step => .step | .pass => .pass
  | .redirect pc => .redirect pc | .forward i => .forward i
  | .alloc base => .alloc base | .current a => .current a
/-- `e'` is `e` transported from bypass list `la` to `lb`. -/
def transportCEv (la lb : List (Ctx × Loc × Nat × Bool)) (e e' : CEv) : Prop :=
  CEv.untimed e = CEv.untimed e' ∨ ∃ c pc n cell w sc sc' ds, e = .spec c pc n cell w sc ds ∧
    e' = .spec c pc n cell w sc' ds ∧ sc' = sc.map (renumberChoice la lb)
/-- Transport of an optional code label between two bypass lists. -/
def transportOptCEv (la lb : List (Ctx × Loc × Nat × Bool)) : Option CEv → Option CEv → Prop
  | none, none => True
  | none, some e' => False
  | some e, none => False
  | some e, some e' => transportCEv la lb e e'
/-- Two reference states agree on every field a later step depends on; history lists as multisets. -/
def coreEquivState (a b : State) : Prop :=
  a.cells = b.cells ∧ a.word = b.word ∧ a.durable = b.durable ∧ a.held = b.held ∧ a.dom = b.dom ∧
  a.startDom = b.startDom ∧ a.ended = b.ended ∧ a.started = b.started ∧ a.elapsed = b.elapsed ∧
  a.archElapsed = b.archElapsed ∧
  a.locks = b.locks ∧ a.lockRank = b.lockRank ∧ a.acquiredAt = b.acquiredAt ∧ a.acquiredDom = b.acquiredDom ∧
  a.nextTicket = b.nextTicket ∧ a.serving = b.serving ∧ a.ticket = b.ticket ∧ a.durRegion = b.durRegion ∧
  a.creator = b.creator ∧ a.spawner = b.spawner ∧ a.received = b.received ∧
  a.prompted = b.prompted ∧ a.asked = b.asked ∧ a.askedBy = b.askedBy ∧ a.marked = b.marked ∧
  (a.events.map fun ev => { ev with rf := none }).Perm (b.events.map fun ev => { ev with rf := none }) ∧
  a.noncesSeen.Perm b.noncesSeen ∧ a.keysUsed.Perm b.keysUsed ∧ a.keysOnce.Perm b.keysOnce ∧
  a.written.Perm b.written ∧ a.dirty.Perm b.dirty ∧ a.secretWrites.Perm b.secretWrites ∧
  a.bypass.Perm b.bypass ∧ a.sinceStart.Perm b.sinceStart ∧ a.revoked.Perm b.revoked ∧
  a.sharedCells.Perm b.sharedCells ∧ a.forced.Perm b.forced ∧ a.shapeLab = b.shapeLab ∧
  a.devPending = b.devPending ∧ a.devCache.Perm b.devCache ∧ a.capCtxs.Perm b.capCtxs
/-- Two code states agree on the core, controls and timing cells; timeline as a multiset. -/
def coreEquivCSys (a b : CSys) : Prop :=
  coreEquivState a.ref b.ref ∧ a.ctl = b.ctl ∧ a.uarch = b.uarch ∧ a.timeline.Perm b.timeline
/-- `c` has an open unit in `s`: a silent step of `c` stands there, so a visible step is behind it. -/
def openUnitA (code : Code) (decl : Decl) (hw : Hw) (s : CSys) (c : Nat) : Prop :=
  ∃ (e' : Option CEv) (w : List (Nat × Nat) → Nat) (v : CSys),
    CStep code decl { hw with isolated := fun _ => false, wall := w } s e' v ∧
      ∃ r vis d cell wt rd, e' = some (.act c r vis d cell wt rd) ∧
        (vis || readsOthers code s (.act c r vis d cell wt rd)) = false
/-- Instruction `i` reads an answer `c` received (a `take`, or an effect citing one). -/
def Instr.readsReceived : Instr → Bool
  | .take .. => true
  | .store _ _ _ _ _ _ (some _) => true
  | .send _ _ _ _ _ (some _) => true
  | .grant _ _ (some _) => true
  | .crypto _ _ _ (some _) => true
  | _ => false
/-- From `pc`, over successors (`Instr.succs`) and the transient fall-through of a `jump`,
    an instruction reading an answer is reachable. -/
inductive InstrReachReads (code : Code) : Nat → Prop where
  | here {pc : Nat} {i : Instr} : code.instr pc = some i → Instr.readsReceived i = true →
      InstrReachReads code pc
  | step {pc q : Nat} {i : Instr} : code.instr pc = some i → q ∈ i.succs pc →
      InstrReachReads code q → InstrReachReads code pc
  | stepT {pc t : Nat} : code.instr pc = some (.jump t) → InstrReachReads code (pc + 1) →
      InstrReachReads code pc
open Classical in
/-- Noise, a write-back, and an answer that stands inside `c`'s open unit over A. An answer may
    stand inside only when `c` has an open unit, received none this start (`received` holds no
    answer for `c`, which a crash clears) and took none this start (`taken` is zero in every
    register, which a crash resets), and no instruction reading an answer is reachable from its
    current address. Over B the past condition is weaker (no event of `c` since the last crash
    reads an answer; an unread arrival already standing there does not bar a further one): B
    separates an instruction's effect, tick and touch into events, so an environment event between
    them can stand inside the unit only as a middle step, whereas over A it falls between atomic
    steps and the stricter past condition is met by splitting the unit around it. -/
noncomputable def midACan (code : Code) (decl : Decl) (hw : Hw) (s : CSys)
    (l : Option (CEv × Bool)) (c : Nat) : Bool :=
  match l with
  | some (.noise _ _, _) => decide (openUnitA code decl hw s c)
  | some (.env (.writeBack _), _) => decide (openUnitA code decl hw s c)
  | some (.env (.recv c' _), _) => decide (c' = c ∧ openUnitA code decl hw s c ∧
      ¬ InstrReachReads code (s.ctl c).pc ∧ (∀ r, (s.ctl c).taken r = 0) ∧
      (s.ref.received.filter fun m => decide (m.1 = c)).length = 0)
  | _ => false
/-- The implementation machine of `(code, decl, hw)` for the ideal construction. -/
noncomputable def implOf (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv × Bool
  step u e v := ∃ e' w, CStep code decl { hw with isolated := fun _ => false, wall := w } u e' v ∧
    e = e'.map fun x => (CEv.untimed x, readsOthers code u x)
  actor := fun _ e => match e with
    | some (.act c .., _) => some c
    | _ => none
  visible e := match e with
    | some (.act _ (some (.preempt ..)) .., _) => true
    | some (.act _ _ v _ _ _ _, b) => v || b
    | some (.env (.fault ..), _) => false
    | some (.env _, _) => true
    | some (.spec .., _) => false
    | some (.noise _ _, _) => true
    | some (.glitch .., _) => false
    | none => false
  error e := match e with
    | some (.env (.fault ..), _) | some (.glitch .., _) => true
    | _ => false
  probe e := match e with
    | some (.spec c .., _) => some c
    | _ => none
  equiv a b := coreEquivCSys a b ∧
    (∀ (e' : Option CEv) (u : CSys), (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e' u) →
      ∃ e'' v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e'' v) ∧
        transportOptCEv a.ref.bypass b.ref.bypass e' e'' ∧ coreEquivCSys v u) ∧
    (∀ (e' : Option CEv) (u : CSys), (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e' u) →
      ∃ e'' v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e'' v) ∧
        transportOptCEv b.ref.bypass a.ref.bypass e' e'' ∧ coreEquivCSys v u)
  labelEq a b l l' := match l, l' with
    | some (e, vb), some (e', vb') => vb = vb' ∧ transportCEv a.ref.bypass b.ref.bypass e e'
    | none, none => True
    | none, some p => False
    | some p, none => False
  faultLoc e := match e with
    | some (.env (.fault l _), _) => some l
    | _ => none
  touches e a := match e with
    | some (.act _ (some r) .., _) => Step.touchesAt r a
    | some (.env r, _) => Step.touchesAt r a
    | some (.spec .., _) => true
    | _ => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => probeTouchesA pe xe
    | _, _ => true
  strikes e := match e with
    | some (.glitch c .., _) => some c
    | _ => none
  forces := fun e => match e with
    | some (.act _ (some (.preempt _ c')) .., _) => some c'
    | _ => none
  endsAll e := match e with
    | some (.env .crash, _) => true
    | _ => false
  midCan := midACan code decl hw
/-- The implementation machine of program `p` as the ideal construction reads it (`implOf`). -/
noncomputable def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl := implOf (M.code p) (M.decl p) h
end Gabbro.Core.Goal
