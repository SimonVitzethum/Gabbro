module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Ref.Reach

/-
  Infinite runs of machine A and the fairness of hardware and host. At every step a context acts, the outside acts, or
  nothing happens; a run that waits forever while nothing can act is a run (a deadlock is not hidden behind a crash). A
  context is enabled in a state when it can act there. Hardware and host are fair (`FairRun` below). Fairness says
  nothing about the outside: it answers, writes and crashes as it likes, only it cannot keep an enabled context from
  acting forever. A context advances when it takes a synchronising step (a lock, a join, a spawn, its end, a send, a
  question, passing a handle) or waits for the outside, directly for an answer or through a chain of locks and joins
  that ends at a context waiting for an answer.
 -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A step of machine A, or a step in which nothing happens. -/
def CStepOrWait (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (e : Option CEv) (v : CSys) : Prop :=
  CStep code decl hw u e v ∨ (e = none ∧ v = u)

/-- `state` and `label` form an infinite run of machine A from `u₀`: step `n` leads from `state n` with
    label `label n` to `state (n + 1)`. -/
def IsInfRun (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (state : Nat → CSys)
    (label : Nat → Option CEv) : Prop :=
  state 0 = u₀ ∧ ∀ n, CStepOrWait code decl hw (state n) (label n) (state (n + 1))

/-- Context `c` can act in state `u`. -/
def Enabled (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (c : Ctx) : Prop :=
  ∃ r v d cell w rd t, CStep code decl hw u (some (.act c r v d cell w rd)) t

/-- Context `c` acts in step `n`. -/
def ActsAt (label : Nat → Option CEv) (n : Nat) (c : Ctx) : Prop :=
  ∃ r v d cell w rd, label n = some (.act c r v d cell w rd)

/-- Where the hardware delivers the raised lines (row 54), no interrupt controller of the run is taken over by its bus
    side. Only fair runs promise it, so only progress and shares rest on it: in every other leg a controller may be
    compromised like any device. -/
def LinesKept (decl : Decl) (hw : Hw) (label : Nat → Option CEv) : Prop :=
  hw.lineDelivered = true → ∀ n c shp, decl.delivers c = true → label n ≠ some (.env (.preempt (busSide c) c shp))

/-- Hardware and host are fair on the run: every context fairness owes steps (`Hw.fairTo`) that is enabled at infinitely
    many steps acts at infinitely many steps, and on hardware without coherent DMA a queued device write that stays
    queued at its word from some step on is drained at some later step (the drain is a hardware act,
    like the crash, and fairness owes it beside the contexts: without it a program waiting on
    drained device data could wait for ever on a fair run). -/
def FairRun (code : Code) (decl : Decl) (hw : Hw) (state : Nat → CSys) (label : Nat → Option CEv) : Prop :=
  LinesKept decl hw label ∧
  (∀ c, hw.fairTo decl.delivers c = true → (∀ n, ∃ m, n ≤ m ∧ Enabled code decl hw (state m) c) →
    ∀ n, ∃ m, n ≤ m ∧ ActsAt label m c) ∧
  ∀ l n, hw.dmaCoherent = false →
    (∀ m, n ≤ m → ∃ c via ev, (c, via, ev) ∈ (state m).ref.devPending ∧ ev.loc = l) →
    ∃ m, n ≤ m ∧ (label m = some (.env (.drainDev l)) ∨
      ∃ c via ev v, label m = some (.env (.drainDevTo c via ev v)) ∧
        (c, via, ev) ∈ (state m).ref.devPending ∧ ev.loc = l)

/-- Context `c` waits for the outside in `u`: its next instruction takes a message of an open question (`openAsk`; a
    question never asked is no waiting); or it waits for a lock whose holder waits for the outside; or for the end of a
    context waiting for the outside; or its next instruction loads from a cell a declared device holds a handle to while
    the device waits at a take of its open question (a device merely asking then waiting on the program excuses no
    poller); or it is at a forced exit whose victim holds a lock/ticket for one waiting for the outside. Every context
    of the chain runs (a join on one never started waits for ever); a cycle of waits is a deadlock. -/
inductive Waiting (code : Code) (device : Ctx → Bool) (u : CSys) : Ctx → Prop where
  | answer {c : Ctx} {m q : Reg} : u.ref.ended c = false → code.instr (u.ctl c).pc = some (.take m q) →
      openAsk u.ref c ((u.ctl c).reg q) → Waiting code device u c
  | lock {c d : Ctx} {lk rank rank' : Nat} : u.ref.ended c = false → code.instr (u.ctl c).pc = some (.lock lk rank) →
      u.ref.locks lk = some (d, rank') → Waiting code device u d → Waiting code device u c
  | join {c : Ctx} {r : Reg} : u.ref.ended c = false → code.instr (u.ctl c).pc = some (.join r) →
      u.ref.started ((u.ctl c).reg r) = true → u.ref.ended ((u.ctl c).reg r) = false →
      Waiting code device u ((u.ctl c).reg r) → Waiting code device u c
  | poll {c d : Ctx} {r k off : Reg} {order : Order} {ty : Nat} {width : Width} {cap : Cap} :
      u.ref.ended c = false → code.instr (u.ctl c).pc = some (.load r k off order ty width) → d ≠ c → device d = true →
      (u.ctl c).cap k ∈ u.ref.held c →
      cap ∈ u.ref.held d → cap.write = true → cap.loc = ((u.ctl c).cap k).loc →
      cap.gen = ((u.ctl c).cap k).gen →
      (∃ cell, u.ref.cells cap.loc = some cell ∧ cell.gen = cap.gen ∧ cell.state = .live ∧
        ((u.ctl c).cap k).loc + (u.ctl c).reg off < cap.loc + cell.size) →
      u.ref.started d = true → Waiting code device u d →
      Waiting code device u c
  | pollAsked {c d : Ctx} {r k off : Reg} {order : Order} {ty : Nat} {width : Width} {tm tq : Reg} {cap : Cap} :
      u.ref.ended c = false → code.instr (u.ctl c).pc = some (.load r k off order ty width) → d ≠ c → device d = true →
      (u.ctl c).cap k ∈ u.ref.held c →
      cap ∈ u.ref.held d → cap.write = true → cap.loc = ((u.ctl c).cap k).loc →
      cap.gen = ((u.ctl c).cap k).gen →
      (∃ cell, u.ref.cells cap.loc = some cell ∧ cell.gen = cap.gen ∧ cell.state = .live ∧
        ((u.ctl c).cap k).loc + (u.ctl c).reg off < cap.loc + cell.size) →
      u.ref.ended d = false → u.ref.started d = true →
      code.instr (u.ctl d).pc = some (.take tm tq) →
      openAsk u.ref d ((u.ctl d).reg tq) → Waiting code device u c
  | preempt {c : Ctx} {r : Reg} : u.ref.ended c = false → code.instr (u.ctl c).pc = some (.preempt r) →
      ((∃ lk rk, u.ref.locks lk = some ((u.ctl c).reg r, rk)) ∨ ∃ lk, u.ref.ticket ((u.ctl c).reg r) lk ≠ none) →
      Waiting code device u ((u.ctl c).reg r) → Waiting code device u c

/-- A step that completes a synchronisation with another context or reaches the outside: a context is started
    or ends, a message is sent, a question is asked, a handle is passed on to an outside party (`outside`); a join
    is not among them (joining a context that ended already may repeat for ever; what a context does after a join
    is its progress), a forced exit is not either (a context that only forces others out does not advance by it),
    and neither is a handle passed to a context of the program (a context that hands a handle to itself or to a
    running context in a loop advances nothing). Memory accesses, atomic or
    not, and locks taken and released are not among them, so spinning on a flag is no progress, with or
    without a lock taken and released in the loop (which the elaboration could add); a context waiting for a
    lock held by one that waits for the outside waits itself (`Waiting`). -/
def Step.synchronizes (outside : Ctx → Bool) : Step → Bool
  | .spawn .. => true
  | .endCtx .. => true
  | .send .. => true
  | .ask .. => true
  | .grant _ d _ _ _ => outside d
  | .share _ d _ _ => outside d
  | _ => false

/-- A grant or share in state `s` passes a handle its receiver does not hold yet (passing one again is no
    progress). -/
def Step.givesFresh (s : State) : Step → Prop
  | .grant _ d cap _ _ => cap ∉ s.held d
  | .share _ d cap _ => cap ∉ s.held d
  | _ => True

/-- Context `c` advances in step `n`: it takes a synchronising step, a grant or share passing a handle its
    receiver does not hold yet, or it waits for the outside. -/
def AdvancesAt (code : Code) (device outside : Ctx → Bool) (state : Nat → CSys) (label : Nat → Option CEv) (n : Nat)
    (c : Ctx) : Prop :=
  (∃ st v d cell w rd, label n = some (.act c (some st) v d cell w rd) ∧
    st.synchronizes (fun d => outside d && !device d) = true ∧
    st.givesFresh (state n).ref) ∨
    Waiting code device (state n) c

/-- Hardware and host are fair with bound `k` on the run: a context it owes steps that is enabled at every step of a
    stretch of `k` steps acts within it. -/
def BoundedFairRun (code : Code) (decl : Decl) (hw : Hw) (k : Nat) (state : Nat → CSys)
    (label : Nat → Option CEv) : Prop :=
  LinesKept decl hw label ∧
  (0 < k → ∀ n c, hw.fairTo decl.delivers c = true →
    (∀ m, n ≤ m → m < n + k → Enabled code decl hw (state m) c) → ∃ m, n ≤ m ∧ m < n + k ∧ ActsAt label m c)

/-- Availability of the declared shares, as B's `SharesKeptB` and S's `SharesKept`: a started, unended
    context with share `n > 0` waits or goes on within `n` steps, and on `k`-fair runs with finitely many
    faults, register faults and crashes it advances within `n * k` steps, unless it ends or the machine
    crashes within that window. Faults and register faults may occur at any step of the window and count
    within the bound; only their eventual end (and the crashes') is assumed, as in the progress legs, so a
    fault that rewrites the word a context waits on at every load does not excuse it for ever. The runs are those
    whose events are `within` the declared fault envelope. -/
def SharesKept (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (device : Ctx → Bool)
    (within : List (Option CEv) → Prop) : Prop :=
  (∀ es u c n, ReachesBy (CStep code decl hw) u₀ es u → within es → u.ref.started c = true → decl.outside c = false →
    device c = false → u.ref.ended c = false → decl.share (u.ref.dom c) = some n → 0 < n →
    Waiting code device u c ∨ ∃ es' u' st v d cell w rd t, ReachesBy (CStep code decl hw) u es' u' ∧ es'.length < n ∧
      (∀ e ∈ es', e ≠ some (.env .crash) ∧ e ≠ some (.env .crashWarm) ∧ (∀ l v, e ≠ some (.env (.fault l v))) ∧
        (∀ c' pc r v cap, e ≠ some (.glitch c' pc r v cap)) ∧
        (∀ c' pc r v cap npc, e ≠ some (.glitchPc c' pc r v cap npc))) ∧
      CStep code decl hw u' (some (CEv.act c (some st) v d cell w rd)) t ∧
        st.synchronizes (fun d => decl.outside d && !device d) = true ∧
      st.givesFresh u'.ref) ∧
  ∀ k state label, IsInfRun code decl hw u₀ state label → (∀ n, within ((List.range n).map label)) →
    BoundedFairRun code decl hw k state label → 0 < k →
    (∃ N', ∀ m, N' ≤ m → label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) →
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
      (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
      (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc))) →
    ∀ i c n, (state i).ref.started c = true → decl.outside c = false → device c = false →
      (state i).ref.ended c = false →
      decl.share ((state i).ref.dom c) = some n → 0 < n →
      ∃ m, i ≤ m ∧ m < i + n * k ∧ (AdvancesAt code device decl.outside state label m c ∨
        (state m).ref.ended c = true ∨ ∃ t, i ≤ t ∧ t ≤ m ∧
          (label t = some (.env .crash) ∨ label t = some (.env .crashWarm)))

end Gabbro.Core.Ref
