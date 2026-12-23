module

public import Core.Trusted.Code

/- Transient execution of machine A and the choices that fit it, split out of `Code` for its size guard. -/

@[expose] public section

namespace Gabbro.Core.Ref
/-- The choice `ch` of a transient run of context `c` fits where the run stands (control `l`, its own stores `fw`): the
next instruction runs transiently; a load
    takes an entry of the bypass that exists and the hardware lets it take; the run is sent where the hardware may send
    it; a load is fed an entry of the run's own
    stores the hardware forwards; an instruction that may be passed is passed. -/
def TChoice.Fits (code : Code) (hw : Hw) (s : State) (c : Ctx) (fw : List (Loc × Nat)) (l : Ctl) : TChoice → Prop
  | .step => ∃ i, code.instr l.pc = some i ∧ i.transient hw.specBarrier hw.specFollowsCode = true ∧
      i.passable = false
  | .stale idx => ∃ r k off order ty width c' a' v f, code.instr l.pc = some (.load r k off order ty width) ∧
      s.bypass[idx]? = some (c', a', v, f) ∧
        ((c' = c ∧ a' = l.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling
          = true)
  | .redirect pc' => (hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) →
      (∃ r t, code.instr l.pc = some (.branch r t) ∧ (pc' = t ∨ pc' = l.pc + 1)) ∨
        ∃ t, code.instr l.pc = some (.jump t) ∧ pc' = l.pc + 1
  | .forward idx => ∃ r k off order ty width a' v, code.instr l.pc = some (.load r k off order ty width) ∧
      fw[idx]? = some (a', v) ∧ (a' = l.addr k off ∨ hw.storeBypass = true)
  | .pass => ∃ i, code.instr l.pc = some i ∧ (i.passable = true ∨ ∃ d, i = .switchDomain d)
  | .alloc _ => (∃ k size label kind purpose layout exec,
      code.instr l.pc = some (.alloc k size label kind purpose layout exec)) ∨
      (∃ k st size label kind purpose layout exec,
        code.instr l.pc = some (.allocS k st size label kind purpose layout exec)) ∨
      ∃ k st pages label purpose, code.instr l.pc = some (.allocP k st pages label purpose)
  | .current _ => (∃ r k off order ty width, code.instr l.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)
  | .regSample _ _ => (∃ r k off order ty width, code.instr l.pc = some (.load r k off order ty width)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false)
  | .divStale _ _ => (∃ r a b, code.instr l.pc = some (.arith .div r a b) ∨
      code.instr l.pc = some (.arith .mod r a b)) ∧
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false ∨ hw.divStaleSafe = false)
/-- A transient execution of context `c` from control `l` along script `sc`: code instructions run with
    the context's registers and current memory, no architectural effect, changing only timing-cell state
    `w`, in `n` instructions; passes a fence unless the hardware has a speculation barrier; accesses read
    any word. Start address/direction free (over-approximates every predictor). A load may be fed by an
    earlier store of the run (`fw`), as the store buffer forwards it. A clock read shows the clock after
    the preceding instructions (`tl` timeline at start, `done` ticks run; an isolated domain's clock also
    gains durations run so far). The script holds every choice (a start reports success, as an allocation),
    and no value but the number of a `divStale none`.
    Summed durations are its last counter index. -/
inductive Transient (code : Code) (hw : Hw) (s : State) (c : Ctx) (tl : List (Ctx × Nat)) :
    List (Ctx × Nat) → List (Loc × Nat) → Nat → Ctl → Nat → Nat → Nat → List TChoice → Prop where
  | stop {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {l : Ctl} {w : Nat} :
      Transient code hw s c tl done fw 0 l w w 0 []
  | step {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l l' : Ctl} {w w' ds : Nat} {i : Instr} {r :
    Option Step}
      {sc : List TChoice} :
      code.instr l.pc = some i → i.transient hw.specBarrier hw.specFollowsCode = true → i.passable = false →
      (∀ cr, i ≠ .clock cr) → (∀ c₀ c' dm, r ≠ some (.spawnFail c₀ c' dm)) →
      Exec { hw with freeTold := false } s c l (hw.dur i w (ctlView s l i)) tl i r l' →
      Transient code hw s c tl (done ++ [(c, hw.dur i w (ctlView s l i))]) (Step.stores r ++ fw) n l' (hw.touch w i
        (touchOf s l l' i)) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur i w (ctlView s l i) + ds) (.step :: sc)
    /-- A clock read in the run shows the clock after the instructions before it: the wall time of
      the start timeline with the ticks run so far, and, for a time-partitioned domain, that
      domain's elapsed time with the durations run so far added. -/
  | clock {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {cr : Reg} {v : Nat}
      {sc : List TChoice} :
      code.instr l.pc = some (.clock cr) → (Instr.clock cr).transient hw.specBarrier hw.specFollowsCode = true →
      (Instr.clock cr).passable = false →
      ((hw.isolated (s.dom c) = true → v = s.elapsed (s.dom c) + (done.map Prod.snd).sum) ∧
        (hw.isolated (s.dom c) = false → v = hw.wall (tl ++ done))) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.clock cr) w (ctlView s l (.clock cr)))]) fw n (l.set cr v 0).next
        (hw.touch w (.clock cr) (touchOf s l (l.set cr v 0).next (.clock cr))) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.clock cr) w (ctlView s l (.clock cr)) + ds) (.step ::
        sc)
    /-- A load that runs past newer stores sees a value a word held before an update of it by any context since the
    start: its own older value (speculative store
      bypass), the value forwarded from a store to another address (predictive store forwarding) or a value left in the
      buffers of the core (buffer sampling, which
      reaches other contexts on the same core); a fence of the context that is a speculation barrier ends only its own
      bypass, never what others sample. -/
  | stale {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {r k off : Reg} {order :
    Order}
      {ty width v lb : Nat} {f : Bool} {c' : Ctx} {a' : Loc} {sc : List TChoice} (i : Nat) :
      code.instr l.pc = some (.load r k off order ty width) →
      ((c' = c ∧ a' = l.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling =
        true) →
      s.bypass[i]? = some (c', a', v, f) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.load r k off order ty width) w (ctlView s l (.load r k off order
        ty width)))]) fw n (l.set r v lb).next
        (hw.touch w (.load r k off order ty width) (touchOf s l (l.set r v lb).next (.load r k off order ty width))) w'
          ds
          sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.load r k off order ty width) w (ctlView s l (.load r k
        off order ty width)) + ds) (.stale i :: sc)
    /-- The predictor sends the run to any address at any point (a mispredicted branch inside the window, a non-branch
    taken for one), with the registers the run has;
      where speculation follows the code and return and branch-history speculation cannot leave it, only
      to either way of a conditional branch, or straight on past a jump (straight-line speculation).
      Without `rsbSafe` or `bhiSafe` a return-stack or branch-history redirect reaches any address. -/
  | redirect {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {sc : List TChoice}
    (pc' : Nat) :
      ((hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) →
        (∃ r t, code.instr l.pc = some (.branch r t) ∧ (pc' = t ∨ pc' = l.pc + 1)) ∨
        ∃ t, code.instr l.pc = some (.jump t) ∧ pc' = l.pc + 1) →
      Transient code hw s c tl done fw n { l with pc := pc' } w w' ds sc →
      Transient code hw s c tl done fw n l w w' ds (.redirect pc' :: sc)
    /-- A load is fed a value a store of the run wrote: to its own word (store forwarding), or to another word where the
    hardware forwards by prediction. -/
  | forward {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {r k off : Reg} {order
    : Order}
      {ty width v lb : Nat} {a' : Loc} {sc : List TChoice} (i : Nat) :
      code.instr l.pc = some (.load r k off order ty width) → fw[i]? = some (a', v) →
      (a' = l.addr k off ∨ hw.storeBypass = true) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.load r k off order ty width) w (ctlView s l (.load r k off order
        ty width)))]) fw n (l.set r v lb).next
        (hw.touch w (.load r k off order ty width) (touchOf s l (l.set r v lb).next (.load r k off order ty width))) w'
          ds
          sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.load r k off order ty width) w (ctlView s l (.load r k
        off order ty width)) + ds) (.forward i :: sc)
    /-- A lock or a join is passed as if it had succeeded, whatever its holder or the joined context does (speculative
    concurrent use), and a stop or a domain switch is passed with the registers the run has: the core runs on past
    both before anything clears them (`step` runs a domain switch with its registers cleared). -/
  | pass {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {i : Instr} {sc : List
    TChoice} :
      code.instr l.pc = some i → (i.passable = true ∨ ∃ d, i = .switchDomain d) →
      Transient code hw s c tl (done ++ [(c, hw.dur i w (ctlView s l i))]) fw n l.next (hw.touch w i (touchOf s l
        l.next i))
        w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur i w (ctlView s l i) + ds) (.pass :: sc)
    /-- An allocation runs transiently: the allocator hands the handle register a cell at any base the script names (the
    head of its free list, a cell another domain
      freed), without creating it. -/
  | alloc {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {k size : Reg} {label
    kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr l.pc = some (.alloc k size label kind purpose layout exec) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.alloc k size label kind purpose layout exec) w (ctlView s l
        (.alloc k size label kind purpose layout exec)))]) fw n (l.withCap k ⟨base, 0, true⟩)
        (hw.touch w (.alloc k size label kind purpose layout exec)
          (touchOf s l (l.withCap k ⟨base, 0, true⟩) (.alloc k size label kind purpose layout exec))) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.alloc k size label kind purpose layout exec) w (ctlView
        s l (.alloc k size label kind purpose layout exec)) + ds) (.alloc base :: sc)
  /-- A reporting allocation runs transiently as an allocation, reporting success in its status register. -/
  | allocS {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {k st size : Reg}
    {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr l.pc = some (.allocS k st size label kind purpose layout exec) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.allocS k st size label kind purpose layout exec) w (ctlView s l
        (.allocS k st size label kind purpose layout exec)))]) fw n ((l.withCap k ⟨base, 0, true⟩).set st 1 0)
        (hw.touch w (.allocS k st size label kind purpose layout exec)
          (touchOf s l ((l.withCap k ⟨base, 0, true⟩).set st 1 0) (.allocS k st size label kind purpose layout exec)))
            w'
            ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.allocS k st size label kind purpose layout exec) w
        (ctlView s l (.allocS k st size label kind purpose layout exec)) + ds) (.alloc base :: sc)
    /-- A choice the run cannot take where it stands ends the run there, as the hardware squashes it: every script runs
    as far as it fits. -/
  | squash {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {l : Ctl} {w : Nat} {ch : TChoice} {sc : List TChoice} :
      ¬ ch.Fits code hw s c fw l → Transient code hw s c tl done fw 0 l w w 0 (ch :: sc)
    /-- A load takes the word memory holds now at any address, where the core predicts load addresses or values
    (load-address and load-value prediction learn them from
      other loads at the same address of the code, another context's included) or samples its buffers, or where
      speculation does not follow the code (another process
      reads memory through the host's speculation): rows `bufferSamplingOff` and `speculationFollowsCode` together name
      the hardware that does none of these. -/
  | current {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {r k off : Reg} {order
    : Order}
      {ty width lb : Nat} {sc : List TChoice} (a : Nat) :
      code.instr l.pc = some (.load r k off order ty width) → (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.load r k off order ty width) w (ctlView s l (.load r k off order
        ty width)))]) fw n (l.set r (s.word a) lb).next
        (hw.touch w (.load r k off order ty width)
          (touchOf s l (l.set r (s.word a) lb).next (.load r k off order ty width))) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.load r k off order ty width) w (ctlView s l (.load r k
        off order ty width)) + ds) (.current a :: sc)
  /-- A page allocation runs transiently as a reporting allocation. -/
  | allocP {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat} {k st pages : Reg}
    {label purpose : Nat} {sc : List TChoice} (base : Nat) :
      code.instr l.pc = some (.allocP k st pages label purpose) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.allocP k st pages label purpose) w (ctlView s l
        (.allocP k st pages label purpose)))]) fw n ((l.withCap k ⟨base, 0, true⟩).set st 1 0)
        (hw.touch w (.allocP k st pages label purpose)
          (touchOf s l ((l.withCap k ⟨base, 0, true⟩).set st 1 0) (.allocP k st pages label purpose))) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.allocP k st pages label purpose) w
        (ctlView s l (.allocP k st pages label purpose)) + ds) (.alloc base :: sc)
  /-- A load takes the value register `rr` of context `c'` holds where the run stands, with its
    label (the shared register file sampled transiently, Zenbleed's class), gated exactly like
    `current`: rows `bufferSamplingOff` and `speculationFollowsCode` together name the hardware
    that does none of these. The register file is `s.regOf`, which the `CStep.spec` step fills
    from the controls of the machine. -/
  | regSample {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat}
      {r k off : Reg} {order : Order} {ty width v lb : Nat} {sc : List TChoice} (c' : Ctx) (rr : Reg) :
      code.instr l.pc = some (.load r k off order ty width) → (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      v = (s.regOf c' rr).1 → lb = (s.regOf c' rr).2 →
      Transient code hw s c tl (done ++ [(c, hw.dur (.load r k off order ty width) w (ctlView s l (.load r k off order
        ty width)))]) fw n (l.set r v lb).next
        (hw.touch w (.load r k off order ty width)
          (touchOf s l (l.set r v lb).next (.load r k off order ty width))) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.load r k off order ty width) w (ctlView s l (.load r k
        off order ty width)) + ds) (.regSample c' rr :: sc)
  /-- A division or remainder takes a stale quotient the core forwards (AMD Zen 1's class): either the
    value register `rr` of a context `k` (`c' = some k`) holds in the shared register file where the run
    stands, or (`c' = none`) the number `rr` the script names, so any value, at the top label (`1 <<< 64`,
    joined with the operand and control labels), as a forwarded quotient of unknown provenance — labelled
    never lower, and at top in the second case so no leg can rely on it. Gated like `current`, and unless
    divisions are safe from stale forwarding (`Hw.divStaleSafe`, row 15). -/
  | divStale {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n : Nat} {l : Ctl} {w w' ds : Nat}
      {o : ArithOp} {r a b : Reg} {v lb : Nat} {sc : List TChoice} (c' : Option Ctx) (rr : Reg) :
      code.instr l.pc = some (.arith o r a b) → (o = .div ∨ o = .mod) →
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false ∨ hw.divStaleSafe = false) →
      (v = c'.elim rr fun k => (s.regOf k rr).1) →
      lb = joinLabel (c'.elim (1 <<< 64) fun k => (s.regOf k rr).2) (joinLabel (joinLabel (l.lab a) (l.lab b))
        l.ctlLab) →
      Transient code hw s c tl (done ++ [(c, hw.dur (.arith o r a b) w (ctlView s l (.arith o r a b)))]) fw n
        (l.set r v lb).next
        (hw.touch w (.arith o r a b) (touchOf s l (l.set r v lb).next (.arith o r a b))) w' ds sc →
      Transient code hw s c tl done fw (n + 1) l w w' (hw.dur (.arith o r a b) w (ctlView s l (.arith o r a b)) +
        ds) (.divStale c' rr :: sc)
/-- The events of a code run: a step of context `c` with its reference step and whether it is visible, or a step of the
outside. -/
inductive CEv where
    /-- Context `c` executes an instruction that takes `dur`, with its reference step, if any, and leaves the timing
    cell `cell` of its domain in state `w`. -/
  | act (c : Ctx) (r : Option Step) (visible : Bool) (dur cell w : Nat) (reads : Bool)
  | env (r : Step)
    /-- The hardware executes `n` instructions of context `c` transiently from address `pc` along the script `sc` of its
    choices, of total duration `durSum`
      charged to its domain; nothing but the timing cell `cell` of its domain changes, to the state `w`. -/
  | spec (c : Ctx) (pc n cell w : Nat) (sc : List TChoice) (durSum : Nat)
  /-- The outside sets the state of the timing cell `cell` it shares to `w`. -/
  | noise (cell w : Nat)
    /-- The hardware changes register `r` of context `c` by itself at its address `pc` (a fault of a register or of the
    result of an instruction): its number to `v`
      and its handle to `cap`, which may be any handle, since a pointer is a number in a register. -/
  | glitch (c : Ctx) (pc : Nat) (r : Reg) (v : Nat) (cap : Cap)
  /-- An undeclared party sets register/handle/IP of `c` (row 24; value labelled top); only without the row. -/
  | undSet (c : Ctx) (pc : Nat) (r : Reg) (v : Nat) (cap : Cap) (npc : Nat)
  /-- The host restores a snapshot of the whole running state (row 27); only without the row. -/
  | restore (snap : Snap)
    /-- The wall clock jumps by the timeline entry `(c, d)`: the clock thereafter shows what the
      hardware's wall function gives the extended timeline. Only hardware that deviates from row 28
      (`monotonicClock`) at the current timeline takes this step. -/
  | clockJump (c d : Nat)
  /-- An undeclared party reads register `r` of context `c` (any context, ended or preempted
    ones included), whose value is `v` (row 24); only without the row. -/
  | undRegRead (c : Ctx) (r : Reg) (v : Nat)
  /-- A party observes the control flow of context `c` physically at address `pc`, going to
    `next` (row 26); only without the row, at observer level zero. -/
  | physObsCF (c : Ctx) (pc next : Nat)
  /-- The hardware changes register `r` of context `c` by itself at its address `pc` and sets
    its address to `npc < 2 ^ 64` (a glitch skipping instructions); its number to `v` and its
    handle to `cap`, the value labelled as the register's own. Only hardware that faults
    compute or flips fields mid-run, as `glitch`. -/
  | glitchPc (c : Ctx) (pc : Nat) (r : Reg) (v : Nat) (cap : Cap) (npc : Nat)
/-- Apply an optional reference step. -/
def applyOpt (s : State) : Option Step → State
  | none => s
  | some r => r.apply s
/-- The control after a non-crash outside step (a crash restart is `RestartCtlOk`, per context). -/
def afterOutside (code : Code) (r : Step) (ctl : Ctx → Ctl) : Ctx → Ctl :=
  match r with
  | .crash => Ctl.init code
  | .crashWarm => Ctl.init code
  | .resetDev d => upd ctl d ((Ctl.init code) d)
  | _ => ctl
/-- The controls a crash restart may hand over, per context as on B (`RestartTCtlOk`): an admissible
    free entry or the canonical entry, mixed per context; a reboot is a fresh loader pass, so what
    holds for the first entry holds after every crash. Timing-cell state carries over (kept in
    `u.uarch`); only a first start's is free. -/
def RestartCtlOk (code : Code) (ctl : Ctx → Ctl) : Prop :=
  ∀ c, AdmissibleCtlOne code c (ctl c) ∨ ctl c = Ctl.init code c
/-- The state a transient run reads memory and registers from: as `s`, with the register file
    `regOf` filled from the controls `ctl` (every context's number registers with their labels,
    where the run stands), which a `regSample` load and a `divStale` division sample. -/
@[reducible] def State.withRegs (decl : Decl) (s : State) (ctl : Ctx → Ctl) : State :=
  { s with regOf := fun c r => if decl.outside c then (0, 0) else ((ctl c).reg r, (ctl c).lab r) }
/-- One step of the code under `decl`/`hw`: a started, unended program context executes at its pc
    (the tick charges its duration, read from its domain's timing cell, to its domain), or the
    outside acts (answers also after the end). -/
inductive CStep (code : Code) (decl : Decl) (hw : Hw) : CSys → Option CEv → CSys → Prop where
  | act {u : CSys} {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} :
      ¬ CodeFinal decl u → decl.outside c = false → u.ref.started c = true → u.ref.ended c = false →
      code.instr (u.ctl c).pc = some i →
      Exec hw u.ref c ((u.ctl c).atJoin code)
        (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) u.wallTimeline i r l →
      CStep code decl hw u (some (.act c r (visibleTo u.ref r)
          (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) (hw.timingCell (u.ref.dom c))
          (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)) i.readsArrival))
        ⟨Step.apply (applyOpt u.ref r)
            (.tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) i.readsArrival),
          upd u.ctl c l, upd u.uarch (hw.timingCell (u.ref.dom c))
            (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)),
          u.timeline ++ [(c, (applyOpt u.ref r).dom c,
            hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i))]⟩
  | env {u : CSys} {r : Step} {ctl' : Ctx → Ctl} :
      OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref r →
      ((r = .crash ∨ r = .crashWarm) → RestartCtlOk code ctl') ∧
        (r ≠ .crash ∧ r ≠ .crashWarm → ctl' = afterOutside code r u.ctl) →
      CStep code decl hw u (some (.env r)) ⟨r.apply u.ref, ctl', u.uarch, u.timeline⟩
  | spec {u : CSys} {c : Ctx} {pc n w ds : Nat} {sc : List TChoice} :
      ¬ CodeFinal decl u → decl.outside c = false → u.ref.started c = true → u.ref.ended c = false →
      pc = (u.ctl c).pc → n ≤ hw.specWindow →
      (Transient code hw (u.ref.withRegs decl u.ctl) c u.wallTimeline [] [] n { u.ctl c with pc := pc }
        (u.uarch (hw.timingCell (u.ref.dom c)))
        w ds sc ∨
      (hw.stableHw = false ∧ Transient code
        { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
        (u.ref.withRegs decl u.ctl) c u.wallTimeline [] [] n { u.ctl c with pc := pc }
        (u.uarch (hw.timingCell (u.ref.dom c)))
        w ds sc)) →
      CStep code decl hw u (some (.spec c pc n (hw.timingCell (u.ref.dom c)) w sc ds)) ⟨(Step.spec c pc n (hw.timingCell
        (u.ref.dom c)) w sc ds).apply u.ref, u.ctl, upd u.uarch (hw.timingCell (u.ref.dom c)) w, u.timeline ++ [(c,
        u.ref.dom c, ds)]⟩
  | noise {u : CSys} {cell w : Nat} :
      (hw.outsideTouches cell = true ∨
        (∃ d, hw.timingCell d = cell ∧ hw.memPartitioned d = false) ∨
        (∃ d, hw.timingCell d = cell ∧ hw.corePartitioned d = false) ∨ hw.stableHw = false) →
      CStep code decl hw u (some (.noise cell w)) ⟨u.ref, u.ctl, upd u.uarch cell w, u.timeline⟩
  | glitch {u : CSys} {c : Ctx} {r : Reg} {v : Nat} {cap : Cap} :
      ¬ CodeFinal decl u → (hw.cpuFaults = true ∨ hw.stableHw = false) →
        decl.outside c = false → u.ref.started c = true →
      u.ref.ended c = false →
      CStep code decl hw u (some (.glitch c (u.ctl c).pc r v cap))
        ⟨u.ref, upd u.ctl c { (u.ctl c).set r v ((u.ctl c).lab r) with cap := upd (u.ctl c).cap r cap },
          u.uarch, u.timeline⟩
  | undSet {u : CSys} {c : Ctx} {r : Reg} {v : Nat} {cap : Cap} {npc : Nat} :
      ¬ CodeFinal decl u → hw.noUndeclaredAccess = false → decl.outside c = false →
      u.ref.started c = true → u.ref.ended c = false → v < 2 ^ 64 → npc < 2 ^ 64 →
      CStep code decl hw u (some (.undSet c (u.ctl c).pc r v cap npc))
        ⟨u.ref, upd u.ctl c
          { (u.ctl c).set r v (1 <<< 64) with cap := upd (u.ctl c).cap r cap, pc := npc },
          u.uarch, u.timeline⟩
  | restore {u : CSys} {snap : Snap} :
      hw.noRestore = false →
      CStep code decl hw u (some (.restore snap))
        ⟨(Step.restore snap).apply u.ref, snap.ctl, snap.uarch, u.timeline⟩
  | clockJump {u : CSys} {c d : Nat} :
      hw.wall (u.wallTimeline ++ [(c, d)]) < hw.wall u.wallTimeline + d →
      CStep code decl hw u (some (.clockJump c d))
        ⟨u.ref, u.ctl, u.uarch, u.timeline ++ [(c, u.ref.dom c, d)]⟩
  /-- Row 24: an undeclared party reads a register of any context, a stopped or preempted
      one's saved control included; the value is the register's, the state does not change.
      No started-or-unended premise: reading a saved control is the step. -/
  | undRegRead {u : CSys} {c : Ctx} {r : Reg} {v : Nat} :
      hw.noUndeclaredAccess = false → v < 2 ^ 64 → v = (u.ctl c).reg r →
      CStep code decl hw u (some (.undRegRead c r v)) u
  /-- Row 26: a physical trace observes control flow with no word: the address `pc` of
      context `c` and where control goes next; the state does not change. -/
  | physObsCF {u : CSys} {c : Ctx} {pc next : Nat} :
      hw.noPhysicalObservation = false → pc = (u.ctl c).pc → next < 2 ^ 64 →
      CStep code decl hw u (some (.physObsCF c pc next)) u
  /-- Row 7's register fault that also sets the address: a glitch skips instructions, so the
      next address control goes to is `npc` (`< 2 ^ 64`) with the register change of `glitch`.
      The value it leaves is labelled as the register's own, as `glitch`'s. -/
  | glitchPc {u : CSys} {c : Ctx} {r : Reg} {v : Nat} {cap : Cap} {npc : Nat} :
      ¬ CodeFinal decl u → (hw.cpuFaults = true ∨ hw.stableHw = false) →
        decl.outside c = false → u.ref.started c = true → u.ref.ended c = false → npc < 2 ^ 64 →
      CStep code decl hw u (some (.glitchPc c (u.ctl c).pc r v cap npc))
        ⟨u.ref, upd u.ctl c
          { (u.ctl c).set r v ((u.ctl c).lab r) with cap := upd (u.ctl c).cap r cap, pc := npc },
          u.uarch, u.timeline⟩
/-- The reference steps an event emits: an instruction its step, if any, then its tick and then its touch of the timing
cell; an outside step itself; a transient run
    and a touch of the outside their timing step; a fault of a register its step, which B reads as an event of the
    context. -/
def CEv.emit : Option CEv → List Step
  | some (.act c r _ d cell w rd) => r.toList ++ [.tick c d rd, .touch c cell w]
  | some (.env r) => [r]
  | some (.spec c pc n cell w sc ds) => [.spec c pc n cell w sc ds]
  | some (.noise cell w) => [.noise cell w]
  | some (.glitch c pc r v cap) => [.glitch c pc r v cap]
  | some (.clockJump c d) => [.clockJump c d]
  | some (.undSet c pc r v cap npc) => [.undReg c pc r v cap npc]
  | some (.restore snap) => [.restore snap]
  | some (.undRegRead c r v) => [.undRegRead c r v]
  | some (.physObsCF c pc next) => [.physObsCF c pc next]
  | some (.glitchPc c pc r v cap npc) => [.glitchPc c pc r v cap npc]
  | none => []
/-- The start of a code run: the empty reference state and every context at its entry. -/
def codeInit (code : Code) (dom : Ctx → Domain) (dur : Option (Nat × Nat) := none) : CSys :=
  ⟨State.empty dom dur, Ctl.init code, fun _ => 0, []⟩

end Gabbro.Core.Ref
