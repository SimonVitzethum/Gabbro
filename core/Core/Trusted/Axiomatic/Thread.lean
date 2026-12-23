module

public import Core.Trusted.Axiomatic.Thread.Base
public import Core.Trusted.Axiomatic.Thread.Base2
public import Core.Trusted.Axiomatic.Thread.Ctrl
public import Core.Trusted.Axiomatic.OfEvents

/- Machine B executes code too, without machine A (per-step effects as in `Code`): an execution is an event graph whose
  every context follows the code from its entry — its events in program order are those its instructions produce, each
  followed by its tick and touch (the domain timing cell's state gives both: the tick from the state it had when the
  instruction ran, read once, the touch from the state it has at the touch); open choices are read off the graph: a
  load returns its read-from write's value (zero if none), a picked handle is at the picked position among held handles
  in A's order, a taken answer is the newest answer to its question since the last crash (only answers an effect cites
  are bound, `AuthIdx`). A crash restarts every unended context from its entry in its starting domain, falls back to
  durable contents, frees every lock and forgets earlier questions/answers. Outside parties write held cells (row 13,
  else queued `devWrite`) and touch shared timing cells; transient runs change only the acting domain's timing cell;
  a clock shows wall time, or charged ticks in a time-partitioned domain. Runtime is `Runtime` in `Thread.Base`. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

inductive TransientB (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (i : Nat) :
    List (Ctx × Nat) → List (Nat × Nat) → Nat → TCtl → Nat → Nat → Nat → List TChoice → Prop where
  | done {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {t : TCtl} {w : Nat} :
      TransientB x code hw c i done fw 0 t w w 0 []
  | silent {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t t' : TCtl} {ins : Instr} {w w' ds : Nat} {sc :
    List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some ins → ins.transient hw.specBarrier hw.specFollowsCode = true → ins.passable = false →
      Silent x hw.hash c i t ins t' →
      TransientB x code hw c i (done ++ [(c, hw.dur ins w (t.view x i ins))]) fw n { t' with lab := lab } (hw.touch w
        ins (t.touchOf x i t' ins)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur ins w (t.view x i ins) + ds) (.step :: sc)
  | emit {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t t' : TCtl} {ins : Instr} {e : Ev} {w w' ds :
    Nat} {sc : List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some ins → ins.transient hw.specBarrier hw.specFollowsCode = true → ins.passable = false →
      (∀ cr, ins ≠ .clock cr) → (∀ c₀ c' dm, e ≠ .spawnFail c₀ c' dm) →
      Emits x { hw with freeTold := false } (fun ins' => hw.dur ins' w (t.view x i ins')) c i t ins e t' →
      (∀ w, e.ReadsFrom w → w < i) → e.RfVisible x.durRegion (x.upTo i) →
      TransientB x code hw c i (done ++ [(c, hw.dur ins w (t.view x i ins))]) (e.stores ++ fw) n { t' with lab := lab }
        (hw.touch w ins (t.touchOf x i t' ins)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur ins w (t.view x i ins) + ds) (.step :: sc)
    /-- Transient clock: wall time of pre-event timeline + ticks run so far; time-partitioned: that domain's
      elapsed (every charged event in its domain, transient runs too) + durations run so far. -/
  | clock {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {cr : Reg} {v : Nat}
    {sc : List TChoice}
      (lab : Reg → Nat) :
      code.instr t.pc = some (.clock cr) → (Instr.clock cr).transient hw.specBarrier hw.specFollowsCode = true →
      (Instr.clock cr).passable = false →
      (∃ dm, x.DomainAt c i dm ∧ (hw.isolated dm = false → v = hw.wall (x.timelineBefore i ++ done)) ∧
        (hw.isolated dm = true → ∃ f : Nat → Nat,
          (∀ k e p, k < i → x.event k = some e → e.tickOf = some p → x.DomainAt p.1 k (f k)) ∧
          v = x.elapsedWith f dm i + (done.map Prod.snd).sum)) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.clock cr) w (t.view x i (.clock cr)))]) fw n
        { (t.put cr v 0).next with lab := lab }
        (hw.touch w (.clock cr) (t.touchOf x i (t.put cr v 0).next (.clock cr))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.clock cr) w (t.view x i (.clock cr)) + ds) (.step :: sc)
    /-- Stale load past newer stores: value before any context's update (write/allocation-zeroing/erasure),
      bypass entry `idx` (`Execution.bypassAt`): store bypass, other-address forwarding, buffer sampling,
      as in A; own bypass with fence-barriers only while no fence of its came since. -/
  | stale {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg} {order
    : Order} {ty width v lb j : Nat}
      {f : Bool} {c' : Ctx} {l' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) →
      ((c' = c ∧ l' = t.addr k off ∧ hw.storeBypass = true ∧ (f = true → hw.specBarrier = false)) ∨ hw.bufferSampling =
        true) →
      (x.bypassAt i)[idx]? = some (c', l', j, f) → ReadValue x l' (visibleUpdate x.durRegion (x.upTo j) l') v →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view x i (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf x i (t.put r v lb).next (.load r k off order ty width)))
          w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view x i (.load r k
        off order ty width)) + ds) (.stale idx :: sc)
  /-- The predictor sends the run to any address at any point, with the registers the run has, as in A:
    only to a branch's successors where speculation follows the code and return and branch-history
    speculation cannot leave it. -/
  | redirect {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {sc : List TChoice}
    (pc' : Nat) :
      ((hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) →
        (∃ r tg, code.instr t.pc = some (.branch r tg) ∧ (pc' = tg ∨ pc' = t.pc + 1)) ∨
        ∃ tg, code.instr t.pc = some (.jump tg) ∧ pc' = t.pc + 1) →
      TransientB x code hw c i done fw n { t with pc := pc' } w w' ds sc →
      TransientB x code hw c i done fw n t w w' ds (.redirect pc' :: sc)
    /-- Load fed a store's value (entry `idx`): own word, or another where hardware forwards by prediction, as in A. -/
  | forward {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg}
    {order : Order}
      {ty width v lb a' : Nat} {sc : List TChoice} (idx : Nat) :
      code.instr t.pc = some (.load r k off order ty width) → fw[idx]? = some (a', v) →
      (a' = t.addr k off ∨ hw.storeBypass = true) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view x i (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf x i (t.put r v lb).next (.load r k off order ty width)))
          w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view x i (.load r k
        off order ty width)) + ds) (.forward idx :: sc)
  /-- A lock, a join, a stop or a domain switch is passed with the registers the run has, as in A. -/
  | pass {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {ins : Instr} {sc : List
    TChoice} :
      code.instr t.pc = some ins → (ins.passable = true ∨ ∃ d, ins = .switchDomain d) →
      TransientB x code hw c i (done ++ [(c, hw.dur ins w (t.view x i ins))]) fw n t.next (hw.touch w ins (t.touchOf x
        i t.next ins)) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur ins w (t.view x i ins) + ds) (.pass :: sc)
  /-- An allocation runs transiently and hands the handle register a cell at any base the script names, as in A. -/
  | alloc {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {k size : Reg} {label
    kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.alloc k size label kind purpose layout exec) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.alloc k size label kind purpose layout exec) w (t.view x i
        (.alloc k size label kind purpose layout exec)))]) fw n { t with
        cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r,
        pc := t.pc + 1 }
        (hw.touch w (.alloc k size label kind purpose layout exec)
          (t.touchOf x i { t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }
            (.alloc k size label kind purpose layout exec))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.alloc k size label kind purpose layout exec) w (t.view
        x i (.alloc k size label kind purpose layout exec)) + ds) (.alloc base :: sc)
  /-- A reporting allocation runs transiently as an allocation, reporting success in its status register. -/
  | allocS {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {k st size : Reg}
    {label kind purpose : Nat}
      {layout : Nat → Option (Nat × Nat)} {exec : Bool} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.allocS k st size label kind purpose layout exec) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.allocS k st size label kind purpose layout exec) w (t.view x i
        (.allocS k st size label kind purpose layout exec)))]) fw n (({ t with
        cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r,
        pc := t.pc + 1 }).put st 1 0)
        (hw.touch w (.allocS k st size label kind purpose layout exec)
          (t.touchOf x i (({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }).put
            st 1 0) (.allocS k st size label kind purpose layout exec))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.allocS k st size label kind purpose layout exec) w
        (t.view x i (.allocS k st size label kind purpose layout exec)) + ds) (.alloc base :: sc)
  /-- A choice the run cannot take where it stands ends the run there, as in A. -/
  | squash {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {t : TCtl} {w : Nat} {ch : TChoice} {sc : List TChoice} :
      ¬ ch.FitsB x code hw c i fw t → TransientB x code hw c i done fw 0 t w w 0 (ch :: sc)
  /-- A load takes the word memory holds now at any address, as in A. -/
  | current {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg}
    {order : Order}
      {ty width v lb : Nat} {sc : List TChoice} (a : Nat) :
      code.instr t.pc = some (.load r k off order ty width) → (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      ReadValue x a (visibleUpdate x.durRegion (x.upTo i) a) v →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view x i (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf x i (t.put r v lb).next (.load r k off order ty width)))
          w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view x i (.load r k
        off order ty width)) + ds) (.current a :: sc)
  /-- A page allocation runs transiently as a reporting allocation. -/
  | allocP {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {k st pages : Reg}
    {label purpose : Nat} {sc : List TChoice} (base : Nat) :
      code.instr t.pc = some (.allocP k st pages label purpose) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.allocP k st pages label purpose) w (t.view x i
        (.allocP k st pages label purpose)))]) fw n (({ t with
        cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r,
        pc := t.pc + 1 }).put st 1 0)
        (hw.touch w (.allocP k st pages label purpose)
          (t.touchOf x i (({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }).put
            st 1 0) (.allocP k st pages label purpose))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.allocP k st pages label purpose) w
        (t.view x i (.allocP k st pages label purpose)) + ds) (.alloc base :: sc)
  /-- A load takes the value register `rr` of context `c'` holds at event `i`, with its label
    (the shared register file sampled transiently), gated exactly like `current`. The value is
    reconstructed from the execution: `c'`'s events before `i` read forward (`CtrlFold`) from
    an admissible entry control to the control holding it there, the recorded one where `i` records what
    the environment decided (`Execution.free`). -/
  | regSample {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat} {r k off : Reg}
    {order : Order}
      {ty width v lb : Nat} {sc : List TChoice} (c' : Ctx) (rr : Reg) :
      code.instr t.pc = some (.load r k off order ty width) →
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false) →
      (∃ t0 t' evs, RestartTCtlOk code c' t0 ∧ CtrlFold x code hw c' t0 evs t' ∧
        (∀ f, x.free i = some f → t' = f.ctl c') ∧ v = t'.reg rr ∧
        lb = t'.lab rr ∧
        (∀ p ∈ evs, p.1 < i ∧ x.event p.1 = some p.2 ∧ ((p.2.ctx = c' ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
          p.2 = .crashWarm)) ∧ ∀ j e, x.event j = some e → ((e.ctx = c' ∧ e.ofHw = false) ∨ e = .crash ∨
          e = .crashWarm) → j < i → (j, e) ∈ evs) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.load r k off order ty width) w (t.view x i (.load r k off order ty
        width)))]) fw n (t.put r v lb).next
        (hw.touch w (.load r k off order ty width) (t.touchOf x i (t.put r v lb).next (.load r k off order ty width)))
          w' ds
          sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.load r k off order ty width) w (t.view x i (.load r k
        off order ty width)) + ds) (.regSample c' rr :: sc)
  /-- A division or remainder takes a stale quotient the core forwards, as in A: either the value register
    `rr` of a context `k` (`c' = some k`) holds at event `i` (reconstructed from the execution: `k`'s events
    before `i` read forward (`CtrlFold`) from an admissible entry control), or (`c' = none`) the number `rr`
    the script names, so any value, at the top label joined with the operand and control labels, as a
    forwarded quotient of unknown provenance — labelled never lower, and at top in the second case. Gated
    like `current`, and unless divisions are safe from stale forwarding (`Hw.divStaleSafe`, row 15). -/
  | divStale {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n : Nat} {t : TCtl} {w w' ds : Nat}
    {o : ArithOp} {r a b : Reg} {v lb : Nat} {sc : List TChoice} (c' : Option Ctx) (rr : Reg) :
      code.instr t.pc = some (.arith o r a b) → (o = .div ∨ o = .mod) →
      (hw.bufferSampling = true ∨ hw.specFollowsCode = false ∨ hw.divStaleSafe = false) →
      ((∃ k t0 t' evs, c' = some k ∧ RestartTCtlOk code k t0 ∧ CtrlFold x code hw k t0 evs t' ∧
        (∀ f, x.free i = some f → t' = f.ctl k) ∧ v = t'.reg rr ∧
        lb = joinLabel (t'.lab rr) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab) ∧
        (∀ p ∈ evs, p.1 < i ∧ x.event p.1 = some p.2 ∧ ((p.2.ctx = k ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
          p.2 = .crashWarm)) ∧ ∀ j e, x.event j = some e → ((e.ctx = k ∧ e.ofHw = false) ∨ e = .crash ∨
          e = .crashWarm) → j < i → (j, e) ∈ evs) ∨
        c' = none ∧ v = rr ∧ lb = joinLabel (1 <<< 64) (joinLabel (joinLabel (t.lab a) (t.lab b)) t.ctlLab)) →
      TransientB x code hw c i (done ++ [(c, hw.dur (.arith o r a b) w (t.view x i (.arith o r a b)))]) fw n
        (t.put r v lb).next
        (hw.touch w (.arith o r a b) (t.touchOf x i (t.put r v lb).next (.arith o r a b))) w' ds sc →
      TransientB x code hw c i done fw (n + 1) t w w' (hw.dur (.arith o r a b) w (t.view x i (.arith o r a b)) +
        ds) (.divStale c' rr :: sc)

inductive Thread (x : Execution) (code : Code) (hw : Hw) (c : Ctx) : TCtl → List (Nat × Ev) → Prop where
  /-- A context may stop producing events at any point. -/
  | done (t : TCtl) : Thread x code hw c t []
    /-- Eventless instruction; owes tick + touch of `hw.timingCell dm`, read once, in state `w`, as it runs. -/
  | silent {t t' : TCtl} {ins : Instr} {evs : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins → Silent x hw.hash c (nextIndex x evs) (t.atJoin code.joinAt) ins t' →
      x.DomainAt c (nextIndex x evs) dm → x.uarchAt (nextIndex x evs) (hw.timingCell dm) = w →
      x.LateAt evs →
      Thread x code hw c
        { t' with owed := some ⟨ins, t.view x (nextIndex x evs) ins, t.touchOf x (nextIndex x evs) t' ins,
          hw.timingCell dm, w, false⟩ } evs →
      Thread x code hw c t evs
  /-- An instruction with an event; it owes its tick and its touch. -/
  | emit {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} (dm w : Nat) :
      t.owed = none → code.instr t.pc = some ins →
      Emits x hw (fun ins' => hw.dur ins' w (t.view x i ins')) c i (t.atJoin code.joinAt) ins e t' → x.DomainAt c i dm →
      x.uarchAt i (hw.timingCell dm) = w →
      Thread x code hw c
        { t' with owed := some ⟨ins, t.view x i ins, t.touchOf x i t' ins, hw.timingCell dm, w, false⟩ } evs →
      Thread x code hw c t ((i, e) :: evs)
  /-- The tick of the last instruction charges its duration, from the state its timing cell had when it ran. -/
  | tick {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = false →
      Thread x code hw c { t with owed := some { p with ticked := true } } evs →
      Thread x code hw c t ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)
  /-- The touch of the last instruction changes the state of its timing cell. -/
  | touch {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)} :
      t.owed = some p → p.ticked = true → Thread x code hw c { t with owed := none } evs →
      Thread x code hw c t ((i, .touch c p.cell (hw.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs)
    /-- Transient run between instructions from where it stands (script sends it elsewhere), domain timing cell. -/
  | spec {t : TCtl} {i pc n w ds : Nat} {sc : List TChoice} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → x.DomainAt c i dm → pc = t.pc → n ≤ hw.specWindow →
      (TransientB x code hw c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc ∨
      (hw.stableHw = false ∧ TransientB x code
        { hw with specBarrier := false, specFollowsCode := false, bufferSampling := true, storeBypass := true }
        c i [] [] n { t with pc := pc } (x.uarchAt i (hw.timingCell dm)) w ds sc)) →
      Thread x code hw c t evs → Thread x code hw c t ((i, .spec c pc n (hw.timingCell dm) w sc ds) :: evs)
    /-- Context ends; only stop's tick/touch and still-arriving answers follow, no crash. -/
  | stop {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: evs)
    /-- Context ends; after stop tick/touch + answers a crash: restart as `RestartsAt` allows. -/
  | stopCrash {t t' : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      x.RestartsAt code c k t' → Thread x code hw c t' rest →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) ::
        (evs ++ (k, .crash) :: rest))
  /-- An answer arrives. -/
  | answer {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)} :
      Thread x code hw c t evs → Thread x code hw c t ((i, .recv c m) :: evs)
    /-- A crash: the context starts again from an admissible free entry control. -/
  | crash {t t' : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      x.RestartsAt code c i t' → Thread x code hw c t' evs → Thread x code hw c t ((i, .crash) :: evs)
    /-- Register-faulting hw: a register changes by itself between instructions; event names pc, register, handle. -/
  | glitch {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none →
      Thread x code hw c
        { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q } evs →
      Thread x code hw c t ((i, .glitch c t.pc r v h) :: evs)
  /-- An undeclared party sets a register (handle and IP too, value labelled top) from outside (row 24);
      only hardware without row 24 (`Hw.noUndeclaredAccess = false`) takes this step. -/
  | undSet {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat}
      {evs : List (Nat × Ev)} :
      hw.noUndeclaredAccess = false → t.owed = none →
      Thread x code hw c
        { t.put r v (1 <<< 64) with cap := fun q => if q = r then h else t.cap q, pc := npc } evs →
      Thread x code hw c t ((i, .undSet c t.pc r v h npc) :: evs)
    /-- Context ends; after stop tick/touch + answers a partial reset of this device context:
      it starts again at its entry. -/
  | stopResetDev {t : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      Thread x code hw c (TCtl.init code c) rest →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .resetDev c) :: rest))
    /-- A partial reset of this context, program or device: it starts again from its entry, the rest runs on. -/
  | resetDev {t : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      Thread x code hw c (TCtl.init code c) evs → Thread x code hw c t ((i, .resetDev c) :: evs)
    /-- A warm restart: the context starts again from an admissible free entry control. -/
  | crashWarm {t t' : TCtl} {i : Nat} {evs : List (Nat × Ev)} :
      x.RestartsAt code c i t' → Thread x code hw c t' evs → Thread x code hw c t ((i, .crashWarm) :: evs)
    /-- Context ends; after stop tick/touch + answers a warm restart, then on from an entry. -/
  | stopCrashWarm {t t' : TCtl} {i k : Nat} {evs rest : List (Nat × Ev)} (dm : Nat) :
      t.owed = none → code.instr t.pc = some .stop → x.DomainAt c i dm → Ended x hw c dm i t evs →
      x.RestartsAt code c k t' → Thread x code hw c t' rest →
      Thread x code hw c t ((i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ (k, .crashWarm) :: rest))
    /-- Register-faulting hw: a glitch sets a register and the address (`npc < 2 ^ 64`). -/
  | glitchPc {t : TCtl} {i : Nat} {r : Reg} {v : Nat} {h : Handle} {npc : Nat} {evs : List (Nat × Ev)} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → t.owed = none → npc < 2 ^ 64 →
      Thread x code hw c { t.put r v (t.lab r) with cap := fun q => if q = r then h else t.cap q, pc := npc } evs →
      Thread x code hw c t ((i, .glitchPc c t.pc r v h npc) :: evs)

end Gabbro.Core.Axiomatic
