module

public import Stage0.Senke.Bild.Mehr.Ort.SingleThread
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Runner Runner.IR Runner.Beweis Runner.Mach
  Gabbro.Stage0.Senke.BildLauf

private theorem onlySlot {α : Type} {slots : List (Option α)} {i : Nat} {r : α}
    (one : slots.length = 1) (ready : slots[i]? = some (some r)) : i = 0 := by
  have present := (List.getElem?_eq_some_iff.mp ready).1
  omega

/-- A quiet transition in a one-thread process issues the memory
    operation selected by the reference instruction. Floating-point and
    foreign answers cannot be substituted for that memory request. -/
theorem sc_memory_step_selected {layout : Runner.Beweis.Lay} {before expected after : Cfg (SC layout) (Res T)}
    {events : List Ev} (one : before.ths.length = 1)
    (reference : SCSchritt layout 0 before expected)
    (actual : ProcessStep (SC layout) actI before events after) (quiet : events = []) :
    SCSchritt layout 0 before after := by
  cases actual with
  | tau flush => cases flush
  | @priv i r next ready moved =>
    have selected := onlySlot one ready
    subst i
    cases r <;> cases moved
    exact .priv ready
  | @ask i r next request resume response memory ready asked ordinary answered continued =>
    have selected := onlySlot one ready
    subst i
    cases r with
    | next | fault | unk => cases asked
    | ask actualRequest actualResume =>
      cases asked
      cases continued
      cases reference with
      | priv waiting =>
        rw [ready] at waiting
        cases waiting
      | ask waiting operation _ =>
        rw [ready] at waiting
        cases waiting
        exact .ask ready operation answered
  | exit | cloneNo | clone => cases quiet

/-- Read-blind generated code is deterministic at the request boundary
    even though SC allows an arbitrary second word on a read. -/
theorem SCSchritt.deterministic {layout : Runner.Beweis.Lay} {i : Nat}
    {before first second : Cfg (SC layout) (Res T)}
    (blind : AlleBlind before.ths) (left : SCSchritt layout i before first)
    (right : SCSchritt layout i before second) : first = second := by
  have same := MSchritt.deterministic (sc_mSchritt left (blind i)) (sc_mSchritt right (blind i))
  have bytes := congrArg PCfg.m same
  have threads := congrArg PCfg.ths same
  have memory : first.ms = second.ms := Subtype.ext bytes
  cases first
  cases second
  cases memory
  cases threads
  rfl

/-- At a known memory instruction every possible quiet SC transition
    reaches the same concrete endpoint as the generated instruction. -/
theorem sc_memory_step_exact {layout : Runner.Beweis.Lay} {before expected after : Cfg (SC layout) (Res T)}
    {events : List Ev} (one : before.ths.length = 1) (blind : AlleBlind before.ths)
    (reference : SCSchritt layout 0 before expected)
    (actual : ProcessStep (SC layout) actI before events after) (quiet : events = []) :
    after = expected :=
  (sc_memory_step_selected one reference actual quiet).deterministic blind reference

/-- A counted SC reference through memory operations of the first thread. -/
inductive SCMemoryPrefix (layout : Runner.Beweis.Lay) :
    Cfg (SC layout) (Res T) → Nat → Cfg (SC layout) (Res T) → Prop where
  | nil (state) : SCMemoryPrefix layout state 0 state
  | cons {before middle after count} :
      SCSchritt layout 0 before middle → SCMemoryPrefix layout middle count after →
      SCMemoryPrefix layout before (count + 1) after

/-- A counted reference for slot zero gives its request-level path.
    Read blindness normalizes the auxiliary word of each SC reply. -/
theorem SCMemoryPrefix.solo [Kern] {layout : Runner.Beweis.Lay} {before after : Cfg (SC layout) (Res T)}
    {count : Nat} (path : SCMemoryPrefix layout before count after) {start : T}
    (running : before.ths = [some (.next start)]) :
    ∃ residual, after.ths = [some residual] ∧ SoloLauf start before.ms.1 residual after.ms.1 := by
  have reachable {entry final : Cfg (SC layout) (Res T)} {steps : Nat}
      (suffix : SCMemoryPrefix layout entry steps final) (prior : SCErreichbar layout before entry) :
      SCErreichbar layout before final := by
    induction suffix with
    | nil => exact prior
    | cons step _ ih => exact ih (.schritt prior step)
  have blind : AlleBlind before.ths := running.symm ▸ alleBlind_start start
  have actual := (sc_mErreichbar blind (reachable path .start)).1
  rw [running] at actual
  have follow {cfg : PCfg} (trace : MErreichbar ⟨before.ms.1, [some (.next start)]⟩ cfg) :
      ∃ residual, cfg.ths = [some residual] ∧ SoloLauf start before.ms.1 residual cfg.m := by
    induction trace with
    | start => exact ⟨_, rfl, soloLauf_start _ _⟩
    | @schritt initialCfg finalCfg owner _ step ih =>
      obtain ⟨residual, slots, prior⟩ := ih
      cases step with
      | @priv pointer ready =>
        rw [slots] at ready
        have zero := onlySlot (by simp) ready
        subst owner
        have same : residual = .next pointer := Option.some.inj (Option.some.inj ready)
        rw [same] at prior
        exact ⟨_, by rw [slots]; rfl, prior.priv⟩
      | @ask operation resume answer memory ready responded =>
        rw [slots] at ready
        have zero := onlySlot (by simp) ready
        subst owner
        have same : residual = .ask operation resume := Option.some.inj (Option.some.inj ready)
        rw [same] at prior
        exact ⟨_, by rw [slots]; rfl, prior.ask responded⟩
  exact follow actual

private theorem SCSchritt.slots {layout : Runner.Beweis.Lay} {i : Nat}
    {before after : Cfg (SC layout) (Res T)} (step : SCSchritt layout i before after) :
    after.ths.length = before.ths.length := by
  cases step <;> exact List.length_set

private theorem SCMemoryPrefix.consume_to_boundary {layout : Runner.Beweis.Lay}
    {before expected after : Cfg (SC layout) (Res T)} {taken available : Nat}
    (reference : SCMemoryPrefix layout before available expected)
    (actual : ProcessPrefix (SC layout) actI before [] taken after)
    (one : before.ths.length = 1) (blind : AlleBlind before.ths)
    (bound : taken ≤ available ∨ ∀ next, ¬ ProcessStep (SC layout) actI expected [] next) :
    taken ≤ available ∧ SCMemoryPrefix layout after (available - taken) expected := by
  suffices consume : ∀ {before after : Cfg (SC layout) (Res T)} {events taken},
      ProcessPrefix (SC layout) actI before events taken after →
      events = [] → before.ths.length = 1 → AlleBlind before.ths →
      ∀ {expected available}, SCMemoryPrefix layout before available expected →
        (taken ≤ available ∨ ∀ next, ¬ ProcessStep (SC layout) actI expected [] next) →
        taken ≤ available ∧ SCMemoryPrefix layout after (available - taken) expected from
    consume actual rfl one blind reference bound
  intro initial final events taken run
  induction run with
  | nil =>
    intro _ _ _ target available reference _
    exact ⟨Nat.zero_le _, by simpa only [Nat.sub_zero] using reference⟩
  | cons step _ ih =>
    intro quiet one blind target available reference bound
    obtain ⟨first, remaining⟩ := List.append_eq_nil_iff.mp quiet
    cases reference with
    | nil =>
      rcases bound with within | blocked
      · omega
      · exact (blocked _ (first ▸ step)).elim
    | cons head tail =>
      have same := sc_memory_step_exact one blind head step first
      cases same
      have room := bound.imp Nat.le_of_succ_le_succ id
      obtain ⟨within, rest⟩ := ih remaining (head.slots.trans one) (alleBlind_schritt head blind) tail room
      exact ⟨Nat.succ_le_succ within, by simpa only [Nat.succ_sub_succ_eq_sub] using rest⟩

/-- A silent one-thread execution within the reference length is a
    prefix of that reference, with a uniquely determined remainder. -/
theorem SCMemoryPrefix.consume {layout : Runner.Beweis.Lay}
    {before expected after : Cfg (SC layout) (Res T)} {taken available : Nat}
    (reference : SCMemoryPrefix layout before available expected)
    (actual : ProcessPrefix (SC layout) actI before [] taken after)
    (one : before.ths.length = 1) (blind : AlleBlind before.ths)
    (within : taken ≤ available) :
    SCMemoryPrefix layout after (available - taken) expected :=
  (reference.consume_to_boundary actual one blind (.inl within)).2

private theorem sc_waiting_host_no_silent {layout : Runner.Beweis.Lay}
    {before after : Cfg (SC layout) (Res T)} {events : List Ev}
    {request : Req} {resume : Ans → Res T}
    (waiting : before.ths = [some (.ask (.sys request) resume)])
    (step : ProcessStep (SC layout) actI before events after) (quiet : events = []) : False := by
  have one : before.ths.length = 1 := by simp only [waiting, List.length_cons, List.length_nil]
  have issuer {i : Nat} {r : Res T} (ready : before.ths[i]? = some (some r)) :
      r = .ask (.sys request) resume := by
    rw [onlySlot one ready, waiting] at ready
    exact (Option.some.inj (Option.some.inj ready)).symm
  cases step with
  | tau impossible => cases impossible
  | priv ready moved =>
    have ready := issuer ready
    cases ready
    cases moved
  | ask ready asked _ _ _ =>
    have ready := issuer ready
    cases ready
    cases asked
    cases quiet
  | exit | cloneNo | clone => cases quiet

/-- A generated memory segment ends at its host request. Every silent
    one-thread execution is within the proved segment, including when
    the scheduler has already reached the host request and cannot
    advance it silently. -/
theorem SCMemoryPrefix.consume_until_host {layout : Runner.Beweis.Lay}
    {before expected after : Cfg (SC layout) (Res T)} {taken available : Nat}
    {request : Req} {resume : Ans → Res T}
    (reference : SCMemoryPrefix layout before available expected)
    (waiting : expected.ths = [some (.ask (.sys request) resume)])
    (actual : ProcessPrefix (SC layout) actI before [] taken after)
    (one : before.ths.length = 1) (blind : AlleBlind before.ths) :
    taken ≤ available ∧ SCMemoryPrefix layout after (available - taken) expected :=
  reference.consume_to_boundary actual one blind (.inr fun _ step => sc_waiting_host_no_silent waiting step rfl)

private theorem SCSchritt.no_host_request {layout : Runner.Beweis.Lay}
    {before after : Cfg (SC layout) (Res T)} {i : Nat}
    (step : SCSchritt layout i before after) {control : Res T} {request : Req}
    {resume : Ans → Res (Res T)} (position : before.ths[i]? = some (some control))
    (asks : actI control = .ask (.sys request) resume) : False := by
  cases step with
  | priv ready =>
    rw [ready] at position
    have same := (Option.some.inj (Option.some.inj position)).symm
    subst control
    cases asks
  | ask ready memory =>
    rw [ready] at position
    have same := (Option.some.inj (Option.some.inj position)).symm
    subst control
    have operation := (Res.ask.inj asks).1
    rw [operation] at memory
    cases memory

/-- An observed event from the only running slot occurs at the end of
    its memory reference. The actual observation can use any memory
    system with the same thread controls at that boundary. -/
theorem SCMemoryPrefix.at_observation {layout : Runner.Beweis.Lay} {M : MemSys}
    {start expected : Cfg (SC layout) (Res T)} {before after : Cfg M (Res T)}
    {remaining : Nat} {events : List Ev}
    (reference : SCMemoryPrefix layout start remaining expected)
    (threads : start.ths = before.ths) (one : before.ths.length = 1)
    (observed : ProcessStep M actI before events after) (visible : events ≠ []) :
    remaining = 0 ∧ start = expected := by
  cases reference with
  | nil => exact ⟨rfl, rfl⟩
  | cons first _ =>
    exfalso
    have impossible {i : Nat} {control : Res T} {request : Req} {resume : Ans → Res (Res T)}
        (ready : before.ths[i]? = some (some control))
        (asks : actI control = .ask (.sys request) resume) : False := by
      have index := onlySlot one ready
      subst i
      exact first.no_host_request (threads.symm ▸ ready) asks
    cases observed with
    | tau | priv => exact visible rfl
    | @ask _ _ _ operation _ _ _ ready asked _ _ _ =>
      cases operation with
      | rd | wr | cas | fp => exact visible rfl
      | sys => exact impossible ready asked
    | exit ready asked _ | cloneNo ready asked _ _ _ | clone ready asked _ _ _ _ =>
      exact impossible ready asked

private theorem actI_ask_no_terminal {control : Res T}
    {request : Op} {resume : Ans → Res (Res T)} {reply : Ans} {ending : Ende}
    (asked : actI control = .ask request resume) (stopped : Res.ende (resume reply) = some ending) : False := by
  cases control with
  | next | fault | unk => cases asked
  | ask _ _ =>
    change Res.ask _ _ = Res.ask request resume at asked
    obtain ⟨_, rfl⟩ := Res.ask.inj asked
    cases stopped

private theorem sc_memory_step_continues {layout : Runner.Beweis.Lay}
    {before expected : Cfg (SC layout) (Res T)} {ending : Ende} {events : List Ev}
    (reference : SCSchritt layout 0 before expected) (one : before.ths.length = 1)
    (actual : Tr (SC layout) actI before events ending 1) (quiet : events = []) :
    ending = .lauf := by
  cases actual with
  | tau invalid _ => cases invalid
  | priv _ _ tail | ask _ _ _ _ _ tail => cases tail; rfl
  | stop found stopped =>
    have issuer := onlySlot one found
    subst issuer
    cases reference with
    | priv ready =>
      rw [ready] at found
      cases found
      cases stopped
    | ask ready _ _ =>
      rw [ready] at found
      cases found
      cases stopped
  | askStop _ asked _ _ stopped => exact (actI_ask_no_terminal asked stopped).elim
  | exit | exitGroup | cloneNo | cloneNoStop | clone => cases quiet

private theorem sc_waiting_host_empty_terminal {layout : Runner.Beweis.Lay}
    {state : Cfg (SC layout) (Res T)} {request : Req} {resume : Ans → Res T}
    {ending : Ende} {events : List Ev}
    (waiting : state.ths = [some (.ask (.sys request) resume)])
    (step : Tr (SC layout) actI state events ending 1) (quiet : events = []) : ending = .lauf := by
  cases step with
  | tau impossible _ => cases impossible
  | priv _ _ tail | ask _ _ _ _ _ tail => cases tail; rfl
  | stop ready stopped =>
    have one : state.ths.length = 1 := by simp only [waiting, List.length_cons, List.length_nil]
    rw [onlySlot one ready, waiting] at ready
    have control := (Option.some.inj (Option.some.inj ready)).symm
    cases control
    cases stopped
  | askStop _ asks _ _ stopped => exact (actI_ask_no_terminal asks stopped).elim
  | exit | exitGroup | cloneNo | cloneNoStop | clone => cases quiet

/-- A one-thread memory reference ending at a host request excludes
    every terminal observation before the host is reached. -/
theorem SCMemoryPrefix.no_silent_stop_until_host {layout : Runner.Beweis.Lay}
    {before expected : Cfg (SC layout) (Res T)} {available taken : Nat}
    {request : Req} {resume : Ans → Res T} {ending : Ende}
    (reference : SCMemoryPrefix layout before available expected)
    (waiting : expected.ths = [some (.ask (.sys request) resume)])
    (actual : Tr (SC layout) actI before [] ending taken)
    (one : before.ths.length = 1) (blind : AlleBlind before.ths) : ending = .lauf := by
  by_contra stopped
  obtain ⟨_, earlier, last, steps, path, terminal, events, _⟩ := actual.split_stop stopped
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp events.symm
  obtain ⟨_, remaining⟩ := reference.consume_until_host waiting path one blind
  generalize available - steps = budget at remaining
  cases remaining with
  | nil => exact stopped (sc_waiting_host_empty_terminal waiting terminal rfl)
  | cons next _ =>
    exact stopped (sc_memory_step_continues next (path.silent_slots rfl |>.trans one) terminal rfl)

/-- An actual silent SC run cannot stop while its certified memory
    reference has a next step. This excludes both machine faults and
    unknown instructions before the reference boundary. -/
theorem SCMemoryPrefix.no_terminal {layout : Runner.Beweis.Lay}
    {before expected : Cfg (SC layout) (Res T)} {available taken : Nat} {ending : Ende}
    (reference : SCMemoryPrefix layout before available expected)
    (actual : Tr (SC layout) actI before [] ending taken)
    (one : before.ths.length = 1) (blind : AlleBlind before.ths)
    (within : taken ≤ available) : ending = .lauf := by
  by_contra stopped
  obtain ⟨boundary, earlier, last, steps, takenPath, terminal, events, rfl⟩ := actual.split_stop stopped
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp events.symm
  have remaining := reference.consume takenPath one blind (by omega)
  have active : 0 < available - steps := by omega
  generalize available - steps = count at active remaining
  cases count with
  | zero => omega
  | succ count =>
    cases remaining with
    | cons next _ =>
      exact stopped (sc_memory_step_continues next (takenPath.silent_slots rfl |>.trans one) terminal rfl)

theorem SCMemoryPrefix.trans {layout : Runner.Beweis.Lay}
    {before middle after : Cfg (SC layout) (Res T)} {first second : Nat}
    (a : SCMemoryPrefix layout before first middle)
    (b : SCMemoryPrefix layout middle second after) :
    SCMemoryPrefix layout before (second + first) after := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

/-- Before issuing a syscall or creating another thread, a terminal IR
    observation is the same terminal control in its SC projection. -/
private theorem image_silent_terminal_sc [Kern]
    {before : Cfg imageTSO (Res T)} {events : List Ev} {ending : Ende}
    (terminal : Tr imageTSO actI before events ending 1) (quiet : events = []) (stop : ending ≠ .lauf) :
    Tr (SC L0) actI (singleThreadSC (imageToTSO before)) [] ending 1 := by
  cases terminal with
  | tau _ rest | priv _ _ rest | ask _ _ _ _ _ rest =>
    cases rest
    exact (stop rfl).elim
  | stop found finished => exact .stop found finished
  | askStop _ asked _ _ finished => exact (actI_ask_no_terminal asked finished).elim
  | exit | exitGroup | cloneNo | cloneNoStop | clone => cases quiet

/-- Every terminal observation in a silent one-thread IR execution
    projects to a terminal SC observation of the same kind. Private
    TSO buffer drains can only shorten the projected execution. -/
theorem image_silent_trace_sc [Kern] {before : Cfg imageTSO (Res T)}
    {ending : Ende} {count : Nat}
    (run : Tr imageTSO actI before [] ending count) (stop : ending ≠ .lauf)
    (one : before.ths.length = 1) (buffers : PrivateBuffers singleThreadFootprint before.ms.1) :
    ∃ steps, steps ≤ count ∧ Tr (SC L0) actI (singleThreadSC (imageToTSO before)) [] ending steps := by
  obtain ⟨middle, earlier, last, steps, taken, terminal, labels, rfl⟩ := run.split_stop stop
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp labels.symm
  obtain ⟨_, count, bound, projected⟩ := tso_silent_single_thread (image_prefix_tso taken) rfl one buffers
  exact ⟨1 + count, by omega, projected.prepend (image_silent_terminal_sc terminal rfl stop)⟩

theorem frame_slot_byte {memory : Mem} {fp : W} {K index offset : Nat}
    (frame : FrameOK memory fp K) (slotFits : index < K) (inWord : offset < 8) :
    inSlots fp 0 K (slot fp (BitVec.ofNat 64 index) + BitVec.ofNat 64 offset) := by
  have address := slot_toNat frame.room slotFits
  simp only [inSlots, Nat.mul_zero, Nat.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat, address]
  rw [Nat.mod_eq_of_lt (a := offset) (by omega), Nat.mod_eq_of_lt (by have := frame.lt; omega)]
  omega

/-- Agreement on the installed code and frame bytes transports decoding
    and every frame-word permission. -/
theorem code_frame_of_agreement {memory restricted : Mem} {pc fp : W} {slots : Nat}
    {code : List II} {reads writes : W → Prop} (decoded : CodeAt memory pc code)
    (frame : FrameOK memory fp slots) (nowrap : pc.toNat + 16 * code.length < 2 ^ 64)
    (frameWrites : ∀ byte, inSlots fp 0 slots byte → writes byte)
    (writableRead : ∀ byte, writes byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte)
    (agree : MaskedAgreement reads writes restricted memory) :
    FrameOK restricted fp slots ∧ CodeAt restricted pc code := by
  have frameReads := fun byte inside => writableRead byte (frameWrites byte inside)
  refine ⟨⟨frame.lt, fun index present => ?_, fun index present => ?_⟩, ?_⟩
  · rw [Mem.all_congr (fun offset valid => (agree.1 _ (frameReads _ (frame_slot_byte frame present valid))).2)]
    exact frame.rd index present
  · rw [Mem.all_congr (fun offset valid => agree.2 _ (frameWrites _ (frame_slot_byte frame present valid)))]
    exact frame.wr index present
  · intro index present
    let atInstruction := pc + BitVec.ofNat 64 (16 * index)
    have address (offset : Nat) (inside : offset < 16) :
        reads (atInstruction + BitVec.ofNat 64 offset) := by
      have natural : (atInstruction + BitVec.ofNat 64 offset).toNat = pc.toNat + 16 * index + offset := by
        simp only [atInstruction, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := 16 * index + offset) (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      apply codeReads <;> rw [natural] <;> omega
    have opcode : restricted.rd8 atInstruction = memory.rd8 atInstruction := by
      have pair := agree.1 atInstruction (by simpa using address 0 (by decide))
      simp only [Mem.rd8, pair.1, pair.2]
    have operand (offset : Nat) (fits : offset + 4 ≤ 16) :
        restricted.rd32 (atInstruction + BitVec.ofNat 64 offset) =
          memory.rd32 (atInstruction + BitVec.ofNat 64 offset) := by
      have input (j : Nat) (inside : j < 4) :
          reads (atInstruction + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact address (offset + j) (by omega)
      simp only [Mem.rd32,
        Mem.all_congr (fun j inside => (agree.1 _ (input j inside)).2),
        Mem.le_congr (fun j inside => (agree.1 _ (input j inside)).1)]
    have original := decoded index present
    exact ⟨opcode.trans original.op, (operand 4 (by decide)).trans original.f1,
      (operand 8 (by decide)).trans original.f2, (operand 12 (by decide)).trans original.f3⟩

/-- Restricting permissions leaves the verified code and frame intact. -/
theorem maskMemory_code_frame [Kern] {memory : Mem} {pc fp : W} {slots : Nat}
    {code : List II} {reads writes : W → Prop} (decoded : CodeAt memory pc code)
    (frame : FrameOK memory fp slots) (nowrap : pc.toNat + 16 * code.length < 2 ^ 64)
    (frameWrites : ∀ byte, inSlots fp 0 slots byte → writes byte)
    (writableRead : ∀ byte, writes byte → reads byte)
    (codeReads : ∀ byte, pc.toNat ≤ byte.toNat → byte.toNat < pc.toNat + 16 * code.length → reads byte) :
    let restricted := maskMemory reads writes memory
    FrameOK restricted fp slots ∧ CodeAt restricted pc code :=
  code_frame_of_agreement decoded frame nowrap frameWrites writableRead codeReads
    (maskMemory_agreement reads writes memory writableRead).1


end Gabbro.Stage0.Senke.BildMehr

namespace Gabbro.Stage0

open Runner Runner.IR Runner.Beweis Runner.Mach Senke.BildMehr

/-- Before exhausting a certified memory reference, the mapped native
    image cannot stop in a silent one-thread run. The bound measures
    normalized IR transitions, rather than physical x86 microsteps. -/
theorem MappedImage.no_early_silent_terminal [Kern] {src : String} {reserve : Nat}
    {options : Profil.Options} {output : Emitted src reserve options}
    {start : Cfg imageTSO X86.X} (mapped : MappedImage output start)
    {expected : Cfg (SC L0) (Res T)} {available count : Nat} {ending : Ende}
    (reference : SCMemoryPrefix L0
      (singleThreadSC (imageToTSO (⟨start.ms, [some t4]⟩ : Cfg imageTSO (Res T)))) available expected)
    (run : Tr imageTSO (actX L0) start [] ending count)
    (within : ∀ steps, Tr imageTSO actI ⟨start.ms, [some t4]⟩ [] ending steps → steps ≤ available) :
    ending = .lauf := by
  by_contra stopped
  obtain ⟨_, count, ir⟩ := runner_mt imageTSO_fixed cinv_L0 _ mapped.loader run
  obtain ⟨steps, bound, sc⟩ := image_silent_trace_sc ir stopped rfl (privateBuffers_empty mapped.emptyBuffers)
  have blind : AlleBlind [some t4] := by
    intro thread control found
    have first := onlySlot rfl found
    subst thread
    have same : control = t4 := (Option.some.inj (Option.some.inj found)).symm
    subst control
    exact blind_rd64 _ (fun _ => .next _)
  exact stopped (reference.no_terminal sc rfl blind (bound.trans (within count ir)))

end Gabbro.Stage0
