module

public import Core.Ast.LowLevel.Mem.Enter.Facts

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Annahme Beobachtung

private theorem guestCompartment_hidden : oeffentlich guestCompartment = false := rfl

private theorem guestEndHidden (c : Kontext) (status : Status UInt8 PUnit) :
    EndeSicht (guestProgram k code host) c status = none := by
  cases status <;> simp only [EndeSicht, sichtbar, guestProgram, guestCompartment_hidden, Bool.false_eq_true,
    if_false]

private theorem guestSourceLow {k code host} {s u : MemState}
    (rights : s.rechte = u.rechte) (loans : s.leihen = u.leihen)
    (answers : ∀ c, s.naechsteAntwort c = u.naechsteAntwort c) :
    QuellzustandGleich (guestProgram k code host) s u := by
  refine ⟨?_, ?_, ?_, rights, loans, ?_⟩
  · intro c p visible
    exact (Bool.false_ne_true (guestCompartment_hidden.symm.trans visible)).elim
  · intro c
    rw [guestEndHidden, guestEndHidden]
  · intro byte
    simp only [sichtbar, guestProgram, guestCompartment_hidden, Bool.false_eq_true, if_false]
  · intro c
    simp only [AntwortSicht, answers c]

private theorem guestByteHidden (access : GuestByteAccess) (location : Nat) :
    PlanSicht (guestProgram k code host) (access.plan location) = ([], [], none) := by
  cases access <;>
    simp only [GuestByteAccess.plan, PlanSicht, plan, guestProgram, guestCompartment_hidden,
      List.filter_nil, List.filter_cons, List.filterMap_nil, List.filterMap_cons,
      Bool.and_false, Bool.false_eq_true, if_false, Option.elim_none]

private theorem guestSourceStep {k code host op c s w p u}
    (step : FormSchritt (guestProgram k code host) op c s w p u) :
    QuellzustandGleich (guestProgram k code host) s u ∧
    PlanSicht (guestProgram k code host) p = ([], [], none) := by
  obtain ⟨head, rule⟩ := step
  clear head
  rcases op with op | guest
  · cases w with
    | inr _ => exact False.elim rule
    | inl ordinary =>
      obtain ⟨frame, eval, eq, rfl⟩ :=
        (show MemInstruction.step k.plattform.ziel op c s ordinary [p] u from rule)
      cases (List.cons.inj eq).1
      clear rule eval eq
      constructor
      · cases op <;> exact guestSourceLow rfl rfl (fun _ => rfl)
      · cases op <;> try rfl
        case flushSpace name =>
          cases h : (MemInstruction.flushSpace name).abschluss s c <;>
            simp only [MemInstruction.schrittPlan, h, Option.elim, PlanSicht, plan, List.filter_nil,
              List.filterMap_nil]
  · cases guest with
    | enterVm vmId cpuId =>
      cases w with
      | inl _ => exact False.elim rule
      | inr choice =>
        obtain ⟨launch, selected, _, eq, action⟩ :=
          (show guestMachineStep k.plattform.ziel vmId cpuId c s choice [p] u from rule)
        cases (List.cons.inj eq).1
        constructor
        · cases action <;> exact guestSourceLow rfl rfl (fun _ => rfl)
        · cases action with
          | byte _ _ _ => exact guestByteHidden _ _
          | proceed _ | exit _ _ _ => rfl
    | injectInterrupt vmId cpuId vector =>
      cases w with
      | inr _ => exact False.elim rule
      | inl _ =>
        obtain ⟨_, _, eq, rfl⟩ :=
          (show injectInterruptStep k.plattform.ziel vmId cpuId vector c s [p] u from rule)
        cases (List.cons.inj eq).1
        exact ⟨guestSourceLow rfl rfl (fun _ => rfl), rfl⟩
    | copyVm copy =>
      cases w with
      | inl _ =>
        obtain ⟨_, _, eq, rfl⟩ :=
          (show copy.step k.plattform.ziel c s (.inl ()) [p] u from rule)
        cases List.singleton_inj.mp eq
        exact ⟨guestSourceLow rfl rfl (fun _ => rfl), rfl⟩
      | inr decision =>
        obtain ⟨_, _, _, _, _, _, byte, eq, rfl⟩ :=
          (show copy.step k.plattform.ziel c s (.inr decision) [p] u from rule)
        cases List.singleton_inj.mp eq
        cases byte <;> exact ⟨guestSourceLow rfl rfl (fun _ => rfl), guestByteHidden _ _⟩
    | createNestedVcpu vmId cpuId pc width =>
      cases w with
      | inr _ => exact False.elim rule
      | inl _ =>
        obtain ⟨_, _, eq, rfl⟩ :=
          (show createNestedVcpuStep k.plattform.ziel vmId cpuId pc width c s [p] u from rule)
        cases List.singleton_inj.mp eq
        exact ⟨guestSourceLow rfl rfl (fun _ => rfl), rfl⟩
    | enterNestedVm vmId cpuId =>
      cases w with
      | inl _ => exact False.elim rule
      | inr decision =>
        cases decision <;> try exact False.elim rule
        case nested choice =>
          obtain ⟨_, _, _, eq, action⟩ :=
            (show nestedGuestStep k.plattform.ziel vmId cpuId c s choice [p] u from rule)
          cases List.singleton_inj.mp eq
          constructor
          · cases action <;> exact guestSourceLow rfl rfl (fun _ => rfl)
          · cases action <;> first | exact guestByteHidden _ _ | rfl
    | assignVmDevice device vmId =>
      cases w with
      | inr _ => exact False.elim rule
      | inl _ =>
        obtain ⟨_, _, eq, rfl⟩ :=
          (show assignVmDeviceStep k.plattform.ziel device vmId c s [p] u from rule)
        cases (List.cons.inj eq).1
        exact ⟨guestSourceLow rfl rfl (fun _ => rfl), rfl⟩

theorem guestProgramFlussLokal (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) : FlussLokal (guestProgram k code host) := by
  constructor
  · intro s u low
    have same : s.regions = u.regions := congrArg (fun p => p.2.2.1) low
    apply guestSourceLow
    · simp only [I.startzustand, guestProgram, memProgram, Zustand.start, memBoot, same]
    · rfl
    · intro c; rfl
  · intro op
    constructor
    · intro c s w p u took
      refine ⟨⟨rfl, fun _ _ _ mem => (List.not_mem_nil mem).elim⟩, ?_⟩
      intro _
      obtain ⟨low, plan⟩ := guestSourceStep took
      exact ⟨low, plan, rfl⟩
    · intro impossible
      exact (Bool.false_ne_true (guestCompartment_hidden.symm.trans impossible)).elim

private theorem hostGuestExecution {t c s u p trace next}
    (execute : FuehrtSchrittAus guestMachineSetup t c s u p trace next) :
    FuehrtSchrittAus memSetup t c s u p trace next := by
  obtain ⟨frame, reads, locks, mid, action, memory, eq⟩ := execute
  have transfer {act locks events mid}
      (source : FuehrtAus guestMachineSetup t c s u act locks events mid) :
      FuehrtAus memSetup t c s u act locks events mid := by
    cases source <;> constructor <;> assumption
  exact ⟨frame, reads, locks, mid, transfer action, memory, eq⟩

theorem guestProgramAussenLokal (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) : AussenLokal (guestProgram k code host) := by
  let E := guestProgram k code host
  refine ⟨Aussen.zulassung_m2 _, ?_⟩
  apply aussen_gueltig_aus_kontext
  intro run t s c w trace next step
  cases step with
  | kontext normal ready rule execute =>
    obtain ⟨op, head, impl⟩ := rule
    rcases op with op | guest
    · cases w with
      | inr _ => exact False.elim impl
      | inl ordinary =>
        have instruction : op.step k.plattform.ziel c s ordinary [_] _ := impl
        have copy := instruction
        obtain ⟨_, evaluated, _, _⟩ := copy
        obtain ⟨rfl, rfl⟩ := MemInstruction.vollzugGenau evaluated instruction (hostGuestExecution execute)
        refine ⟨⟨?_, [], ?_, fun _ mem => (List.not_mem_nil mem).elim⟩, ?_⟩
        · intro _ mem
          obtain ⟨_, eq⟩ := MemInstruction.schrittSpur_aussen mem
          cases eq
        · cases op <;> exact (List.append_nil _).symm
        · cases op <;> exact fun h => h
    · cases guest with
      | enterVm vmId cpuId =>
        obtain ⟨outside, launch, bound, action⟩ :=
          guestEnterFrame (k := k) (code := code) (host := host) head
            (.kontext normal ready ⟨_, head, impl⟩ execute)
        have effects : next.buchung.wirkungen = s.buchung.wirkungen ∧
            (OffeneGriffeEigen s → OffeneGriffeEigen next) := by
          rcases action with ⟨_, _, _, _, _, _, _, _, _, eq⟩ |
            ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, _, _, _, _, _, eq⟩ <;> rw [eq] <;> exact ⟨rfl, id⟩
        refine ⟨⟨?_, [], effects.1.trans (List.append_nil _).symm,
          fun _ mem => (List.not_mem_nil mem).elim⟩, effects.2⟩
        rw [outside]
        exact fun _ mem => (List.not_mem_nil mem).elim
      | injectInterrupt vmId cpuId vector =>
        cases w with
        | inr _ => exact False.elim impl
        | inl _ =>
          obtain ⟨frame, _, eq, rfl⟩ :=
            (show injectInterruptStep k.plattform.ziel vmId cpuId vector c s [_] _ from impl)
          cases (List.cons.inj eq).1
          have graph : (frame.advance c s).graph = s.graph := rfl
          obtain ⟨outside, _, rfl⟩ := guestInternalExact graph execute
          refine ⟨⟨?_, [], (List.append_nil _).symm,
            fun _ mem => (List.not_mem_nil mem).elim⟩, id⟩
          rw [outside]
          exact fun _ mem => (List.not_mem_nil mem).elim
      | copyVm copy =>
        have effects : trace.aussen = [] ∧ next.buchung.wirkungen = s.buchung.wirkungen ∧
            (OffeneGriffeEigen s → OffeneGriffeEigen next) := by
          cases w with
          | inl _ =>
            obtain ⟨outcome, _, eq, rfl⟩ :=
              (show copy.step k.plattform.ziel c s (.inl ()) [_] _ from impl)
            cases List.singleton_inj.mp eq
            have graph : (copy.update s c outcome).graph = s.graph := rfl
            obtain ⟨outside, _, rfl⟩ := guestInternalExact graph execute
            exact ⟨outside, rfl, id⟩
          | inr decision =>
            obtain ⟨_, _, _, _, _, _, byte, eq, rfl⟩ :=
              (show copy.step k.plattform.ziel c s (.inr decision) [_] _ from impl)
            cases List.singleton_inj.mp eq
            cases byte <;>
              obtain ⟨_, outside, frame, _⟩ := GuestByteAccess.executeWith_iff.mp execute <;>
              rw [frame] <;> exact ⟨outside, rfl, id⟩
        refine ⟨⟨?_, [], effects.2.1.trans (List.append_nil _).symm,
          fun _ mem => (List.not_mem_nil mem).elim⟩, effects.2.2⟩
        rw [effects.1]
        exact fun _ mem => (List.not_mem_nil mem).elim
      | createNestedVcpu vmId cpuId pc width =>
        cases w with
        | inr _ => exact False.elim impl
        | inl _ =>
          obtain ⟨frame, _, eq, rfl⟩ :=
            (show createNestedVcpuStep k.plattform.ziel vmId cpuId pc width c s [_] _ from impl)
          cases List.singleton_inj.mp eq
          have graph : (frame.advance c s).graph = s.graph := rfl
          obtain ⟨outside, _, rfl⟩ := guestInternalExact graph execute
          refine ⟨⟨?_, [], (List.append_nil _).symm, fun _ mem => (List.not_mem_nil mem).elim⟩, id⟩
          rw [outside]
          exact fun _ mem => (List.not_mem_nil mem).elim
      | enterNestedVm vmId cpuId =>
        have effects : trace.aussen = [] ∧ next.buchung.wirkungen = s.buchung.wirkungen ∧
            (OffeneGriffeEigen s → OffeneGriffeEigen next) := by
          cases w with
          | inl _ => exact False.elim impl
          | inr decision =>
            cases decision <;> try exact False.elim impl
            case nested choice =>
              obtain ⟨_, _, _, eq, action⟩ :=
                (show nestedGuestStep k.plattform.ziel vmId cpuId c s choice [_] _ from impl)
              cases List.singleton_inj.mp eq
              have graph := action.graphEq
              cases action with
              | hypervisorByte _ _ _ _ | guestByte _ _ _ _ =>
                obtain ⟨_, outside, frame, _⟩ := GuestByteAccess.executeWith_iff.mp execute
                rw [frame]
                exact ⟨outside, rfl, id⟩
              | control _ _ | guestFault _ _ _ | guestExit _ _ _ _ | hostFault _ _ _ _ | hostExit _ _ _ _ | proceed _ =>
                obtain ⟨outside, _, rfl⟩ := guestInternalExact graph execute
                exact ⟨outside, rfl, id⟩
        refine ⟨⟨?_, [], effects.2.1.trans (List.append_nil _).symm,
          fun _ mem => (List.not_mem_nil mem).elim⟩, effects.2.2⟩
        rw [effects.1]
        exact fun _ mem => (List.not_mem_nil mem).elim
      | assignVmDevice device vmId =>
        cases w with
        | inr _ => exact False.elim impl
        | inl _ =>
          obtain ⟨frame, _, eq, rfl⟩ :=
            (show assignVmDeviceStep k.plattform.ziel device vmId c s [_] _ from impl)
          cases (List.cons.inj eq).1
          have graph : (frame.advance c s).graph = s.graph := rfl
          obtain ⟨outside, _, rfl⟩ := guestInternalExact graph execute
          refine ⟨⟨?_, [], (List.append_nil _).symm,
            fun _ mem => (List.not_mem_nil mem).elim⟩, id⟩
          rw [outside]
          exact fun _ mem => (List.not_mem_nil mem).elim

theorem guestProgramAkzeptiert (k : Katalog) (code : List GuestProgramInstruction)
    (host : Option MemVirtHost) (catalogue : KatalogWohlgeformt k) :
    Akzeptiert (guestProgram k code host) := by
  let E := guestProgram k code host
  refine ⟨⟨catalogue, guestProgramRule_local k code host, guestProgramAussenLokal k code host,
    guestProgramFlussLokal k code host, schrankenLokal_leer rfl rfl rfl,
    abschnittWartefrei_ohne_blockade _ (fun _ _ _ no => no), ?_, List.nodup_nil⟩, ?_, ?_⟩
  · refine ⟨eineTabelle_akzeptiert, fun _ _ _ _ _ c _ _ _ _ _ _ _ _ => ⟨?_, ?_⟩⟩
    · intro _ _ _ _
      exact fun foreign => foreign (Or.inl rfl)
    · intro _ _ d _
      exact fun foreign => foreign (Or.inl rfl)
  · intro run conforms
    change (∀ pred ∈ (E.quelltabellen.klauseln).voraus, _) ∧
      (∀ _ : I.Schnitt E run, ∀ pred ∈ (E.quelltabellen.klauseln).invariant, _) ∧
      ∀ _ : I.Schnitt E run, _ → ∀ pred ∈ (E.quelltabellen.klauseln).sicher, _
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ guard
      exact guard.elim
    · intro _ _ _ waiting
      obtain ⟨C, ⟨c, member⟩, blocked⟩ := waiting
      obtain ⟨_, absent, _, _, _⟩ := blocked c member
      exact absent.elim
    · intro _ _ _ _ _ _ nonzero
      exact (nonzero rfl).elim

end Gabbro.Core.Ast.LowLevel
