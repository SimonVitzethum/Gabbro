module

public import Core.Beobachtung.Speicherverwaltung
public import Core.Ast.LowLevel.Mem.Proofs.Flush.Origins

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Ast.LowLevel

/-- The complete memory-control state. The receipt payload is determined by the common
    physical schedule and earlier sends, while the public coupling names only delivery IDs. -/
structure MemKontrollgleich (left right : MemState) : Prop where
  lokal : left.lokal = right.lokal
  status : left.status = right.status
  kerne : left.kerne = right.kerne
  rechte : left.rechte = right.rechte
  leihen : left.leihen = right.leihen
  epoche : left.epoche = right.epoche
  zustellungen : left.zustellungen = right.zustellungen
  software : left.software = right.software

theorem MemKontrollgleich.refl (s : MemState) : MemKontrollgleich s s := by
  constructor <;> rfl

theorem MemKontrollgleich.symm {s u : MemState} (same : MemKontrollgleich s u) :
    MemKontrollgleich u s :=
  ⟨same.lokal.symm, same.status.symm, same.kerne.symm, same.rechte.symm, same.leihen.symm,
    same.epoche.symm, same.zustellungen.symm, same.software.symm⟩

theorem MemKontrollgleich.trans {s u v : MemState} (left : MemKontrollgleich s u)
    (right : MemKontrollgleich u v) : MemKontrollgleich s v :=
  ⟨left.lokal.trans right.lokal, left.status.trans right.status, left.kerne.trans right.kerne,
    left.rechte.trans right.rechte, left.leihen.trans right.leihen, left.epoche.trans right.epoche,
    left.zustellungen.trans right.zustellungen, left.software.trans right.software⟩

theorem MemKontrollgleich.geliefert {s u : MemState} (same : MemKontrollgleich s u) :
    s.geliefert = u.geliefert :=
  congrArg (List.map Zustellung.id) same.zustellungen

theorem MemKontrollgleich.eval {s u : MemState} (same : MemKontrollgleich s u)
    (target : ZielDaten) (op : MemInstruction) (c : Kontext) :
    op.evaluate target s c = op.evaluate target u c :=
  op.evaluate_congr_cores target c same.lokal same.rechte same.leihen same.kerne

theorem MemKontrollgleich.head {s u : MemState} (same : MemKontrollgleich s u)
    (target : ZielDaten) (code : List MemInstruction) (c : Kontext) :
    memHead target code s c = memHead target code u c := by
  have handler : memHandlerHead code s c = memHandlerHead code u c := by
    unfold memHandlerHead memHandlerHeadFor
    cases c <;>
      simp only [Bool.not_false, if_true, same.lokal, same.kerne, same.epoche, memDeliveredSend, same.zustellungen]
  unfold memHead
  rw [same.status]
  cases u.status c <;> try rfl
  by_cases entry : c = entryContext
  · simp only [if_pos entry, same.lokal, Option.bind_eq_bind, same.eval]
  · simp only [if_neg entry, handler, Option.bind_eq_bind, same.eval]

theorem MemKontrollgleich.successor {s u : MemState} (same : MemKontrollgleich s u)
    (f : MemInstruction) (frame : MemFrame) (t : Nat) (c : Kontext) :
    MemKontrollgleich (f.successor frame t c s) (f.successor frame t c u) := by
  obtain ⟨locals, status, cores, rights, loans, epoch, delivered, queue⟩ := same
  cases s
  cases u
  cases locals
  cases status
  cases cores
  cases rights
  cases loans
  cases epoch
  cases delivered
  cases queue
  cases f <;> constructor <;> rfl

private theorem MemKontrollgleich.delivery {s u : MemState} (same : MemKontrollgleich s u)
    {g h : Gelegenheit} (mode : g.softwareAuswahl = h.softwareAuswahl)
    (core : Nat) (id : Nat × Nat) (irq : Unterbrechung) (c : Kontext) (nmi : Bool)
    (graph graph' : SpeicherGraph Nat UInt8) :
    MemKontrollgleich
      { Zustellzustand s g core id irq c nmi with graph := graph }
      { Zustellzustand u h core id irq c nmi with graph := graph' } := by
  constructor <;>
    simp only [Zustellzustand, Zustandseintritt, selectedSoftwareSend, mode, same.lokal,
      same.status, same.kerne, same.rechte, same.leihen, same.epoche, same.zustellungen, same.software]

private theorem noAnswer {k : Katalog} {hw : HwLauf} {cut : Nat} {s next : MemState}
    {a : AntwortEreignis} {trace : SchrittSpur Nat UInt8} (empty : s.fragen = [])
    (answer : AntwortSchritt memSetup k hw cut a s trace next) : False := by
  obtain ⟨q, member, _⟩ := answer.1.2.2.2.1
  rw [empty] at member
  exact List.not_mem_nil member

private theorem mem_questions_empty {k code hw t} {s next : MemState} {label : MemLabel}
    (step : ImplSchritt memSetup (memProgram k code).system k hw t s label next)
    (empty : s.fragen = []) : next.fragen = [] := by
  cases step with
  | kontext quiet ready rule carried =>
    obtain ⟨op, _, _, _, _, rfl⟩ :=
      memKontextSchrittGenau (.kontext quiet ready rule carried)
    cases op <;> exact empty
  | antwort _ delivered => exact (noAnswer empty delivered).elim
  | interrupt _ delivered =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, installed⟩ := delivered
    rw [installed]
    exact empty
  | absturz crash =>
    rw [crash.genau.2]
    exact empty
  | iommu dma => rw [dma.frame]; exact empty

private theorem scheduledChoice {k code hw h t} {s next : MemState} {label : MemLabel}
    (valid : AngebotGueltig k h (hw.angebot t) (hw.interruptUrsprung t))
    (empty : s.fragen = [])
    (step : ImplSchritt memSetup (memProgram k code).system k hw t s label next) :
    label.1 = (if (hw.angebot t).crash then .absturz else
      match (hw.angebot t).core with
      | some core => ((s.kerne core).laeuft.map (fun c => .kontext c ())).getD .absturz
      | none => ((hw.angebot t).zustellAuswahl.map (fun p => .interrupt p.2.1)).getD .absturz) := by
  cases step with
  | kontext quiet ready _ _ =>
    obtain ⟨core, opportunity, active, _⟩ := ready
    change (hw.angebot t).core = some core at opportunity
    simp only [quiet, Bool.false_eq_true, if_false, opportunity, active, Option.map_some,
      Option.getD_some]
  | antwort _ answer => exact (noAnswer empty answer).elim
  | interrupt quiet delivery =>
    obtain ⟨_, _, _, _, _, pending, _, _, _, _, _⟩ := delivery
    have selected := pending.2.2.2.2
    have reserved := (valid.interrupt_reserviert selected).1
    simp only [quiet, Bool.false_eq_true, if_false, reserved, selected, Option.map_some, Option.getD_some]
  | absturz crash =>
    simp only [crash.1.2, if_true]
  | iommu _ => exact (Bool.false_ne_true (by assumption)).elim

private theorem sameChoiceSuccessor {k code hw h t} {s next other : MemState} {left right : MemLabel}
    (valid : AngebotGueltig k h (hw.angebot t) (hw.interruptUrsprung t))
    (empty : s.fragen = [])
    (first : ImplSchritt memSetup (memProgram k code).system k hw t s left next)
    (second : ImplSchritt memSetup (memProgram k code).system k hw t s right other) :
    MemKontrollgleich next other := by
  have choice := (scheduledChoice valid empty first).trans (scheduledChoice valid empty second).symm
  obtain ⟨tag, trace⟩ := left
  obtain ⟨tag', trace'⟩ := right
  change tag = tag' at choice
  subst tag'
  cases tag with
  | kontext c w =>
    obtain ⟨op, frame, head, eval, _, nextEq⟩ := memKontextSchrittGenau first
    obtain ⟨op', frame', head', eval', _, otherEq⟩ := memKontextSchrittGenau second
    cases Option.some.inj (head.symm.trans head')
    cases Option.some.inj (eval.symm.trans eval')
    rw [nextEq, otherEq]
    exact .refl _
  | antwort a =>
    cases first with
    | antwort _ arrived => exact (noAnswer empty arrived).elim
  | interrupt id =>
    cases first with
    | interrupt _ first =>
      cases second with
      | interrupt _ second =>
        obtain ⟨core, irq, c, nmi, _, pending, takes, _, _, _, nextEq⟩ := first
        obtain ⟨core', irq', c', nmi', _, pending', takes', _, _, _, otherEq⟩ := second
        have selected := Option.some.inj (pending.2.2.2.2.symm.trans pending'.2.2.2.2)
        have sameCore : core = core' := congrArg Prod.fst selected
        have sameIrq : irq = irq' := congrArg (fun p => p.2.2) selected
        subst core'
        subst irq'
        cases takes <;> cases takes'
        all_goals
          rw [nextEq, otherEq]
          exact (MemKontrollgleich.refl s).delivery rfl _ _ _ _ _ _ _
  | absturz =>
    cases first with
    | absturz crashed =>
      cases second with
      | absturz crashed' =>
        rw [crashed.genau.2, crashed'.genau.2]
        exact .refl _
  | iommu _ _ =>
    cases first with
    | iommu _ => exact (Bool.false_ne_true (by assumption)).elim

private theorem public_core {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) (t : Nat) :
    (ρ₁.hw.angebot t).core = (ρ₂.hw.angebot t).core :=
  congrArg (fun p => (p.1 t).1) pair.politik

private theorem public_interrupt {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) (t : Nat) :
    (ρ₁.hw.angebot t).interrupt = (ρ₂.hw.angebot t).interrupt :=
  congrArg (fun p => (p.1 t).2.1) pair.politik

private theorem public_signals {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) (t : Nat) :
    (ρ₁.hw.angebot t).interrupts = (ρ₂.hw.angebot t).interrupts :=
  congrArg (fun p => (p.1 t).2.2.1) pair.politik

private theorem public_crash {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) (t : Nat) :
    (ρ₁.hw.angebot t).crash = (ρ₂.hw.angebot t).crash :=
  congrArg (fun p => (p.1 t).2.2.2.2.2.1) pair.politik

private theorem mirrorStep {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂)
    {t : Nat} {s u next : MemState} {label : MemLabel}
    (same : MemKontrollgleich s u) (empty : s.fragen = []) (graph : u.SpeicherGut)
    (step : ImplSchritt memSetup (memProgram k code).system k ρ₁.hw t s label next) :
    ∃ label' other, ImplSchritt memSetup (memProgram k code).system k ρ₂.hw t u label' other ∧
      MemKontrollgleich next other := by
  cases step with
  | kontext normal ready rule execute =>
    rename_i _ _ _ actor w
    obtain ⟨op, frame, head, evaluation, _, installed⟩ :=
      memKontextSchrittGenau (.kontext normal ready rule execute)
    obtain ⟨core, opportunity, active, live⟩ := ready
    have eligible : KannSchreiten ρ₂.hw t actor u := by
      refine ⟨core, ?_, ?_, ?_⟩
      · change (ρ₂.hw.angebot t).core = some core
        rw [← public_core pair t]
        exact opportunity
      · rw [← same.kerne]
        exact active
      · rw [← same.status]
        exact live
    have head' : (memProgram k code).system.kopf u actor = some op := by
      change memHead k.plattform.ziel code u actor = some op
      rw [← same.head]
      exact head
    have eval' : op.evaluate k.plattform.ziel u actor = some frame :=
      (same.eval _ _ _).symm.trans evaluation
    have normal' := (public_crash pair t).symm.trans normal
    refine ⟨(.kontext actor w, op.schrittSpur u actor), op.successor frame t actor u, ?_, ?_⟩
    · exact .kontext normal' eligible ⟨op, head', ⟨frame, eval', rfl, rfl⟩⟩ (op.vollzug frame t actor u)
    · rw [installed]
      exact same.successor _ _ _ _
  | antwort _ arrived => exact (noAnswer empty arrived).elim
  | interrupt normal arrived =>
    rename_i id
    obtain ⟨core, irq, actor, nmi, offered, pending, takes, fresh, _, _, installed⟩ := arrived
    have normal' := (public_crash pair t).symm.trans normal
    have offered' : (ρ₂.hw.angebot t).interrupt core = true := by
      rw [← public_interrupt pair t]
      exact offered
    have pending' := pending.transport same.epoche same.geliefert same.software
      (public_signals pair t) (public_signals pair id.1)
    have takes' := congrFun same.kerne core ▸ takes
    have fresh' := congrFun same.status actor ▸ fresh
    let event := Ereignis.interrupt core irq .handler
    let access := aussenEtikett memSetup event
    obtain ⟨otherGraph, appended⟩ := Speicher.Zustand.schritt_ohne_lesen graph.1 graph.2 .aussen access
      (fun reads => nomatch reads)
    let other := { Zustellzustand u (ρ₂.hw.angebot t) core id irq actor nmi with graph := otherGraph }
    refine ⟨(.interrupt id, ⟨[(.aussen, access)], [event]⟩), other, ?_, ?_⟩
    · exact .interrupt normal' ⟨core, irq, actor, nmi, offered', pending', takes', fresh', rfl,
        .cons (.ohne (Or.inl rfl)) appended (.nil _), rfl⟩
    · have equalMode : (ρ₁.hw.angebot t).softwareAuswahl = (ρ₂.hw.angebot t).softwareAuswahl := by
        simp only [Gelegenheit.softwareAuswahl, Gelegenheit.zustellSignal, public_signals pair t]
      rw [installed]
      exact same.delivery equalMode core id irq actor nmi _ _
  | iommu _ => exact (Bool.false_ne_true (by assumption)).elim
  | absturz suffered =>
    have offered : AbsturzAngeboten k ρ₂.hw t :=
      ⟨suffered.1.1, (public_crash pair t).symm.trans suffered.1.2⟩
    refine ⟨(.absturz, absturzSpur), u.wiederanlauf memSetup.wiederanlauf t (nachAbsturz u.persistenz),
      .absturz (absturz_schritt_erfuellbar _ _ offered u), ?_⟩
    rw [suffered.genau.2]
    constructor <;> rfl

private theorem comparedBoot {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) :
    MemKontrollgleich (memLoadedStart k ρ₁.start h₁.kernzahl)
      (memLoadedStart k ρ₂.start h₂.kernzahl) := by
  have count : h₁.kernzahl = h₂.kernzahl := congrArg (fun p => p.2.2.2.1) pair.umgebung
  have regions : ρ₁.start.regions = ρ₂.start.regions := congrArg (fun p => p.2.2.1) pair.start
  have assignment : ρ₁.start.assignment = ρ₂.start.assignment := congrArg (fun p => p.2.1) pair.start
  unfold memLoadedStart
  rw [count, regions, assignment]
  constructor <;> rfl

/-- Compared executions have identical control state at each cut, including the full
    delivered-send receipts. The storage graphs may resolve their writes independently. -/
theorem memKontrollgleich_amSchnitt {k code h₁ h₂} {ρ₁ ρ₂ : Lauf (memProgram k code)}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) (t : Nat) :
    ∃ s u, ρ₁.zeit.zustand t = some s ∧ ρ₂.zeit.zustand t = some u ∧ MemKontrollgleich s u ∧
      s.fragen = [] ∧ u.fragen = [] ∧ s.SpeicherGut ∧ u.SpeicherGut := by
  induction t with
  | zero =>
    let initL := memLoadedStart k ρ₁.start h₁.kernzahl
    let initR := memLoadedStart k ρ₂.start h₂.kernzahl
    refine ⟨initL, initR, ?_, ?_, comparedBoot pair, rfl, rfl, ?_, ?_⟩
    · rw [pair.links.anfang]
      exact memProgram_geladen pair.links.1 pair.links.2.2.1
    · rw [pair.rechts.anfang]
      exact memProgram_geladen pair.rechts.1 pair.rechts.2.2.1
    · exact ⟨Speicher.Zustand.leer_konsistent, Speicher.Zustand.leer_vollstaendig⟩
    · exact ⟨Speicher.Zustand.leer_konsistent, Speicher.Zustand.leer_vollstaendig⟩
  | succ t previous =>
    obtain ⟨s, u, atL, atR, same, emptyL, emptyR, graphL, graphR⟩ := previous
    have tickL := ρ₁.zeit.takt t
    have tickR := ρ₂.zeit.takt t
    rw [atL] at tickL
    rw [atR] at tickR
    generalize nextL : ρ₁.zeit.zustand (t + 1) = left at tickL
    generalize nextR : ρ₂.zeit.zustand (t + 1) = right at tickR
    cases tickL with
    | wartet _ sameL idleL =>
      cases tickR with
      | wartet _ sameR _ =>
        exact ⟨s, u, sameL, sameR, same, emptyL, emptyR, graphL, graphR⟩
      | schritt _ right =>
        cases right with
        | schritt step =>
          obtain ⟨label, other, replay, _⟩ := mirrorStep pair.symm same.symm emptyR graphL step
          exact (idleL label (some other) (.schritt replay)).elim
    | schritt _ left =>
      cases left with
      | schritt step =>
        obtain ⟨label, other, replay, equal⟩ := mirrorStep pair same emptyL graphR step
        cases tickR with
        | wartet _ _ idleR => exact (idleR label (some other) (.schritt replay)).elim
        | schritt _ right =>
          cases right with
          | schritt step' =>
            have rightSame := sameChoiceSuccessor (pair.rechts.2.1.2 t) emptyR replay step'
            exact ⟨_, _, rfl, rfl, equal.trans rightSame, mem_questions_empty step emptyL,
              mem_questions_empty step' emptyR, impl_speicher_gut _ _ step graphL,
              impl_speicher_gut _ _ step' graphR⟩

theorem memKontext_synchron {k code h₁ h₂} {ρ₁ ρ₂ : MemRun k code}
    (pair : Vergleich (memProgram k code) h₁ h₂ ρ₁ ρ₂) {t c w s next u spur}
    (leading : MemStepAt ρ₁ t s (.kontext c w, spur) next)
    (atRight : ρ₂.zeit.zustand t = some u) :
    ∃ trace other, MemStepAt ρ₂ t u (.kontext c w, trace) other := by
  obtain ⟨v, z, atL, atR, same, emptyL, emptyR, _, graphR⟩ := memKontrollgleich_amSchnitt pair t
  have leftEq := Option.some.inj (atL.symm.trans leading.1)
  have rightEq := Option.some.inj (atR.symm.trans atRight)
  subst v
  subst z
  obtain ⟨expected, replayed, replay, _⟩ := mirrorStep pair same emptyL graphR leading.2.2.2
  have tick := ρ₂.zeit.takt t
  rw [atRight] at tick
  generalize nextR : ρ₂.zeit.zustand (t + 1) = right at tick
  cases tick with
  | wartet _ _ noStep => exact (noStep expected (some replayed) (.schritt replay)).elim
  | schritt recorded ran =>
    cases ran with
    | schritt step =>
      have sameTag := scheduledChoice (pair.rechts.2.1.2 t) emptyR step
      have fromLeft : (ρ₁.hw.angebot t).crash = false ∧
          ∃ core, (ρ₁.hw.angebot t).core = some core ∧ (s.kerne core).laeuft = some c := by
        cases leading.2.2.2 with
        | kontext normal ready _ _ =>
          obtain ⟨core, offered, active, _⟩ := ready
          exact ⟨normal, core, offered, active⟩
      obtain ⟨normal, core, offered, active⟩ := fromLeft
      cases w
      rw [← public_crash pair t, ← public_core pair t, ← same.kerne] at sameTag
      simp only [normal, Bool.false_eq_true, if_false, offered, active, Option.map_some,
        Option.getD_some] at sameTag
      rename_i event n
      obtain ⟨tag, trace⟩ := event
      change tag = .kontext c () at sameTag
      subst tag
      exact ⟨trace, n, atRight, recorded, nextR, step⟩

end Gabbro.Core.Beobachtung
