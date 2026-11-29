module

public import Core.Ast.LowLevel.Mem.Proofs.Flush.FlushJoint
public import Core.Ast.LowLevel.Mem.Proofs.Flush.Origins

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

namespace ShootdownTwoCores

private def k := Plattform.x86_64.katalog
private def E := memProgram k flushCode

private def idleOffer (core : Option Nat) : Gelegenheit :=
  ⟨core, fun _ => false, [], fun _ => false, false, false, 0⟩

private def softwareOffer (core send : Nat) : Gelegenheit :=
  ⟨none, fun c => c == core, [.softwareZustellen core (send, 0) shootdownVector],
    fun _ => false, false, false, 0⟩

private def offer : Nat → Gelegenheit
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 10 => idleOffer (some 0)
  | 6 => softwareOffer 0 4
  | 8 => softwareOffer 1 5
  | 9 => idleOffer (some 1)
  | _ => idleOffer none

private def hw : HwLauf := ⟨offer, flushEnv.politik, (fun _ => false)⟩
private def token : Zuruecknahme := ⟨0, 0, 1, 1, 1, false⟩
private def handler (core send : Nat) := Kontext.handler core shootdownVector (Nat.pair send 0)

private theorem quietValid {time : Nat} {core : Option Nat}
    (bound : ∀ c, core = some c → c < 2) :
    AngebotGueltig k flushEnv (idleOffer core) (hw.interruptUrsprung time) := by
  exact ⟨bound, (fun _ eq => nomatch eq), (fun _ mem => (List.not_mem_nil mem).elim),
    (fun _ eq => nomatch eq), (fun h => h.elim (fun eq => nomatch eq) (fun eq => nomatch eq))⟩

private theorem irqValid {time core send : Nat} (bound : core < 2) :
    AngebotGueltig k flushEnv (softwareOffer core send) (hw.interruptUrsprung time) := by
  refine ⟨(fun _ eq => nomatch eq), ?_, ?_, (fun _ eq => nomatch eq), ?_⟩
  · intro c present
    change (c == core) = true at present
    exact (beq_iff_eq.mp present).symm ▸ bound
  · intro signal mem
    cases List.mem_singleton.mp mem
    have supported : flushEnv.ziel.unterstuetzt (.maskierbar shootdownVector 0) := by
      change (0 : Nat) < 256 ∧ (0 : Nat) < 256
      exact ⟨by decide, by decide⟩
    exact ⟨bound, supported, by simp only [softwareOffer, beq_self_eq_true], rfl, rfl, fun _ => rfl⟩
  · intro impossible
    exact impossible.elim (fun eq => nomatch eq) (fun eq => nomatch eq)

private theorem hwValid : hw.konform k flushEnv := by
  refine ⟨rfl, fun cut => ?_⟩
  have zero : ∀ c, some 0 = some c → c < 2 := fun c eq => Option.some.inj eq ▸ (by decide : 0 < 2)
  have one : ∀ c, some 1 = some c → c < 2 := fun c eq => Option.some.inj eq ▸ (by decide : 1 < 2)
  match cut with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 10 => exact quietValid zero
  | 6 => exact irqValid (by decide : 0 < 2)
  | 8 => exact irqValid (by decide : 1 < 2)
  | 9 => exact quietValid one
  | _ + 11 => exact quietValid (fun _ eq => nomatch eq)

private def contextAfter (op : MemInstruction) (t : Nat) (c : Kontext) (s : MemState) : MemState :=
  op.successor ((op.evaluate k.plattform.ziel s c).getD {}) t c s

private abbrev ContextOccurs (op : MemInstruction) (cut : Nat) (actor : Kontext) (s : MemState) : Prop :=
  ImplSchritt memSetup E.system k hw cut s (.kontext actor (), op.schrittSpur s actor)
    (contextAfter op cut actor s)

private theorem contextStep {t c s op} (quiet : (hw.angebot t).crash = false)
    (ready : KannSchreiten hw t c s) (head : E.system.kopf s c = some op)
    (enabled : (op.evaluate k.plattform.ziel s c).isSome = true) : ContextOccurs op t c s := by
  obtain ⟨frame, eval⟩ := Option.isSome_iff_exists.mp enabled
  simp only [ContextOccurs, contextAfter, eval, Option.getD_some]
  exact .kontext quiet ready ⟨op, head, ⟨frame, eval, rfl, rfl⟩⟩ (op.vollzug frame t c s)

private def deliveryEvent (core : Nat) := Ereignis.interrupt core (.maskierbar shootdownVector 0) .handler
private def deliverySpur (core : Nat) : SchrittSpur Nat UInt8 :=
  ⟨[(.aussen, aussenEtikett memSetup (deliveryEvent core))], [deliveryEvent core]⟩

private theorem deliveryGraph_exists (s : MemState) (good : s.SpeicherGut) (core : Nat) :
    ∃ graph, Speicherfolge s.initial .aussen s.graph
      [aussenEtikett memSetup (deliveryEvent core)] (deliverySpur core).speicher graph := by
  let label := aussenEtikett memSetup (deliveryEvent core)
  obtain ⟨graph, step⟩ := Speicher.Zustand.schritt_ohne_lesen
    good.1 good.2 .aussen label (fun reads => nomatch reads)
  exact ⟨graph, .cons (.ohne (Or.inl rfl)) step (.nil _)⟩

private noncomputable def deliveryAfter (s : MemState) (good : s.SpeicherGut)
    (cut core send : Nat) : MemState :=
  { Zustellzustand s (hw.angebot cut) core (send, 0) (.maskierbar shootdownVector 0)
      (handler core send) false with
    graph := (deliveryGraph_exists s good core).choose }

private theorem deliveryStep {s : MemState} (good : s.SpeicherGut) {cut core send : Nat}
    (quiet : (hw.angebot cut).crash = false) (opportunity : (hw.angebot cut).interrupt core = true)
    (pending : UnterbrechungAusstehend s hw cut core (send, 0) (.maskierbar shootdownVector 0))
    (takes : (s.kerne core).NimmtAn shootdownVector) (priority : (s.kerne core).untergrenze ≤ 0)
    (fresh : s.status (handler core send) = .ruht) :
    ImplSchritt memSetup E.system k hw cut s (.interrupt (send, 0), deliverySpur core)
      (deliveryAfter s good cut core send) :=
  .interrupt quiet ⟨core, .maskierbar shootdownVector 0, handler core send, false, opportunity, pending,
    NimmtUnterbrechung.handler_bei takes priority, fresh, rfl,
    (deliveryGraph_exists s good core).choose_spec, rfl⟩

private def s0 := memLoadedStart k flushStart 2
private def s1 := contextAfter (.newSpace 0) 0 entryContext s0
private def s2 := contextAfter (.mapSpace 0 0 1 [.read]) 1 entryContext s1
private def s3 := contextAfter (.unmapSpace 0 0 1) 2 entryContext s2
private def s4 := contextAfter (.bindToken flushName) 3 entryContext s3
private def s5 := contextAfter (.shootdownSend 0 token) 4 entryContext s4
private def s6 := contextAfter (.shootdownSend 1 token) 5 entryContext s5
private theorem s6Good : s6.SpeicherGut :=
  ⟨Speicher.Zustand.leer_konsistent, Speicher.Zustand.leer_vollstaendig⟩
private noncomputable def s7 := deliveryAfter s6 s6Good 6 0 4
private noncomputable def s8 := contextAfter (.shootdownAck entryContext 0 (4, 0) token) 7 (handler 0 4) s7
private theorem s8Good : s8.SpeicherGut :=
  (deliveryGraph_exists s6 s6Good 0).choose_spec.viele.gut s6Good.1 s6Good.2
private noncomputable def s9 := deliveryAfter s8 s8Good 8 1 5
private noncomputable def s10 := contextAfter (.shootdownAck entryContext 1 (5, 0) token) 9 (handler 1 5) s9
private noncomputable def s11 := contextAfter (.flushSpace flushName) 10 entryContext s10

private theorem step0 : ContextOccurs (.newSpace 0) 0 entryContext s0 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl
private theorem step1 : ContextOccurs (.mapSpace 0 0 1 [.read]) 1 entryContext s1 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl
private theorem step2 : ContextOccurs (.unmapSpace 0 0 1) 2 entryContext s2 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl
private theorem step3 : ContextOccurs (.bindToken flushName) 3 entryContext s3 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl
private theorem step4 : ContextOccurs (.shootdownSend 0 token) 4 entryContext s4 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl
private theorem step5 : ContextOccurs (.shootdownSend 1 token) 5 entryContext s5 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl
private theorem step6 :
    ImplSchritt memSetup E.system k hw 6 s6 (.interrupt (4, 0), deliverySpur 0) s7 :=
  deliveryStep s6Good rfl rfl
    ⟨Nat.zero_le 4, Nat.le_of_lt (show 4 < 6 by omega),
      ⟨show 4 < 6 by omega, rfl, shootdownVector, some (4, token), rfl, List.mem_cons_self⟩,
      List.not_mem_nil, rfl⟩ ⟨rfl, rfl⟩ (Nat.le_refl 0) rfl
private theorem step7 :
    ContextOccurs (.shootdownAck entryContext 0 (4, 0) token) 7 (handler 0 4) s7 := by
  refine contextStep (t := 7) (s := s7) (c := handler 0 4) rfl ⟨0, rfl, rfl, rfl⟩ ?_ rfl
  change memHead k.plattform.ziel flushCode s7 (handler 0 4) = _
  simp only [memHead, show s7.status (handler 0 4) = .laeuft from rfl, handler, entryContext,
    reduceCtorEq, if_false, memHandlerHead, memHandlerHeadFor, Nat.unpair_pair]
  rfl
private theorem step8 :
    ImplSchritt memSetup E.system k hw 8 s8 (.interrupt (5, 0), deliverySpur 1) s9 := by
  have fresh : (5, 0) ∉ s8.geliefert := by
    change (5, 0) ∉ ([(4, 0)] : List (Nat × Nat))
    intro delivered
    exact (Nat.ne_of_gt (Nat.lt_succ_self 4)) (congrArg Prod.fst (List.mem_singleton.mp delivered))
  exact deliveryStep s8Good rfl rfl
    ⟨Nat.zero_le 5, Nat.le_of_lt (show 5 < 8 by omega),
      ⟨show 5 < 8 by omega, rfl, shootdownVector, some (4, token), rfl, List.mem_cons_self⟩,
      fresh, rfl⟩ ⟨rfl, rfl⟩ (Nat.le_refl 0) rfl
private theorem step9 :
    ContextOccurs (.shootdownAck entryContext 1 (5, 0) token) 9 (handler 1 5) s9 := by
  refine contextStep (t := 9) (s := s9) (c := handler 1 5) rfl ⟨1, rfl, rfl, rfl⟩ ?_ rfl
  change memHead k.plattform.ziel flushCode s9 (handler 1 5) = _
  simp only [memHead, show s9.status (handler 1 5) = .laeuft from rfl, handler, entryContext,
    reduceCtorEq, if_false, memHandlerHead, memHandlerHeadFor, Nat.unpair_pair]
  rfl
private theorem step10 : ContextOccurs (.flushSpace flushName) 10 entryContext s10 :=
  contextStep rfl ⟨0, rfl, rfl, rfl⟩ rfl rfl

private noncomputable def state : Nat → Option MemState
  | 0 => some s0
  | 1 => some s1
  | 2 => some s2
  | 3 => some s3
  | 4 => some s4
  | 5 => some s5
  | 6 => some s6
  | 7 => some s7
  | 8 => some s8
  | 9 => some s9
  | 10 => some s10
  | _ => some s11

private def trace : Nat → Option MemLabel
  | 0 | 1 | 2 | 3 | 4 | 5 => some (.kontext entryContext (), ⟨[], []⟩)
  | 6 => some (.interrupt (4, 0), deliverySpur 0)
  | 7 => some (.kontext (handler 0 4) (), ⟨[], []⟩)
  | 8 => some (.interrupt (5, 0), deliverySpur 1)
  | 9 => some (.kontext (handler 1 5) (), ⟨[], []⟩)
  | 10 => some (.kontext entryContext (), ⟨[], [.ruecknahmeAbgeschlossen 0 token]⟩)
  | _ => none

private theorem idle (t : Nat) : KeinSchritt (Lauffolge E hw) (t + 11) (some s11) := by
  intro event after ran
  cases ran with
  | schritt step =>
    cases step with
    | kontext _ ready _ _ =>
      obtain ⟨core, opportunity, _, _⟩ := ready
      change none = some core at opportunity
      cases opportunity
    | antwort _ arrived =>
      obtain ⟨q, member, _⟩ := arrived.1.2.2.2.1
      change q ∈ [] at member
      exact List.not_mem_nil member
    | interrupt _ arrived =>
      obtain ⟨_, _, _, _, opportunity, _⟩ := arrived
      change false = true at opportunity
      cases opportunity
    | absturz crash =>
      have offered := crash.1.2
      change false = true at offered
      cases offered
    | iommu dma =>
      have absent := dma.1.2.1
      change none = some _ at absent
      cases absent

private noncomputable def run : MemRun k flushCode :=
  ⟨flushStart, hw, ⟨state, trace, fun t => by
    match t with
    | 0 => exact .schritt rfl (.schritt step0)
    | 1 => exact .schritt rfl (.schritt step1)
    | 2 => exact .schritt rfl (.schritt step2)
    | 3 => exact .schritt rfl (.schritt step3)
    | 4 => exact .schritt rfl (.schritt step4)
    | 5 => exact .schritt rfl (.schritt step5)
    | 6 => exact .schritt rfl (.schritt step6)
    | 7 => exact .schritt rfl (.schritt step7)
    | 8 => exact .schritt rfl (.schritt step8)
    | 9 => exact .schritt rfl (.schritt step9)
    | 10 => exact .schritt rfl (.schritt step10)
    | later + 11 => exact .wartet rfl rfl (idle later)⟩⟩

private theorem result :
    ∃ (h : Katalog.Umgebung) (run : MemRun Plattform.x86_64.katalog flushCode)
      (cut : Nat) (before after : MemState) (token : Zuruecknahme),
      h.kernzahl = 2 ∧ Laeufe (memProgram Plattform.x86_64.katalog flushCode) h run ∧
      MemStepAt run cut before
        (.kontext entryContext (), ⟨[], [.ruecknahmeAbgeschlossen before.epoche token]⟩) after ∧
      (after.lokal entryContext).result = some (.frames (token.frames k.plattform.ziel.seitengranule)) := by
  refine ⟨flushEnv, run, 10, s10, s11, token, rfl, ?_, ?_, rfl⟩
  · exact ⟨flushHardware, hwValid, flushZul, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, step10⟩

end ShootdownTwoCores

theorem mem_shootdown_run_erfuellbar :
    ∃ (k : Katalog) (code : List MemInstruction) (h : Katalog.Umgebung) (run : MemRun k code)
      (cut : Nat) (before after : MemState) (token : Zuruecknahme),
      h.kernzahl = 2 ∧ Laeufe (memProgram k code) h run ∧
      MemStepAt run cut before
        (.kontext entryContext (), ⟨[], [.ruecknahmeAbgeschlossen before.epoche token]⟩) after ∧
      (after.lokal entryContext).result = some (.frames (token.frames k.plattform.ziel.seitengranule)) ∧
      ∀ core < 2, ∃ ack ∈ (before.lokal entryContext).shootdownAcks,
        ack.core = core ∧ ack.site = (before.lokal entryContext).pc ∧ ack.token = token ∧
        MemAckBefore run cut entryContext ack := by
  obtain ⟨h, run, cut, before, after, token, size, real, release, frames⟩ := ShootdownTwoCores.result
  refine ⟨_, _, h, run, cut, before, after, token, size, real, release, frames, ?_⟩
  intro core live
  exact mem_shootdown_run real release core (size.symm ▸ live)

end Gabbro.Core.Ast.LowLevel
