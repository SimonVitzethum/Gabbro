module

public import Core.Ast.LowLevel.Mem.Proofs.Tlb.Freigabe
public import Core.Ast.LowLevel.Mem.Proofs.Tlb.Tabelle
public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.FrameKeeps
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-! # No run leaves a cached translation uncovered

Every instruction keeps the invariant, so every machine state a Mem unit reaches satisfies it, with
runs that fill cells at any moment (`tlbFuellen`) and with hardware dropping cells at any moment
(`TlbGedeckt.verdraengt`). -/

theorem tlbGedeckt_tlbVerdraengen (target : ZielDaten) (core sp page : Nat) (s : MemState)
    (c : Kontext) {next : MemFrame}
    (h : (MemInstruction.tlbVerdraengen core sp page).evaluate target s c = some next)
    (inv : (s.lokal c).TlbGedeckt) : next.TlbGedeckt := by
  simp only [MemInstruction.evaluate, Option.some.injEq] at h
  subst h
  exact inv.verdraengt (fun zelle mem => (List.mem_filter.mp mem).1) rfl

theorem tlbGedeckt_evaluate (target : ZielDaten) (op : MemInstruction) (s : MemState)
    (c : Kontext) {next : MemFrame} (h : op.evaluate target s c = some next)
    (inv : (s.lokal (op.frameOwner c)).TlbGedeckt) : next.TlbGedeckt := by
  cases op with
  | splitRegion slot point =>
    exact tlbGedeckt_ohne_raeume target _ s c (erhaelt_splitRegion target slot point s c) h inv
  | splitPages slot pages =>
    exact tlbGedeckt_ohne_raeume target _ s c (erhaelt_splitPages target slot pages s c) h inv
  | mergeRegions first second =>
    exact tlbGedeckt_ohne_raeume target _ s c (erhaelt_mergeRegions target first second s c) h inv
  | newSpace tables => exact tlbGedeckt_allocateSpace target false tables s c h inv
  | mapSpace space virt frames rights kind => exact tlbGedeckt_mapSpace target space virt frames rights kind s c h inv
  | protectSpace space virt pages rights =>
    exact tlbGedeckt_protectSpace target space virt pages rights s c h inv
  | unmapSpace space virt pages => exact tlbGedeckt_unmapSpace target space virt pages s c h inv
  | flushSpace name => exact tlbGedeckt_flush target name s c h inv
  | activateSpace space =>
    exact tlbGedeckt_ohne_raeume target _ s c (erhaelt_activateSpace target space s c) h inv
  | bindToken name =>
    exact tlbGedeckt_ohne_raeume target _ s c (erhaelt_bindToken target name s c) h inv
  | tlbFuellen core space page => exact tlbGedeckt_tlbFuellen target core space page s c h inv
  | tlbVerdraengen core space page => exact tlbGedeckt_tlbVerdraengen target core space page s c h inv
  | newGuestSpace tables => exact tlbGedeckt_allocateSpace target true tables s c h inv
  | mapDevice space virt endpoint rights =>
    exact tlbGedeckt_mapDevice target space virt endpoint rights s c h inv
  | vmNew slot clauses =>
    have keep := evaluateVmNew_frame (z := target) (s := s) (c := c) (slot := slot) (clauses := clauses) h
    exact inv.aus_gleich keep.1 keep.2.1
  | vmVcpu vm id pc width =>
    have keep := evaluateVmVcpu_frame (z := target) (s := s) (c := c) (vmId := vm)
      (id := id) (pc := pc) (width := width) h
    exact inv.aus_gleich keep.1 keep.2.1
  | shootdownSend core token =>
    rw [MemInstruction.shootdownSend_evaluate h]
    exact inv.aus_gleich rfl rfl
  | shootdownAck owner core id token =>
    rw [(MemInstruction.shootdownAck_evaluate h).2]
    exact inv.verdraengt (fun _ member => (List.mem_filter.mp member).1) rfl
  | newIoSpace tables =>
    have kept := allocateIoSpace_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | ioGroupOf device handler =>
    have kept := MemFrame.discoverIoGroup_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | attachIoGroup group domain ats =>
    have kept := MemFrame.attachIoGroup_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | declareDmaFaultEntry body =>
    have kept := MemFrame.declareDmaFaultEntry_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | mapIoSpace domain virt frames rights =>
    have kept := MemInstruction.mapIoSpace_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | enterDmaFault =>
    have kept := MemInstruction.enterDmaFault_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | finishDmaFault =>
    have kept := MemInstruction.finishDmaFault_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | selectRegion slot aSlot nSlot handler =>
    have kept := MemInstruction.selectRegion_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | deviceAt slot aSlot nSlot layout handler =>
    have kept := MemInstruction.deviceAt_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | setValue slot value =>
    have kept := MemInstruction.setValue_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | unmapIoSpace domain virt pages =>
    have kept := MemInstruction.unmapIoSpace_frame h
    exact inv.aus_gleich kept.1 kept.2.1
  | flushIoSpace name =>
    have kept := MemInstruction.flushIoSpace_frame h
    exact inv.aus_gleich kept.1 kept.2.1

/-- Every context's frame of a state satisfies the invariant. -/
def MemState.TlbGedeckt (s : MemState) : Prop := ∀ c, (s.lokal c).TlbGedeckt

theorem MemInstruction.tlbGedeckt_schritt (target : ZielDaten) (op : MemInstruction) (c : Kontext)
    (s : MemState) (w : PUnit.{1}) (plans : List Plan) (next : MemState)
    (step : op.step target c s w plans next) (inv : s.TlbGedeckt) : next.TlbGedeckt := by
  obtain ⟨frame, evaluate, _, rfl⟩ := step
  let owner := op.frameOwner c
  have covered := tlbGedeckt_evaluate target op s c evaluate (inv owner)
  obtain ⟨installed, localEq, spaces, tlb, _⟩ := op.interior_frame frame c s
  intro d
  rw [localEq]
  by_cases same : d = owner
  · rw [same, Function.update_self]
    exact covered.aus_gleich tlb spaces
  · rw [Function.update_of_ne same]
    exact inv d

theorem memBoot_tlbGedeckt (regions : List Strecke) (core : Option Nat) (c : Kontext)
    (catalogue : Option Katalog := none) :
    ((memBoot regions core catalogue).lokal c).TlbGedeckt := by
  apply MemFrame.TlbGedeckt.leer
  unfold memBoot
  by_cases h : c = entryContext
  · simp only [h, ↓reduceIte] <;> rfl
  · simp only [h, ↓reduceIte] <;> rfl

/-- **No reachable state of a memory unit holds a translation that points at a frame no reservation
    owns.** The statement is over every program of the unit. -/
theorem tlbGedeckt_erreichbar (k : Katalog) (code : List MemInstruction) (start : AussenStart)
    {s : MemState}
    (reach : (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s) :
    s.TlbGedeckt := by
  induction reach with
  | start => exact fun c => memBoot_tlbGedeckt start.regions (start.assignment 0) c (some k)
  | schritt c w es _ step ih =>
    obtain ⟨op, _, ideal⟩ := step
    exact MemInstruction.tlbGedeckt_schritt k.plattform.ziel op c _ w es _ ideal ih

/-- Model name (PERFECT-MODEL §3.4): no reachable state caches a translation of a range that has
    neither a table entry nor a pending release token, so `map` needs no clearing of the range. -/
theorem tlbCovered_reachable (k : Katalog) (code : List MemInstruction) (start : AussenStart)
    {s : MemState}
    (reach : (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s) :
    s.TlbGedeckt :=
  tlbGedeckt_erreichbar k code start reach

/-- On every reachable state, clearing the page range `map` writes is the identity: `map` needs no
    table entry and no pending token there, so `tlbGedeckt_erreichbar` leaves no cell to clear. The
    clearing of all cores in one step has therefore been dropped from `map` in the model without
    losing a guarantee; it described no hardware step. -/
theorem tlbGedeckt_map_invalidate_erreichbar (k : Katalog) (code : List MemInstruction)
    (start : AussenStart) {s : MemState}
    (reach : (memProgram k code).system.IErreichbar (I.startzustand (memProgram k code) start).2 s)
    (c : Kontext) (sp base pages : Nat) {space : Adressraum}
    (found : (s.lokal c).spaces[sp]? = some space)
    (habb : ∀ i < pages, space.abbildung (base + i) = none)
    (htok : ∀ token ∈ space.ausstehend, ∀ i < pages, ¬ token.contains (base + i)) :
    (s.lokal c).tlb.invalidate sp base pages = (s.lokal c).tlb := by
  exact TranslationCache.invalidate_eq_self _ sp base pages
    (MemFrame.TlbGedeckt.keine_Zelle (tlbGedeckt_erreichbar k code start reach c) found habb htok)

end Gabbro.Core.Ast.LowLevel
