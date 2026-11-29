module

public import Core.Ast.LowLevel.Mem.Proofs.Flush.Origins

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def pendingIoBytes (s : MemState) : List IoPendingByte :=
  (s.iommu.map IoTransport.pending).getD []

private theorem pending_advance (frame : MemFrame) (c : Kontext) (s : MemState) (resume : Option Nat) :
    pendingIoBytes (frame.advance c s resume) = pendingIoBytes s := by
  by_cases host : c = entryContext
  · unfold pendingIoBytes MemFrame.advance
    simp only [if_pos host]
    cases s.iommu <;> rfl
  · simp only [pendingIoBytes, MemFrame.advance, if_neg host]

private theorem pending_context (op : MemInstruction) (frame : MemFrame) (cut : Nat) (c : Kontext)
    (s : MemState) : pendingIoBytes (op.successor frame cut c s) = pendingIoBytes s := by
  cases op <;> first | rfl | exact pending_advance frame c s none | exact pending_advance frame c s _

private theorem admittedByte_exact {visible : IoVisible UInt8} {s : MemState} {request id index item}
    (admitted : visible.admitByte s request id index = some (.ok item)) :
    item.request = id ∧ item.issued = request ∧ item.index = index ∧
      request.transfer.byte index = some item.operation ∧
      translateIoByte visible.route visible.table visible.row.plattform.ziel
        (request.access index item.operation) = .ok item.translation := by
  simp only [IoVisible.admitByte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at admitted
  obtain ⟨op, offered, checked⟩ := admitted
  cases walked : translateIoByte visible.route visible.table visible.row.plattform.ziel
      (request.access index op) with
  | error reason =>
    simp only [walked] at checked
    cases checked
  | ok translation =>
    cases booked : visible.resolveByte s translation.physical op with
    | none =>
      simp only [walked, booked] at checked
      cases checked
    | some booking =>
      rcases booking with ⟨extent, address⟩
      simp only [walked, booked] at checked
      cases Except.ok.inj (Option.some.inj checked)
      exact ⟨rfl, rfl, rfl, offered, walked⟩

/-- A retained byte comes from a strictly earlier real attempt of this same
    run. The receipt includes the byte index within the original transfer. -/
def IoByteIssuedBefore {k code virtHost} {unit : IommuDiscovery k}
    (run : MemRun k code virtHost (some unit)) (before : Nat) (item : IoPendingByte) : Prop :=
  ∃ cut < before, ∃ s next bus offer spur,
    MemStepAt run cut s (.iommu offer none, spur) next ∧
    s.iommu = some bus ∧ offer.activity = .attempt item.issued ∧
    bus.visible.paths.admitsIngress item.issued.ingress ∧
    item.request = ⟨offer.unit, s.epoche, cut, 0⟩ ∧
    item.issued.transfer.byte item.index = some item.operation ∧
    translateIoByte bus.visible.route bus.visible.table bus.visible.row.plattform.ziel
      (item.issued.access item.index item.operation) = .ok item.translation

private theorem IoByteIssuedBefore.later {k code virtHost} {unit : IommuDiscovery k}
    {run : MemRun k code virtHost (some unit)} {cut next item}
    (earlier : IoByteIssuedBefore run cut item) (bound : cut ≤ next) :
    IoByteIssuedBefore run next item := by
  obtain ⟨issued, first, history⟩ := earlier
  exact ⟨issued, Nat.lt_of_lt_of_le first bound, history⟩

theorem ioPendingIssued {k code virtHost} {unit : IommuDiscovery k}
    {env : Katalog.Umgebung} {run : MemRun k code virtHost (some unit)}
    (real : Laeufe (memProgram k code virtHost (some unit)) env run)
    {cut s} (here : run.zeit.zustand cut = some s) :
    ∀ item ∈ pendingIoBytes s, IoByteIssuedBefore run cut item := by
  induction cut generalizing s with
  | zero =>
    rw [real.anfang] at here
    change (memProgram k code virtHost (some unit)).laden run.start (env.lade image) = some s at here
    rw [memProgram_geladen (k := k) (code := code) real.1 real.2.2.1] at here
    cases Option.some.inj here
    exact fun _ member => (List.not_mem_nil member).elim
  | succ cut ih =>
    intro item member
    have tick := run.zeit.takt cut
    rw [here] at tick
    cases old : run.zeit.zustand cut with
    | none =>
      rw [old] at tick
      cases tick with
      | wartet _ equal _ => cases equal
      | schritt _ went => cases went
    | some before =>
      rw [old] at tick
      have earlier (oldItem : item ∈ pendingIoBytes before) : IoByteIssuedBefore run (cut + 1) item :=
        (ih old item oldItem).later (Nat.le_succ _)
      cases tick with
      | wartet _ equal _ =>
        cases Option.some.inj equal
        exact earlier member
      | schritt logged actual =>
        cases actual with
        | schritt step =>
          have occurrence : MemStepAt run cut before _ s := ⟨old, logged, here, step⟩
          cases step with
          | kontext quiet ready rule execute =>
            obtain ⟨op, frame, _, _, _, post⟩ := memKontextSchrittGenau (.kontext quiet ready rule execute)
            rw [post, pending_context] at member
            exact earlier member
          | antwort _ received =>
            rw [received.2.2.2] at member
            exact earlier member
          | interrupt _ delivered =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, post⟩ := delivered
            rw [post] at member
            exact earlier member
          | absturz crash =>
            rw [crash.genau.2] at member
            exact (List.not_mem_nil member).elim
          | iommu dma =>
            rename_i offer read enabled
            obtain ⟨_, bus, loaded, _, selected, _, action⟩ := dma
            cases activity : offer.activity with
            | attempt request =>
              simp only [activity] at action
              obtain ⟨physical, noRead, _, post⟩ := action
              cases noRead
              have found : item ∈ (bus.issue before cut request).pending := by rw [post] at member; exact member
              simp only [IoTransport.issue, List.mem_append] at found
              rcases found with oldItem | newItem
              · apply earlier
                simp only [pendingIoBytes, loaded, Option.map_some, Option.getD_some]
                exact oldItem
              · obtain ⟨result, decision, admitted⟩ := List.mem_filterMap.mp newItem
                cases result with
                | error fault => cases admitted
                | ok pending =>
                  cases Option.some.inj (show some pending = some item from admitted)
                  obtain ⟨index, _, evaluated⟩ := List.mem_filterMap.mp decision
                  obtain ⟨id, requested, position, offered, walked⟩ := admittedByte_exact evaluated
                  refine ⟨cut, Nat.lt_succ_self _, before, s, bus, offer, _, occurrence, loaded, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [activity, requested]
                  · rwa [requested]
                  · rwa [selected]
                  · rwa [requested, position]
                  · rwa [requested, position]
            | notify id index core position priority =>
              simp only [activity] at action
              obtain ⟨_, _, _, _, _, _, _, _, post⟩ := action
              rw [post] at member
              apply earlier
              simp only [pendingIoBytes, loaded, Option.map_some, Option.getD_some]
              exact member
            | complete id index =>
              simp only [activity] at action
              cases resulting : bus.resolveCompletion before id index with
              | none =>
                simp only [resulting] at action
                rw [action.2.2] at member
                exact earlier member
              | some output =>
                rcases output with ⟨position, pending, location⟩
                simp only [resulting] at action
                obtain ⟨_, _, _, post⟩ := action
                rw [post] at member
                apply earlier
                simp only [pendingIoBytes, loaded, Option.map_some, Option.getD_some]
                exact List.mem_of_mem_eraseIdx member

end Gabbro.Core.Ast.LowLevel
