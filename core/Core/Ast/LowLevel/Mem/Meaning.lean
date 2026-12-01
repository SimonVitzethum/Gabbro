module

public import Core.Ast.LowLevel.Mem.VirtState
public import Core.Ast.LowLevel.Mem.Translation
public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.FrameOps
public import Core.Ast.LowLevel.Iommu.Space
public import Core.Ast.LowLevel.Iommu.Discovery
public import Core.Ast.LowLevel.Iommu.Attachment
public import Core.Ast.LowLevel.Iommu.Fault
public import Core.Ast.LowLevel.DeviceAt.DeviceSpace

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

inductive MemInstruction where
  | splitRegion (slot point : Nat)
  | splitPages (slot pages : Nat)
  | mergeRegions (first second : Nat)
  | newSpace (tables : Nat)
  | mapSpace (space virt frames : Nat) (rights : List Speicherdienst) (kind : MemoryKind := .normal)
  | protectSpace (space virt pages : Nat) (rights : List Speicherdienst)
  | unmapSpace (space virt pages : Nat)
  | flushSpace (name : Identifier)
  | activateSpace (space : Nat)
  | bindToken (name : Identifier)
  /-- A core takes the present table entry of a page into its translation cache. No source form
      elaborates to it: it stands for the translations hardware caches on its own, so that every
      statement over the unit also covers runs with stale translations. -/
  | tlbFuellen (core space page : Nat)
  /-- An independent hardware eviction drops one page of one space on one core.
      The shootdown handler invalidates the entire requested range and records its acknowledgement. -/
  | tlbVerdraengen (core space page : Nat)
  | newGuestSpace (tables : Nat)
  | mapDevice (space virt : Nat) (endpoint : Endpunkt) (rights : List Speicherdienst)
  | vmNew (space : Nat) (clauses : List VirtInterceptClause)
  | vmVcpu (vm id pc width : Nat)
  /-- Internal transitions of a loaded flush and of the handler admitted by its send. -/
  | shootdownSend (core : Nat) (token : Zuruecknahme)
  | shootdownAck (owner : Kontext) (core : Nat) (id : Nat × Nat) (token : Zuruecknahme)
  | newIoSpace (tables : Nat)
  | ioGroupOf (device : Objekt) (handler : Nat)
  | attachIoGroup (group domain : Nat) (ats : Bool)
  | declareDmaFaultEntry (body : Nat)
  | mapIoSpace (domain virt frames : Nat) (rights : List Speicherdienst)
  | enterDmaFault (core vector : Nat) (id : Nat × Nat) (body : Nat) (fault : IommuFaultInfo)
  | finishDmaFault (core vector : Nat) (id : Nat × Nat)
  /-- `r.at(a, n) else outside`: the number only chooses the place inside the held region.
      The two numbers are read from run-time value slots, not fixed at elaboration. -/
  | selectRegion (slot addressSlot lengthSlot handler : Nat)
  /-- Write a literal or arithmetic result into a run-time value slot. No source form elaborates to
      it: it is the producer the compiler emits for computed operands of `selectRegion`. -/
  | setValue (slot value : Nat)
  /-- `d.at(a, n) else outside`: a device-space span selected by the same run-time value slots. -/
  | deviceAt (slot addressSlot lengthSlot : Nat) (layout : Identifier) (handler : Nat)
  /-- `unmap(ds, virt, n)` on a DMA space: clear the entries of the IOMMU domain and take the
      revocation token. The IOTLB invalidation completes with `flushIoSpace` of the token. -/
  | unmapIoSpace (domain virt pages : Nat)
  /-- `flush(name)` on a DMA space: complete the IOTLB invalidation of the bound token and
      return its frames. No core shootdown: the controller invalidates its own caches. -/
  | flushIoSpace (name : Identifier)

def MemInstruction.frameOwner (op : MemInstruction) (actor : Kontext) : Kontext :=
  match op with
  | .shootdownAck owner _ _ _ => owner
  | _ => actor

def elaborateMem (scope : MemScope) : MemTree form → Option MemInstruction
  | .splitAt region point => (scope.slotRegion region).map (fun slot => .splitRegion slot point)
  | .splitPages region pages => (scope.slotRegion region).map (fun slot => .splitPages slot pages)
  | .merge first second => do
    let left ← scope.slotRegion first
    let right ← scope.slotRegion second
    pure (.mergeRegions left right)
  | .newSpace tables => (scope.slotRegion tables).map .newSpace
  | .mapSpace space virt frames rights kind => do
    let sp ← scope.slotRaum space
    let fr ← scope.slotRegion frames
    pure (.mapSpace sp virt fr rights kind)
  | .protectSpace space virt pages rights => do
    let sp ← scope.slotRaum space
    pure (.protectSpace sp virt pages rights)
  | .unmapSpace space virt pages => do
    let sp ← scope.slotRaum space
    pure (.unmapSpace sp virt pages)
  | .flushSpace name => (scope.slotMarke name).map (fun _ => .flushSpace name)
  | .activateSpace space => (scope.slotRaum space).map .activateSpace
  | .newGuestSpace tables => (scope.slotRegion tables).map .newGuestSpace
  | .vmNew space clauses =>
    if clauses.all VirtInterceptClause.valid then
      (scope.slotRaum space).map fun slot => .vmNew slot clauses
    else none
  | .vmVcpu name id pc width =>
    (scope.slotVm name).map fun vm => .vmVcpu vm id pc width
  | .newIoSpace tables => (scope.slotRegion tables).map .newIoSpace
  | .ioGroupOf device handler => do
    let object ← scope.ioDevice device
    (scope.ioHandler handler).map (.ioGroupOf object)
  | .attachIoGroup group space ats => do
    let id ← scope.ioGroup group
    (scope.ioSpace space).map fun domain => .attachIoGroup id domain (ats.getD false)
  | .dmaFaultEntry _parameter => scope.ioFaultBody.map .declareDmaFaultEntry
  | .regionAt region address length outside => do
    let slot ← scope.slotRegion region
    let a ← scope.valueSlot address
    let n ← scope.valueSlot length
    let handler ← scope.ioHandler outside
    pure (.selectRegion slot a n handler)
  | .deviceAt space address length layout handler => do
    let slot ← scope.slotRegion space
    let a ← scope.valueSlot address
    let n ← scope.valueSlot length
    let outside ← scope.ioHandler handler
    pure (.deviceAt slot a n layout outside)
  | .unmapIoSpace domain virt pages => do
    let dom ← scope.ioSpace domain
    pure (.unmapIoSpace dom virt pages)
  | .flushIoSpace name => (scope.slotMarke name).map (fun _ => .flushIoSpace name)

/-- Resolve the source in the named target's catalogue. The frame-operand scope carries
    the ordinary RAM grants of the memory unit. -/
def elaborateMemAt (target : ZielDaten) (scope : MemScope) (tree : MemTree form) :
    Option MemInstruction :=
  match tree with
  | .mapSpace _ _ _ _ kind =>
      if target.ramMappingKind kind then elaborateMem scope tree else none
  | other => elaborateMem scope other

/-- Resolve device operands in the declarations of the selected catalogue.
    The textual operand is a name and the resulting instruction carries only the endpoint. -/
def elaborateMemIn (k : Katalog) (scope : MemScope) (tree : MemTree form) : Option MemInstruction :=
  match tree with
  | .mapSpace space virt window rights .device => do
    let sp ← scope.slotRaum space
    let endpoint ← scope.deviceEndpoint window
    let _ ← k.deviceWindow endpoint
    if .execute ∉ rights then some (.mapDevice sp virt endpoint rights) else none
  | other => elaborateMemAt k.plattform.ziel scope other

/-- A single region cut supplies both the left and the right authority. -/
def MemFrame.partition (frame : MemFrame) (slot : Nat) (region : MemRegion) (point : Nat) : MemFrame :=
  let left := { region with extent := ⟨region.extent.von, point⟩ }
  let right := { region with extent := ⟨point, region.extent.bis⟩ }
  { frame with
    result := some (.partition left right)
    regions := frame.regions.set slot (some left) ++ [some right] }

/-- Selecting a sub-span divides the held region like two consecutive splits: the span before,
    the selected span and the span after, with the new slots appended as for `splitRegion`. -/
def MemFrame.selectSpan (frame : MemFrame) (slot : Nat) (region : MemRegion) (a n : Nat) : MemFrame :=
  let before := { region with extent := ⟨region.extent.von, a⟩ }
  let selected := { region with extent := ⟨a, a + n⟩ }
  let after := { region with extent := ⟨a + n, region.extent.bis⟩ }
  { frame with
    result := some (.selected before selected after)
    regions := frame.regions.set slot (some before) ++ [some selected, some after] }

/-- The failure of a computed selection forwards to its handler without touching regions. -/
def MemFrame.regionContinuation (frame : MemFrame) : Option Nat :=
  match frame.result with
  | some (.outside handler) => some handler
  | _ => none


theorem MemInstruction.elaborateMapInRam {k : Katalog} {scope : MemScope}
    {space frames : Identifier} {virt : Nat} {rights : List Speicherdienst} {kind : MemoryKind}
    (allowed : k.plattform.ziel.ramMappingKind kind = true) :
    elaborateMemIn k scope (.mapSpace space virt frames rights kind) =
      elaborateMemAt k.plattform.ziel scope (.mapSpace space virt frames rights kind) := by
  cases kind with
  | device => cases allowed
  | normal | uncached | writeCombining => rfl

/-- The operations use the acting frame as their authority source. Table
    updates and invalidation are reflected in a single successor frame. -/
def allocateAddressSpace (target : ZielDaten) (guestPhysical : Bool) (s : MemState)
    (c : Kontext) (tables : Nat) : Option MemFrame := do
  let region ← heldMemRegion target s c tables
  if region.extent.seiten target then
    let frame := s.lokal c
    let space : Adressraum := ⟨region.extent, [], 0, [], guestPhysical⟩
    pure { frame with result := some (.space frame.spaces.length), spaces := frame.spaces ++ [space] }
  else none

def MemInstruction.evaluate (target : ZielDaten) (op : MemInstruction)
    (s : MemState) (c : Kontext) : Option MemFrame :=
  let frame := s.lokal c
  let granule := target.seitengranule
  match op with
  | .splitRegion slot point => do
    let region ← heldMemRegion target s c slot
    if region.extent.von < point ∧ point < region.extent.bis then
      pure (frame.partition slot region point)
    else none
  | .splitPages slot pages => do
    let region ← heldMemRegion target s c slot
    let cut := region.extent.von + pages * granule
    if region.extent.von % granule = 0 ∧ 0 < pages ∧ cut < region.extent.bis then
      pure (frame.partition slot region cut)
    else none
  | .mergeRegions first second => do
    let left ← heldMemRegion target s c first
    let right ← heldMemRegion target s c second
    if first ≠ second ∧ left.extent.von < left.extent.bis ∧ right.extent.von < right.extent.bis ∧
        (left.extent.bis = right.extent.von ∨ right.extent.bis = left.extent.von) then
      let joined : MemRegion := ⟨
        ⟨min left.extent.von right.extent.von, max left.extent.bis right.extent.bis⟩,
        left.backing ++ right.backing⟩
      pure { frame with
        result := some (.merged joined)
        regions := (frame.regions.set first (some joined)).set second none }
    else none
  | .newSpace tables => allocateAddressSpace target false s c tables
  | .mapSpace sp virt slot rights kind => do
    let space ← frame.spaces[sp]?
    let region ← heldMemRegion target s c slot
    frame.installMapping target sp virt space region.extent rights kind (target.ramMappingKind kind)
  | .protectSpace sp virt pages rights => do
    let space ← frame.spaces[sp]?
    let base := virt / granule
    -- The first step of a staged narrowing. The table is narrowed in one step, but a core may still cache
    -- a wider translation of it: no step of this core clears the cache of another core, so the caches stay
    -- untouched and a pending token (`verengt`) records that the shootdown has not finished. The completion
    -- (`flush` of the token) is enabled only when no cell of the range is wider than the table.
    if rights ≠ [] ∧ validVirtualRange target virt pages ∧
        ((List.range pages).all fun i =>
          (space.abbildung (base + i)).any fun entry => rights.all (· ∈ entry.rights)) ∧
        frame.verengtFrei sp base pages then
      let entries := space.entries.map fun (page, entry) =>
        if pageRange base pages page then (page, { entry with rights }) else (page, entry)
      let token := Zuruecknahme.verengung sp base pages space.generation
      pure { frame with
        result := some (.pending token)
        spaces := frame.spaces.set sp { space with entries },
        verengt := token :: frame.verengt }
    else none
  | .unmapSpace sp virt pages => do
    let space ← frame.spaces[sp]?
    let base := virt / granule
    let first ← space.abbildung base
    if validVirtualRange target virt pages ∧ ((List.range pages).all fun i =>
        ((space.abbildung (base + i)).map Seiteneintrag.frame) == some (first.frame + i)) then
      let entries := space.entries.filter fun (page, _) => !decide (pageRange base pages page)
      let token : Zuruecknahme := ⟨sp, base, pages, space.generation + 1, first.frame, false⟩
      pure { frame with
        result := some (.pending token)
        spaces := frame.spaces.set sp
          { space with entries, generation := token.generation, ausstehend := token :: space.ausstehend } }
    else none
  | .flushSpace name => do
    let (_, token) ← frame.marken.find? (fun p => p.1.val == name.val)
    let space ← frame.spaces[token.raum]?
    -- Concrete dispatch checks the acknowledgements before this table and cache check.
    -- A frame release requires absent translations. A rights narrowing requires every
    -- remaining translation of the range to be covered by the narrowed table.
    if token.nurRechte then
      if token ∈ frame.verengt &&
          frame.tlb.nichtBreiter space token.raum token.seite token.seiten then
        pure { frame with
          result := some .«protected»
          verengt := frame.verengt.filter (· != token)
          marken := frame.marken.filter (fun p => p.1.val != name.val && p.2 != token) }
      else none
    else if token ∈ space.ausstehend &&
        ((List.range token.seiten).all fun i => (space.abbildung (token.seite + i)).isNone) &&
        frame.tlb.frei token.raum token.seite token.seiten then
      pure { frame with
        result := some (.frames (token.frames granule))
        spaces := frame.spaces.set token.raum
          { space with ausstehend := space.ausstehend.filter (· != token) },
        marken := frame.marken.filter (fun p => p.1.val != name.val && p.2 != token) }
    else none
  | .activateSpace sp => do
    let space ← frame.spaces[sp]?
    if space.Aktivierbar target s c then pure { frame with result := some .activated, active := some sp }
    else none
  | .bindToken name => do
    let some (.pending token) := frame.result | none
    frame.bindMarke name token
  | .tlbFuellen core sp page => do
    let space ← frame.spaces[sp]?
    let entry ← space.abbildung page
    pure { frame with tlb := frame.tlb.fill ⟨core, sp, page, entry⟩ }
  | .tlbVerdraengen core sp page =>
    some { frame with tlb := ⟨frame.tlb.zellen.filter fun zelle =>
      !decide (zelle.kern = core ∧ zelle.raum = sp ∧ zelle.seite = page)⟩ }
  | .newGuestSpace tables => allocateAddressSpace target true s c tables
  | .mapDevice sp virt endpoint rights => do
    let space ← frame.spaces[sp]?
    let catalogue ← frame.deviceCatalogue
    let extent ← catalogue.deviceWindow endpoint
    frame.installMapping target sp virt space extent rights .device
      (decide (catalogue.plattform.ziel = target ∧ .execute ∉ rights))
  | .vmNew slot clauses => evaluateVmNew target s c slot clauses
  | .vmVcpu vm id pc width => evaluateVmVcpu target s c vm id pc width
  | .shootdownSend core token => do
    let count ← frame.physicalCores
    if core = frame.shootdownSent ∧ core < count ∧
        (∃ binding ∈ frame.marken, binding.2 = token) then
      some { frame with shootdownSent := core + 1 }
    else none
  | .shootdownAck owner core id token => do
    let frame := s.lokal owner
    let count ← frame.physicalCores
    if c = .handler core shootdownVector (Nat.pair id.1 id.2) ∧
        core < count ∧ core < frame.shootdownSent ∧
        frame.hasAcknowledged token core = false ∧
        (∃ binding ∈ frame.marken, binding.2 = token) then
      some { frame with
        tlb := frame.invalidate core token
        shootdownAcks := ⟨core, id, frame.pc, token⟩ :: frame.shootdownAcks }
    else none
  | .newIoSpace tables => allocateIoSpace target s c tables
  | .ioGroupOf device handler => frame.discoverIoGroup device handler
  | .attachIoGroup group domain ats => frame.attachIoGroup group domain ats
  | .declareDmaFaultEntry body => frame.declareDmaFaultEntry body
  | .mapIoSpace domain virt slot rights => do
    let _ ← frame.ioLoad
    let space ← frame.ioSpaces[domain]?
    let region ← heldMemRegion target s c slot
    frame.installMapping target domain virt space region.extent rights .normal
      (target.ramMappingKind .normal && decide (.execute ∉ rights)) (io := true)
  | .enterDmaFault core vector id _body fault =>
    if c = .handler core vector (Nat.pair id.1 id.2) ∧ frame.ioFaultPayload = none then
      some { frame with result := some (.ioFault fault), ioFaultPayload := some id }
    else none
  | .finishDmaFault core vector id =>
    if c = .handler core vector (Nat.pair id.1 id.2) ∧ frame.ioFaultPayload = some id then some frame else none
  | .selectRegion slot aSlot nSlot handler =>
    match heldMemRegion target s c slot with
    | none => some { frame with result := some (.outside handler) }
    | some region =>
      match frame.values aSlot, frame.values nSlot with
      | some a, some n =>
        let b := region.extent.von
        if b ≤ a ∧ a + n ≤ region.extent.bis then
          some (frame.selectSpan slot region a n)
        else some { frame with result := some (.outside handler) }
      | _, _ => some { frame with result := some (.outside handler) }
  | .setValue slot value =>
    some { frame with values := Function.update frame.values slot (some value) }
  | .deviceAt slot aSlot nSlot layout handler =>
    match frame.values aSlot, frame.values nSlot with
    | some a, some n => evaluateDeviceAt target s c slot a n layout handler
    | _, _ => some { frame with result := some (.outside handler) }
  | .unmapIoSpace domain virt pages => do
    let space ← frame.ioSpaces[domain]?
    let base := virt / granule
    let first ← space.abbildung base
    if validVirtualRange target virt pages ∧ ((List.range pages).all fun i =>
        ((space.abbildung (base + i)).map Seiteneintrag.frame) == some (first.frame + i)) then
      let entries := space.entries.filter fun (page, _) => !decide (pageRange base pages page)
      let token : Zuruecknahme := ⟨domain, base, pages, space.generation + 1, first.frame, false⟩
      pure { frame with
        result := some (.pending token)
        ioSpaces := frame.ioSpaces.set domain
          { space with entries, generation := token.generation, ausstehend := token :: space.ausstehend } }
    else none
  | .flushIoSpace name => do
    let (_, token) ← frame.marken.find? (fun p => p.1.val == name.val)
    let space ← frame.ioSpaces[token.raum]?
    -- The completion of the IOTLB invalidation: the table entries are cleared and the
    -- controller has invalidated the range, so no cached translation can remain. The step
    -- consumes the pending token and returns the frames, like the release of a CPU range.
    if token.nurRechte then none
    else if token ∈ space.ausstehend &&
        ((List.range token.seiten).all fun i => (space.abbildung (token.seite + i)).isNone) then
      pure { frame with
        result := some (.frames (token.frames target.seitengranule))
        ioSpaces := frame.ioSpaces.set token.raum
          { space with ausstehend := space.ausstehend.filter (· != token) },
        marken := frame.marken.filter (fun p => p.1.val != name.val && p.2 != token) }
    else none

theorem MemInstruction.enterDmaFault_frame {target s c core vector id body fault next}
    (evaluated : (MemInstruction.enterDmaFault core vector id body fault).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  simp only [MemInstruction.evaluate] at evaluated
  split at evaluated
  · cases Option.some.inj evaluated
    exact ⟨rfl, rfl, rfl⟩
  · cases evaluated

theorem MemInstruction.finishDmaFault_frame {target s c core vector id next}
    (evaluated : (MemInstruction.finishDmaFault core vector id).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  simp only [MemInstruction.evaluate] at evaluated
  split at evaluated
  · cases Option.some.inj evaluated
    exact ⟨rfl, rfl, rfl⟩
  · cases evaluated

theorem MemInstruction.mapIoSpace_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {domain virt slot : Nat} {rights : List Speicherdienst} {next : MemFrame}
    (evaluated : (MemInstruction.mapIoSpace domain virt slot rights).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  simp only [evaluate, Option.bind_eq_bind, Option.bind_eq_some_iff] at evaluated
  obtain ⟨_, _, space, _, region, _, installed⟩ := evaluated
  simp only [MemFrame.installMapping] at installed
  split at installed
  · cases Option.some.inj installed
    exact ⟨rfl, rfl, rfl⟩
  · cases installed

/-- Clearing IOMMU entries touches neither the CPU spaces nor the translation cache. -/
theorem MemInstruction.unmapIoSpace_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {domain virt pages : Nat} {next : MemFrame}
    (evaluated : (MemInstruction.unmapIoSpace domain virt pages).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  simp only [MemInstruction.evaluate] at evaluated
  cases hspace : (s.lokal c).ioSpaces[domain]? with
  | none =>
    simp only [hspace, Option.bind_eq_bind, Option.bind_none] at evaluated
    cases evaluated
  | some space =>
    simp only [hspace, Option.bind_eq_bind, Option.bind_some] at evaluated
    cases habb : space.abbildung (virt / target.seitengranule) with
    | none =>
      simp only [habb, Option.bind_none] at evaluated
      cases evaluated
    | some first =>
      simp only [habb, Option.bind_some] at evaluated
      split at evaluated
      · simp only [Option.pure_def, Option.some.injEq] at evaluated
        subst evaluated
        exact ⟨rfl, rfl, rfl⟩
      · cases evaluated

/-- Completing an IOMMU invalidation touches neither the CPU spaces nor the translation cache. -/
theorem MemInstruction.flushIoSpace_frame {target : ZielDaten} {s : MemState} {c : Kontext}
    {name : Identifier} {next : MemFrame}
    (evaluated : (MemInstruction.flushIoSpace name).evaluate target s c = some next) :
    next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces ∧
      next.verengt = (s.lokal c).verengt := by
  simp only [MemInstruction.evaluate] at evaluated
  cases hfind : (s.lokal c).marken.find? (fun p => p.1.val == name.val) with
  | none =>
    simp only [hfind, Option.bind_eq_bind, Option.bind_none] at evaluated
    cases evaluated
  | some pair =>
    obtain ⟨nm, token⟩ := pair
    simp only [hfind, Option.bind_eq_bind, Option.bind_some] at evaluated
    cases hspace : (s.lokal c).ioSpaces[token.raum]? with
    | none =>
      simp only [hspace, Option.bind_none] at evaluated
      cases evaluated
    | some space =>
      simp only [hspace, Option.bind_some] at evaluated
      by_cases hnr : token.nurRechte = true
      · simp only [hnr, ↓reduceIte] at evaluated
        cases evaluated
      · have hnr' : token.nurRechte = false := by
          cases hb : token.nurRechte with
          | false => rfl
          | true => exact (hnr hb).elim
        simp only [hnr', Bool.false_eq_true, ↓reduceIte] at evaluated
        split at evaluated
        · simp only [Option.pure_def, Option.some.injEq] at evaluated
          subst evaluated
          exact ⟨rfl, rfl, rfl⟩
        · cases evaluated

theorem MemInstruction.mapSpaceExtent {target : ZielDaten} {s : MemState} {c : Kontext}
    {sp virt slot : Nat} {rights : List Speicherdienst} {kind : MemoryKind} {next : MemFrame}
    (evaluated : (MemInstruction.mapSpace sp virt slot rights kind).evaluate target s c = some next) :
    ∃ space region, (s.lokal c).spaces[sp]? = some space ∧
      heldMemRegion target s c slot = some region ∧
      (s.lokal c).installMapping target sp virt space region.extent rights kind
        (target.ramMappingKind kind) = some next := by
  cases space : (s.lokal c).spaces[sp]? with
  | none =>
    simp only [evaluate, space, Option.bind_eq_bind, Option.bind_none] at evaluated
    cases evaluated
  | some value =>
    cases region : heldMemRegion target s c slot with
    | none =>
      simp only [evaluate, space, region, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none] at evaluated
      cases evaluated
    | some grant => exact ⟨value, grant, rfl, rfl, by
        simpa only [evaluate, space, region, Option.bind_eq_bind, Option.bind_some] using evaluated⟩

theorem MemInstruction.mapDeviceExtent {target : ZielDaten} {s : MemState} {c : Kontext}
    {sp virt : Nat} {endpoint : Endpunkt} {rights : List Speicherdienst} {next : MemFrame}
    (evaluated : (MemInstruction.mapDevice sp virt endpoint rights).evaluate target s c = some next) :
    ∃ space k extent, (s.lokal c).spaces[sp]? = some space ∧
      (s.lokal c).deviceCatalogue = some k ∧ k.deviceWindow endpoint = some extent ∧
      (s.lokal c).installMapping target sp virt space extent rights .device
        (decide (k.plattform.ziel = target ∧ .execute ∉ rights)) = some next := by
  cases space : (s.lokal c).spaces[sp]? with
  | none =>
    simp only [evaluate, space, Option.bind_eq_bind, Option.bind_none] at evaluated
    cases evaluated
  | some value =>
    cases catalogue : (s.lokal c).deviceCatalogue with
    | none =>
      simp only [evaluate, space, catalogue, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none] at evaluated
      cases evaluated
    | some k =>
      cases grant : k.deviceWindow endpoint with
      | none =>
        simp only [evaluate, space, catalogue, grant, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none] at evaluated
        cases evaluated
      | some extent => exact ⟨value, k, extent, rfl, rfl, grant, by
          simpa only [evaluate, space, catalogue, grant, Option.bind_eq_bind,
            Option.bind_some] using evaluated⟩

theorem MemFrame.installMapping_keeps {target : ZielDaten} {frame next : MemFrame}
    {sp virt : Nat} {space : Adressraum} {extent : Strecke}
    {rights : List Speicherdienst} {kind : MemoryKind} {allowed : Bool}
    (installed : frame.installMapping target sp virt space extent rights kind allowed = some next) :
    next.tlb = frame.tlb ∧ next.deviceCatalogue = frame.deviceCatalogue := by
  simp only [installMapping] at installed
  split at installed
  · cases Option.some.inj installed
    exact ⟨rfl, rfl⟩
  · cases installed

def MemInstruction.coreReady (op : MemInstruction) (s : MemState) (c : Kontext) : Bool :=
  match op with
  | .vmNew .. | .vmVcpu .. => MemFrame.virtCoreReady s c
  | _ => true

theorem MemInstruction.coreReady_of_evaluate {op : MemInstruction} {target s c frame}
    (evaluated : op.evaluate target s c = some frame) : op.coreReady s c = true := by
  cases op <;> try rfl
  all_goals
    cases guard : MemFrame.virtCoreReady s c
    · simp only [evaluate, evaluateVmNew, evaluateVmVcpu, guard, Bool.false_eq_true, ↓reduceIte] at evaluated
      cases evaluated
    · exact guard

/-- Evaluation reads the acting frame, region rights, loans and the instruction's core guard. -/
theorem MemInstruction.evaluate_congr (op : MemInstruction) (target : ZielDaten) (c : Kontext)
    {s₁ s₂ : MemState} (locals : s₁.lokal = s₂.lokal)
    (rights : s₁.rechte = s₂.rechte) (loans : s₁.leihen = s₂.leihen)
    (ready : op.coreReady s₁ c = op.coreReady s₂ c) :
    op.evaluate target s₁ c = op.evaluate target s₂ c := by
  cases s₁
  cases s₂
  cases locals
  cases rights
  cases loans
  cases op <;> try rfl
  all_goals
    simp only [evaluate, evaluateVmNew, evaluateVmVcpu, coreReady] at ready ⊢
    rw [ready] <;> rfl

theorem MemInstruction.evaluate_congr_cores (op : MemInstruction) (target : ZielDaten) (c : Kontext)
    {s₁ s₂ : MemState} (locals : s₁.lokal = s₂.lokal)
    (rights : s₁.rechte = s₂.rechte) (loans : s₁.leihen = s₂.leihen)
    (cores : s₁.kerne = s₂.kerne) : op.evaluate target s₁ c = op.evaluate target s₂ c := by
  apply op.evaluate_congr target c locals rights loans
  cases op <;> try rfl
  all_goals simp only [coreReady, MemFrame.virtCoreReady, locals, cores]

end Gabbro.Core.Ast.LowLevel
