module

public import Core.Ast.LowLevel.Mem.VirtState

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

def pageRange (base pages index : Nat) : Prop := base ≤ index ∧ index < base + pages

instance (base pages index : Nat) : Decidable (pageRange base pages index) :=
  inferInstanceAs (Decidable (_ ∧ _))

def validVirtualRange (target : ZielDaten) (virt pages : Nat) : Bool :=
  decide (0 < pages ∧ virt % target.seitengranule = 0) &&
    (List.range pages).all fun i => decide (target.virtuell (virt + i * target.seitengranule))

/-- The cells of a page range of one space, on every core. -/
def TlbZelle.imBereich (zelle : TlbZelle) (space base pages : Nat) : Bool :=
  decide (zelle.raum = space ∧ pageRange base pages zelle.seite)

/-- Dropping the cells of a page range on every core. -/
def TranslationCache.invalidate (cache : TranslationCache) (space base pages : Nat) : TranslationCache :=
  ⟨cache.zellen.filter fun zelle => !zelle.imBereich space base pages⟩

/-- No core caches a translation of a page of the range. -/
def TranslationCache.Frei (cache : TranslationCache) (space base pages : Nat) : Prop :=
  ∀ zelle ∈ cache.zellen, zelle.imBereich space base pages = false

def TranslationCache.frei (cache : TranslationCache) (space base pages : Nat) : Bool :=
  cache.zellen.all fun zelle => !zelle.imBereich space base pages

theorem TranslationCache.frei_eq_true {cache : TranslationCache} {space base pages : Nat} :
    cache.frei space base pages = true ↔ cache.Frei space base pages := by
  simp only [TranslationCache.frei, TranslationCache.Frei, List.all_eq_true, Bool.not_eq_true']

theorem TranslationCache.frei_invalidate (cache : TranslationCache) (space base pages : Nat) :
    (cache.invalidate space base pages).Frei space base pages := by
  intro zelle mem
  have kept := (List.mem_filter.mp mem).2
  simpa only [Bool.not_eq_true'] using kept

theorem TranslationCache.haelt_invalidate (cache : TranslationCache)
    (space base pages core sp page : Nat) (entry : Seiteneintrag) :
    (cache.invalidate space base pages).Haelt core sp page entry ↔
      cache.Haelt core sp page entry ∧ ¬ (sp = space ∧ pageRange base pages page) := by
  simp only [TranslationCache.Haelt, TranslationCache.invalidate, List.mem_filter,
    TlbZelle.imBereich, Bool.not_eq_true', decide_eq_false_iff_not]

/-- A cached translation grants no more than the table entry of its page: whenever the entry maps the
    cell's frame, every right the cell carries is a right of the entry. -/
def TlbZelle.RechteGedeckt (zelle : TlbZelle) (space : Adressraum) : Prop :=
  ∀ entry, space.abbildung zelle.seite = some entry → entry.frame = zelle.eintrag.frame →
    ∀ right ∈ zelle.eintrag.rights, right ∈ entry.rights

def TlbZelle.rechteGedeckt (zelle : TlbZelle) (space : Adressraum) : Bool :=
  match space.abbildung zelle.seite with
  | none => true
  | some entry =>
    !decide (entry.frame = zelle.eintrag.frame) ||
      zelle.eintrag.rights.all fun right => decide (right ∈ entry.rights)

theorem TlbZelle.rechteGedeckt_eq_true {zelle : TlbZelle} {space : Adressraum} :
    zelle.rechteGedeckt space = true ↔ zelle.RechteGedeckt space := by
  unfold TlbZelle.rechteGedeckt TlbZelle.RechteGedeckt
  rcases hm : space.abbildung zelle.seite with _ | entry
  · constructor
    · intro _ entry hfound
      simp only [hm, reduceCtorEq] at hfound
    · intro _
      (try simp only [hm])
      (try rfl)
  · have key : (!decide (entry.frame = zelle.eintrag.frame) ||
        zelle.eintrag.rights.all fun right => decide (right ∈ entry.rights)) = true ↔
        (entry.frame = zelle.eintrag.frame → ∀ right ∈ zelle.eintrag.rights, right ∈ entry.rights) := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro (h | h) same
        · exact absurd same h
        · exact h
      · intro h
        by_cases same : entry.frame = zelle.eintrag.frame
        · exact Or.inr (h same)
        · exact Or.inl same
    simp only [hm]
    refine Iff.trans key ?_
    constructor
    · intro h entry' hfound same
      have e : entry = entry' := Option.some.inj hfound
      subst e
      exact h same
    · intro h same
      exact h entry rfl same

/-- No cell of the page range is wider than the table of its space: the shootdown of a narrowing has
    finished. Cells of other pages and other spaces are not asked. -/
def TranslationCache.NichtBreiter (cache : TranslationCache) (space : Adressraum)
    (raum base pages : Nat) : Prop :=
  ∀ zelle ∈ cache.zellen, zelle.imBereich raum base pages = true → zelle.RechteGedeckt space

def TranslationCache.nichtBreiter (cache : TranslationCache) (space : Adressraum)
    (raum base pages : Nat) : Bool :=
  cache.zellen.all fun zelle => !zelle.imBereich raum base pages || zelle.rechteGedeckt space

theorem TranslationCache.nichtBreiter_eq_true {cache : TranslationCache} {space : Adressraum}
    {raum base pages : Nat} :
    cache.nichtBreiter space raum base pages = true ↔ cache.NichtBreiter space raum base pages := by
  simp only [TranslationCache.nichtBreiter, TranslationCache.NichtBreiter, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', TlbZelle.rechteGedeckt_eq_true]
  constructor
  · intro h zelle mem inside
    rcases h zelle mem with h | h
    · rw [inside] at h
      cases h
    · exact h
  · intro h zelle mem
    by_cases inside : zelle.imBereich raum base pages = true
    · exact Or.inr (h zelle mem inside)
    · exact Or.inl (by simpa only [Bool.not_eq_true] using inside)

/-- The pending narrowings of `space` over the page range do not overlap: no page of the range is
    covered by a token of this space. -/
def MemFrame.verengtFrei (frame : MemFrame) (raum base pages : Nat) : Bool :=
  frame.verengt.all fun token =>
    !decide (token.raum = raum) || (List.range pages).all fun i => !decide (token.contains (base + i))

theorem MemFrame.verengtFrei_eq_true {frame : MemFrame} {raum base pages : Nat} :
    frame.verengtFrei raum base pages = true ↔
      ∀ token ∈ frame.verengt, token.raum = raum → ∀ i < pages, ¬ token.contains (base + i) := by
  simp only [MemFrame.verengtFrei, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_range]
  constructor
  · intro h token mem same i hi
    rcases h token mem with h | h
    · exact absurd same h
    · exact h i hi
  · intro h token mem
    by_cases same : token.raum = raum
    · exact Or.inr fun i hi => h token mem same i hi
    · exact Or.inl same

/-- Both RAM and device mappings install entries by the same range check. -/
def MemFrame.installMapping (frame : MemFrame) (target : ZielDaten) (sp virt : Nat)
    (space : Adressraum) (extent : Strecke) (rights : List Speicherdienst) (kind : MemoryKind)
    (allowed : Bool) : Option MemFrame :=
  let granule := target.seitengranule
  let pages := (extent.bis - extent.von) / granule
  let base := virt / granule
  let range := List.range pages
  if allowed = true ∧ rights ≠ [] ∧ extent.seiten target ∧
      validVirtualRange target virt pages ∧
      (range.all fun i => (space.abbildung (base + i)).isNone) ∧
      (space.ausstehend.all fun token =>
        range.all fun i => decide (¬ token.contains (base + i))) then
    let entries := range.map fun i => (base + i, ⟨extent.von / granule + i, rights, space.generation, kind⟩)
    some { frame with
      result := some .mapped
      spaces := frame.spaces.set sp { space with entries := space.entries ++ entries } }
  else none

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
