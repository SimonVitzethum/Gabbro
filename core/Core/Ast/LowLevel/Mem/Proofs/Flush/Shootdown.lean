module

public import Core.Ast.LowLevel.Mem.Proofs.Flush.Flush
public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.Bindung

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

private theorem cache_miss_of_shootdown {cache : TranslationCache} {token : Zuruecknahme}
    (clear : cache.Frei token.raum token.seite token.seiten) (core page : Nat)
    (inside : token.contains page) : cache.sicht core token.raum page = none := by
  unfold TranslationCache.sicht
  have miss : (cache.zellen.find? (fun cell =>
      cell.kern == core && cell.raum == token.raum && cell.seite == page)) = none := by
    apply List.find?_eq_none.mpr
    intro cell member hit
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    have outside := clear cell member
    simp only [TlbZelle.imBereich, decide_eq_false_iff_not] at outside
    exact outside ⟨hit.1.2, hit.2.symm ▸ inside⟩
  rw [miss]
  rfl

private theorem flush_frame_release {target : ZielDaten} {s : MemState} {c : Kontext}
    {name : Identifier} {token : Zuruecknahme} {frame : MemFrame}
    (bound : (MemInstruction.flushSpace name).abschluss s c = some token)
    (eval : (MemInstruction.flushSpace name).evaluate target s c = some frame)
    (frames : frame.result = some (.frames (token.frames target.seitengranule))) :
    (s.lokal c).tlb.Frei token.raum token.seite token.seiten ∧
    frame.tlb = (s.lokal c).tlb ∧
    ∀ page, token.contains page → frame.tabellenSicht token.raum page = none := by
  cases found : (s.lokal c).marken.find? (fun p => p.1.val == name.val) with
  | none =>
    simp only [MemInstruction.abschluss, found, Option.map_none] at bound
    cases bound
  | some binding =>
    obtain ⟨boundName, selected⟩ := binding
    simp only [MemInstruction.abschluss, found, Option.map_some, Option.some.injEq] at bound
    subst selected
    cases spaceAt : (s.lokal c).spaces[token.raum]? with
    | none =>
      simp only [MemInstruction.evaluate, found, spaceAt, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none] at eval
      cases eval
    | some space =>
      cases kind : token.nurRechte
      · simp only [MemInstruction.evaluate, found, spaceAt, Option.bind_eq_bind, Option.bind_some,
          kind, Bool.false_eq_true, if_false] at eval
        split at eval
        · rename_i done
          simp only [Bool.and_eq_true] at done
          simp only [Option.pure_def, Option.some.injEq] at eval
          subst frame
          refine ⟨TranslationCache.frei_eq_true.mp done.2, rfl, ?_⟩
          intro page inside
          have pos : token.raum < (s.lokal c).spaces.length :=
            (List.getElem?_eq_some_iff.mp spaceAt).1
          have index : page - token.seite < token.seiten := by
            change token.seite ≤ page ∧ page < token.seite + token.seiten at inside
            omega
          have offset : token.seite + (page - token.seite) = page := by
            change token.seite ≤ page ∧ page < token.seite + token.seiten at inside
            omega
          have absent := List.all_eq_true.mp done.1.2 _ (List.mem_range.mpr index)
          rw [offset] at absent
          simp only [MemFrame.tabellenSicht, List.getElem?_set_self pos]
          change space.abbildung page = none
          cases entry : space.abbildung page with
          | none => first | exact entry | rfl
          | some entry =>
            simp only [entry, Option.isNone] at absent
            cases absent
        · cases eval
      · simp only [MemInstruction.evaluate, found, spaceAt, Option.bind_eq_bind, Option.bind_some,
          kind, if_true] at eval
        split at eval
        · simp only [Option.pure_def, Option.some.injEq] at eval
          subst frame
          cases frames
        · cases eval

/-- Every checked frame release observes the absence of translations on all cores before returning
    the frames. The released pages remain absent in the successor's bound MMU view. The trace
    identifies the same revocation and epoch as the checked instruction. -/
def MemShootdownAussage : Prop :=
  ∀ {k : Katalog} {code : List MemInstruction} {hw : HwLauf} {t : Nat}
    {s next : MemState} {c : Kontext} {name : Identifier} {token : Zuruecknahme},
    (memProgram k code).system.kopf s c = some (.flushSpace name) →
    ImplSchritt memSetup (memProgram k code).system k hw t s
      (.kontext c (), ⟨[], [.ruecknahmeAbgeschlossen s.epoche token]⟩) next →
    (next.lokal c).result = some (.frames (token.frames k.plattform.ziel.seitengranule)) →
    (MemInstruction.flushSpace name).abschluss s c = some token ∧
    (s.lokal c).tlb.Frei token.raum token.seite token.seiten ∧
    (next.lokal c).tlb = (s.lokal c).tlb ∧
    ∀ core addr right, k.plattform.ziel.virtuell addr →
      token.contains (addr / k.plattform.ziel.seitengranule) →
      uebersetze k.plattform.ziel (next.lokal c).mmuSicht core token.raum addr right =
        .error .absent

/-- Model name (PERFECT-MODEL §3.4): the frame-release protocol observes the absence of
    translations on every core. `mem_shootdown` proves this statement. -/
def FlushProtocol : Prop :=
  MemShootdownAussage

theorem mem_shootdown : MemShootdownAussage := by
  intro k code hw t s next c name token head step frames
  obtain ⟨op, frame, chosen, eval, label, rfl⟩ := memKontextSchrittGenau step
  cases Option.some.inj (chosen.symm.trans head)
  obtain ⟨selected, bound, _, _⟩ := MemInstruction.flushToken eval
  have key : (MemInstruction.flushSpace name).abschluss s c = some token := by
    change (MemInstruction.flushSpace name).abschluss s c = some selected at bound
    rw [MemInstruction.schrittSpur, bound] at label
    cases label
    exact bound
  have result : frame.result = some (.frames (token.frames k.plattform.ziel.seitengranule)) := by
    simpa only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance,
      Function.update_self] using frames
  obtain ⟨clear, cache, table⟩ := flush_frame_release key eval result
  simp only [MemInstruction.successor, MemInstruction.interior, MemFrame.advance, Function.update_self]
  refine ⟨key, clear, cache, ?_⟩
  intro core addr right virtual inside
  have miss := cache_miss_of_shootdown clear core _ inside
  have absent := table _ inside
  change uebersetze k.plattform.ziel frame.mmuSicht core token.raum addr right = .error .absent
  unfold uebersetze MemFrame.mmuSicht
  simp only [virtual, not_true_eq_false, if_false, cache, miss, absent] <;> rfl

theorem flushProtocol : FlushProtocol := mem_shootdown

/-- An invalidation step changes neither the installed tables nor the cells of a different
    core, space or page. A release must therefore have observed every such cell absent. -/
def MemInvalidationAussage : Prop :=
  ∀ target s c core space page,
    ∃ frame, (MemInstruction.tlbVerdraengen core space page).evaluate target s c = some frame ∧
      frame.spaces = (s.lokal c).spaces ∧
      ∀ cell, cell ∈ frame.tlb.zellen ↔
        cell ∈ (s.lokal c).tlb.zellen ∧
          ¬ (cell.kern = core ∧ cell.raum = space ∧ cell.seite = page)

theorem mem_invalidation : MemInvalidationAussage := by
  intro target s c core space page
  refine ⟨{ s.lokal c with tlb := ⟨(s.lokal c).tlb.zellen.filter fun cell =>
    !decide (cell.kern = core ∧ cell.raum = space ∧ cell.seite = page)⟩ }, rfl, rfl, ?_⟩
  intro cell
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

/-- A pending revocation is closed under concrete steps: neither a context
    transition nor interrupt delivery can restore one of its retired cells. -/
theorem mem_noRefill_implStep {k : Katalog} {code : List MemInstruction} {hw : HwLauf} {t : Nat}
    {s next : MemState} {label : SchrittWahl PUnit × SchrittSpur Nat UInt8}
    (step : ImplSchritt memSetup (memProgram k code).system k hw t s label next)
    {owner : Kontext} {token : Zuruecknahme} {space : Adressraum}
    (found : (s.lokal owner).spaces[token.raum]? = some space)
    (pending : token ∈ space.ausstehend) (covered : space.FreiAusstehend)
    {cell : TlbZelle} (inSpace : cell.raum = token.raum) (inRange : token.contains cell.seite)
    (stillCached : cell ∈ (next.lokal owner).tlb.zellen) :
    cell ∈ (s.lokal owner).tlb.zellen := by
  cases step with
  | kontext quiet ready rule carried =>
    rename_i _ _ _ actor _
    obtain ⟨op, frame, _, evaluated, _, rfl⟩ :=
      memKontextSchrittGenau (.kontext quiet ready rule carried)
    rw [MemInstruction.successor_lokal] at stillCached
    obtain ⟨installed, localEq, _, tlb, _⟩ := op.interior_frame frame actor s
    rw [localEq] at stillCached
    by_cases same : owner = op.frameOwner actor
    · subst owner
      rw [Function.update_self, tlb] at stillCached
      exact keineFuellung_speicher _ op s actor evaluated found pending covered
        cell inSpace inRange stillCached
    · simpa only [Function.update_of_ne same] using stillCached
  | antwort _ delivered =>
    obtain ⟨_, _, _, installed⟩ := delivered
    rw [installed] at stillCached
    exact stillCached
  | interrupt _ delivered =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, installed⟩ := delivered
    rw [installed] at stillCached
    exact stillCached
  | iommu dma =>
    rw [dma.lokal] at stillCached
    exact stillCached
  | absturz crash =>
    rw [crash.genau.2] at stillCached
    change cell ∈ ((memBoot [] (some 0) (physicalCores := some 0)).lokal owner).tlb.zellen at stillCached
    by_cases same : owner = entryContext
    · simp only [memBoot, same, if_true, List.not_mem_nil] at stillCached
    · simp only [memBoot, if_neg same, List.not_mem_nil] at stillCached

/-- The same no-refill condition holds between consecutive cuts of an actual
    execution, including a cut where the hardware only waits. -/
theorem mem_noRefill_implCut {k : Katalog} {code : List MemInstruction}
    (run : Lauf (memProgram k code)) {t : Nat} {s next : MemState}
    (before : run.zeit.zustand t = some s) (after : run.zeit.zustand (t + 1) = some next)
    {owner : Kontext} {token : Zuruecknahme} {space : Adressraum}
    (found : (s.lokal owner).spaces[token.raum]? = some space)
    (pending : token ∈ space.ausstehend) (covered : space.FreiAusstehend)
    {cell : TlbZelle} (inSpace : cell.raum = token.raum) (inRange : token.contains cell.seite)
    (stillCached : cell ∈ (next.lokal owner).tlb.zellen) :
    cell ∈ (s.lokal owner).tlb.zellen := by
  have tick := run.zeit.takt t
  rw [before, after] at tick
  cases tick with
  | schritt _ took =>
    cases took with
    | schritt step => exact mem_noRefill_implStep step found pending covered inSpace inRange stillCached
  | wartet _ equal _ => cases Option.some.inj equal; exact stillCached

theorem mem_shootdown_erfuellbar :
    ∃ k code hw t s next name token,
      (memProgram k code).system.kopf s entryContext = some (.flushSpace name) ∧
      ImplSchritt memSetup (memProgram k code).system k hw t s
        (.kontext entryContext (), ⟨[], [.ruecknahmeAbgeschlossen s.epoche token]⟩) next ∧
      (next.lokal entryContext).result = some (.frames (token.frames k.plattform.ziel.seitengranule)) := by
  obtain ⟨k, code, _, _, hw, t, s, frame, name, token, _, _, _, _, head, _, frames, step, _⟩ :=
    memFlushFreigabe_erfuellbar
  refine ⟨k, code, hw, t, s, frame.advance entryContext s, name, token, head, step, ?_⟩
  simpa only [MemFrame.advance, Function.update_self] using frames

end Gabbro.Core.Ast.LowLevel
