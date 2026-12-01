module

public import Core.Ast.LowLevel.Mem.MeaningBase

/-! Frame and extent facts of the evaluation of memory instructions. -/

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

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
