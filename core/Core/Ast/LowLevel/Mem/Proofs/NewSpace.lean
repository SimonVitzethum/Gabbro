module

import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

public import Core.Ast.LowLevel.Mem.Registry
public import Core.Ast.LowLevel.Mem.Proofs.Kern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen
open Gabbro.Core.Sicherheit (Absturz NeueWirkungen)
private theorem memHead_some_iff (target : ZielDaten) (op : MemInstruction)
    (s : MemState) (c : Kontext) :
    memHead target [op] s c = some op ↔
      s.status c = .laeuft ∧ c = entryContext ∧ (s.lokal c).pc = 0 ∧
        (op.evaluate target s c).isSome = true := memHead_singleton

private theorem memRegelLokal (k : Katalog) (op : MemInstruction) :
    Annahme.RegelLokal (memUnit k op) op := by
  intro c s u w P hideal
  change ∃ frame, op.evaluate k.plattform.ziel s c = some frame ∧ [P] = [op.schrittPlan s c] ∧
    u = op.interior frame c s at hideal
  rcases hideal with ⟨frame, heval, hP, hu⟩
  have hP' := (List.cons.inj hP).1
  subst P
  have hfuss : (op.schrittPlan s c).fuss = [] := rfl
  have hlesen : (op.schrittPlan s c).lesen = [] := rfl
  rw [Annahme.Befugt, hfuss, hlesen]
  constructor
  · intro x hx
    cases hx
  · intro l hl
    cases hl
/-- Every memory instruction uses the public frame and region authority and emits no output. -/
theorem memProgramFlussLokal (k : Katalog) (code : List MemInstruction)
    (virtHost : Option MemVirtHost := none) (iommu : Option (IommuDiscovery k) := none) :
    Beobachtung.FlussLokal (memProgram k code virtHost iommu) := by
  constructor
  · intro s₁ s₂ same
    have regions : s₁.regions = s₂.regions := congrArg (fun p => p.2.2.1) same
    have assignment : s₁.assignment = s₂.assignment := congrArg (fun p => p.2.1) same
    refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_, rfl, fun _ => rfl⟩
    · intro c _ _
      simp only [I.startzustand, memProgram, memBoot, Zustand.start, regions, assignment]
    · simp only [I.startzustand, memProgram, memBoot, Zustand.start, regions]
  · intro f
    constructor
    · intro c v w p u _
      refine ⟨⟨rfl, fun _ _ _ mem => (List.not_mem_nil mem).elim⟩, fun privateControl => ?_⟩
      exact (Bool.false_ne_true privateControl.symm).elim
    · intro _ c v₁ w₁ p₁ u₁ v₂ w₂ p₂ u₂ same step₁ step₂
      have run₁ : f.step k.plattform.ziel c v₁ w₁ [p₁] u₁ := step₁.2
      have run₂ : f.step k.plattform.ziel c v₂ w₂ [p₂] u₂ := step₂.2
      obtain ⟨frame₁, eval₁, plan₁, rfl⟩ := run₁
      obtain ⟨frame₂, eval₂, plan₂, rfl⟩ := run₂
      obtain ⟨locals, ends, initial, rights, loans, answers⟩ := same
      have localEq : v₁.lokal = v₂.lokal :=
        funext fun d => locals d ⟨0, Nat.zero_lt_succ _⟩ rfl
      have ready := (MemInstruction.coreReady_of_evaluate eval₁).trans
        (MemInstruction.coreReady_of_evaluate eval₂).symm
      rw [← f.evaluate_congr _ _ localEq rights loans ready, eval₁] at eval₂
      cases eval₂
      rw [(List.cons.inj plan₁).1, (List.cons.inj plan₂).1]
      have sameToken : f.abschluss v₁ c = f.abschluss v₂ c := by
        cases f <;> first | rfl | simp only [MemInstruction.abschluss, localEq]
      have samePlan : f.schrittPlan v₁ c = f.schrittPlan v₂ c := by
        cases f <;> simp only [MemInstruction.schrittPlan, sameToken, localEq]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        congrArg (Beobachtung.PlanSicht (memProgram k code virtHost iommu)) samePlan, rfl⟩
      · intro d _ _
        cases f <;>
          simp only [MemInstruction.interior, MemFrame.advance, MemFrame.installShootdown, localEq]
      · intro d
        cases f <;> try exact ends d
        all_goals
          by_cases sameActor : d = c
          · subst d
            simp only [MemInstruction.interior, Function.update_self]
          · simpa only [MemInstruction.interior, Function.update_of_ne sameActor] using ends d
      · cases f <;> exact initial
      · cases f <;> exact rights
      · cases f <;> exact loans
      · cases f <;> exact answers

theorem memFlussLokal (k : Katalog) (op : MemInstruction) :
    Beobachtung.FlussLokal (memUnit k op) := memProgramFlussLokal k [op]

theorem memProgramAkzeptiert (k : Katalog) (code : List MemInstruction)
    (hwf : KatalogWohlgeformt k) (virtHost : Option MemVirtHost := none)
    (iommu : Option (IommuDiscovery k) := none) :
    Annahme.Akzeptiert (memProgram k code virtHost iommu) := by
  let E := memProgram k code virtHost iommu
  refine ⟨⟨hwf, ?_, ⟨Aussen.zulassung_m2 k.plattform, ?_⟩, memProgramFlussLokal k code virtHost iommu,
    ?_, ?_, ?_, List.nodup_nil⟩, ?_, ?_⟩
  · intro i c s u w P hideal
    simp only [E, memProgram, MemInstruction.rule, MemInstruction.step] at hideal
    obtain ⟨_, _, hP, _⟩ := hideal
    have hPlan := (List.cons.inj hP).1
    subst P
    rw [Annahme.Befugt]
    have hfuss : (i.schrittPlan s c).fuss = [] := rfl
    have hlesen : (i.schrittPlan s c).lesen = [] := rfl
    rw [hfuss, hlesen]
    constructor
    · intro x hx; cases hx
    · intro l hl; cases hl
  · exact (memProgramAussenLokal _ code virtHost iommu).2
  · exact schrankenLokal_leer rfl rfl rfl
  · exact Gabbro.Core.Annahme.abschnittWartefrei_ohne_blockade _ fun _ _ _ hb => hb
  · refine ⟨Gabbro.Core.Maschine.eineTabelle_akzeptiert,
      fun _ _ i _ => memProgramRegelIsolation _ code _ i virtHost iommu⟩
  · intro run conforms
    change (∀ pred ∈ (E.quelltabellen.klauseln).voraus, _) ∧
      (∀ _ : I.Schnitt E run, ∀ pred ∈ (E.quelltabellen.klauseln).invariant, _) ∧
      ∀ _ : I.Schnitt E run, _ → ∀ pred ∈ (E.quelltabellen.klauseln).sicher, _
    simp only [E, memProgram]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro run conforms t o args need
      change E.quelltabellen.guard (run.zeit.zustand t.val) o args at need
      simp only [E, memProgram] at need
    · intro run conforms t waiting
      obtain ⟨C, ⟨c, hc⟩, blocked⟩ := waiting
      obtain ⟨b, hb, _, _, _⟩ := blocked c hc
      simp only [E, memProgram] at hb
    · intro run conforms t l h _ hne
      exact (hne rfl).elim

private theorem newSpaceMeaning : NewSpaceMeaningAussage := by
  intro target s c slot region hhr
  constructor
  · intro hseiten
    let space : Adressraum := ⟨region.extent, [], 0, [], false⟩
    let next : MemFrame := { s.lokal c with
      result := some (.space (s.lokal c).spaces.length)
      spaces := (s.lokal c).spaces ++ [space] }
    refine ⟨next, space, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [MemInstruction.evaluate, allocateAddressSpace, hhr]
      dsimp
      rw [if_pos hseiten]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨hseiten, List.nodup_nil, by intro entry hm; cases hm⟩
  · intro hnot
    simp only [MemInstruction.evaluate, allocateAddressSpace, hhr]
    dsimp
    rw [if_neg hnot]
theorem MemUnit.referenceImageValid : image.gueltig (Plattform.x86_64).ziel := by
  refine ⟨List.Mem.head _, ?_, ?_⟩
  · intro a byte present
    change (if a = 0 then some 0 else none) = some byte at present
    split at present
    · rename_i atZero
      subst a
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · cases present
  · intro a mem
    have h : a = 0 := List.mem_singleton.mp mem
    subst a
    exact ⟨0, rfl⟩
theorem MemUnit.referenceStartAdmitted {k : Katalog} {h : Katalog.Umgebung} {regions : List Strecke}
    (hw : Hardware k h) (img : image.gueltig k.plattform.ziel)
    (pairwise : regions.Pairwise Strecke.getrennt)
    (ok : ∀ r ∈ regions, r.von < r.bis ∧ r.bis ≤ 2 ^ k.plattform.ziel.physicalBits ∧
      ∀ e d, k.plattform.geraet e = some d → d.bus = .mmio → r.getrennt d.window) :
    Katalog.ZulStart k h image
      ⟨0, (fun i => if i = 0 then some 0 else none), regions, (fun _ => none),
        h.politik.sicht 0 []⟩ := by
  refine ⟨img, hw.kerne, ?_, ?_, pairwise, ok, ?_, rfl⟩
  · intro i hi
    refine ⟨0, ?_⟩
    change (if i = 0 then some 0 else none) = some 0
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    rfl
  · intro i c hc
    change (if i = 0 then some 0 else none) = some c at hc
    split at hc
    · rename_i hi
      subst i
      cases hc
      constructor
      · change 0 < 1
        omega
      · simpa using hw.kerne
    · cases hc
  · intro a byte hb
    change (none : Option UInt8) = some byte at hb
    cases hb
private theorem memKlauseln (k : Katalog) (op : MemInstruction) :
    KlauselnWahr (memUnit k op) := by
  intro ρ runs
  dsimp [kanonischeKlauseln, memUnit, memProgram, Quelltabellen.leer, Quellklauseln.leer]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    cases hp
  · intro t p hp
    cases hp
  · intro t done p hp
    cases hp
private theorem memWaechter (k : Katalog) (op : MemInstruction) :
    WaechterHalten (memUnit k op) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ runs t o args bedarf
    dsimp [kanonischeVerwendung, memUnit, memProgram, Quelltabellen.leer] at bedarf
    cases bedarf
  · intro ρ runs t
    rintro ⟨C, nonempty, blocked⟩
    obtain ⟨c, hc⟩ := nonempty
    obtain ⟨b, hblock, _, _, _⟩ := blocked c hc
    exact hblock
  · intro ρ runs t l h _ hne; exact (hne rfl).elim
private theorem memAkzeptiertX86 (op : MemInstruction) :
    Annahme.Akzeptiert (memUnit Plattform.x86_64.katalog op) := by
  refine ⟨⟨Plattform.katalog_wohlgeformt .x86_64, ?_, memProgramAussenLokal _ [op], memFlussLokal _ op, ?_, ?_, ?_, List.nodup_nil⟩,
    memKlauseln _ op, memWaechter _ op⟩
  · intro i
    exact memRegelLokal _ i
  · exact schrankenLokal_leer rfl rfl rfl
  · exact Gabbro.Core.Annahme.abschnittWartefrei_ohne_blockade _ fun _ _ _ hb => hb
  · refine ⟨Gabbro.Core.Maschine.eineTabelle_akzeptiert, fun _ _ i _ => memProgramRegelIsolation _ [op] _ i⟩
private def newSpaceName : Identifier :=
  ⟨['t'], ⟨'t', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by
      intro a h
      cases h⟩⟩
private theorem newSpaceName_slot :
    MemScope.slotRegion { regionen := [newSpaceName], raeume := [], marken := [] } newSpaceName = some 0 := by
  change [newSpaceName.val].idxOf? newSpaceName.val = some 0
  simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
private inductive SpaceCreation where
  | cpu
  | guest
  | io

private def SpaceCreation.form : SpaceCreation → MemForm
  | .cpu => .newSpace
  | .guest => .newGuestSpace
  | .io => .newIoSpace

private def SpaceCreation.tree (name : Identifier) : (kind : SpaceCreation) → MemTree kind.form
  | .cpu => .newSpace name
  | .guest => .newGuestSpace name
  | .io => .newIoSpace name

private def SpaceCreation.instruction : SpaceCreation → MemInstruction
  | .cpu => .newSpace 0
  | .guest => .newGuestSpace 0
  | .io => .newIoSpace 0

private def SpaceCreation.result (frame : MemFrame) (extent : Strecke) :
    SpaceCreation → MemFrame
  | .cpu => { frame with
      result := some (.space frame.spaces.length)
      spaces := frame.spaces ++ [⟨extent, [], 0, [], false⟩] }
  | .guest => { frame with
      result := some (.space frame.spaces.length)
      spaces := frame.spaces ++ [⟨extent, [], 0, [], true⟩] }
  | .io => { frame with
      result := some (.ioSpace frame.ioSpaces.length)
      ioSpaces := frame.ioSpaces ++ [⟨extent, [], 0, [], false⟩] }

private theorem spaceCreation_erfuellbar (kind : SpaceCreation) : MemErfuellbarAussage kind.form := by
  let target := Plattform.x86_64.ziel
  let k : Katalog := Plattform.x86_64.katalog
  let extent : Strecke := ⟨0, 4096⟩
  let scope : MemScope := { regionen := [newSpaceName], raeume := [], marken := [] }
  let tree := kind.tree newSpaceName
  let op := kind.instruction
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer
  let env : Katalog.Umgebung := Katalog.Umgebung.referenz k 1 sicht
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [extent],
    (fun _ => none), env.politik.sicht 0 []⟩
  let pre : List MemInstruction := []
  let E : MemUnit := memProgram k (pre ++ [op])
  let text : RawText := tree.print
  let s : MemState := (I.startzustand E start).2
  let next := kind.result (s.lokal entryContext) extent
  have hardware : Hardware k env := by
    apply Katalog.Umgebung.referenz_hardware k 1 sicht
    · exact Plattform.katalog_wohlgeformt .x86_64
    · omega
  have extent_ok : extent.seiten target := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % (2 ^ (12 : Nat)) = 0 ∧
      4096 % (2 ^ (12 : Nat)) = 0
    omega
  have regions_ok : ∀ r ∈ [extent], r.von < r.bis ∧ r.bis ≤ 2 ^ k.plattform.ziel.physicalBits ∧
      ∀ e d, k.plattform.geraet e = some d → d.bus = .mmio → r.getrennt d.window := by
    intro r hr
    have rext : r = extent := List.mem_singleton.mp hr
    subst r
    refine ⟨by change 0 < 4096; omega, by change 4096 ≤ 2 ^ (52 : Nat); omega, ?_⟩
    intro endpoint device selected mmio
    cases endpoint <;> cases selected
    · cases mmio
    · exact Or.inl (by change 4096 ≤ 0x10000000; omega)
  have admitted : E.ZulStart env start := by
    apply MemUnit.referenceStartAdmitted (k := k) (h := env) (regions := [extent]) hardware
      MemUnit.referenceImageValid
    · exact List.Pairwise.cons (by intro a ha; cases ha) List.Pairwise.nil
    · exact regions_ok
  have accepted : Annahme.Akzeptiert E := memAkzeptiertX86 op
  have hElab : elaborateMemIn k scope tree = some op := by
    cases kind <;>
      simp only [tree, SpaceCreation.tree, elaborateMemIn, elaborateMemAt, elaborateMem, op,
        SpaceCreation.instruction, scope, newSpaceName_slot, Option.map_some]
  have hParse : MemParse text tree := (memDruckKern _ tree).2
  have hhr : heldMemRegion target s entryContext 0 = some ⟨extent, [⟨0, 0⟩]⟩ := by
    rfl
  have heval : op.evaluate target s entryContext = some next := by
    cases kind
    · simp only [op, SpaceCreation.instruction, MemInstruction.evaluate, allocateAddressSpace,
        hhr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_pos extent_ok,
        next, SpaceCreation.result]
    · simp only [op, SpaceCreation.instruction, MemInstruction.evaluate, allocateAddressSpace,
        hhr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, if_pos extent_ok,
        next, SpaceCreation.result]
    · have row : k.enthaelt .iommu := by
        change Zeile.iommu ∈ Plattform.x86_64.zeilen
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        apply List.mem_append_right
        exact List.Mem.tail _ (List.mem_singleton_self _)
      exact allocateIoSpace_exact.mpr ⟨k, _, rfl, hhr, rfl, row, extent_ok, rfl⟩
  have hhead : E.system.kopf s entryContext = some op := by
    change memHead target [op] s entryContext = some op
    exact (memHead_some_iff target op s entryContext).2 ⟨rfl, rfl, rfl, by rw [heval]; rfl⟩
  have hreach : E.system.IErreichbar (I.startzustand E start).2 s := by
    change E.system.IErreichbar s s
    exact System.IErreichbar.start
  have hstep : E.system.ISchritt entryContext s () [op.schrittPlan s entryContext]
      (next.advance entryContext s) := by
    refine ⟨op, hhead, ?_⟩
    exact ⟨next, heval, rfl, by cases kind <;> rfl⟩
  have himpl : E.system.ImplSchritt entryContext s () [op.schrittPlan s entryContext]
      (next.advance entryContext s) := by
    refine ⟨op, hhead, ?_⟩
    exact ⟨next, heval, rfl, by cases kind <;> rfl⟩
  have hnodup : (scope.regionen.map Subtype.val).Nodup := by
    dsimp [scope]
    exact List.nodup_singleton _
  refine ⟨k, scope, tree, op, env, start, text, pre, s, next, ?_⟩
  exact ⟨True.intro, hardware, admitted, accepted, hnodup,
    List.nodup_nil, List.nodup_nil,
    ⟨tree, hParse, ⟨op, hElab, rfl⟩⟩, hParse, hElab, hreach, hhead, heval, hstep, himpl⟩
theorem newSpace_aussage : NewSpaceAussage :=
  ⟨memObligationsKern_alle .newSpace, newSpaceMeaning, spaceCreation_erfuellbar .cpu⟩

theorem newGuestSpace_erfuellbar : MemErfuellbarAussage .newGuestSpace :=
  spaceCreation_erfuellbar .guest

theorem newIoSpace_erfuellbar : MemErfuellbarAussage .newIoSpace :=
  spaceCreation_erfuellbar .io

theorem newGuestSpaceMeaning : NewGuestSpaceMeaningAussage := by
  intro target s c slot next
  change allocateAddressSpace target true s c slot = some next ↔ _
  cases held : heldMemRegion target s c slot with
  | none =>
      simp only [allocateAddressSpace, held, Option.bind_eq_bind, Option.bind_none,
        reduceCtorEq, false_and, exists_false]
  | some region =>
      simp only [allocateAddressSpace, held, Option.bind_eq_bind, Option.bind_some,
        Option.some.injEq, exists_eq_left']
      by_cases aligned : region.extent.seiten target
      · simp only [aligned, if_true, Option.pure_def, Option.some.injEq, true_and]
        exact eq_comm
      · simp only [aligned, if_false, reduceCtorEq, false_and]

theorem guestSpaceHostIsolation : GuestSpaceHostIsolationAussage := by
  intro target s c slot space found guestPhysical
  exact ((activate_meaning target s c slot).2 space found).2
    (fun activatable => Bool.false_ne_true (activatable.1.symm.trans guestPhysical))

theorem newGuestSpaceOrigin : NewGuestSpaceOriginAussage := by
  intro form target scope tree slot checked
  have origin : elaborateMem scope tree = some (.newGuestSpace slot) := by
    cases tree <;> simp only [elaborateMemAt] at checked
    all_goals first | exact checked | (split at checked <;> first | exact checked | cases checked)
  cases tree <;>
    simp only [elaborateMem, Option.map_eq_some_iff, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at origin
  case vmNew => split at origin <;> simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at origin
  rename_i tables
  obtain ⟨index, indexed, equal⟩ := origin
  cases equal
  exact ⟨tables, rfl, rfl, indexed⟩

theorem guestSpaceHostIsolation_erfuellbar : GuestSpaceHostIsolationErfuellbarAussage := by
  obtain ⟨k, scope, tree, op, _, start, _, pre, s, next, _, _, _, _, _, _, _, _, _,
    elaborated, reachable, _, evaluated, ideal, _⟩ := newGuestSpace_erfuellbar
  cases tree with
  | newGuestSpace tables =>
      change (scope.slotRegion tables).map MemInstruction.newGuestSpace = some op at elaborated
      obtain ⟨tablesSlot, _, rfl⟩ := Option.map_eq_some_iff.mp elaborated
      obtain ⟨region, _, _, nextFrame⟩ :=
        (newGuestSpaceMeaning k.plattform.ziel s entryContext tablesSlot next).mp evaluated
      let space : Adressraum := ⟨region.extent, [], 0, [], true⟩
      let slot := (s.lokal entryContext).spaces.length
      have found : ((next.advance entryContext s).lokal entryContext).spaces[slot]? = some space := by
        simp only [MemFrame.advance, Function.update_self, nextFrame]
        change ((s.lokal entryContext).spaces ++ [space])[slot]? = some space
        rw [List.getElem?_append_right (Nat.le_refl slot), Nat.sub_self] <;> rfl
      let op := MemInstruction.newGuestSpace tablesSlot
      let E := memProgram k (pre ++ [op])
      let origin := (I.startzustand E start).2
      have reached : E.system.IErreichbar origin (next.advance entryContext s) :=
        System.IErreichbar.schritt (Sy := E.system) (s := s)
          entryContext () [op.schrittPlan s entryContext] reachable ideal
      exact ⟨k, pre ++ [op], start, next.advance entryContext s, slot, space, reached, found, rfl,
        guestSpaceHostIsolation k.plattform.ziel _ entryContext slot space found rfl⟩

theorem newGuestSpace_aussage : NewGuestSpaceAussage :=
  ⟨memObligationsKern_alle .newGuestSpace, newGuestSpaceMeaning,
    guestSpaceHostIsolation, newGuestSpace_erfuellbar, guestSpaceHostIsolation_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel
