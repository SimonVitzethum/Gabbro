module

public import Core.Ast.LowLevel.Mem.IoSpaceObligations
public import Core.Ast.LowLevel.Iommu.DiscoveryReach
public import Core.Ast.LowLevel.Iommu.Run.Authority
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
public import Core.Ast.LowLevel.Mem.Proofs.Kern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Waechter
open Gabbro.Core.Annahme

/-! Joint satisfiability and meaning of `unmap` on a DMA space, with the
    reuse and take-back theorems that rest on it.

    A driver creates a DMA space from owned tables, maps one frame grant into
    the domain of its device, clears the entries and takes the revocation token;
    the frames stay reserved until `flush` of the token completes the IOTLB
    invalidation. -/

theorem memUnmapIoPrints (tree : MemTree .unmapIoSpace) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | unmapIoSpace domain virt pages =>
      simp only [MemTree.production, MemTree.printPieces, keyword, word, Identifier.print,
        PrintedToken.unquoted, printPunctuation, printOpen, printClose, printComma,
        printInteger, openParen, comma, closeParen, String.reduceToList,
        List.map_cons, List.map_nil]

theorem unmapIoMemParseOfPrint {form : MemForm} (tree : MemTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) :
    MemParse tree.print tree := by
  obtain ⟨pieces, lexical, aligned⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  have symbols : ∀ ts : List LocatedToken,
      DerivesSymbols (tokenGrammar (fun tokens (t : MemTree form) => t.production tokens))
        (ts.map Symbol.terminal) ts := by
    intro ts
    induction ts with
    | nil => exact .nil
    | cons t ts ih => exact .terminal ih
  exact .production ⟨semanticTokens pieces, rfl, by
    have hp : tree.production (canonicalTokens pieces) := by
      rw [aligned]
      exact prints
    simpa [canonicalTokens] using hp⟩ (symbols (semanticTokens pieces))

private theorem filterIo_range_find_none (base pages pg : Nat) (hpg : pageRange base pages pg)
    (entries : List (Nat × Seiteneintrag)) :
    (entries.filter (fun (page, _) => !decide (pageRange base pages page))).find?
        (fun entry => entry.1 == pg) = none := by
  apply List.find?_eq_none.mpr
  rintro ⟨page, entry⟩ hmem
  have hnot := (List.mem_filter.mp hmem).2
  by_cases heq : page = pg
  · subst page
    change (!decide (pageRange base pages pg)) = true at hnot
    have hd : decide (pageRange base pages pg) = true := decide_eq_true hpg
    rw [hd] at hnot
    cases hnot
  · intro h
    exact heq (beq_iff_eq.mp h)

private theorem filterIo_range_find_keep (base pages pg : Nat) (hpg : ¬ pageRange base pages pg) :
    ∀ entries : List (Nat × Seiteneintrag),
    (entries.filter (fun (page, _) => !decide (pageRange base pages page))).find?
        (fun entry => entry.1 == pg) = entries.find? (fun entry => entry.1 == pg) := by
  intro entries
  induction entries with
  | nil => rfl
  | cons e es ih =>
      rcases e with ⟨page, entry⟩
      by_cases hin : pageRange base pages page
      · have hne : page ≠ pg := by intro heq; subst page; exact hpg hin
        simp only [List.filter_cons, hin, decide_true, Bool.not_true, if_false,
          Bool.false_eq_true, List.find?_cons, beq_eq_false_iff_ne.mpr hne, ih]
      · simp only [List.filter_cons, hin, decide_false, Bool.not_false, if_true,
          List.find?_cons, ih]

theorem unmapIoSpace_meaning : UnmapIoSpaceMeaningAussage := by
  intro target s c domain virt pages space first hspace
  dsimp only
  intro hfirst hvalid hframes
  let granule := target.seitengranule
  let base := virt / granule
  have hcond : (List.range pages).all (fun i =>
      ((space.abbildung (base + i)).map Seiteneintrag.frame) == some (first.frame + i)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hip : i < pages := List.mem_range.mp hi
    rw [hframes i hip]
    exact beq_self_eq_true _
  let token : Zuruecknahme := ⟨domain, base, pages, space.generation + 1, first.frame, false⟩
  let entries := space.entries.filter (fun (page, _) => !decide (pageRange base pages page))
  let cleared : Adressraum :=
    { space with entries, generation := token.generation, ausstehend := token :: space.ausstehend }
  let next : MemFrame := { s.lokal c with result := some (.pending token),
    ioSpaces := (s.lokal c).ioSpaces.set domain cleared }
  have hcond' : (List.range pages).all (fun i =>
      ((space.abbildung (virt / target.seitengranule + i)).map Seiteneintrag.frame) ==
        some (first.frame + i)) = true := by
    simpa only [base, granule] using hcond
  have heval : (MemInstruction.unmapIoSpace domain virt pages).evaluate target s c = some next := by
    simp only [MemInstruction.evaluate, hspace, hfirst, hvalid, hcond', Bind.bind,
      Option.bind, Option.bind_some, and_true, if_true, ↓reduceIte]
    dsimp [next, token, cleared, entries, base, granule]
  refine ⟨next, cleared, token, heval, rfl, ?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · have hlt : domain < (s.lokal c).ioSpaces.length :=
      (List.getElem?_eq_some_iff.mp hspace).1
    dsimp [next]
    rw [List.getElem?_set_self hlt]
  · intro pg hpg
    change ((space.entries.filter (fun (page, _) => !decide (pageRange base pages page))).find?
      (fun entry => entry.1 == pg)).map Prod.snd = none
    rw [filterIo_range_find_none base pages pg hpg space.entries]
    rfl
  · intro pg hpg
    change ((space.entries.filter (fun (page, _) => !decide (pageRange base pages page))).find?
      (fun entry => entry.1 == pg)).map Prod.snd =
      (space.entries.find? (fun entry => entry.1 == pg)).map Prod.snd
    rw [filterIo_range_find_keep base pages pg hpg space.entries]
  · intro extent hsep
    have hlt : domain < (s.lokal c).ioSpaces.length :=
      (List.getElem?_eq_some_iff.mp hspace).1
    dsimp [next]
    unfold MemFrame.unreserved
    have io : (((s.lokal c).ioSpaces.set domain cleared).all
        (·.unreserved target.seitengranule extent)) = false := by
      rw [List.all_eq_false]
      refine ⟨cleared, List.mem_set hlt cleared, ?_⟩
      have hd : decide (extent.getrennt (token.frames target.seitengranule)) = false :=
        decide_eq_false hsep
      dsimp [cleared, Adressraum.unreserved]
      rw [hd]
      simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
    rw [io, Bool.and_false]

/-- A pending IOTLB invalidation keeps its frames reserved in every address space,
    so no region operation hands them out again before completion. -/
theorem ioReuse_beforeCompletion_refused : IoReuseBeforeCompletionRefusedAussage := by
  intro target s c slot region token hslot ⟨space, spaceMem, tokenMem⟩ hsep heldEq
  have guardTrue : (region.live s &&
    (s.lokal c).unreserved target.seitengranule region.extent) = true := by
    simp only [heldMemRegion, hslot, Option.join_some, Option.bind_eq_bind,
      Option.bind_some] at heldEq
    by_cases h : (region.live s &&
      (s.lokal c).unreserved target.seitengranule region.extent)
    · exact h
    · rw [if_neg h] at heldEq
      cases heldEq
  have unreserved : (s.lokal c).unreserved target.seitengranule region.extent = true := by
    simp only [Bool.and_eq_true] at guardTrue
    exact guardTrue.2
  have allIo : ((s.lokal c).ioSpaces.all fun sp =>
    sp.unreserved target.seitengranule region.extent) = true := by
    simp only [MemFrame.unreserved, Bool.and_eq_true] at unreserved
    exact unreserved.2
  have spaceFree : space.unreserved target.seitengranule region.extent = true :=
    (List.all_eq_true.mp allIo) space spaceMem
  simp only [Adressraum.unreserved, Bool.and_eq_true, decide_eq_true_eq] at spaceFree
  obtain ⟨_, _, hall⟩ := spaceFree
  have sep := List.all_eq_true.mp hall token tokenMem
  simp only [decide_eq_true_eq] at sep
  exact hsep sep

/-- Taking a lent region back into use requires the full revoke-invalidate-drain
    protocol: the region must be disjoint from every DMA mapping and from every
    pending invalidation token. Otherwise it stays out of use, in quarantine. -/
theorem ioTakeBack_requiresFlush : IoTakeBackRequiresFlushAussage := by
  intro target s c slot region hslot held
  refine ⟨?_, ?_⟩
  · intro page entry ⟨space, spaceMem, entryMem⟩
    by_cases hsep : region.extent.getrennt
        ⟨entry.frame * target.seitengranule, (entry.frame + 1) * target.seitengranule⟩
    · exact hsep
    · exact (ioMapping_reserve target s c slot region page entry hslot
        ⟨space, spaceMem, entryMem⟩ hsep held).elim
  · intro token ⟨space, spaceMem, tokenMem⟩
    by_cases hsep : region.extent.getrennt (token.frames target.seitengranule)
    · exact hsep
    · exact (ioReuse_beforeCompletion_refused target s c slot region token hslot
        ⟨space, spaceMem, tokenMem⟩ hsep held).elim

/-! Joint satisfiability over a driver program: the DMA space is created from
    owned tables, one frame grant is mapped into the domain, and the entries are
    cleared with the revocation token pending. -/

private def dsName : Identifier :=
  keywordName 'd' [] (by decide) (fun _ mem => (List.not_mem_nil mem).elim)

private def scopeU : MemScope :=
  { regionen := [], raeume := [], marken := [], ioSpaceNames := [dsName] }

private def kU := Plattform.x86_64.katalog

private def unitU := exampleDiscovery true

private def envU := Katalog.Umgebung.referenz kU 1 (fun _ _ => AussenSicht.leer)

private def tablesU : Strecke := ⟨0, 4096⟩

private def framesU : Strecke := ⟨4096, 8192⟩

private def startU : AussenStart :=
  ⟨0, (fun i => if i = 0 then some 0 else none), [tablesU, framesU],
    (fun _ => none), envU.politik.sicht 0 []⟩

private def rightsU : List Speicherdienst := [.read, .write]

private def allocU := MemInstruction.newIoSpace 0

private def mapU := MemInstruction.mapIoSpace 0 0 1 rightsU

private def opU := MemInstruction.unmapIoSpace 0 0 1

private def prefixU : List MemInstruction := [allocU, mapU]

private def codeU : List MemInstruction := [allocU, mapU, opU]

private theorem prefixUEq : prefixU ++ [opU] = codeU := by rfl

private def eU := memProgram kU codeU (iommu := some unitU)

private def sU0 : MemState := (I.startzustand eU startU).2

private theorem hwfU : KatalogWohlgeformt kU :=
  Plattform.katalog_wohlgeformt .x86_64

private theorem hwU : Hardware kU envU :=
  Katalog.Umgebung.referenz_hardware _ _ _ hwfU (by omega)

private def tableRegionU : MemRegion := ⟨tablesU, [⟨0, 0⟩]⟩

private def frameRegionU : MemRegion := ⟨framesU, [⟨1, 0⟩]⟩

private theorem heldU0 :
    heldMemRegion kU.plattform.ziel sU0 entryContext 0 = some tableRegionU := by
  rfl

private theorem tablesU_seiten : tablesU.seiten kU.plattform.ziel := by
  change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
  constructor
  · omega
  constructor
  · omega
  constructor <;> rfl

private def spaceU0 : Adressraum := ⟨tablesU, [], 0, [], false⟩

private def frameU1 : MemFrame :=
  { sU0.lokal entryContext with result := some (.ioSpace 0), ioSpaces := [spaceU0] }

private theorem evalU0 :
    allocU.evaluate kU.plattform.ziel sU0 entryContext = some frameU1 :=
  allocateIoSpace_exact.mpr
    ⟨kU, tableRegionU, rfl, heldU0, rfl, iommuSelected, tablesU_seiten, rfl⟩

private def sU1 : MemState := allocU.interior frameU1 entryContext sU0

private theorem headU0 : eU.system.kopf sU0 entryContext = some allocU :=
  ioHeadAt rfl rfl rfl evalU0

private theorem heldU1 :
    heldMemRegion kU.plattform.ziel sU1 entryContext 1 = some frameRegionU := by
  rfl

private theorem rightsU_ne : rightsU ≠ [] := by
  intro h
  cases h

private theorem framesU_seiten : framesU.seiten kU.plattform.ziel := by
  change 4096 < 8192 ∧ 8192 ≤ 2 ^ (52 : Nat) ∧ 4096 % 4096 = 0 ∧ 8192 % 4096 = 0
  constructor
  · omega
  constructor
  · omega
  constructor <;> rfl

private theorem validU : validVirtualRange kU.plattform.ziel 0 1 := by
  have hv : kU.plattform.ziel.virtuell 0 := by
    left
    change 0 < 2 ^ (48 - 1 : Nat)
    exact Nat.pow_pos (by omega)
  simp only [validVirtualRange, show kU.plattform.ziel.seitengranule = 4096 by rfl,
    Nat.zero_mod, Nat.zero_lt_one, true_and, decide_true, List.range_one, List.all_cons,
    List.all_nil, Bool.true_and, zero_add, zero_mul, decide_eq_true hv]

private theorem emptyU0 :
    (List.range 1).all (fun i => (spaceU0.abbildung (0 + i)).isNone) = true := by
  simp only [List.range_one, List.all_cons, List.all_nil, Bool.true_and, zero_add,
    spaceU0, Adressraum.abbildung, List.find?_nil, Option.map_none, Option.isNone]

private theorem pendingU0 :
    spaceU0.ausstehend.all
      (fun token => (List.range 1).all (fun i => decide (¬ token.contains (0 + i)))) = true := by
  rfl

private theorem allowedU :
    (kU.plattform.ziel.ramMappingKind .normal && decide (.execute ∉ rightsU)) = true := by
  rfl

private def mappedU : Adressraum :=
  { spaceU0 with entries := [(0, ⟨1, rightsU, 0, .normal⟩)] }

private def frameU2 : MemFrame :=
  { (sU1.lokal entryContext) with result := some .mapped, ioSpaces := [mappedU] }

private theorem evalU1 :
    mapU.evaluate kU.plattform.ziel sU1 entryContext = some frameU2 := by
  simp only [mapU, MemInstruction.evaluate, MemFrame.installMapping, heldU1, rightsU_ne,
    framesU_seiten, validU, emptyU0, pendingU0, allowedU, true_and, Bind.bind, Option.bind,
    Option.bind_some, and_true, if_true, ↓reduceIte, List.range_one, List.map_cons,
    List.map_nil, List.nil_append, List.set_cons_zero]
  dsimp [frameU2, mappedU]
  rfl

private def sU2 : MemState := mapU.interior frameU2 entryContext sU1

private theorem headU1 : eU.system.kopf sU1 entryContext = some mapU :=
  ioHeadAt rfl rfl rfl evalU1

private theorem firstU : mappedU.abbildung 0 = some ⟨1, rightsU, 0, .normal⟩ := by
  rfl

private theorem framesUU :
    (List.range 1).all (fun i => ((mappedU.abbildung (0 + i)).map Seiteneintrag.frame) ==
      some ((⟨1, rightsU, 0, .normal⟩ : Seiteneintrag).frame + i)) = true := by
  simp only [List.range_one, List.all_cons, List.all_nil, Bool.true_and, zero_add,
    mappedU, Adressraum.abbildung, List.find?_cons, List.find?_nil, Option.map_none,
    beq_self_eq_true, if_true, Option.map_some]

private theorem pageU0 : pageRange 0 1 0 := ⟨by omega, by omega⟩

private def tokenU : Zuruecknahme := ⟨0, 0, 1, 1, 1, false⟩

private def clearedU : Adressraum := ⟨tablesU, [], 1, [tokenU], false⟩

private def frameU3 : MemFrame :=
  { (sU2.lokal entryContext) with result := some (.pending tokenU), ioSpaces := [clearedU] }

private theorem evalU2 :
    opU.evaluate kU.plattform.ziel sU2 entryContext = some frameU3 := by
  simp only [opU, MemInstruction.evaluate, firstU, validU, framesUU,
    Bind.bind, Option.bind, Option.bind_some, and_true, if_true, ↓reduceIte,
    List.range_one, List.filter_cons, pageU0, decide_true, Bool.not_true, if_false,
    List.filter_nil, List.set_cons_zero]
  dsimp [frameU3, clearedU, tokenU]
  rfl

private def sU3 : MemState := opU.interior frameU3 entryContext sU2

private theorem headU2 : eU.system.kopf sU2 entryContext = some opU :=
  ioHeadAt rfl rfl rfl evalU2

private theorem runU1 : eU.system.IErreichbar sU0 sU1 :=
  System.IErreichbar.schritt entryContext () [plan] .start
    ⟨allocU, headU0, ⟨frameU1, evalU0, rfl, rfl⟩⟩

private theorem runU : eU.system.IErreichbar sU0 sU2 :=
  System.IErreichbar.schritt entryContext () [plan] runU1
    ⟨mapU, headU1, ⟨frameU2, evalU1, rfl, rfl⟩⟩

private theorem elabU :
    elaborateMemIn kU scopeU (MemTree.unmapIoSpace dsName 0 1) = some opU := by
  rfl

private theorem zulU : eU.ZulStart envU startU := by
  apply MemUnit.referenceStartAdmitted hwU MemUnit.referenceImageValid
  · refine List.Pairwise.cons ?_
      (List.Pairwise.cons (by intro a absent; cases absent) List.Pairwise.nil)
    intro other member
    obtain rfl := List.mem_singleton.mp member
    exact Or.inl (by change 4096 ≤ 4096; omega)
  · intro region member
    rcases List.mem_cons.mp member with rfl | inFrames
    · refine ⟨by change 0 < 4096; omega, by change 4096 ≤ 2 ^ (52 : Nat); omega, ?_⟩
      intro endpoint device enabled mmio
      cases endpoint <;> cases enabled
      · cases mmio
      · exact Or.inl (by change 4096 ≤ 0x10000000; omega)
    · obtain rfl := List.mem_singleton.mp inFrames
      refine ⟨by change 4096 < 8192; omega, by change 8192 ≤ 2 ^ (52 : Nat); omega, ?_⟩
      intro endpoint device enabled mmio
      cases endpoint <;> cases enabled
      · cases mmio
      · exact Or.inl (by change 8192 ≤ 0x10000000; omega)

theorem unmapIoSpace_joint : UnmapIoSpaceJointAussage := by
  let tree : MemTree .unmapIoSpace := .unmapIoSpace dsName 0 1
  refine ⟨kU, unitU, scopeU, tree, opU, envU, startU, tree.print, prefixU, sU2, frameU3, ?_⟩
  refine ⟨?_, hwU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, 1, 0, rightsU, rfl, rfl⟩
  · exact zulU
  · simpa only [prefixUEq] using
      memProgramAkzeptiert kU codeU hwfU (iommu := some unitU)
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_nil
  · refine ⟨tree, (memDruckKern _ tree).2, ?_⟩
    exact ⟨opU, elabU, rfl⟩
  · exact (memDruckKern _ tree).2
  · exact elabU
  · simpa only [prefixUEq] using runU
  · simpa only [prefixUEq] using headU2
  · simpa only [prefixUEq] using evalU2
  · simpa only [prefixUEq] using
      ⟨opU, headU2, ⟨frameU3, evalU2, rfl, rfl⟩⟩
  · simpa only [prefixUEq] using
      ⟨opU, headU2, ⟨frameU3, evalU2, rfl, rfl⟩⟩

theorem unmapIoSpace_aussage : UnmapIoSpaceAussage :=
  ⟨memObligationsKern_alle .unmapIoSpace, unmapIoSpace_meaning, unmapIoSpace_joint⟩

end Gabbro.Core.Ast.LowLevel
