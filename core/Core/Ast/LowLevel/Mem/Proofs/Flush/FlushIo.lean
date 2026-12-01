module

public import Core.Ast.LowLevel.Mem.IoSpaceObligations
public import Core.Ast.LowLevel.Iommu.DiscoveryReach
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
public import Core.Ast.LowLevel.Mem.Proofs.Kern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Waechter
open Gabbro.Core.Annahme

/-! Meaning and joint satisfiability of `flush` on a DMA space.

    The bound token of a cleared DMA range is consumed only after the IOTLB
    invalidation completed; the step returns the frames. Any other state refuses
    the step, so a frame mapped in an IOMMU space is handed out again only after
    unmap and the completed invalidation. -/

theorem memFlushIoPrints (tree : MemTree .flushIoSpace) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | flushIoSpace name =>
      simp only [MemTree.production, MemTree.printPieces, word, keyword,
        Identifier.print, PrintedToken.unquoted, printPunctuation, printOpen, printClose,
        openParen, closeParen, String.reduceToList]
      rfl

theorem memParseOfPrintIo {form : MemForm} (tree : MemTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) : MemParse tree.print tree := by
  obtain ⟨pieces, lex, aligned⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lex, ?_⟩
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

private theorem flushIoRelease (target : ZielDaten) (s : MemState) (c : Kontext) (name : Identifier)
    (token : Zuruecknahme) (space : Adressraum)
    (hfind : ((s.lokal c).marken.find? (fun p => p.1.val == name.val)).map Prod.snd = some token)
    (hspace : (s.lokal c).ioSpaces[token.raum]? = some space) (hnr : token.nurRechte = false) :
    (token ∈ space.ausstehend ∧ (∀ i < token.seiten, space.abbildung (token.seite + i) = none) →
      ∃ next flushed, (MemInstruction.flushIoSpace name).evaluate target s c = some next ∧
        next.result = some (.frames (token.frames target.seitengranule)) ∧
        next.ioSpaces[token.raum]? = some flushed ∧ flushed.entries = space.entries ∧
        token ∉ flushed.ausstehend ∧
        (∀ bound ∈ next.marken, bound.2 ≠ token) ∧
        next.tlb = (s.lokal c).tlb ∧ next.spaces = (s.lokal c).spaces) ∧
    ((token ∉ space.ausstehend ∨ (∃ pg, token.contains pg ∧ (space.abbildung pg).isSome)) →
      (MemInstruction.flushIoSpace name).evaluate target s c = none) := by
  let frame := s.lokal c
  let granule := target.seitengranule
  obtain ⟨pair, hf, hp⟩ := Option.map_eq_some_iff.mp hfind
  rcases pair with ⟨nm, tok⟩
  change tok = token at hp
  subst tok
  have hfind' : frame.marken.find? (fun p => p.1.val == name.val) = some (nm, token) := by
    simpa only [frame] using hf
  let flushed : Adressraum :=
    { space with ausstehend := space.ausstehend.filter (fun t => t != token) }
  let next : MemFrame :=
    { frame with
      result := some (.frames (token.frames granule))
      ioSpaces := frame.ioSpaces.set token.raum flushed
      marken := frame.marken.filter (fun p => p.1.val != name.val && p.2 != token) }
  refine ⟨?_, ?_⟩
  · intro hcond
    have hall : (List.range token.seiten).all
        (fun i => (space.abbildung (token.seite + i)).isNone) = true := by
      rw [List.all_eq_true]
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [hcond.2.1 i hi']
      rfl
    have hmem : decide (token ∈ space.ausstehend) = true := by
      rw [decide_eq_true]
      exact hcond.1
    have hif : (decide (token ∈ space.ausstehend) &&
        (List.range token.seiten).all
          (fun i => (space.abbildung (token.seite + i)).isNone)) = true := by
      simp only [hmem, hall, Bool.and_true]
    refine ⟨next, flushed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [MemInstruction.evaluate, frame, granule, hfind', hspace,
        Option.bind_eq_bind, Option.bind_some, hnr, Bool.false_eq_true, ↓reduceIte, hif, if_true, next, flushed]
      rfl
    · simp only [next, granule]
    · have hlt : token.raum < frame.ioSpaces.length :=
        (List.getElem?_eq_some_iff.mp hspace).1
      simp only [next, List.getElem?_set_self hlt]
    · rfl
    · intro hm
      have hm' := List.mem_filter.mp (by simpa only [flushed] using hm)
      have hne : (token != token) = false := bne_self_eq_false token
      rw [hne] at hm'
      cases hm'.2
    · intro bound hb
      have hb' := List.mem_filter.mp (by simpa only [next] using hb)
      have hne : (bound.2 != token) = true := by
        cases hfirst : (bound.1.val != name.val) <;>
          cases hsecond : (bound.2 != token) <;> simp_all
      intro heq
      rw [heq] at hne
      have hneFalse : (token != token) = false := bne_self_eq_false token
      rw [hneFalse] at hne
      cases hne
    · rfl
    · rfl
  · intro hbad
    have hifFalse : (decide (token ∈ space.ausstehend) &&
        (List.range token.seiten).all
          (fun i => (space.abbildung (token.seite + i)).isNone)) = false := by
      rcases hbad with hnotmem | ⟨pg, hcpg, hisSome⟩
      · simp only [decide_eq_false hnotmem, Bool.false_and]
      · let i := pg - token.seite
        have hc1 := hcpg.1
        have hc2 := hcpg.2
        have hi_lt : i < token.seiten := by
          dsimp only [i]
          omega
        have hpgeq : token.seite + i = pg := by
          dsimp only [i]
          omega
        have hnone : (space.abbildung (token.seite + i)).isNone = false := by
          rw [hpgeq]
          cases hs : space.abbildung pg with
          | none =>
              rw [hs] at hisSome
              cases hisSome
          | some e => rfl
        cases hall' : (List.range token.seiten).all
            (fun i => (space.abbildung (token.seite + i)).isNone) with
        | false =>
            cases hmem' : decide (token ∈ space.ausstehend) <;>
              simp only [hmem', hall', Bool.false_and, Bool.and_false]
        | true =>
            exfalso
            have hit := List.all_eq_true.mp hall' i (List.mem_range.mpr hi_lt)
            rw [hnone] at hit
            cases hit
    simp only [MemInstruction.evaluate, frame, hfind', hspace,
      Option.bind_eq_bind, Option.bind_some, hnr, Bool.false_eq_true, ↓reduceIte, hifFalse]

private theorem flushIoMeaning : FlushIoSpaceMeaningAussage := by
  intro target s c name token space hfind hspace hnr
  exact flushIoRelease target s c name token space hfind hspace hnr

/-! A driver program that lends a receive ring to its device, takes the mapping
    back and only then hands the frames out again: create the DMA space, map the
    ring, clear the entries, bind the token and complete the invalidation. -/

private def tokName : Identifier :=
  keywordName 't' [] (by decide) (fun _ mem => (List.not_mem_nil mem).elim)

private def dsNameF : Identifier :=
  keywordName 'd' [] (by decide) (fun _ mem => (List.not_mem_nil mem).elim)

private def scopeF : MemScope :=
  { regionen := [], raeume := [], marken := [tokName], ioSpaceNames := [dsNameF] }

private def kF := Plattform.x86_64.katalog

private def unitF := exampleDiscovery true

private def envF := Katalog.Umgebung.referenz kF 1 (fun _ _ => AussenSicht.leer)

private def tablesF : Strecke := ⟨0, 4096⟩

private def framesF : Strecke := ⟨4096, 8192⟩

private def startF : AussenStart :=
  ⟨0, (fun i => if i = 0 then some 0 else none), [tablesF, framesF],
    (fun _ => none), envF.politik.sicht 0 []⟩

private def rightsF : List Speicherdienst := [.read, .write]

private def allocF := MemInstruction.newIoSpace 0

private def mapF := MemInstruction.mapIoSpace 0 0 1 rightsF

private def unmapF := MemInstruction.unmapIoSpace 0 0 1

private def bindF := MemInstruction.bindToken tokName

private def opF := MemInstruction.flushIoSpace tokName

private def prefixF : List MemInstruction := [allocF, mapF, unmapF, bindF]

private def codeF : List MemInstruction := [allocF, mapF, unmapF, bindF, opF]

private theorem prefixFEq : prefixF ++ [opF] = codeF := by rfl

private def eF := memProgram kF codeF (iommu := some unitF)

private def sF0 : MemState := (I.startzustand eF startF).2

private theorem hwfF : KatalogWohlgeformt kF :=
  Plattform.katalog_wohlgeformt .x86_64

private theorem hwF : Hardware kF envF :=
  Katalog.Umgebung.referenz_hardware _ _ _ hwfF (by omega)

private def tableRegionF : MemRegion := ⟨tablesF, [⟨0, 0⟩]⟩

private def frameRegionF : MemRegion := ⟨framesF, [⟨1, 0⟩]⟩

private theorem heldF0 :
    heldMemRegion kF.plattform.ziel sF0 entryContext 0 = some tableRegionF := by
  rfl

private theorem tablesF_seiten : tablesF.seiten kF.plattform.ziel := by
  change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat) ∧ 0 % 4096 = 0 ∧ 4096 % 4096 = 0
  constructor
  · omega
  constructor
  · omega
  constructor <;> rfl

private def spaceF0 : Adressraum := ⟨tablesF, [], 0, [], false⟩

private def frameF1 : MemFrame :=
  { sF0.lokal entryContext with result := some (.ioSpace 0), ioSpaces := [spaceF0] }

private theorem evalF0 :
    allocF.evaluate kF.plattform.ziel sF0 entryContext = some frameF1 :=
  allocateIoSpace_exact.mpr
    ⟨kF, tableRegionF, rfl, heldF0, rfl, iommuSelected, tablesF_seiten, rfl⟩

private def sF1 : MemState := allocF.interior frameF1 entryContext sF0

private theorem headF0 : eF.system.kopf sF0 entryContext = some allocF :=
  ioHeadAt rfl rfl rfl evalF0

private theorem heldF1 :
    heldMemRegion kF.plattform.ziel sF1 entryContext 1 = some frameRegionF := by
  rfl

private theorem rightsF_ne : rightsF ≠ [] := by
  intro h
  cases h

private theorem framesF_seiten : framesF.seiten kF.plattform.ziel := by
  change 4096 < 8192 ∧ 8192 ≤ 2 ^ (52 : Nat) ∧ 4096 % 4096 = 0 ∧ 8192 % 4096 = 0
  constructor
  · omega
  constructor
  · omega
  constructor <;> rfl

private theorem validF : validVirtualRange kF.plattform.ziel 0 1 := by
  have hv : kF.plattform.ziel.virtuell 0 := by
    left
    change 0 < 2 ^ (48 - 1 : Nat)
    exact Nat.pow_pos (by omega)
  simp only [validVirtualRange, show kF.plattform.ziel.seitengranule = 4096 by rfl,
    Nat.zero_mod, Nat.zero_lt_one, true_and, decide_true, List.range_one, List.all_cons,
    List.all_nil, Bool.true_and, zero_add, zero_mul, decide_eq_true hv]

private theorem emptyF0 :
    (List.range 1).all (fun i => (spaceF0.abbildung (0 + i)).isNone) = true := by
  simp only [List.range_one, List.all_cons, List.all_nil, Bool.true_and, zero_add,
    spaceF0, Adressraum.abbildung, List.find?_nil, Option.map_none, Option.isNone]

private theorem pendingF0 :
    spaceF0.ausstehend.all
      (fun token => (List.range 1).all (fun i => decide (¬ token.contains (0 + i)))) = true := by
  rfl

private theorem allowedF :
    (kF.plattform.ziel.ramMappingKind .normal && decide (.execute ∉ rightsF)) = true := by
  rfl

private def mappedF : Adressraum :=
  { spaceF0 with entries := [(0, ⟨1, rightsF, 0, .normal⟩)] }

private def frameF2 : MemFrame :=
  { (sF1.lokal entryContext) with result := some .mapped, ioSpaces := [mappedF] }

private theorem evalF1 :
    mapF.evaluate kF.plattform.ziel sF1 entryContext = some frameF2 := by
  simp only [mapF, MemInstruction.evaluate, MemFrame.installMapping, heldF1, rightsF_ne,
    framesF_seiten, validF, emptyF0, pendingF0, allowedF, true_and, Bind.bind, Option.bind,
    Option.bind_some, and_true, if_true, ↓reduceIte, List.range_one, List.map_cons,
    List.map_nil, List.nil_append, List.set_cons_zero]
  dsimp [frameF2, mappedF]
  rfl

private def sF2 : MemState := mapF.interior frameF2 entryContext sF1

private theorem headF1 : eF.system.kopf sF1 entryContext = some mapF :=
  ioHeadAt rfl rfl rfl evalF1

private theorem firstF : mappedF.abbildung 0 = some ⟨1, rightsF, 0, .normal⟩ := by
  rfl

private theorem framesFF :
    (List.range 1).all (fun i => ((mappedF.abbildung (0 + i)).map Seiteneintrag.frame) ==
      some ((⟨1, rightsF, 0, .normal⟩ : Seiteneintrag).frame + i)) = true := by
  simp only [List.range_one, List.all_cons, List.all_nil, Bool.true_and, zero_add,
    mappedF, Adressraum.abbildung, List.find?_cons, List.find?_nil, Option.map_none,
    beq_self_eq_true, if_true, Option.map_some]

private theorem pageF0 : pageRange 0 1 0 := ⟨by omega, by omega⟩

private def tokenF : Zuruecknahme := ⟨0, 0, 1, 1, 1, false⟩

private def clearedF : Adressraum := ⟨tablesF, [], 1, [tokenF], false⟩

private def frameF3 : MemFrame :=
  { (sF2.lokal entryContext) with result := some (.pending tokenF), ioSpaces := [clearedF] }

private theorem evalF2 :
    unmapF.evaluate kF.plattform.ziel sF2 entryContext = some frameF3 := by
  simp only [unmapF, MemInstruction.evaluate, firstF, validF, framesFF,
    Bind.bind, Option.bind, Option.bind_some, and_true, if_true, ↓reduceIte,
    List.range_one, List.filter_cons, pageF0, decide_true, Bool.not_true, if_false,
    List.filter_nil, List.set_cons_zero]
  dsimp [frameF3, clearedF, tokenF]
  rfl

private def sF3 : MemState := unmapF.interior frameF3 entryContext sF2

private theorem headF2 : eF.system.kopf sF2 entryContext = some unmapF :=
  ioHeadAt rfl rfl rfl evalF2

private def frameF4 : MemFrame :=
  { (sF3.lokal entryContext) with marken := [(tokName, tokenF)] }

private theorem evalBindF :
    bindF.evaluate kF.plattform.ziel sF3 entryContext = some frameF4 := by
  rfl

private def sF4 : MemState := bindF.interior frameF4 entryContext sF3

private theorem headF3 : eF.system.kopf sF3 entryContext = some bindF :=
  ioHeadAt rfl rfl rfl evalBindF

private theorem findF :
    ((sF4.lokal entryContext).marken.find? (fun p => p.1.val == tokName.val)) = some (tokName, tokenF) := by
  rfl

private theorem spaceF :
    (sF4.lokal entryContext).ioSpaces[tokenF.raum]? = some clearedF := by
  rfl

private theorem hnrF : tokenF.nurRechte = false := by
  rfl

private theorem hifF : (decide (tokenF ∈ clearedF.ausstehend) &&
    (List.range tokenF.seiten).all
      (fun i => (clearedF.abbildung (tokenF.seite + i)).isNone)) = true := by
  rfl

private def flushedF : Adressraum :=
  { clearedF with ausstehend := [] }

private def frameF5 : MemFrame :=
  { (sF4.lokal entryContext) with
    result := some (.frames (tokenF.frames kF.plattform.ziel.seitengranule))
    ioSpaces := [flushedF]
    marken := [] }

private theorem evalFlushF :
    opF.evaluate kF.plattform.ziel sF4 entryContext = some frameF5 := by
  rfl

private theorem headF4 : eF.system.kopf sF4 entryContext = some opF :=
  ioHeadAt rfl rfl rfl evalFlushF

private theorem runF1 : eF.system.IErreichbar sF0 sF1 :=
  System.IErreichbar.schritt entryContext () [plan] .start
    ⟨allocF, headF0, ⟨frameF1, evalF0, rfl, rfl⟩⟩

private theorem runF2 : eF.system.IErreichbar sF0 sF2 :=
  System.IErreichbar.schritt entryContext () [plan] runF1
    ⟨mapF, headF1, ⟨frameF2, evalF1, rfl, rfl⟩⟩

private theorem runF3 : eF.system.IErreichbar sF0 sF3 :=
  System.IErreichbar.schritt entryContext () [plan] runF2
    ⟨unmapF, headF2, ⟨frameF3, evalF2, rfl, rfl⟩⟩

private theorem runF : eF.system.IErreichbar sF0 sF4 :=
  System.IErreichbar.schritt entryContext () [plan] runF3
    ⟨bindF, headF3, ⟨frameF4, evalBindF, rfl, rfl⟩⟩

private theorem elabF :
    elaborateMemIn kF scopeF (MemTree.flushIoSpace tokName) = some opF := by
  rfl

private theorem zulF : eF.ZulStart envF startF := by
  apply MemUnit.referenceStartAdmitted hwF MemUnit.referenceImageValid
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

theorem flushIoSpace_joint : FlushIoSpaceJointAussage := by
  let tree : MemTree .flushIoSpace := .flushIoSpace tokName
  refine ⟨kF, unitF, scopeF, tree, opF, envF, startF, tree.print, prefixF, sF4, frameF5, ?_⟩
  refine ⟨?_, hwF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, 1, 0, rightsF, tokName, rfl, rfl⟩
  · exact zulF
  · simpa only [prefixFEq] using
      memProgramAkzeptiert kF codeF hwfF (iommu := some unitF)
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact List.nodup_singleton _
  · refine ⟨tree, (memDruckKern _ tree).2, ?_⟩
    exact ⟨opF, elabF, rfl⟩
  · exact (memDruckKern _ tree).2
  · exact elabF
  · simpa only [prefixFEq] using runF
  · simpa only [prefixFEq] using headF4
  · simpa only [prefixFEq] using evalFlushF
  · simpa only [prefixFEq] using
      ⟨opF, headF4, ⟨frameF5, evalFlushF, rfl, rfl⟩⟩
  · simpa only [prefixFEq] using
      ⟨opF, headF4, ⟨frameF5, evalFlushF, rfl, rfl⟩⟩

theorem flushIoSpace_aussage : FlushIoSpaceAussage :=
  ⟨memObligationsKern_alle .flushIoSpace, flushIoMeaning, flushIoSpace_joint⟩

end Gabbro.Core.Ast.LowLevel
