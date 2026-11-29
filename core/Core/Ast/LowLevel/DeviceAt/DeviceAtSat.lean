module

public import Core.Ast.LowLevel.DeviceAt.DeviceAtMeaning
public import Core.Ast.LowLevel.Mem.Proofs.Kern
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
public import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Sicherheit (Absturz NeueWirkungen)
open Gabbro.Core.Aussen
open Gabbro.Core.Annahme

private theorem devMemHeadSingle {target : ZielDaten} {op : MemInstruction} {s : MemState}
    {c : Kontext} :
    memHead target [op] s c = some op ↔
      s.status c = .laeuft ∧ c = entryContext ∧ (s.lokal c).pc = 0 ∧
        (op.evaluate target s c).isSome = true := memHead_singleton

private theorem devAkzeptiert (k : Katalog) (valid : KatalogWohlgeformt k)
    (op : MemInstruction) : Annahme.Akzeptiert (memUnit k op) := by
  refine ⟨⟨valid, fun i => ?_, memProgramAussenLokal k [op], memFlussLokal k op, ?_, ?_, ?_, List.nodup_nil⟩, ?_, ?_⟩
  · intro c s u w P hideal
    obtain ⟨frame, heval, hP, hu⟩ := hideal
    cases (List.cons.inj hP).1
    subst u
    rw [Annahme.Befugt]
    have hfuss : (i.schrittPlan s c).fuss = [] := rfl
    have hlesen : (i.schrittPlan s c).lesen = [] := rfl
    rw [hfuss, hlesen]
    constructor
    · intro x hx
      cases hx
    · intro l hl
      cases hl
  · exact schrankenLokal_leer rfl rfl rfl
  · exact Gabbro.Core.Annahme.abschnittWartefrei_ohne_blockade _ fun _ _ _ hb => hb
  · refine ⟨Gabbro.Core.Maschine.eineTabelle_akzeptiert, fun _ _ i _ => memProgramRegelIsolation _ [op] _ i⟩
  · intro ρ _
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  · refine ⟨fun _ _ _ _ _ need => False.elim need, fun _ _ _ h => ?_,
      fun _ _ _ _ _ _ hne => (hne rfl).elim⟩
    obtain ⟨_, ⟨c, mem⟩, blockiert⟩ := h
    obtain ⟨_, nein, _⟩ := blockiert c mem
    exact nein

private theorem devImageGueltig : image.gueltig Plattform.x86_64.ziel := MemUnit.referenceImageValid

private theorem devRegionsOk (extent : Strecke)
    (hbounds : extent.von < extent.bis ∧ extent.bis ≤ 2 ^ Plattform.x86_64.ziel.physicalBits)
    (hsep : extent.getrennt Plattform.x86_64.virtio.window) :
    ∀ r ∈ [extent], r.von < r.bis ∧ r.bis ≤ 2 ^ Plattform.x86_64.ziel.physicalBits ∧
      ∀ e d, Plattform.x86_64.geraet e = some d → d.bus = .mmio → r.getrennt d.window := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  intro e d hdev hmmio
  cases e with
  | uart =>
      change some Plattform.x86_64.uart = some d at hdev
      cases hdev
      change GeratBus.ioPorts = GeratBus.mmio at hmmio
      cases hmmio
  | virtio =>
      change some Plattform.x86_64.virtio = some d at hdev
      cases hdev
      exact hsep
  | bios | uefi | psci | sbi | hosted | cProcess =>
      change none = some d at hdev
      cases hdev

private def devRamName : Identifier := keywordName 'r' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def devSpaceName : Identifier := keywordName 's' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def devAddressName : Identifier := keywordName 'a' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def devLengthName : Identifier := keywordName 'n' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def devLayoutName : Identifier := keywordName 'l' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def devHandlerName : Identifier := keywordName 'h' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def devWitnessExtent : Strecke := ⟨0, 4096⟩
private def devWitnessA : Nat := 5000
private def devWitnessN : Nat := 512
private def devWitnessHandler : Nat := 7

private def devWitnessScope : MemScope :=
  { regionen := [devRamName, devSpaceName], raeume := [], marken := [],
    valueSlots := [devAddressName, devLengthName],
    ioHandlers := [(devHandlerName, devWitnessHandler)] }

private def devWitnessTree : MemTree .deviceAt :=
  .deviceAt devSpaceName devAddressName devLengthName devLayoutName devHandlerName

private def devAValueOp : MemInstruction := .setValue 0 devWitnessA
private def devNValueOp : MemInstruction := .setValue 1 devWitnessN
private def devWitnessOp : MemInstruction :=
  .deviceAt 1 0 1 devLayoutName devWitnessHandler

private theorem devSetValueSome (slot value : Nat) (s : MemState) :
    ((MemInstruction.setValue slot value).evaluate Plattform.x86_64.katalog.plattform.ziel s entryContext).isSome = true := by
  rfl

private def devSetValueFrame (slot value : Nat) (s : MemState) : MemFrame :=
  ((MemInstruction.setValue slot value).evaluate Plattform.x86_64.katalog.plattform.ziel s entryContext).get
    (devSetValueSome slot value s)

private theorem devSetValueEval (slot value : Nat) (s : MemState) :
    (MemInstruction.setValue slot value).evaluate Plattform.x86_64.katalog.plattform.ziel s entryContext =
      some (devSetValueFrame slot value s) :=
  Option.eq_some_iff_get_eq.mpr ⟨devSetValueSome slot value s, rfl⟩

private def devWitnessSicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer

private def devWitnessEnv (k : Katalog) : Katalog.Umgebung :=
  Katalog.Umgebung.referenz k 1 devWitnessSicht

private def devWitnessStart (k : Katalog) : AussenStart :=
  ⟨0, (fun i => if i = 0 then some 0 else none), [devWitnessExtent], (fun _ => none),
    (devWitnessEnv k).politik.sicht 0 []⟩

private theorem devWitnessElab : elaborateMem devWitnessScope devWitnessTree = some devWitnessOp := by
  change (do
    let slot ← devWitnessScope.slotRegion devSpaceName
    let a ← devWitnessScope.valueSlot devAddressName
    let n ← devWitnessScope.valueSlot devLengthName
    let handler ← devWitnessScope.ioHandler devHandlerName
    pure (MemInstruction.deviceAt slot a n devLayoutName handler)) = some devWitnessOp
  have hslot : devWitnessScope.slotRegion devSpaceName = some 1 := by
    change ([['r'], ['s']] : List (List Char)).idxOf? ['s'] = some 1
    rfl
  have ha : devWitnessScope.valueSlot devAddressName = some 0 := by
    change [devAddressName.val, devLengthName.val].idxOf? devAddressName.val = some 0
    simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
  have hn : devWitnessScope.valueSlot devLengthName = some 1 := by
    change [devAddressName.val, devLengthName.val].idxOf? devLengthName.val = some 1
    have hne : devAddressName.val ≠ devLengthName.val := by
      intro equality
      cases equality
    simp only [List.idxOf?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr hne, if_false, if_true,
      Bool.false_eq_true, Option.map_some, Nat.reduceAdd]
  have hh : devWitnessScope.ioHandler devHandlerName = some devWitnessHandler := by
    change ([(devHandlerName, devWitnessHandler)].find?
      (fun binding => binding.1.val == devHandlerName.val)).map Prod.snd = some devWitnessHandler
    simp only [List.find?_cons, beq_self_eq_true, if_true, Option.map_some]
  rw [hslot, ha, hn, hh]
  rfl

private theorem devWitnessElabIn (k : Katalog) :
    elaborateMemIn k devWitnessScope devWitnessTree = some devWitnessOp := by
  change elaborateMem devWitnessScope devWitnessTree = some devWitnessOp
  exact devWitnessElab

private theorem x86Granule : Plattform.x86_64.katalog.plattform.ziel.seitengranule = 4096 := by
  change 2 ^ (12 : Nat) = 4096
  rfl

private theorem devDeviceSlotsStart (k : Katalog) (code : List MemInstruction) :
    ((I.startzustand (memProgram k code) (devWitnessStart k)).2.lokal entryContext).deviceSlots =
      [1] := by
  simp only [I.startzustand, memProgram, Zustand.start, memBoot, devWitnessStart,
    devWitnessExtent, List.length_cons, List.length_nil, if_true, Nat.zero_add]

private theorem devHeldIndexStart (k : Katalog) (granule : k.plattform.ziel.seitengranule = 4096)
    (code : List MemInstruction) :
    heldDeviceSpaceIndex k.plattform.ziel
      (I.startzustand (memProgram k code) (devWitnessStart k)).2 entryContext 1 =
      some (0, ⟨⟨4096, 8192⟩, []⟩) := by
  simp only [heldDeviceSpaceIndex, I.startzustand, memProgram, memUnit, Zustand.start, memBoot,
    devWitnessStart, devWitnessExtent, List.idxOf?_cons, List.length_cons, List.length_nil,
    beq_self_eq_true, if_true, List.getElem?_cons_zero, MemFrame.unreserved, Adressraum.unreserved,
    List.all_nil, Bool.and_eq_true, true_and, Option.map_some, Option.getD_some,
    List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, granule,
    show max 0 4096 = 4096 from rfl]

private theorem devHeldSpace (k : Katalog) (granule : k.plattform.ziel.seitengranule = 4096) :
    heldDeviceSpace k.plattform.ziel
      (I.startzustand (memUnit k devWitnessOp) (devWitnessStart k)).2 entryContext 1 =
      some ⟨⟨4096, 8192⟩, []⟩ := by
  change Option.map Prod.snd (heldDeviceSpaceIndex k.plattform.ziel
    (I.startzustand (memProgram k [devWitnessOp]) (devWitnessStart k)).2 entryContext 1) =
    some ⟨⟨4096, 8192⟩, []⟩
  rw [devHeldIndexStart k granule [devWitnessOp]]
  rfl

def DeviceAtErfuellbarAussage : Prop := MemErfuellbarAussage .deviceAt

theorem deviceAtErfuellbar : DeviceAtErfuellbarAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let code : List MemInstruction := [devAValueOp, devNValueOp, devWitnessOp]
  let E := memProgram k code
  let s0 : MemState := (I.startzustand E (devWitnessStart k)).2
  let sA : MemState := (devSetValueFrame 0 devWitnessA s0).advance entryContext s0
  let s : MemState := (devSetValueFrame 1 devWitnessN sA).advance entryContext sA
  let space : MemRegion := ⟨⟨4096, 8192⟩, []⟩
  let next : MemFrame := s.lokal entryContext |>.deviceSpan 0 1 space devWitnessA devWitnessN
    devLayoutName
  have hbounds : devWitnessExtent.von < devWitnessExtent.bis ∧
      devWitnessExtent.bis ≤ 2 ^ k.plattform.ziel.physicalBits := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat)
    constructor <;> omega
  have hsep : devWitnessExtent.getrennt Plattform.x86_64.virtio.window := by
    unfold Strecke.getrennt
    change 4096 ≤ 0x10000000 ∨ 0x10000200 ≤ 0
    exact Or.inl (by omega)
  have hfound : heldDeviceSpaceIndex k.plattform.ziel s entryContext 1 = some (0, space) := by
    change heldDeviceSpaceIndex k.plattform.ziel s entryContext 1 =
      some (0, (⟨⟨4096, 8192⟩, []⟩ : MemRegion))
    rfl
  have hspace : heldDeviceSpace k.plattform.ziel s entryContext 1 = some space := by
    rw [heldDeviceSpace, hfound]
    rfl
  have hv0 : (s.lokal entryContext).values 0 = some devWitnessA := by rfl
  have hv1 : (s.lokal entryContext).values 1 = some devWitnessN := by rfl
  have hinside : 0 < devWitnessN ∧ space.extent.von ≤ devWitnessA ∧
      devWitnessA + devWitnessN ≤ space.extent.bis := by
    change 0 < 512 ∧ 4096 ≤ 5000 ∧ 5000 + 512 ≤ 8192
    omega
  have heval : devWitnessOp.evaluate k.plattform.ziel s entryContext = some next := by
    change evaluateDeviceAt k.plattform.ziel s entryContext 1 devWitnessA devWitnessN
      devLayoutName devWitnessHandler = some next
    simp only [evaluateDeviceAt, hfound, if_pos hinside]
    rfl
  have hs0status : s0.status entryContext = .laeuft := by rfl
  have hs0pc : (s0.lokal entryContext).pc = 0 := by rfl
  have headA : E.system.kopf s0 entryContext = some devAValueOp := by
    simp only [E, memProgram, memHead, MemInstruction.dispatch, hs0status, hs0pc, code,
      List.getElem?_cons_zero, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hs1status : sA.status entryContext = .laeuft := by
    simpa only [sA, MemFrame.advance] using hs0status
  have hs1pc : (sA.lokal entryContext).pc = 1 := by
    simp only [sA, MemFrame.advance, Function.update_self, hs0pc]
  have headN : E.system.kopf sA entryContext = some devNValueOp := by
    simp only [E, memProgram, memHead, MemInstruction.dispatch, Nat.reduceEqDiff, if_false,
      hs1status, hs1pc, code, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hs2status : s.status entryContext = .laeuft := by
    simpa only [s, MemFrame.advance] using hs1status
  have hs2pc : (s.lokal entryContext).pc = 2 := by
    simp only [s, MemFrame.advance, Function.update_self, hs1pc]
  have hevalSome : (MemInstruction.deviceAt 1 0 1 devLayoutName devWitnessHandler).evaluate
      k.plattform.ziel s entryContext = some next := by
    simpa only [devWitnessOp] using heval
  have headOp : E.system.kopf s entryContext = some devWitnessOp := by
    change memHead k.plattform.ziel code s entryContext = some devWitnessOp
    simp only [memHead, MemInstruction.dispatch, devWitnessOp, Nat.reduceEqDiff,
      hs2status, hs2pc, code, List.getElem?_cons_zero, List.getElem?_cons_succ,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hevalSome]
    rfl
  have hreachA : E.system.IErreichbar s0 sA :=
    System.IErreichbar.schritt entryContext () [devAValueOp.schrittPlan s0 entryContext] .start
      ⟨devAValueOp, headA, ⟨devSetValueFrame 0 devWitnessA s0,
        devSetValueEval 0 devWitnessA s0, rfl, rfl⟩⟩
  have hreach : E.system.IErreichbar s0 s :=
    System.IErreichbar.schritt entryContext () [devNValueOp.schrittPlan sA entryContext] hreachA
      ⟨devNValueOp, headN, ⟨devSetValueFrame 1 devWitnessN sA,
        devSetValueEval 1 devWitnessN sA, rfl, rfl⟩⟩
  refine ⟨k, devWitnessScope, devWitnessTree, devWitnessOp, devWitnessEnv k,
    devWitnessStart k, devWitnessTree.print, [devAValueOp, devNValueOp], s, next, ?_⟩
  dsimp only
  refine ⟨True.intro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Umgebung.referenz_hardware k 1 devWitnessSicht
      (by simpa [k] using Plattform.katalog_wohlgeformt .x86_64) (by omega)
  · change E.ZulStart (devWitnessEnv k) (devWitnessStart k)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [k, E, memProgram, Plattform.katalog] using devImageGueltig
    · change 0 < 1
      omega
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
        · change 0 < 1
          omega
      · cases hc
    · change List.Pairwise Strecke.getrennt [devWitnessExtent]
      exact List.Pairwise.cons (by intro a ha; cases ha) List.Pairwise.nil
    · change ∀ r ∈ [devWitnessExtent],
        r.von < r.bis ∧ r.bis ≤ 2 ^ k.plattform.ziel.physicalBits ∧
        ∀ e d, k.plattform.geraet e = some d → d.bus = .mmio → r.getrennt d.window
      simpa [k, Plattform.katalog] using devRegionsOk devWitnessExtent hbounds hsep
    · intro a byte hb
      change none = some byte at hb
      cases hb
  · change Annahme.Akzeptiert E
    exact memProgramAkzeptiert k code (by simpa [k] using Plattform.katalog_wohlgeformt .x86_64)
  · change [devRamName.val, devSpaceName.val].Nodup
    have hne : devRamName.val ≠ devSpaceName.val := by
      intro eq
      change ['r'] = ['s'] at eq
      injection eq with headEq
      have hv := congrArg Char.val headEq
      change (114 : UInt32) = 115 at hv
      have hvNat := congrArg UInt32.toNat hv
      change (114 : Nat) = 115 at hvNat
      omega
    exact List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using hne,
      List.nodup_singleton _⟩
  · change ([] : List (List Char)).Nodup
    exact List.nodup_nil
  · change ([] : List (List Char)).Nodup
    exact List.nodup_nil
  · refine ⟨devWitnessTree, ?_, ?_⟩
    · exact (memDruckKern .deviceAt devWitnessTree).2
    · exact ⟨devWitnessOp, devWitnessElabIn k, rfl⟩
  · exact (memDruckKern .deviceAt devWitnessTree).2
  · exact devWitnessElabIn k
  · change E.system.IErreichbar s0 s
    exact hreach
  · exact headOp
  · exact heval
  · change ∃ i, E.system.kopf s entryContext = some i ∧
      MemInstruction.step k.plattform.ziel i entryContext s () [plan] (next.advance entryContext s)
    exact ⟨devWitnessOp, headOp, ⟨next, heval, rfl, rfl⟩⟩
  · change ∃ i, E.system.kopf s entryContext = some i ∧
      MemInstruction.step k.plattform.ziel i entryContext s () [plan] (next.advance entryContext s)
    exact ⟨devWitnessOp, headOp, ⟨next, heval, rfl, rfl⟩⟩

def DeviceSpaceDisjointErfuellbarAussage : Prop :=
  ∃ (target : ZielDaten) (s : MemState) (c : Kontext) (slot : Nat) (region : MemRegion),
    heldDeviceSpace target s c slot = some region ∧ DeviceSpaceClean image.bytes target s c

private theorem heldDeviceSpace_of_frame (k : Katalog) (space : MemRegion) (frame : MemFrame)
    (hslots : frame.deviceSlots = [1]) (hregs : frame.deviceRegions = [space])
    (hsp : frame.spaces = []) (hio : frame.ioSpaces = []) (c : Kontext) (s : MemState)
    (hlocal : s.lokal c = frame) :
    heldDeviceSpace k.plattform.ziel s c 1 = some space := by
  rw [heldDeviceSpace, heldDeviceSpaceIndex, hlocal, hslots, hregs]
  simp only [MemFrame.unreserved, hsp, hio, Adressraum.unreserved, List.all_nil,
    Bool.and_eq_true, true_and, List.idxOf?_cons, beq_self_eq_true, if_true,
    List.getElem?_cons_zero, Option.map_some]

private theorem heldDeviceSpace_none_of_frame (k : Katalog) (frame : MemFrame)
    (hslots : frame.deviceSlots = [1]) (slot : Nat) (hidx : ([1] : List Nat).idxOf? slot = none)
    (c : Kontext) (s : MemState) (hlocal : s.lokal c = frame) :
    heldDeviceSpace k.plattform.ziel s c slot = none := by
  rw [heldDeviceSpace, heldDeviceSpaceIndex, hlocal, hslots, hidx]
  rfl

theorem deviceSpaceDisjointErfuellbar : DeviceSpaceDisjointErfuellbarAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let space : MemRegion := ⟨⟨4096, 8192⟩, []⟩
  let s0 : MemState := (I.startzustand (memProgram k [devWitnessOp]) (devWitnessStart k)).2
  let frame0 : MemFrame :=
    { (s0.lokal entryContext) with regions := [], deviceRegions := [space], deviceSlots := [1] }
  let frame : MemFrame := { frame0 with spaces := [], ioSpaces := [] }
  let s : MemState := { s0 with lokal := Function.update s0.lokal entryContext frame }
  have hsdef : s = { s0 with lokal := Function.update s0.lokal entryContext frame } := rfl
  have hlocal : s.lokal entryContext = frame := by rw [hsdef]; rfl
  have hslots : frame.deviceSlots = [1] := rfl
  have hregs : frame.deviceRegions = [space] := rfl
  have hsp : frame.spaces = [] := rfl
  have hio : frame.ioSpaces = [] := rfl
  refine ⟨k.plattform.ziel, s, entryContext, 1, space, ?_, ?_⟩
  · exact heldDeviceSpace_of_frame k space frame hslots hregs hsp hio entryContext s hlocal
  · intro slot region held
    by_cases hs : slot = 1
    · subst slot
      have hspace : region = space := by
        have hspaceHeld := heldDeviceSpace_of_frame k space frame hslots hregs hsp hio entryContext s hlocal
        exact (Option.some.inj (hspaceHeld.symm.trans held)).symm
      subst region
      constructor
      · intro other r hr otherSlot
        simp only [heldMemRegion, hsdef, frame, Function.update_self, List.getElem?_nil,
          Option.bind_none] at hr
        cases hr
      · intro a byte imageByte
        change (if a = 0 then some 0 else none) = some byte at imageByte
        split at imageByte
        · rename_i azero
          subst a
          intro inWindow
          change 4096 ≤ 0 ∧ 0 < 8192 at inWindow
          omega
        · cases imageByte
    · have hne : 1 ≠ slot := by intro equal; exact hs equal.symm
      have hnot : ¬ ((1 == slot) = true) := by
        intro eqTrue
        have eq : 1 = slot := by simpa using eqTrue
        exact hne eq
      have hidx : ([1] : List Nat).idxOf? slot = none := by
        simp only [List.idxOf?_cons, hnot, Bool.false_eq_true, if_false, Option.map_none,
          List.idxOf?_nil]
      have hnone := heldDeviceSpace_none_of_frame k frame hslots slot hidx entryContext s hlocal
      rw [hnone] at held
      cases held

def DeviceAtElseAussage : Prop :=
  ∃ (target : ZielDaten) (s : MemState) (c : Kontext) (slot aSlot nSlot handler : Nat)
    (layout : Identifier) (space : MemRegion) (a n : Nat),
    heldDeviceSpace target s c slot = some space ∧
    (s.lokal c).values aSlot = some a ∧ (s.lokal c).values nSlot = some n ∧
    ¬ (space.extent.von ≤ a ∧ a + n ≤ space.extent.bis) ∧
    ∃ next, (MemInstruction.deviceAt slot aSlot nSlot layout handler).evaluate target s c = some next ∧
      next.deviceRegions = (s.lokal c).deviceRegions ∧ next.result = some (.outside handler) ∧
      next.regionContinuation = some handler

theorem deviceAtElseErfuellbar : DeviceAtElseAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let aOp : MemInstruction := .setValue 0 200
  let nOp : MemInstruction := .setValue 1 100
  let code : List MemInstruction := [aOp, nOp, devWitnessOp]
  let E := memProgram k code
  let s0 : MemState := (I.startzustand E (devWitnessStart k)).2
  let sA : MemState := (devSetValueFrame 0 200 s0).advance entryContext s0
  let s : MemState := (devSetValueFrame 1 100 sA).advance entryContext sA
  let space : MemRegion := ⟨⟨4096, 8192⟩, []⟩
  have hfound : heldDeviceSpaceIndex k.plattform.ziel s entryContext 1 = some (0, space) := by
    change heldDeviceSpaceIndex k.plattform.ziel s entryContext 1 =
      some (0, (⟨⟨4096, 8192⟩, []⟩ : MemRegion))
    rfl
  have hspace : heldDeviceSpace k.plattform.ziel s entryContext 1 = some space := by
    rw [heldDeviceSpace, hfound]
    rfl
  have hv0 : (s.lokal entryContext).values 0 = some 200 := by rfl
  have hv1 : (s.lokal entryContext).values 1 = some 100 := by rfl
  have hout : ¬ (space.extent.von ≤ 200 ∧ 200 + 100 ≤ space.extent.bis) := by
    change ¬ (4096 ≤ 200 ∧ 300 ≤ 8192)
    omega
  refine ⟨k.plattform.ziel, s, entryContext, 1, 0, 1, devWitnessHandler, devLayoutName,
    space, 200, 100, hspace, hv0, hv1, hout, ?_⟩
  refine ⟨{ (s.lokal entryContext) with result := some (.outside devWitnessHandler) }, ?_,
    rfl, rfl, rfl⟩
  change MemInstruction.evaluate k.plattform.ziel
    (MemInstruction.deviceAt 1 0 1 devLayoutName devWitnessHandler) s entryContext = some _
  simp only [MemInstruction.evaluate, hv0, hv1]
  change evaluateDeviceAt k.plattform.ziel s entryContext 1 200 100 devLayoutName
    devWitnessHandler = some _
  simp only [evaluateDeviceAt, hfound, if_neg (by omega : ¬ (0 < 100 ∧
    space.extent.von ≤ 200 ∧ 200 + 100 ≤ space.extent.bis))]

/-- An unwritten value slot is a failed run-time check: it takes the else channel. -/
def DeviceAtMissingValueElseAussage : Prop :=
  ∃ (target : ZielDaten) (s : MemState) (c : Kontext) (slot aSlot nSlot handler : Nat)
    (layout : Identifier) (space : MemRegion),
    heldDeviceSpace target s c slot = some space ∧
    ((s.lokal c).values aSlot = none ∨ (s.lokal c).values nSlot = none) ∧
    ∃ next, (MemInstruction.deviceAt slot aSlot nSlot layout handler).evaluate target s c = some next ∧
      next.deviceRegions = (s.lokal c).deviceRegions ∧ next.result = some (.outside handler) ∧
      next.regionContinuation = some handler

theorem deviceAtMissingValueElseErfuellbar : DeviceAtMissingValueElseAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let s : MemState := (I.startzustand (memUnit k devWitnessOp) (devWitnessStart k)).2
  let space : MemRegion := ⟨⟨4096, 8192⟩, []⟩
  have hfound : heldDeviceSpaceIndex k.plattform.ziel s entryContext 1 = some (0, space) := by
    change heldDeviceSpaceIndex k.plattform.ziel
      (I.startzustand (memProgram k [devWitnessOp]) (devWitnessStart k)).2 entryContext 1 = _
    exact devHeldIndexStart k x86Granule [devWitnessOp]
  have hspace : heldDeviceSpace k.plattform.ziel s entryContext 1 = some space := by
    rw [heldDeviceSpace, hfound]
    rfl
  have hv0 : (s.lokal entryContext).values 0 = none := by rfl
  refine ⟨k.plattform.ziel, s, entryContext, 1, 0, 1, devWitnessHandler, devLayoutName,
    space, hspace, Or.inl hv0, ?_⟩
  refine ⟨{ (s.lokal entryContext) with result := some (.outside devWitnessHandler) }, ?_,
    rfl, rfl, rfl⟩
  change MemInstruction.evaluate k.plattform.ziel
    (MemInstruction.deviceAt 1 0 1 devLayoutName devWitnessHandler) s entryContext = some _
  simp only [MemInstruction.evaluate, hv0]

def DeviceAtAussage : Prop :=
  memObligationsKern .deviceAt ∧ DeviceAtMeaningAussage ∧ DeviceAtNoRamOverlapAussage ∧
    DeviceSpaceDisjointAussage ∧ DeviceSpaceDisjointErfuellbarAussage ∧
    DeviceAtErfuellbarAussage ∧ DeviceAtElseAussage ∧ DeviceAtMissingValueElseAussage

theorem deviceAt_aussage : DeviceAtAussage :=
  ⟨memObligationsKern_alle .deviceAt, deviceAt_meaning, deviceAt_no_ram_overlap,
    deviceSpace_disjoint_ram, deviceSpaceDisjointErfuellbar, deviceAtErfuellbar,
    deviceAtElseErfuellbar, deviceAtMissingValueElseErfuellbar⟩

end Gabbro.Core.Ast.LowLevel
