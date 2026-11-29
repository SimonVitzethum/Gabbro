module

import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

public import Core.Ast.LowLevel.Mem.Registry
public import Core.Ast.LowLevel.Mem.Proofs.Kern
import Core.Ast.LowLevel.Mem.Proofs.NewSpace

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Sicherheit (Absturz NeueWirkungen)
open Gabbro.Core.Aussen
open Gabbro.Core.Annahme

private theorem regMemImplTransfer {target : ZielDaten} {op : MemInstruction} {c : Kontext}
    {s : MemState} {w : PUnit} {plans : List Plan} {u : MemState}
    (h : MemInstruction.step target op c s w plans u) :
    ∃ frame, op.evaluate target s c = some frame ∧ plans = [op.schrittPlan s c] ∧ u = op.interior frame c s := h

private theorem regMemHeadSingle {target : ZielDaten} {op : MemInstruction} {s : MemState}
    {c : Kontext} :
    memHead target [op] s c = some op ↔
      s.status c = .laeuft ∧ c = entryContext ∧ (s.lokal c).pc = 0 ∧
        (op.evaluate target s c).isSome = true := memHead_singleton

private theorem regImageGueltigX86 : image.gueltig Plattform.x86_64.ziel := by
  refine ⟨List.Mem.head _, ?_, ?_⟩
  · intro a byte present
    change (if a = 0 then some 0 else none) = some byte at present
    split at present
    · rename_i atZero
      subst a
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · cases present
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨0, rfl⟩

private theorem regX86RegionsOk (extent : Strecke)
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

private def regWitnessName : Identifier :=
  keywordName 'r' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def regAddressName : Identifier :=
  keywordName 'a' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def regLengthName : Identifier :=
  keywordName 'n' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
private def regOutsideName : Identifier :=
  keywordName 'h' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)

private def regWitnessExtent : Strecke := ⟨0, 4096⟩
private def regWitnessA : Nat := 1024
private def regWitnessN : Nat := 512
private def regWitnessHandler : Nat := 7

private def regWitnessScope : MemScope :=
  { regionen := [regWitnessName], raeume := [], marken := [],
    valueSlots := [regAddressName, regLengthName],
    ioHandlers := [(regOutsideName, regWitnessHandler)] }

private def regWitnessTree : MemTree .regionAt :=
  .regionAt regWitnessName regAddressName regLengthName regOutsideName

private def regAValueOp : MemInstruction := .setValue 0 regWitnessA
private def regNValueOp : MemInstruction := .setValue 1 regWitnessN
private def regWitnessOp : MemInstruction := .selectRegion 0 0 1 regWitnessHandler

private theorem regSetValueSome (slot value : Nat) (s : MemState) :
    ((MemInstruction.setValue slot value).evaluate Plattform.x86_64.katalog.plattform.ziel s entryContext).isSome = true := by
  rfl

private def regSetValueFrame (slot value : Nat) (s : MemState) : MemFrame :=
  ((MemInstruction.setValue slot value).evaluate Plattform.x86_64.katalog.plattform.ziel s entryContext).get
    (regSetValueSome slot value s)

private theorem regSetValueEval (slot value : Nat) (s : MemState) :
    (MemInstruction.setValue slot value).evaluate Plattform.x86_64.katalog.plattform.ziel s entryContext =
      some (regSetValueFrame slot value s) :=
  Option.eq_some_iff_get_eq.mpr ⟨regSetValueSome slot value s, rfl⟩

private def regWitnessSicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer

private def regWitnessEnv (k : Katalog) : Katalog.Umgebung :=
  Katalog.Umgebung.referenz k 1 regWitnessSicht

private def regWitnessStart (k : Katalog) : AussenStart :=
  ⟨0, (fun i => if i = 0 then some 0 else none), [regWitnessExtent], (fun _ => none),
    (regWitnessEnv k).politik.sicht 0 []⟩

private theorem regWitnessElab : elaborateMem regWitnessScope regWitnessTree = some regWitnessOp := by
  change (do
    let slot ← regWitnessScope.slotRegion regWitnessName
    let a ← regWitnessScope.valueSlot regAddressName
    let n ← regWitnessScope.valueSlot regLengthName
    let handler ← regWitnessScope.ioHandler regOutsideName
    pure (MemInstruction.selectRegion slot a n handler)) = some regWitnessOp
  have hslot : regWitnessScope.slotRegion regWitnessName = some 0 := by
    change [regWitnessName.val].idxOf? regWitnessName.val = some 0
    simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
  have ha : regWitnessScope.valueSlot regAddressName = some 0 := by
    change [regAddressName.val, regLengthName.val].idxOf? regAddressName.val = some 0
    simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
  have hn : regWitnessScope.valueSlot regLengthName = some 1 := by
    change [regAddressName.val, regLengthName.val].idxOf? regLengthName.val = some 1
    have hne : regAddressName.val ≠ regLengthName.val := by
      intro equality
      cases equality
    simp only [List.idxOf?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr hne, if_false, if_true,
      Bool.false_eq_true, Option.map_some, Nat.reduceAdd]
  have hh : regWitnessScope.ioHandler regOutsideName = some regWitnessHandler := by
    change ([(regOutsideName, regWitnessHandler)].find?
      (fun binding => binding.1.val == regOutsideName.val)).map Prod.snd = some regWitnessHandler
    simp only [List.find?_cons, beq_self_eq_true, if_true, Option.map_some]
  rw [hslot, ha, hn, hh]
  rfl

private theorem regZulStart (code : List MemInstruction) :
    (memProgram Plattform.x86_64.katalog code).ZulStart
      (regWitnessEnv Plattform.x86_64.katalog) (regWitnessStart Plattform.x86_64.katalog) := by
  let k : Katalog := Plattform.x86_64.katalog
  let E := memProgram k code
  change E.ZulStart (regWitnessEnv k) (regWitnessStart k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa [k, E, memProgram, Plattform.katalog] using regImageGueltigX86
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
  · change List.Pairwise Strecke.getrennt [regWitnessExtent]
    exact List.Pairwise.cons (by intro a ha; cases ha) List.Pairwise.nil
  · change ∀ r ∈ [regWitnessExtent],
      r.von < r.bis ∧ r.bis ≤ 2 ^ Plattform.x86_64.ziel.physicalBits ∧
      ∀ e d, k.plattform.geraet e = some d → d.bus = .mmio → r.getrennt d.window
    simpa [k, E, memProgram, Plattform.katalog] using regX86RegionsOk regWitnessExtent
      (by change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat); constructor <;> omega)
      (by unfold Strecke.getrennt; change 4096 ≤ 0x10000000 ∨ 0x10000200 ≤ 0; exact Or.inl (by omega))
  · intro a byte hb
    change none = some byte at hb
    cases hb

theorem regionAtErfuellbar : RegionAtErfuellbarAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let code : List MemInstruction := [regAValueOp, regNValueOp, regWitnessOp]
  let E := memProgram k code
  let s0 : MemState := (I.startzustand E (regWitnessStart k)).2
  let sA : MemState := (regSetValueFrame 0 regWitnessA s0).advance entryContext s0
  let s : MemState := (regSetValueFrame 1 regWitnessN sA).advance entryContext sA
  let region : MemRegion := ⟨regWitnessExtent, [⟨0, 0⟩]⟩
  let next : MemFrame := (s.lokal entryContext).selectSpan 0 region regWitnessA regWitnessN
  have hhr : heldMemRegion k.plattform.ziel s entryContext 0 = some region := by
    rfl
  have hv0 : (s.lokal entryContext).values 0 = some regWitnessA := by
    rfl
  have hv1 : (s.lokal entryContext).values 1 = some regWitnessN := by
    rfl
  have hinside : regWitnessExtent.von ≤ regWitnessA ∧
      regWitnessA + regWitnessN ≤ regWitnessExtent.bis := by
    change 0 ≤ 1024 ∧ 1024 + 512 ≤ 4096
    omega
  have heval : regWitnessOp.evaluate k.plattform.ziel s entryContext = some next := by
    change (MemInstruction.selectRegion 0 0 1 regWitnessHandler).evaluate
      k.plattform.ziel s entryContext = some next
    simp only [MemInstruction.evaluate, hhr, hv0, hv1]
    rw [if_pos hinside]
  have hs0status : s0.status entryContext = .laeuft := by rfl
  have hs0pc : (s0.lokal entryContext).pc = 0 := by rfl
  have headA : E.system.kopf s0 entryContext = some regAValueOp := by
    simp only [E, memProgram, memHead, MemInstruction.dispatch, hs0status, hs0pc, code,
      List.getElem?_cons_zero, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hs1status : sA.status entryContext = .laeuft := by
    simpa only [sA, MemFrame.advance] using hs0status
  have hs1pc : (sA.lokal entryContext).pc = 1 := by
    simp only [sA, MemFrame.advance, Function.update_self, hs0pc]
  have headN : E.system.kopf sA entryContext = some regNValueOp := by
    simp only [E, memProgram, memHead, MemInstruction.dispatch, Nat.reduceEqDiff, if_false,
      hs1status, hs1pc, code, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hs2status : s.status entryContext = .laeuft := by
    simpa only [s, MemFrame.advance] using hs1status
  have hs2pc : (s.lokal entryContext).pc = 2 := by
    simp only [s, MemFrame.advance, Function.update_self, hs1pc]
  have headOp : E.system.kopf s entryContext = some regWitnessOp := by
    simp only [E, memProgram, memHead, MemInstruction.dispatch, Nat.reduceEqDiff, if_false,
      hs2status, hs2pc, code, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hreachA : E.system.IErreichbar s0 sA :=
    System.IErreichbar.schritt entryContext () [regAValueOp.schrittPlan s0 entryContext] .start
      ⟨regAValueOp, headA, ⟨regSetValueFrame 0 regWitnessA s0,
        regSetValueEval 0 regWitnessA s0, rfl, rfl⟩⟩
  have hreach : E.system.IErreichbar s0 s :=
    System.IErreichbar.schritt entryContext () [regNValueOp.schrittPlan sA entryContext] hreachA
      ⟨regNValueOp, headN, ⟨regSetValueFrame 1 regWitnessN sA,
        regSetValueEval 1 regWitnessN sA, rfl, rfl⟩⟩
  refine ⟨k, regWitnessScope, regWitnessTree, regWitnessOp, regWitnessEnv k,
    regWitnessStart k, regWitnessTree.print, [regAValueOp, regNValueOp], s, next, ?_⟩
  dsimp only
  refine ⟨True.intro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Umgebung.referenz_hardware k 1 regWitnessSicht
      (by simpa [k] using Plattform.katalog_wohlgeformt .x86_64) (by omega)
  · change E.ZulStart (regWitnessEnv k) (regWitnessStart k)
    exact regZulStart code
  · change Annahme.Akzeptiert E
    exact memProgramAkzeptiert k code (by simpa [k] using Plattform.katalog_wohlgeformt .x86_64)
  · change [regWitnessName.val].Nodup
    exact List.nodup_singleton _
  · change ([] : List (List Char)).Nodup
    exact List.nodup_nil
  · change ([] : List (List Char)).Nodup
    exact List.nodup_nil
  · refine ⟨regWitnessTree, ?_, ?_⟩
    · exact (memDruckKern .regionAt regWitnessTree).2
    · exact ⟨regWitnessOp, regWitnessElab, rfl⟩
  · exact (memDruckKern .regionAt regWitnessTree).2
  · exact regWitnessElab
  · change E.system.IErreichbar s0 s
    exact hreach
  · exact headOp
  · exact heval
  · change ∃ i, E.system.kopf s entryContext = some i ∧
      MemInstruction.step k.plattform.ziel i entryContext s () [plan] (next.advance entryContext s)
    exact ⟨regWitnessOp, headOp, ⟨next, heval, rfl, rfl⟩⟩
  · change ∃ i, E.system.kopf s entryContext = some i ∧
      MemInstruction.step k.plattform.ziel i entryContext s () [plan] (next.advance entryContext s)
    exact ⟨regWitnessOp, headOp, ⟨next, heval, rfl, rfl⟩⟩

theorem regionAtElseErfuellbar : RegionAtElseAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let target := k.plattform.ziel
  let sBase : MemState := (I.startzustand (memUnit k regWitnessOp) (regWitnessStart k)).2
  let sA : MemState := (regSetValueFrame 0 4000 sBase).advance entryContext sBase
  let s : MemState := (regSetValueFrame 1 200 sA).advance entryContext sA
  let region : MemRegion := ⟨regWitnessExtent, [⟨0, 0⟩]⟩
  have hhr : heldMemRegion target s entryContext 0 = some region := by
    rfl
  have hvA : (s.lokal entryContext).values 0 = some 4000 := by rfl
  have hvN : (s.lokal entryContext).values 1 = some 200 := by rfl
  have hout : ¬ (region.extent.von ≤ 4000 ∧ 4000 + 200 ≤ region.extent.bis) := by
    change ¬ (0 ≤ 4000 ∧ 4000 + 200 ≤ 4096)
    omega
  refine ⟨target, s, entryContext, 0, 0, 1, regWitnessHandler, region, 4000, 200,
    hhr, hvA, hvN, hout, ?_⟩
  refine ⟨{ (s.lokal entryContext) with result := some (.outside regWitnessHandler) }, ?_, rfl, rfl, rfl⟩
  simp only [MemInstruction.evaluate, hhr, hvA, hvN, if_neg hout]

theorem regionAtMissingValueElseErfuellbar : RegionAtMissingValueElseAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let s : MemState := (I.startzustand (memUnit k regWitnessOp) (regWitnessStart k)).2
  let region : MemRegion := ⟨regWitnessExtent, [⟨0, 0⟩]⟩
  have hhr : heldMemRegion k.plattform.ziel s entryContext 0 = some region := by
    rfl
  have hv0 : (s.lokal entryContext).values 0 = none := by rfl
  have hv1 : (s.lokal entryContext).values 1 = none := by rfl
  refine ⟨k.plattform.ziel, s, entryContext, 0, 0, 1, regWitnessHandler, region, hhr, Or.inl hv0, ?_⟩
  refine ⟨{ (s.lokal entryContext) with result := some (.outside regWitnessHandler) }, ?_, rfl, rfl, rfl⟩
  simp only [MemInstruction.evaluate, hhr, hv0, hv1]

theorem regionAt_aussage : RegionAtAussage :=
  ⟨memObligationsKern_alle .regionAt, regionAt_meaning, setValue_meaning,
    regionAtErfuellbar, regionAtElseErfuellbar, regionAtMissingValueElseErfuellbar⟩

end Gabbro.Core.Ast.LowLevel
