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

private theorem regMemRegelLokal (k : Katalog) (op : MemInstruction) :
    Annahme.RegelLokal (memUnit k op) op := by
  change ∀ (c : Kontext) (s u : MemState) (w : PUnit) (P : Plan),
    MemInstruction.step k.plattform.ziel op c s w [P] u →
      Annahme.Befugt (memUnit k op) s c P
  intro c s u w P hideal
  obtain ⟨frame, heval, hP, hu⟩ := regMemImplTransfer hideal
  cases (List.cons.inj hP).1
  subst u
  rw [Annahme.Befugt]
  have hfuss : (op.schrittPlan s c).fuss = [] := rfl
  have hlesen : (op.schrittPlan s c).lesen = [] := rfl
  rw [hfuss, hlesen]
  constructor
  · intro x hx
    cases hx
  · intro l hl
    cases hl

private theorem regMemAkzeptiert (k : Katalog) (valid : KatalogWohlgeformt k)
    (op : MemInstruction) : Annahme.Akzeptiert (memUnit k op) := by
  refine ⟨⟨valid, fun i => regMemRegelLokal k i, memProgramAussenLokal k [op], memFlussLokal k op, ?_, ?_, ?_, List.nodup_nil⟩, ?_, ?_⟩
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
    werte := [(regAddressName, regWitnessA), (regLengthName, regWitnessN)],
    ioHandlers := [(regOutsideName, regWitnessHandler)] }

private def regWitnessTree : MemTree .regionAt :=
  .regionAt regWitnessName regAddressName regLengthName regOutsideName

private def regWitnessOp : MemInstruction :=
  .selectRegion 0 regWitnessA regWitnessN regWitnessHandler

private def regWitnessSicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer

private def regWitnessEnv (k : Katalog) : Katalog.Umgebung :=
  Katalog.Umgebung.referenz k 1 regWitnessSicht

private def regWitnessStart (k : Katalog) : AussenStart :=
  ⟨0, (fun i => if i = 0 then some 0 else none), [regWitnessExtent], (fun _ => none),
    (regWitnessEnv k).politik.sicht 0 []⟩

private theorem regWitnessElab : elaborateMem regWitnessScope regWitnessTree = some regWitnessOp := by
  change (do
    let slot ← regWitnessScope.slotRegion regWitnessName
    let a ← regWitnessScope.slotWert regAddressName
    let n ← regWitnessScope.slotWert regLengthName
    let handler ← regWitnessScope.ioHandler regOutsideName
    pure (MemInstruction.selectRegion slot a n handler)) = some regWitnessOp
  have hslot : regWitnessScope.slotRegion regWitnessName = some 0 := by
    change [regWitnessName.val].idxOf? regWitnessName.val = some 0
    simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
  have ha : regWitnessScope.slotWert regAddressName = some regWitnessA := by
    change ([(regAddressName, regWitnessA), (regLengthName, regWitnessN)].find?
      (fun binding => binding.1.val == regAddressName.val)).map Prod.snd = some regWitnessA
    simp only [List.find?_cons, beq_self_eq_true, if_true, Option.map_some]
  have hn : regWitnessScope.slotWert regLengthName = some regWitnessN := by
    change ([(regAddressName, regWitnessA), (regLengthName, regWitnessN)].find?
      (fun binding => binding.1.val == regLengthName.val)).map Prod.snd = some regWitnessN
    have hne : regAddressName.val ≠ regLengthName.val := by
      intro equality
      cases equality
    simp only [List.find?_cons, beq_self_eq_true, beq_eq_false_iff_ne.mpr hne, if_false, if_true,
      Option.map_some]
  have hh : regWitnessScope.ioHandler regOutsideName = some regWitnessHandler := by
    change ([(regOutsideName, regWitnessHandler)].find?
      (fun binding => binding.1.val == regOutsideName.val)).map Prod.snd = some regWitnessHandler
    simp only [List.find?_cons, beq_self_eq_true, if_true, Option.map_some]
  rw [hslot, ha, hn, hh]
  rfl

theorem regionAtErfuellbar : RegionAtErfuellbarAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let E := memUnit k regWitnessOp
  let s : MemState := (I.startzustand E (regWitnessStart k)).2
  let region : MemRegion := ⟨regWitnessExtent, [⟨0, 0⟩]⟩
  let next : MemFrame := (s.lokal entryContext).selectSpan 0 region regWitnessA regWitnessN
  have hbounds : regWitnessExtent.von < regWitnessExtent.bis ∧
      regWitnessExtent.bis ≤ 2 ^ k.plattform.ziel.physicalBits := by
    change 0 < 4096 ∧ 4096 ≤ 2 ^ (52 : Nat)
    constructor <;> omega
  have hsep : regWitnessExtent.getrennt Plattform.x86_64.virtio.window := by
    unfold Strecke.getrennt
    change 4096 ≤ 0x10000000 ∨ 0x10000200 ≤ 0
    exact Or.inl (by omega)
  have hhr : heldMemRegion k.plattform.ziel s entryContext 0 = some region := by
    rfl
  have hinside : regWitnessExtent.von ≤ regWitnessA ∧
      regWitnessA + regWitnessN ≤ regWitnessExtent.bis := by
    change 0 ≤ 1024 ∧ 1024 + 512 ≤ 4096
    omega
  have heval : regWitnessOp.evaluate k.plattform.ziel s entryContext = some next := by
    change (MemInstruction.selectRegion 0 regWitnessA regWitnessN regWitnessHandler).evaluate
      k.plattform.ziel s entryContext = some next
    simp only [MemInstruction.evaluate]
    rw [hhr]
    change (if regWitnessExtent.von ≤ regWitnessA ∧
        regWitnessA + regWitnessN ≤ regWitnessExtent.bis then
      some ((s.lokal entryContext).selectSpan 0 region regWitnessA regWitnessN)
      else some { (s.lokal entryContext) with result := some (.outside regWitnessHandler) }) = some next
    rw [if_pos hinside]
  have hhead : memHead k.plattform.ziel [regWitnessOp] s entryContext = some regWitnessOp :=
    regMemHeadSingle.mpr ⟨by
      change s.status entryContext = .laeuft
      rfl, rfl, by
      change (s.lokal entryContext).pc = 0
      rfl, by
      rw [heval]
      rfl⟩
  refine ⟨k, regWitnessScope, regWitnessTree, regWitnessOp, regWitnessEnv k,
    regWitnessStart k, regWitnessTree.print, [], s, next, ?_⟩
  dsimp only
  refine ⟨True.intro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Umgebung.referenz_hardware k 1 regWitnessSicht
      (by simpa [k] using Plattform.katalog_wohlgeformt .x86_64) (by omega)
  · change Katalog.ZulStart k (regWitnessEnv k) image (regWitnessStart k)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [k, Plattform.katalog] using regImageGueltigX86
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
      simpa [k, Plattform.katalog] using regX86RegionsOk regWitnessExtent hbounds hsep
    · intro a byte hb
      change none = some byte at hb
      cases hb
  · change Annahme.Akzeptiert (memUnit k regWitnessOp)
    exact regMemAkzeptiert k (by simpa [k] using Plattform.katalog_wohlgeformt .x86_64) regWitnessOp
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
  · change E.system.IErreichbar (I.startzustand E (regWitnessStart k)).2 s
    exact System.IErreichbar.start
  · exact hhead
  · exact heval
  · change ∃ i, memHead k.plattform.ziel [regWitnessOp] s entryContext = some i ∧
      MemInstruction.step k.plattform.ziel i entryContext s () [plan] (next.advance entryContext s)
    exact ⟨regWitnessOp, hhead, ⟨next, heval, rfl, rfl⟩⟩
  · change ∃ i, memHead k.plattform.ziel [regWitnessOp] s entryContext = some i ∧
      MemInstruction.step k.plattform.ziel i entryContext s () [plan] (next.advance entryContext s)
    exact ⟨regWitnessOp, hhead, ⟨next, heval, rfl, rfl⟩⟩

theorem regionAtElseErfuellbar : RegionAtElseAussage := by
  let k : Katalog := Plattform.x86_64.katalog
  let E := memUnit k (.selectRegion 0 4000 200 regWitnessHandler)
  let s : MemState := (I.startzustand E (regWitnessStart k)).2
  let region : MemRegion := ⟨regWitnessExtent, [⟨0, 0⟩]⟩
  have hhr : heldMemRegion k.plattform.ziel s entryContext 0 = some region := by
    rfl
  have hout : ¬ (region.extent.von ≤ 4000 ∧ 4000 + 200 ≤ region.extent.bis) := by
    change ¬ (0 ≤ 4000 ∧ 4000 + 200 ≤ 4096)
    omega
  refine ⟨k.plattform.ziel, s, entryContext, 0, 4000, 200, regWitnessHandler, region,
    hhr, hout, ?_⟩
  refine ⟨{ (s.lokal entryContext) with result := some (.outside regWitnessHandler) }, ?_, ?_, ?_, ?_⟩
  · change (MemInstruction.selectRegion 0 4000 200 regWitnessHandler).evaluate
      k.plattform.ziel s entryContext = _
    simp only [MemInstruction.evaluate, hhr, if_neg hout]
  · rfl
  · rfl
  · rfl

theorem regionAt_aussage : RegionAtAussage :=
  ⟨memObligationsKern_alle .regionAt, regionAt_meaning, regionAtErfuellbar,
    regionAtElseErfuellbar⟩

end Gabbro.Core.Ast.LowLevel
