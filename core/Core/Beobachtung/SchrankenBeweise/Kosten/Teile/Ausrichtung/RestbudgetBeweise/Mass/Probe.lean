module

public meta import Core.Ast.Semantik.Elaborierung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassLage

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private def tag : Befehl → Nat
  | .literal .. => 1
  | .binaer .. => 2
  | .binden .. => 3
  | .wahrheitswert .. => 4
  | .lesen .. => 5
  | .negativ .. => 6
  | .negieren .. => 7
  | .verneinen .. => 8
  | .teilen .. => 9
  | .vergleichen .. => 10
  | .springeWenn .. => 11
  | .zuweisen .. => 12
  | .zurueck .. => 13
  | .springe .. => 14
  | .blockEnde .. => 15
  | .rufe .. => 16
  | .rueckVoid => 17
  | .pruefeMass .. => 18
  | .definiere .. => 19
  | .waehleVariante .. => 20
  | .bindeTupel .. => 21
  | .starte .. => 23
  | .ende => 24
  | _ => 0

private def probeUnit : Ast.Unit := by
  let gName : Identifier := keywordName 'g' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let call : DirectCall [] := ⟨gName, directName_of_singleton (c := 'g') rfl, [⟨.bool, .trueLit⟩]⟩
  let args : Surface.AsyncFunctionArgs [] := ⟨⟨mainName, mainName_direct, [], none,
    (fun _ h => (List.not_mem_nil h).elim), none,
    (.braces (.step (.directCall call) .done)), List.nodup_nil,
    (fun h => Bool.noConfusion h), none⟩, rfl⟩
  let target : Decl [] [] := .function gName (directName_of_singleton (c := 'g') rfl) [⟨mainName, .bool, trivial, mainName_direct.1⟩]
    (some .bool) (by intro t h; cases List.mem_singleton.mp h; trivial) none
    (.braces (.step (.ret rfl .trueLit trivial) .done))
    (List.nodup_singleton _) (fun _ => rfl) none
  exact ⟨[], UnitBody.step (Decl.asyncFunction args) (UnitBody.step target UnitBody.done)⟩

#eval! (programm probeUnit).code.length
#eval! (programm probeUnit).code.map tag
#eval! (programm probeUnit).code.filterMap (fun b => match b with | .definiere n _ _ _ skip _ _ _ => some (n.val.length, skip) | _ => none)
#eval! (programm probeUnit).code.filterMap (fun b => match b with | .rufe n _ bind => some (n.val.length, bind.isSome) | _ => none)
#eval! (programm probeUnit).code.filterMap (fun b => match b with | .definiere n ps _ _ _ _ _ _ => some (n.val.length, ps.length, ps.all (fun t => t == Ty.ownedRegion)) | _ => none)

private def probeStart : Rahmen :=
  let code := (programm probeUnit).code
  let f0 := (code[0]?.getD Befehl.ende).auswerten (Rahmen.start [])
  let f1 := (code[13]?.getD Befehl.ende).auswerten f0
  (Befehl.starte mainName).auswerten f1

#eval! (probeStart.stopp.isSome, probeStart.funktion.map (fun n => n.val.length), probeStart.fortsetzungen.length, probeStart.pc)

end Gabbro.Core.Beobachtung
