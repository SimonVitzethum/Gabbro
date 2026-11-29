module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftBand

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem stmtRestProfil_seqNamed (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Stmt result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle tree = some cost) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows) :
    SeqBandNamed (stmt tree).code (rows.map (fun r => some ⟨owner, r⟩)) :=
  (stmtRestProfil_seqBand oracle gut owner tree pc tail cost hcost profile).named

theorem blockRestProfil_seqNamed (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Block result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBlock oracle tree = some cost) {rows : KostenRestProfil}
    (profile : blockRestProfil oracle pc tail tree = some rows) :
    SeqBandNamed (block tree).code (rows.map (fun r => some ⟨owner, r⟩)) :=
  (blockRestProfil_seqBand oracle gut owner tree pc tail cost hcost profile).named

theorem bracedRestProfil_seqNamed (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : BracedBlock result before)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBracedBlock oracle tree = some cost) {rows : KostenRestProfil}
    (profile : bracedRestProfil oracle pc tail tree = some rows) :
    SeqBandNamed (bracedBlock tree).code (rows.map (fun r => some ⟨owner, r⟩)) :=
  (bracedRestProfil_seqBand oracle gut owner tree pc tail cost hcost profile).named

theorem armsRestProfil_seqNamed (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat)
    (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeArme oracle tree = some cost) {rows : KostenRestProfil}
    (profile : armsRestProfil oracle pc tail tree = some rows) :
    SeqBandNamed (variantArms tree).body.code (rows.map (fun r => some ⟨owner, r⟩)) :=
  (armsRestProfil_seqBand oracle gut owner tree pc tail cost hcost profile).named

end Gabbro.Core.Beobachtung
