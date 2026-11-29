module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandNamedRelease
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Einzelschritte
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SchleifenZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenBau

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A release between two consecutive rows of one uniform owner. -/
theorem seqSprung_same (owner : Option Identifier) (row : KostenRestZeile) (n : Nat)
    (counts : Nat → Option Nat) :
    SeqSprung ⟨owner, row.zahle (n + 1)⟩ ⟨owner, row.zahle n⟩ counts := by
  refine ⟨rfl, ?_⟩
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
  omega

theorem seqSprung_eins (owner : Option Identifier) (row : KostenRestZeile)
    (counts : Nat → Option Nat) :
    SeqSprung ⟨owner, row.zahle 1⟩ ⟨owner, row⟩ counts := by
  simpa only [Nat.zero_add] using seqSprung_same owner row 0 counts

/-- A sequential band with a uniform owner from a straight-line reservation. -/
theorem seqBandNamed_vor (tail : KostenRestZeile) (code : List Befehl)
    (owner : Option Identifier) {n : Nat} (length : code.length = n) :
    SeqBandNamed code ((tail.vor n).map (fun r => some ⟨owner, r⟩)) := by
  exact (seqBand_of_versorgung (zeilenversorgung_vor tail code length)).named

theorem seqBandNamed_einzel (b : Befehl) (row : KostenRestZeile)
    (owner : Option Identifier) :
    SeqBandNamed [b] [some ⟨owner, row⟩] := by
  refine ⟨rfl, ?_⟩
  intro i c counts hi
  simp only [List.length_singleton] at hi
  omega

/-- Compose uniform bands across a non-sequential last instruction. -/
theorem seqBand_append_nichtSeq {c1 c2 : List Befehl}
    {p1 p2 : List (Option KostenRestOrt)}
    {top1 footer1 top2 footer2 : KostenRestZeile} {owner : Option Identifier}
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (v1 : SeqBand c1 p1 top1 footer1 owner) (v2 : SeqBand c2 p2 top2 footer2 owner)
    (lastNichtSeq : ∀ b, c1[c1.length - 1]? = some b → ¬ sequentialArt b) :
    SeqBand (c1 ++ c2) (p1 ++ p2) top1 footer2 owner := by
  apply seqBand_append_naht nonempty1 nonempty2 v1 v2
  intro b counts last seq
  exact (lastNichtSeq b last seq).elim

private theorem nichtSeq_setzePasszahl (dst hops : Nat) :
    ¬ sequentialArt (.setzePasszahl dst hops) := by decide

private theorem nichtSeq_forAnfang (a b c d : Nat) (e f : Bool) :
    ¬ sequentialArt (.forAnfang a b c d e f) := by decide

private theorem nichtSeq_springeWenn (dst : Nat) (flag : Bool) :
    ¬ sequentialArt (.springeWenn dst flag) := by decide

private theorem nichtSeq_springe (dst : Nat) : ¬ sequentialArt (.springe dst) := by decide

private theorem nichtSeq_zurueckSprung (jump : Nat) :
    ¬ sequentialArt (.zurueckSprung jump) := by decide

private theorem nichtSeq_forNaechster (jump index : Nat) :
    ¬ sequentialArt (.forNaechster jump index) := by decide

private theorem nichtSeq_while (condition : Expr scope .bool) (body : Fragment)
    (handler : Identifier) : ¬ sequentialArt (whileInstruction condition body handler) := by
  simp only [whileInstruction]
  decide

private theorem nichtSeq_for (body : Fragment) (handler : Option Identifier) :
    ¬ sequentialArt (forInstruction body handler) := by
  simp only [forInstruction]
  decide

private theorem nichtSeq_waehleVariante (a : Nat) (b : Identifier) (c d : List Nat)
    (e : List (List Nat)) : ¬ sequentialArt (.waehleVariante a b c d e) := by decide

end Gabbro.Core.Beobachtung
