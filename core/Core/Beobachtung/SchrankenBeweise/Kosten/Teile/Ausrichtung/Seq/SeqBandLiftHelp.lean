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
  refine ⟨rfl, ?_⟩
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
  omega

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

/-- An upper bound on the first row may replace the declared top row. -/
theorem seqBand_top_erhoehe {c : List Befehl} {p : List (Option KostenRestOrt)}
    {top footer top' : KostenRestZeile} {owner : Option Identifier}
    (v : SeqBand c p top footer owner)
    (fest : top.fest ≤ top'.fest) (paesse : top'.paesse = top.paesse) :
    SeqBand c p top' footer owner := by
  obtain ⟨len, folge, ende, start⟩ := v
  refine ⟨len, folge, ende, ?_⟩
  intro nonempty
  obtain ⟨first, atFirst, bound, firstPaesse⟩ := start nonempty
  exact ⟨first, atFirst, bound.trans fest, firstPaesse.trans paesse.symm⟩

/-- When the last instruction is not sequential, the continuation row may be
    replaced arbitrarily: the end obligation never fires. -/
theorem seqBand_footer_setze {c : List Befehl} {p : List (Option KostenRestOrt)}
    {top footer footer' : KostenRestZeile} {owner : Option Identifier}
    (v : SeqBand c p top footer owner) (nonempty : c ≠ [])
    (lastNichtSeq : ∀ b, c[c.length - 1]? = some b → ¬ sequentialArt b) :
    SeqBand c p top footer' owner := by
  obtain ⟨len, folge, _, start⟩ := v
  refine ⟨len, folge, ?_, start⟩
  intro b counts last seq
  exact (lastNichtSeq b last seq).elim

private theorem nichtSeq_setzePasszahl (dst hops : Nat) :
    ¬ sequentialArt (.setzePasszahl dst hops) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_forAnfang (a b : Nat) (c : Ty .value) (d : Nat) (e f : Bool) :
    ¬ sequentialArt (.forAnfang a b c d e f) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_springeWenn (dst : Nat) (flag : Bool) (abstand : Nat) :
    ¬ sequentialArt (.springeWenn dst flag abstand) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_springe (abstand : Nat) : ¬ sequentialArt (.springe abstand) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_zurueckSprung (abstand : Nat) :
    ¬ sequentialArt (.zurueckSprung abstand) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_forNaechster (zurueck : Nat) (index : Ty .value) :
    ¬ sequentialArt (.forNaechster zurueck index) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_while (condition : Expr scope .bool) (body : Fragment)
    (handler : Identifier) : ¬ sequentialArt (whileInstruction condition body handler) := by
  simp only [whileInstruction, sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_for (body : Fragment) (handler : Option Identifier) :
    ¬ sequentialArt (forInstruction body handler) := by
  simp only [forInstruction, sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem nichtSeq_waehleVariante (source : Nat) (name : List Char)
    (labels : List Identifier) (cases : List (Option (Ty .value)))
    (branches : List (Nat × Bool)) :
    ¬ sequentialArt (.waehleVariante source name labels cases branches) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

end Gabbro.Core.Beobachtung
