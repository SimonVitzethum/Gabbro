module

public import Core.Beobachtung.Fluss.Beschriftung.Beweise.FreigabeProjektion
public import Core.Ast.Semantik.Runtime.Atom.Quelljournal

@[expose] public section

namespace Gabbro.Core.Beobachtung

/-- A completed append from the instruction at the current position has the
    same site and projection as its table entry. -/
def QuellFreigabePunktAussage : Prop :=
  ∀ (Instruktion : Type) (lese : Instruktion → Option (Nat × ReleaseDekl))
    (code : List Instruktion) (befehl : Instruktion) pc vor wert nach,
    code[pc]? = some befehl →
    quellFreigabeAusfuehren lese befehl pc vor wert = some nach →
    ∃ (r : ReleaseDekl) (g : Freigabe Int) (sichtbar : Int),
      r.stelle = pc ∧ r.ziel = ∅ ∧ r.pruefe = true ∧
      quellFreigabeTabellenwert lese code pc = some g ∧ r.gilt g ∧
      nach = vor ++ [.freigabe pc r.quelle wert] ∧ r.projektion.auswerten wert = some sichtbar

theorem quellFreigabePunkt : QuellFreigabePunktAussage := by
  intro Instruktion lese code befehl pc vor wert nach head append
  cases decoded : lese befehl with
  | none =>
    simp only [quellFreigabeAusfuehren, decoded, Option.bind_none, reduceCtorEq] at append
  | some decodedPair =>
    obtain ⟨kanal, vorlage⟩ := decodedPair
    by_cases checked : vorlage.pruefe = true ∧ vorlage.ziel = ∅
    · let r : ReleaseDekl := { vorlage with stelle := pc }
      have row : quellFreigabeDeklaration pc (kanal, vorlage) = some (kanal, r) := by
        simp only [quellFreigabeDeklaration, if_pos checked, r]
      have recorded : r.anhaengen vor wert = some nach := by
        simpa only [quellFreigabeAusfuehren, decoded, Option.bind_some, row] using append
      obtain ⟨valid, gilt, journal, sichtbar, eval, _⟩ :=
        quellFreigabeProjektionsAussage_beweis.2 r kanal wert vor nach recorded
      refine ⟨r, r.freigabe kanal, sichtbar, rfl, checked.2, valid, ?_, gilt, journal, eval⟩
      simp only [quellFreigabeTabellenwert, head, decoded, Option.bind_some, row, Option.map_some]
    · have row : quellFreigabeDeklaration pc (kanal, vorlage) = none := by
        simp only [quellFreigabeDeklaration, if_neg checked]
      simp only [quellFreigabeAusfuehren, decoded, Option.bind_some, row,
        Option.bind_none, reduceCtorEq] at append

theorem quellFreigabePunkt_erfuellbar :
    ∃ (r : ReleaseDekl) (pc : Nat) (wert sichtbar : Int),
      r.stelle ≠ pc ∧ oeffentlich r.quelle = false ∧ r.projektion.auswerten wert = some sichtbar ∧
      ([none, some (2, r)] : List (Option (Nat × ReleaseDekl)))[pc]? = some (some (2, r)) ∧
      quellFreigabeTabellenwert id [none, some (2, r)] pc = some (r.freigabe 2) ∧
      quellFreigabeAusfuehren id (some (2, r)) pc [.wert 0 41] wert =
        some [.wert 0 41, .freigabe pc r.quelle wert] := by
  let r : ReleaseDekl := ⟨0, Pegel.geheim.zuEtikett, ∅,
    ⟨Ast.Semantik.mainName, Ast.Semantik.mainName_direct.1, (0, 1), (0, 0), .lit 0⟩⟩
  exact ⟨r, 1, 1, 0, Nat.zero_ne_one, pegel_secret_verborgen, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Beobachtung
