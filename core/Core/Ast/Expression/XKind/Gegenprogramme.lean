/-
  File:      core/Core/Ast/Expression/XKind/Gegenprogramme.lean
  Subject:   THE REFUSED COUNTER-PROGRAMS OF THE EXTENDED PREDICATES.

  For every one of the fifteen `surface.XKind.*` predicate forms there
  is a refused counter-program: the same elaborated shape as in
  `Core/Ast/Expression/XKind/Anschluss` (real code and memory plan of
  the empty unit, only the clause table replaced), carrying the form
  with a falsified claim, which the unit checker `pruefeEinheitX`
  refuses. Each is the `…CompleteNichtTrivial` witness of
  `XInvariantCompleteAussage` in `Core/Ast/Expression/XKind/Laeufe`:
  refused, with a violated predicate at a constructed cut or a command
  writing an observed cell. Together with the accepted programs each
  form satisfies the touchstone: one program making it true that is
  accepted, one breaking it that is refused.
-/
module

public import Core.Ast.Expression.XKind.Anschluss
public import Core.Ast.Expression.XKind.LaeufeVollstaendig

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- Inventory key `surface.XKind.all`: the universal claim is false. -/
def alleGegen : XPraedikat :=
  XPraedikat.alle (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.all`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem AlleCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(alleGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [alleGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [alleGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [alleGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [alleGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.any`: no domain element satisfies the
    claim. -/
def existiertGegen : XPraedikat :=
  XPraedikat.existiert (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.any`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem ExistiertCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(existiertGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [existiertGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [existiertGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [existiertGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [existiertGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.count`: the written count is wrong. -/
def zaehltGegen : XPraedikat :=
  XPraedikat.zaehlt (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0)))
    (Ausdruck.konst 5)

/-- Inventory key `surface.XKind.count`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem ZaehltCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(zaehltGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [zaehltGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [zaehltGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [zaehltGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [zaehltGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.mem`: the element is not in the domain. -/
def enthaeltGegen : XPraedikat :=
  XPraedikat.enthaelt (Ausdruck.konst 7) (.plaetze "T") (.region 0 0)

/-- Inventory key `surface.XKind.mem`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem EnthaeltCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(enthaeltGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [enthaeltGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [enthaeltGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [enthaeltGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [enthaeltGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.reach`: distinct endpoints without a link. -/
def erreichtGegen : XPraedikat :=
  XPraedikat.erreicht (Ausdruck.konst 5) (Ausdruck.konst 6) "f" 0

/-- Inventory key `surface.XKind.reach`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem ErreichtCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(erreichtGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [erreichtGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [erreichtGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) XUmgebung.leer)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [erreichtGegen], ∃ z ∈ q.beobachtet XUmgebung.leer,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment XUmgebung.leer [erreichtGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.imp`: a true premise with a false
    conclusion. -/
def folgtGegen : XPraedikat :=
  XPraedikat.folgt
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.imp`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem FolgtCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(folgtGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [folgtGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [folgtGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) XUmgebung.leer)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [folgtGegen], ∃ z ∈ q.beobachtet XUmgebung.leer,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment XUmgebung.leer [folgtGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.call`: the environment answers `false`. -/
def ruftGegen : XPraedikat :=
  XPraedikat.ruft "p" [Ausdruck.konst 1]

/-- Inventory key `surface.XKind.call`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem RuftCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(ruftGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [ruftGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [ruftGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) XUmgebung.leer)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [ruftGegen], ∃ z ∈ q.beobachtet XUmgebung.leer,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment XUmgebung.leer [ruftGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.label`: the labelled claim is false. -/
def markiertGegen : XPraedikat :=
  XPraedikat.markiert "x"
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.label`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem MarkiertCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(markiertGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [markiertGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [markiertGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) XUmgebung.leer)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [markiertGegen], ∃ z ∈ q.beobachtet XUmgebung.leer,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment XUmgebung.leer [markiertGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.dyn`: the environment produces nothing. -/
def erzeugtGegen : XPraedikat :=
  XPraedikat.erzeugt "s" (Ausdruck.konst 2)

/-- Inventory key `surface.XKind.dyn`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem ErzeugtCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(erzeugtGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [erzeugtGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [erzeugtGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) XUmgebung.leer)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [erzeugtGegen], ∃ z ∈ q.beobachtet XUmgebung.leer,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment XUmgebung.leer [erzeugtGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.instantiate`: the environment answers
    `false`. -/
def setztEinGegen : XPraedikat :=
  XPraedikat.setztEin "c" ["u8"] [Ausdruck.konst 3]

/-- Inventory key `surface.XKind.instantiate`: the refused program is the
    completeness witness — refused, with a violated predicate at a
    constructed cut. -/
theorem SetztEinCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(setztEinGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [setztEinGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [setztEinGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) XUmgebung.leer)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [setztEinGegen], ∃ z ∈ q.beobachtet XUmgebung.leer,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment XUmgebung.leer [setztEinGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.foldAdd`: the written sum is wrong. -/
def faltetAddGegen : XPraedikat :=
  XPraedikat.faltetAdd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 9)

/-- Inventory key `surface.XKind.foldAdd`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem FaltetAddCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetAddGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetAddGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [faltetAddGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [faltetAddGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [faltetAddGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.foldMin`: the written minimum is wrong. -/
def faltetMinGegen : XPraedikat :=
  XPraedikat.faltetMin (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 9)

/-- Inventory key `surface.XKind.foldMin`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem FaltetMinCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetMinGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetMinGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [faltetMinGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [faltetMinGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [faltetMinGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.foldMax`: the written maximum is wrong. -/
def faltetMaxGegen : XPraedikat :=
  XPraedikat.faltetMax (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 9)

/-- Inventory key `surface.XKind.foldMax`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem FaltetMaxCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetMaxGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetMaxGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [faltetMaxGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [faltetMaxGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [faltetMaxGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.foldAnd`: one selected element breaks the
    value claim. -/
def faltetUndGegen : XPraedikat :=
  XPraedikat.faltetUnd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.foldAnd`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem FaltetUndCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetUndGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetUndGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [faltetUndGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [faltetUndGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [faltetUndGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

/-- Inventory key `surface.XKind.foldOr`: no selected element meets the
    value claim. -/
def faltetOderGegen : XPraedikat :=
  XPraedikat.faltetOder (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.foldOr`: the refused program is the completeness
    witness — refused, with a violated predicate at a constructed cut. -/
theorem FaltetOderCompleteNichtTrivialAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetOderGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetOderGegen] = false ∧
      ∀ P : Katalog.Plattform,
        (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
          ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ [faltetOderGegen],
            ¬ q.gilt (ρ.zeit.zustand t.val) witnessUmgebung)
        ∨ (∃ b ∈ p.code, ∃ q ∈ [faltetOderGegen], ∃ z ∈ q.beobachtet witnessUmgebung,
            b.schreibtMoeglich z = true) := by
  exact ⟨xFragment witnessUmgebung [faltetOderGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl, fun P => xInvariantComplete _ _ _ P rfl⟩

end Gabbro.Core.Ast.Semantik
