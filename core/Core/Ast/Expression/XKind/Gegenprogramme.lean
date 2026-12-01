/-
  File:      core/Core/Ast/Expression/XKind/Gegenprogramme.lean
  Subject:   THE REFUSED COUNTER-PROGRAMS OF THE EXTENDED PREDICATES.

  For every one of the fifteen `surface.XKind.*` predicate forms there
  is a refused counter-program: the same elaborated shape as in
  `Core/Ast/Expression/XKind/Anschluss` (real code and memory plan of
  the empty unit, only the clause table replaced), carrying the form
  with a falsified claim, which the unit checker `pruefeEinheitX`
  refuses. Together with the accepted programs each form satisfies the
  touchstone: one program making it true that is accepted, one breaking
  it that is refused.
-/
module

public import Core.Ast.Expression.XKind.Anschluss

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- Inventory key `surface.XKind.all`: the universal claim is false. -/
def alleGegen : XPraedikat :=
  XPraedikat.alle (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.all`: a refused counter-program. -/
theorem AlleAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(alleGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [alleGegen] = false := by
  exact ⟨xFragment witnessUmgebung [alleGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.any`: no domain element satisfies the
    claim. -/
def existiertGegen : XPraedikat :=
  XPraedikat.existiert (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.any`: a refused counter-program. -/
theorem ExistiertAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(existiertGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [existiertGegen] = false := by
  exact ⟨xFragment witnessUmgebung [existiertGegen],
    ⟨leereEinheit, rfl, rfl⟩, rfl, rfl⟩

/-- Inventory key `surface.XKind.count`: the written count is wrong. -/
def zaehltGegen : XPraedikat :=
  XPraedikat.zaehlt (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0)))
    (Ausdruck.konst 5)

/-- Inventory key `surface.XKind.count`: a refused counter-program. -/
theorem ZaehltAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(zaehltGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [zaehltGegen] = false := by
  exact ⟨xFragment witnessUmgebung [zaehltGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.mem`: the element is not in the domain. -/
def enthaeltGegen : XPraedikat :=
  XPraedikat.enthaelt (Ausdruck.konst 7) (.plaetze "T") (.region 0 0)

/-- Inventory key `surface.XKind.mem`: a refused counter-program. -/
theorem EnthaeltAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(enthaeltGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [enthaeltGegen] = false := by
  exact ⟨xFragment witnessUmgebung [enthaeltGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.reach`: distinct endpoints without a link. -/
def erreichtGegen : XPraedikat :=
  XPraedikat.erreicht (Ausdruck.konst 5) (Ausdruck.konst 6) "f" 0

/-- Inventory key `surface.XKind.reach`: a refused counter-program. -/
theorem ErreichtAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(erreichtGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [erreichtGegen] = false := by
  exact ⟨xFragment XUmgebung.leer [erreichtGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.imp`: a true premise with a false
    conclusion. -/
def folgtGegen : XPraedikat :=
  XPraedikat.folgt
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.imp`: a refused counter-program. -/
theorem FolgtAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(folgtGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [folgtGegen] = false := by
  exact ⟨xFragment XUmgebung.leer [folgtGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.call`: the environment answers `false`. -/
def ruftGegen : XPraedikat :=
  XPraedikat.ruft "p" [Ausdruck.konst 1]

/-- Inventory key `surface.XKind.call`: a refused counter-program. -/
theorem RuftAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(ruftGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [ruftGegen] = false := by
  exact ⟨xFragment XUmgebung.leer [ruftGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.label`: the labelled claim is false. -/
def markiertGegen : XPraedikat :=
  XPraedikat.markiert "x"
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.label`: a refused counter-program. -/
theorem MarkiertAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(markiertGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [markiertGegen] = false := by
  exact ⟨xFragment XUmgebung.leer [markiertGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.dyn`: the environment produces nothing. -/
def erzeugtGegen : XPraedikat :=
  XPraedikat.erzeugt "s" (Ausdruck.konst 2)

/-- Inventory key `surface.XKind.dyn`: a refused counter-program. -/
theorem ErzeugtAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(erzeugtGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [erzeugtGegen] = false := by
  exact ⟨xFragment XUmgebung.leer [erzeugtGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.instantiate`: the environment answers
    `false`. -/
def setztEinGegen : XPraedikat :=
  XPraedikat.setztEin "c" ["u8"] [Ausdruck.konst 3]

/-- Inventory key `surface.XKind.instantiate`: a refused counter-program. -/
theorem SetztEinAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(setztEinGegen.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [setztEinGegen] = false := by
  exact ⟨xFragment XUmgebung.leer [setztEinGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldAdd`: the written sum is wrong. -/
def faltetAddGegen : XPraedikat :=
  XPraedikat.faltetAdd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 9)

/-- Inventory key `surface.XKind.foldAdd`: a refused counter-program. -/
theorem FaltetAddAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetAddGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetAddGegen] = false := by
  exact ⟨xFragment witnessUmgebung [faltetAddGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldMin`: the written minimum is wrong. -/
def faltetMinGegen : XPraedikat :=
  XPraedikat.faltetMin (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 9)

/-- Inventory key `surface.XKind.foldMin`: a refused counter-program. -/
theorem FaltetMinAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetMinGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetMinGegen] = false := by
  exact ⟨xFragment witnessUmgebung [faltetMinGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldMax`: the written maximum is wrong. -/
def faltetMaxGegen : XPraedikat :=
  XPraedikat.faltetMax (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 9)

/-- Inventory key `surface.XKind.foldMax`: a refused counter-program. -/
theorem FaltetMaxAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetMaxGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetMaxGegen] = false := by
  exact ⟨xFragment witnessUmgebung [faltetMaxGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldAnd`: one selected element breaks the
    value claim. -/
def faltetUndGegen : XPraedikat :=
  XPraedikat.faltetUnd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.foldAnd`: a refused counter-program. -/
theorem FaltetUndAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetUndGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetUndGegen] = false := by
  exact ⟨xFragment witnessUmgebung [faltetUndGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldOr`: no selected element meets the
    value claim. -/
def faltetOderGegen : XPraedikat :=
  XPraedikat.faltetOder (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))

/-- Inventory key `surface.XKind.foldOr`: a refused counter-program. -/
theorem FaltetOderAbgelehntAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetOderGegen.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetOderGegen] = false := by
  exact ⟨xFragment witnessUmgebung [faltetOderGegen], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

end Gabbro.Core.Ast.Semantik
