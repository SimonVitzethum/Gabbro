/-
  File:      core/Core/Ast/Expression/XKind/Anschluss.lean
  Subject:   THE ACCEPTED PROGRAMS OF THE EXTENDED PREDICATES.

  For every one of the fifteen `surface.XKind.*` predicate forms there is
  an accepted program carrying the form: the fragment elaborates the
  empty unit (real code and memory plan, only the clause table replaced
  by the extended denotation) and the unit checker `pruefeEinheitX`
  accepts it. Surface declaration syntax for invariants is the open
  designer step MK-19/3 (another slice); until it lands, the clause
  table is exactly what that syntax will elaborate to. The refused
  counter-programs live in `Core/Ast/Expression/XKind/Gegenprogramme`.
-/
module

public import Core.Ast.Expression.XKind.Pruefer
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- The empty unit: no declarations, hence empty code up to the entry and
    exit instructions and the empty memory plan. -/
def leereEinheit : Ast.Unit := ⟨[], .done⟩

/-- The clause table carrying extended invariants under an environment. -/
def xKlauseln (e : XUmgebung) (qs : List XPraedikat) : Maschine.Quellklauseln Zustand :=
  ⟨[], [], qs.map fun q => (q.gilt · e)⟩

/-- The program carrying extended invariants: the elaboration of the empty
    unit with only the clause table replaced by the extended denotations. -/
def xFragment (e : XUmgebung) (qs : List XPraedikat) : Fragment :=
  { programm leereEinheit with klauseln := xKlauseln e qs }

/-- Inventory key `surface.XKind.all`. -/
def alleForm : XPraedikat :=
  XPraedikat.alle (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0)))

/-- Inventory key `surface.XKind.all`: an accepted program carrying the
    form. -/
theorem AlleAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(alleForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [alleForm] = true := by
  exact ⟨xFragment witnessUmgebung [alleForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.any`. -/
def existiertForm : XPraedikat :=
  XPraedikat.existiert (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0)))

/-- Inventory key `surface.XKind.any`: an accepted program carrying the
    form. -/
theorem ExistiertAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(existiertForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [existiertForm] = true := by
  exact ⟨xFragment witnessUmgebung [existiertForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.count`. -/
def zaehltForm : XPraedikat :=
  XPraedikat.zaehlt (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0)))
    (Ausdruck.konst 1)

/-- Inventory key `surface.XKind.count`: an accepted program carrying the
    form. -/
theorem ZaehltAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(zaehltForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [zaehltForm] = true := by
  exact ⟨xFragment witnessUmgebung [zaehltForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.mem`. -/
def enthaeltForm : XPraedikat :=
  XPraedikat.enthaelt (Ausdruck.konst 0) (.plaetze "T") (.region 0 0)

/-- Inventory key `surface.XKind.mem`: an accepted program carrying the
    form. -/
theorem EnthaeltAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(enthaeltForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [enthaeltForm] = true := by
  exact ⟨xFragment witnessUmgebung [enthaeltForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.reach`. -/
def erreichtForm : XPraedikat :=
  XPraedikat.erreicht (Ausdruck.konst 5) (Ausdruck.konst 5) "f" 0

/-- Inventory key `surface.XKind.reach`: an accepted program carrying the
    form. -/
theorem ErreichtAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(erreichtForm.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [erreichtForm] = true := by
  exact ⟨xFragment XUmgebung.leer [erreichtForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.imp`. -/
def folgtForm : XPraedikat :=
  XPraedikat.folgt
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))

/-- Inventory key `surface.XKind.imp`: an accepted program carrying the
    form. -/
theorem FolgtAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(folgtForm.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [folgtForm] = true := by
  exact ⟨xFragment XUmgebung.leer [folgtForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.call`: the environment answering the call. -/
def ruftUmgebung : XUmgebung :=
  { XUmgebung.leer with ruf := fun
    | "p", [1] => true
    | _, _ => false }

/-- Inventory key `surface.XKind.call`. -/
def ruftForm : XPraedikat :=
  XPraedikat.ruft "p" [Ausdruck.konst 1]

/-- Inventory key `surface.XKind.call`: an accepted program carrying the
    form. -/
theorem RuftAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(ruftForm.gilt · ruftUmgebung)] ∧
      pruefeEinheitX p ruftUmgebung [ruftForm] = true := by
  exact ⟨xFragment ruftUmgebung [ruftForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.label`. -/
def markiertForm : XPraedikat :=
  XPraedikat.markiert "x"
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))

/-- Inventory key `surface.XKind.label`: an accepted program carrying the
    form. -/
theorem MarkiertAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(markiertForm.gilt · XUmgebung.leer)] ∧
      pruefeEinheitX p XUmgebung.leer [markiertForm] = true := by
  exact ⟨xFragment XUmgebung.leer [markiertForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.dyn`: the environment producing the value. -/
def erzeugtUmgebung : XUmgebung :=
  { XUmgebung.leer with erzeugt := fun
    | "s", 2 => true
    | _, _ => false }

/-- Inventory key `surface.XKind.dyn`. -/
def erzeugtForm : XPraedikat :=
  XPraedikat.erzeugt "s" (Ausdruck.konst 2)

/-- Inventory key `surface.XKind.dyn`: an accepted program carrying the
    form. -/
theorem ErzeugtAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(erzeugtForm.gilt · erzeugtUmgebung)] ∧
      pruefeEinheitX p erzeugtUmgebung [erzeugtForm] = true := by
  exact ⟨xFragment erzeugtUmgebung [erzeugtForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.instantiate`: the environment answering
    the instantiation. -/
def setztEinUmgebung : XUmgebung :=
  { XUmgebung.leer with einsatz := fun
    | "c", ["u8"], [3] => true
    | _, _, _ => false }

/-- Inventory key `surface.XKind.instantiate`. -/
def setztEinForm : XPraedikat :=
  XPraedikat.setztEin "c" ["u8"] [Ausdruck.konst 3]

/-- Inventory key `surface.XKind.instantiate`: an accepted program carrying
    the form. -/
theorem SetztEinAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(setztEinForm.gilt · setztEinUmgebung)] ∧
      pruefeEinheitX p setztEinUmgebung [setztEinForm] = true := by
  exact ⟨xFragment setztEinUmgebung [setztEinForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldAdd`. -/
def faltetAddForm : XPraedikat :=
  XPraedikat.faltetAdd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 2)

/-- Inventory key `surface.XKind.foldAdd`: an accepted program carrying the
    form. -/
theorem FaltetAddAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetAddForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetAddForm] = true := by
  exact ⟨xFragment witnessUmgebung [faltetAddForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldMin`. -/
def faltetMinForm : XPraedikat :=
  XPraedikat.faltetMin (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 2)

/-- Inventory key `surface.XKind.foldMin`: an accepted program carrying the
    form. -/
theorem FaltetMinAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetMinForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetMinForm] = true := by
  exact ⟨xFragment witnessUmgebung [faltetMinForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldMax`. -/
def faltetMaxForm : XPraedikat :=
  XPraedikat.faltetMax (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 2)

/-- Inventory key `surface.XKind.foldMax`: an accepted program carrying the
    form. -/
theorem FaltetMaxAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetMaxForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetMaxForm] = true := by
  exact ⟨xFragment witnessUmgebung [faltetMaxForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldAnd`. -/
def faltetUndForm : XPraedikat :=
  XPraedikat.faltetUnd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))

/-- Inventory key `surface.XKind.foldAnd`: an accepted program carrying the
    form. -/
theorem FaltetUndAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetUndForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetUndForm] = true := by
  exact ⟨xFragment witnessUmgebung [faltetUndForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

/-- Inventory key `surface.XKind.foldOr`. -/
def faltetOderForm : XPraedikat :=
  XPraedikat.faltetOder (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))

/-- Inventory key `surface.XKind.foldOr`: an accepted program carrying the
    form. -/
theorem FaltetOderAngenommenAussage :
    ∃ p : Fragment,
      (∃ baum : Ast.Unit, p.code = (programm baum).code ∧
        p.speicher = (programm baum).speicher) ∧
      p.klauseln.invariant = [(faltetOderForm.gilt · witnessUmgebung)] ∧
      pruefeEinheitX p witnessUmgebung [faltetOderForm] = true := by
  exact ⟨xFragment witnessUmgebung [faltetOderForm], ⟨leereEinheit, rfl, rfl⟩,
    rfl, rfl⟩

end Gabbro.Core.Ast.Semantik
