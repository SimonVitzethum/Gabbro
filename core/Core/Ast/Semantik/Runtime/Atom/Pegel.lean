module

public import Core.Maschine.Messdaten
public import Core.Ast.Semantik.Runtime.Atom.Sicht
public import Core.Ast.Semantik.Arithmetik
public import Core.Ast.Tree.Release
public import Mathlib.Data.Finset.Lattice.Basic

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik

/-- Surface level attribute (D-4): `offen` is the `public` spelling, `geheim`
    the `secret` spelling, `abteil s` a free compartment set. Elaboration maps
    every level to an `Etikett`; only this mapping reaches the flow rule. -/
inductive Pegel where
  | offen
  | geheim
  | abteil (mitglieder : Finset Nat)
  deriving DecidableEq

/-- Elaboration of the type attribute into a compartment label.
    `offen` (`public`) is the empty label, `geheim` (`secret`) is the
    singleton `{0}`, a compartment denotes itself. -/
def Pegel.zuEtikett : Pegel → Etikett
  | .offen => ∅
  | .geheim => {0}
  | .abteil s => s

theorem pegel_public_oeffentlich : oeffentlich Pegel.offen.zuEtikett = true := by
  simp only [Pegel.zuEtikett, oeffentlich_leer]

theorem pegel_secret_verborgen : oeffentlich Pegel.geheim.zuEtikett = false := by
  simp only [Pegel.zuEtikett, oeffentlich]
  apply decide_eq_false
  intro eq
  have mem : 0 ∈ ({0} : Etikett) := Finset.mem_singleton_self _
  rw [eq] at mem
  exact Finset.notMem_empty _ mem

theorem pegel_compartment_elab (s : Finset Nat) :
    (Pegel.abteil s).zuEtikett = s := rfl

/-- A source type carries its level as an attribute; the checker elaborates
    the attribute, never the type itself, into the label the flow rule reads. -/
structure BeschrifteterTyp where
  pegel : Pegel

def BeschrifteterTyp.etikett (t : BeschrifteterTyp) : Etikett :=
  t.pegel.zuEtikett

/-- The per-position declaration is built from type attributes: every entry
    is the elaboration of the level written at that type. -/
def beschriftungAusPegel (tempPegel lokalPegel : Nat → Nat → Pegel)
    (ergebnis : Pegel) : Ast.Semantik.Beschriftung :=
  { temp := fun pc s => (tempPegel pc s).zuEtikett
    lokal := fun pc i => (lokalPegel pc i).zuEtikett
    ergebnis := ergebnis.zuEtikett }

/-- Every entry of a declaration built from type attributes is the
    elaboration of the written level. The flow rule therefore reads only
    elaborated type attributes. -/
theorem beschriftungAusPegel_elab (tempPegel lokalPegel : Nat → Nat → Pegel)
    (ergebnis : Pegel) (pc s i : Nat) :
    (beschriftungAusPegel tempPegel lokalPegel ergebnis).temp pc s =
      (tempPegel pc s).zuEtikett ∧
    (beschriftungAusPegel tempPegel lokalPegel ergebnis).lokal pc i =
      (lokalPegel pc i).zuEtikett ∧
    (beschriftungAusPegel tempPegel lokalPegel ergebnis).ergebnis =
      ergebnis.zuEtikett :=
  ⟨rfl, rfl, rfl⟩

def releaseProjektionsUmgebung (wert : Zahl lo hi) :
    Umgebung (releaseProjektionsScope name lo hi) :=
  fun ref => match ref with
  | .here => wert
  | .there later => leereUmgebung later

def _root_.Gabbro.Core.Ast.ReleaseProjektion.auswerten (p : ReleaseProjektion)
    (wert : Int) : Option Int :=
  if passt : p.eingang.1 ≤ wert ∧ wert ≤ p.eingang.2 then
    some (p.rumpf.wert (releaseProjektionsUmgebung ⟨wert, passt.1, passt.2⟩)).wert
  else none

/-- A release declaration gives the source and target labels and the written projection.
    The program counter identifies the occurrence in the output journal. -/
structure ReleaseDekl where
  stelle : Nat
  quelle : Etikett
  ziel : Etikett
  projektion : ReleaseProjektion

def ReleaseDekl.pruefe (r : ReleaseDekl) : Bool :=
  decide (r.projektion.eingang.1 ≤ r.projektion.eingang.2 ∧ r.ziel ⊆ r.quelle)

def ReleaseDekl.freigabe (r : ReleaseDekl) (kanal : Nat) : Freigabe Int :=
  ⟨r.quelle, kanal, fun wert => (r.projektion.auswerten wert).getD 0⟩

/-- A checked release appends a value in the projection's domain to the journal. -/
def ReleaseDekl.anhaengen (r : ReleaseDekl) (journal : List (Ausgabe Int))
    (wert : Int) : Option (List (Ausgabe Int)) :=
  if r.pruefe then
    (r.projektion.auswerten wert).map fun _ =>
      journal ++ [.freigabe r.stelle r.quelle wert]
  else none

/-- A flow-data entry uses the declared projection and can only lower the label. -/
def ReleaseDekl.gilt (r : ReleaseDekl) (g : Freigabe Int) : Prop :=
  r.quelle = g.quelle ∧ r.ziel ⊆ r.quelle ∧ g = r.freigabe g.kanal

/-- Release is the only downgrading form: every `Freigabe` entry of the flow
    data is covered by a release declaration with the same source. Ordinary
    outputs (`Ausgabe.wert`) carry no declaration and never downgrade. -/
def NurReleaseStuftHerab {Form Lok Ort : Type}
    (fluss : Flussdaten Form Lok Ort Int) (r : Nat → Option ReleaseDekl) : Prop :=
  ∀ id g, fluss.freigabe id = some g → ∃ d, r id = some d ∧ d.stelle = id ∧ d.gilt g

end Gabbro.Core.Beobachtung
