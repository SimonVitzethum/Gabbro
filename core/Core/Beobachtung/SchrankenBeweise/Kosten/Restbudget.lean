module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Restherkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Look up the row at a program counter in the activation's own layer. -/
def kostenRestAmOrt (u : Ast.Unit) (depth pc : Nat) (name : Option Identifier)
    (counts : Nat → Option Nat) : Option Nat := do
  let rows ← unitRestProfil u depth
  let place ← rows[pc]?.join
  if place.name.map Subtype.val = name.map Subtype.val then
    some (place.zeile.wert counts)
  else
    none

/-- A suspended loader consumes no function activation. Each suspended
    function consumes one, and is priced at its layer before that charge. -/
def gespeichertesRestbudget (u : Ast.Unit) : List Fortsetzung → Option (Nat × Nat)
  | [] => some (kostenTiefe u, 0)
  | k :: rest => do
    let (depth, saved) ← gespeichertesRestbudget u rest
    let current ← kostenRestAmOrt u depth k.pc k.funktion k.zaehler
    pure (depth - (if k.funktion.isSome then 1 else 0), saved + current)

/-- Total residual capacity for the current activation and every saved
    continuation. A stopped context has no executable continuation.
    A missing row of a live frame is reflected in the result. -/
def rahmenRestbudget (u : Ast.Unit) (r : Rahmen) : Option Nat := do
  if r.stopp.isSome || r.rueckgabe.isSome then
    some 0
  else
    let (depth, saved) ← gespeichertesRestbudget u r.fortsetzungen
    let current ← kostenRestAmOrt u depth r.pc r.funktion r.zaehler
    pure (saved + current)

def zustandRestbudget (u : Ast.Unit) (c : Kontext) (s : Zustand) : Option Nat :=
  rahmenRestbudget u (s.lokal c)

/-- The summed form of the prefix invariant also records that the subtraction
    of spent ticks from the estimate is exact in natural numbers. -/
def KostenRestInvariant (u : Ast.Unit) (c : Kontext) (s : Zustand)
    (estimate spent : Nat) : Prop :=
  ∃ rest, zustandRestbudget u c s = some rest ∧ spent + rest ≤ estimate

theorem kostenRestInvariant_sub {u : Ast.Unit} {c : Kontext} {s : Zustand} {estimate spent : Nat} :
    KostenRestInvariant u c s estimate spent ↔
      ∃ rest, zustandRestbudget u c s = some rest ∧ spent ≤ estimate ∧ rest ≤ estimate - spent := by
  constructor
  · rintro ⟨rest, budget, bound⟩
    exact ⟨rest, budget, by omega, by omega⟩
  · rintro ⟨rest, budget, within, bound⟩
    exact ⟨rest, budget, by omega⟩

/-- Classes with distinct accounting rules. The default covers instructions
    with a sequential successor or a terminal outcome. -/
inductive KostenTaktart where
  | zuweisung | linear | zugriff | vorwaertskante | schleifenStart
  | schleifenTest | rueckkante | ruf | mass | rueckkehr
  deriving DecidableEq

def kostenTaktart : Befehl → KostenTaktart
  | .zuweisen .. | .setzeRecordFeld .. => .zuweisung
  | .zugriff .. => .zugriff
  | .springe .. | .springeWenn .. | .waehleVariante .. | .definiere .. => .vorwaertskante
  | .setzePasszahl .. | .forAnfang .. => .schleifenStart
  | .whileTest .. | .forTest .. => .schleifenTest
  | .zurueckSprung .. | .forNaechster .. => .rueckkante
  | .rufe .. | .starte .. => .ruf
  | .pruefeMass .. => .mass
  | .zurueck .. | .rueckVoid => .rueckkehr
  | _ => .linear

/-- A loaded tick of the observed context with the actual source-code
    instruction at its pre-state program counter. -/
structure KostenEigentakt {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) (t : Nat) (c : Kontext)
    (s after : Zustand) (b : Befehl) : Prop where
  erster : ρ.zeit.zustand t = some s
  letzter : ρ.zeit.zustand (t + 1) = some after
  spur : ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)
  kopf : (programm u.baum).code[(s.lokal c).pc]? = some b

def KostenRestAbnahme (u : Ast.Unit) (c : Kontext) (s after : Zustand) : Prop :=
  ∀ rest, zustandRestbudget u c s = some rest →
    ∃ next, zustandRestbudget u c after = some next ∧ next + 1 ≤ rest

/-- Premises shared by the independent tick obligations. The static bound
    invariant includes saved continuations, and measure order is per name. -/
def kostenRestTaktPflicht (art : KostenTaktart) : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile) (E : Nat),
    EndlichAkzeptiertAussage P u tab z → schaetzeEinheit z tab u.baum = some E →
    ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ t c s after b, KostenEigentakt ρ t c s after b →
        (kostenGrenzen u.baum).ZustandGut s → (s.lokal c).MassOrdnung →
        KostenEinrichtung u.baum b (s.lokal c) →
        kostenTaktart b = art → KostenRestAbnahme u.baum c s after

def KostenRestZuweisungAussage : Prop := kostenRestTaktPflicht .zuweisung
def KostenRestLinearAussage : Prop := kostenRestTaktPflicht .linear
def KostenRestZugriffAussage : Prop := kostenRestTaktPflicht .zugriff
def KostenRestVorwaertskanteAussage : Prop := kostenRestTaktPflicht .vorwaertskante
def KostenRestSchleifenStartAussage : Prop := kostenRestTaktPflicht .schleifenStart
def KostenRestSchleifenTestAussage : Prop := kostenRestTaktPflicht .schleifenTest
def KostenRestRueckkanteAussage : Prop := kostenRestTaktPflicht .rueckkante
def KostenRestRufAussage : Prop := kostenRestTaktPflicht .ruf
def KostenRestMassAussage : Prop := kostenRestTaktPflicht .mass
def KostenRestRueckkehrAussage : Prop := kostenRestTaktPflicht .rueckkehr

/-- Separate installation obligations accept the existing runtime induction
    hypothesis and connect the reached operand to its typed source prefix. -/
def kostenEinrichtungPflicht (art : KostenTaktart) : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken), Akzeptiert (einheitMitSchranken P u) →
    ∀ {h : Katalog.Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)}, Laeufe (einheitMitSchranken P u) h ρ →
    ∀ t s c b, ρ.zeit.zustand t = some s → (kostenGrenzen u.baum).ZustandGut s →
      (programm u.baum).code[(s.lokal c).pc]? = some b →
      (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      kostenTaktart b = art → KostenInstallationsUrsprung ρ t c (s.lokal c) b

def KostenSchleifenEinrichtungAussage : Prop := kostenEinrichtungPflicht .schleifenStart
def KostenMassEinrichtungAussage : Prop := kostenEinrichtungPflicht .mass

/-- Both ways of opening a crash-free segment must provide a defined budget
    of at most the estimate in every context, including resting contexts. -/
def kostenRestStartPflicht (loader : Bool) : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile) (E : Nat),
    EndlichAkzeptiertAussage P u tab z → schaetzeEinheit z tab u.baum = some E →
    ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ a b s c, EintrittSegmentAussage P u ρ a b →
        (if loader then a = 0 else 0 < a) →
        ρ.zeit.zustand a = some s → KostenRestInvariant u.baum c s E 0

def KostenRestLaderAussage : Prop := kostenRestStartPflicht true
def KostenRestNeustartAussage : Prop := kostenRestStartPflicht false

def KostenRestFremdtaktAussage : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (ρ : Lauf (einheitMitSchranken P u))
    (a b t : Nat) (c : Kontext) (s after : Zustand),
    FensterOhneAbsturzAussage P u ρ a b → a ≤ t → t < b →
    ρ.zeit.zustand t = some s → ρ.zeit.zustand (t + 1) = some after →
    (∀ spurv, ρ.zeit.spur t ≠ some (.kontext c (), spurv)) →
    zustandRestbudget u.baum c after = zustandRestbudget u.baum c s

theorem kostenRestFremdtakt : KostenRestFremdtaktAussage := by
  intro P u ρ a b t c s after window lower upper first last foreign
  unfold zustandRestbudget
  rw [window.fremd_lokal lower upper first last foreign]

end Gabbro.Core.Beobachtung
