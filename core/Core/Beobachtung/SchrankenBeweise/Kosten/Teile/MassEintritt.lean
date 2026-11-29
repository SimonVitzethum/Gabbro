module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.MassEinrichtung
public import Core.Ast.Semantik.Runtime.Atom.Rein
import Core.Ast.Semantik.Runtime.Befehl

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The dynamic entry data of a reached measure check: the cut that opened the
    activation, its typed operand environment, and the crash-free prefix whose
    own steps stay inside the elaborated operand code up to the check. -/
def KostenMassEintrittAussage {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) (t : Nat) (c : Kontext) (s : Zustand)
    {name : Identifier} {kern : FunktionsKern} {m : Measure kern.koerper.1}
    {pre post : List Befehl} : Prop :=
  ∃ (a : Nat) (entry : Zustand) (env : Umgebung kern.koerper.1),
    a ≤ t ∧ ρ.zeit.zustand a = some entry ∧ FensterOhneAbsturzAussage P u ρ a t ∧
    (entry.lokal c).pc = pre.length ∧ (entry.lokal c).Aktiv ∧
    (entry.lokal c).traegt env ∧ (entry.lokal c).funktion = some name ∧
    (entry.lokal c).WaechterHalten (pre ++ (expr 0 m.expression).code) ∧
    (s.lokal c).Aktiv ∧
    (∀ (t' : Nat), a ≤ t' → t' < t → ∀ {s' : Zustand} {spurv : SchrittSpur Zelle Int},
      ρ.zeit.zustand t' = some s' → ρ.zeit.spur t' = some (.kontext c (), spurv) →
      pre.length ≤ (s'.lokal c).pc ∧
        (s'.lokal c).pc < pre.length + (expr 0 m.expression).code.length)

private theorem bindeRegion_nichtAusdruck (receiver : Nat) (init : RegionInitializer) (room : Nat) :
    ¬ (Befehl.bindeRegion receiver init).Ausdrucksschritt room := by
  intro step
  let r : Rahmen := Rahmen.start []
  have effect := step.2 r
  simp only [Befehl.auswerten, Rahmen.bindeRegion, Id.run, Id.run_pure, r, Rahmen.start,
    List.map_nil, List.getElem?_nil, Option.join_none, Option.bind_none, Rahmen.halt] at effect
  rcases effect with ⟨_, _, preserves⟩ | halted
  · have stopped := congrArg Rahmen.stopp preserves
    change some Abschluss.ungueltigerBereich = none at stopped
    cases stopped
  · have stopped := congrArg Rahmen.stopp halted
    change some Abschluss.ungueltigerBereich = some Abschluss.ungueltigerWert at stopped
    cases stopped

private theorem auswerten_live_unabhaengig (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (noRegion : ∀ receiver init, b ≠ .bindeRegion receiver init) :
    b.auswerten r live = b.auswerten r := by
  cases b <;> try rfl
  case bindeRegion receiver init => exact (noRegion receiver init rfl).elim

/-- A supplied entry cut with a crash-free prefix projects to the typed source
    prefix of the reached check. The local walk is obtained from the window. -/
theorem kostenMassQuellpraefix_vonEintritt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {c : Kontext} {s : Zustand}
    {name : Identifier} {kern : FunktionsKern} {m : Measure kern.koerper.1}
    {pre post : List Befehl}
    (atCut : ρ.zeit.zustand t = some s)
    (code : (programm u.baum).code = pre ++ (measurePrologue (some m)).code ++ post)
    (position : (s.lokal c).pc = pre.length + (expr 0 m.expression).code.length)
    (eintritt : KostenMassEintrittAussage ρ t c s (name := name) (kern := kern) (m := m)
      (pre := pre) (post := post)) :
    KostenQuellpraefix ρ t c (s.lokal c) kern.koerper.1 pre (expr 0 m.expression).code
      (fun entry => entry.funktion = some name) := by
  rcases eintritt with ⟨a, entry, env, lower, loaded, window, entryPC, entryActive,
    typed, owner, checked, active, withinOperand⟩
  have layout : (programm u.baum).code =
      (pre ++ (expr 0 m.expression).code) ++ (.pruefeMass 0 :: post) := by
    simpa only [measurePrologue, Fragment.anhaengen, Fragment.einzel, List.append_assoc,
      List.cons_append, List.nil_append] using code
  have localStep : ∀ (t' : Nat), a ≤ t' → t' < t →
      ∀ {s' : Zustand} {spurv : SchrittSpur Zelle Int} {instruction : Befehl},
      ρ.zeit.zustand t' = some s' → ρ.zeit.spur t' = some (.kontext c (), spurv) →
      (programm u.baum).code[(s'.lokal c).pc]? = some instruction →
      (s'.lokal c).pc < (pre ++ (expr 0 m.expression).code).length ∧
        ∀ value, instruction.uebertrag (s'.lokal c) s'.regionLive value =
          instruction.auswerten (s'.lokal c) := by
    intro t' lowerTick upperTick s' spurv instruction cut tick lookup
    have bounds := withinOperand t' lowerTick upperTick cut tick
    have insidePrefix : (s'.lokal c).pc < (pre ++ (expr 0 m.expression).code).length := by
      simpa only [List.length_append] using bounds.2
    refine ⟨insidePrefix, ?_⟩
    have prefixLookup : (pre ++ (expr 0 m.expression).code)[(s'.lokal c).pc]? =
        some instruction := by
      rw [layout] at lookup
      exact (List.getElem?_append_left insidePrefix).symm.trans lookup
    have operandLookup : (expr 0 m.expression).code[(s'.lokal c).pc - pre.length]? =
        some instruction := by
      simpa only [List.getElem?_append_right bounds.1] using prefixLookup
    have member : instruction ∈ (expr 0 m.expression).code := List.mem_of_getElem? operandLookup
    have noRegion : ∀ receiver init, instruction ≠ .bindeRegion receiver init := by
      intro receiver init same
      obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp member
      subst instruction
      exact bindeRegion_nichtAusdruck receiver init _
        ((expr_ausdruckscode 0 m.expression) i _ lookup)
    have neutral := auswerten_live_unabhaengig instruction (s'.lokal c) s'.regionLive noRegion
    intro value
    simpa only [neutral] using
      Befehl.uebertrag_privat instruction ((expr_rein 0 m.expression) instruction member)
        (s'.lokal c) s'.regionLive value
  have equal : a + (t - a) = t := Nat.add_sub_of_le lower
  have walk : Rahmen.Lauf (pre ++ (expr 0 m.expression).code) (entry.lokal c) (s.lokal c) := by
    apply window.rahmenLauf loaded layout localStep (n := t - a)
    · exact le_of_eq equal
    · simpa only [equal] using atCut
    · exact active
  refine ⟨a, entry, env, lower, loaded, window, entryPC, entryActive, typed, owner,
    checked, walk, ?_⟩
  simpa only [List.length_append] using position

/-- Every supplied dynamic entry witness closes the pinned mass-installation
    obligation, provided the static uniqueness premise is supplied as well. -/
theorem kostenMassEinrichtung_ausEintritt
    (names : ∀ u : UnitMitSchranken, ((alleFunktionen u.baum.2).map Subtype.val).Nodup)
    (eintritt : ∀ (P : Plattform) (u : UnitMitSchranken),
      Akzeptiert (einheitMitSchranken P u) →
      ∀ {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ →
      ∀ t s c, ρ.zeit.zustand t = some s →
      ∀ {name : Identifier} {kern : FunktionsKern} {m : Measure kern.koerper.1}
        {pre post : List Befehl},
      findeKern u.baum.2 name = some kern → kern.mass = some m →
      (programm u.baum).code = pre ++ (measurePrologue (some m)).code ++ post →
      (s.lokal c).pc = pre.length + (expr 0 m.expression).code.length →
      KostenMassEintrittAussage ρ t c s (name := name) (kern := kern) (m := m)
        (pre := pre) (post := post)) :
    KostenMassEinrichtungAussage := by
  apply kostenMassEinrichtung_ausTeilen names
  intro P u accepted h ρ run t s c cut name kern m pre post found declared code position
  exact kostenMassQuellpraefix_vonEintritt cut code position
    (eintritt P u accepted run t s c cut found declared code position)

end Gabbro.Core.Beobachtung
