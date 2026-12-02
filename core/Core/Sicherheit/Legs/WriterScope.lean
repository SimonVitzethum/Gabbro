/-
  File:      core/Core/Sicherheit/Legs/WriterScope.lean
  Subject:   THE WRITER SCOPE OF AN INVARIANT (finding F6 follow-up, PERFECT-MODEL §4,
              §8.3, §8.4). `InvariantenAmSchnitt` exempts a context from an invariant
              through the ghost proposition `buchung.schreibt c i`, which no step rule
              ever sets: an arbitrary context can claim the exemption without holding
              anything, and no legitimate writer can establish it through the machine.

              This module replaces the ghost with machine state. A context is inside
              the declared writer block of an invariant exactly when it holds the
              invariant's declared lock (`WriterOn`/`WriterActive`, read from
              `s.sperren`): the block begins with the lock-protocol step that hands
              the lock to the context (`writerEnterLocked`, `writerExitLocked`, both
              through `ownerChangeNeedsLock`) and ends with release, hand-over or
              crash (`writerCrashEnds`); answer and interrupt steps never create a
              scope (`writerStableAnswer`, `writerStableInterrupt`). The tightened leg
              `BoundedInvariantHeld` demands the invariant at every cut outside such
              a scope. Nothing pinned is changed: the new leg is a conjunction
              proposal for the integration.

              Each part carries joint satisfiability (a run satisfying the new leg)
              and a refutation (a ghost-exempted state the new leg fires on, and a
              run the old leg accepts at its cut while the new leg refuses it).
-/
module

public import Core.Sicherheit.Invarianten
public import Core.Sicherheit.KatalogSchritt
public import Core.Sicherheit.Laufkonstruktion

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]

/-- A context is inside the declared writer block of an invariant for one lock:
    the invariant table declares the lock for the invariant, and the lock owner
    is the context. Machine state, not a ghost. -/
def WriterOn (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) (c : Kontext) (i : Nat) (l : L) : Prop :=
  ∃ d, E.invarianten[i]? = some d ∧ d.sperre = some l ∧ (s.sperren l).besitzer = some c

/-- A context is inside a declared writer block of an invariant. -/
def WriterActive (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) (c : Kontext) (i : Nat) : Prop :=
  ∃ l, WriterOn E s c i l

/-- An invariant holds at a cut outside its machine-state writer scope. This is
    `InvariantenAmSchnitt` with the ghost replaced by `WriterActive`. -/
def BoundedInvariantAt (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  (∀ l, (s.sperren l).besitzer = none → E.maschine.einrichtung.invariant s l) ∧
  ∀ i d, E.invarianten[i]? = some d →
    (∀ c, s.status c = .laeuft → ¬ WriterActive E s c i) → d.gilt s

/-- The tightened leg: the invariant holds at every cut outside its writer scope,
    with the same hand-over duties as before. -/
def BoundedInvariantHeld (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (_H : Umgebung) (ρ : Lauf E) : Prop :=
  (∀ (t : Maschine.Schnitt E.maschine ρ) s, ρ.zeit.zustand t.val = some s →
    BoundedInvariantAt E s) ∧
  ∀ t vor spur nach, Uebergang E ρ t vor spur nach → ¬ Absturz spur →
    InvariantenBeimWechsel E vor nach

/-- A context step that is no lock step leaves every lock owner in place. -/
theorem fuehrtAus_sperrenGleich {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {vor zwischen : Zustand L Ort Wert Raum Lok Grund}
    {plan : SchrittPlan L Ort Wert Bedingung} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (aus : FuehrtSchrittAus e t c vor zwischen plan spur nach)
    (h : ∀ l a, plan.aktion ≠ .sperre l a) : nach.sperren = vor.sperren := by
  obtain ⟨rahmen, _, _, _, aktion, _, zustand⟩ := aus
  obtain ⟨pakt, _, _, _, _, _⟩ := plan
  obtain ⟨_, _⟩ := spur
  cases aktion with
  | sperre _ _ => exact (h _ _ rfl).elim
  | intern | warte _ | frage _ | verbrauche _ | rueckkehr _ _ | starte _ | verbinde _
    | beende _ | wechsle _ _ _ | maskiere _ _ | prioritaet _ | sende _ _ _
    | leite _ _ _ | ruecknahmeAbschliessen _ =>
      rw [zustand]
      exact rahmen.sperren

/-- The lock owner changes only through a lock-protocol step on that lock. -/
theorem ownerChangeNeedsLock {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {vor zwischen : Zustand L Ort Wert Raum Lok Grund}
    {plan : SchrittPlan L Ort Wert Bedingung} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (aus : FuehrtSchrittAus e t c vor zwischen plan spur nach)
    {d : Kontext} {l : L}
    (hne : (vor.sperren l).besitzer ≠ (nach.sperren l).besitzer) :
    ∃ ops, plan.aktion = .sperre l ops := by
  by_cases h : ∃ l' a, plan.aktion = .sperre l' a
  · obtain ⟨l', a, hact⟩ := h
    by_cases heq : l' = l
    · subst heq
      exact ⟨a, hact⟩
    · exfalso
      obtain ⟨_, _, _, _, aktion, _, zustand⟩ := aus
      obtain ⟨pakt, _, _, _, _, _⟩ := plan
      obtain ⟨_, _⟩ := spur
      rw [hact] at aktion
      cases aktion with
      | sperre _ _ =>
        have same : nach.sperren l = vor.sperren l := by
          rw [zustand]
          exact Function.update_of_ne (Ne.symm heq) _ _
        exact hne (congrArg SperrZustand.besitzer same).symm
  · have same : nach.sperren = vor.sperren :=
      fuehrtAus_sperrenGleich aus (fun l' a' eq => h ⟨l', a', eq⟩)
    have hsame : (nach.sperren l).besitzer = (vor.sperren l).besitzer :=
      congrArg SperrZustand.besitzer (congrFun same l)
    exact (hne hsame.symm).elim

/-- **A writer scope is entered only through the declared lock.** If the context
    newly holds the invariant's lock after a step, the step is a lock-protocol
    step on that lock: the beginning of a declared writer block in the machine. -/
def WriterEnterAussage : Prop :=
  ∀ (L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type) [DecidableEq L]
    (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    (t : Nat) (c : Kontext) (vor zwischen : Zustand L Ort Wert Raum Lok Grund)
    (plan : SchrittPlan L Ort Wert Bedingung) (spur : SchrittSpur Ort Wert)
    (nach : Zustand L Ort Wert Raum Lok Grund),
    FuehrtSchrittAus e t c vor zwischen plan spur nach →
    ∀ (d : Kontext) (i : Nat) (l : L)
      (dd : Invariante L (Zustand L Ort Wert Raum Lok Grund)),
    E.invarianten[i]? = some dd → dd.sperre = some l →
    (vor.sperren l).besitzer ≠ some d → (nach.sperren l).besitzer = some d →
    ∃ ops, plan.aktion = .sperre l ops

theorem writerEnterLocked : WriterEnterAussage := by
  intro L Ort Wert Raum Lok Grund Bedingung Wahl Form _ E e t c vor zwischen plan spur nach
    aus d i l dd _ _ hvor hnach
  exact ownerChangeNeedsLock (d := d) aus (fun heq => hvor (heq.trans hnach))

/-- **A writer scope ends only through the declared lock.** If the context no
    longer holds the invariant's lock after a step, the step is a lock-protocol
    step on that lock: the end of the writer block. -/
def WriterExitAussage : Prop :=
  ∀ (L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type) [DecidableEq L]
    (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    (t : Nat) (c : Kontext) (vor zwischen : Zustand L Ort Wert Raum Lok Grund)
    (plan : SchrittPlan L Ort Wert Bedingung) (spur : SchrittSpur Ort Wert)
    (nach : Zustand L Ort Wert Raum Lok Grund),
    FuehrtSchrittAus e t c vor zwischen plan spur nach →
    ∀ (d : Kontext) (i : Nat) (l : L)
      (dd : Invariante L (Zustand L Ort Wert Raum Lok Grund)),
    E.invarianten[i]? = some dd → dd.sperre = some l →
    (vor.sperren l).besitzer = some d → (nach.sperren l).besitzer ≠ some d →
    ∃ ops, plan.aktion = .sperre l ops

theorem writerExitLocked : WriterExitAussage := by
  intro L Ort Wert Raum Lok Grund Bedingung Wahl Form _ E e t c vor zwischen plan spur nach
    aus d i l dd _ _ hvor hnach
  exact ownerChangeNeedsLock (d := d) aus (fun heq => hnach (heq.symm.trans hvor))

/-- An arrival never creates a writer scope: locks are untouched. -/
theorem writerStableAnswer {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {k : Katalog} {run : HwLauf} {t : Nat} {a : AntwortEreignis}
    {vor : Zustand L Ort Wert Raum Lok Grund} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (h : AntwortSchritt e k run t a vor spur nach) :
    nach.sperren = vor.sperren := by
  obtain ⟨_, _, _, ziel⟩ := h
  rw [ziel]
  rfl

/-- An interrupt delivery never creates a writer scope: locks are untouched. -/
theorem writerStableInterrupt {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {run : HwLauf} {t : Nat} {id : Nat × Nat}
    {vor : Zustand L Ort Wert Raum Lok Grund} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (h : UnterbrechungsSchritt e run t id vor spur nach) :
    nach.sperren = vor.sperren := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ziel⟩ := h
  rw [ziel]
  rfl

/-- A crash ends every writer scope: all locks are free afterwards. -/
theorem writerCrashEnds {region : Strecke} {w : Wiederanlauf Ort Wert Raum Lok Grund}
    {k : Katalog} {run : HwLauf} {t : Nat}
    {vor : Zustand L Ort Wert Raum Lok Grund} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (h : AbsturzSchritt region w k run t vor spur nach) (l : L) :
    (nach.sperren l).besitzer = none := by
  rw [h.genau.2]
  rfl

/-! ## The ghost exempts what the machine state does not.

The state below claims the ghost writer flag without holding the declared lock;
its invariant is false. The old cut leg exempts it, the new leg fires. -/

namespace WriterContrast

open Laufkonstruktion

def cW : Kontext := Kontext.faden 0

def zW : Laufkonstruktion.Zustand :=
  { start with
    sperren := fun _ => ⟨none, []⟩
    buchung := { Buchung.leer with schreibt := fun d _ => d = cW } }

def invFalse : Invariante Unit Laufkonstruktion.Zustand := ⟨some (), fun _ => False⟩

def invTrue : Invariante Unit Laufkonstruktion.Zustand := ⟨some (), fun _ => True⟩

def EW : Laufkonstruktion.Modell :=
  einheit zW (fun _ _ _ _ => True) [invFalse]

/-- The old cut leg exempts the ghost state. -/
theorem oldCutHolds : InvariantenAmSchnitt EW zW := by
  refine ⟨fun _ _ => True.intro, fun i d _ hexempt => ?_⟩
  have h1 : zW.status cW = .laeuft := rfl
  have h2 : zW.buchung.schreibt cW i := rfl
  exact (hexempt cW h1 h2).elim

/-- No lock is held in the ghost state, so no machine-state writer scope exists. -/
theorem noWriterActive (c : Kontext) :
    ¬ WriterActive EW zW c 0 := by
  intro hact
  obtain ⟨l, dd, hmem, hlock, hown⟩ := hact
  cases hmem
  cases hlock
  cases hown

/-- **Non-triviality of the writer scope.** A ghost-exempted state the new leg
    fires on: the invariant is false and no writer block is entered. -/
def WriterScopeNichtTrivialAussage : Prop :=
  ∃ (E : Laufkonstruktion.Modell) (s : Laufkonstruktion.Zustand),
    InvariantenAmSchnitt E s ∧ ¬ BoundedInvariantAt E s

theorem writerScope_nichtTrivial : WriterScopeNichtTrivialAussage := by
  refine ⟨EW, zW, oldCutHolds, ?_⟩
  intro hbounded
  exact (hbounded.2 0 _ rfl (fun c _ => noWriterActive c)).elim

/-- **Rejected counter-program.** The old leg accepts the start state while the
    new run leg refuses the run: the ghost cannot smuggle an exemption past the
    machine-state scope. -/
def WriterScopeRejectedAussage : Prop :=
  ∃ (E : Laufkonstruktion.Modell) (H : Umgebung) (ρ : Lauf E)
    (s : Laufkonstruktion.Zustand),
    Maschine.Laeufe E.maschine H ρ ∧ ρ.zeit.zustand 0 = some s ∧
    InvariantenAmSchnitt E s ∧ ¬ BoundedInvariantHeld E H ρ

theorem writerScope_rejected : WriterScopeRejectedAussage := by
  let formW : Laufkonstruktion.Formular :=
    fun d s plans u => d = cW ∧ s = zW ∧ plans = [ruhigerPlan] ∧ u = zW
  let EWrun : Laufkonstruktion.Modell := einheit zW formW [invFalse]
  have executeW : FuehrtSchrittAus einrichtung 0 cW zW zW ruhigerPlan
      ⟨[], []⟩ zW := by
    refine ⟨rahmen zW zW.buchung, fun _ absent => (List.not_mem_nil absent).elim,
      [], zW, .intern, .nil _, rfl⟩
  have stepW : Lauffolge EWrun.maschine (hardware leer) 0 (some zW)
      (.kontext cW (), ⟨[], []⟩) (some zW) :=
    ausfuehren (c := cW) (plan := ruhigerPlan) ⟨0, rfl, rfl, rfl⟩
      (show formW cW zW [ruhigerPlan] zW from ⟨rfl, rfl, rfl, rfl⟩) executeW
  obtain ⟨zeit, boot, _, _⟩ := schritt_erfuellbar stepW
  obtain ⟨_, run⟩ := laeuft zeit boot
  refine ⟨EWrun, _, _, zW, run, boot, ?_, ?_⟩
  · exact ⟨fun _ _ => True.intro, fun i d _ hexempt => by
      have h1 : zW.status cW = .laeuft := rfl
      have h2 : zW.buchung.schreibt cW i := rfl
      exact (hexempt cW h1 h2).elim⟩
  · intro held
    have h0 := held.1 ⟨0, Or.inl rfl⟩ zW boot
    exact (h0.2 0 _ rfl (fun c _ => noWriterActive c)).elim

/-- **Satisfiability.** A run whose invariants hold satisfies the new leg: the
    machine-state scope imposes nothing on good programs. -/
def WriterScopeErfuellbarAussage : Prop :=
  ∃ (E : Laufkonstruktion.Modell) (H : Umgebung) (ρ : Lauf E),
    Maschine.Laeufe E.maschine H ρ ∧ BoundedInvariantHeld E H ρ

theorem writerScope_erfuellbar : WriterScopeErfuellbarAussage := by
  let formW : Laufkonstruktion.Formular :=
    fun d s plans u => d = cW ∧ s = zW ∧ plans = [ruhigerPlan] ∧ u = zW
  let EG : Laufkonstruktion.Modell := einheit zW formW [invTrue]
  have executeG : FuehrtSchrittAus einrichtung 0 cW zW zW ruhigerPlan
      ⟨[], []⟩ zW := by
    refine ⟨rahmen zW zW.buchung, fun _ absent => (List.not_mem_nil absent).elim,
      [], zW, .intern, .nil _, rfl⟩
  have stepG : Lauffolge EG.maschine (hardware leer) 0 (some zW)
      (.kontext cW (), ⟨[], []⟩) (some zW) :=
    ausfuehren (c := cW) (plan := ruhigerPlan) ⟨0, rfl, rfl, rfl⟩
      (show formW cW zW [ruhigerPlan] zW from ⟨rfl, rfl, rfl, rfl⟩) executeG
  obtain ⟨zeit, boot, _, _⟩ := schritt_erfuellbar stepG
  obtain ⟨_, run⟩ := laeuft zeit boot
  refine ⟨EG, _, _, run, ?_, ?_⟩
  · intro t s _
    refine ⟨fun _ _ => True.intro, ?_⟩
    intro i d mem _
    cases i with
    | zero =>
      cases mem
      exact True.intro
    | succ n =>
      cases mem
  · intro t vor spur nach _ _
    refine fun _ _ => ⟨True.intro, ?_⟩
    intro d hmem _
    have heq : d = invTrue := List.mem_singleton.mp hmem
    subst heq
    exact True.intro

end WriterContrast

end Gabbro.Core.Sicherheit
