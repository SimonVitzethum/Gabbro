/-
  File:      core/Core/Sicherheit/Legs/WriterScope.lean
  Subject:   THE WRITER SCOPE OF AN INVARIANT (finding F6 follow-up, PERFECT-MODEL §4,
              §8.3, §8.4). The writer scope of an invariant is machine state
              (`WriterOn`/`WriterActive` in `Core/Sicherheit/Invarianten.lean`):
              a context is inside the declared writer block exactly when it holds
              the invariant's declared lock: the block begins with the
              lock-protocol step that hands the lock to the context
              (`writerEnterLocked`, `writerExitLocked`, both through
              `ownerChangeNeedsLock`) and ends with release, hand-over or
              crash (`writerCrashEnds`); answer and interrupt steps never create a
              scope (`writerStableAnswer`, `writerStableInterrupt`). The cut leg
              `InvariantenAmSchnitt` demands the invariant at every cut outside such
              a scope; a hand-over to a waiter is the writer-begin of the NEW owner
              (`handoverBeginsWriter`), never a foreign scope, so the hand-off duty
              `InvariantenBeimWechsel` still demands the invariant at the hand-over
              target. Invariants without a lock have no writer scope and no exception.

              Each part carries joint satisfiability (a run satisfying the leg)
              and a refutation (a lock-free state with a false invariant the leg
              fires on, and a run the cut leg accepts at its start while the run
              leg refuses).
-/
module

public import Core.Sicherheit.Invarianten
public import Core.Sicherheit.KatalogSchritt
public import Core.Sicherheit.Laufkonstruktion

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]

/-- The cut leg with the machine-state writer scope. This is `InvariantenAmSchnitt`
    itself (defined in `Core/Sicherheit/Invarianten.lean`), named here for the leg
    statements below. -/
def BoundedInvariantAt (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (s : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  InvariantenAmSchnitt E s

/-- The tightened leg: the invariant holds at every cut outside its writer scope,
    with the same hand-over duties as before. This is `InvariantenErhalten`
    itself, named here for the leg statements below. -/
def BoundedInvariantHeld (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (_H : Umgebung) (ρ : Lauf E) : Prop :=
  InvariantenErhalten E _H ρ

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

/-- **A hand-over to a waiter is the writer-begin of the NEW owner** (the stricter
    variant, never a foreign scope). The release hands the lock directly to the
    head of the queue; the new owner holds the declared lock afterwards. -/
theorem handoverBeginsWriter (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (nach : Zustand L Ort Wert Raum Lok Grund) (d : Kontext) (i : Nat) (l : L)
    (dd : Invariante L (Zustand L Ort Wert Raum Lok Grund))
    (hmem : E.invarianten[i]? = some dd) (hlock : dd.sperre = some l)
    (hown : (nach.sperren l).besitzer = some d) :
    WriterActive E nach d i :=
  ⟨l, dd, hmem, hlock, hown⟩

/-- A hand-over changes the owner, so it is a lock event: the hand-off duty
    `InvariantenBeimWechsel` demands the invariant at the hand-over target, even
    though the new owner is already in its writer scope there. -/
theorem handoverIstWechsel {c d : Kontext} {r : List Kontext} (hne : c ≠ d) :
    (⟨some c, d :: r⟩ : SperrZustand).Wechsel ⟨some d, r⟩ :=
  fun eq => hne (Option.some.inj eq)

/-! ## The scope exempts the holder and nothing else.

The lock-free state below holds no lock; its invariant is false, so the cut leg
fires. The holder state exempts the same false invariant through its scope. -/

namespace WriterContrast

open Laufkonstruktion

def cW : Kontext := Kontext.faden 0

def zW : Laufkonstruktion.Zustand :=
  { start with sperren := fun _ => ⟨none, []⟩ }

def zH : Laufkonstruktion.Zustand :=
  { start with sperren := fun _ => ⟨some cW, []⟩ }

def invFalse : Invariante Unit Laufkonstruktion.Zustand := ⟨some (), fun _ => False⟩

def invTrue : Invariante Unit Laufkonstruktion.Zustand := ⟨some (), fun _ => True⟩

def EW : Laufkonstruktion.Modell :=
  einheit zW (fun _ _ _ _ => True) [invFalse]

def EH : Laufkonstruktion.Modell :=
  einheit zH (fun _ _ _ _ => True) [invFalse]

/-- No lock is held in the lock-free state, so no machine-state writer scope exists. -/
theorem noWriterActive (c : Kontext) :
    ¬ WriterActive EW zW c 0 := by
  intro hact
  obtain ⟨l, dd, hmem, hlock, hown⟩ := hact
  cases hmem
  cases hlock
  cases hown

/-- The cut leg fires on the lock-free state: the invariant is false and nobody
    is exempt. -/
theorem cutFiresWithoutScope : ¬ InvariantenAmSchnitt EW zW := by
  intro hcut
  exact (hcut.2 0 _ rfl (fun c _ => noWriterActive c)).elim

/-- The holder is exempt at its cut: the same false invariant holds vacuously
    inside its writer scope. -/
theorem cutExemptsHolder : InvariantenAmSchnitt EH zH := by
  refine ⟨fun _ _ => True.intro, fun i d hmem writers => ?_⟩
  have hmem' : d ∈ EH.invarianten := List.mem_of_getElem? hmem
  have hlist : EH.invarianten = [invFalse] := rfl
  rw [hlist] at hmem'
  have heq : d = invFalse := List.mem_singleton.mp hmem'
  subst heq
  have hactive : WriterActive EH zH cW i := ⟨(), invFalse, hmem, rfl, rfl⟩
  have h1 : zH.status cW = .laeuft := rfl
  exact (writers cW h1 hactive).elim

/-- **Non-triviality of the writer scope.** The cut leg exempts a false invariant
    through the holder's scope: the exemption exists and is exactly the machine
    state. -/
def WriterScopeNichtTrivialAussage : Prop :=
  ∃ (E : Laufkonstruktion.Modell) (s : Laufkonstruktion.Zustand),
    InvariantenAmSchnitt E s ∧
    ∃ (i : Nat) (d : Invariante Unit Laufkonstruktion.Zustand),
      E.invarianten[i]? = some d ∧ ¬ d.gilt s

theorem writerScope_nichtTrivial : WriterScopeNichtTrivialAussage := by
  exact ⟨EH, zH, cutExemptsHolder, 0, invFalse, rfl, id⟩

/-- **Rejected counter-program.** The cut leg accepts the holder state while the
    run leg refuses the releasing run: the scope ends with the lock, and the
    hand-off duty demands the invariant at the release target. -/
def WriterScopeRejectedAussage : Prop :=
  ∃ (E : Laufkonstruktion.Modell) (H : Umgebung) (ρ : Lauf E)
    (s : Laufkonstruktion.Zustand),
    Maschine.Laeufe E.maschine H ρ ∧ ρ.zeit.zustand 0 = some s ∧
    InvariantenAmSchnitt E s ∧ ¬ BoundedInvariantHeld E H ρ

theorem writerScope_rejected : WriterScopeRejectedAussage := by
  let plan : Laufkonstruktion.Plan := { ruhigerPlan with aktion := .sperre () .geben }
  let formW : Laufkonstruktion.Formular :=
    fun _ s plans u => plans = [plan] ∧ u = s
  let EWrun : Laufkonstruktion.Modell := einheit zH formW [invFalse]
  obtain ⟨r, es, g, append⟩ := speicherzug_existiert zH.initial (.kontext cW)
    Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig .schreiben () .ra ()
    (fun h => by cases h)
  cases r
  let spur : Laufkonstruktion.Spur := ⟨es, []⟩
  let freigegeben : Laufkonstruktion.Zustand :=
    { zH with sperren := Function.update zH.sperren () .frei }
  let next : Laufkonstruktion.Zustand := { freigegeben with graph := g }
  have executeW : FuehrtSchrittAus einrichtung 0 cW zH zH plan spur next := by
    refine ⟨rahmen zH zH.buchung, fun _ absent => (List.not_mem_nil absent).elim,
      [⟨.schreiben, (), .ra, (), ()⟩], freigegeben, ?_, append, rfl⟩
    exact FuehrtAus.sperre (e := einrichtung) (t := 0) (c := cW) (s := zH) (u := zH)
      (l := ()) (.geben (.besitzer cW [])) (fun _ => True.intro)
  have stepW : Lauffolge EWrun.maschine (hardware leer) 0 (some zH)
      (.kontext cW (), spur) (some next) :=
    ausfuehren (c := cW) (plan := plan) ⟨0, rfl, rfl, rfl⟩
      (show formW cW zH [plan] zH from ⟨rfl, rfl⟩) executeW
  obtain ⟨zeit, boot, lab, after⟩ := schritt_erfuellbar stepW
  obtain ⟨_, run⟩ := laeuft zeit boot
  refine ⟨EWrun, _, _, zH, run, boot, ?_, ?_⟩
  · refine ⟨fun _ _ => True.intro, fun i d hmem writers => ?_⟩
    have hmem' : d ∈ EWrun.invarianten := List.mem_of_getElem? hmem
    have hlist : EWrun.invarianten = [invFalse] := rfl
    rw [hlist] at hmem'
    have heq : d = invFalse := List.mem_singleton.mp hmem'
    subst heq
    have hactive : WriterActive EWrun zH cW i := ⟨(), invFalse, hmem, rfl, rfl⟩
    have h1 : zH.status cW = .laeuft := rfl
    exact (writers cW h1 hactive).elim
  · intro held
    have nonCrash : ¬ Absturz spur := List.not_mem_nil
    have wechselt : (zH.sperren ()).Wechsel (next.sperren ()) := by
      change some cW ≠ (Function.update zH.sperren () SperrZustand.frei ()).besitzer
      rw [Function.update_self]
      exact fun eq => nomatch eq
    have handoff := held.2 0 zH spur next
      ⟨boot, ⟨_, lab⟩, after⟩ nonCrash () wechselt
    exact (handoff.2 invFalse (List.Mem.head _) rfl).elim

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
