/-
  File:      core/Core/Ziel/Korrektheit/Beweise/Fortschritt/SchedulerEinheit.lean
  Subject:   THE SCHEDULER LEG FOR ELABORATED UNITS — the return premise and runtime
             scheduling deliver the selection duties and the pinned progress statement.

  On an open suffix no live context is ever displaced (`einheitVon_keine_verdraengung`,
  via the return premise), so the dispatch core is constant (`einheitVon_dispatch_konstant_neu`).
  Scheduler fairness follows from the elaborated transitions and serves the context infinitely often
  (`einheitVon_scheduler_pflichten`): the recorded run itself selects (`nutzbar` = the run's
  own context steps, so `wahl` is immediate and `angebot` follows from the step's
  opportunity), and an open, enabled context is offered again past every cut. Lock
  acquisition as a second activation form is vacuous for elaborated units
  (`einheitVon_kein_sperre`); the system-wide duty is vacuous for the blocking class.
  The duties are built for every fragment, frame-only or with accesses: the head-based
  composability field of `FortschrittsPflichten` is supplied by `einheit_fortschrittsfelder`
  (`komponierbar_koepfe`), which holds for an access head because the step the memory model
  offers composes. Return on crash-free suffixes plus memory liveness give progress
  on the matched ideal run. The pinned `FortschrittAkzeptiertAussage` follows by
  restricting its return premise to those suffixes.
  The scheduler selection premise itself is proved here (`schedulerFortschrittVoraussetzung`),
  so no free scheduler parameter remains; scheduler fairness of every admitted run is a
  theorem about the elaborated transitions (`einheitVon_schedulerFair`), not a premise.
  A fair run without preemption satisfies the return premise
  (`einheitVon_fair_lauf_erfuellbar`, from `fairerZeit`).
-/
module

public import Core.Ziel.Korrektheit.Beweise.Fortschritt.VerdraengungKonstanz
public import Core.Fortschritt.Verzoegerung
public import Core.Fortschritt.Verhungern
public import Core.Ziel.Korrektheit.Zugriff

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core
open Gabbro.Core.Maschine
open Gabbro.Core.Fortschritt

/-- The selection duties hold under return on future-crash-free suffixes: take the run's
    own context steps as the selection. Offering follows from the step's physical opportunity,
    choice is immediate, and an open, enabled context is served infinitely often by scheduler
    fairness on its constant dispatch core. The four form-side fields come from
    `einheit_fortschrittsfelder`: memory liveness gives a composing step at every head, including
    an access head (`komponierbar_koepfe`), and a ready context is neither finished nor blocked. -/
theorem einheitVon_scheduler_pflichten (existiert : ZugriffSchrittExistiertAussage)
    (P : Katalog.Plattform) (t : Ast.Unit)
    {H : Katalog.Umgebung} {ρ : Maschine.Lauf (einheitVon P t)}
    (lauf : Maschine.Laeufe (einheitVon P t) H ρ)
    (ret : Maschine.VerdraengungKehrtZurueckAbsturzfrei ρ)
    {η : Maschine.I.Lauf (einheitVon P t)} (valid : Maschine.I.Laeufe (einheitVon P t) η)
    (matched : Maschine.I.Laufabgleich ρ η) (environment : η.umgebung = H) :
    ∃ nutzbar, Maschine.I.FortschrittsPflichten
      (Maschine.I.FortschrittsKlasse.blockierend : Maschine.I.FortschrittsKlasse Ast.Semantik.Befehl)
      ρ η nutzbar := by
  obtain ⟨fertig, regeln, komponierbar, eindeutig⟩ := einheit_fortschrittsfelder existiert P t
  refine ⟨(fun t c => ∃ w spur, ρ.zeit.spur t = some (.kontext c w, spur)),
    fertig, regeln, komponierbar, eindeutig, ?_, ?_, ?_, ?_⟩
  · intro t' c slot
    obtain ⟨w, spur, hstep⟩ := slot
    obtain ⟨s, hs, kann⟩ := Fortschritt.impl_schritt_braucht_gelegenheit hstep
    obtain ⟨k, geleg, disp, _⟩ := kann
    have hseq : s = η.zeit.zustand t' :=
      einheitVon_zustand_gleich P t matched t' s hs
    refine ⟨k, ?_, ?_⟩
    · rw [hseq] at disp
      exact disp
    · rw [matched.hardware]
      exact geleg
  · intro t' c slot _
    obtain ⟨w, spur, hstep⟩ := slot
    exact ⟨w, spur, hstep⟩
  · intro fair' a c f opened enabled n hn
    cases enabled with
    | inl bereitAlle =>
      have crashfrei := einheitVon_ohne_crash P t lauf matched environment opened
      obtain ⟨kstar, hkonst⟩ :=
        einheitVon_dispatch_konstant_neu P t lauf valid matched opened crashfrei ret
      obtain ⟨sa, hsa, _⟩ := matched.zustand a
      have hvalid := einheitVon_dispatch_gueltig P t lauf valid matched hsa
      have hstar : kstar < H.kernzahl := by
        have hd : (sa.kerne kstar).laeuft = some c := hkonst a (Nat.le_refl _) sa hsa
        exact hvalid.1 kstar c hd
      have hstarη : kstar < η.umgebung.kernzahl := by
        rw [environment]
        exact hstar
      have suffixReady : ∀ t'', a ≤ t'' → ∃ s, ρ.zeit.zustand t'' = some s ∧
          (∃ k, (s.kerne k).laeuft = some c) ∧ s.status c = .laeuft ∧
          (ρ.hw.angebot t'').crash = false ∧
          ∃ w plan u spur s', (einheitVon P t).system.ImplSchritt c s w [plan] u ∧
            FuehrtSchrittAus (einheitVon P t).einrichtung t'' c s u plan spur s' := by
        intro t'' ht''
        obtain ⟨s, hs, _⟩ := matched.zustand t''
        have hseq : s = η.zeit.zustand t'' :=
          einheitVon_zustand_gleich P t matched t'' s hs
        have hd : (s.kerne kstar).laeuft = some c := hkonst t'' ht'' s hs
        have hlive : (η.zeit.zustand t'').status c = .laeuft :=
          (opened.2 t'' ht'').2.1
        have hcrash := crashfrei t'' ht''
        obtain ⟨w, plan, u, spur, s', himpl, haus⟩ :=
          einheitVon_bereit_vollzug existiert P t t''
            (Maschine.I.speicher_gut_im_lauf valid t'') (bereitAlle t'' ht'')
        rw [← hseq] at himpl haus hlive
        exact ⟨s, hs, ⟨kstar, hd⟩, hlive, hcrash, w, plan, u, spur, s', himpl, haus⟩
      have opportunities : ∀ m, a ≤ m → ∃ t'', m ≤ t'' ∧ ∃ k,
          ρ.hw.gelegenheit t'' k ∧ ∃ s, ρ.zeit.zustand t'' = some s ∧
            (s.kerne k).laeuft = some c := by
        intro m hm
        obtain ⟨t'', ht'', hgeleg⟩ := fair'.kerne.2 kstar hstarη m
        obtain ⟨s, hs, _⟩ := matched.zustand t''
        have hd : (s.kerne kstar).laeuft = some c :=
          hkonst t'' (Nat.le_trans hm ht'') s hs
        exact ⟨t'', ht'', kstar, hgeleg, s, hs, hd⟩
      obtain ⟨t', ht', w, spur, hstep⟩ := einheitVon_schedulerFair P t lauf a c suffixReady opportunities n hn
      exact ⟨t', ht', ⟨w, spur, hstep⟩, bereitAlle t' (Nat.le_trans hn ht')⟩
    | inr lockOft =>
      obtain ⟨_, _, _, w, plan, u, _, ischritt, hakt⟩ := lockOft a (Nat.le_refl _)
      exact (einheitVon_kein_sperre P t ischritt hakt).elim
  · intro _
    trivial

/-- THE SELECTION PREMISE OF PROGRESS, NOW A THEOREM. On every fair run without
    preemption of every accepted elaborated unit, the matched ideal run admits a selection
    predicate `nutzbar` for which the four dispatch and selection duties hold: `angebot`, `wahl`,
    `individuell` and `systemweit` (the system-wide duty is vacuous for `blockierend`). The only
    run premise is the return of preemption on crash-free suffixes; scheduler fairness is no
    premise — every admitted run of an elaborated unit is scheduler-fair by its own
    transitions (`einheitVon_schedulerFair`). The four form-side fields, including
    composability at an access head, come from `einheit_fortschrittsfelder`. -/
def SchedulerFortschrittVoraussetzungAussage : Prop :=
  ∀ (P : Katalog.Plattform) (t : Ast.Unit), Annahme.Akzeptiert (einheitVon P t) →
    ∀ (H : Katalog.Umgebung) (ρ : Maschine.Lauf (einheitVon P t)),
      Maschine.Laeufe (einheitVon P t) H ρ → Katalog.FairLaeufe (einheitVon P t).katalog H ρ.hw →
      Maschine.VerdraengungKehrtZurueck (einheitVon P t) ρ →
      ∀ η : Maschine.I.Lauf (einheitVon P t),
        Maschine.I.Laeufe (einheitVon P t) η →
        Maschine.I.Laufabgleich ρ η →
        η.umgebung = H →
        ∃ nutzbar, Maschine.I.FortschrittsPflichten
          (Maschine.I.FortschrittsKlasse.blockierend : Maschine.I.FortschrittsKlasse Ast.Semantik.Befehl)
          ρ η nutzbar

/-- The selection premise holds for every elaborated unit, frame-only or with accesses: the run's
    own context steps are the selection and the return premise discharges `individuell`;
    scheduler fairness is the theorem `einheitVon_schedulerFair` about the run's transitions. -/
theorem schedulerFortschrittVoraussetzung (existiert : ZugriffSchrittExistiertAussage) :
    SchedulerFortschrittVoraussetzungAussage := by
  intro P t _ H ρ lauf _ ret η valid matched environment
  exact einheitVon_scheduler_pflichten existiert P t lauf ret.absturzfrei valid matched environment

/-- M8 composition for elaborated units. Construct one matched ideal run on every hardware
    history. On a fair history, return for interrupts on future-crash-free suffixes suffices
    for per-context and blocking-class progress on that same run. The scheduler proof uses
    the actual selections in the admitted run. -/
theorem einheitVon_sim_ziel_fortschritt_absturzfrei (existiert : ZugriffSchrittExistiertAussage)
    (P : Katalog.Plattform) (t : Ast.Unit)
    {H : Katalog.Umgebung} {ρ : Maschine.Lauf (einheitVon P t)}
    (lauf : Maschine.Laeufe (einheitVon P t) H ρ) :
    ∃ η : Maschine.I.Lauf (einheitVon P t),
      Maschine.I.Laeufe (einheitVon P t) η ∧
      η.umgebung = H ∧
      Maschine.I.Sim (einheitVon P t) ρ η ∧
      Maschine.I.Antwortabgleich ρ η ∧
      (∀ k, Maschine.ZielFX (einheitVon P t) H ρ k) ∧
      (Katalog.FairLaeufe (einheitVon P t).katalog H ρ.hw →
        Maschine.VerdraengungKehrtZurueckAbsturzfrei ρ →
        (∀ c, ¬ Maschine.I.Haengt (einheitVon P t) ρ η c) ∧
        Maschine.I.FortschrittDerKlasse .blockierend η) := by
  have pflicht : Maschine.I.SimPflichten (einheitVon P t) :=
    (Ast.Semantik.Fragment.simBasis (Ast.Semantik.fragment Ast.Category.unit t) P).mit_formen
      (Ast.Semantik.sim_formen (Ast.Semantik.fragment Ast.Category.unit t) P)
  apply Maschine.I.sim_ziel_fortschritt_im_lauf pflicht lauf
  intro η valid matched environment _ returned
  exact einheitVon_scheduler_pflichten existiert P t lauf returned valid matched environment

/-- The original composition statement follows by restricting the return function to its
    crash-free suffixes; scheduler fairness is supplied by the run's own transitions. -/
theorem einheitVon_sim_ziel_fortschritt (existiert : ZugriffSchrittExistiertAussage)
    (P : Katalog.Plattform) (t : Ast.Unit)
    {H : Katalog.Umgebung} {ρ : Maschine.Lauf (einheitVon P t)}
    (lauf : Maschine.Laeufe (einheitVon P t) H ρ)
    (rueckkehr : Katalog.FairLaeufe (einheitVon P t).katalog H ρ.hw →
      Maschine.VerdraengungKehrtZurueck (einheitVon P t) ρ) :
    ∃ η : Maschine.I.Lauf (einheitVon P t),
      Maschine.I.Laeufe (einheitVon P t) η ∧
      Maschine.I.Sim (einheitVon P t) ρ η ∧
      Maschine.I.Antwortabgleich ρ η ∧
      (∀ k, Maschine.ZielFX (einheitVon P t) H ρ k) ∧
      (Katalog.FairLaeufe (einheitVon P t).katalog H ρ.hw →
        (∀ c, ¬ Maschine.I.Haengt (einheitVon P t) ρ η c) ∧
        Maschine.I.FortschrittDerKlasse .blockierend η) := by
  obtain ⟨η, valid, _, sim, answers, safety, progress⟩ :=
    einheitVon_sim_ziel_fortschritt_absturzfrei existiert P t lauf
  exact ⟨η, valid, sim, answers, safety, fun fair => progress fair (rueckkehr fair).absturzfrei⟩

/-- The pinned progress statement follows from the shared ideal run and the one run premise;
    scheduler fairness is the run's own theorem (`einheitVon_schedulerFair`). -/
theorem fortschritt_akzeptiert (existiert : ZugriffSchrittExistiertAussage) :
    FortschrittAkzeptiertAussage := by
  intro P t _ H ρ lauf fair ret
  obtain ⟨η, valid, _, sim, _, _, progress⟩ :=
    einheitVon_sim_ziel_fortschritt_absturzfrei existiert P t lauf
  exact ⟨η, valid, sim, (progress fair ret).1, (progress fair ret).2⟩

/-- Both run premises hold jointly for an accepted elaborated unit: the catalogue is
    well-formed by acceptance, the entry image is valid on every platform, and the schedule
    over a history without raised interrupts constructs the run — scheduler-fair
    by the actual transitions and preemption-free by the silent history. -/
theorem einheitVon_fair_lauf_erfuellbar (P : Katalog.Plattform) (t : Ast.Unit)
    (akzeptiert : Annahme.Akzeptiert (einheitVon P t)) :
    ∃ (H : Katalog.Umgebung) (ρ : Maschine.Lauf (einheitVon P t)),
      Maschine.Laeufe (einheitVon P t) H ρ ∧
      Katalog.FairLaeufe (einheitVon P t).katalog H ρ.hw ∧
      Maschine.SchedulerFair (einheitVon P t) ρ ∧
      Maschine.VerdraengungKehrtZurueck (einheitVon P t) ρ := by
  have wohlgeformt : Katalog.KatalogWohlgeformt (einheitVon P t).katalog :=
    Annahme.akzeptiert_katalog _ akzeptiert
  have hformat : Katalog.Bildformat.elf ∈ P.ziel.imageFormats :=
    (Katalog.ziele_gut P).2.2.2.2.2.2.2.2.2
  have gueltig : (einheitVon P t).bild.gueltig
      (einheitVon P t).katalog.plattform.ziel := by
    have hbild : (einheitVon P t).bild =
        ⟨.elf, fun a => if a = 0 then some 0 else none, [0]⟩ := rfl
    rw [hbild]
    have hplat : (einheitVon P t).katalog.plattform = P := rfl
    rw [hplat]
    refine ⟨hformat, ?_, ?_⟩
    · intro a byte present
      change (if a = 0 then some 0 else none) = some byte at present
      split at present
      · rename_i atZero
        subst a
        exact Nat.pow_pos (Nat.zero_lt_succ _)
      · cases present
    · intro a mem
      have h : a = 0 := List.mem_singleton.mp mem
      subst a
      exact ⟨0, rfl⟩
  let sicht : Nat → Katalog.AussenVerlauf → Katalog.AussenSicht :=
    fun _ _ => Katalog.AussenSicht.leer
  let h := Katalog.Umgebung.referenz (einheitVon P t).katalog 2 sicht
  let hw := Katalog.Umgebung.referenzLauf (einheitVon P t).katalog 2 sicht
  have hardware := Katalog.Umgebung.referenz_hardware (einheitVon P t).katalog 2 sicht
    wohlgeformt (by decide)
  have fair := Katalog.Umgebung.referenz_fair (einheitVon P t).katalog 2 sicht
    wohlgeformt (by decide)
  obtain ⟨s, zul⟩ := Katalog.zulStart_erfuellbar hardware gueltig
  obtain ⟨ρ, run, _, hwEq⟩ :=
    Maschine.fairer_lauf (einheitVon P t) zul fair rfl
  refine ⟨h, ρ, run, ?_, einheitVon_schedulerFair P t run, ?_⟩
  · rw [← hwEq] at fair
    exact fair
  · exact Maschine.verdraengung_ohne_meldung (einheitVon P t) hw (fun i => rfl) ρ hwEq

end Gabbro.Core.Ziel.Korrektheit
