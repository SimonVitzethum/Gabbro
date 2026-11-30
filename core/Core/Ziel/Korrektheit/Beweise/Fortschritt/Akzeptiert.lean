/-
  File:      core/Core/Ziel/Korrektheit/Beweise/Fortschritt/Akzeptiert.lean
  Subject:   THE PROGRESS PROMISE FOR EVERY ACCEPTED ELABORATED UNIT — the legs that hold
             without any scheduler premise.

  Two legs of the pinned `FortschrittAkzeptiertAussage` are available for every accepted
  unit today: a matched ideal run with whole-run simulation (`sim_im_lauf`) and the composed
  per-cut alternatives (`fortschritt_im_lauf`). The four form-side fields of
  `FortschrittsPflichten` are theorems of the elaborated system (`einheit_fortschrittsfelder`
  in `Beweise/Fortschritt/EinheitLaeufe.lean`). With them, `fortschritt_akzeptiert_ohne_haengen`
  is the strongest scheduler-free theorem here, leaving exactly the per-context no-hang leg
  open. Scheduler fairness is derived from the implementation transitions in
  `EinheitLaeufe.lean`. The return premise still needed by `SchedulerEinheit.lean`
  fails on an admitted hardware-fair run of the accepted empty unit.
-/
module

public import Core.Ziel.Korrektheit.Verfeinerung
public import Core.Verfeinerung.Fortschritt
public import Core.Verfeinerung.Simulation
public import Core.Ziel.Korrektheit.Beweise.Fortschritt.EinheitLaeufe
public import Core.Ziel.Korrektheit.Zugriff
import Core.Ziel.Korrektheit.Beweise.Zusammensetzung.BegleitZusammensetzung
import Core.Fortschritt.Verdraengung

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core
open Gabbro.Core.Maschine
open Gabbro.Core.Ideal (RegelFortschritt)

/-- TODAY'S PROGRESS LEG FOR EVERY ACCEPTED ELABORATED UNIT: a matched ideal run with whole-run simulation and
    the composed per-cut alternatives exist. This is all of the pinned statement except the per-context
    no-hang leg; the scheduler duties are what remains. Needs the liveness of the memory model for
    access heads (`ZugriffSchrittExistiertAussage`). -/
theorem fortschritt_akzeptiert_ohne_haengen (existiert : ZugriffSchrittExistiertAussage) :
    ∀ (P : Katalog.Plattform) (t : Ast.Unit), Annahme.Akzeptiert (einheitVon P t) →
      ∀ (H : Katalog.Umgebung) (ρ : Maschine.Lauf (einheitVon P t)),
        Maschine.Laeufe (einheitVon P t) H ρ →
        ∃ η : Maschine.I.Lauf (einheitVon P t),
          Maschine.I.Laeufe (einheitVon P t) η ∧
          Maschine.I.Sim (einheitVon P t) ρ η ∧
          Maschine.I.FortschrittDerKlasse
            (Maschine.I.FortschrittsKlasse.blockierend : Maschine.I.FortschrittsKlasse Ast.Semantik.Befehl) η := by
  intro P t _ H ρ lauf
  have pflicht : Maschine.I.SimPflichten (einheitVon P t) :=
    (Ast.Semantik.Fragment.simBasis (Ast.Semantik.fragment Ast.Category.unit t) P).mit_formen
      (Ast.Semantik.sim_formen (Ast.Semantik.fragment Ast.Category.unit t) P)
  obtain ⟨η, valid, sim⟩ := Maschine.I.sim_im_lauf pflicht lauf rfl
  refine ⟨η, valid, sim, ?_⟩
  obtain ⟨fertig, regeln, komponierbar, _⟩ := einheit_fortschrittsfelder existiert P t
  refine ⟨?_, trivial⟩
  intro zeit kontext live dispatch
  exact Maschine.I.fortschritt_im_lauf_koepfen valid fertig regeln komponierbar zeit kontext live dispatch

open Katalog Fortschritt

open Ast.Semantik in
/-- A delivered handler writes its result and ends on its core. The implementation
    and ideal machine take the same return, restoring the interrupted entry. -/
theorem handler_abschluss_erfuellbar :
    let handler := Kontext.handler 0 0 (Nat.pair 0 0)
    let body := (Fragment.einzel (.literal 0 7)).anhaengen (.einzel (.faden (.beende 0)))
    let p := (Fragment.einzel (.literal 0 1)).anhaengen (body.rumpf (fun c => decide (c = handler)))
    let E := p.einheit .x86_64
    ∃ H hw start entered ready returned ingress,
      let z := (Maschine.I.startzustand E start).2
      FairLaeufe E.katalog H hw ∧
      E.ZulStart H start ∧ E.laden start (H.lade E.bild) = some z ∧
      ImplSchritt E.einrichtung E.system E.katalog hw 0 z (.interrupt (0, 0), ingress) entered ∧
      (entered.kerne 0).laeuft = some handler ∧
      ImplSchritt E.einrichtung E.system E.katalog hw 1 entered (.kontext handler (), ⟨[], []⟩) ready ∧
      ImplSchritt E.einrichtung E.system E.katalog hw 2 ready (.kontext handler (), ⟨[], []⟩) returned ∧
      Maschine.I.Schritt E.einrichtung E.system E.katalog hw 2 ready (.kontext handler (), ⟨[], []⟩) returned ∧
      (returned.kerne 0).laeuft = some eintritt ∧ (returned.kerne 0).stapel = (z.kerne 0).stapel ∧
      returned.status handler = .beendet (.wert 7) ∧ returned.lokal eintritt = z.lokal eintritt ∧
      returned.rechte = z.rechte ∧ returned.buchung = z.buchung ∧ returned.graph = ready.graph := by
  intro handler body p E
  obtain ⟨start, zul⟩ := zulStart_erfuellbar fairV.hardware
    (bildGueltig .x86_64 trivialUnit (trivialUnit_zugelassen .x86_64))
  obtain ⟨kern, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ 0)
  have kernZero : kern = 0 := by
    have bound := (zul.2.2.2.1 0 kern assigned).2
    rw [HV1] at bound
    omega
  subst kern
  let z := (Maschine.I.startzustand E start).2
  have loaded : E.laden start (HV.lade E.bild) = some z :=
    Beobachtung.fragment_geladen p .x86_64 (Katalog.hardware_to_core fairV.hardware) zul
  let event := Ereignis.interrupt 0 irqV .handler
  let label := aussenEtikett E.einrichtung event
  obtain ⟨graph, append⟩ := Speicher.Zustand.schritt_ohne_lesen
    (Z := z.graph) Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    .aussen label (fun h => nomatch h)
  let entered := { Zustandseintritt z 0 (0, 0) handler false with graph := graph }
  let ingress : SchrittSpur Zelle Int := ⟨[(.aussen, label)], [event]⟩
  have deliver : UnterbrechungsSchritt E.einrichtung hwV 0 (0, 0) z ingress entered :=
    ⟨0, irqV, handler, false, rfl,
      ⟨Nat.le_refl _, Nat.le_refl _, pendingV0, List.not_mem_nil, rfl⟩,
      NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl _), rfl, rfl,
      .cons (.ohne (Or.inl rfl)) append (.nil _), rfl⟩
  let write : Befehl := .literal 0 7
  let ready := write.nach handler entered
  have calculate : E.system.ImplSchritt handler entered () [Ast.Semantik.plan] ready :=
    ⟨write, by
      change kopf p.code (Zustandseintritt z 0 (0, 0) handler false) handler = some write
      exact (handler_beginnt_im_rumpf p .x86_64 start 0 (0, 0) handler false
        (fun h => Kontext.noConfusion h) (pos := 1) rfl).trans rfl, rfl, rfl⟩
  have writeExec : FuehrtSchrittAus E.einrichtung 1 handler entered ready Ast.Semantik.plan ⟨[], []⟩ ready := by
    exact write.vollzug E.einrichtung 1 handler entered (Or.inl rfl)
  let finish : Befehl := .faden (.beende 0)
  let plan := finish.plan (ready.lokal handler) 0
  let u := finish.form.faedenNach handler ready
  have finishHead : E.system.kopf ready handler = some finish := by
    exact kopf_laufend (code := p.code) (s := ready) (c := handler)
      (by simp only [ready, Befehl.nach, entered, Zustandseintritt, Function.update_self])
      (by simp only [ready, Befehl.nach, Function.update_self]; rfl)
      (by simp only [ready, Befehl.nach, Function.update_self]; rfl) |>.trans (by
        simp only [ready, Befehl.nach, Function.update_self]
        rfl)
  have rule : finish.ideal handler ready () [plan] u := by
    change (_ ∨ (_ = true ∧ _ ∧ _))
    exact Or.inr ⟨by simp only [ready, Befehl.nach, Function.update_self]; rfl, rfl, rfl⟩
  let returned := Abschlussrueckkehr ready u handler
  have ended : u.status handler = .beendet (.wert 7) := by
    simp only [u, Schrittform.faedenNach, finish, Befehl.form, Befehl.klasse, Fadenform.klasse,
      ready, Befehl.nach, Function.update_self]
    rfl
  have frame : Zustandsrahmen ready u :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have execute : FuehrtSchrittAus E.einrichtung 2 handler ready u plan ⟨[], []⟩ returned :=
    ⟨frame, fun _ h => (List.not_mem_nil h).elim, [], returned, FuehrtAus.beende ended, .nil _, rfl⟩
  have enteredDispatch : (entered.kerne 0).laeuft = some handler := by
    simp only [entered, Zustandseintritt, Function.update_self, KernZustand.unterbrechen]
  have enteredLive : entered.status handler = .laeuft := by
    simp only [entered, Zustandseintritt, Function.update_self]
  have readyOnCore : KannSchreiten hwV 2 handler ready := ⟨0, rfl, enteredDispatch, enteredLive⟩
  have active : KehrtZurueck ready handler 0 := .handler enteredDispatch (by
    simp only [ready, Befehl.nach, entered, Zustandseintritt, KernZustand.unterbrechen,
      Function.update_self]
    exact fun h => nomatch h)
  have restored : returned = Zustandsrueckkehr u 0 := active.abschluss frame.kerne
  have dispatch : (z.kerne 0).laeuft = some eintritt := by
    change (if some 0 = start.assignment 0 then some eintritt else none) = _
    rw [assigned, if_pos rfl]
  refine ⟨HV, hwV, start, entered, ready, returned, ingress, fairV, zul, loaded,
    .interrupt rfl deliver, enteredDispatch,
    .kontext rfl ⟨0, rfl, enteredDispatch, enteredLive⟩ calculate writeExec,
    .kontext rfl readyOnCore ⟨finish, finishHead, rule⟩ execute,
    .kontext rfl readyOnCore ⟨finish, finishHead, rule⟩ execute,
    ?_, ?_, ended, ?_, rfl, rfl, rfl⟩
  · rw [restored]
    exact (rueckkehr_setzt_fort z 0 (0, 0) handler false).1.trans dispatch
  · rw [restored]
    exact (rueckkehr_setzt_fort z 0 (0, 0) handler false).2
  · change Function.update ready.lokal handler
      (finish.form.uebertrag (ready.lokal handler) ready.regionLive 0) eintritt = z.lokal eintritt
    have different : eintritt ≠ handler := fun h => Kontext.noConfusion h
    rw [Function.update_of_ne different]
    exact write.nach_lokal_anderer different entered

open Ast.Semantik in
/-- A step in another context of the empty unit preserves the saved entry frame. -/
private theorem trivialUnit_fremder_schritt {c : Kontext} {s u s' : Zustand} {w : PUnit}
    {plan : Plan} {tick : Nat} {spur : SchrittSpur Zelle Int}
    (verschieden : eintritt ≠ c)
    (regel : (einheitVon .x86_64 trivialUnit).system.ImplSchritt c s w [plan] u)
    (aus : FuehrtSchrittAus (einheitVon .x86_64 trivialUnit).einrichtung tick c s u plan spur s') :
    s'.lokal eintritt = s.lokal eintritt := by
  obtain ⟨b, head, step⟩ := regel
  have present := kopf_mem head
  have code : (fragment Ast.Category.unit trivialUnit).code = [.starte mainName, .ende] := rfl
  rw [code] at present
  have lr : b.klasse = .lokal ∨ b.klasse = .ruf := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hp : b.Privat := lr.elim Or.inl (fun h => Or.inr (Or.inl h))
  have body := (b.impl_privat hp c s w [plan] u).1 step
  have hp' : plan = Ast.Semantik.plan :=
    (List.cons.inj body.1).1.trans (b.plan_lokal_ruf lr _ _)
  obtain ⟨_, _, _, _, action, _, post⟩ := aus
  have intern : plan.aktion = .intern := by rw [hp']; rfl
  generalize haussen : spur.aussen = aussen at action
  rw [intern] at action
  cases action with
  | intern =>
    rw [post, body.2]
    exact b.nach_lokal_anderer verschieden s

/-- Hardware selects a maskable interrupt at tick zero. The empty unit has no
    handler exit, and no later transition advances or discharges its entry. -/
private theorem trivialUnit_fair_verdraengt :
    ∃ (ρ : Maschine.Lauf (einheitVon .x86_64 trivialUnit)) (z : Ast.Semantik.Zustand),
      Maschine.Laeufe (einheitVon .x86_64 trivialUnit) HV ρ ∧ ρ.hw = hwV ∧
      ρ.zeit.zustand 0 = some z ∧ (z.kerne 0).laeuft = some Ast.Semantik.eintritt ∧
      z.status Ast.Semantik.eintritt = .laeuft ∧
      (einheitVon .x86_64 trivialUnit).system.kopf z Ast.Semantik.eintritt =
        some (.starte Ast.Semantik.mainName) ∧
      (∃ id spur, ρ.zeit.spur 0 = some (.interrupt id, spur)) ∧
      (∀ n, ∃ u, ρ.zeit.zustand (n + 1) = some u ∧
        u.status Ast.Semantik.eintritt = z.status Ast.Semantik.eintritt ∧
        u.lokal Ast.Semantik.eintritt = z.lokal Ast.Semantik.eintritt ∧
        ∀ k, (u.kerne k).laeuft ≠ some Ast.Semantik.eintritt) ∧
      (∀ n, ρ.zeit.spur n ≠ some (.absturz, absturzSpur) ∧
        ∀ w spur, ρ.zeit.spur n ≠ some (.kontext Ast.Semantik.eintritt w, spur)) := by
  let E := einheitVon .x86_64 trivialUnit
  obtain ⟨s, zul⟩ := zulStart_erfuellbar fairV.hardware
    (bildGueltig .x86_64 trivialUnit (trivialUnit_zugelassen .x86_64))
  obtain ⟨ρ, lauf, startEq, hwEq⟩ := fairer_lauf E zul fairV rfl
  let z := (Maschine.I.startzustand E s).2
  have loaded : ρ.zeit.zustand 0 = some z := by
    rw [lauf.anfang, startEq]
    exact Beobachtung.fragment_geladen (Ast.Semantik.fragment Ast.Category.unit trivialUnit)
      .x86_64 (Katalog.hardware_to_core fairV.hardware) zul
  obtain ⟨boot, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ 0)
  have bootZero : boot = 0 := by
    have bound := (zul.2.2.2.1 0 boot assigned).2
    rw [HV1] at bound
    omega
  subst boot
  have bootDispatch (k : Kern) :
      (z.kerne k).laeuft = if some k = some 0 then some Ast.Semantik.eintritt else none := by
    change (if some k = s.assignment 0 then some Ast.Semantik.eintritt else none) = _
    rw [assigned]
  have entryLive : z.status Ast.Semantik.eintritt = .laeuft := rfl
  have crashFree (n : Nat) : (ρ.hw.angebot n).crash = false := by
    rw [hwEq]
    cases n <;> rfl
  let event := Ereignis.interrupt 0 irqV .handler
  let label := aussenEtikett E.einrichtung event
  obtain ⟨graph, append⟩ := Speicher.Zustand.schritt_ohne_lesen
    (Z := z.graph) Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    .aussen label (fun h => nomatch h)
  have available : ∃ spur next,
      UnterbrechungsSchritt E.einrichtung ρ.hw 0 (0, 0) z spur next := by
    rw [hwEq]
    refine ⟨⟨[(.aussen, label)], [event]⟩,
      { Zustandseintritt z 0 (0, 0) Hv false with graph := graph },
      0, irqV, Hv, false, rfl, ⟨Nat.le_refl _, Nat.le_refl _, pendingV0, ?_, rfl⟩,
      NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl _), rfl, rfl, ?_, rfl⟩
    · exact List.not_mem_nil
    · exact .cons (.ohne (Or.inl rfl)) append (.nil _)
  have first : ∃ id spur next, ρ.zeit.spur 0 = some (.interrupt id, spur) ∧
      ρ.zeit.zustand 1 = some next ∧
      next.status Ast.Semantik.eintritt = z.status Ast.Semantik.eintritt ∧
      next.lokal Ast.Semantik.eintritt = z.lokal Ast.Semantik.eintritt ∧
      (next.kerne 0).laeuft ≠ some Ast.Semantik.eintritt ∧
      ∀ k, k ≠ 0 → (next.kerne k).laeuft ≠ some Ast.Semantik.eintritt := by
    obtain ⟨next, hn⟩ := Beobachtung.fragment_zustand_some
      (p := Ast.Semantik.fragment Ast.Category.unit trivialUnit) (plattform := .x86_64) lauf 1
    have tick := ρ.zeit.takt 0
    rw [loaded, hn] at tick
    cases tick with
    | wartet _ _ noStep =>
      obtain ⟨spur, next, irq⟩ := available
      exact (noStep _ (some next) (.schritt (.interrupt (crashFree 0) irq))).elim
    | schritt recorded step =>
      cases step with
      | schritt trans =>
        cases trans with
        | kontext _ ready _ _ =>
          obtain ⟨k, opportunity, _, _⟩ := ready
          rw [hwEq] at opportunity
          cases opportunity
        | antwort _ arrives =>
          obtain ⟨_, present, _⟩ := arrives.1.2.2.2.1
          exact (List.not_mem_nil present).elim
        | interrupt _ enters =>
          obtain ⟨k, irq, c, nmi, _, pending, takes, _, _, _, state⟩ := enters
          have selected := pending.2.2.2.2
          rw [hwEq] at selected
          have sel : (0, (0, 0), irqV) = (k, _, irq) :=
            Option.some.inj (auswahlV0.symm.trans selected)
          have k0 : k = 0 := (congrArg Prod.fst sel).symm
          subst k
          have changed : (next.kerne 0).laeuft = some c := by
            rw [state]
            simp only [Zustellzustand, Zustandseintritt, Function.update_self, KernZustand.unterbrechen]
          have other : Ast.Semantik.eintritt ≠ c := by
            cases takes <;> intro h <;> cases h
          refine ⟨_, _, next, recorded, hn, ?_, ?_, ?_, ?_⟩
          · rw [state]
            simp only [Zustellzustand, Zustandseintritt, Function.update_of_ne other]
          · rw [state]
            rfl
          · rw [changed]
            exact fun h => other (Option.some.inj h).symm
          · intro k hk h
            have old : (next.kerne k).laeuft = (z.kerne k).laeuft := by
              rw [state]
              simp only [Zustellzustand, Zustandseintritt, Function.update_of_ne hk]
            rw [old, bootDispatch, if_neg (fun h => hk (Option.some.inj h))] at h
            cases h
        | iommu _ => exact (Bool.false_ne_true (by assumption)).elim
        | absturz crash =>
          have impossible := (crashFree 0).symm.trans crash.1.2
          cases impossible
  obtain ⟨id, spur, next, record, hn, status, frame, absentZero, absentOther⟩ := first
  let saved (u : Ast.Semantik.Zustand) :=
    u.status Ast.Semantik.eintritt = z.status Ast.Semantik.eintritt ∧
    u.lokal Ast.Semantik.eintritt = z.lokal Ast.Semantik.eintritt ∧
    ∀ k, (u.kerne k).laeuft ≠ some Ast.Semantik.eintritt
  let openTick (n : Nat) :=
    ρ.zeit.spur n ≠ some (.absturz, absturzSpur) ∧
    ∀ w spur, ρ.zeit.spur n ≠ some (.kontext Ast.Semantik.eintritt w, spur)
  have advance (m : Nat) {u v : Ast.Semantik.Zustand}
      (hu : ρ.zeit.zustand (m + 1) = some u) (hv : ρ.zeit.zustand (m + 2) = some v)
      (rest : saved u) : saved v ∧ openTick (m + 1) := by
    have ht := ρ.zeit.takt (m + 1)
    rw [hu, hv] at ht
    cases ht with
    | wartet idle eq _ =>
      refine ⟨(Option.some.inj eq) ▸ rest, ?_, ?_⟩
      · rw [idle]; exact fun h => nomatch h
      · intro w trace
        rw [idle]; exact fun h => nomatch h
    | schritt recorded step =>
      cases step with
      | schritt trans =>
        cases trans with
        | kontext _ ready regel aus =>
          obtain ⟨k, _, current, _⟩ := ready
          have other {c : Kontext} (dispatch : (u.kerne k).laeuft = some c) :
              Ast.Semantik.eintritt ≠ c := by
            intro eq
            rw [← eq] at dispatch
            exact rest.2.2 k dispatch
          have different := other current
          obtain ⟨cores, status⟩ := einheitVon_kontext_erhaelt_impl .x86_64 trivialUnit regel aus
          refine ⟨⟨?_, (trivialUnit_fremder_schritt different regel aus).trans rest.2.1, ?_⟩, ?_, ?_⟩
          · rw [status]; exact rest.1
          · rw [cores]; exact rest.2.2
          · rw [recorded]; exact fun h => nomatch h
          · intro w trace eq
            have same := congrArg Prod.fst (Option.some.inj (recorded.symm.trans eq))
            exact different (SchrittWahl.kontext.inj same).1.symm
        | antwort _ arrives =>
          obtain ⟨a, present, _⟩ := arrives.1.2.2.2.1
          have empty := einheitVon_keine_fragen .x86_64 trivialUnit lauf (m + 1) hu
          rw [empty] at present
          exact (List.not_mem_nil present).elim
        | interrupt _ enters =>
          obtain ⟨_, _, _, _, _, pending, _, _, _, _, _⟩ := enters
          have selected := pending.2.2.2.2
          rw [hwEq] at selected
          cases selected
        | iommu _ => exact (Bool.false_ne_true (by assumption)).elim
        | absturz crash =>
          have impossible := (crashFree (m + 1)).symm.trans crash.1.2
          cases impossible
  have tail (m : Nat) : ∃ u, ρ.zeit.zustand (m + 1) = some u ∧ saved u := by
    induction m with
    | zero =>
      refine ⟨next, hn, status, frame, fun k => ?_⟩
      by_cases hk : k = 0
      · exact hk ▸ absentZero
      · exact absentOther k hk
    | succ m ih =>
      obtain ⟨u, hu, rest⟩ := ih
      obtain ⟨v, hv⟩ := Beobachtung.fragment_zustand_some
        (p := Ast.Semantik.fragment Ast.Category.unit trivialUnit) (plattform := .x86_64) lauf (m + 2)
      exact ⟨v, hv, (advance m hu hv rest).1⟩
  have dispatch : (z.kerne 0).laeuft = some Ast.Semantik.eintritt := by
    rw [bootDispatch, if_pos rfl]
  refine ⟨ρ, z, lauf, hwEq, loaded, dispatch, entryLive, rfl, ⟨id, spur, record⟩, tail, ?_⟩
  intro n
  cases n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [record]; exact fun h => nomatch h
    · intro w trace
      rw [record]; exact fun h => nomatch h
  | succ m =>
    obtain ⟨u, hu, rest⟩ := tail m
    obtain ⟨v, hv, _⟩ := tail (m + 1)
    exact (advance m hu hv rest).2

/-- The accepted empty source unit can lose its entry dispatch on a hardware-fair run. -/
theorem einheitVon_fair_ohne_rueckkehr :
    ∃ (t : Ast.Unit) (H : Katalog.Umgebung) (ρ : Maschine.Lauf (einheitVon .x86_64 t)),
      Annahme.Akzeptiert (einheitVon .x86_64 t) ∧
      Maschine.Laeufe (einheitVon .x86_64 t) H ρ ∧
      Katalog.FairLaeufe (einheitVon .x86_64 t).katalog H ρ.hw ∧
      Maschine.SchedulerFair (einheitVon .x86_64 t) ρ ∧
      ¬ Maschine.VerdraengungKehrtZurueck (einheitVon .x86_64 t) ρ := by
  obtain ⟨ρ, z, lauf, hwEq, loaded, dispatch, live, _, interrupt, tail, _⟩ :=
    trivialUnit_fair_verdraengt
  refine ⟨trivialUnit, HV, ρ, trivialUnit_akzeptiert .x86_64, lauf, hwEq ▸ fairV,
    einheitVon_schedulerFair .x86_64 trivialUnit lauf, ?_⟩
  intro ret
  obtain ⟨n, later, k, v, cut, dispatched⟩ :=
    ret Ast.Semantik.eintritt 0 0 ⟨z, loaded, dispatch, live⟩ interrupt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt later)
  obtain ⟨u, hu, _, _, absent⟩ := tail m
  exact absent k ((Option.some.inj (cut.symm.trans hu)) ▸ dispatched)

open Ast.Semantik in
/-- With the environment fixed, every ideal run matching this fair implementation run hangs
    at the initial entry. Hardware fairness alone cannot establish progress for accepted source. -/
theorem fairSim_gleiche_umgebung_widerlegt :
    ∃ (t : Ast.Unit) (H : Umgebung) (ρ : Maschine.Lauf (einheitVon .x86_64 t)),
      zugelassen .x86_64 Ast.Category.unit t ∧ Annahme.Akzeptiert (einheitVon .x86_64 t) ∧
      Maschine.Laeufe (einheitVon .x86_64 t) H ρ ∧ FairLaeufe (einheitVon .x86_64 t).katalog H ρ.hw ∧
      ∀ η, η.umgebung = H → Maschine.I.Sim (einheitVon .x86_64 t) ρ η →
        Maschine.I.Haengt (einheitVon .x86_64 t) ρ η eintritt := by
  obtain ⟨ρ, z, lauf, hwEq, loaded, dispatch, live, head, _, tail, trace⟩ :=
    trivialUnit_fair_verdraengt
  refine ⟨trivialUnit, HV, ρ, trivialUnit_zugelassen .x86_64, trivialUnit_akzeptiert .x86_64, lauf,
    hwEq ▸ fairV, ?_⟩
  rintro η env ⟨_, matched, _⟩
  have initial := einheitVon_zustand_gleich .x86_64 trivialUnit matched 0 z loaded
  have saved (n : Nat) : (η.zeit.zustand n).status eintritt = z.status eintritt ∧
      (η.zeit.zustand n).lokal eintritt = z.lokal eintritt := by
    cases n with
    | zero => rw [← initial]; exact ⟨rfl, rfl⟩
    | succ m =>
      obtain ⟨u, hu, status, frame, _⟩ := tail m
      rw [← einheitVon_zustand_gleich .x86_64 trivialUnit matched (m + 1) u hu]
      exact ⟨status, frame⟩
  have headAt (n : Nat) :
      (einheitVon .x86_64 trivialUnit).system.kopf (η.zeit.zustand n) eintritt =
        some (.starte mainName) := (kopf_kontextgleich (saved n).1 (saved n).2).trans head
  have eventMatched {n event} (atCut : η.zeit.spur n = some event) :
      ρ.zeit.spur n = some event := by
    have h := matched.spur n
    rw [atCut] at h
    generalize ρ.zeit.spur n = upstream at h ⊢
    cases h <;> rfl
  refine ⟨?_, 0, .starte mainName, ⟨⟨0, initial ▸ dispatch⟩, ?_⟩, Or.inl ?_⟩
  · rw [env, hwEq]
    exact fairV
  · intro n _
    refine ⟨headAt n, (saved n).1.trans live, ?_⟩
    rintro (⟨w, spur, step⟩ | crash | ⟨e, exit⟩)
    · exact (trace n).2 w spur (eventMatched step)
    · exact (trace n).1 (eventMatched crash)
    · rw [(saved (n + 1)).1, live] at exit
      cases exit
  · intro n _
    let b : Befehl := .starte mainName
    let s := η.zeit.zustand n
    refine ⟨(), [b.plan (s.lokal eintritt) 0], b.nach eintritt s, b, headAt n, ?_⟩
    exact (b.ideal_privat (Or.inr (Or.inl rfl)) eintritt s () _ _).2 ⟨rfl, rfl⟩

end Gabbro.Core.Ziel.Korrektheit
