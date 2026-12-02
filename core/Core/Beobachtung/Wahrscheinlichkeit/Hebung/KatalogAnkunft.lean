/-
  File:      Core/Beobachtung/Wahrscheinlichkeit/Hebung/KatalogAnkunft.lean
  Subject:   Random answers at the atomic catalogue and machine arrival boundary.
-/
module

public import Core.Beobachtung.Wahrscheinlichkeit.Hebung.ZiehungsMass

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Katalog Gabbro.Core.Maschine

private theorem zufallsfrage_exchange {B : Zufallsbindung} {q : Frage} (frage : Zufallsfrage B q) :
    ∃ tag, q.operation = .exchange tag := by
  cases operation : q.operation
  all_goals first
    | exact ⟨_, rfl⟩
    | simp only [Zufallsfrage, istZufallsfrage, operation, Bool.false_eq_true] at frage

/-- A marked exchange cannot commit the register result used by the original replay encoding. -/
theorem ziehungsAntwort_nichtZulaessig {B : Zufallsbindung} {k : Katalog} {s : AussenSicht}
    {q : Frage} (frage : Zufallsfrage B q) (origin : Herkunft) (wert : Nat) :
    ¬ k.zulaessig s q (ZiehungsAntwort origin wert) := by
  obtain ⟨tag, operation⟩ := zufallsfrage_exchange frage
  intro erlaubt
  have atom := erlaubt.2
  unfold atomar at atom
  split at atom
  · cases congrArg Antwort.result (Entscheidung.antwort.inj atom)
  split at atom
  · cases congrArg Antwort.result (Entscheidung.antwort.inj atom)
  split at atom
  · cases atom
  have result := congrArg Antwort.result (Entscheidung.antwort.inj atom)
  change (if (s.objects q.handle.origin.object).ready then s.erfolg k.plattform q
    else .error .unavailable) = .ok (.register wert) at result
  split at result
  · simp only [AussenSicht.erfolg, operation] at result
    cases result
  · cases result

variable {L Ort Wert Raum Lok Grund Bedingung : Type}
variable {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
variable {k : Katalog} {h : Umgebung} {run : HwLauf} {t : Nat} {a : AntwortEreignis}
variable {s s' : Zustand L Ort Wert Raum Lok Grund} {spur : SchrittSpur Ort Wert}

/-- A conforming arrival through a fixing row cannot carry the original replay encoding,
    even when the question is pending. Other outside software answers unbounded events:
    its arrivals may carry any value of the declared type. -/
theorem antwortSchritt_keineZiehungsAntwort (hardware : Hardware k h) (konform : run.konform k h)
    (schritt : AntwortSchritt e k run t a s spur s') (frage : Zufallsfrage B a.question)
    (fixiert : wirdFixiert k a.question)
    (wert : Nat) : a.reply ≠ ZiehungsAntwort a.reply.origin wert := by
  intro gleich
  have erlaubt := schritt.1.zulaessig hardware konform fixiert
  rw [gleich] at erlaubt
  exact ziehungsAntwort_nichtZulaessig frage _ wert erlaubt

/-- The restriction is load-bearing: a foreign-process arrival may carry the replay
    encoding, since its policy is unconstrained. -/
theorem antwortSchritt_ziehung_moeglich :
    ∃ (q : Frage) (a : Antwort),
      q.endpoint = .cProcess ∧ ¬ wirdFixiert Plattform.x86_64.katalog q ∧
        a.result = .ok (.register 7) := by
  refine ⟨⟨.cProcess, ⟨0, ⟨⟨.cProcess, 0⟩, 0⟩, [.invoke]⟩, [], .exchange []⟩,
    ⟨⟨⟨.cProcess, 0⟩, 0⟩, [], .ok (.register 7)⟩, rfl, ?_, rfl⟩
  exact wirdFixiert_fremdprozess _ _ rfl

/-- Even across different schedules, one fixed environment fixes the entire answer at equal
    cut, history and question. The equality covers data, origin and revalidation footprint. -/
theorem antwortSchritt_gleichePolitik {run₂ : HwLauf} {a₂ : AntwortEreignis}
    {s₂ s₂' : Zustand L Ort Wert Raum Lok Grund} {spur₂ : SchrittSpur Ort Wert}
    (konform : run.konform k h) (konform₂ : run₂.konform k h)
    (schritt : AntwortSchritt e k run t a s spur s')
    (schritt₂ : AntwortSchritt e k run₂ t a₂ s₂ spur₂ s₂')
    (geschichte : s.verlauf = s₂.verlauf) (frage : a.question = a₂.question) : a.reply = a₂.reply := by
  have erste := schritt.1.2.1.2
  have zweite := schritt₂.1.2.1.2
  rw [schritt.1.1, konform.1, geschichte, frage] at erste
  rw [schritt₂.1.1, konform₂.1] at zweite
  exact Entscheidung.antwort.inj (erste.symm.trans zweite)

section Replay

variable {Wahl Form : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form}

private theorem fuehrtAus_keineAntwort {c u aktion sperren aussen v}
    (protokoll : FuehrtAus e t c s u aktion sperren aussen v) : Ereignis.antwort a ∉ aussen := by
  intro mem
  cases protokoll <;> simp only [List.not_mem_nil, List.mem_singleton, reduceCtorEq] at mem

private theorem takt_antwortAnkunft
    {vorher nachher : Option (Zustand L Ort Wert Raum Lok Grund)}
    {label : SchrittWahl Wahl × SchrittSpur Ort Wert}
    (takt : Takt (Lauffolge E run) (KeinSchritt (Lauffolge E run)) t vorher (some label) nachher)
    (mem : Ereignis.antwort a ∈ label.2.aussen) :
    ∃ s s', AntwortSchritt E.einrichtung E.katalog run t a s label.2 s' := by
  cases takt with
  | wartet eq _ _ => cases eq
  | schritt eq schritt =>
    cases Option.some.inj eq
    cases schritt with
    | schritt impl =>
      cases impl with
      | kontext _ _ _ aus =>
        obtain ⟨_, _, _, _, protokoll, _, _⟩ := aus
        exact (fuehrtAus_keineAntwort protokoll mem).elim
      | antwort _ ankunft =>
        rw [ankunft.2.1, List.mem_singleton] at mem
        cases Ereignis.antwort.inj mem
        exact ⟨_, _, ankunft⟩
      | interrupt _ ankunft =>
        obtain ⟨_, _, _, _, _, _, _, _, trace, _, _⟩ := ankunft
        rw [trace, List.mem_singleton] at mem
        cases mem
      | absturz crash =>
        rw [crash.2.1] at mem
        simp only [absturzSpur, List.mem_singleton, reduceCtorEq] at mem
      | iommu dma =>
        rw [dma.aussen] at mem
        exact (List.not_mem_nil mem).elim

/- The old claim that every bundle's marked reply prefix is empty is deliberately not kept.
   It followed only from the register encoding of `ZiehungsAntwort`, which is refused at
   every admitted arrival (`antwortSchritt_keineZiehungsAntwort`). With the exchanged form
   of `Hebebuendel.replayZiehungen` the prefix can be nonempty: `Teilbuendel` builds a real
   draw answer step and `ReplayZiehung` constructs a bundle whose prefix contains it. The
   helper `takt_antwortAnkunft` above still recovers the arrival behind a trace answer and
   is used there. -/
end Replay

/-- Replace only the body of the selected object in the commit snapshot. -/
@[expose] def austauschSicht (basis : AussenSicht) (objekt : Objekt) (body : List UInt8) : AussenSicht :=
  let neu : ObjektSicht := { (basis.objects objekt) with body := body }
  { basis with objects := Function.update basis.objects objekt neu }

/-- Install an exchange response in one object's body at one commit cut. The policy still commits
    all questions against the same complete snapshot at that cut. Other cuts retain the base policy. -/
def austauschUmgebung (k : Katalog) (h : Umgebung) (t : Nat) (objekt : Objekt)
    (body : List UInt8) : Umgebung :=
  let sicht := fun u verlauf =>
    let basis := h.politik.sicht u verlauf
    if u = t then austauschSicht basis objekt body else basis
  let antwort := fun u verlauf q =>
    if u = t then atomar k.plattform (sicht u verlauf) q else h.politik.antwort u verlauf q
  { h with politik := { h.politik with sicht := sicht, antwort := antwort } }

/-- The draw policy uses the adjusted commit snapshot only at the draw cut. -/
theorem austauschUmgebung_antwort (k : Katalog) (h : Umgebung) (t u : Nat) (objekt : Objekt)
    (body : List UInt8) (history : AussenVerlauf) (q : Frage) :
    (austauschUmgebung k h t objekt body).politik.antwort u history q =
      if u = t then atomar k.plattform (austauschSicht (h.politik.sicht u history) objekt body) q
      else h.politik.antwort u history q := by
  by_cases cut : u = t
  · simp only [austauschUmgebung, if_pos cut]
  · simp only [austauschUmgebung, if_neg cut]

theorem austauschUmgebung_hardware (hardware : Hardware k h) (t : Nat) (objekt : Objekt)
    (body : List UInt8) : Hardware k (austauschUmgebung k h t objekt body) := by
  refine { hardware with antwort := ?_ }
  intro u verlauf q selected
  unfold austauschUmgebung
  by_cases cut : u = t
  · simp only [ite_eq_left cut]
  · simpa only [ite_eq_right cut] using hardware.antwort u verlauf q selected

/-- A draw becomes an ordinary machine arrival at a pending exchange. Only the targeted object's
    body changes in the commit snapshot. The catalogue computes origin and the entire revalidation
    footprint, and the machine still appends its usual RC11 event. The schedule is reused verbatim.
    The draw index is already visible at the end of this cut. -/
theorem zufallsAnkunft {B : Zufallsbindung} (hardware : Hardware k h) (konform : run.konform k h)
    (zeile : ZufallszeileZugelassen k B ∧ zufallGesetz k.plattform B.quelle.id = some B.quelle)
    (q : FrageEreignis) (frage : Zufallsfrage B q.question)
    (pending : q ∈ s.fragen) (epoche : s.epoche ≤ q.cut) (gestellt : q.cut ≤ t)
    (einmal : ∀ a ∈ s.antworten, a.questionInstance ≠ q.questionInstance)
    (delivery : (run.angebot t).delivery q.question.endpoint = true)
    (supported : k.plattform.operationAngeboten q.question = true)
    (valid : q.question.zugriffe.all ((h.politik.sicht t s.verlauf).gueltig q.question.endpoint) = true)
    (ready : ((h.politik.sicht t s.verlauf).objects q.question.objekt).ready = true)
    (konsistent : s.graph.graph.Konsistent) (vollstaendig : s.graph.graph.Vollstaendig)
    (code : Fin B.quelle.anz → List UInt8) (band : Band) (index : Fin (t + 1)) :
    let body := code (Ziehung B.quelle band index)
    let h' := austauschUmgebung k h t q.question.objekt body
    let run' := { run with politik := h'.politik }
    let sicht := h'.politik.sicht t s.verlauf
    ∃ a spur s', Hardware k h' ∧ run'.konform k h' ∧
      (ZufallszeileZugelassen k B ∧ zufallGesetz k.plattform B.quelle.id = some B.quelle) ∧ a.zu q ∧
      AntwortSchritt e k run' t a s spur s' ∧
      a.reply = ⟨sicht.herkunft q.question.objekt,
        q.question.zugriffe.map (fun z => sicht.herkunft z.handle.origin.object),
        .ok (.exchanged B.kennung body)⟩ := by
  dsimp only
  let body := code (Ziehung B.quelle band index)
  let h' := austauschUmgebung k h t q.question.objekt body
  let run' := { run with politik := h'.politik }
  let basis := h.politik.sicht t s.verlauf
  let sicht := h'.politik.sicht t s.verlauf
  obtain ⟨tag, operation⟩ := zufallsfrage_exchange frage
  have marke : tag = B.kennung := by
    simp only [Zufallsfrage, istZufallsfrage, operation, Bool.and_eq_true, beq_iff_eq] at frage
    exact frage.2
  have selected : k.enthaelt (.endpoint q.question.endpoint) := by
    have disj := (konform.2 t).2.2.2.1 _ delivery
    rcases disj with h | ⟨eq, _⟩
    · exact h
    · exfalso
      obtain ⟨tag, operation⟩ := zufallsfrage_exchange frage
      have hfalse : k.plattform.operationAngeboten q.question = false := by
        simp only [Plattform.operationAngeboten, eq, operation]
      rw [hfalse] at supported
      exact Bool.false_ne_true supported
  have sichtbar : sicht = austauschSicht basis q.question.objekt body := by
    simp only [sicht, h', austauschUmgebung, ite_true, basis]
  have objekt (o : Objekt) : (sicht.objects o).generation = (basis.objects o).generation ∧
      (sicht.objects o).alive = (basis.objects o).alive := by
    rw [sichtbar, austauschSicht]
    by_cases gleich : o = q.question.objekt
    · subst o
      simp only [Function.update_self, and_self]
    · simp only [Function.update_of_ne gleich, and_self]
  have gueltig (z : Zugriff) : sicht.gueltig q.question.endpoint z =
      basis.gueltig q.question.endpoint z := by
    have kanaele : sicht.channels = basis.channels := by
      rw [sichtbar]
      rfl
    simp only [AussenSicht.gueltig, AussenSicht.herkunft, kanaele, (objekt _).1, (objekt _).2]
  have valid' : q.question.zugriffe.all (sicht.gueltig q.question.endpoint) = true := by
    rw [funext gueltig]
    exact valid
  have rdy : (sicht.objects q.question.objekt).ready = true := by
    simpa only [sichtbar, austauschSicht, Function.update_self] using ready
  have antwortBody : (sicht.objects q.question.objekt).body = body := by
    simp only [sichtbar, austauschSicht, Function.update_self]
  let reply : Antwort := ⟨sicht.herkunft q.question.objekt,
    q.question.zugriffe.map (fun z => sicht.herkunft z.handle.origin.object),
    .ok (.exchanged B.kennung body)⟩
  have hw' := austauschUmgebung_hardware hardware t q.question.objekt body
  have commit : run'.politik.antwort t s.verlauf q.question = .antwort reply := by
    have h1 : run'.politik.antwort t s.verlauf q.question =
        (austauschUmgebung k h t q.question.objekt body).politik.antwort t s.verlauf
          q.question := rfl
    rw [h1, austauschUmgebung_antwort, if_pos rfl, ← sichtbar]
    change atomar k.plattform sicht q.question = _
    have wartet : sicht.wartet k.plattform q.question = false := by
      simp only [AussenSicht.wartet, operation]
    have erfolg : sicht.erfolg k.plattform q.question = .ok (.exchanged B.kennung body) := by
      simp only [AussenSicht.erfolg, operation, marke, Frage.objekt] at antwortBody ⊢
      rw [antwortBody]
    change (sicht.objects q.question.handle.origin.object).ready = true at rdy
    simp only [atomar, supported, valid', wartet, rdy, erfolg, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, reply, Frage.objekt]
  let a : AntwortEreignis := ⟨t, q.context, q.questionInstance, q.question, reply⟩
  have zu : a.zu q := ⟨gestellt, rfl, rfl, rfl⟩
  have offered : s.AntwortAngeboten k run' t a :=
    ⟨rfl, ⟨delivery, commit⟩, selected, ⟨q, pending, epoche, zu⟩, einmal⟩
  let label := aussenEtikett e (.antwort a)
  obtain ⟨g', schritt⟩ := Speicher.Zustand.schritt_ohne_lesen konsistent vollstaendig
    (SpeicherAkteur.aussen : SpeicherAkteur Ort) label id
  refine ⟨a, ⟨[(.aussen, label)], [.antwort a]⟩, { s.antwort a with graph := g' },
    hw', ⟨rfl, konform.2⟩, zeile, zu, ?_, rfl⟩
  exact ⟨offered, rfl, .cons (.ohne (Or.inl rfl)) schritt (.nil _), rfl⟩

/-- Both outcomes of the platform coin have mass `1/2` and give real arrivals at the same
    pending exchange and cut. Each answer carries the current origin and the checked handle. -/
theorem zufallsAnkunft_erfuellbar (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    (basis : Zustand L Ort Wert Raum Lok Grund) :
    ∃ (s : Zustand L Ort Wert Raum Lok Grund) (q : FrageEreignis), q ∈ s.fragen ∧
      Zufallsfrage ⟨muenzQuelle, .cProcess, []⟩ q.question ∧
      ∀ bit : Bool,
        let wert : Fin muenzQuelle.anz := ⟨if bit then 1 else 0, by cases bit <;> decide⟩
        let body : List UInt8 := if bit then [1] else []
        bandMass muenzQuelle {band | Ziehung muenzQuelle band 0 = wert} = (2⁻¹ : ENNReal) ∧
        ∀ band : Band, Ziehung muenzQuelle band 0 = wert →
          ∃ h run a spur s', Hardware Plattform.x86_64.katalog h ∧
            run.konform Plattform.x86_64.katalog h ∧ (run.angebot 1).crash = false ∧ a.zu q ∧
            AntwortSchritt e Plattform.x86_64.katalog run 1 a s spur s' ∧
            a.reply = ⟨⟨⟨.cProcess, 1⟩, 0⟩, [⟨⟨.cProcess, 1⟩, 0⟩], .ok (.exchanged [] body)⟩ := by
  let obj : Objekt := ⟨.cProcess, 1⟩
  let handle : Handle := ⟨0, ⟨obj, 0⟩, [.invoke]⟩
  let q : FrageEreignis := ⟨0, 0, 0, ⟨.cProcess, handle, [], .exchange []⟩⟩
  let s := (Zustand.start (L := L) basis.lokal basis.status basis.kerne basis.rechte
    basis.initial basis.persistenz).frage q
  let snapshot : AussenSicht := { AussenSicht.leer with
    objects := Function.update AussenSicht.leer.objects obj ⟨0, true, true, [], fun _ => 0⟩
    channels := fun ep i => if ep = .cProcess ∧ i = 0 then some handle else none }
  let k := Plattform.x86_64.katalog
  let h := Umgebung.referenz k 1 (fun _ _ => snapshot)
  let run := Umgebung.referenzLauf k 1 (fun _ _ => snapshot)
  let B : Zufallsbindung := ⟨muenzQuelle, .cProcess, []⟩
  have fair : FairLaeufe k h run :=
    Umgebung.referenz_fair k 1 _ (Plattform.katalog_wohlgeformt _) (Nat.zero_lt_succ 0)
  have zeile : ZufallszeileZugelassen k B := by
    change Zeile.zufall 0 ∈ Plattform.x86_64.zeilen
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    exact List.mem_cons_self
  have marker : Zufallsfrage B q.question := rfl
  have pending : q ∈ s.fragen := List.mem_cons_self
  have delivery : (run.angebot 1).delivery q.question.endpoint = true := by
    change decide (Zeile.endpoint .cProcess ∈ Plattform.x86_64.zeilen ∨
      (Endpunkt.cProcess = Endpunkt.hosted ∧ Zeile.os ∈ Plattform.x86_64.zeilen)) = true
    apply decide_eq_true
    apply Or.inl
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have valid : q.question.zugriffe.all (snapshot.gueltig .cProcess) = true := by
    simp only [q, Frage.zugriffe, List.all_cons, AussenOperation.required, snapshot,
      AussenSicht.gueltig, handle, obj, AussenSicht.herkunft, Function.update_self,
      ↓reduceIte, and_self, BEq.rfl, List.mem_singleton, decide_true, Bool.and_self, List.all_nil]
  have ready : (snapshot.objects obj).ready = true := by
    simp only [snapshot, Function.update_self]
  refine ⟨s, q, pending, marker, ?_⟩
  intro bit
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [bandMass_ziehung]
    exact PMF.ofFintype_apply muenzSumme _
  · intro band draw
    let code : Fin B.quelle.anz → List UInt8 := fun v => if v.val = 0 then [] else [1]
    obtain ⟨a, spur, s', hw, konform, _, zu, schritt, reply⟩ :=
      zufallsAnkunft fair.hardware fair.konform ⟨zeile, zufallGesetz_nationaleMuenze _⟩
        q marker pending (Nat.le_refl _) (Nat.zero_le _)
        (fun _ mem => (List.not_mem_nil mem).elim) delivery rfl valid ready
        Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig code band 0
    refine ⟨_, _, a, spur, s', hw, konform, rfl, zu, schritt, ?_⟩
    change Ziehung B.quelle band 0 = _ at draw
    have body : code (Ziehung B.quelle band 0) = if bit then [1] else [] := by
      rw [draw]
      cases bit <;> rfl
    change code (Ziehung B.quelle band (0 : Fin 2).val) = _ at body
    rw [reply, body]
    simp only [austauschUmgebung, austauschSicht, ite_true, h, Umgebung.referenz, snapshot, q,
      Frage.objekt, handle, obj,
      Frage.zugriffe, List.map_cons, List.map_nil, AussenSicht.herkunft, Function.update_self, B]

end Gabbro.Core.Beobachtung
