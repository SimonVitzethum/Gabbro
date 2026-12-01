/-
  File:      Core/Beobachtung/Wahrscheinlichkeit/Hebung/ReplayZiehung.lean
  Subject:   A non-constant draw replay with real arrival steps and a nonempty prefix.

  The idle bundle proves the pinned lift only vacuously. Here one admitted marked
  exchange arrival is installed as a real implementation step; the replay selects it
  exactly for bands whose draw index is zero and pauses otherwise. The replay is
  causal over these real steps and its draw prefix is nonempty. The general lift over
  every unit, scheduler, draw cut and admissible start stays open and is named at
  the end of this file.
-/
module

public import Core.Beobachtung.Wahrscheinlichkeit.Hebung.BuendelUnterZulStart
public import Core.Beobachtung.Wahrscheinlichkeit.Hebung.Teilbuendel
public import Core.Beobachtung.Wahrscheinlichkeit.Hebung.MehrSchnitt
public import Core.Annahme.Annahme

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Katalog Gabbro.Core.Maschine

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]

/-- Hardware input with one delivery at the draw cut and nothing else. -/
def drawAngebot (t : Nat) (endpunkt : Endpunkt) : Nat → Gelegenheit
  | i => if i = t then
      ⟨none, fun _ => false, [], fun e => decide (e = endpunkt), false, false, 0⟩
    else
      ⟨none, fun _ => false, [], fun _ => false, false, false, 0⟩

/-- A hardware history carrying one delivery cut and an arbitrary outside policy. -/
def drawHwlauf (t : Nat) (endpunkt : Endpunkt) (politik : AussenPolitik) : HwLauf :=
  ⟨drawAngebot t endpunkt, politik, fun _ => false⟩

/-- The draw history is row-conformant when the delivered endpoint is selected. -/
theorem drawHwlauf_konform {k : Katalog} {h : Umgebung} (t : Nat) (endpunkt : Endpunkt)
    (selected : k.enthaelt (.endpoint endpunkt)) (politik : AussenPolitik)
    (gleich : politik = h.politik) : (drawHwlauf t endpunkt politik).konform k h := by
  refine ⟨gleich, fun i => ?_⟩
  unfold drawHwlauf drawAngebot
  by_cases hit : i = t
  · simp only [hit, if_true]
    constructor
    · intro c hc
      cases hc
    constructor
    · intro c hc
      cases hc
    constructor
    · intro signal mem
      cases mem
    constructor
    · intro e he
      change decide (e = endpunkt) = true at he
      rw [decide_eq_true_eq] at he
      subst he
      exact Or.inl selected
    · intro offer
      cases offer with
      | inl medium => cases medium
      | inr crash => cases crash
  · simp only [hit, if_false]
    constructor
    · intro c hc
      cases hc
    constructor
    · intro c hc
      cases hc
    constructor
    · intro signal mem
      cases mem
    constructor
    · intro e he
      simp only [Bool.false_eq_true] at he
    · intro offer
      cases offer with
      | inl medium => cases medium
      | inr crash => cases crash

/-- A cut of a history with only idle offers admits no implementation step. -/
theorem leerAngebot_keinSchritt
    (E : Maschine.Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (hw : HwLauf) (t : Nat)
    (leer : hw.angebot t = ⟨none, fun _ => false, [], fun _ => false, false, false, 0⟩)
    (keinIommu : hw.iommuGelegenheit t = false)
    (s : Zustand L Ort Wert Raum Lok Grund)
    (schritt : SchrittWahl Wahl × SchrittSpur Ort Wert)
    (s' : Zustand L Ort Wert Raum Lok Grund) :
    ¬ ImplSchritt E.einrichtung E.system E.katalog hw t s schritt s' := by
  intro step
  cases step with
  | kontext _ bereit _ _ =>
      obtain ⟨core, opp, _, _⟩ := bereit
      unfold HwLauf.gelegenheit at opp
      rw [leer] at opp
      change none = some core at opp
      cases opp
  | antwort _ arrival =>
      have offered := arrival.1
      have erlaubt := offered.2.1
      have delivery := erlaubt.1
      rw [offered.1] at delivery
      rw [leer] at delivery
      change false = true at delivery
      cases delivery
  | interrupt _ delivery =>
      obtain ⟨core, _, _, _, offer, _, _, _, _, _, _⟩ := delivery
      rw [leer] at offer
      change false = true at offer
      cases offer
  | absturz crash =>
      have offer := crash.1
      have angebot := offer.2
      rw [leer] at angebot
      change false = true at angebot
      cases angebot
  | iommu dma =>
      have angebot := dma.1
      unfold HwLauf.iommuAngeboten at angebot
      have letzte : hw.iommuGelegenheit t = true := angebot.2.2.2.2.2.2
      rw [keinIommu] at letzte
      cases letzte

/-- An idle cut of a concrete step relation, lifted to the state option of a time run. -/
theorem leerLauffolge_keinSchritt
    (E : Maschine.Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (hw : HwLauf) (t : Nat)
    (leer : hw.angebot t = ⟨none, fun _ => false, [], fun _ => false, false, false, 0⟩)
    (keinIommu : hw.iommuGelegenheit t = false)
    (s : Zustand L Ort Wert Raum Lok Grund) :
    KeinSchritt (Lauffolge E hw) t (some s) := by
  intro event next step
  cases step with
  | schritt impl =>
      exact leerAngebot_keinSchritt E hw t leer keinIommu s event _ impl

/-- A bundle with a real draw step exists: its replay is non-constant, has a nonempty
    marked-answer prefix, is causal over the real steps, and follows the scheduler
    wherever a context choice is recorded. The scheduler clause is discharged here
    because the real step is an arrival, not a context step; a replay with a real
    context choice following the scheduler is the open remainder. -/
theorem drawReplay_erfuellbar :
    ∃ (E : Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit) (h : Umgebung)
      (B : Zufallsbindung) (S : Scheduler) (hb : Hebebuendel B S E h),
      (∃ band t, praefixAntworten B (hb.replay band) t ≠ []) ∧
      (∃ b₁ b₂ : Band, hb.replay b₁ ≠ hb.replay b₂) := by
  let E0 : Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit := Annahme.trivialeEinheit
  let k : Katalog := Plattform.x86_64.katalog
  let B : Zufallsbindung := ⟨muenzQuelle, .cProcess, []⟩
  let code : Fin B.quelle.anz → List UInt8 := fun v => if v.val = 0 then [] else [1]
  let obj : Objekt := ⟨.cProcess, 1⟩
  let handle : Handle := ⟨0, ⟨obj, 0⟩, [.invoke]⟩
  let q : FrageEreignis := ⟨0, 0, 0, ⟨.cProcess, handle, [], .exchange []⟩⟩
  let start0 : AussenStart := ⟨0, fun _ => none, [], fun _ => none, AussenSicht.leer⟩
  let daten := E0.startdaten start0
  let basis : Zustand Unit Unit Unit Unit Unit Unit :=
    Zustand.start daten.lokal daten.status daten.kerne daten.rechte
      E0.einrichtung.initial (PersistZustand.leer (E0.startmedium start0))
  let s : Zustand Unit Unit Unit Unit Unit Unit := basis.frage q
  let snapshot : AussenSicht := { AussenSicht.leer with
    objects := Function.update AussenSicht.leer.objects obj ⟨0, true, true, [], fun _ => 0⟩
    channels := fun ep i => if ep = .cProcess ∧ i = 0 then some handle else none }
  let hbase : Umgebung := Umgebung.referenz k 1 (fun _ _ => snapshot)
  let hwbase : HwLauf := drawHwlauf 1 q.question.endpoint hbase.politik
  have selected : k.enthaelt (.endpoint q.question.endpoint) := by
    change Plattform.x86_64.katalog.enthaelt (.endpoint .cProcess)
    change Zeile.endpoint .cProcess ∈ Plattform.x86_64.zeilen
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hwkonform : hwbase.konform k hbase :=
    drawHwlauf_konform 1 q.question.endpoint selected hbase.politik rfl
  have zeile : ZufallszeileZugelassen k B := by
    change Zeile.zufall 0 ∈ Plattform.x86_64.zeilen
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    exact List.mem_cons_self
  have marker : Zufallsfrage B q.question := rfl
  have pending : q ∈ s.fragen := by
    change q ∈ basis.fragen ++ [q]
    simp only [List.mem_append, List.mem_singleton, or_true]
  have einmal : ∀ e ∈ s.antworten, e.questionInstance ≠ q.questionInstance := by
    intro e mem
    simp only [s, basis, Zustand.start, Zustand.frage, List.not_mem_nil] at mem
  have delivery : (hwbase.angebot 1).delivery q.question.endpoint = true := by
    change decide (q.question.endpoint = .cProcess) = true
    simp only [q, decide_true]
  have supported : k.plattform.operationAngeboten q.question = true := rfl
  have valid : q.question.zugriffe.all
      ((hbase.politik.sicht 1 s.verlauf).gueltig q.question.endpoint) = true := by
    simp only [hbase, Umgebung.referenz, snapshot, q, Frage.zugriffe, List.all_cons,
      AussenOperation.required, AussenSicht.gueltig, handle, obj, AussenSicht.herkunft,
      Function.update_self, ↓reduceIte, and_self, BEq.rfl, List.mem_singleton,
      decide_true, Bool.and_self, List.all_nil]
  have ready : ((hbase.politik.sicht 1 s.verlauf).objects q.question.objekt).ready = true := by
    simp only [hbase, Umgebung.referenz, snapshot, Function.update_self, q, Frage.objekt,
      handle, obj]
  let baseBand : Band := fun _ _ => 0
  let index0 : Fin (1 + 1) := 0
  let body : List UInt8 := code (Ziehung B.quelle baseBand index0)
  let h' : Umgebung := austauschUmgebung k (Umgebung.referenz k 1 (fun _ _ => snapshot)) 1 q.question.objekt body
  let run' : HwLauf := { hwbase with politik := h'.politik }
  obtain ⟨a, spur, s', hardware', konform', _, zu, schritt, reply⟩ :=
    zufallsAnkunft (e := E0.einrichtung)
      (Umgebung.referenz_hardware k 1 (fun _ _ => snapshot)
        (Plattform.katalog_wohlgeformt _) (by decide)) hwkonform
      ⟨zeile, zufallGesetz_nationaleMuenze _⟩ q marker pending (Nat.le_refl _) (Nat.zero_le _)
      einmal delivery supported valid ready
      Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig code baseBand index0
  have keinAbsturz : (run'.angebot 1).crash = false := by
    simp only [run', hwbase, drawHwlauf, drawAngebot, if_pos rfl, if_true]
  have impl : ImplSchritt E0.einrichtung E0.system k run' 1 s
      (SchrittWahl.antwort (Wahl := Unit) a, spur) s' :=
    ImplSchritt.antwort keinAbsturz schritt
  have haussen : spur.aussen = [Ereignis.antwort a] := (AntwortSchritt.ankunft (e := E0.einrichtung) schritt).1
  have hfrag : istZufallsfrage B a.question = true := by
    rw [← zu.2.2.2]
    exact marker
  let E' : Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
    { E0 with laden := fun _ _ => some s }
  have image : E'.bild.gueltig k.plattform.ziel := by
    exact ⟨List.Mem.head _, (fun _ _ h => nomatch h), fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨start, zul, regionen⟩ := zulStart_leer_erfuellbar hardware' image
  have passt : startRegionVoll E'.schranken.speicher start = false :=
    startRegionVoll_leer _ regionen
  have konf' : run'.konform k h' := by simpa only [run', h', hbase, body, index0] using konform'
  have hw' : Hardware k h' := by simpa only [h', hbase, body, index0] using hardware'
  let hwIdle : HwLauf := idlerHwlauf h'
  have hwIdleKonform : hwIdle.konform k h' := idlerHwlauf_konform E' h' hw'
  let zeitDraw : Zeitlauf (Lauffolge E' run') :=
    { zustand := fun n => match n with | 0 => some s | 1 => some s | _ => some s'
      spur := fun n => match n with
        | 1 => some (SchrittWahl.antwort (Wahl := Unit) a, spur)
        | _ => none
      takt := by
        intro n
        cases n with
        | zero =>
            exact .wartet rfl rfl (leerLauffolge_keinSchritt E' run' 0
              (by simp only [run', hwbase, drawHwlauf, drawAngebot, if_neg (by decide : (0 : Nat) ≠ 1)])
              (by simp only [run', hwbase, drawHwlauf]) s)
        | succ n =>
            cases n with
            | zero => exact .schritt rfl (Lauffolge.schritt impl)
            | succ n =>
                have hne1 : n + 2 ≠ 1 := by omega
                exact .wartet rfl rfl (leerLauffolge_keinSchritt E' run' (n + 2)
                  (by simp only [run', hwbase, drawHwlauf, drawAngebot, if_neg hne1])
                  (by simp only [run', hwbase, drawHwlauf]) s') }
  let zeitIdle : Zeitlauf (Lauffolge E' hwIdle) :=
    { zustand := fun _ => some s
      spur := fun _ => none
      takt := fun t => .wartet rfl rfl
        (leerLauffolge_keinSchritt E' hwIdle t (by rfl) (by rfl) s) }
  have zs0 : zeitDraw.spur 0 = none := rfl
  have zs1 : zeitDraw.spur 1 = some (SchrittWahl.antwort (Wahl := Unit) a, spur) := rfl
  have zs2 : ∀ i : Nat, zeitDraw.spur (i + 2) = none := by intro i; rfl
  have zsi : ∀ t : Nat, zeitIdle.spur t = none := by intro t; rfl
  let replay : Band → Maschine.Lauf E' := fun band =>
    if band B.quelle.id 0 = 0 then ⟨start, run', zeitDraw⟩ else ⟨start, hwIdle, zeitIdle⟩
  have repDraw : ∀ b : Band, b B.quelle.id 0 = 0 →
      replay b = (⟨start, run', zeitDraw⟩ : Maschine.Lauf E') := by
    intro b hb
    simp only [replay, if_pos hb]
  have repIdle : ∀ b : Band, b B.quelle.id 0 ≠ 0 →
      replay b = (⟨start, hwIdle, zeitIdle⟩ : Maschine.Lauf E') := by
    intro b hb
    simp only [replay, if_neg hb]
  let S : Scheduler := ⟨fun _ _ => 0⟩
  have zulaessig : ∀ band, Maschine.Laeufe E' h' (replay band) := by
    intro band
    by_cases hb : band B.quelle.id 0 = 0
    · simp only [replay, if_pos hb]
      exact ⟨hw', konf', zul, rfl, passt⟩
    · simp only [replay, if_neg hb]
      exact ⟨hw', hwIdleKonform, zul, rfl, passt⟩
  have kausal : KausalReplay replay := by
    intro b1 b2 t hband t' ht'
    have hbband : (b1 B.quelle.id 0 = 0) ↔ (b2 B.quelle.id 0 = 0) := by
      cases t with
      | zero => cases ht'
      | succ t =>
          constructor
          · intro h
            rw [← hband B.quelle.id 0 (Nat.succ_pos t)]
            exact h
          · intro h
            rw [hband B.quelle.id 0 (Nat.succ_pos t)]
            exact h
    by_cases hb1 : b1 B.quelle.id 0 = 0
    · have hb2 : b2 B.quelle.id 0 = 0 := hbband.1 hb1
      have gl : replay b1 = replay b2 := by simp only [replay, if_pos hb1, if_pos hb2]
      rw [gl]
      exact ⟨rfl, rfl⟩
    · have hb2 : b2 B.quelle.id 0 ≠ 0 := fun h => hb1 (hbband.2 h)
      have gl : replay b1 = replay b2 := by simp only [replay, if_neg hb1, if_neg hb2]
      rw [gl]
      exact ⟨rfl, rfl⟩
  have folgt : ∀ (band : Band) (t : Nat) (c : Kontext) (w : Unit)
      (sp : SchrittSpur Unit Unit),
      (replay band).zeit.spur t = some (SchrittWahl.kontext c w, sp) →
        S.waehle t (band.sicht t) = c.nummer ∨
          Maschine.KeinSchritt (Maschine.Lauffolge E' (replay band).hw) t
            ((replay band).zeit.zustand t) := by
    intro band t c w sp folge
    by_cases hb : band B.quelle.id 0 = 0
    · rw [repDraw band hb] at folge
      cases t with
      | zero => rw [zs0] at folge; cases folge
      | succ t =>
          cases t with
          | zero => rw [zs1] at folge; cases folge
          | succ t => rw [zs2 t] at folge; cases folge
    · rw [repIdle band hb] at folge
      rw [zsi t] at folge
      cases folge
  have ziehungen : ∀ (band : Band) (t : Nat) (a' : AntwortEreignis),
      a' ∈ praefixAntworten B (replay band) t →
        ∃ body : List UInt8,
          a'.reply = ⟨a'.reply.origin, a'.reply.checkedObjects,
            .ok (.exchanged B.kennung body)⟩ := by
    intro band t a' mem
    by_cases hb : band B.quelle.id 0 = 0
    · rw [repDraw band hb] at mem
      rw [praefixAntworten, List.mem_flatMap] at mem
      obtain ⟨i, _, hit⟩ := mem
      cases i with
      | zero => rw [zs0] at hit; cases hit
      | succ i =>
          cases i with
          | zero =>
              rw [zs1] at hit
              simp only [haussen, List.filterMap_cons, List.filterMap_nil, hfrag, ↓reduceIte, List.mem_singleton] at hit
              subst a'
              refine ⟨body, ?_⟩
              have hres := congrArg Antwort.result reply
              cases hrep : a.reply with
              | mk origin checked result =>
                  have hr : result = .ok (.exchanged B.kennung body) := by simpa only [hrep, body] using hres
                  rw [hr]
          | succ i => rw [zs2 i] at hit; cases hit
    · rw [repIdle band hb] at mem
      rw [praefixAntworten, List.mem_flatMap] at mem
      obtain ⟨i, _, hit⟩ := mem
      rw [zsi i] at hit
      cases hit
  let mass := massBuendel_erfuellbar B
  let hb : Hebebuendel B S E' h' :=
    { mu := mass.mu
      replay := replay
      istWMass := mass.istWMass
      massErhalt := mass.massErhalt
      replayZulaessig := zulaessig
      replayKausal := kausal
      replayFolgtScheduler := folgt
      replayZiehungen := ziehungen }
  refine ⟨E', h', B, S, hb, ?_, ?_⟩
  · refine ⟨baseBand, 2, ?_⟩
    have hmem : a ∈ praefixAntworten B (hb.replay baseBand) 2 := by
      change a ∈ praefixAntworten B (replay baseBand) 2
      rw [repDraw baseBand rfl]
      rw [praefixAntworten, List.mem_flatMap]
      refine ⟨1, List.mem_map.mpr ⟨(1 : Fin 2), List.mem_finRange 1, rfl⟩, ?_⟩
      rw [zs1]
      simp only [haussen, List.filterMap_cons, List.filterMap_nil, hfrag, ↓reduceIte, List.mem_singleton]
    intro empty
    rw [empty] at hmem
    cases hmem
  · refine ⟨baseBand, (fun _ _ => 1 : Band), ?_⟩
    intro eq
    have hbrep : hb.replay = replay := rfl
    rw [hbrep] at eq
    have hs := congrArg (fun ρ : Maschine.Lauf E' => ρ.zeit.spur 1) eq
    rw [repDraw baseBand rfl] at hs
    have hne : (fun _ _ => 1 : Band) B.quelle.id 0 ≠ 0 := by decide
    rw [repIdle (fun _ _ => 1 : Band) hne] at hs
    rw [zs1] at hs
    rw [zsi 1] at hs
    cases hs

/- OPEN REMAINDER (precise). The pinned general lift asks for one bundle for every unit,
   hardware row, random row and admissible start, with a replay following the scheduler at
   real context choices and consuming the band draw at every draw cut in trace order. What
   is proved here is the degenerate idle bundle (`BuendelUnterZulStart`), the recursion over
   cuts with causal draw-count conservation (`Teilbuendel.kausalReplay_ausPraefixSchritt`,
   `MehrSchnitt.schnittIndex_stimmtÜberein`), and one concrete non-constant replay with a
   real marked arrival at a single cut. Three gaps remain, each with its own name and shape:

   1. Scheduler-following context step. `drawReplay_erfuellbar.folgt` is discharged because
      the only real step is an arrival; no replay here contains a `.kontext` choice. To close:
      manufacture an admitted `ImplSchritt.kontext` whose `FuehrtAus ... .frage q` installs
      the pending exchange and whose context equals `S.waehle t (band.sicht t)`, then apply
      `Teilbuendel.drawFreierPraefixSchritt` at that cut.
   2. Band-dependent exchange body under one fixed environment. `Hebebuendel` is indexed by
      one `h`, and `Laeufe` pins `ρ.hw.politik = h.politik`, while `AussenPolitik` has no band
      argument. Hence a replay with different bodies for different bands cannot be admitted
      under a single `h`; the concrete bundle uses the constant code and one draw value and
      pauses on every other band. Closing this needs a machine-level draw construct whose
      answer is the band draw (not a policy rewrite); it is a model change, not a lemma.
   3. Recursion over all cuts. `Teilbuendel.kausalReplay_ausPraefixSchritt` proves causality
      of a replay whose cuts are driven by `F` (draw) and `G` (draw-free), but no constructed
      replay is yet shown to satisfy its `hfolgt` premise at every cut of a general program.
      That construction, together with (1) and (2), is the remaining Ionescu-Tulcea lift.

   No claim is made that the general lift is proved. -/

end Gabbro.Core.Beobachtung
