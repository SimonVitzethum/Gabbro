module

public import Core.Linken.OffenSchluss
public import Core.Linken.GegenbeispielVerknuepft
public import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
public import Core.Ast.Semantik.Runtime.Mehrkontext.Kopf

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The guarded statement: `let q = 5 / 2;`. Its elaboration is the four instructions below; the
    division at position two reports the guard use `(5, 2)`. -/
def divStmt : Statement none [] :=
  ⟨[⟨mainName, quotientType (5 : Int) 5 2, false, false, false⟩],
    Stmt.letValue mainName (by decide)
      (Expr.div (Expr.lit 5) (Expr.lit 2) (Or.inl (by decide : (1 : Int) ≤ 2)))⟩

/-- The module carrying the guarded statement. It is a source module, so the plan links; it has
    neither a recorded entry nor a function definition, so it has no entry states. -/
def divModul : Modul :=
  { name := "div", inhalt := .quelle (.statement [] none) divStmt, exporte := [], importe := [] }

/-- The single-module build plan. -/
def divPlan : Bauplan :=
  { module := [divModul], abhaengigkeiten := [], plattform := .x86_64, einstieg := "div" }

/-- The linked fragment's code. -/
theorem divPlan_code : (verknuepfteFragmente divPlan).code =
    [.literal 0 5, .literal 1 2, .teilen 0, .binden mainName 0] := by
  simp [divPlan, verknuepfteFragmente, bindefragmente, divModul, Modul.bindefragment,
    Modul.fragment, Semantik.fragment, divStmt, stmt, expr, Fragment.anhaengen,
    Fragment.mitScope, Fragment.mitGrenzen, Fragment.leer, Fragment.einzel]

/-- The plan passes the declarative link check. -/
theorem divPlan_ok : bauplanOk divPlan = true := by
  decide

/-- The plan is sealed: it has a single (last) module and no static jump. -/
theorem divPlan_abgeschottet : kontrollflussAbgeschottet divPlan = true := by
  decide

/-- The plan links. -/
theorem divPlan_linke : linke divPlan = some (verknuepfteFragmente divPlan) := by
  unfold linke
  rw [if_pos divPlan_ok]

/-- The module's code is the elaborated statement. -/
theorem divModul_code : divModul.fragment.code =
    [.literal 0 5, .literal 1 2, .teilen 0, .binden mainName 0] := by
  simp [divModul, Modul.fragment, Modul.bindefragment, Semantik.fragment, divStmt, stmt,
    expr, Fragment.anhaengen, Fragment.mitScope, Fragment.mitGrenzen, Fragment.einzel]

/-- The module has no recorded entry. -/
theorem divModul_eintritte (c : Kontext) : divModul.fragment.eintritte c = none := by
  simp [divModul, Modul.fragment, Modul.bindefragment, Semantik.fragment, divStmt, stmt,
    expr, Fragment.anhaengen, Fragment.mitScope, Fragment.mitGrenzen, Fragment.einzel]

/-- The linked unit. -/
def E_div : Ast.Semantik.Einheit := (verknuepfteFragmente divPlan).einheit .x86_64

/-- No position of the linked code holds a function definition. -/
theorem divPlan_keinDefiniere (i : Nat) :
    ¬ ∃ ps res glob skip ms calls eff,
      (verknuepfteFragmente divPlan).code[i]? =
        some (.definiere mainName ps res glob skip ms calls eff) := by
  rw [divPlan_code]
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp
      | succ i =>
        cases i with
        | zero => simp
        | succ i => simp [List.getElem?_eq_none]

/-- The module has no entry program counter: neither a recorded entry nor a position behind a
    function definition. -/
theorem divModul_keinEintrittsPc (p : Nat) : ¬ EintrittsPc divModul p := by
  intro h
  rcases h with ⟨c, hc⟩ | ⟨i, name, ps, res, glob, skip, ms, calls, eff, hcode, hp⟩
  · rw [divModul_eintritte c] at hc
    cases hc
  · have hmem : divModul.fragment.code[i]? =
        some (.definiere name ps res glob skip ms calls eff) := hcode
    rw [divModul_code] at hmem
    revert hmem
    generalize name = n
    generalize ps = params
    generalize res = result
    generalize glob = globals
    generalize skip = over
    generalize ms = measure
    generalize calls = sites
    generalize eff = effects
    intro hmem
    cases i with
    | zero => simp at hmem
    | succ i =>
      cases i with
      | zero => simp at hmem
      | succ i =>
        cases i with
        | zero => simp at hmem
        | succ i =>
          cases i with
          | zero => simp at hmem
          | succ i => simp [List.getElem?_eq_none] at hmem

/-- No state is an entry state of the module. -/
theorem divModul_keinEintrittszustand (s : Zustand) : ¬ Eintrittszustand divModul s := by
  rintro ⟨c, p, hp, _⟩
  exact divModul_keinEintrittsPc p hp

/-- The hardware offer of the witness run: core `k` always runs, nothing else happens. -/
def hwAngebotDiv (k : Nat) : Gelegenheit :=
  ⟨some k, fun _ => false, [], fun _ => false, false, false, 0⟩

/-- The hardware history of the witness run. -/
def hwDiv (h : Umgebung) (k : Nat) : HwLauf :=
  ⟨fun _ => hwAngebotDiv k, h.politik, (fun _ => false)⟩

/-- The system head is the code head. -/
theorem system_kopf_div (s : Zustand) (c : Kontext) :
    E_div.system.kopf s c = kopf (verknuepfteFragmente divPlan).code s c := by
  rfl

/-- A head at rest is absent. -/
theorem kopf_ruht_div {s : Zustand} {c : Kontext}
    (h : s.status c = .ruht) : kopf (verknuepfteFragmente divPlan).code s c = none := by
  simp only [kopf, h]

/-- No context steps at a resting head. -/
theorem keinSchritt_ruht_div {c : Kontext} {s : Zustand} {w : PUnit.{1}} {plans : List Plan}
    {u : Zustand} (h : s.status c = .ruht) (step : E_div.system.ISchritt c s w plans u) :
    False := by
  obtain ⟨b, head, _⟩ := step
  rw [system_kopf_div, kopf_ruht_div h] at head
  cases head

/-- The witness hardware is conformant. -/
theorem konformHwDiv (h : Umgebung) (s : AussenStart) (zul : E_div.ZulStart h s)
    (k : Nat) (assigned : s.assignment 0 = some k) :
    (hwDiv h k).konform E_div.katalog h := by
  unfold HwLauf.konform
  refine ⟨rfl, fun i => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro core hc
    cases hc
    exact (zul.2.2.2.1 0 k assigned).2
  · intro core hc
    cases hc
  · intro signal mem
    exact (List.not_mem_nil mem).elim
  · intro e hd
    cases hd
  · intro hmed
    rcases hmed with hmed | hcrash
    · cases hmed
    · cases hcrash

/-- The boot status away from the entry context. -/
theorem boot_status_other_div (s : AussenStart) (c : Kontext) (hne : c ≠ eintritt) :
    ((I.startzustand E_div s).2).status c = .ruht := by
  show (if c = eintritt then Status.laeuft else Status.ruht) = .ruht
  rw [if_neg hne]

/-- The boot status at the entry context. -/
theorem boot_status_entry_div (s : AussenStart) :
    ((I.startzustand E_div s).2).status eintritt = .laeuft := by
  rfl

/-- The boot dispatch runs the entry context on its assigned core. -/
theorem boot_dispatch_div (s : AussenStart) (k : Nat) (assigned : s.assignment 0 = some k) :
    (((I.startzustand E_div s).2).kerne k).laeuft = some eintritt := by
  show (if some k = s.assignment 0 then some eintritt else none) = some eintritt
  rw [assigned]
  exact if_pos rfl

/-- Forcing one ideal step: from local, status and core agreement with a concrete pre-state, the
    run takes the forced step and agrees with the concrete post-state. -/
theorem forceStepDiv (ρ : I.Lauf E_div) (hρ : I.Laeufe E_div ρ)
    (t : Nat) (k : Nat) (b : Befehl) (sPre : Zustand)
    (hNoCrash : (ρ.hw.angebot t).crash = false)
    (hCore : (ρ.hw.angebot t).core = some k)
    (hNoInt : (ρ.hw.angebot t).interrupt = fun _ => false)
    (hNoInts : ∀ i, (ρ.hw.angebot i).interrupts = [])
    (hNoDel : (ρ.hw.angebot t).delivery = fun _ => false)
    (hFrei : ρ.belegt t = none)
    (hEqL : (ρ.zeit.zustand t).lokal = sPre.lokal)
    (hEqS : (ρ.zeit.zustand t).status = sPre.status)
    (hEqK : (ρ.zeit.zustand t).kerne = sPre.kerne)
    (hEqF : (ρ.zeit.zustand t).fragen = sPre.fragen)
    (hEqR : Zustand.regionLive (ρ.zeit.zustand t) = Zustand.regionLive sPre)
    (hHead : kopf (verknuepfteFragmente divPlan).code sPre eintritt = some b)
    (hPriv : b.klasse = .lokal ∨ b.klasse = .ruf)
    (hReady : KannSchreiten ρ.hw t eintritt sPre)
    (hStPre : ∀ c, c ≠ eintritt → sPre.status c = .ruht)
    (hFrPre : sPre.fragen = []) :
    (∃ ev, ρ.zeit.spur t = some ev) ∧
      (ρ.zeit.zustand (t + 1)).lokal = (b.nach eintritt sPre).lokal ∧
      (ρ.zeit.zustand (t + 1)).status = (b.nach eintritt sPre).status ∧
      (ρ.zeit.zustand (t + 1)).kerne = (b.nach eintritt sPre).kerne ∧
      (ρ.zeit.zustand (t + 1)).fragen = [] ∧
      Zustand.regionLive (ρ.zeit.zustand (t + 1)) = Zustand.regionLive (b.nach eintritt sPre) := by
  have hReadyT : KannSchreiten ρ.hw t eintritt (ρ.zeit.zustand t) := by
    obtain ⟨kk, hg, hd, hs⟩ := hReady
    refine ⟨kk, hg, ?_, ?_⟩
    · rw [hEqK]
      exact hd
    · rw [hEqS]
      exact hs
  have headT : kopf (verknuepfteFragmente divPlan).code (ρ.zeit.zustand t) eintritt = some b := by
    simp only [kopf, hEqS, hEqL]
    exact hHead
  have stepT : I.Schritt E_div.einrichtung E_div.system E_div.katalog ρ.hw t
      (ρ.zeit.zustand t) (.kontext eintritt (), ⟨[], []⟩)
      (b.maschinennach t eintritt (ρ.zeit.zustand t) (b.nach eintritt (ρ.zeit.zustand t))) :=
    .kontext hNoCrash hReadyT
      ⟨b, headT, (b.ideal_privat (hPriv.elim Or.inl (Or.inr ∘ Or.inl)) eintritt (ρ.zeit.zustand t) () [_] _).2 ⟨rfl, rfl⟩⟩
      (b.vollzug E_div.einrichtung _ _ _ (hPriv.elim Or.inl (Or.inr ∘ Or.inl)))
  have hsome : ∃ ev, ρ.zeit.spur t = some ev := by
    cases hsp : ρ.zeit.spur t with
    | none =>
      exfalso
      obtain ⟨maxA, _⟩ := (hρ.2.2.2.2).1
      exact (maxA t hsp hFrei _ _ stepT).elim
    | some ev => exact ⟨ev, rfl⟩
  obtain ⟨ev, hev⟩ := hsome
  have htakt := ρ.zeit.takt t
  rw [hev] at htakt
  cases htakt with
  | schritt label step =>
    cases step with
    | kontext _ bereit regel aus =>
      rename_i u0 plan0 spur0 c0 w0 kab0
      by_cases heq : c0 = eintritt
      · subst heq
        obtain ⟨b', head', ideal'⟩ := regel
        have hb' : b' = b := by
          rw [system_kopf_div, headT] at head'
          cases head'
          rfl
        subst b'
        obtain ⟨same, after⟩ :=
          (b.ideal_privat (hPriv.elim Or.inl (Or.inr ∘ Or.inl)) eintritt (ρ.zeit.zustand t) w0 [plan0] u0).1 ideal'
        cases same
        cases after
        obtain ⟨rahmen, _, sperren, v, fuehrt, _, hstate⟩ := aus
        rcases b.plan_privat_aktion (hPriv.elim Or.inl (Or.inr ∘ Or.inl)) ((ρ.zeit.zustand t).lokal eintritt) with hL|⟨v1,a1,hL⟩|⟨g1,hL⟩|⟨v2,k2,hL⟩|⟨l3,k3,p3,hL⟩
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | intern =>
          refine ⟨⟨ev, hev⟩, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hstate]
            simp only [Befehl.nach, hEqL, hEqR]
          · rw [hstate]
            simp only [Befehl.nach, hEqS]
          · rw [hstate]
            simp only [Befehl.nach, hEqK]
          · rw [hstate]
            simp only [Befehl.nach, hEqF, hFrPre]
          · rw [hstate, regionLive_graph_irrelevant, Befehl.nach_regionLive, hEqR,
              ← Befehl.nach_regionLive]
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .maskiere v1 a1 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | maskiere _ _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .prioritaet g1 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | prioritaet _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .sende v2 k2 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | sende _ _ _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
        · have hR : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .leite l3 k3 p3 := hL
          rw [hR] at fuehrt
          generalize hau : spur0.2 = au at fuehrt
          cases fuehrt with
          | leite _ _ _ =>
          have hI : (b.plan ((ρ.zeit.zustand t).lokal eintritt) 0).aktion = .intern := by
            rcases hPriv with h|h <;> simp only [Befehl.plan, Schrittform.plan, Befehl.form, Wirkungsklasse.plan, h, Semantik.plan]
          rw [hI] at hL
          cases hL
      · exfalso
        obtain ⟨b', head', _⟩ := regel
        have hruht : (ρ.zeit.zustand t).status c0 = .ruht := by
          rw [hEqS]
          exact hStPre c0 heq
        rw [system_kopf_div, kopf_ruht_div hruht] at head'
        cases head'
    | antwort _ reply =>
      exfalso
      obtain ⟨offered, _, _, _⟩ := reply
      obtain ⟨q, hmem, _, _⟩ := offered.2.2.2.1
      rw [hEqF, hFrPre] at hmem
      exact (List.not_mem_nil hmem).elim
    | interrupt _ enters =>
      exfalso
      obtain ⟨kk, irq, cc, nmi, _, haus, _, _, _, _, _⟩ := enters
      have hoffer := haus.2.2.2.2
      rw [Gelegenheit.zustellAuswahl_leer (hNoInts t)] at hoffer
      cases hoffer
    | absturz crash =>
      exfalso
      have hcon := crash.1.2
      rw [hNoCrash] at hcon
      exact Bool.false_ne_true hcon
    | iommu dma => exact (Bool.false_ne_true (by assumption)).elim
  | wartet label _ _ =>
    cases label

/-- The two prefix states of the witness run. -/
def sDiv0 (s : AussenStart) : Zustand :=
  (I.startzustand E_div s).2

def sDiv1 (s : AussenStart) : Zustand :=
  (Befehl.literal 0 5).nach eintritt (sDiv0 s)

def sDiv2 (s : AussenStart) : Zustand :=
  (Befehl.literal 1 2).nach eintritt (sDiv1 s)

theorem sDiv2_temp0 (s : AussenStart) :
    ((sDiv2 s).lokal eintritt).temp 0 =
      some ⟨.int ((5 : Nat) : Int) ((5 : Nat) : Int), Zahl.literal ((5 : Nat) : Int)⟩ := by
  rfl

theorem sDiv2_temp1 (s : AussenStart) :
    ((sDiv2 s).lokal eintritt).temp 1 =
      some ⟨.int ((2 : Nat) : Int) ((2 : Nat) : Int), Zahl.literal ((2 : Nat) : Int)⟩ := by
  rfl

/-- The linked whole has a real run whose cut performs the division with operands `(5, 2)`. -/
theorem div_ganzer_lauf :
    ∃ (ρ : I.Lauf E_div) (hρ : I.Laeufe E_div ρ) (t : I.Schnitt E_div ρ),
      (kanonischeVerwendung E_div).bedarf ρ t .division (5, 2) := by
  obtain ⟨h, hwF, hardwareH, fairH⟩ :=
    katalog_nichtLeer E_div.katalog (Plattform.katalog_wohlgeformt .x86_64)
  have imageH : E_div.bild.gueltig E_div.katalog.plattform.ziel :=
    Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardwareH imageH
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  obtain ⟨zeit, init⟩ := Zeitlauf.existiert
    (I.Schritt E_div.einrichtung E_div.system E_div.katalog (hwDiv h k))
    (I.startzustand E_div s).2
  have pauseOk : ∀ t z,
      KeinSchritt (I.Schritt E_div.einrichtung E_div.system E_div.katalog (hwDiv h k)) t z →
        ¬ AbsturzAngeboten E_div.katalog (hwDiv h k) t :=
    fun t z _ offer => Bool.false_ne_true offer.2
  let ρ : I.Lauf E_div :=
    ⟨s, h, hwDiv h k, zeit.erlaubePausen pauseOk, fun _ => none⟩
  have hρ : I.Laeufe E_div ρ :=
    ⟨hardwareH, konformHwDiv h s zul k assigned, zul, init,
      zeit.erlaubePausen_maximal pauseOk _ (fun _ => rfl), (fun _ _ h => nomatch h), rfl⟩
  have baseL : (ρ.zeit.zustand 0).lokal = (sDiv0 s).lokal := by
    have e : ρ.zeit.zustand 0 = (I.startzustand E_div s).2 := init
    rw [e]
    rfl
  have baseS : (ρ.zeit.zustand 0).status = (sDiv0 s).status := by
    have e : ρ.zeit.zustand 0 = (I.startzustand E_div s).2 := init
    rw [e]
    rfl
  have baseK : (ρ.zeit.zustand 0).kerne = (sDiv0 s).kerne := by
    have e : ρ.zeit.zustand 0 = (I.startzustand E_div s).2 := init
    rw [e]
    rfl
  have baseF : (ρ.zeit.zustand 0).fragen = (sDiv0 s).fragen := by
    have e : ρ.zeit.zustand 0 = (I.startzustand E_div s).2 := init
    rw [e]
    rfl
  have baseR : Zustand.regionLive (ρ.zeit.zustand 0) = Zustand.regionLive (sDiv0 s) := by
    have e : ρ.zeit.zustand 0 = (I.startzustand E_div s).2 := init
    rw [e]
    rfl
  have hwCrash : ∀ t, (ρ.hw.angebot t).crash = false := fun t => rfl
  have hwCore : ∀ t, (ρ.hw.angebot t).core = some k := fun t => rfl
  have hwInt : ∀ t, (ρ.hw.angebot t).interrupt = fun _ => false := fun t => rfl
  have hwInts : ∀ i, (ρ.hw.angebot i).interrupts = [] := fun i => rfl
  have hwDel : ∀ t, (ρ.hw.angebot t).delivery = fun _ => false := fun t => rfl
  have hwFrei : ∀ t, ρ.belegt t = none := fun t => rfl
  have hStPre : ∀ (sPre : Zustand) (c : Kontext), c ≠ eintritt →
      sPre.status = ((I.startzustand E_div s).2).status → sPre.status c = .ruht := by
    intro sPre c hne heq
    rw [heq]
    exact boot_status_other_div s c hne
  have readyAt : ∀ (sPre : Zustand) (t : Nat),
      sPre.kerne = ((I.startzustand E_div s).2).kerne →
      sPre.status = ((I.startzustand E_div s).2).status →
      KannSchreiten ρ.hw t eintritt sPre := by
    intro sPre t hK hS
    refine ⟨k, hwCore t, ?_, ?_⟩
    · rw [hK]
      exact boot_dispatch_div s k assigned
    · rw [hS]
      exact boot_status_entry_div s
  have head0 : kopf (verknuepfteFragmente divPlan).code (sDiv0 s) eintritt =
      some (Befehl.literal 0 5) := by
    rw [divPlan_code]
    rfl
  have head1 : kopf (verknuepfteFragmente divPlan).code (sDiv1 s) eintritt =
      some (Befehl.literal 1 2) := by
    rw [divPlan_code]
    rfl
  have st0 := forceStepDiv ρ hρ 0 k (.literal 0 5) (sDiv0 s)
    (hwCrash 0) (hwCore 0) (hwInt 0) hwInts (hwDel 0) (hwFrei 0)
    baseL baseS baseK baseF baseR
    head0 (by first | exact Or.inl rfl | exact Or.inr rfl) (readyAt _ _ rfl rfl)
    (fun c hne => hStPre _ c hne rfl) (by rfl)
  have st1 := forceStepDiv ρ hρ 1 k (.literal 1 2) (sDiv1 s)
    (hwCrash 1) (hwCore 1) (hwInt 1) hwInts (hwDel 1) (hwFrei 1)
    st0.2.1 st0.2.2.1 st0.2.2.2.1 st0.2.2.2.2.1 st0.2.2.2.2.2
    head1 (by first | exact Or.inl rfl | exact Or.inr rfl) (readyAt _ _ rfl rfl)
    (fun c hne => hStPre _ c hne rfl) (by rfl)
  obtain ⟨ev1, hspur1⟩ := st1.1
  have hEqL2 : (ρ.zeit.zustand 2).lokal = (sDiv2 s).lokal := st1.2.1
  have hHead2 : kopf (verknuepfteFragmente divPlan).code (sDiv2 s) eintritt =
      some (Befehl.teilen 0) := by
    rw [divPlan_code]
    rfl
  have head2 : kopf (verknuepfteFragmente divPlan).code (ρ.zeit.zustand 2) eintritt =
      some (Befehl.teilen 0) := by
    simp only [kopf, st1.2.2.1, hEqL2]
    exact hHead2
  have guard2 : (Befehl.teilen 0).guard ((ρ.zeit.zustand 2).lokal eintritt) =
      some ⟨.division, (5, 2)⟩ := by
    simp only [Befehl.guard, Rahmen.zahl, hEqL2, sDiv2_temp0, sDiv2_temp1,
      alsGanzzahl, Option.bind_some, Option.pure_def]
    rfl
  have need2 : (kanonischeVerwendung E_div).bedarf
      ρ ⟨2, Or.inr ⟨1, ev1, rfl, hspur1⟩⟩ .division (5, 2) :=
    ⟨eintritt, .teilen 0, head2, guard2⟩
  exact ⟨ρ, hρ, ⟨2, Or.inr ⟨1, ev1, rfl, hspur1⟩⟩, need2⟩

/-- The open run surgery is false for the guarded statement plan: the whole has a guard use, but
    the sole module has no entry state, so no entry-starting module run can cover it. -/
theorem chirurgieGegenbeispiel_widerlegt : ¬ OffeneLaufChirurgieAussage divPlan := by
  intro hchir
  obtain ⟨ρ, hρ, t, need⟩ := div_ganzer_lauf
  obtain ⟨m, hm, hw, ρm, hentry, tm, needm⟩ :=
    hchir (verknuepfteFragmente divPlan) divPlan_linke ρ hρ t .division (5, 2) need
  have hm1 : m = divModul := by
    simpa only [divPlan, List.mem_singleton] using hm
  subst m
  exact divModul_keinEintrittszustand (ρm.zustand 0) hentry

end Gabbro.Core.Linken
