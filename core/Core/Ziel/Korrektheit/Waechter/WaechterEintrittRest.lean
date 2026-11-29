module

public import Core.Ziel.Korrektheit.Waechter.WaechterLinearVollstaendig
import Core.Ziel.Korrektheit.Beweise.BildGueltig
import Core.Fortschritt.Verdraengung

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core Gabbro.Core.Ast Gabbro.Core.Ast.Semantik Gabbro.Core.Annahme
open Gabbro.Core.Maschine Gabbro.Core.Katalog Gabbro.Core.Fortschritt

private def hinterHaltCode : List Befehl :=
  [.setzePasszahl 2 0, .literal 1 0, .liesArray 0 (.int 0 0) 0]

private def hinterHalt (entries : Kontext → Option Nat) : Fragment :=
  { Fragment.leer with code := hinterHaltCode, eintritte := entries }

private theorem hinterHalt_gueltig : WaechterHalten ((hinterHalt (fun _ => none)).einheit .x86_64) := by
  let p := hinterHalt (fun _ => none)
  refine ⟨?_, ?_, Linken.fragment_sperrhalter_halten p .x86_64⟩
  · intro run admitted cut op args demand
    let holds (r : Semantik.Rahmen) : Prop := r.pc = 0 ∧ r.temp 2 = none
    have frame := privatRahmen_lauf p .x86_64 holds ?_ ?_ run admitted cut.val
    · obtain ⟨c, b, head, guard⟩ : ∃ c b, kopf p.code (run.zeit.zustand cut.val) c = some b ∧
          b.guard ((run.zeit.zustand cut.val).lokal c) = some ⟨op, args⟩ := demand
      have lookup := Gabbro.Core.Ast.Semantik.kopf_code head
      rw [(frame c).1] at lookup
      have bEq : b = .setzePasszahl 2 0 := (Option.some.inj lookup).symm
      subst b
      cases guard
    · intro k machine regions kanaele c
      refine ⟨?_, rfl⟩
      change (if c = eintritt then 0 else (none : Option Nat).getD 0) = 0
      split <;> rfl
    · intro b r live lookup _ before
      rw [before.1] at lookup
      have bEq : b = .setzePasszahl 2 0 := (Option.some.inj lookup).symm
      subst b
      have missing : r.zahl 2 = none := by simp only [Rahmen.zahl, before.2, Option.bind_none]
      refine ⟨.inl rfl, ?_⟩
      simpa only [Befehl.auswerten, missing, holds, Rahmen.halt] using before
  · intro run _ cut ⟨C, closed⟩
    exact Linken.fragment_geschlossen_wartend_leer p .x86_64 (run.zeit.zustand cut.val) C closed

private def spaterKontext (i : Nat) : Kontext := .handler 0 0 (Nat.pair 0 i)

private theorem spaterKontext_injektiv : Function.Injective spaterKontext := by
  intro a b eq
  have same := (Kontext.handler.inj eq).2.2
  exact (Nat.pair_eq_pair.mp same).2

private theorem spaterKontext_ausserhalb (observed : List Kontext) :
    ∃ i : Nat, spaterKontext i ∉ observed := by
  by_contra all
  have image : Set.range spaterKontext ⊆ {c | c ∈ observed} := by
    rintro _ ⟨i, rfl⟩
    exact Classical.byContradiction (fun absent => all ⟨i, absent⟩)
  exact (Set.infinite_range_of_injective spaterKontext_injektiv).not_finite
    (observed.finite_toSet.subset image)

private theorem spaterEintrag_gleich {observed : List Kontext} {i : Nat}
    (fresh : spaterKontext i ∉ observed) :
    ∀ c ∈ observed, Function.update (fun _ => (none : Option Nat)) (spaterKontext i) (some 1) c = none := by
  intro c mem
  have different : c ≠ spaterKontext i := by
    intro eq
    rw [eq] at mem
    exact fresh mem
  exact Function.update_of_ne different _ _

private def spaterAngebot (i : Nat) : Nat → Gelegenheit
  | 0 => ⟨none, fun c => decide (c = 0),
      List.replicate (i + 1) (.erhoben 0 irqV) ++ [.zustellen 0 (0, i) irqV],
      fun _ => false, false, false, 0⟩
  | _ + 1 => txtAngebot 0

private def spaterHw (i : Nat) : HwLauf := ⟨spaterAngebot i, HV.politik, (fun _ => false)⟩

private theorem spaterAngebot_pending (i : Nat) :
    (spaterAngebot i 0).interrupts[i]? = some (.erhoben 0 irqV) := by
  have inside : i < (List.replicate (i + 1) (.erhoben 0 irqV : InterruptSignal)).length := by
    simp only [List.length_replicate, Nat.lt_succ_self]
  simp only [spaterAngebot, List.getElem?_append_left inside, List.getElem?_replicate,
    if_pos (Nat.lt_succ_self i)]

private theorem spaterAngebot_selected (i : Nat) :
    (spaterAngebot i 0).zustellSignal = some (.zustellen 0 (0, i) irqV) := by
  have scan (n : Nat) :
      ({ spaterAngebot i 0 with
        interrupts := List.replicate n (InterruptSignal.erhoben 0 irqV) ++
          [InterruptSignal.zustellen 0 (0, i) irqV] }).zustellSignal =
        some (.zustellen 0 (0, i) irqV) := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Gelegenheit.zustellSignal, List.replicate_succ, List.cons_append,
        List.findSome?_cons] using ih
  exact scan (i + 1)

private theorem spaterHw_konform (i : Nat) : (spaterHw i).konform Plattform.x86_64.katalog HV := by
  refine ⟨rfl, ?_⟩
  intro t
  cases t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c unavailable
      cases unavailable
    · intro c live
      have only : c = 0 := by
        simpa only [spaterHw, spaterAngebot, decide_eq_true_eq] using live
      subst c
      exact Nat.zero_lt_succ _
    · intro signal mem
      change signal ∈ List.replicate (i + 1) (.erhoben 0 irqV) ++ [.zustellen 0 (0, i) irqV] at mem
      rcases List.mem_append.mp mem with repeated | last
      · cases (List.mem_replicate.mp repeated).2
        exact ⟨Nat.zero_lt_succ _, hsupV⟩
      · cases List.mem_singleton.mp last
        exact ⟨Nat.zero_lt_succ _, hsupV, rfl,
          by
            change (spaterAngebot i 0).interruptAuswahl = some (0, (0, i), irqV)
            simp only [Gelegenheit.interruptAuswahl, spaterAngebot_selected i],
          ⟨rfl, spaterAngebot_pending i⟩, rfl, fun _ => rfl⟩
    · intro e unavailable
      cases unavailable
    · rintro (unavailable | unavailable) <;> cases unavailable
  | succ t =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c core
      cases core
      exact Nat.zero_lt_succ _
    · intro c unavailable
      cases unavailable
    · intro signal mem
      exact (List.not_mem_nil mem).elim
    · intro e unavailable
      cases unavailable
    · rintro (unavailable | unavailable) <;> cases unavailable

private theorem hinterHalt_ungueltig (i : Nat) (entries : Kontext → Option Nat)
    (selected : entries (spaterKontext i) = some 1) : ¬ WaechterHalten ((hinterHalt entries).einheit .x86_64) := by
  intro safe
  let c := spaterKontext i
  let p := hinterHalt entries
  let E := p.einheit .x86_64
  let hw := spaterHw i
  obtain ⟨start, admitted⟩ := zulStart_erfuellbar fairV.hardware
    (bildGueltig_einheitVon .x86_64 trivialUnit)
  let s := (I.startzustand E start).2
  let event := Ereignis.interrupt 0 irqV .handler
  let label := aussenEtikett E.einrichtung event
  obtain ⟨graph, append⟩ := Speicher.Zustand.schritt_ohne_lesen (Z := s.graph)
    Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig .aussen label (fun h => nomatch h)
  let entered := { Zustandseintritt s 0 (0, i) c false with graph := graph }
  let ingress : SchrittSpur Zelle Int := ⟨[(.aussen, label)], [event]⟩
  have external : (hw.angebot 0).softwareAuswahl = false := by
    change (spaterAngebot i 0).softwareAuswahl = false
    simp only [Gelegenheit.softwareAuswahl, spaterAngebot_selected i]
  have selectedDelivery : (hw.angebot 0).zustellAuswahl = some (0, (0, i), irqV) := by
    change (spaterAngebot i 0).zustellAuswahl = some (0, (0, i), irqV)
    simp only [Gelegenheit.zustellAuswahl, Gelegenheit.interruptAuswahl, spaterAngebot_selected i]
  have interrupt : I.Schritt E.einrichtung E.system E.katalog hw 0 s (.interrupt (0, i), ingress) entered :=
    .interrupt rfl ⟨0, irqV, c, false, rfl,
      ⟨Nat.le_refl _, Nat.le_refl _, by
        rw [if_neg (fun yes => Bool.false_ne_true (external.symm.trans yes))]
        exact spaterAngebot_pending i,
        List.not_mem_nil, selectedDelivery⟩,
      NimmtUnterbrechung.handler_bei ⟨rfl, rfl⟩ (Nat.le_refl _), rfl, rfl,
      .cons (.ohne (Or.inl rfl)) append (.nil _),
      by rw [zustellzustand_extern external]⟩
  let write := Befehl.literal 1 0
  let written := write.nach c entered
  have entry : (entered.lokal c).pc = 1 := by
    have different : c ≠ eintritt := fun eq => Kontext.noConfusion eq
    change (if c = eintritt then 0 else (entries c).getD 0) = 1
    rw [if_neg different, selected]
    rfl
  have enteredLive : entered.status c = .laeuft := by
    simp only [entered, Zustandseintritt, Function.update_self]
  have ready : KannSchreiten hw 1 c entered := by
    refine ⟨0, rfl, ?_, enteredLive⟩
    simp only [entered, Zustandseintritt, Function.update_self, KernZustand.unterbrechen]
  have head : kopf p.code entered c = some write :=
    (kopf_laufend enteredLive rfl rfl).trans (by rw [entry]; rfl)
  have step : I.Schritt E.einrichtung E.system E.katalog hw 1 entered (.kontext c (), ⟨[], []⟩) written :=
    .kontext rfl ready ⟨write, head, rfl, rfl⟩ (write.vollzug E.einrichtung 1 c entered (Or.inl rfl))
  let steps := I.Schritt E.einrichtung E.system E.katalog hw
  obtain ⟨tail, begins⟩ := Zeitlauf.existiert (fun t => steps (t + 2)) written
  let time : Zeitlauf steps :=
    { zustand := fun t => match t with | 0 => s | 1 => entered | t + 2 => tail.zustand t
      spur := fun t => match t with
        | 0 => some (.interrupt (0, i), ingress)
        | 1 => some (.kontext c (), ⟨[], []⟩)
        | t + 2 => tail.spur t
      takt := by
        intro t
        cases t with
        | zero => exact .schritt rfl interrupt
        | succ t =>
          cases t with
          | zero =>
            change Takt steps _ 1 entered (some (.kontext c (), ⟨[], []⟩)) (tail.zustand 0)
            rw [begins]
            exact .schritt rfl step
          | succ t =>
            cases tail.takt t with
            | schritt recorded transition => exact .schritt recorded transition
            | wartet absent same noStep => exact .wartet absent same noStep }
  have pause (t state) (_ : KeinSchritt steps t state) : ¬ AbsturzAngeboten E.katalog hw t := by
    cases t <;> exact fun offer => Bool.false_ne_true offer.2
  let run : I.Lauf E := ⟨start, HV, hw, time.erlaubePausen pause, fun _ => none⟩
  have legal : I.Laeufe E run :=
    ⟨fairV.hardware, spaterHw_konform i, admitted, rfl,
      time.erlaubePausen_maximal pause _ (fun _ => rfl), (fun _ _ h => nomatch h), rfl⟩
  let cut : I.Schnitt E run := ⟨2, .inr ⟨1, (.kontext c (), ⟨[], []⟩), rfl, rfl⟩⟩
  have state : run.zeit.zustand cut.val = written := begins
  have head' : kopf p.code (run.zeit.zustand cut.val) c = some (.liesArray 0 (.int 0 0) 0) := by
    rw [state]
    have writtenLive : written.status c = .laeuft := enteredLive
    have noReturn : (written.lokal c).rueckgabe = none := by rw [Befehl.nach_lokal_eigener]; rfl
    have notStopped : (written.lokal c).stopp = none := by rw [Befehl.nach_lokal_eigener]; rfl
    rw [kopf_laufend writtenLive noReturn notStopped, Befehl.nach_lokal_eigener]
    change p.code[(entered.lokal c).pc + 1]? = _
    rw [entry]
    rfl
  have bad : (Befehl.liesArray 0 (.int 0 0) 0).guard ((run.zeit.zustand cut.val).lokal c) =
      some ⟨.index, (0, 0)⟩ := by
    rw [state, Befehl.nach_lokal_eigener]
    rfl
  exact (Nat.lt_irrefl 0) (safe.1 run legal cut .index (0, 0) ⟨c, _, head', bad⟩)

/-- A verdict has finite observations of the entry table if its value at each fragment is
    determined by finitely many entry lookups with the rest of the fragment held fixed. -/
def EndlicheEintrittsbeobachtung (verdict : Fragment → Bool) : Prop :=
  ∀ p : Fragment, ∃ observed : List Kontext, ∀ entries : Kontext → Option Nat,
    (∀ c ∈ observed, entries c = p.eintritte c) → verdict { p with eintritte := entries } = verdict p

theorem waechterPruefe_endlicheEintrittsbeobachtung : EndlicheEintrittsbeobachtung waechterPruefe :=
  fun _ => ⟨[], fun _ _ => rfl⟩

theorem waechterFragment_endlicheEintrittsbeobachtung : EndlicheEintrittsbeobachtung waechterFragment :=
  fun _ => ⟨[], fun _ _ => rfl⟩

/-- The original guard domain outside the forward fragment contains an undecidable entry-table
    problem for finite observations: an unqueried interrupt context can enter behind a halt. -/
def WaechterEintrittRestUnentscheidbarAussage : Prop :=
  ∀ verdict : Fragment → Bool, EndlicheEintrittsbeobachtung verdict →
    ¬ (∀ p : Fragment, waechterFragmentCode p.code = true → waechterFragment p = false →
      (verdict p = true ↔ WaechterHalten (p.einheit .x86_64)))

theorem waechterEintrittRestUnentscheidbar : WaechterEintrittRestUnentscheidbarAussage := by
  intro verdict finite decides
  let p := hinterHalt (fun _ => none)
  obtain ⟨observed, stable⟩ := finite p
  obtain ⟨i, missing⟩ := spaterKontext_ausserhalb observed
  let changed := Function.update (fun _ : Kontext => (none : Option Nat)) (spaterKontext i) (some 1)
  have same := stable changed (spaterEintrag_gleich missing)
  have accepted : verdict p = true := (decides p rfl rfl).mpr hinterHalt_gueltig
  exact hinterHalt_ungueltig i changed (Function.update_self ..)
    ((decides (hinterHalt changed) rfl rfl).mp (same.trans accepted))

theorem WaechterEintrittRestUnentscheidbarAussage.erfuellbar :
    ∃ verdict : Fragment → Bool, EndlicheEintrittsbeobachtung verdict :=
  ⟨fun _ => false, fun _ => ⟨[], fun _ _ => rfl⟩⟩

/-- Even with code and scope fixed, no decidable domain with finite entry observations is greatest.
    Any such domain omits an assignment in a family that a single entry lookup decides. -/
theorem waechterEintritt_keineGroessteDomaene (member verdict : Fragment → Bool)
    (finiteMember : EndlicheEintrittsbeobachtung member)
    (finiteVerdict : EndlicheEintrittsbeobachtung verdict)
    (decides : ∀ p : Fragment, waechterFragmentCode p.code = true → member p = true →
      (verdict p = true ↔ WaechterHalten (p.einheit .x86_64))) :
    ∃ (p : Fragment) (c : Kontext) (pc : Nat), waechterFragmentCode p.code = true ∧
      member p = false ∧ p.eintritte c = some pc ∧
      ∀ entries : Kontext → Option Nat, entries c = some pc →
        ¬ WaechterHalten ({ p with eintritte := entries }.einheit .x86_64) := by
  let base := hinterHalt (fun _ => none)
  obtain ⟨tests, keepMember⟩ := finiteMember base
  obtain ⟨queries, keepVerdict⟩ := finiteVerdict base
  obtain ⟨i, fresh⟩ := spaterKontext_ausserhalb (tests ++ queries)
  let entries := Function.update (fun _ : Kontext => (none : Option Nat)) (spaterKontext i) (some 1)
  let p := hinterHalt entries
  have memberEq : member p = member base := keepMember entries
    (spaterEintrag_gleich (fun present => fresh (List.mem_append.mpr (.inl present))))
  have verdictEq : verdict p = verdict base := keepVerdict entries
    (spaterEintrag_gleich (fun present => fresh (List.mem_append.mpr (.inr present))))
  have selected : entries (spaterKontext i) = some 1 := Function.update_self ..
  refine ⟨p, spaterKontext i, 1, rfl, ?_, selected, hinterHalt_ungueltig i⟩
  cases result : member base with
  | false => exact memberEq.trans result
  | true =>
    have accepts := (decides base rfl result).mpr hinterHalt_gueltig
    have valid := (decides p rfl (memberEq.trans result)).mp (verdictEq.trans accepts)
    exact (hinterHalt_ungueltig i entries selected valid).elim

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
