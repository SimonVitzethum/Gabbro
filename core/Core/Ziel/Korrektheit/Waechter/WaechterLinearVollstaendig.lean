module

public import Core.Ziel.Korrektheit.Waechter.WaechterAbstrakt
public import Core.Ziel.Korrektheit.NichtAkzeptierteEinheit
import Core.Ziel.Korrektheit.Beweise.BildGueltig

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik Gabbro.Core.Annahme Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The bounded traversal is exact when every step either advances or stops. -/
theorem linearPruefe_vollstaendig {code : List Befehl}
    (instructions : code.all waechterLinearBefehl = true)
    (fuel : Nat) (r : Semantik.Rahmen) (bound : code.length - r.pc ≤ fuel)
    (empty : r.funktionen = []) (safe : r.WaechterHalten code) :
    linearPruefe code fuel r = true := by
  induction fuel generalizing r with
  | zero =>
    cases head : linearKopf code r with
    | none => simp only [linearPruefe, head, Option.isNone_none]
    | some b =>
      have inside := (List.getElem?_eq_some_iff.mp (linearKopf_eq_some head).2).1
      omega
  | succ fuel ih =>
    cases head : linearKopf code r with
    | none => simp only [linearPruefe, head]
    | some b =>
      obtain ⟨active, lookup⟩ := linearKopf_eq_some head
      have checked : linearBedarf b r = true := by
        cases guard : b.guard r with
        | none => simp only [linearBedarf, guard]
        | some g => exact (linearBedarf_iff guard).mpr (safe r .start active.1 active.2 b lookup g guard)
      simp only [linearPruefe, head, checked, Bool.true_and]
      have allowed := List.all_eq_true.mp instructions b (List.mem_of_getElem? lookup)
      have forward : vorwaertsBefehl b = true := (Bool.and_eq_true_iff.mp allowed).1
      obtain ⟨functions, stopped | advances⟩ := vorwaerts_auswerten b forward r (fun _ => false) empty
      · have noHead : linearKopf code (b.auswerten r) = none := by
          have stopTest : (b.auswerten r).stopp.isNone = false :=
            Bool.eq_false_iff.mpr (fun openFrame => stopped (Option.isNone_iff_eq_none.mp openFrame))
          simp only [linearKopf, stopTest, Bool.false_and, Bool.false_eq_true, if_false]
        cases fuel <;> simp only [linearPruefe, noHead, Option.isNone_none]
      · exact ih _ (by omega) functions (safe.after (.schritt .start ⟨b, active.1, active.2, lookup, rfl⟩))

/-- The frame paths seeded at the program entry appear in a legal uninterrupted ideal run.
    The secondary-entry test needed for soundness is independent of this realization. -/
theorem linearStart_halten (p : Fragment) (platform : Plattform)
    (instructions : p.code.all waechterLinearBefehl = true)
    (sound : WaechterHalten (p.einheit platform)) : (linearStart p 0).WaechterHalten p.code := by
  let E := p.einheit platform
  obtain ⟨ambient, _, hardware, _⟩ := katalog_nichtLeer E.katalog (Plattform.katalog_wohlgeformt platform)
  have image : E.bild.gueltig E.katalog.plattform.ziel := bildGueltig_einheitVon platform trivialUnit
  obtain ⟨start, legal⟩ := zulStart_erfuellbar hardware image
  obtain ⟨k, assigned⟩ := legal.2.2.1 0 (Nat.zero_lt_succ _)
  let hw := txtHw ambient k
  have conform : hw.konform E.katalog ambient := txt_konformHw (P := platform) ambient start legal k assigned
  obtain ⟨time, init⟩ := Zeitlauf.existiert (I.Schritt E.einrichtung E.system E.katalog hw) (I.startzustand E start).2
  have pause (t s) (_ : KeinSchritt (I.Schritt E.einrichtung E.system E.katalog hw) t s) :
      ¬ AbsturzAngeboten E.katalog hw t := fun offer => Bool.false_ne_true offer.2
  let ρ : I.Lauf E := ⟨start, ambient, hw, time.erlaubePausen pause, fun _ => none⟩
  have run : I.Laeufe E ρ :=
    ⟨hardware, conform, legal, init, time.erlaubePausen_maximal pause _ (fun _ => rfl),
      (fun _ _ h => nomatch h), rfl⟩
  let initial := (I.startzustand E start).2
  let Agrees (frame : Semantik.Rahmen) (cut : I.Schnitt E ρ) : Prop :=
    let current := ρ.zeit.zustand cut.val
    linearRahmen (current.lokal eintritt) = frame ∧ (current.lokal eintritt).funktionen = [] ∧
      current.status = initial.status ∧ current.kerne = initial.kerne ∧ current.fragen = []
  have statusAt (s : Semantik.Zustand) (status : s.status = initial.status) : s.status eintritt = .laeuft := by
    rw [status]
    rfl
  have headAt {frame : Semantik.Rahmen} {cut : I.Schnitt E ρ} (agrees : Agrees frame cut)
      {b : Befehl} (active : frame.Aktiv) (lookup : p.code[frame.pc]? = some b) :
      kopf p.code (ρ.zeit.zustand cut.val) eintritt = some b := by
    rw [← agrees.1] at lookup active
    exact (kopf_laufend (statusAt _ agrees.2.2.1) active.2 active.1).trans lookup
  have realized (r : Semantik.Rahmen) (path : Semantik.Rahmen.Lauf p.code (linearStart p 0) r) :
      ∃ cut, Agrees r cut := by
    induction path with
    | start =>
      refine ⟨⟨0, .inl rfl⟩, ?_⟩
      change linearRahmen ((ρ.zeit.zustand 0).lokal eintritt) = linearStart p 0 ∧ _
      rw [run.2.2.2.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | @schritt middle next _ step ih =>
      obtain ⟨cut, agrees⟩ := ih
      obtain ⟨b, openFrame, noReturn, lookup, rfl⟩ := step
      have head := headAt agrees ⟨openFrame, noReturn⟩ lookup
      let current := ρ.zeit.zustand cut.val
      obtain ⟨frameEq, empty, status, cores, quiet⟩ := agrees
      have allowed := List.all_eq_true.mp instructions b (List.mem_of_getElem? lookup)
      have forward : vorwaertsBefehl b = true := (Bool.and_eq_true_iff.mp allowed).1
      have ready : KannSchreiten ρ.hw cut.val eintritt current := by
        refine ⟨k, rfl, ?_, statusAt current status⟩
        rw [cores]
        exact txt_dispatch (P := platform) start k assigned
      have asleep : ∀ d, d ≠ eintritt → current.status d = .ruht := by
        intro d other
        rw [status]
        exact txt_status_other (P := platform) start d other
      obtain ⟨⟨event, taken⟩, locals, postStatus, postCores, postQuiet, _⟩ :=
        fragmentForceStep p platform ρ run cut.val k b current rfl rfl rfl (fun _ => rfl)
          rfl rfl rfl rfl rfl rfl rfl head (waechterLinear_klasse allowed) ready asleep quiet
      refine ⟨⟨cut.val + 1, .inr ⟨cut.val, event, rfl, taken⟩⟩, ?_⟩
      change linearRahmen ((ρ.zeit.zustand (cut.val + 1)).lokal eintritt) = b.auswerten middle ∧ _
      rw [congrFun locals eintritt, b.nach_lokal_eigener]
      refine ⟨?_, (vorwaerts_auswerten b forward _ _ empty).1,
        postStatus.trans status, postCores.trans cores, postQuiet⟩
      rw [linearRahmen_auswerten b forward _ _ (fun _ => empty), frameEq]
  intro r path active noReturn b lookup g guard
  obtain ⟨cut, agrees⟩ := realized r path
  have head := headAt agrees ⟨active, noReturn⟩ lookup
  rw [← agrees.1, linearRahmen_guard] at guard
  exact sound.1 ρ run cut g.1 g.2 ⟨eintritt, b, head, guard⟩

/-- On the forward fragment the guard checker decides precisely the ideal guard property. -/
theorem waechterLinear_vollstaendig (p : Fragment) (platform : Plattform)
    (member : waechterLinearFragment p = true) (valid : WaechterHalten (p.einheit platform)) :
    waechterPruefe p = true := by
  have instructions : p.code.all waechterLinearBefehl = true := (Bool.and_eq_true_iff.mp member).1
  have checked : linearHauptstart p = true := linearPruefe_vollstaendig instructions p.code.length (linearStart p 0)
    (Nat.sub_le _ _) rfl (linearStart_halten p platform instructions valid)
  simp only [waechterPruefe, member, checked, Bool.and_self, Bool.or_true]

/-- On the named fragment, sound intervals and realized forward paths decide guard validity. -/
theorem waechterFragment_vollstaendig : WaechterFragmentVollstaendigAussage := by
  intro p platform member valid
  simp only [waechterFragment, Bool.or_eq_true, Bool.and_eq_true] at member
  rcases member with intervals | ⟨instructions, forward⟩
  · exact waechterPruefe_von_Intervallen intervals
  · have main : linearHauptstart p = true :=
      linearPruefe_vollstaendig instructions p.code.length (linearStart p 0)
        (Nat.sub_le _ _) rfl (linearStart_halten p platform instructions valid)
    simp only [main, Bool.not_true, Bool.false_eq_true, false_or] at forward
    have alternate : waechterLinearFragment p = true := Bool.and_eq_true_iff.mpr ⟨instructions, forward⟩
    simp only [waechterPruefe, main, alternate, Bool.and_self, Bool.or_true]

/-- The deployed checker decides ideal guard validity on the forward fragment. -/
def WaechterLinearVollstaendigAussage : Prop :=
  ∀ (p : Fragment) (platform : Plattform), waechterLinearFragment p = true →
    (waechterPruefe p = true ↔ WaechterHalten (p.einheit platform))

theorem waechterLinear_entscheidet : WaechterLinearVollstaendigAussage := by
  intro p platform member
  exact ⟨waechterAbstrakt p platform, waechterLinear_vollstaendig p platform member⟩

theorem WaechterLinearVollstaendigAussage.erfuellbar :
    ∃ (p : Fragment) (platform : Plattform),
      waechterLinearFragment p = true ∧ WaechterHalten (p.einheit platform) := by
  refine ⟨Fragment.leer, .x86_64, rfl, ?_⟩
  exact waechterAbstrakt Fragment.leer .x86_64 rfl

theorem WaechterLinearVollstaendigAussage.nichtTrivial :
    ∃ (p : Fragment) (platform : Plattform),
      waechterLinearFragment p = true ∧ ¬ WaechterHalten (p.einheit platform) :=
  ⟨fragment .unit textIndexUnit, .x86_64, rfl, textIndexUnit_nicht_waechter⟩

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
