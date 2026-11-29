module

public import Core.Ziel.Korrektheit.Waechter.WaechterLinear
public import Core.Ziel.Korrektheit.Waechter.WaechterVorwaerts
public import Core.Linken.Abgeschottet

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik Gabbro.Core.Annahme Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The admitted transfers and guards ignore the boot platform and the arrival regions. -/
def linearRahmen (r : Semantik.Rahmen) : Semantik.Rahmen :=
  { r with platform := .x86_64, arrivalRegions := [], kanaele := fun _ _ => none }

theorem waechterLinear_klasse {b : Befehl} (allowed : waechterLinearBefehl b = true) :
    b.klasse = .lokal ∨ b.klasse = .ruf := by
  have h := (Bool.and_eq_true_iff.mp allowed).2
  cases eq : b.klasse <;> simp only [eq] at h <;> first
  | exact Or.inl rfl
  | exact Or.inr rfl
  | cases h

theorem linearKopf_aktiv {code : List Befehl} {r : Semantik.Rahmen} (active : r.Aktiv) :
    linearKopf code r = code[r.pc]? := by
  simp only [linearKopf, active.1, active.2, Option.isNone_none, Bool.true_and, if_true]

theorem linearKopf_eq_some {code : List Befehl} {r : Semantik.Rahmen} {b : Befehl}
    (head : linearKopf code r = some b) : r.Aktiv ∧ code[r.pc]? = some b := by
  unfold linearKopf at head
  split at head
  · rename_i active
    have both := Bool.and_eq_true_iff.mp active
    exact ⟨⟨Option.isNone_iff_eq_none.mp both.1, Option.isNone_iff_eq_none.mp both.2⟩, head⟩
  · cases head

theorem linearBedarf_iff {b : Befehl} {r : Semantik.Rahmen} {g : Bedarf}
    (guard : b.guard r = some g) : linearBedarf b r = true ↔ waechterBedarf g.1 g.2 := by
  simp only [linearBedarf, guard]
  obtain ⟨op, args⟩ := g
  exact @decide_eq_true_iff _ (linearBedarfEntscheidbar op args)

theorem linearRahmen_guard (b : Befehl) (r : Semantik.Rahmen) :
    b.guard (linearRahmen r) = b.guard r := by
  cases b <;> rfl

theorem linearRahmen_auswerten (b : Befehl) (allowed : vorwaertsBefehl b = true)
    (r : Semantik.Rahmen) (live : Nat → Bool) (empty : b.klasse = .ruf → r.funktionen = []) :
    linearRahmen (b.auswerten r live) = b.auswerten (linearRahmen r) := by
  have tempEq : (linearRahmen r).temp = r.temp := rfl
  have zahlEq (i : Nat) : (linearRahmen r).zahl i = r.zahl i := rfl
  cases b <;> simp only [vorwaertsBefehl, prefixRein, istSteuerung,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and] at allowed
  all_goals first | contradiction | rfl | skip
  case starte name =>
    have functions := empty rfl
    have halt (frame : Semantik.Rahmen) (functions : frame.funktionen = []) (liveness : Nat → Bool) :
        (Befehl.starte name).auswerten frame liveness = frame.halt (.ungueltigerRuf name) := by
      simp only [Befehl.auswerten, Id.run, functions, List.map_nil, List.nodup_nil, not_true_eq_false,
        if_false, List.find?_nil, List.flatMap_nil, Funktion.finde] <;> rfl
    rw [halt r functions live, halt (linearRahmen r) functions (fun _ => false)]
    rfl
  all_goals
    simp only [Befehl.auswerten, Id.run, tempEq, zahlEq]
  case textIndex basis capacity =>
    generalize (r.temp basis).bind (wertAls (.text capacity)) = value
    generalize r.zahl (basis + 1) = index
    cases value <;> cases index <;> dsimp only
    all_goals repeat first | rfl | split
  case substring basis capacity =>
    generalize (r.temp basis).bind (wertAls (.text capacity)) = value
    generalize r.zahl (basis + 1) = start
    generalize r.zahl (basis + 2) = stop
    cases value <;> cases start <;> cases stop <;> dsimp only
    all_goals repeat first | rfl | split
  case emit channel source =>
    have localsEq : (linearRahmen r).lokale = r.lokale := rfl
    simp only [localsEq]
    cases r.lokale[source]?.join.bind alsGanzzahl <;> rfl
  case release channel source secret lo hi =>
    have raw : (linearRahmen r).releaseValue source lo hi = r.releaseValue source lo hi := rfl
    simp only [raw]
    cases r.releaseValue source lo hi <;> rfl
  all_goals repeat first | rfl | split

theorem linearPruefe_head {code : List Befehl} {r : Semantik.Rahmen} {b : Befehl}
    (safe : ∃ fuel, linearPruefe code fuel r = true) (head : linearKopf code r = some b) :
    linearBedarf b r = true ∧ ∃ fuel, linearPruefe code fuel (b.auswerten r) = true := by
  obtain ⟨fuel, checked⟩ := safe
  cases fuel with
  | zero => simp only [linearPruefe, head, Option.isNone_some, Bool.false_eq_true] at checked
  | succ fuel =>
    simp only [linearPruefe, head, Bool.and_eq_true] at checked
    exact ⟨checked.1, fuel, checked.2⟩

/-- All ideal frames stay on the checked paths, including a handler's independently seeded
    frame and every reset. The machine's memory plan needs no restriction on this fragment. -/
theorem waechterLinear_korrekt (p : Fragment) (platform : Plattform)
    (fragment : waechterLinearFragment p = true)
    (entry : linearPruefe p.code p.code.length (linearStart p 0) = true) :
    WaechterHalten (p.einheit platform) := by
  obtain ⟨instructions, starts⟩ := Bool.and_eq_true_iff.mp fragment
  have boot (pc : Nat) : ∃ fuel, linearPruefe p.code fuel (linearStart p pc) = true := by
    by_cases zero : pc = 0
    · subst pc
      exact ⟨_, entry⟩
    by_cases inside : pc < p.code.length
    · have checked := List.all_eq_true.mp starts pc (List.mem_range.mpr inside)
      simp only [beq_eq_false_iff_ne.mpr zero, Bool.false_or] at checked
      exact ⟨_, checked⟩
    · refine ⟨0, ?_⟩
      rw [linearPruefe, linearKopf_aktiv ⟨rfl, rfl⟩]
      exact congrArg Option.isNone (List.getElem?_eq_none (Nat.le_of_not_gt inside))
  refine ⟨?_, ?_, Linken.fragment_sperrhalter_halten p platform⟩
  · intro run admitted cut op args demand
    obtain ⟨c, b, head, guard⟩ : ∃ c b, kopf p.code (run.zeit.zustand cut.val) c = some b ∧
        b.guard ((run.zeit.zustand cut.val).lokal c) = some ⟨op, args⟩ := demand
    let invariant (r : Semantik.Rahmen) := r.funktionen = [] ∧
      ∃ fuel, linearPruefe p.code fuel (linearRahmen r) = true
    have frame := privatRahmen_lauf p platform invariant ?_ ?_ run admitted cut.val c
    · have head' : linearKopf p.code (linearRahmen ((run.zeit.zustand cut.val).lokal c)) = some b := by
        have active : (linearRahmen ((run.zeit.zustand cut.val).lokal c)).Aktiv := kopf_aktiv head
        exact (linearKopf_aktiv active).trans (Gabbro.Core.Ast.Semantik.kopf_code head)
      have concrete := (linearPruefe_head frame.2 head').1
      rw [← linearRahmen_guard] at guard
      exact (linearBedarf_iff guard).mp concrete
    · intro k machine regions kanaele context
      refine ⟨rfl, ?_⟩
      let pc := if context = eintritt then 0 else (p.eintritte context).getD 0
      have pcEq : ((startdaten p.eingang p.eintritte k machine regions kanaele).lokal context).pc = pc := rfl
      have normalized : linearRahmen ((startdaten p.eingang p.eintritte k machine regions kanaele).lokal context) =
          linearStart p pc := congrArg (fun pos => { linearStart p pc with pc := pos }) pcEq
      rw [normalized]
      exact boot pc
    · intro b r live lookup active before
      have allowed := List.all_eq_true.mp instructions b (List.mem_of_getElem? lookup)
      have forward : vorwaertsBefehl b = true := (Bool.and_eq_true_iff.mp allowed).1
      refine ⟨(waechterLinear_klasse allowed).elim Or.inl (fun h => Or.inr (Or.inl h)),
        (vorwaerts_auswerten b forward r live before.1).1, ?_⟩
      rw [linearRahmen_auswerten b forward r live (fun _ => before.1)]
      apply (linearPruefe_head before.2 ?_).2
      have normalized : (linearRahmen r).Aktiv := active
      exact (linearKopf_aktiv normalized).trans lookup
  · intro run _ cut ⟨C, closed⟩
    exact Linken.fragment_geschlossen_wartend_leer p platform (run.zeit.zustand cut.val) C closed

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
