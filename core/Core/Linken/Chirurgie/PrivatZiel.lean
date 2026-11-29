module

public import Core.Linken.Chirurgie.EintrittBand

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog


/-- At a linked start state only the entry context runs, and it starts at position zero. A running
    context whose position lies in a module band therefore starts that module at offset zero: this
    is entry form (iii). -/
theorem eintrittszustand_bei_startzustand (plan : Bauplan) (a : AussenStart)
    (m : Modul) (off : Nat) (c : Kontext) :
    let s := (I.startzustand ((verknuepfteFragmente plan).einheit plan.plattform) a).2
    s.status c = .laeuft →
    (s.lokal c).pc = off →
    off + m.fragment.code.length > 0 →
    Eintrittszustand m (zustandImModul off c s) := by
  dsimp only
  intro hstatus hpc hlen
  have hc : c = eintritt := by
    by_cases h : c = eintritt
    · exact h
    · exfalso
      have h' := hstatus
      simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, h, if_false] at h'
      cases h'
  subst c
  have hpc0 : (((I.startzustand ((verknuepfteFragmente plan).einheit plan.plattform) a).2).lokal
      eintritt).pc = 0 := by
    simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, if_true]
  have hoff : off = 0 := by omega
  subst off
  apply eintrittszustand_bei_null m 0 eintritt
  · simpa only [hpc0] using hpc
  · exact hstatus
  · simp only [zustandImModul, frameZurueck, I.startzustand, Zustand.start, Fragment.einheit,
      startdaten, Rahmen.start, if_true]
  · simp only [zustandImModul, frameZurueck, I.startzustand, Zustand.start, Fragment.einheit,
      startdaten, Rahmen.start, if_true]

/-- After a linked restart only the recovery context runs, at position zero. As at the initial
    start, a band containing that position is entered at offset zero (form iii). -/
theorem eintrittszustand_nach_absturz_band (plan : Bauplan) (frag : Fragment)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (j : Nat) (s' : Zustand)
    (step : AbsturzSchritt (frag.einheit plan.plattform).einrichtung.persistenzRegion
      (frag.einheit plan.plattform).einrichtung.wiederanlauf
      (frag.einheit plan.plattform).katalog ρ.hw j (ρ.zeit.zustand j) absturzSpur s')
    (hlink : linke plan = some frag) (m : Modul) (off : Nat) (c : Kontext)
    (hstatus : s'.status c = .laeuft)
    (hpcin : off ≤ (s'.lokal c).pc ∧ (s'.lokal c).pc < off + m.fragment.code.length) :
    Eintrittszustand m (zustandImModul off c s') := by
  obtain ⟨_hok, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  let sN := (ρ.zeit.zustand j).wiederanlauf
    ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung.wiederanlauf j
    (nachAbsturz (ρ.zeit.zustand j).persistenz)
  have hs' : s' = sN := step.genau.2
  rw [hs'] at hstatus hpcin ⊢
  have hc : c = eintritt := by
    by_cases h : c = eintritt
    · exact h
    · exfalso
      have h' := hstatus
      simp only [sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung, Zustand.start, startdaten,
        h, if_false] at h'
      cases h'
  subst c
  have hpc0 : (sN.lokal eintritt).pc = 0 := by
    simp only [sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung, Zustand.start, startdaten,
      Rahmen.start, if_true]
  have hoff : off = 0 := by omega
  subst off
  apply eintrittszustand_bei_null m 0 eintritt
  · simpa only [hpc0] using hpcin.1
  · exact hstatus
  · simp only [zustandImModul, frameZurueck, sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung,
      Zustand.start, startdaten, Rahmen.start]
  · simp only [zustandImModul, frameZurueck, sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung,
      Zustand.start, startdaten, Rahmen.start]

/-- A successful lookup names a function in the table. -/
theorem finde_mem (funktionen : List Funktion) (name : Identifier) (f : Funktion)
    (h : Funktion.finde funktionen name = some f) : f ∈ funktionen := by
  unfold Funktion.finde at h
  exact List.mem_of_find?_eq_some h

/-- Entry setup keeps the stop reason of the frame. -/
theorem eintrittArgumente_stopp (r : Rahmen) (types : List (Ty .value)) (entry : Rahmen)
    (h : r.eintrittArgumente types = some entry) : entry.stopp = r.stopp := by
  unfold Rahmen.eintrittArgumente at h
  by_cases hnil : types = []
  · simp only [hnil, if_true] at h
    cases h
    rfl
  · simp only [hnil, if_false] at h
    by_cases hok : types.all (fun x => x == Ty.ownedRegion) && types.length ≤ r.arrivalRegions.length
    · simp only [hok, if_true] at h
      cases h
      rfl
    · simp only [hok, if_false] at h
      cases h

/-- A call either halts or transfers to the address of a function in the acting frame's table. -/
theorem ruf_pc_oder_halt (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) (hr : r.stopp = none) :
    (∃ f ∈ r.funktionen, (r.ruf name args bind).pc = f.adresse) ∨
      (r.ruf name args bind).stopp ≠ none := by
  unfold Rahmen.ruf
  simp only [Rahmen.halt, Id.run, pure]
  repeat' split
  all_goals
    first
    | left
      refine ⟨_, ?_, rfl⟩
      exact finde_mem _ _ _ (by simpa only [Funktion.finde] using ‹Funktion.finde _ _ = some _›)
    | right
      intro h
      cases h

/-- A start's call is a call on the entry frame: it either halts or transfers to a function address
    of that frame. -/
theorem starte_pc_oder_halt (r : Rahmen) (name : Identifier) (live : Nat → Bool)
    (hr : r.stopp = none) :
    (∃ f ∈ r.funktionen, (Befehl.auswerten (.starte name) r live).pc = f.adresse) ∨
      (Befehl.auswerten (.starte name) r live).stopp ≠ none := by
  by_cases hn : (r.funktionen.map fun f => f.name.val).Nodup
  · cases h2 : r.funktionen.find? (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some _ =>
      right
      intro h
      simp only [Befehl.auswerten, hn, h2, Rahmen.halt, Id.run, pure] at h
      cases h
    | none =>
      cases h3 : (r.funktionen.flatMap Funktion.ruft).find? (fun call => !(call.passt r.funktionen)) with
      | some _ =>
        right
        intro h
        simp only [Befehl.auswerten, hn, h2, h3, Rahmen.halt, Id.run, pure] at h
        cases h
      | none =>
        cases h4 : Funktion.finde r.funktionen name with
        | none =>
          right
          intro h
          simp only [Befehl.auswerten, hn, h2, h3, h4, Rahmen.halt, Id.run, pure] at h
          cases h
        | some target =>
          cases h5 : r.eintrittArgumente target.parameter with
          | none =>
            right
            intro h
            simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run, pure] at h
            cases h
          | some entry =>
            have hausw : Befehl.auswerten (.starte name) r live =
                entry.ruf name target.parameter target.result := by
              simp only [Befehl.auswerten, hn, h2, h3, h4, h5, Rahmen.halt, Id.run, pure]
              rfl
            rw [hausw]
            have hentryStopp : entry.stopp = none := by
              rw [eintrittArgumente_stopp r target.parameter entry h5, hr]
            have hres := ruf_pc_oder_halt entry name target.parameter target.result hentryStopp
            have hfenk := eintrittArgumente_funktionen r target.parameter entry h5
            rcases hres with ⟨f, hf, hpc⟩ | hhalt
            · left
              refine ⟨f, ?_, hpc⟩
              rw [hfenk] at hf
              exact hf
            · right
              exact hhalt
  · right
    intro h
    simp only [Befehl.auswerten, hn, Rahmen.halt, Id.run, pure, if_true] at h
    cases h

/-- A return with a continuation resumes at that continuation's position. -/
theorem rueckkehr_pc (r : Rahmen) (result : Option Dynamisch) (k : Fortsetzung)
    (stack : List Fortsetzung) (hstack : r.fortsetzungen = k :: stack) :
    (r.rueckkehr result).pc = k.pc := by
  rw [Rahmen.rueckkehr, hstack]

/-- The synthesized library transfer installs no continuation. -/
theorem springe1_legtNichtFortsetzung : (Befehl.springe 1).legtFortsetzungAn = false := rfl

/-- A return with no stop reason and no return value must have resumed a stored continuation. -/
theorem rueckkehr_stack (r : Rahmen) (result : Option Dynamisch)
    (hstopp : (r.rueckkehr result).stopp = none)
    (hrueck : (r.rueckkehr result).rueckgabe = none) :
    ∃ k stack, r.fortsetzungen = k :: stack := by
  cases hst : r.fortsetzungen with
  | nil =>
    exfalso
    cases hres : result with
    | none =>
      simp only [Rahmen.rueckkehr, hst, hres] at hstopp
      cases hstopp
    | some _ =>
      simp only [Rahmen.rueckkehr, hst, hres] at hrueck
      cases hrueck
  | cons k stack => exact ⟨k, stack, rfl⟩

/-- A private own-context call, start or return that lands in a module band starts that module at an
    entry position: a function address gives form (ii), a continuation resume gives form (iv), and a
    target at the band's first slot gives form (iii). -/
theorem eintrittszustand_nach_eigener_adresse (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag) (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ) (j : Nat)
    (m : Modul) (off : Nat) (c : Kontext) (b : Befehl) (u : Zustand)
    (hband : (off, m) ∈ modulBaender plan.module 0)
    (hi : kopf frag.code (ρ.zeit.zustand j) c = some b)
    (huniform : u = b.nach c (ρ.zeit.zustand j))
    (hustatus : u.status c = .laeuft)
    (hurueck : (u.lokal c).rueckgabe = none)
    (hustopp : (u.lokal c).stopp = none)
    (hpcin : off ≤ (u.lokal c).pc ∧ (u.lokal c).pc < off + m.fragment.code.length)
    (hb : (∃ name args bind, b = .rufe name args bind) ∨ (∃ name, b = .starte name) ∨
      (∃ src typ, b = .zurueck src typ) ∨ b = .rueckVoid) :
    Eintrittszustand m (zustandImModul off c u) := by
  obtain ⟨_hok, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  have hframe := frameTargetsAreEntries_lauf plan (verknuepfteFragmente plan) hlink hpriv ρ hρ j c
  have hsaktiv := kopf_aktiv (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c b hi
  have hsstatus : (ρ.zeit.zustand j).status c = .laeuft := hsaktiv.1
  have hsrueck : ((ρ.zeit.zustand j).lokal c).rueckgabe = none := hsaktiv.2.1
  have hsstopp : ((ρ.zeit.zustand j).lokal c).stopp = none := hsaktiv.2.2
  have hslokal : (u.lokal c) = b.auswerten ((ρ.zeit.zustand j).lokal c)
      (Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j)) := by
    rw [huniform]
    simp only [Befehl.nach, Function.update_self]
  have hpc : (u.lokal c).pc = (b.auswerten ((ρ.zeit.zustand j).lokal c)
      (Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j))).pc := by rw [hslokal]
  rcases hb with ⟨name, args, bind, rfl⟩ | ⟨name, rfl⟩ | ⟨src, typ, rfl⟩ | rfl
  · have hz := ruf_pc_oder_halt ((ρ.zeit.zustand j).lokal c) name args bind hsstopp
    rcases hz with ⟨f, hf, hfpc⟩ | hhalt
    · have hfz := hframe.1 f hf
      rcases hfz with ⟨i, hilen, defName, ps, res, glob, skip, ms, calls, eff, hidef, hfadresse⟩
      have hpcf : (u.lokal c).pc = i + 1 := by
        rw [hpc, Befehl.auswerten, hfpc, hfadresse]
      by_cases hi_off : off ≤ i
      · have ihp : i < off + m.fragment.code.length := by omega
        have hmcode := code_im_band plan.module Fragment.leer (off, m) hband i
          (Befehl.definiere defName ps res glob skip ms calls eff) hi_off ihp hidef
          (by intro h; cases h)
        apply eintrittszustand_nach_definiere m off (i - off) c u defName ps res glob skip ms calls eff
          (by simpa only [Prod.fst, Prod.snd] using hmcode)
        · rw [hpcf]
          omega
        · exact hustatus
        · exact hurueck
        · exact hustopp
      · have hi_eq : i + 1 = off := by omega
        apply eintrittszustand_bei_null m off c u
        · rw [hpcf, hi_eq]
        · exact hustatus
        · exact hurueck
        · exact hustopp
    · have hs : (Befehl.auswerten (.rufe name args bind) ((ρ.zeit.zustand j).lokal c)
          (Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j))).stopp = none := by
        rw [← hslokal]
        exact hustopp
      exact (hhalt (by simpa only [Befehl.auswerten] using hs)).elim
  · have hz := starte_pc_oder_halt ((ρ.zeit.zustand j).lokal c) name
      (Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j)) hsstopp
    rcases hz with ⟨f, hf, hfpc⟩ | hhalt
    · have hfz := hframe.1 f hf
      rcases hfz with ⟨i, hilen, defName, ps, res, glob, skip, ms, calls, eff, hidef, hfadresse⟩
      have hpcf : (u.lokal c).pc = i + 1 := by rw [hpc, hfpc, hfadresse]
      by_cases hi_off : off ≤ i
      · have ihp : i < off + m.fragment.code.length := by omega
        have hmcode := code_im_band plan.module Fragment.leer (off, m) hband i
          (Befehl.definiere defName ps res glob skip ms calls eff) hi_off ihp hidef
          (by intro h; cases h)
        apply eintrittszustand_nach_definiere m off (i - off) c u defName ps res glob skip ms calls eff
          (by simpa only [Prod.fst, Prod.snd] using hmcode)
        · rw [hpcf]; omega
        · exact hustatus
        · exact hurueck
        · exact hustopp
      · have hi_eq : i + 1 = off := by omega
        apply eintrittszustand_bei_null m off c u
        · rw [hpcf, hi_eq]
        · exact hustatus
        · exact hurueck
        · exact hustopp
    · have hs : (Befehl.auswerten (.starte name) ((ρ.zeit.zustand j).lokal c)
          (Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j))).stopp = none := by
        rw [← hslokal]
        exact hustopp
      exact (hhalt hs).elim
  · let result : Option Dynamisch := (((ρ.zeit.zustand j).lokal c).temp src).bind (wertIn typ)
    have hslokal' : u.lokal c = ((ρ.zeit.zustand j).lokal c).rueckkehr result := by
      rw [hslokal]
      simp only [Befehl.auswerten, result]
    obtain ⟨k, stack, hstack⟩ := rueckkehr_stack ((ρ.zeit.zustand j).lokal c) result
      (by rw [← hslokal']; exact hustopp) (by rw [← hslokal']; exact hurueck)
    have hkz := hframe.2 k (by rw [hstack]; exact List.mem_cons_self)
    rcases hkz with ⟨i, b', hilen, hb', hleg, hkpc⟩
    have hpc' : (u.lokal c).pc = (((ρ.zeit.zustand j).lokal c).rueckkehr result).pc := by
      rw [hslokal']
    have hpcf : (u.lokal c).pc = i + 1 := by
      rw [hpc', rueckkehr_pc _ _ _ _ hstack, hkpc]
    by_cases hi_off : off ≤ i
    · have ihp : i < off + m.fragment.code.length := by omega
      have hmcode := code_im_band plan.module Fragment.leer (off, m) hband i b' hi_off ihp hb'
        (by intro heq; subst b'; cases hleg)
      apply eintrittszustand_nach_fortsetzung m off (i - off) c u b'
        (by simpa only [Prod.fst, Prod.snd] using hmcode) hleg
      · rw [hpcf]; omega
      · exact hustatus
      · exact hurueck
      · exact hustopp
    · have hi_eq : i + 1 = off := by omega
      apply eintrittszustand_bei_null m off c u
      · rw [hpcf, hi_eq]
      · exact hustatus
      · exact hurueck
      · exact hustopp
  · have hslokal' : u.lokal c = ((ρ.zeit.zustand j).lokal c).rueckkehr none := by
      rw [hslokal]
      rfl
    obtain ⟨k, stack, hstack⟩ := rueckkehr_stack ((ρ.zeit.zustand j).lokal c) none
      (by rw [← hslokal']; exact hustopp) (by rw [← hslokal']; exact hurueck)
    have hkz := hframe.2 k (by rw [hstack]; exact List.mem_cons_self)
    rcases hkz with ⟨i, b', hilen, hb', hleg, hkpc⟩
    have hpc' : (u.lokal c).pc = (((ρ.zeit.zustand j).lokal c).rueckkehr none).pc := by
      rw [hslokal']
    have hpcf : (u.lokal c).pc = i + 1 := by
      rw [hpc', rueckkehr_pc _ _ _ _ hstack, hkpc]
    by_cases hi_off : off ≤ i
    · have ihp : i < off + m.fragment.code.length := by omega
      have hmcode := code_im_band plan.module Fragment.leer (off, m) hband i b' hi_off ihp hb'
        (by intro heq; subst b'; cases hleg)
      apply eintrittszustand_nach_fortsetzung m off (i - off) c u b'
        (by simpa only [Prod.fst, Prod.snd] using hmcode) hleg
      · rw [hpcf]; omega
      · exact hustatus
      · exact hurueck
      · exact hustopp
    · have hi_eq : i + 1 = off := by omega
      apply eintrittszustand_bei_null m off c u
      · rw [hpcf, hi_eq]
      · exact hustatus
      · exact hurueck
      · exact hustopp

end Gabbro.Core.Linken
