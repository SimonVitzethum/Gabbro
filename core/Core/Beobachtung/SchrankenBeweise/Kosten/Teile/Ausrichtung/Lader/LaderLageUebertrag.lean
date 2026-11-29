module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderPcUebertrag

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem laderSpans_ende (tree : UnitBody before after) (off : Nat) :
    (∃ sp ∈ LaderSpans tree off, sp.1 = off + (unitBody tree).code.length ∧
      off + (unitBody tree).code.length < sp.2) ∧
    (∃ sp ∈ LaderSpans tree off, sp.1 = off + (unitBody tree).code.length + 1 ∧
      off + (unitBody tree).code.length + 1 < sp.2) := by
  induction tree generalizing off with
  | done =>
      constructor
      · refine ⟨(off, off + 1), ?_, rfl, ?_⟩
        · simp only [unitBody, Fragment.leer, List.length_nil,
            LaderSpans, List.mem_cons, List.not_mem_nil, or_false, true_or]
        · simp only [unitBody, Fragment.leer, List.length_nil]; omega
      · refine ⟨(off + 1, off + 2), ?_, rfl, ?_⟩
        · simp only [unitBody, Fragment.leer, List.length_nil,
            LaderSpans, List.mem_cons, List.not_mem_nil, or_false, or_true]
        · simp only [unitBody, Fragment.leer, List.length_nil]; omega
  | step first rest ih =>
      have h := ih (off + (decl first).code.length)
      constructor
      · rcases h.1 with ⟨sp, mem, lo, hi⟩
        refine ⟨sp, ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr mem
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at lo ⊢
          omega
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at hi ⊢
          omega
      · rcases h.2 with ⟨sp, mem, lo, hi⟩
        refine ⟨sp, ?_, ?_, ?_⟩
        · simp only [LaderSpans, List.mem_append]; exact Or.inr mem
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at lo ⊢
          omega
        · simp only [unitBody, Fragment.anhaengen, List.length_append] at hi ⊢
          omega

private theorem laderPcUnit_succVonLage (u : Ast.Unit) {pc : Nat} (here : LaderPcUnit u pc)
    {b : Befehl} (lookup : (programm u).code[pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) : LaderPcUnit u (pc + 1) := by
  have codeEq : (programm u).code = (unitBody u.2).code ++ [Befehl.starte mainName, Befehl.ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
      List.append_assoc, List.singleton_append]
  rw [codeEq] at lookup
  rcases LaderPcUnit.zerlegung u.2 0 [] [Befehl.starte mainName, Befehl.ende] rfl
      pc b lookup here with inside | startePos | endePos
  · rcases inside with ⟨bs, cs, d, band, i, hi, hpc, hlookup, spInfo, nextInfo, bandBound⟩
    have within : pc + 1 < (programm u).code.length := by
      have hiPc : pc < band + (decl d).code.length := by
        have hle := LaderDeclCode.laenge_le d
        omega
      have hiCode : (unitBody u.2).code.length + 2 = (programm u).code.length := by
        simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
          List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
      omega
    exact laderPcUnit_succ u here (by simpa only [codeEq] using lookup) noDef within
  · have pcEq : pc = (unitBody u.2).code.length := by
      simpa only [Nat.zero_add] using startePos
    rw [pcEq]
    rcases (laderSpans_ende u.2 0).2 with ⟨sp, spMem, sp1, sp2⟩
    exact ⟨sp, spMem, by omega, by omega⟩
  · have bEq : b = .ende := by
      have lk : [Befehl.starte mainName, Befehl.ende][1]? = some b := by
        have le : (unitBody u.2).code.length ≤ pc := by omega
        rw [List.getElem?_append_right le] at lookup
        have idx : pc - (unitBody u.2).code.length = 1 := by omega
        simpa only [idx] using lookup
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at lk
      exact lk.symm
    exact (notEnde bEq).elim

private def rufFortsetzung (r : Rahmen) (bind : Option (Ty .value)) : Fortsetzung :=
  ⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen, r.funktion, r.mass, bind⟩

private theorem eintrittArgumente_felder (r : Rahmen) {types : List (Ty .value)} {entry : Rahmen}
    (h : r.eintrittArgumente types = some entry) :
    entry.pc = r.pc ∧ entry.funktion = r.funktion ∧ entry.fortsetzungen = r.fortsetzungen := by
  revert entry
  unfold Rahmen.eintrittArgumente
  split
  · intro entry h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  · split
    · intro entry h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · intro entry h
      cases h

private theorem ruf_pc_oder_named (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).pc = r.pc ∨ (r.ruf name args bind).funktion = some name := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

private theorem ruf_funktion (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktion = r.funktion ∨ (r.ruf name args bind).funktion = some name := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

private theorem ruf_fortsetzungen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).fortsetzungen = r.fortsetzungen ∨
      (r.ruf name args bind).fortsetzungen = rufFortsetzung r bind :: r.fortsetzungen := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen, rufFortsetzung]
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | split

private theorem ruf_none_pc (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktion = none → (r.ruf name args bind).pc = r.pc := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | intro h; rfl | intro h; cases h | split

private theorem eintrittArgumente_pc (r : Rahmen) {types : List (Ty .value)} {entry : Rahmen}
    (h : r.eintrittArgumente types = some entry) : entry.pc = r.pc := by
  revert entry
  unfold Rahmen.eintrittArgumente
  split
  · intro entry h
    cases h
    rfl
  · split
    · intro entry h
      cases h
      rfl
    · intro entry h
      cases h

private theorem starte_pc_oder_named (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).pc = r.pc ∨
      ((Befehl.starte name).auswerten r).funktion = some name := by
  simp only [Befehl.auswerten, Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first | exact Or.inl rfl | split
  all_goals
    first
    | exact Or.inl rfl
    | apply Or.elim (ruf_pc_oder_named _ name _ _)
      · intro hp
        exact Or.inl (hp.trans (eintrittArgumente_pc r (by assumption)))
      · intro hf
        exact Or.inr hf

private theorem starte_funktion_oder_named (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).funktion = r.funktion ∨
      ((Befehl.starte name).auswerten r).funktion = some name := by
  simp only [Befehl.auswerten, Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first | exact Or.inl rfl | split
  all_goals
    first
    | exact Or.inl rfl
    | apply Or.elim (ruf_funktion _ name _ _)
      · intro hf
        exact Or.inl (hf.trans (eintrittArgumente_felder r (by assumption)).2.1)
      · intro hf
        exact Or.inr hf

private theorem starte_fortsetzungen (name : Identifier) (r : Rahmen) :
    ((Befehl.starte name).auswerten r).fortsetzungen = r.fortsetzungen ∨
      ∃ k : Fortsetzung,
        ((Befehl.starte name).auswerten r).fortsetzungen = k :: r.fortsetzungen ∧
          k.funktion = r.funktion ∧ k.pc = r.pc + 1 := by
  unfold Befehl.auswerten
  simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
  split
  · exact Or.inl rfl
  next _ =>
    split
    · exact Or.inl rfl
    next _ =>
      split
      · exact Or.inl rfl
      next _ =>
        split
        · exact Or.inl rfl
        next _ =>
          split
          · exact Or.inl rfl
          next _ =>
            split
            · exact Or.inl rfl
            next heqEntry =>
              apply Or.elim (ruf_fortsetzungen _ name _ _)
              · intro eq
                apply Or.inl
                rw [eq]
                exact (eintrittArgumente_felder r heqEntry).2.2
              · intro eq
                apply Or.inr
                rcases eintrittArgumente_felder r heqEntry with ⟨hp, hf, hs⟩
                rw [eq, hs]
                refine ⟨_, rfl, ?_, ?_⟩
                · simp only [rufFortsetzung, hf]
                · simp only [rufFortsetzung, hp]

private theorem returnLage (u : Ast.Unit) {r : Rahmen} {b : Befehl} (here : LaderLage u r)
    (lookup : (programm u).code[r.pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) {value : Option Dynamisch} : LaderLage u (r.rueckkehr value) := by
  constructor
  · intro outfun
    cases hstack : r.fortsetzungen with
    | nil =>
        have pcEq : (r.rueckkehr value).pc = r.pc + 1 := by
          simp only [Rahmen.rueckkehr, hstack]
        have funEq : (r.rueckkehr value).funktion = r.funktion := by
          simp only [Rahmen.rueckkehr, hstack]
        have rfun : r.funktion = none := funEq.symm.trans outfun
        rw [pcEq]
        exact laderPcUnit_succVonLage u (here.1 rfun) lookup noDef notEnde
    | cons k stack =>
        have pcEq : (r.rueckkehr value).pc = k.pc := by
          simp only [Rahmen.rueckkehr, hstack]
        have funEq : (r.rueckkehr value).funktion = k.funktion := by
          simp only [Rahmen.rueckkehr, hstack]
        have kfun : k.funktion = none := funEq.symm.trans outfun
        rw [pcEq]
        exact here.2 k (by rw [hstack]; exact List.mem_cons_self) kfun
  · intro k mem kfun
    cases hstack : r.fortsetzungen with
    | nil =>
        have fs : (r.rueckkehr value).fortsetzungen = [] := by
          simp only [Rahmen.rueckkehr, hstack]
        rw [fs] at mem
        cases mem
    | cons k0 stack =>
        have fs : (r.rueckkehr value).fortsetzungen = stack := by
          simp only [Rahmen.rueckkehr, hstack]
        rw [fs] at mem
        exact here.2 k (by rw [hstack]; exact List.mem_cons_of_mem k0 mem) kfun

private theorem laderLage_auswerten (u : Ast.Unit) {r : Rahmen} {b : Befehl} {live : Nat → Bool}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some b) :
    LaderLage u (b.auswerten r live) := by
  by_cases hz : ∃ src target, b = .zurueck src target
  · rcases hz with ⟨src, target, rfl⟩
    have noDef : ∀ name ps res g skip m calls eff,
        (.zurueck src target : Befehl) ≠ .definiere name ps res g skip m calls eff := by
      intro n ps res g skip m calls eff eq
      cases eq
    have out := returnLage u here lookup noDef (by intro h; cases h)
      (value := (r.temp src).bind (wertIn target))
    simpa only [Befehl.auswerten] using out
  · by_cases hrvoid : b = .rueckVoid
    · subst b
      have noDef : ∀ name ps res g skip m calls eff,
          (.rueckVoid : Befehl) ≠ .definiere name ps res g skip m calls eff := by
        intro n ps res g skip m calls eff eq
        cases eq
      have out := returnLage u here lookup noDef (by intro h; cases h) (value := none)
      simpa only [Befehl.auswerten] using out
    · by_cases hrufe : ∃ name args bind, b = .rufe name args bind
      · rcases hrufe with ⟨name, args, bind, rfl⟩
        change LaderLage u (r.ruf name args bind)
        constructor
        · intro fout
          rcases ruf_funktion r name args bind with hf | hf
          · have rfun : r.funktion = none := hf.symm.trans fout
            have pcEq := ruf_none_pc r name args bind fout
            rw [pcEq]
            exact here.1 rfun
          · cases hf.symm.trans fout
        · intro k mem kfun
          rcases ruf_fortsetzungen r name args bind with hs | hs
          · rw [hs] at mem
            exact here.2 k mem kfun
          · rw [hs] at mem
            rcases List.mem_cons.mp mem with hk | memRest
            · subst k
              exact laderPcUnit_succVonLage u (here.1 (by simpa only [rufFortsetzung] using kfun)) lookup
                (by intro n ps res g skip m calls eff eq; cases eq)
                (by intro h; cases h)
            · exact here.2 k memRest kfun
      · by_cases hstarte : ∃ name, b = .starte name
        · rcases hstarte with ⟨name, rfl⟩
          change LaderLage u ((Befehl.starte name).auswerten r)
          constructor
          · intro outfun
            have rfun : r.funktion = none := by
              rcases starte_funktion_oder_named name r with hf | hf
              · exact hf.symm.trans outfun
              · cases hf.symm.trans outfun
            exact LaderPcUnit.ziel u (here.1 rfun) lookup rfl rfl outfun
          · intro k mem kfun
            rcases starte_fortsetzungen name r with hs | ⟨k0, hs, hkf, hkp⟩
            · rw [hs] at mem
              exact here.2 k mem kfun
            · rw [hs] at mem
              rcases List.mem_cons.mp mem with hk | memRest
              · subst k
                rw [hkp]
                exact laderPcUnit_succVonLage u (here.1 (hkf.symm.trans kfun)) lookup
                  (by intro n ps res g skip m calls eff eq; cases eq)
                  (by intro h; cases h)
              · exact here.2 k memRest kfun
        · by_cases hregion : ∃ receiver init, b = .bindeRegion receiver init
          · rcases hregion with ⟨receiver, init, rfl⟩
            change LaderLage u (r.bindeRegion receiver init live)
            have fields : (r.bindeRegion receiver init live).funktion = r.funktion ∧
                (r.bindeRegion receiver init live).fortsetzungen = r.fortsetzungen := by
              unfold Rahmen.bindeRegion
              simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
              repeat' first | exact ⟨rfl, rfl⟩ | split
            have pcStep : (r.bindeRegion receiver init live).pc = r.pc ∨
                (r.bindeRegion receiver init live).pc = r.pc + 1 := by
              unfold Rahmen.bindeRegion
              simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
              repeat' first | exact Or.inl rfl | exact Or.inr rfl | split
            constructor
            · intro f
              rcases pcStep with hp | hp
              · rw [hp]
                exact here.1 (fields.1.symm.trans f)
              · rw [hp]
                exact laderPcUnit_succVonLage u (here.1 (fields.1.symm.trans f)) lookup
                  (by intro n ps res g skip m calls eff eq; cases eq)
                  (by intro h; cases h)
            · intro k mem
              rw [fields.2] at mem
              exact here.2 k mem
          · have nrufe : ∀ name args bind, b ≠ .rufe name args bind := by
              intro name args bind eq
              exact hrufe ⟨name, args, bind, eq⟩
            have nstarte : ∀ name, b ≠ .starte name := by
              intro name eq
              exact hstarte ⟨name, eq⟩
            have nzurueck : ∀ src target, b ≠ .zurueck src target := by
              intro src target eq
              exact hz ⟨src, target, eq⟩
            have noRegion : ∀ receiver init, b ≠ .bindeRegion receiver init := by
              intro receiver init eq
              exact hregion ⟨receiver, init, eq⟩
            have fields : (b.auswerten r live).funktion = r.funktion ∧
                (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
              cases b with
              | rufe name args bind => exact (nrufe name args bind rfl).elim
              | starte name => exact (nstarte name rfl).elim
              | zurueck src target => exact (nzurueck src target rfl).elim
              | rueckVoid => exact (hrvoid rfl).elim
              | bindeRegion receiver init => exact (noRegion receiver init rfl).elim
              | _ =>
                  simp only [Befehl.auswerten, Rahmen.halt, Rahmen.installSchema,
                    Rahmen.schreibe, Rahmen.setzeMass, Rahmen.pass, Rahmen.bindeGelesen,
                    Rahmen.weiter, Zugriffsform.uebertrag, Fadenform.uebertrag, Id.run]
                  repeat' first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, trivial⟩ | split
            have hout : b.auswerten r = b.auswerten r live := by
              cases b with
              | bindeRegion receiver init => exact (noRegion receiver init rfl).elim
              | _ => rfl
            constructor
            · intro outfun
              have rfun : r.funktion = none := fields.1 ▸ outfun
              rw [← hout] at outfun ⊢
              exact LaderPcUnit.ziel u (here.1 rfun) lookup rfl rfl outfun
            · intro k mem kfun
              rw [fields.2] at mem
              exact here.2 k mem kfun

private theorem laderLage_formFelder (u : Ast.Unit) {r out : Rahmen} (here : LaderLage u r)
    (hf : out.funktion = r.funktion) (hs : out.fortsetzungen = r.fortsetzungen)
    (hp : out.pc = r.pc) : LaderLage u out := by
  constructor
  · intro f
    rw [hf] at f
    rw [hp]
    exact here.1 f
  · intro k mem
    rw [hs] at mem
    exact here.2 k mem

private theorem laderLage_formFelderSucc (u : Ast.Unit) {r out : Rahmen} (here : LaderLage u r)
    (hf : out.funktion = r.funktion) (hs : out.fortsetzungen = r.fortsetzungen)
    (hp : out.pc = r.pc + 1) {b : Befehl} (lookup : (programm u).code[r.pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) : LaderLage u out := by
  constructor
  · intro f
    rw [hf] at f
    rw [hp]
    exact laderPcUnit_succVonLage u (here.1 f) lookup noDef notEnde
  · intro k mem
    rw [hs] at mem
    exact here.2 k mem

private theorem zugriffLage (u : Ast.Unit) {r : Rahmen} {z : Zugriffsform} {v : Int}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some (.zugriff z)) :
    LaderLage u (z.uebertrag r v) := by
  have fields : (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
    cases z with
    | lade ziel region index typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split <;> exact ⟨rfl, rfl⟩
    | speichere region index quelle modus => exact ⟨rfl, rfl⟩
    | tausche ziel region index quelle typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split <;> exact ⟨rfl, rfl⟩
    | vergleicheTausche ziel region index erwartet neu typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split <;> exact ⟨rfl, rfl⟩
    | holeUndAddiere ziel region index betrag typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split <;> exact ⟨rfl, rfl⟩
    | erwarte ziel region index erwartet typ modus =>
        by_cases same : v = erwartet
        · simp only [Zugriffsform.uebertrag, same, Rahmen.bindeGelesen]
          split <;> exact ⟨rfl, rfl⟩
        · simp only [Zugriffsform.uebertrag, same]
          exact ⟨rfl, rfl⟩
    | veroeffentliche region index quelle modus => exact ⟨rfl, rfl⟩
    | zaun modus => exact ⟨rfl, rfl⟩
  have pcStep : (z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1 := by
    cases z with
    | lade ziel region index typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    | speichere region index quelle modus => exact Or.inr rfl
    | tausche ziel region index quelle typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    | vergleicheTausche ziel region index erwartet neu typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    | holeUndAddiere ziel region index betrag typ modus =>
        simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    | erwarte ziel region index erwartet typ modus =>
        by_cases same : v = erwartet
        · simp only [Zugriffsform.uebertrag, same, Rahmen.bindeGelesen]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · simp only [Zugriffsform.uebertrag, same]
          exact Or.inl rfl
    | veroeffentliche region index quelle modus => exact Or.inr rfl
    | zaun modus => exact Or.inr rfl
  rcases pcStep with hp | hp
  · exact laderLage_formFelder u here fields.1 fields.2 hp
  · exact laderLage_formFelderSucc u here fields.1 fields.2 hp lookup
      (by intro n ps res g skip m calls eff eq; cases eq)
      (by intro h; cases h)

private theorem fadenLage (u : Ast.Unit) {r : Rahmen} {z : Fadenform} {v : Int}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some (.faden z)) :
    LaderLage u (z.uebertrag r v) := by
  have fields : (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
    cases z with
    | starte ziel eintritt typ uebergabe =>
        simp only [Fadenform.uebertrag, Rahmen.bindeGelesen]
        split <;> exact ⟨rfl, rfl⟩
    | beende quelle => exact ⟨rfl, rfl⟩
    | verbinde ziel kind typ =>
        simp only [Fadenform.uebertrag, Rahmen.bindeGelesen]
        split <;> exact ⟨rfl, rfl⟩
    | wechsle kern kind => exact ⟨rfl, rfl⟩
    | kernStart kern kind => exact ⟨rfl, rfl⟩
  have pcStep : (z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1 := by
    cases z with
    | starte ziel eintritt typ uebergabe =>
        simp only [Fadenform.uebertrag, Rahmen.bindeGelesen]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    | beende quelle => exact Or.inl rfl
    | verbinde ziel kind typ =>
        simp only [Fadenform.uebertrag, Rahmen.bindeGelesen]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    | wechsle kern kind => exact Or.inr rfl
    | kernStart kern kind => exact Or.inr rfl
  rcases pcStep with hp | hp
  · exact laderLage_formFelder u here fields.1 fields.2 hp
  · exact laderLage_formFelderSucc u here fields.1 fields.2 hp lookup
      (by intro n ps res g skip m calls eff eq; cases eq)
      (by intro h; cases h)

theorem LaderLage.uebertrag (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some b)
    {live : Nat → Bool} {v : Int} : LaderLage u (b.uebertrag r live v) := by
  by_cases haccess : ∃ z, b = .zugriff z
  · rcases haccess with ⟨z, rfl⟩
    simpa only [Befehl.uebertrag] using zugriffLage u here lookup (z := z) (v := v)
  · by_cases hfaden : ∃ z, b = .faden z
    · rcases hfaden with ⟨z, rfl⟩
      simpa only [Befehl.uebertrag] using fadenLage u here lookup (z := z) (v := v)
    · have heq : b.uebertrag r live v = b.auswerten r live := by
        cases b with
        | zugriff z => exact (haccess ⟨z, rfl⟩).elim
        | faden z => exact (hfaden ⟨z, rfl⟩).elim
        | _ => rfl
      rw [heq]
      exact laderLage_auswerten u here lookup

end Gabbro.Core.Beobachtung
