module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderPcUebertrag

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem auswerten_erhaelt {b : Befehl} (r : Rahmen) (live : Nat → Bool)
    (nrufe : ∀ name args bind, b ≠ .rufe name args bind)
    (nstarte : ∀ name, b ≠ .starte name)
    (nzurueck : ∀ src target, b ≠ .zurueck src target)
    (nrueckvoid : b ≠ .rueckVoid) :
    (b.auswerten r live).funktion = r.funktion ∧
      (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.halt, Rahmen.installSchema,
    Rahmen.schreibe, Rahmen.setzeMass, Rahmen.pass, Zugriffsform.uebertrag,
    Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter, Rahmen.bindeRegion, Id.run, pure,
    Pure.pure, Monad.toApplicative]
  case rufe name args bind => exact False.elim (nrufe name args bind rfl)
  case starte name => exact False.elim (nstarte name rfl)
  case zurueck src target => exact False.elim (nzurueck src target rfl)
  case rueckVoid => exact False.elim (nrueckvoid rfl)
  all_goals
    repeat' split
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨trivial, trivial⟩

private theorem auswerten_live_unabhaengig (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (noRegion : ∀ receiver init, b ≠ .bindeRegion receiver init) :
    b.auswerten r live = b.auswerten r := by
  cases b <;> try rfl
  case bindeRegion receiver init => exact (noRegion receiver init rfl).elim

private theorem ruf_funktion_oder_pc (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    ((r.ruf name args bind).funktion = r.funktion ∧ (r.ruf name args bind).pc = r.pc) ∨
      (r.ruf name args bind).funktion = some name := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
  all_goals repeat' first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr rfl
    | split

private theorem ruf_fortsetzungen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).fortsetzungen = r.fortsetzungen ∨
      ∃ k, (r.ruf name args bind).fortsetzungen = k :: r.fortsetzungen ∧
        k.funktion = r.funktion ∧ k.pc = r.pc + 1 := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
  repeat' first
    | exact Or.inl rfl
    | split
  all_goals first
    | exact Or.inl rfl
    | refine Or.inr ⟨?_, rfl, rfl, rfl⟩ <;> rfl

private theorem eintrittArgumente_felder (r : Rahmen) {types : List (Ty .value)} {entry : Rahmen}
    (h : r.eintrittArgumente types = some entry) : entry.pc = r.pc ∧ entry.funktion = r.funktion := by
  revert entry
  unfold Rahmen.eintrittArgumente
  split
  · intro entry h
    cases h
    exact ⟨rfl, rfl⟩
  · split
    · intro entry h
      cases h
      exact ⟨rfl, rfl⟩
    · intro entry h
      cases h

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

private theorem returnLage (u : Ast.Unit) {r : Rahmen} {b : Befehl} (here : LaderLage u r)
    (lookup : (programm u).code[r.pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) {value : Option Dynamisch} : LaderLage u (r.rueckkehr value) := by
  constructor
  · intro outfun
    cases hstack : r.fortsetzungen with
    | nil =>
        have pcEq : (r.rueckkehr value).pc = r.pc + 1 := by
          unfold Rahmen.rueckkehr
          rw [hstack]
          rfl
        have funEq : (r.rueckkehr value).funktion = r.funktion := by
          unfold Rahmen.rueckkehr
          rw [hstack]
          rfl
        have rfun : r.funktion = none := funEq.symm.trans outfun
        rw [pcEq]
        exact laderPcUnit_succVonLage u (here.1 rfun) lookup noDef notEnde
    | cons k stack =>
        have pcEq : (r.rueckkehr value).pc = k.pc := by
          unfold Rahmen.rueckkehr
          rw [hstack]
          rfl
        have funEq : (r.rueckkehr value).funktion = k.funktion := by
          unfold Rahmen.rueckkehr
          rw [hstack]
          rfl
        have kfun : k.funktion = none := funEq.symm.trans outfun
        rw [pcEq]
        exact here.2 k (by simp only [hstack, List.mem_cons]) kfun
  · intro k mem kfun
    cases hstack : r.fortsetzungen with
    | nil =>
        have fs : (r.rueckkehr value).fortsetzungen = [] := by
          unfold Rahmen.rueckkehr
          rw [hstack]
          rfl
        rw [fs] at mem
        cases mem
    | cons k0 stack =>
        have fs : (r.rueckkehr value).fortsetzungen = stack := by
          unfold Rahmen.rueckkehr
          rw [hstack]
          rfl
        rw [fs] at mem
        exact here.2 k (List.mem_cons_of_mem k0 mem) kfun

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
        constructor
        · intro outfun
          unfold Befehl.auswerten
          rcases ruf_funktion_oder_pc r name args bind with ⟨hf, hp⟩ | hf
          · have rfun : r.funktion = none := hf.symm.trans outfun
            rw [hp]
            exact here.1 rfun
          · exact (hf.symm.trans outfun).elim
        · intro k mem kfun
          unfold Befehl.auswerten
          rcases ruf_fortsetzungen r name args bind with hs | ⟨kont, hs, hkf, hkp⟩
          · rw [hs] at mem
            exact here.2 k mem kfun
          · rw [hs] at mem
            rcases List.mem_cons.mp mem with hk | memRest
            · subst k
              have rfun : r.funktion = none := by simpa only [hkf] using kfun
              rw [hkp]
              have noDef : ∀ n ps res g skip m calls eff,
                  (.rufe name args bind : Befehl) ≠ .definiere n ps res g skip m calls eff := by
                intro n ps res g skip m calls eff eq
                cases eq
              exact laderPcUnit_succVonLage u (here.1 rfun) lookup noDef (by intro h; cases h)
            · exact here.2 k memRest kfun
      · by_cases hstarte : ∃ name, b = .starte name
        · rcases hstarte with ⟨name, rfl⟩
          constructor
          · intro outfun
            unfold Befehl.auswerten
            simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
            repeat' first
              | exact here.1 (by simpa only [Rahmen.halt] using outfun)
              | split
            all_goals
              first
              | exact here.1 (by simpa only [Rahmen.halt] using outfun)
              | cases outfun
          · intro k mem kfun
            unfold Befehl.auswerten
            simp only [Id.run, pure, Pure.pure, Monad.toApplicative]
            repeat' first
              | exact here.2 k mem kfun
              | split
            all_goals
              first
              | exact here.2 k mem kfun
              | rcases List.mem_cons.mp mem with hk | memRest
                · subst k
                  have noDef : ∀ n ps res g skip m calls eff,
                      (.starte name : Befehl) ≠ .definiere n ps res g skip m calls eff := by
                    intro n ps res g skip m calls eff eq
                    cases eq
                  exact laderPcUnit_succVonLage u (here.1 (by simpa using kfun)) lookup noDef (by intro h; cases h)
                · exact here.2 k memRest kfun
        · have nrufe : ∀ name args bind, b ≠ .rufe name args bind := by
            intro name args bind eq
            exact hrufe ⟨name, args, bind, eq⟩
          have nstarte : ∀ name, b ≠ .starte name := by
            intro name eq
            exact hstarte ⟨name, eq⟩
          have nzurueck : ∀ src target, b ≠ .zurueck src target := by
            intro src target eq
            exact hz ⟨src, target, eq⟩
          constructor
          · intro outfun
            have fields := auswerten_erhaelt r live nrufe nstarte nzurueck hrvoid
            have rfun : r.funktion = none := fields.1 ▸ outfun
            have hout : b.auswerten r live = b.auswerten r :=
              auswerten_live_unabhaengig b r live (fun rec init h =>
                cases b <;> simp only at h)
            rw [hout] at outfun ⊢
            exact LaderPcUnit.ziel u (here.1 rfun) lookup rfl (b.auswerten r) outfun
          · intro k mem kfun
            have fields := auswerten_erhaelt r live nrufe nstarte nzurueck hrvoid
            rw [fields.2] at mem
            exact here.2 k mem kfun

private theorem zugriffLage (u : Ast.Unit) {r : Rahmen} {z : Zugriffsform} {v : Int}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some (.zugriff z)) :
    LaderLage u (z.uebertrag r v) := by
  have fields : (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
    cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.weiter]
    all_goals first
      | exact ⟨rfl, rfl⟩
      | split <;> exact ⟨rfl, rfl⟩
  have pcStep : (z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1 := by
    cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.weiter]
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | split <;> first | exact Or.inl rfl | exact Or.inr rfl
  constructor
  · intro outfun
    have rfun : r.funktion = none := fields.1 ▸ outfun
    rcases pcStep with hp | hp
    · rw [hp]
      exact here.1 rfun
    · rw [hp]
      have noDef : ∀ name ps res g skip m calls eff,
          (.zugriff z : Befehl) ≠ .definiere name ps res g skip m calls eff := by
        intro n ps res g skip m calls eff eq
        cases eq
      exact laderPcUnit_succVonLage u (here.1 rfun) lookup noDef (by intro h; cases h)
  · intro k mem kfun
    rw [fields.2] at mem
    exact here.2 k mem kfun

private theorem fadenLage (u : Ast.Unit) {r : Rahmen} {z : Fadenform} {v : Int}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some (.faden z)) :
    LaderLage u (z.uebertrag r v) := by
  have fields : (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
    cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.weiter]
    all_goals first
      | exact ⟨rfl, rfl⟩
      | split <;> exact ⟨rfl, rfl⟩
  have pcStep : (z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1 := by
    cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.weiter]
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | split <;> first | exact Or.inl rfl | exact Or.inr rfl
  constructor
  · intro outfun
    have rfun : r.funktion = none := fields.1 ▸ outfun
    rcases pcStep with hp | hp
    · rw [hp]
      exact here.1 rfun
    · rw [hp]
      have noDef : ∀ name ps res g skip m calls eff,
          (.faden z : Befehl) ≠ .definiere name ps res g skip m calls eff := by
        intro n ps res g skip m calls eff eq
        cases eq
      exact laderPcUnit_succVonLage u (here.1 rfun) lookup noDef (by intro h; cases h)
  · intro k mem kfun
    rw [fields.2] at mem
    exact here.2 k mem kfun

theorem LaderLage.uebertrag (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    (here : LaderLage u r) (lookup : (programm u).code[r.pc]? = some b)
    {live : Nat → Bool} {v : Int} : LaderLage u (b.uebertrag r live v) := by
  cases b with
  | zugriff z =>
      simpa only [Befehl.uebertrag] using zugriffLage u here lookup (z := z) (v := v)
  | faden z =>
      simpa only [Befehl.uebertrag] using fadenLage u here lookup (z := z) (v := v)
  | _ =>
      have heq : b.uebertrag r live v = b.auswerten r live := by
        cases b <;> simp only [Befehl.uebertrag]
      rw [heq]
      exact laderLage_auswerten u here lookup

end Gabbro.Core.Beobachtung
