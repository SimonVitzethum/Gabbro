module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufLiftBau

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem RufSupplyOrt.of_keinRuf {code : List Befehl} {places suffix : List (Option KostenRestOrt)}
    (len : places.length = code.length) (clean : KeinRufbefehl code) :
    RufSupplyOrt code places suffix := by
  refine ⟨len, ?_⟩
  intro i b lookup art owner row here
  exact (clean i b lookup art).elim

theorem RufSupplyOrt.weaken {code : List Befehl} {places suffix suffix' : List (Option KostenRestOrt)}
    (supply : RufSupplyOrt code places suffix)
    (hatNachfolger : ∀ i b, code[i]? = some b → kostenTaktart b = .ruf → i + 1 < code.length) :
    RufSupplyOrt code places suffix' := by
  obtain ⟨len, step⟩ := supply
  refine ⟨len, ?_⟩
  intro i b lookup art owner row here
  obtain ⟨next, extra, successor, shape⟩ := step i b lookup art owner row here
  have inside : i + 1 < places.length := by
    rw [len]
    exact hatNachfolger i b lookup art
  have localSucc : places[i + 1]? = some (some ⟨owner, next⟩) := by
    rw [List.getElem?_append_left inside] at successor
    exact successor
  refine ⟨next, extra, ?_, shape⟩
  rw [List.getElem?_append_left inside]
  exact localSucc

theorem RufSupplyOrt.hatNachfolger {code : List Befehl} {places : List (Option KostenRestOrt)}
    (supply : RufSupplyOrt code places [])
    (allSome : ∀ i, i < places.length → ∃ owner row, places[i]? = some (some (⟨owner, row⟩ : KostenRestOrt))) :
    ∀ i b, code[i]? = some b → kostenTaktart b = .ruf → i + 1 < code.length := by
  obtain ⟨len, step⟩ := supply
  intro i b lookup art
  have within := (List.getElem?_eq_some_iff.mp lookup).1
  obtain ⟨owner, row, hpl⟩ := allSome i (by rw [len]; exact within)
  obtain ⟨next, extra, successor, shape⟩ := step i b lookup art owner row hpl
  have withinSucc := (List.getElem?_eq_some_iff.mp successor).1
  simpa only [List.length_append, List.length_nil, len, Nat.add_zero] using withinSucc

theorem rufSupplyOrt_vor (owner : Option Identifier) (continuation : KostenRestZeile)
    (code : List Befehl) (suffix : List (Option KostenRestOrt))
    (hatNachfolger : ∀ i b, code[i]? = some b → kostenTaktart b = .ruf → i + 1 < code.length) :
    RufSupplyOrt code ((continuation.vor code.length).map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) suffix := by
  refine ⟨by simp only [List.length_map, KostenRestZeile.vor_laenge], ?_⟩
  intro i b lookup art o row here
  rw [List.getElem?_map] at here
  cases hrow : (continuation.vor code.length)[i]? with
  | none => simp only [hrow, Option.map_none, reduceCtorEq] at here
  | some plain =>
      simp only [hrow, Option.map_some, Option.some.injEq] at here
      have hpair : (⟨owner, plain⟩ : KostenRestOrt) = ⟨o, row⟩ := here
      have hoEq : owner = o := congrArg KostenRestOrt.name hpair
      have hrEq : plain = row := congrArg KostenRestOrt.zeile hpair
      subst o
      subst row
      have inside : i + 1 < code.length := hatNachfolger i b lookup art
      refine ⟨continuation.zahle (code.length - (i + 1)), 0, ?_, ?_⟩
      · rw [List.getElem?_append_left]
        · rw [List.getElem?_map, KostenRestZeile.vor_an continuation code.length (i + 1) inside]
          rfl
        · simp only [List.length_map, KostenRestZeile.vor_laenge]
          exact inside
      · have rowEq : plain = continuation.zahle (code.length - i) :=
          Option.some.inj (hrow.symm.trans (KostenRestZeile.vor_an continuation code.length i (by omega)))
        rw [rowEq]
        simp only [KostenRestZeile.zahle, Nat.zero_add]
        congr 1
        omega

private theorem measurePrologue_keinRuf (measure : Option (Measure scope)) :
    KeinRufbefehl (measurePrologue measure).code := by
  cases measure with
  | none => simpa only [measurePrologue, Fragment.leer] using (KeinRufbefehl.nil : KeinRufbefehl [])
  | some m =>
      simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel]
      exact KeinRufbefehl.append (expr_keinRuf 0 m.expression)
        (keinRuf_einzel (.pruefeMass 0) (by intro art; simp only [kostenTaktart] at art; cases art))

private theorem tabelle_oracleGut (table : KostenTabelle) :
    oracleGut (fun callee site => (table.lookup callee).map (site + ·)) := by
  intro name site value found
  cases lookup : table.lookup name with
  | none => simp only [lookup, Option.map_none, reduceCtorEq] at found
  | some cost =>
      simp only [lookup, Option.map_some, Option.some.injEq] at found
      subst value
      omega

theorem funktionRestProfil_rufSupplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) (name : Identifier)
    {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc measure body = some rows)
    (suffix : List (Option KostenRestOrt)) :
    RufSupplyOrt
      ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      (rows.map (fun row => Option.map (KostenRestOrt.mk (some name)) row)) suffix := by
  unfold funktionRestProfil at profile
  cases inner with
  | none =>
      cases profile
      let prolog := (measurePrologue measure).code.length
      let bodyLen := (bracedBlock body).code.length
      refine ⟨by
        simp only [List.length_map, List.length_append, KostenRestZeile.vor_laenge,
          List.length_replicate, List.length_singleton]
        omega, ?_⟩
      intro i b lookup art owner row here
      by_cases inProlog : i < prolog
      · have inProlog' : i < (measurePrologue measure).code.length := by simpa only [prolog] using inProlog
        have lookupAssoc : ((measurePrologue measure).code ++
            ((bracedBlock body).code ++ [Befehl.rueckVoid]))[i]? = some b := by
          simpa only [List.append_assoc] using lookup
        exact ((measurePrologue_keinRuf measure) i b
          ((List.getElem?_append_left inProlog').symm.trans lookupAssoc) art).elim
      · have lower : prolog ≤ i := Nat.le_of_not_gt inProlog
        have withinAll := (List.getElem?_eq_some_iff.mp lookup).1
        have codeLen : ((measurePrologue measure).code ++ (bracedBlock body).code ++ [Befehl.rueckVoid]).length =
            prolog + bodyLen + 1 := by
          simp only [prolog, bodyLen, List.length_append, List.length_singleton]
        have withinNum : i < prolog + bodyLen + 1 := by simpa only [codeLen] using withinAll
        simp only [List.map_append] at here
        rw [List.getElem?_append_right
          (by simpa only [List.length_map, KostenRestZeile.vor_laenge, prolog] using lower)] at here
        simp only [List.length_map, KostenRestZeile.vor_laenge, prolog] at here
        rw [List.getElem?_map] at here
        have hrepNone : (List.replicate (bodyLen + 1) none)[i - prolog]? = some (none : Option KostenRestZeile) := by
          rw [List.getElem?_replicate]
          split
          · rfl
          · omega
        rw [hrepNone] at here
        simp only [Option.map_some, Option.map_none] at here
        cases here
  | some table =>
      obtain ⟨bodyCost, hcost, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let oracle := fun callee site => (table.lookup callee).map (site + ·)
      let bound := tabelle_oracleGut table
      let returnRow : KostenRestZeile := ⟨1, []⟩
      let prolog := (measurePrologue measure).code.length
      let allRows : KostenRestProfil :=
        (returnRow.zahle bodyCost).vor (measurePrologue measure).code.length ++ bodyRows ++ [returnRow]
      let owner := some name
      have base : RufSupplyOrt
          ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
          (allRows.map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) [] := by
        have prologS : RufSupplyOrt (measurePrologue measure).code
            (((returnRow.zahle bodyCost).vor (measurePrologue measure).code.length).map (fun row => some (⟨owner, row⟩ : KostenRestOrt)))
            ((bodyRows.map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) ++
              [some (⟨owner, returnRow⟩ : KostenRestOrt)]) :=
          RufSupplyOrt.of_keinRuf (by simp only [List.length_map, KostenRestZeile.vor_laenge])
            (measurePrologue_keinRuf measure)
        have bodyS : RufSupplyOrt (bracedBlock body).code
            (bodyRows.map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) [some (⟨owner, returnRow⟩ : KostenRestOrt)] := by
          have plain := bracedRestProfil_rufSupply oracle bound (pc + prolog) returnRow body bodyProfile []
          exact plain.mapOwner owner
        have retS : RufSupplyOrt [.rueckVoid] [some (⟨owner, returnRow⟩ : KostenRestOrt)] [] :=
          RufSupplyOrt.of_keinRuf rfl
            (keinRuf_einzel .rueckVoid (by intro art; simp only [kostenTaktart] at art; cases art))
        have mapped : (allRows.map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) =
            (((returnRow.zahle bodyCost).vor (measurePrologue measure).code.length).map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) ++
              (bodyRows.map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) ++ [some (⟨owner, returnRow⟩ : KostenRestOrt)] := by
          simp only [allRows, List.map_append, List.map_cons, List.map_nil]
        rw [mapped]
        simpa only [List.append_assoc, List.singleton_append] using
          (RufSupplyOrt.append (RufSupplyOrt.append prologS bodyS) retS)
      have total : RufSupplyOrt
          ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
          (List.map (fun row => Option.map (KostenRestOrt.mk (some name)) row) (allRows.map some)) [] := by
        simpa only [owner, List.map_map, Function.comp_def, Option.map_some] using base
      apply RufSupplyOrt.weaken total
      intro i b lookup art
      have within := (List.getElem?_eq_some_iff.mp lookup).1
      let code := (measurePrologue measure).code ++ (bracedBlock body).code ++ [Befehl.rueckVoid]
      have lastIs : code[code.length - 1]? = some Befehl.rueckVoid := by
        have lenEq : code.length = ((measurePrologue measure).code ++ (bracedBlock body).code).length + 1 := by
          simp only [code, List.length_append, List.length_singleton]
        rw [lenEq]
        have idx : ((measurePrologue measure).code ++ (bracedBlock body).code).length + 1 - 1 =
            ((measurePrologue measure).code ++ (bracedBlock body).code).length := by omega
        rw [idx, List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
      have notLast : i ≠ code.length - 1 := by
        intro same
        subst i
        have lookupLast : code[code.length - 1]? = some b := by simpa only [code] using lookup
        have bEq : b = Befehl.rueckVoid := Option.some.inj (lookupLast.symm.trans lastIs)
        subst b
        simp only [kostenTaktart] at art
        cases art
      have withinCode : i < code.length := by simpa only [code] using within
      simpa only [code] using (show i + 1 < code.length by omega)
end Gabbro.Core.Beobachtung
