/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/Sprung/RufSupplyKosten/Bau.lean
  Subject:   A call-row supply relation that also records the estimator's oracle
             cost. It mirrors `RufLiftBau` and keeps, at every priced call
             instruction, the name, the site, the charged cost and the reserve
             `extra` with `extra + site = cost`. For the table oracle this pins
             the reserve to the callee's table entry.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufLiftBau
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufLiftClean

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The function a call or loader entry resolves, before the machine evaluates it. -/
def rufName : Befehl → Option Identifier
  | .rufe name _ _ => some name
  | .starte name => some name
  | _ => none

/-- The per-layer call oracle: a callee costs its own table entry displaced by
    the site at which it is called. -/
def rufOracle (table : KostenTabelle) : Identifier → Nat → Option Nat :=
  fun callee site => (table.lookup callee).map (site + ·)

/-- Call-row supply with the estimator cost. The site is carried explicitly so
    that concatenating fragments does not change a call's own charge. A call
    with no priced row imposes nothing, as at the innermost activation level. -/
def RufSupplyKostenPlain (code : List Befehl) (rows suffix : KostenRestProfil)
    (oracle : Identifier → Nat → Option Nat) : Prop :=
  rows.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .ruf → ∀ row, rows[i]? = some row →
    ∃ next extra name cost site,
      (rows ++ suffix)[i + 1]? = some next ∧
      row = next.zahle (extra + 1) ∧
      rufName b = some name ∧ oracle name site = some cost ∧
      extra + site = cost

private theorem keinRuf_schritt (b : Befehl) (no : kostenTaktart b ≠ .ruf) :
    KeinRufbefehl [b] := keinRuf_einzel b no

theorem RufSupplyKostenPlain.nil (suffix : KostenRestProfil)
    (oracle : Identifier → Nat → Option Nat) : RufSupplyKostenPlain [] [] suffix oracle := by
  refine ⟨rfl, ?_⟩
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

theorem RufSupplyKostenPlain.of_keinRuf {code : List Befehl} {rows suffix : KostenRestProfil}
    {oracle : Identifier → Nat → Option Nat}
    (len : rows.length = code.length) (clean : KeinRufbefehl code) :
    RufSupplyKostenPlain code rows suffix oracle := by
  refine ⟨len, ?_⟩
  intro i b lookup art row hrow
  exact (clean i b lookup art).elim

theorem RufSupplyKostenPlain.append {code tail : List Befehl}
    {rows tailRows suffix : KostenRestProfil} {oracle : Identifier → Nat → Option Nat}
    (front : RufSupplyKostenPlain code rows (tailRows ++ suffix) oracle)
    (back : RufSupplyKostenPlain tail tailRows suffix oracle) :
    RufSupplyKostenPlain (code ++ tail) (rows ++ tailRows) suffix oracle := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  refine ⟨by simp only [List.length_append, len, tailLen], ?_⟩
  intro i b lookup art row hrow
  by_cases inside : i < code.length
  · have inside' : i < rows.length := by rwa [len]
    have hrow' : rows[i]? = some row := by
      rw [List.getElem?_append_left inside'] at hrow
      exact hrow
    obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
      step i b ((List.getElem?_append_left inside).symm.trans lookup) art row hrow'
    refine ⟨next, extra, name, cost, site, ?_, shape, named, hit, sum⟩
    simpa only [List.append_assoc] using successor
  · obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
      tailStep (i - code.length) b
        ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup) art row
        (by
          rw [List.getElem?_append_right] at hrow
          · simpa only [len] using hrow
          · rw [len]; omega)
    refine ⟨next, extra, name, cost, site, ?_, shape, named, hit, sum⟩
    rw [List.append_assoc]
    rw [List.getElem?_append_right]
    · have idx : i + 1 - rows.length = (i - code.length) + 1 := by
        rw [len]
        omega
      rw [idx]
      exact successor
    · rw [len]
      omega

/-- The reserve at a table-oracle call is exactly the callee's table entry. -/
theorem RufSupplyKostenPlain.reserve {table : KostenTabelle} {code : List Befehl}
    {rows suffix : KostenRestProfil}
    (supply : RufSupplyKostenPlain code rows suffix (rufOracle table)) :
    ∀ i b, code[i]? = some b → kostenTaktart b = .ruf → ∀ row, rows[i]? = some row →
      ∃ next extra name,
        (rows ++ suffix)[i + 1]? = some next ∧
        row = next.zahle (extra + 1) ∧
        rufName b = some name ∧ extra = (table.lookup name).getD 0 := by
  obtain ⟨len, step⟩ := supply
  intro i b lookup art row hrow
  obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
    step i b lookup art row hrow
  unfold rufOracle at hit
  cases found : table.lookup name with
  | none => simp only [found, Option.map_none, reduceCtorEq] at hit
  | some value =>
      simp only [found, Option.map_some, Option.some.injEq] at hit
      subst cost
      refine ⟨next, extra, name, successor, shape, named, ?_⟩
      simp only [found, Option.getD_some]
      omega

private theorem rufName_callCode_letzte (call : DirectCall scope) (bind : Option (Ty .value))
    {i : Nat} {b : Befehl}
    (lookup : (callCode call bind).code[i]? = some b) (art : kostenTaktart b = .ruf) :
    rufName b = some call.name := by
  obtain ⟨name, args, written, bEq, iEq⟩ := callCode_rufAmEnde call bind lookup art
  let argLen := (argsCode 0 call.args).code.length
  have lastEq : (callCode call bind).code[(callCode call bind).code.length - 1]? =
      some (callInstruction call bind) := by
    simp only [callCode, Fragment.anhaengen, Fragment.einzel]
    have lenEq : ((argsCode 0 call.args).code ++ [callInstruction call bind]).length = argLen + 1 := by
      simp only [List.length_append, List.length_singleton, argLen]
    rw [lenEq]
    have idx : argLen + 1 - 1 = argLen := by omega
    rw [idx, List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have lookLast : (callCode call bind).code[(callCode call bind).code.length - 1]? = some b := by
    simpa only [iEq] using lookup
  have bIs : b = callInstruction call bind := Option.some.inj (lookLast.symm.trans lastEq)
  have nameEq : name = call.name := by
    have eq := bEq.symm.trans bIs
    simp only [callInstruction, Befehl.rufe.injEq] at eq
    exact eq.1
  rw [bEq, nameEq]
  rfl

theorem stmtRufSupplyKosten_leaf (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) {tree : Stmt result before after}
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (leaf : IstRufBlattStmt tree) (rest : KostenRestProfil) :
    RufSupplyKostenPlain (stmt tree).code rows (tail :: rest) oracle := by
  cases tree <;> simp only [IstRufBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals
    simp only [stmtRestProfil] at profile
    obtain ⟨cost', _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    apply RufSupplyKostenPlain.of_keinRuf (by simp only [KostenRestZeile.vor_laenge])
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    repeat' first
      | apply KeinRufbefehl.append
      | exact expr_keinRuf _ _
      | exact KeinRufbefehl.nil
      | exact narrowCode_keinRuf _ _ _ _
      | exact narrowTest_keinRuf _ _ _ _
      | exact narrowFailureCode_keinRuf _
      | exact optionCode_keinRuf _ _
      | exact optionOperand_keinRuf _ _
      | exact argsCode_keinRuf _ _
      | exact accessCode_keinRuf _
      | exact releaseFragment_keinRuf _ _ _ _
      | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)

theorem stmtRestProfil_directCall_supplyKosten (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (result : Option (Ty .value))
    (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope)
    {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail (Stmt.directCall (result := result) call) = some rows)
    {cost : Nat}
    (estimate : schaetzeStmt oracle (Stmt.directCall (result := result) call) = some cost)
    {rest : KostenRestProfil} :
    RufSupplyKostenPlain (stmt (Stmt.directCall (result := result) call)).code rows (tail :: rest) oracle := by
  let site := fragmentKosten (callCode call none)
  let len := (callCode call none).code.length
  have hs : oracle call.name site = some cost := by
    simpa only [schaetzeStmt, site] using estimate
  have hsite : site ≤ cost := bound call.name site cost hs
  have lenEq : site = len := by
    simp only [site, len, fragmentKosten_laenge]
  have hlen : len ≤ cost := by omega
  have codeEq : (stmt (Stmt.directCall (result := result) call)).code =
      (callCode call none).code := by
    simp only [stmt, Fragment.mitScope]
  have rowLen : rows.length = len := by
    simpa only [len] using
      (stmtRestProfil_directCall_laenge result oracle pc tail call built)
  have lastRow := stmtRestProfil_directCall_letzteZeile result oracle pc tail call built hs hlen
  refine ⟨by simpa only [codeEq] using rowLen, ?_⟩
  intro i b lookup art row hrow
  obtain ⟨name, args, written, bEq, iEq⟩ :=
    callCode_rufAmEnde call none (by simpa only [codeEq] using lookup) art
  have named : rufName b = some call.name :=
    rufName_callCode_letzte call none (by simpa only [codeEq] using lookup) art
  subst b
  subst i
  have rowEq : row = tail.zahle (cost - len + 1) :=
    Option.some.inj (hrow.symm.trans lastRow)
  refine ⟨tail, cost - len, call.name, cost, site, ?_, rowEq, named, hs, ?_⟩
  · rw [List.getElem?_append_right]
    · have positive := callCode_laenge_pos call none
      have idx : (callCode call none).code.length - 1 + 1 - rows.length = 0 := by omega
      rw [idx]
      rfl
    · have positive := callCode_laenge_pos call none
      omega
  · omega

theorem stmtRestProfil_bindDirect_supplyKosten (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (result : Option (Ty .value))
    (pc : Nat) (tail : KostenRestZeile) (name : Identifier) (ordinary)
    (written : WrittenType) (valid) (call : DirectCall scope)
    {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail
      (Stmt.bindDirect (result := result) name ordinary written valid call) = some rows)
    {cost : Nat}
    (estimate : schaetzeStmt oracle
      (Stmt.bindDirect (result := result) name ordinary written valid call) = some cost)
    {rest : KostenRestProfil} :
    RufSupplyKostenPlain (stmt (Stmt.bindDirect (result := result) name ordinary written valid call)).code
      rows (tail :: rest) oracle := by
  let bind := some written.type
  let site := fragmentKosten (callCode call bind)
  let len := (callCode call bind).code.length
  have hs : oracle call.name site = some cost := by
    simpa only [schaetzeStmt, site, bind] using estimate
  have hsite : site ≤ cost := bound call.name site cost hs
  have lenEq : site = len := by
    simp only [site, len, fragmentKosten_laenge]
  have hlen : len ≤ cost := by omega
  have codeEq : (stmt (Stmt.bindDirect (result := result) name ordinary written valid call)).code =
      (callCode call bind).code := by
    simp only [stmt, Fragment.mitScope_code, bind]
  have rowLen : rows.length = len := by
    simpa only [len, bind] using
      (stmtRestProfil_bindDirect_laenge result oracle pc tail name ordinary written valid call built)
  have lastRow := stmtRestProfil_bindDirect_letzteZeile result oracle pc tail name ordinary
    written valid call built hs (by simpa only [len] using hlen)
  refine ⟨by simpa only [codeEq] using rowLen, ?_⟩
  intro i b lookup art row hrow
  obtain ⟨callee, args, written', bEq, iEq⟩ :=
    callCode_rufAmEnde call bind (by simpa only [codeEq, bind] using lookup) art
  have named : rufName b = some call.name :=
    rufName_callCode_letzte call bind (by simpa only [codeEq, bind] using lookup) art
  subst b
  subst i
  have rowEq : row = tail.zahle (cost - len + 1) :=
    Option.some.inj (hrow.symm.trans lastRow)
  refine ⟨tail, cost - len, call.name, cost, site, ?_, rowEq, named, hs, ?_⟩
  · rw [List.getElem?_append_right]
    · have positive := callCode_laenge_pos call bind
      have idx : (callCode call bind).code.length - 1 + 1 - rows.length = 0 := by omega
      rw [idx]
      rfl
    · have positive := callCode_laenge_pos call bind
      omega
  · omega

/-- The owner-carrying form at function, declaration and unit level. -/
def RufSupplyKosten (code : List Befehl) (places suffix : List (Option KostenRestOrt))
    (oracle : Identifier → Nat → Option Nat) : Prop :=
  places.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .ruf →
    ∀ owner row, places[i]? = some (some (⟨owner, row⟩ : KostenRestOrt)) →
      ∃ next extra name cost site,
        (places ++ suffix)[i + 1]? = some (some (⟨owner, next⟩ : KostenRestOrt)) ∧
        row = next.zahle (extra + 1) ∧ rufName b = some name ∧
        oracle name site = some cost ∧ extra + site = cost

theorem RufSupplyKosten.mapOwner (owner : Option Identifier) {code : List Befehl}
    {rows suffix : KostenRestProfil} {oracle : Identifier → Nat → Option Nat}
    (supply : RufSupplyKostenPlain code rows suffix oracle) :
    RufSupplyKosten code
      (rows.map (fun row => some (⟨owner, row⟩ : KostenRestOrt)))
      (suffix.map (fun row => some (⟨owner, row⟩ : KostenRestOrt))) oracle := by
  obtain ⟨len, step⟩ := supply
  refine ⟨by simp only [List.length_map, len], ?_⟩
  intro i b lookup art o row here
  rw [List.getElem?_map] at here
  cases hrow : rows[i]? with
  | none => simp only [hrow, Option.map_none, reduceCtorEq] at here
  | some plain =>
      simp only [hrow, Option.map_some, Option.some.injEq] at here
      have hpair : (⟨owner, plain⟩ : KostenRestOrt) = ⟨o, row⟩ := here
      have hoEq : owner = o := congrArg KostenRestOrt.name hpair
      have hrEq : plain = row := congrArg KostenRestOrt.zeile hpair
      subst o
      subst row
      obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
        step i b lookup art plain hrow
      refine ⟨next, extra, name, cost, site, ?_, shape, named, hit, sum⟩
      let attach : KostenRestZeile → Option KostenRestOrt :=
        fun r => some (KostenRestOrt.mk owner r)
      have mapped : (rows ++ suffix).map attach =
          rows.map attach ++ suffix.map attach := by
        simp only [List.map_append]
      rw [← mapped, List.getElem?_map, successor]
      rfl

theorem RufSupplyKosten.reserve {table : KostenTabelle} {code : List Befehl}
    {places suffix : List (Option KostenRestOrt)}
    (supply : RufSupplyKosten code places suffix (rufOracle table)) :
    ∀ i b, code[i]? = some b → kostenTaktart b = .ruf →
      ∀ owner row, places[i]? = some (some (⟨owner, row⟩ : KostenRestOrt)) →
        ∃ next extra name,
          (places ++ suffix)[i + 1]? = some (some (⟨owner, next⟩ : KostenRestOrt)) ∧
          row = next.zahle (extra + 1) ∧ rufName b = some name ∧
          extra = (table.lookup name).getD 0 := by
  obtain ⟨len, step⟩ := supply
  intro i b lookup art owner row here
  obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
    step i b lookup art owner row here
  unfold rufOracle at hit
  cases found : table.lookup name with
  | none => simp only [found, Option.map_none, reduceCtorEq] at hit
  | some value =>
      simp only [found, Option.map_some, Option.some.injEq] at hit
      subst cost
      refine ⟨next, extra, name, successor, shape, named, ?_⟩
      simp only [found, Option.getD_some]
      omega

theorem RufSupplyKosten.append {code tail : List Befehl}
    {places tailPlaces suffix : List (Option KostenRestOrt)}
    {oracle : Identifier → Nat → Option Nat}
    (front : RufSupplyKosten code places (tailPlaces ++ suffix) oracle)
    (back : RufSupplyKosten tail tailPlaces suffix oracle) :
    RufSupplyKosten (code ++ tail) (places ++ tailPlaces) suffix oracle := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  refine ⟨by simp only [List.length_append, len, tailLen], ?_⟩
  intro i b lookup art owner row here
  by_cases inside : i < code.length
  · have inside' : i < places.length := by rwa [len]
    have here' : places[i]? = some (some (⟨owner, row⟩ : KostenRestOrt)) := by
      rw [List.getElem?_append_left inside'] at here
      exact here
    obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
      step i b ((List.getElem?_append_left inside).symm.trans lookup) art owner row here'
    refine ⟨next, extra, name, cost, site, ?_, shape, named, hit, sum⟩
    simpa only [List.append_assoc] using successor
  · obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
      tailStep (i - code.length) b
        ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup) art owner row
        (by
          rw [List.getElem?_append_right] at here
          · simpa only [len] using here
          · rw [len]; omega)
    refine ⟨next, extra, name, cost, site, ?_, shape, named, hit, sum⟩
    rw [List.append_assoc]
    rw [List.getElem?_append_right]
    · have idx : i + 1 - places.length = (i - code.length) + 1 := by
        rw [len]
        omega
      rw [idx]
      exact successor
    · rw [len]
      omega

theorem RufSupplyKosten.weakenSuffix {code : List Befehl}
    {places suffix suffix' : List (Option KostenRestOrt)} {oracle : Identifier → Nat → Option Nat}
    (supply : RufSupplyKosten code places suffix oracle) :
    RufSupplyKosten code places (suffix ++ suffix') oracle := by
  obtain ⟨len, step⟩ := supply
  refine ⟨len, ?_⟩
  intro i b lookup art owner row here
  obtain ⟨next, extra, name, cost, site, successor, shape, named, hit, sum⟩ :=
    step i b lookup art owner row here
  refine ⟨next, extra, name, cost, site, ?_, shape, named, hit, sum⟩
  have within := (List.getElem?_eq_some_iff.mp successor).1
  rw [← List.append_assoc]
  rw [List.getElem?_append_left within]
  exact successor

theorem RufSupplyKosten.of_keinRuf {code : List Befehl}
    {places suffix : List (Option KostenRestOrt)} {oracle : Identifier → Nat → Option Nat}
    (len : places.length = code.length) (clean : KeinRufbefehl code) :
    RufSupplyKosten code places suffix oracle := by
  refine ⟨len, ?_⟩
  intro i b lookup art owner row here
  exact (clean i b lookup art).elim

end Gabbro.Core.Beobachtung
