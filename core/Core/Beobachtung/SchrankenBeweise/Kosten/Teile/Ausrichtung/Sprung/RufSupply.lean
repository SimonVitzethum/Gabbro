module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RufProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.SchleifenBudget
public import Core.Ast.Program.Control

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- No instruction of a band opens an activation. -/
def KeinRufbefehl (code : List Befehl) : Prop :=
  ∀ (i : Nat) (b : Befehl), code[i]? = some b → kostenTaktart b ≠ .ruf

private theorem rufe_nichtAusdruck (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) (room : Nat) :
    ¬ (Befehl.rufe name args bind).Ausdrucksschritt room := by
  intro h
  obtain ⟨_, hall⟩ := h
  have out := hall (Rahmen.start [])
  simp [Befehl.auswerten, Rahmen.ruf, Funktion.finde, Rahmen.start, Rahmen.halt] at out

private theorem starte_nichtAusdruck (name : Identifier) (room : Nat) :
    ¬ (Befehl.starte name).Ausdrucksschritt room := by
  intro h
  obtain ⟨_, hall⟩ := h
  have out := hall (Rahmen.start [])
  simp [Befehl.auswerten, Funktion.finde, Rahmen.start, Rahmen.halt] at out

theorem ausdruckscode_keinRuf {code : List Befehl} (h : Ausdruckscode code) : KeinRufbefehl code := by
  unfold KeinRufbefehl
  intro i b lookup art
  have step := h i b lookup
  cases b with
  | rufe name args bind => exact (rufe_nichtAusdruck name args bind _ step).elim
  | starte name => exact (starte_nichtAusdruck name _ step).elim
  | _ => simp only [kostenTaktart] at art; cases art

theorem expr_keinRuf (slot : Nat) (tree : Expr scope type) :
    KeinRufbefehl (expr slot tree).code :=
  ausdruckscode_keinRuf (expr_ausdruckscode slot tree)

theorem KeinRufbefehl.nil : KeinRufbefehl [] := by
  unfold KeinRufbefehl
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

theorem KeinRufbefehl.append {code tail : List Befehl}
    (front : KeinRufbefehl code) (back : KeinRufbefehl tail) :
    KeinRufbefehl (code ++ tail) := by
  unfold KeinRufbefehl at front back ⊢
  intro i b lookup art
  by_cases inside : i < code.length
  · exact front i b ((List.getElem?_append_left inside).symm.trans lookup) art
  · exact back (i - code.length) b
      ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup) art

theorem argsCode_keinRuf (slot : Nat) (args : List (TypedExpr scope)) :
    KeinRufbefehl (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => simpa only [argsCode, Fragment.leer] using (KeinRufbefehl.nil : KeinRufbefehl [])
  | cons head tail ih =>
      simpa only [argsCode, Fragment.anhaengen] using
        KeinRufbefehl.append (expr_keinRuf slot head.2) (ih (slot + 1))

/-- The only activation-opening instruction of a call fragment is its final one. -/
theorem callCode_rufAmEnde (call : DirectCall scope) (bind : Option (Ty .value)) {i : Nat} {b : Befehl}
    (lookup : (callCode call bind).code[i]? = some b) (art : kostenTaktart b = .ruf) :
    ∃ (name : Identifier) (args : List (Ty .value)) (written : Option (Ty .value)),
      b = .rufe name args written ∧ i = (callCode call bind).code.length - 1 := by
  let argLen := (argsCode 0 call.args).code.length
  let instr := callInstruction call bind
  have look : ((argsCode 0 call.args).code ++ [instr])[i]? = some b := by
    simpa only [callCode, Fragment.anhaengen, Fragment.einzel, instr] using lookup
  have withinLook := (List.getElem?_eq_some_iff.mp look).1
  simp only [List.length_append, List.length_cons, List.length_nil] at withinLook
  by_cases inside : i < argLen
  · have noRuf := argsCode_keinRuf 0 call.args i b
      ((List.getElem?_append_left inside).symm.trans look)
    exact (noRuf art).elim
  · have lower : argLen ≤ i := Nat.le_of_not_gt inside
    have idx : i - argLen = 0 := by omega
    have endLook : [instr][i - argLen]? = some b := by
      simpa only [List.getElem?_append_right lower] using look
    simp only [idx, List.getElem?_cons_zero] at endLook
    have bEq : b = instr := by simpa only [Option.some.injEq] using endLook.symm
    subst b
    simp only [instr, callInstruction]
    refine ⟨call.name, call.args.map Sigma.fst, bind, rfl, ?_⟩
    simp only [callCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
      List.length_cons, List.length_nil] at withinLook ⊢
    omega

/-- At a call instruction the row pays the successor, one own tick and the
    deeper budget of the callee. The first row after the band is the successor. -/
def RufSupply (code : List Befehl) (rows suffix : KostenRestProfil) : Prop :=
  rows.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .ruf →
    ∃ next extra,
      (rows ++ suffix)[i + 1]? = some next ∧
      rows[i]? = some (next.zahle (extra + 1))

theorem RufSupply.nil (suffix : KostenRestProfil) : RufSupply [] [] suffix := by
  refine ⟨rfl, ?_⟩
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

theorem RufSupply.append {code tail : List Befehl} {rows tailRows suffix : KostenRestProfil}
    (front : RufSupply code rows (tailRows ++ suffix))
    (back : RufSupply tail tailRows suffix) :
    RufSupply (code ++ tail) (rows ++ tailRows) suffix := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  refine ⟨by simp only [List.length_append, len, tailLen], ?_⟩
  intro i b lookup art
  by_cases inside : i < code.length
  · obtain ⟨next, extra, successor, shape⟩ :=
      step i b ((List.getElem?_append_left inside).symm.trans lookup) art
    refine ⟨next, extra, ?_, ?_⟩
    · simpa only [List.append_assoc] using successor
    · rw [List.getElem?_append_left (by rwa [len])]
      exact shape
  · have lower : code.length ≤ i := Nat.le_of_not_gt inside
    obtain ⟨next, extra, successor, shape⟩ :=
      tailStep (i - code.length) b
        ((List.getElem?_append_right lower).symm.trans lookup) art
    refine ⟨next, extra, ?_, ?_⟩
    · rw [List.append_assoc]
      rw [List.getElem?_append_right]
      · have idx : i + 1 - rows.length = (i - code.length) + 1 := by
          rw [len]
          omega
        rw [idx]
        exact successor
      · rw [len]
        omega
    · rw [List.getElem?_append_right]
      · simpa only [len] using shape
      · rw [len]
        omega

theorem RufSupply.of_keinRuf {code : List Befehl} {rows suffix : KostenRestProfil}
    (len : rows.length = code.length) (clean : KeinRufbefehl code) : RufSupply code rows suffix := by
  refine ⟨len, ?_⟩
  intro i b lookup art
  unfold KeinRufbefehl at clean
  exact (clean i b lookup art).elim

/-- Attaching one owner to every row, including the continuation suffix. -/
def RufSupplyOrt (code : List Befehl) (places suffix : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ i b, code[i]? = some b → kostenTaktart b = .ruf →
    ∀ owner row, places[i]? = some (some ⟨owner, row⟩) →
      ∃ next extra,
        (places ++ suffix)[i + 1]? = some (some ⟨owner, next⟩) ∧
        row = next.zahle (extra + 1)

theorem RufSupply.mapOwner (owner : Option Identifier) {code : List Befehl}
    {rows suffix : KostenRestProfil} (supply : RufSupply code rows suffix) :
    RufSupplyOrt code
      (rows.map (fun row => some ⟨owner, row⟩))
      (suffix.map (fun row => some ⟨owner, row⟩)) := by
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
      obtain ⟨next, extra, successor, shape⟩ := step i b lookup art
      have rowEq : plain = next.zahle (extra + 1) := Option.some.inj (hrow.symm.trans shape)
      refine ⟨next, extra, ?_, rowEq⟩
      let attach : KostenRestZeile → Option KostenRestOrt :=
        fun r => some (KostenRestOrt.mk owner r)
      have mapped : (rows ++ suffix).map attach =
          rows.map attach ++ suffix.map attach := by
        simp only [List.map_append]
      rw [← mapped, List.getElem?_map, successor]
      rfl

theorem stmtRestProfil_directCall_supplySuffix (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (result : Option (Ty .value))
    (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope)
    {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail (Stmt.directCall (result := result) call) = some rows)
    {cost : Nat}
    (estimate : schaetzeStmt oracle (Stmt.directCall (result := result) call) = some cost)
    {rest : KostenRestProfil} :
    RufSupply (stmt (Stmt.directCall (result := result) call)).code rows (tail :: rest) := by
  have base := stmtRestProfil_directCall_supply oracle bound result pc tail call built estimate
  simpa only [List.nil_append] using
    (RufSupply.append (code := (stmt (Stmt.directCall (result := result) call)).code)
      (rows := rows) (tailRows := [tail]) (suffix := rest) base (RufSupply.nil rest))

theorem RufSupplyOrt.append {code tail : List Befehl}
    {places tailPlaces suffix : List (Option KostenRestOrt)}
    (front : RufSupplyOrt code places (tailPlaces ++ suffix))
    (back : RufSupplyOrt tail tailPlaces suffix) :
    RufSupplyOrt (code ++ tail) (places ++ tailPlaces) suffix := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  refine ⟨by simp only [List.length_append, len, tailLen], ?_⟩
  intro i b lookup art owner row here
  by_cases inside : i < code.length
  · have inside' : i < places.length := by rwa [len]
    have here' : places[i]? = some (some ⟨owner, row⟩) := by
      rw [List.getElem?_append_left inside'] at here
      exact here
    obtain ⟨next, extra, successor, shape⟩ :=
      step i b ((List.getElem?_append_left inside).symm.trans lookup) art owner row here'
    refine ⟨next, extra, ?_, shape⟩
    simpa only [List.append_assoc] using successor
  · have lower : code.length ≤ i := Nat.le_of_not_gt inside
    have lower' : places.length ≤ i := by rw [len]; exact lower
    have here' : tailPlaces[i - code.length]? = some (some ⟨owner, row⟩) := by
      rw [List.getElem?_append_right lower'] at here
      simpa only [len] using here
    obtain ⟨next, extra, successor, shape⟩ :=
      tailStep (i - code.length) b
        ((List.getElem?_append_right lower).symm.trans lookup) art owner row here'
    refine ⟨next, extra, ?_, shape⟩
    rw [List.append_assoc]
    rw [List.getElem?_append_right]
    · have idx : i + 1 - places.length = (i - code.length) + 1 := by
        rw [len]
        omega
      rw [idx]
      exact successor
    · rw [len]
      omega

/-- A direct-call statement pays the callee at its final instruction; the
    following row is exactly the statement's continuation. -/
theorem stmtRestProfil_directCall_supply (oracle : Identifier → Nat → Option Nat)
    (bound : oracleGut oracle) (result : Option (Ty .value))
    (pc : Nat) (tail : KostenRestZeile) (call : DirectCall scope)
    {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail (Stmt.directCall (result := result) call) = some rows)
    {cost : Nat}
    (estimate : schaetzeStmt oracle (Stmt.directCall (result := result) call) = some cost) :
    RufSupply (stmt (Stmt.directCall (result := result) call)).code rows [tail] := by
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
  intro i b lookup art
  obtain ⟨name, args, written, bEq, iEq⟩ :=
    callCode_rufAmEnde call none (by simpa only [codeEq] using lookup) art
  subst b
  subst i
  refine ⟨tail, cost - len, ?_, ?_⟩
  · rw [List.getElem?_append_right]
    · have positive := callCode_laenge_pos call none
      have idx : (callCode call none).code.length - 1 + 1 - rows.length = 0 := by omega
      rw [idx]
      rfl
    · have positive := callCode_laenge_pos call none
      omega
  · exact lastRow

end Gabbro.Core.Beobachtung
