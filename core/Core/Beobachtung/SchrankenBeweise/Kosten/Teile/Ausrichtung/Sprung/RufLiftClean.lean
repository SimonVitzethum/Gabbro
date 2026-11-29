module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.RufSupply

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik


theorem stmtRufSupply_code_pos (tree : Stmt result before after) : 0 < (stmt tree).code.length := by
  cases tree <;> simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
    List.length_append, List.length_singleton, callCode, releaseFragment]
  all_goals try omega
  case access form =>
    cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton] <;> omega
  case narrowElse source _ _ lower upper _ failure =>
    simp only [narrowCode, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton]
    omega

theorem keinRuf_einzel (b : Befehl) (no : kostenTaktart b ≠ .ruf) : KeinRufbefehl [b] := by
  unfold KeinRufbefehl
  intro i x lookup art
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst x
      exact no art
  | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at lookup

theorem optionOperand_keinRuf (slot : Nat) (value : OptionInitializer scope count) :
    KeinRufbefehl (optionOperand slot value).code := by
  cases value with
  | absent => simpa only [optionOperand, Fragment.leer] using (KeinRufbefehl.nil : KeinRufbefehl [])
  | present value _ => simpa only [optionOperand] using expr_keinRuf slot value

theorem optionInstruction_keinRuf (slot : Nat) (value : OptionInitializer scope count) :
    KeinRufbefehl (Fragment.einzel (optionInstruction slot value)).code := by
  change KeinRufbefehl [optionInstruction slot value]
  apply keinRuf_einzel
  intro art
  simp only [optionInstruction, kostenTaktart] at art
  cases art

theorem optionCode_keinRuf (slot : Nat) (value : OptionInitializer scope count) :
    KeinRufbefehl (optionCode slot value).code := by
  simp only [optionCode, Fragment.anhaengen]
  exact KeinRufbefehl.append (optionOperand_keinRuf slot value) (optionInstruction_keinRuf slot value)

theorem accessCode_keinRuf (form : Access before after) : KeinRufbefehl (accessCode form).code := by
  cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | apply KeinRufbefehl.append
      | exact expr_keinRuf _ _
      | exact keinRuf_einzel _ (by intro art; simp only [kostenTaktart] at art; cases art)

theorem narrowTest_keinRuf (source : Nat) (lower upper : Int) (failureLength : Nat) :
    KeinRufbefehl (narrowTest source lower upper failureLength) := by
  unfold KeinRufbefehl
  intro i b lookup art
  have mem := List.mem_of_getElem? lookup
  simp only [narrowTest, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases lower <;> cases upper <;> simp only [signedLiteral, kostenTaktart] at art <;> cases art

theorem narrowFailureCode_keinRuf (failure : NarrowFailure result scope) :
    KeinRufbefehl (narrowFailureCode failure).code := by
  cases failure with
  | void _ =>
      simpa only [narrowFailureCode, Fragment.einzel] using
        (keinRuf_einzel .rueckVoid (by intro art; simp only [kostenTaktart] at art; cases art))
  | value _ payload _ =>
      simpa only [narrowFailureCode, Fragment.anhaengen, Fragment.einzel] using
        (KeinRufbefehl.append (expr_keinRuf 0 payload)
          (keinRuf_einzel (.zurueck 0 _) (by intro art; simp only [kostenTaktart] at art; cases art)))

theorem narrowCode_keinRuf (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : KeinRufbefehl (narrowCode source lower upper failure).code := by
  simp only [narrowCode, Fragment.anhaengen, Fragment.einzel]
  exact KeinRufbefehl.append
    (KeinRufbefehl.append (narrowTest_keinRuf _ _ _ _) (narrowFailureCode_keinRuf _))
    (keinRuf_einzel (.bindeWert 2 _ false) (by intro art; simp only [kostenTaktart] at art; cases art))

theorem releaseFragment_keinRuf (channel source : Nat) (secret : Bool)
    (projection : ReleaseProjektion) :
    KeinRufbefehl (releaseFragment channel source secret projection).code := by
  simp only [releaseFragment, Fragment.einzel]
  exact keinRuf_einzel (.release channel source secret _ _) (by intro art; simp only [kostenTaktart] at art; cases art)

/-- Statements with a call or a loop are handled separately; every other
    statement emits straight-line code without a call. -/
def IstRufBlattStmt (tree : Stmt result before after) : Prop :=
  match tree with
  | .whileBounded .. | .forRange .. | .ite .. | .variantMatch .. | .forever ..
  | .directCall .. | .bindDirect .. => False
  | _ => True

theorem stmtRufSupply_leaf (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) {tree : Stmt result before after}
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (leaf : IstRufBlattStmt tree) (rest : KostenRestProfil) :
    RufSupply (stmt tree).code rows (tail :: rest) := by
  cases tree <;> simp only [IstRufBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals
    simp only [stmtRestProfil] at profile
    obtain ⟨cost', _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    refine RufSupply.of_keinRuf (by simp only [KostenRestZeile.vor_laenge]) ?_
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

private theorem some_bind_some {α β} (x : Option α) (f : α → Option β) {b : β}
    (h : x.bind f = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => simp only [Option.bind_none, reduceCtorEq] at h
  | some a => exact ⟨a, rfl, h⟩

theorem stmtRestProfil_bindDirect_laenge (result : Option (Ty .value))
    (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (name : Identifier) (ordinary)
    (written : WrittenType) (valid) (call : DirectCall scope) {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail
      (Stmt.bindDirect (result := result) name ordinary written valid call) = some rows) :
    rows.length = (callCode call (some written.type)).code.length := by
  simp only [stmt, stmtRestProfil, Fragment.mitScope, Option.bind_eq_bind] at built ⊢
  obtain ⟨cost, hcost, hrows⟩ := some_bind_some _ _ built
  simp only [Option.pure_def, Option.some.injEq] at hrows
  subst rows
  simp only [KostenRestZeile.vor_laenge]

theorem stmtRestProfil_bindDirect_letzteZeile (result : Option (Ty .value))
    (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) (name : Identifier) (ordinary)
    (written : WrittenType) (valid) (call : DirectCall scope) {rows : KostenRestProfil}
    (built : stmtRestProfil oracle pc tail
      (Stmt.bindDirect (result := result) name ordinary written valid call) = some rows)
    (hsite : oracle call.name (fragmentKosten (callCode call (some written.type))) = some site)
    (hlen : (callCode call (some written.type)).code.length ≤ site) :
    rows[(callCode call (some written.type)).code.length - 1]? =
      some (tail.zahle (site - (callCode call (some written.type)).code.length + 1)) := by
  simp only [stmt, stmtRestProfil, Fragment.mitScope, Option.bind_eq_bind] at built ⊢
  obtain ⟨cost, hcost, hrows⟩ := some_bind_some _ _ built
  simp only [schaetzeStmt, Option.bind_eq_bind] at hcost
  rw [hsite] at hcost
  cases hcost
  simp only [Option.pure_def, Option.some.injEq] at hrows
  subst rows
  have positive := callCode_laenge_pos call (some written.type)
  rw [kostenRestZeile_vor_get (tail.zahle (site - (callCode call (some written.type)).code.length))
    (callCode call (some written.type)).code.length
    ((callCode call (some written.type)).code.length - 1)
    (Nat.sub_one_lt (Nat.ne_of_gt positive))]
  simp only [KostenRestZeile.zahle]
  congr 1
  have hsub : (callCode call (some written.type)).code.length -
      ((callCode call (some written.type)).code.length - 1) = 1 := by omega
  rw [hsub]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem stmtRestProfil_bindDirect_supply (oracle : Identifier → Nat → Option Nat)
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
    RufSupply (stmt (Stmt.bindDirect (result := result) name ordinary written valid call)).code
      rows (tail :: rest) := by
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
  intro i b lookup art
  obtain ⟨callee, args, written', bEq, iEq⟩ :=
    callCode_rufAmEnde call bind (by simpa only [codeEq, bind] using lookup) art
  subst b
  subst i
  refine ⟨tail, cost - len, ?_, ?_⟩
  · rw [List.getElem?_append_right]
    · have positive := callCode_laenge_pos call bind
      have idx : (callCode call bind).code.length - 1 + 1 - rows.length = 0 := by omega
      rw [idx]
      rfl
    · have positive := callCode_laenge_pos call bind
      omega
  · exact lastRow

end Gabbro.Core.Beobachtung
