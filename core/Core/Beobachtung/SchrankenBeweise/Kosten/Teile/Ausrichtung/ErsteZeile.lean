module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Profil

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Katalog Maschine

private theorem first_append {α : Type} {rows suffix : List α} {row : α}
    (first : rows[0]? = some row) : (rows ++ suffix)[0]? = some row :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp first).1).trans first

private theorem first_vor (tail : KostenRestZeile) {len : Nat} (positive : 0 < len) :
    (tail.vor len)[0]? = some (tail.zahle len) := by
  rw [KostenRestZeile.vor_an _ _ _ positive, Nat.sub_zero]

private theorem zahle_zahle (tail : KostenRestZeile) (a b : Nat) :
    (tail.zahle a).zahle b = tail.zahle (a + b) := by
  simp only [KostenRestZeile.zahle]
  congr 1
  omega

private theorem stmt_code_pos (tree : Stmt result before after) : 0 < (stmt tree).code.length := by
  cases tree <;> simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
    List.length_append, List.length_singleton, callCode, releaseFragment]
  all_goals try omega
  case access form =>
    cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton] <;> omega
  case narrowElse source _ _ lower upper _ failure =>
    simp only [narrowCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
      List.length_singleton]
    omega

private theorem first_schleife (tail : KostenRestZeile)
    (test init cond body cleanup passes : Nat) (positive : 0 < init) :
    (schleifenRestZeilen tail test init cond body cleanup passes).1[0]? =
      some (tail.zahle (init + cond + schleifenTestRest cond body cleanup passes)) := by
  simp only [schleifenRestZeilen, List.append_assoc]
  apply first_append
  rw [first_vor _ positive, zahle_zahle]
  congr 2
  omega

/-- The first instruction reserves the full estimated cost over the outer
    continuation. In particular its pass list is the outer continuation's. -/
theorem stmtRestProfil_ersteZeile (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Stmt result before after) {rows : KostenRestProfil} {cost : Nat}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeStmt oracle tree = some cost) :
    rows[0]? = some (tail.zahle cost) := by
  have positive := stmt_code_pos tree
  cases tree
  case whileBounded lo hi nonnegativeProof handler condition bound static body =>
    simp only [stmtRestProfil] at profile
    obtain ⟨bodyCost, estimatedBody, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have estimated := schaetzeWhile_testRest
      ⟨condition, lo, hi, bound, static, nonnegativeProof, handler, body⟩ estimatedBody
    rw [estimate] at estimated
    rw [Option.some.inj estimated]
    simp only [List.append_assoc]
    apply first_append
    simpa only [fragmentKosten_laenge] using
      first_schleife tail (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
        ((expr 0 bound).code.length + 1) (expr 0 condition).code.length bodyCost 0
        (boundSchranke bound) (by omega)
  case forRange low lowHi highLo high name ordinary overflow lower upper static body =>
    simp only [stmtRestProfil] at profile
    obtain ⟨bodyCost, estimatedBody, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have estimated := schaetzeFor_testRest
      ⟨name, ordinary, low, lowHi, highLo, high, lower, upper, static, overflow, body⟩ estimatedBody
    rw [estimate] at estimated
    rw [Option.some.inj estimated]
    simp only [List.append_assoc]
    apply first_append
    simpa only [fragmentKosten_laenge, Nat.add_zero, Nat.add_assoc] using
      first_schleife tail (pc + ((expr 0 lower).code.length + (expr 1 upper).code.length + 1))
        ((expr 0 lower).code.length + (expr 1 upper).code.length + 1) 0 bodyCost 1
        (forSchranke lower upper) (by omega)
  case ite condition yes no =>
    simp only [stmtRestProfil] at profile
    obtain ⟨noCost, estimatedNo, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨_, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨_, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨yesCost, estimatedYes, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    simp only [schaetzeStmt, estimatedNo, estimatedYes, Option.bind_eq_bind,
      Option.bind_some, Wirkungsklasse.kostenZeile_kosten, fragmentKosten_laenge,
      Option.some.injEq] at estimate
    simp only [List.append_assoc]
    apply first_append
    rw [first_vor _ (by omega : 0 < (expr 0 condition).code.length + 1), zahle_zahle]
    congr 2
    omega
  case variantMatch value arms =>
    simp only [stmtRestProfil] at profile
    obtain ⟨armCost, estimatedArms, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    simp only [schaetzeStmt, estimatedArms, Option.bind_eq_bind, Option.bind_some,
      Wirkungsklasse.kostenZeile_kosten, fragmentKosten_laenge, Option.some.injEq] at estimate
    apply first_append
    rw [first_vor _ (by omega : 0 < (expr 0 value).code.length + 1), zahle_zahle]
    congr 2
    omega
  case forever => cases estimate
  case directCall call =>
    simp only [stmtRestProfil, estimate, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at profile
    cases profile
    rw [first_vor _ positive, zahle_zahle]
    congr 2
    apply Nat.sub_add_cancel
    have hs : oracle call.name (fragmentKosten (callCode call none)) = some cost := by
      simpa only [schaetzeStmt] using estimate
    simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using
      (oracleBound call.name (fragmentKosten (callCode call none)) cost hs)
  case bindDirect name ordinary written valid call =>
    simp only [stmtRestProfil, estimate, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at profile
    cases profile
    rw [first_vor _ positive, zahle_zahle]
    congr 2
    apply Nat.sub_add_cancel
    have hs : oracle call.name (fragmentKosten (callCode call (some written.type))) = some cost := by
      simpa only [schaetzeStmt] using estimate
    simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using
      (oracleBound call.name (fragmentKosten (callCode call (some written.type))) cost hs)
  all_goals
    simp only [stmtRestProfil, estimate, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at profile
    cases profile
    rw [first_vor _ positive, zahle_zahle]
    congr 2
    apply Nat.sub_add_cancel
    simpa only [fragmentKosten_laenge] using Nat.le_of_eq (Option.some.inj estimate)

private theorem blockRestProfil_ersteZeile (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Block result before after) {rows : KostenRestProfil} {cost : Nat}
    (profile : blockRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeBlock oracle tree = some cost) :
    (rows ++ [tail])[0]? = some (tail.zahle cost) := by
  cases tree with
  | done =>
    cases profile
    cases estimate
    simp only [KostenRestZeile.zahle, Nat.zero_add, List.nil_append, List.getElem?_cons_zero]
  | step first rest =>
    simp only [blockRestProfil] at profile
    obtain ⟨restCost, estimatedRest, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨firstRows, firstProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    simp only [schaetzeBlock, estimatedRest] at estimate
    obtain ⟨firstCost, estimatedFirst, estimate⟩ := Option.bind_eq_some_iff.mp estimate
    cases estimate
    simp only [List.append_assoc]
    apply first_append
    rw [stmtRestProfil_ersteZeile oracle oracleBound pc _ first firstProfile estimatedFirst,
      zahle_zahle, Nat.add_comm restCost firstCost]

/-- A braced block always has a first row, even when that row belongs to the
    closing delimiter of an empty block. -/
theorem bracedRestProfil_ersteZeile (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : BracedBlock result before) {rows : KostenRestProfil} {cost : Nat}
    (profile : bracedRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeBracedBlock oracle tree = some cost) :
    rows[0]? = some (tail.zahle cost) := by
  cases tree with
  | braces body =>
    simp only [bracedRestProfil] at profile
    obtain ⟨_, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    simp only [schaetzeBracedBlock, Wirkungsklasse.kostenZeile_kosten] at estimate
    obtain ⟨bodyCost, bodyEstimate, estimate⟩ := Option.bind_eq_some_iff.mp estimate
    cases estimate
    rw [blockRestProfil_ersteZeile oracle oracleBound pc _ body bodyProfile bodyEstimate,
      zahle_zahle, Nat.add_comm 1 bodyCost]

end Gabbro.Core.Beobachtung
