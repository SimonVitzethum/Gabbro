module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandLiftHelp

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem liftSeq_nichtLeer_iff_laeng {α : Type} (c : List α) : c ≠ [] ↔ 0 < c.length := by
  constructor
  · intro ne
    cases c with
    | nil => exact (ne rfl).elim
    | cons => simp only [List.length_cons]; omega
  · intro pos empty
    subst empty
    simp only [List.length_nil] at pos
    omega

theorem liftSeq_last_append_singleton (c : List Befehl) (b : Befehl) :
    (c ++ [b])[(c ++ [b]).length - 1]? = some b := by
  rw [List.length_append, List.length_singleton]
  rw [show c.length + 1 - 1 = c.length by omega]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem liftSeq_braced_code_nichtLeer (b : BracedBlock result scope) :
    (bracedBlock b).code ≠ [] := by
  cases b with
  | braces body =>
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
        List.length_append, List.length_singleton]
      omega

theorem liftSeq_stmt_code_nichtLeer {result before after} (tree : Stmt result before after) :
    (stmt tree).code ≠ [] := by
  apply (liftSeq_nichtLeer_iff_laeng _).2
  cases tree <;> simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen,
    Fragment.einzel, List.length_append, List.length_singleton, callCode, releaseFragment]
  all_goals try omega
  case access form =>
    cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton] <;> omega
  case narrowElse source _ _ lower upper _ failure =>
    simp only [narrowCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
      List.length_singleton]
    omega

theorem liftSeq_nichtSeq_setzePasszahl (dst hops : Nat) :
    ¬ sequentialArt (.setzePasszahl dst hops) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

theorem liftSeq_nichtSeq_forAnfang (a b : Nat) (c : Ty .value) (d : Nat) (e f : Bool) :
    ¬ sequentialArt (.forAnfang a b c d e f) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

theorem liftSeq_nichtSeq_springeWenn (dst : Nat) (flag : Bool) (abstand : Nat) :
    ¬ sequentialArt (.springeWenn dst flag abstand) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

theorem liftSeq_nichtSeq_springe (abstand : Nat) : ¬ sequentialArt (.springe abstand) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

theorem liftSeq_nichtSeq_zurueckSprung (abstand : Nat) :
    ¬ sequentialArt (.zurueckSprung abstand) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

theorem liftSeq_nichtSeq_forNaechster (zurueck : Nat) (index : Ty .value) :
    ¬ sequentialArt (.forNaechster zurueck index) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

theorem liftSeq_nichtSeq_while (condition : Expr scope .bool) (body : Fragment)
    (handler : Identifier) : ¬ sequentialArt (whileInstruction condition body handler) := by
  simp only [whileInstruction, sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false,
    not_false_eq_true]

theorem liftSeq_nichtSeq_for (body : Fragment) (handler : Option Identifier) :
    ¬ sequentialArt (forInstruction body handler) := by
  simp only [forInstruction, sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false,
    not_false_eq_true]

theorem liftSeq_nichtSeq_waehleVariante (source : Nat) (name : List Char)
    (labels : List Identifier) (cases : List (Option (Ty .value)))
    (branches : List (Nat × Bool)) :
    ¬ sequentialArt (.waehleVariante source name labels cases branches) := by
  simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false, not_false_eq_true]

private theorem stmt_kosten_ge_laenge (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (tree : Stmt result before after) {cost : Nat}
    (hcost : schaetzeStmt oracle tree = some cost) (leaf : IstBlattStmt tree) :
    (stmt tree).code.length ≤ cost := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  case directCall call =>
      simp only [schaetzeStmt] at hcost
      have siteLe : fragmentKosten (callCode call none) ≤ cost := gut call.name _ _ hcost
      simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using siteLe
  case bindDirect name ordinary written valid call =>
      simp only [schaetzeStmt] at hcost
      have siteLe : fragmentKosten (callCode call (some written.type)) ≤ cost :=
        gut call.name _ _ hcost
      simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using siteLe
  all_goals
      simp only [schaetzeStmt, fragmentKosten_laenge, Option.some.injEq] at hcost
      subst cost
      exact le_rfl

private theorem stmtRestProfil_leaf_form (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) {tree : Stmt result before after}
    (leaf : IstBlattStmt tree) :
    stmtRestProfil oracle pc tail tree =
      (do let cost' ← schaetzeStmt oracle tree
          pure ((tail.zahle (cost' - (stmt tree).code.length)).vor (stmt tree).code.length)) := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals rfl

theorem stmt_seqBand_leaf (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Stmt result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle tree = some cost) (leaf : IstBlattStmt tree)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows) :
    SeqBand (stmt tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  rw [stmtRestProfil_leaf_form oracle pc tail leaf] at profile
  obtain ⟨cost', hcost', same⟩ := Option.bind_eq_some_iff.mp profile
  have costEq : cost' = cost := Option.some.inj (hcost'.symm.trans hcost)
  subst cost'
  cases same
  let len := (stmt tree).code.length
  have lenLe : len ≤ cost := stmt_kosten_ge_laenge oracle gut tree hcost leaf
  let base : KostenRestZeile := tail.zahle (cost - len)
  have hbase : tail.fest ≤ base.fest := by
    simp only [base, KostenRestZeile.zahle]
    omega
  have hpaesse : base.paesse = tail.paesse := by rfl
  have hbudget : base.fest + len ≤ tail.fest + cost := by
    simp only [base, KostenRestZeile.zahle]
    omega
  have versorgung : Zeilenversorgung (stmt tree).code (base.vor len) tail cost :=
    zeilenversorgung_vor_bei base tail (stmt tree).code rfl hbase hpaesse hbudget
  simpa only [base, len] using seqBand_of_versorgung versorgung (owner := owner)

end Gabbro.Core.Beobachtung
