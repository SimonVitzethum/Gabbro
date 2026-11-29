module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.ProfilAnweisung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Rueckkante.ProfilLaenge

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem lokalKosten : Wirkungsklasse.lokal.kostenZeile.kosten = 1 :=
  Wirkungsklasse.kostenZeile_kosten Wirkungsklasse.lokal

mutual

theorem schaetzeStmt_code_le (oracle : Identifier → Nat → Option Nat)
    (valid : OracleGueltig oracle) (s : Stmt result before after) {cost : Nat}
    (estimated : schaetzeStmt oracle s = some cost) :
    (stmt s).code.length ≤ cost :=
  match s with
  | .whileBounded condition bound static nonnegative handler body => by
      simp only [schaetzeStmt] at estimated
      cases eb : schaetzeBracedBlock oracle body with
      | none => simp only [eb, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some b =>
          simp only [eb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            lokalKosten, Option.some.injEq] at estimated
          subst cost
          have bodyLen := schaetzeBracedBlock_code_le oracle valid body eb
          simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
            List.length_append, List.length_cons, List.length_singleton, List.length_nil,
            Nat.zero_add, Nat.add_zero]
          have trips : 1 ≤ boundSchranke bound := by
            simp only [boundSchranke, SchleifenGrenze.whileBounded, SchleifenGrenze.paesse]
            omega
          omega
  | .forRange name ordinary lo hi static handler body => by
      simp only [schaetzeStmt] at estimated
      cases eb : schaetzeBracedBlock oracle body with
      | none => simp only [eb, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some b =>
          simp only [eb, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            lokalKosten, Option.some.injEq] at estimated
          subst cost
          have bodyLen := schaetzeBracedBlock_code_le oracle valid body eb
          simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
            fragmentKosten_laenge, List.length_append, List.length_cons, List.length_singleton,
            List.length_nil, Nat.zero_add, Nat.add_zero]
          have trips : 1 ≤ forSchranke lo hi := by
            simp only [forSchranke, SchleifenGrenze.forRange, SchleifenGrenze.paesse]
            omega
          omega
  | .ite condition yes no => by
      simp only [schaetzeStmt] at estimated
      generalize hn : schaetzeBracedBlock oracle no = noOpt at estimated
      rw [hn] at estimated
      cases noOpt with
      | none => simp only [Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some n =>
          simp only [Option.bind_eq_bind, Option.bind_some] at estimated
          generalize hy : schaetzeBracedBlock oracle yes = yesOpt at estimated
          rw [hy] at estimated
          cases yesOpt with
          | none => simp only [Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
          | some y =>
              simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                lokalKosten, Option.some.injEq] at estimated
              subst cost
              have yesLen := schaetzeBracedBlock_code_le oracle valid yes hy
              have noLen := schaetzeBracedBlock_code_le oracle valid no hn
              simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
                fragmentKosten_laenge, List.length_append, List.length_cons, List.length_singleton,
                List.length_nil, Nat.zero_add, Nat.add_zero]
              omega
  | .variantMatch value arms => by
      simp only [schaetzeStmt] at estimated
      cases ac : schaetzeArme oracle arms with
      | none => simp only [ac, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some a =>
          simp only [ac, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            lokalKosten, Option.some.injEq] at estimated
          subst cost
          have armsLen := schaetzeArme_code_le oracle valid arms ac
          simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
            fragmentKosten_laenge, List.length_append, List.length_cons, List.length_singleton,
            List.length_nil, Nat.zero_add, Nat.add_zero]
          omega
  | .directCall call => by
      simp only [schaetzeStmt] at estimated
      have siteLe := valid call.name (fragmentKosten (callCode call none)) cost estimated
      simpa only [fragmentKosten_laenge, stmt, Fragment.mitScope_code] using siteLe
  | .bindDirect name ordinary written valid' call => by
      simp only [schaetzeStmt] at estimated
      have siteLe := valid call.name (fragmentKosten (callCode call (some written.type))) cost estimated
      simpa only [fragmentKosten_laenge, stmt, Fragment.mitScope_code] using siteLe
  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable ..
  | .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption ..
  | .retOption .. | .letRegion .. | .forever .. | .access .. | .emit .. => by
      simp only [schaetzeStmt] at estimated
      cases estimated <;> simp only [fragmentKosten_laenge] <;> omega

theorem schaetzeBlock_code_le (oracle : Identifier → Nat → Option Nat)
    (valid : OracleGueltig oracle) (tree : Block result before after) {cost : Nat}
    (estimated : schaetzeBlock oracle tree = some cost) :
    (block tree).code.length ≤ cost :=
  match tree with
  | .done => by
      simp only [schaetzeBlock, Option.pure_def, Option.some.injEq] at estimated
      subst cost
      rfl
  | .step first rest => by
      simp only [schaetzeBlock] at estimated
      cases a : schaetzeStmt oracle first with
      | none => simp only [a, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some firstCost =>
          simp only [a, Option.bind_eq_bind, Option.bind_some] at estimated
          cases b : schaetzeBlock oracle rest with
          | none => simp only [b, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
          | some restCost =>
              simp only [b, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at estimated
              subst cost
              have firstLen := schaetzeStmt_code_le oracle valid first a
              have restLen := schaetzeBlock_code_le oracle valid rest b
              simp only [block, Fragment.anhaengen, Fragment.einzel, List.length_append,
                List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero]
              omega

theorem schaetzeBracedBlock_code_le (oracle : Identifier → Nat → Option Nat)
    (valid : OracleGueltig oracle) (block : BracedBlock result before) {cost : Nat}
    (estimated : schaetzeBracedBlock oracle block = some cost) :
    (bracedBlock block).code.length ≤ cost :=
  match block with
  | .braces body => by
      simp only [schaetzeBracedBlock] at estimated
      cases b : schaetzeBlock oracle body with
      | none => simp only [b, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some value =>
          simp only [b, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            lokalKosten, Option.some.injEq] at estimated
          subst cost
          have bodyLen := schaetzeBlock_code_le oracle valid body b
          simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel, Fragment.mitGrenzen,
            Fragment.mitScope_code, List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.add_zero]
          omega

theorem schaetzeArme_code_le (oracle : Identifier → Nat → Option Nat)
    (valid : OracleGueltig oracle)
    (arms : VariantArms result scope allowWildcard labels payloads) {cost : Nat}
    (estimated : schaetzeArme oracle arms = some cost) :
    (variantArms arms).body.code.length ≤ cost :=
  match arms with
  | .done => by
      simp only [schaetzeArme, Option.pure_def, Option.some.injEq] at estimated
      subst cost
      rfl
  | .nullary label payload body rest => by
      simp only [schaetzeArme] at estimated
      cases a : schaetzeBracedBlock oracle body with
      | none => simp only [a, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some ac =>
          simp only [a, Option.bind_eq_bind, Option.bind_some] at estimated
          cases b : schaetzeArme oracle rest with
          | none => simp only [b, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
          | some bc =>
              simp only [b, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at estimated
              subst cost
              have bodyLen := schaetzeBracedBlock_code_le oracle valid body a
              have restLen := schaetzeArme_code_le oracle valid rest b
              simp only [variantArms, MatchCode.body, MatchCode.prepend, Fragment.anhaengen,
                Fragment.einzel, List.length_append, List.length_cons, List.length_nil,
                Nat.zero_add, Nat.add_zero]
              have spring : befehlKosten (Befehl.springe 1) = 1 := by
                simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten]
              omega
  | .payload label binder ty body rest => by
      simp only [schaetzeArme] at estimated
      cases a : schaetzeBracedBlock oracle body with
      | none => simp only [a, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
      | some ac =>
          simp only [a, Option.bind_eq_bind, Option.bind_some] at estimated
          cases b : schaetzeArme oracle rest with
          | none => simp only [b, Option.bind_eq_bind, Option.bind_none] at estimated; cases estimated
          | some bc =>
              simp only [b, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                lokalKosten, Option.some.injEq] at estimated
              subst cost
              have bodyLen := schaetzeBracedBlock_code_le oracle valid body a
              have restLen := schaetzeArme_code_le oracle valid rest b
              simp only [variantArms, MatchCode.body, MatchCode.prepend, Fragment.mitScope_code,
                Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_cons,
                List.length_nil, Nat.zero_add, Nat.add_zero]
              have blockEnde : befehlKosten (Befehl.blockEnde 1) = 1 := by
                simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten]
              have spring : befehlKosten (Befehl.springe 1) = 1 := by
                simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten]
              omega
  | .wildcard body nonempty shape => by
      simpa only [schaetzeArme, variantArms, MatchCode.body, MatchCode.prepend]
        using schaetzeBracedBlock_code_le oracle valid body estimated

end

end Gabbro.Core.Beobachtung
