module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandLiftHelp

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem stmt_kosten_ge_laenge (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (tree : Stmt result before after) {cost : Nat}
    (hcost : schaetzeStmt oracle tree = some cost) :
    (stmt tree).code.length ≤ cost := by
  cases tree with
  | directCall call =>
      simp only [schaetzeStmt] at hcost
      have siteLe : fragmentKosten (callCode call none) ≤ cost := gut call.name _ _ hcost
      simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using siteLe
  | bindDirect name ordinary written valid call =>
      simp only [schaetzeStmt] at hcost
      have siteLe : fragmentKosten (callCode call (some written.type)) ≤ cost :=
        gut call.name _ _ hcost
      simpa only [stmt, Fragment.mitScope_code, fragmentKosten_laenge] using siteLe
  | forever => cases hcost
  | _ =>
      simp only [schaetzeStmt, fragmentKosten_laenge, Option.some.injEq] at hcost
      subst cost
      exact le_rfl

private theorem stmt_seqBand_leaf (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Stmt result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle tree = some cost) (leaf : IstBlattStmt tree)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows) :
    SeqBand (stmt tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  simp only [stmtRestProfil] at profile
  obtain ⟨restCost, _, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let len := (stmt tree).code.length
  have lenLe : len ≤ cost := stmt_kosten_ge_laenge oracle gut tree hcost
  have base : KostenRestZeile := tail.zahle (cost - len)
  have hbase : tail.fest ≤ base.fest := by
    simp only [base, KostenRestZeile.zahle]
    omega
  have hpaesse : base.paesse = tail.paesse := by rfl
  have hbudget : base.fest + len ≤ tail.fest + cost := by
    simp only [base, KostenRestZeile.zahle]
    omega
  have versorgung : Zeilenversorgung (stmt tree).code (base.vor len) tail cost :=
    zeilenversorgung_vor_bei base tail (stmt tree).code rfl hbase hpaesse hbudget
  simpa only [base] using seqBand_of_versorgung versorgung (owner := owner)

mutual

/-- The profile of a statement forms a sequential band owned by one frame. -/
theorem stmtRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Stmt result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle tree = some cost) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows) :
    SeqBand (stmt tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  cases tree with
  | whileBounded condition bound static nonneg overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 bound).code.length + 1
      let cond := (expr 0 condition).code.length
      let trips := boundSchranke bound
      let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost 0 trips
      let setup : KostenRestZeile := tail.zahle (cond + schleifenTestRest cond bodyCost 0 trips)
      let atTest : KostenRestZeile :=
        ⟨1 + tail.fest, (pc + init + cond, bodyCost + 1 + cond + 1) :: tail.paesse⟩
      have layoutEq : layout.1 = setup.vor init ++ atTest.vor cond ++ [atTest] := by rfl
      have backEq : layout.2 = atTest.zahle (1 + cond) := by rfl
      have costEq : cost = init + cond + 1 + trips * (bodyCost + 1 + cond + 1) := by
        simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten] at hcost
        cases hcost
        simp only [init, cond, trips]
        omega
      have codeEq :
          (stmt (Stmt.whileBounded condition bound static nonneg overflow body)).code =
            ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
              (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow] ++
              (bracedBlock body).code) ++ [.zurueckSprung (cond + (bracedBlock body).code.length + 1)] := by
        rfl
      have s1Band : SeqBand
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)])
          ((setup.vor init).map (fun r => some ⟨owner, r⟩))
          (setup.zahle init) setup owner :=
        seqBand_of_versorgung (zeilenversorgung_vor setup
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)]) rfl) (owner := owner)
      have s2Band : SeqBand (expr 0 condition).code
          ((atTest.vor cond).map (fun r => some ⟨owner, r⟩))
          (atTest.zahle cond) atTest owner :=
        seqBand_of_versorgung (zeilenversorgung_vor atTest (expr 0 condition).code rfl) (owner := owner)
      have s3Band : SeqBand [whileInstruction condition (bracedBlock body) overflow]
          [some ⟨owner, atTest⟩] atTest atTest owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          exact (nichtSeq_while condition (bracedBlock body) overflow
            (by simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last) seq).elim
        · intro nonempty
          exact ⟨atTest, rfl, le_rfl, rfl⟩
      have s4Band : SeqBand (bracedBlock body).code
          (bodyRows.map (fun r => some ⟨owner, r⟩)) (layout.2.zahle bodyCost) layout.2 owner :=
        bracedRestProfil_seqBand oracle gut owner body (pc + layout.1.length) layout.2 bodyCost
          (by simpa only [layout, backEq] using hcost) bodyProfile
      have s5Band : SeqBand [.zurueckSprung (cond + (bracedBlock body).code.length + 1)]
          [some ⟨owner, layout.2⟩] (layout.2) tail owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .zurueckSprung (cond + (bracedBlock body).code.length + 1) :=
            Option.some.inj (by
              simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          exact (nichtSeq_zurueckSprung (cond + (bracedBlock body).code.length + 1) seq).elim
        · intro nonempty
          exact ⟨layout.2, rfl, le_rfl, rfl⟩
      have s12 : SeqBand
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code)
          ((setup.vor init ++ atTest.vor cond).map (fun r => some ⟨owner, r⟩))
          (setup.zahle init) atTest owner := by
        by_cases condZero : cond = 0
        · have codeEmpty : (expr 0 condition).code = [] := by
            cases hlen : (expr 0 condition).code with
            | nil => rfl
            | cons => simp only [List.length_cons] at hlen; omega
          simpa only [codeEmpty, List.append_nil, List.map_append, List.nil_append] using s1Band
        · have nonempty2 : (expr 0 condition).code ≠ [] := by
            intro empty
            have : cond = 0 := by simp only [cond, empty, List.length_nil]
            exact condZero this
          have combined := seqBand_append_nichtSeq (by simp only [List.append_eq_empty, List.singleton_ne_nil,
              Bool.or_false, Bool.false_eq_true, not_false_eq_true]) nonempty2 s1Band s2Band
            (by
              intro b last
              have bEq : b = .setzePasszahl 0 (cond + 1) := by
                rw [show (((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)]).length - 1) =
                    (expr 0 bound).code.length by
                  simp only [List.length_append, List.length_singleton]; omega] at last
                rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero] at last
              subst b
              exact nichtSeq_setzePasszahl 0 (cond + 1))
          simpa only [List.map_append, List.append_assoc] using combined
      have s123 : SeqBand
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code ++
            [whileInstruction condition (bracedBlock body) overflow])
          ((setup.vor init ++ atTest.vor cond ++ [atTest]).map (fun r => some ⟨owner, r⟩))
          (setup.zahle init) atTest owner := by
        have nonempty1 : ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
            (expr 0 condition).code) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have combined := seqBand_append nonempty1 (by simp only [List.singleton_ne_nil, not_false_eq_true])
          s12 s3Band ⟨le_rfl, rfl⟩
        simpa only [List.map_append, List.append_assoc] using combined
      have s1234 : SeqBand
          (((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code ++
            [whileInstruction condition (bracedBlock body) overflow]) ++ (bracedBlock body).code)
          ((setup.vor init ++ atTest.vor cond ++ [atTest] ++ bodyRows).map
            (fun r => some ⟨owner, r⟩)) (setup.zahle init) layout.2 owner := by
        have nonempty1 : ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
            (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have nonempty2 : (bracedBlock body).code ≠ [] := by
          simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
            List.append_eq_empty, List.singleton_ne_nil, Bool.or_false, Bool.false_eq_true,
            not_false_eq_true]
        have combined := seqBand_append_nichtSeq nonempty1 nonempty2 s123
          (by simpa only [layoutEq] using s4Band) (by
            intro b last
            have bEq : b = whileInstruction condition (bracedBlock body) overflow := by
              rw [show ((((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
                  (expr 0 condition).code) ++ [whileInstruction condition (bracedBlock body) overflow]).length - 1) =
                  ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code).length by
                simp only [List.length_append, List.length_singleton]; omega] at last
              rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at last
            subst b
            exact nichtSeq_while condition (bracedBlock body) overflow)
        simpa only [List.map_append, List.append_assoc] using combined
      have total : SeqBand
          ((((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code ++
            [whileInstruction condition (bracedBlock body) overflow]) ++ (bracedBlock body).code) ++
            [.zurueckSprung (cond + (bracedBlock body).code.length + 1)])
          (((setup.vor init ++ atTest.vor cond ++ [atTest] ++ bodyRows) ++
            [layout.2]).map (fun r => some ⟨owner, r⟩)) (setup.zahle init) tail owner := by
        have nonempty1 : (((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
            (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]) ++
            (bracedBlock body).code) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have combined := seqBand_append_gleich nonempty1 (by simp only [List.singleton_ne_nil,
          not_false_eq_true]) s1234 s5Band
        simpa only [List.map_append] using combined
      have topEq : setup.zahle init = tail.zahle cost := by
        simp only [setup, KostenRestZeile.zahle, KostenRestZeile.vor, init, cond, trips,
          schleifenTestRest, costEq]
        congr 1
        omega
      have rowsEq : rows = setup.vor init ++ atTest.vor cond ++ [atTest] ++ bodyRows ++ [layout.2] := by
        simp only [stmtRestProfil] at profile
        obtain ⟨c, _, p⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨r, p, s⟩ := Option.bind_eq_some_iff.mp p
        cases s
        simpa only [layoutEq, List.append_assoc] using p.symm
      rw [codeEq]
      rw [rowsEq]
      simpa only [topEq, List.map_append, List.append_assoc] using total

  | forRange name ordinary lower upper static overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 lower).code.length + (expr 1 upper).code.length + 1
      let trips := forSchranke lower upper
      let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 trips
      let setup : KostenRestZeile := tail.zahle (schleifenTestRest 0 bodyCost 1 trips)
      let atTest : KostenRestZeile :=
        ⟨1 + 1 + tail.fest, (pc + init, bodyCost + 1 + 0 + 1) :: tail.paesse⟩
      have layoutEq : layout.1 = setup.vor init ++ [atTest] := by
        simp only [layout, schleifenRestZeilen, setup, atTest, KostenRestZeile.vor, List.range_zero,
          List.map_nil, List.nil_append]
      have backEq : layout.2 = atTest.zahle (1 + 0) := by rfl
      have costEq : cost = init + 2 + trips * (bodyCost + 2) := by
        simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten] at hcost
        cases hcost
        simp only [init, trips]
        omega
      let index := (rangeBinding name lower upper).type
      let jump := (bracedBlock body).code.length + 1
      have codeEq : (stmt (Stmt.forRange name ordinary lower upper static overflow body)).code =
          (((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)] ++
            [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code) ++
            [.forNaechster jump index, .blockEnde 1] := by
        simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
          jump, index]
      have s1Band : SeqBand
          ((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)])
          ((setup.vor init).map (fun r => some ⟨owner, r⟩))
          (setup.zahle init) setup owner :=
        seqBand_of_versorgung (zeilenversorgung_vor setup
          ((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) rfl) (owner := owner)
      have s2Band : SeqBand [forInstruction (bracedBlock body) overflow]
          [some ⟨owner, atTest⟩] atTest atTest owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = forInstruction (bracedBlock body) overflow := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          exact (nichtSeq_for (bracedBlock body) overflow seq).elim
        · intro nonempty
          exact ⟨atTest, rfl, le_rfl, rfl⟩
      have s3Band : SeqBand (bracedBlock body).code
          (bodyRows.map (fun r => some ⟨owner, r⟩)) (layout.2.zahle bodyCost) layout.2 owner :=
        bracedRestProfil_seqBand oracle gut owner body (pc + layout.1.length) layout.2 bodyCost
          (by simpa only [layout, backEq] using hcost) bodyProfile
      have v4a : SeqBand [.forNaechster jump index] [some ⟨owner, layout.2⟩]
          layout.2 layout.2 owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .forNaechster jump index := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          exact (nichtSeq_forNaechster jump index seq).elim
        · intro nonempty
          exact ⟨layout.2, rfl, le_rfl, rfl⟩
      have v4b : SeqBand [.blockEnde 1] [some ⟨owner, tail.zahle 1⟩]
          (tail.zahle 1) tail owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .blockEnde 1 := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
          omega
        · intro nonempty
          exact ⟨tail.zahle 1, rfl, le_rfl, rfl⟩
      have s4Band : SeqBand [.forNaechster jump index, .blockEnde 1]
          [some ⟨owner, layout.2⟩, some ⟨owner, tail.zahle 1⟩] layout.2 tail owner := by
        have combined := seqBand_append_nichtSeq (by simp only [List.singleton_ne_nil,
          not_false_eq_true]) (by simp only [List.singleton_ne_nil, not_false_eq_true])
          v4a v4b (by
            intro b last
            have bEq : b = .forNaechster jump index := Option.some.inj (by
              simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
            subst b
            exact nichtSeq_forNaechster jump index)
        simpa only using combined
      have s12 : SeqBand
          (((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
            [forInstruction (bracedBlock body) overflow])
          ((setup.vor init ++ [atTest]).map (fun r => some ⟨owner, r⟩))
          (setup.zahle init) atTest owner := by
        have nonempty1 : ((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have combined := seqBand_append_nichtSeq nonempty1 (by simp only [List.singleton_ne_nil,
          not_false_eq_true]) s1Band s2Band (by
            intro b last
            have bEq : b = Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone) := by
              rw [show ((((expr 0 lower).code ++ (expr 1 upper).code) ++
                  [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
                    (BracedBlock.rangeUses name body).1
                    ((BracedBlock.rangeUses name body).2 && overflow.isNone)]).length - 1) =
                  (expr 0 lower).code.length + (expr 1 upper).code.length by
                simp only [List.length_append, List.length_singleton]; omega] at last
              rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at last
            subst b
            exact nichtSeq_forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone))
        simpa only [List.map_append, List.append_assoc] using combined
      have s123 : SeqBand
          ((((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
            [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code)
          ((setup.vor init ++ [atTest] ++ bodyRows).map (fun r => some ⟨owner, r⟩))
          (setup.zahle init) layout.2 owner := by
        have nonempty1 : (((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
            [forInstruction (bracedBlock body) overflow]) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have nonempty2 : (bracedBlock body).code ≠ [] := by
          simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
            List.append_eq_empty, List.singleton_ne_nil, Bool.or_false, Bool.false_eq_true,
            not_false_eq_true]
        have combined := seqBand_append_nichtSeq nonempty1 nonempty2 s12
          (by simpa only [layoutEq] using s3Band) (by
            intro b last
            have bEq : b = forInstruction (bracedBlock body) overflow := by
              rw [show (((((expr 0 lower).code ++ (expr 1 upper).code) ++
                  [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
                    (BracedBlock.rangeUses name body).1
                    ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
                  [forInstruction (bracedBlock body) overflow]).length - 1) =
                  ((expr 0 lower).code ++ (expr 1 upper).code ++
                    [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
                      (BracedBlock.rangeUses name body).1
                      ((BracedBlock.rangeUses name body).2 && overflow.isNone)]).length by
                simp only [List.length_append, List.length_singleton]; omega] at last
              rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at last
            subst b
            exact nichtSeq_for (bracedBlock body) overflow)
        simpa only [List.map_append, List.append_assoc] using combined
      have total : SeqBand
          (((((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
            [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code) ++
            [.forNaechster jump index, .blockEnde 1])
          ((setup.vor init ++ [atTest] ++ bodyRows ++ [layout.2, tail.zahle 1]).map
            (fun r => some ⟨owner, r⟩)) (setup.zahle init) tail owner := by
        have nonempty1 : ((((expr 0 lower).code ++ (expr 1 upper).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
            [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have combined := seqBand_append_gleich nonempty1 (by
          simp only [List.cons_ne_nil, not_false_eq_true]) s123 s4Band
        simpa only [List.map_append, List.append_assoc] using combined
      have topEq : setup.zahle init = tail.zahle cost := by
        simp only [setup, KostenRestZeile.zahle, init, trips, schleifenTestRest, costEq]
        congr 1
        omega
      have rowsEq : rows = setup.vor init ++ [atTest] ++ bodyRows ++ [layout.2, tail.zahle 1] := by
        simp only [stmtRestProfil] at profile
        obtain ⟨c, _, p⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨r, p, s⟩ := Option.bind_eq_some_iff.mp p
        cases s
        simpa only [layoutEq, List.append_assoc] using p.symm
      rw [codeEq]
      rw [rowsEq]
      simpa only [topEq, List.map_append, List.append_assoc] using total

  | ite condition yes no => by
      simp only [stmtRestProfil] at profile
      obtain ⟨noCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesCost, _, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let head := (expr 0 condition).code.length + 1
      have costEq : cost = (expr 0 condition).code.length + 1 + yesCost + 1 + noCost := by
        simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten] at hcost
        cases hcost
        omega
      have s1Band : SeqBand ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)])
          (((tail.zahle (yesCost + 1 + noCost)).vor head).map (fun r => some ⟨owner, r⟩))
          (tail.zahle cost) (tail.zahle (yesCost + 1 + noCost)) owner := by
        have v := seqBand_of_versorgung (zeilenversorgung_vor (tail.zahle (yesCost + 1 + noCost))
          ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) rfl)
          (owner := owner)
        have topEq : (tail.zahle (yesCost + 1 + noCost)).zahle head = tail.zahle cost := by
          simp only [KostenRestZeile.zahle, head, costEq]
          congr 1
          omega
        simpa only [topEq] using v
      have s2Band : SeqBand (bracedBlock yes).code
          (yesRows.map (fun r => some ⟨owner, r⟩)) ((tail.zahle 1).zahle yesCost)
          (tail.zahle 1) owner :=
        bracedRestProfil_seqBand oracle gut owner yes
          (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yesCost (by
            simp only [schaetzeBracedBlock, Wirkungsklasse.kostenZeile_kosten] at hcost
            exact hcost) yesProfile
      have s3Band : SeqBand [.springe ((bracedBlock no).code.length + 1)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) (tail.zahle 1) owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .springe ((bracedBlock no).code.length + 1) := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          exact (nichtSeq_springe ((bracedBlock no).code.length + 1) seq).elim
        · intro nonempty
          exact ⟨tail.zahle 1, rfl, le_rfl, rfl⟩
      have s4Band : SeqBand (bracedBlock no).code
          (noRows.map (fun r => some ⟨owner, r⟩)) (tail.zahle noCost) tail owner :=
        bracedRestProfil_seqBand oracle gut owner no
          (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail noCost (by
            simp only [schaetzeBracedBlock, Wirkungsklasse.kostenZeile_kosten] at hcost
            exact hcost) noProfile
      have s12 : SeqBand
          (((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code)
          ((((tail.zahle (yesCost + 1 + noCost)).vor head) ++ yesRows).map
            (fun r => some ⟨owner, r⟩)) (tail.zahle cost) (tail.zahle 1) owner := by
        have nonempty1 : ((expr 0 condition).code ++
            [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have nonempty2 : (bracedBlock yes).code ≠ [] := by
          simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
            List.append_eq_empty, List.singleton_ne_nil, Bool.or_false, Bool.false_eq_true,
            not_false_eq_true]
        have combined := seqBand_append_nichtSeq nonempty1 nonempty2 s1Band s2Band (by
          intro b last
          have bEq : b = .springeWenn 0 false ((bracedBlock yes).code.length + 2) := by
            rw [show (((expr 0 condition).code ++
                [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]).length - 1) =
                (expr 0 condition).code.length by
              simp only [List.length_append, List.length_singleton]; omega] at last
            rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at last
          subst b
          exact nichtSeq_springeWenn 0 false ((bracedBlock yes).code.length + 2))
        simpa only [List.map_append, List.append_assoc] using combined
      have s123 : SeqBand
          ((((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)])
          ((((tail.zahle (yesCost + 1 + noCost)).vor head) ++ yesRows ++ [tail.zahle 1]).map
            (fun r => some ⟨owner, r⟩)) (tail.zahle cost) (tail.zahle 1) owner := by
        have nonempty1 : (((expr 0 condition).code ++
            [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have combined := seqBand_append_gleich nonempty1 (by simp only [List.singleton_ne_nil,
          not_false_eq_true]) s12 s3Band
        simpa only [List.map_append, List.append_assoc] using combined
      have total : SeqBand
          (((((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)]) ++
            (bracedBlock no).code)
          ((((tail.zahle (yesCost + 1 + noCost)).vor head) ++ yesRows ++ [tail.zahle 1] ++
            noRows).map (fun r => some ⟨owner, r⟩)) (tail.zahle cost) tail owner := by
        have nonempty1 : ((((expr 0 condition).code ++
            [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)]) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        have nonempty2 : (bracedBlock no).code ≠ [] := by
          simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
            List.append_eq_empty, List.singleton_ne_nil, Bool.or_false, Bool.false_eq_true,
            not_false_eq_true]
        have combined := seqBand_append_nichtSeq nonempty1 nonempty2 s123 s4Band (by
          intro b last
          have bEq : b = .springe ((bracedBlock no).code.length + 1) := by
            rw [show (((((expr 0 condition).code ++
                [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
                (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)]).length - 1) =
                (((expr 0 condition).code ++
                  [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
                  (bracedBlock yes).code).length by
              simp only [List.length_append, List.length_singleton]; omega] at last
            rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at last
          subst b
          exact nichtSeq_springe ((bracedBlock no).code.length + 1))
        simpa only [List.map_append, List.append_assoc] using combined
      have rowsEq : rows = (tail.zahle (yesCost + 1 + noCost)).vor head ++ yesRows ++
          [tail.zahle 1] ++ noRows := by
        obtain ⟨c, _, p⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨yr, p, p'⟩ := Option.bind_eq_some_iff.mp p
        obtain ⟨nr, p, p'⟩ := Option.bind_eq_some_iff.mp p'
        obtain ⟨yc, _, s⟩ := Option.bind_eq_some_iff.mp p'
        cases s
        exact p.symm
      have codeEq : (stmt (Stmt.ite condition yes no)).code =
          (((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code ++ [.springe ((bracedBlock no).code.length + 1)] ++
            (bracedBlock no).code) := by rfl
      rw [codeEq, rowsEq]
      simpa only [List.map_append, List.append_assoc] using total

  | variantMatch value arms => by
      simp only [stmtRestProfil] at profile
      obtain ⟨armsCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      rename_i name labels payloads
      let head := (expr 0 value).code.length + 1
      have costEq : cost = (expr 0 value).code.length + 1 + armsCost := by
        simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten] at hcost
        cases hcost
        omega
      have s1Band : SeqBand
          ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches])
          (((tail.zahle armsCost).vor head).map (fun r => some ⟨owner, r⟩))
          (tail.zahle cost) (tail.zahle armsCost) owner := by
        have v := seqBand_of_versorgung (zeilenversorgung_vor (tail.zahle armsCost)
          ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches]) rfl)
          (owner := owner)
        have topEq : (tail.zahle armsCost).zahle head = tail.zahle cost := by
          simp only [KostenRestZeile.zahle, head, costEq]
          congr 1
          omega
        simpa only [topEq] using v
      have s2Band : SeqBand (variantArms arms).body.code
          (armRows.map (fun r => some ⟨owner, r⟩)) (tail.zahle armsCost) tail owner :=
        armsRestProfil_seqBand oracle gut owner arms (pc + (expr 0 value).code.length + 1)
          tail armsCost (by
            simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten] at hcost
            exact hcost) armProfile
      have total : SeqBand
          (((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches]) ++
            (variantArms arms).body.code)
          ((((tail.zahle armsCost).vor head) ++ armRows).map (fun r => some ⟨owner, r⟩))
          (tail.zahle cost) tail owner := by
        have nonempty1 : ((expr 0 value).code ++
            [.waehleVariante 0 name labels payloads (variantArms arms).branches]) ≠ [] := by
          simp only [List.append_eq_empty, List.singleton_ne_nil, Bool.or_false,
            Bool.false_eq_true, not_false_eq_true]
        by_cases emptyArms : (variantArms arms).body.code = []
        · have armsRowsNil : armRows = [] := by
            obtain ⟨len, _⟩ := s2Band.1
            rw [emptyArms, List.length_nil] at len
            cases armRows with
            | nil => rfl
            | cons => simp only [List.length_cons] at len; omega
          rw [emptyArms, armsRowsNil, List.append_nil, List.map_append, List.nil_append]
          exact s1Band
        · have combined := seqBand_append_nichtSeq nonempty1 emptyArms s1Band s2Band (by
            intro b last
            have bEq : b = .waehleVariante 0 name labels payloads (variantArms arms).branches := by
              rw [show (((expr 0 value).code ++
                  [.waehleVariante 0 name labels payloads (variantArms arms).branches]).length - 1) =
                  (expr 0 value).code.length by
                simp only [List.length_append, List.length_singleton]; omega] at last
              rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at last
            subst b
            exact nichtSeq_waehleVariante 0 name labels payloads (variantArms arms).branches)
          simpa only [List.map_append, List.append_assoc] using combined
      have rowsEq : rows = (tail.zahle armsCost).vor head ++ armRows := by
        obtain ⟨c, _, p⟩ := Option.bind_eq_some_iff.mp profile
        obtain ⟨r, p, s⟩ := Option.bind_eq_some_iff.mp p
        cases s
        exact p.symm
      have codeEq : (stmt (Stmt.variantMatch value arms)).code =
          ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches]) ++
            (variantArms arms).body.code := by rfl
      rw [codeEq, rowsEq]
      simpa only [List.map_append] using total

  | _ => by
      exact stmt_seqBand_leaf oracle gut owner _ pc tail cost hcost (by
        cases tree <;> simp only [IstBlattStmt]) profile

theorem blockRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Block result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBlock oracle tree = some cost) {rows : KostenRestProfil}
    (profile : blockRestProfil oracle pc tail tree = some rows) :
    SeqBand (block tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  cases tree with
  | done =>
      cases profile
      cases hcost
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro i b counts hi
        simp only [List.length_nil] at hi
        omega
      · intro b last
        simp only [List.length_nil, Nat.zero_sub, List.getElem?_nil] at last
        cases last
      · intro nonempty
        exact (nonempty rfl).elim
  | step first rest => by
      simp only [blockRestProfil] at profile
      obtain ⟨restCost, hRest, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      obtain ⟨firstCost, hFirst, hcostEq⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeBlock, hRest] using hcost)
      cases hcostEq
      have leftBand : SeqBand (stmt first).code
          (left.map (fun r => some ⟨owner, r⟩)) ((tail.zahle restCost).zahle firstCost)
          (tail.zahle restCost) owner :=
        stmtRestProfil_seqBand oracle gut owner first pc (tail.zahle restCost) firstCost hFirst leftProfile
      have rightBand : SeqBand (block rest).code
          (right.map (fun r => some ⟨owner, r⟩)) (tail.zahle restCost) tail owner :=
        blockRestProfil_seqBand oracle gut owner rest (pc + left.length) tail restCost hRest rightProfile
      by_cases emptyRest : (block rest).code = []
      · have rightRowsNil : right = [] := by
          obtain ⟨len, _⟩ := rightBand.1
          rw [emptyRest, List.length_nil] at len
          cases right with
          | nil => rfl
          | cons => simp only [List.length_cons] at len; omega
        have leftNonempty : (stmt first).code ≠ [] := by
          have pos : 0 < (stmt first).code.length := by
            cases first <;> simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen,
              Fragment.einzel, List.length_append, List.length_singleton, callCode,
              releaseFragment]
            all_goals try omega
            case access form =>
              cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
                List.length_append, List.length_singleton] <;> omega
            case narrowElse source _ _ lower upper _ failure =>
              simp only [narrowCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
                List.length_singleton]
              omega
          exact List.length_pos_iff.mp pos
        rw [block, emptyRest, List.append_nil, rightRowsNil, List.append_nil,
          List.map_append, List.nil_append]
        have topEq : (tail.zahle restCost).zahle firstCost = tail.zahle (firstCost + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [topEq] using leftBand
      · have leftNonempty : (stmt first).code ≠ [] := by
          intro empty
          have : (stmt first).code.length = 0 := by simp only [empty, List.length_nil]
          have pos : 0 < (stmt first).code.length := by
            cases first <;> simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen,
              Fragment.einzel, List.length_append, List.length_singleton, callCode,
              releaseFragment]
            all_goals try omega
            case access form =>
              cases form <;> simp only [accessCode, Fragment.anhaengen, Fragment.einzel,
                List.length_append, List.length_singleton] <;> omega
            case narrowElse source _ _ lower upper _ failure =>
              simp only [narrowCode, Fragment.anhaengen, Fragment.einzel, List.length_append,
                List.length_singleton]
              omega
          omega
        have combined := seqBand_append leftNonempty emptyRest leftBand rightBand
          (by simp only [KostenRestZeile.zahle])
        have topEq : (tail.zahle restCost).zahle firstCost = tail.zahle (firstCost + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [block, Fragment.anhaengen, List.map_append, List.append_assoc, topEq] using combined

theorem bracedRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : BracedBlock result before)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBracedBlock oracle tree = some cost) {rows : KostenRestProfil}
    (profile : bracedRestProfil oracle pc tail tree = some rows) :
    SeqBand (bracedBlock tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  cases tree with
  | braces body =>
      simp only [bracedRestProfil] at profile
      obtain ⟨inner, innerProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      obtain ⟨bodyCost, hBody, hcostEq⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeBracedBlock, Wirkungsklasse.kostenZeile_kosten] using hcost)
      cases hcostEq
      have innerBand : SeqBand (block body).code
          (inner.map (fun r => some ⟨owner, r⟩)) ((tail.zahle 1).zahle bodyCost)
          (tail.zahle 1) owner :=
        blockRestProfil_seqBand oracle gut owner body pc (tail.zahle 1) bodyCost hBody innerProfile
      have endBand : SeqBand [.blockEnde (before.length - before.length)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) tail owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .blockEnde (before.length - before.length) := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
          omega
        · intro nonempty
          exact ⟨tail.zahle 1, rfl, le_rfl, rfl⟩
      by_cases emptyBody : (block body).code = []
      · have innerRowsNil : inner = [] := by
          obtain ⟨len, _⟩ := innerBand.1
          rw [emptyBody, List.length_nil] at len
          cases inner with
          | nil => rfl
          | cons => simp only [List.length_cons] at len; omega
        rw [bracedBlock, emptyBody, List.append_nil, Fragment.anhaengen, Fragment.mitScope_code,
          Fragment.einzel, List.map_append, List.nil_append, innerRowsNil]
        have topEq : tail.zahle (bodyCost + 1) = (tail.zahle 1).zahle bodyCost := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [topEq] using endBand
      · have combined := seqBand_append_gleich emptyBody (by simp only [List.singleton_ne_nil,
          not_false_eq_true]) innerBand endBand
        have topEq : (tail.zahle 1).zahle bodyCost = tail.zahle (bodyCost + 1) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
          List.map_append, List.append_assoc, topEq] using combined

theorem armsRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat)
    (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeArme oracle tree = some cost) {rows : KostenRestProfil}
    (profile : armsRestProfil oracle pc tail tree = some rows) :
    SeqBand (variantArms tree).body.code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  cases tree with
  | done =>
      cases profile
      cases hcost
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro i b counts hi
        simp only [List.length_nil] at hi
        omega
      · intro b last
        simp only [List.length_nil, Nat.zero_sub, List.getElem?_nil] at last
        cases last
      · intro nonempty
        exact (nonempty rfl).elim
  | nullary label caseName body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      obtain ⟨armCost, hArm, restCost, hRest, hcostEq⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeArme, hRest] using hcost)
      cases hcostEq
      have leftBand : SeqBand (bracedBlock body).code
          (left.map (fun r => some ⟨owner, r⟩)) ((tail.zahle 1).zahle armCost)
          (tail.zahle 1) owner :=
        bracedRestProfil_seqBand oracle gut owner body pc (tail.zahle 1) armCost hArm leftProfile
      have midBand : SeqBand [.springe ((variantArms rest).body.code.length + 1)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) (tail.zahle 1) owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .springe ((variantArms rest).body.code.length + 1) := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          exact (nichtSeq_springe ((variantArms rest).body.code.length + 1) seq).elim
        · intro nonempty
          exact ⟨tail.zahle 1, rfl, le_rfl, rfl⟩
      have rightBand : SeqBand (variantArms rest).body.code
          (right.map (fun r => some ⟨owner, r⟩)) (tail.zahle restCost) tail owner :=
        armsRestProfil_seqBand oracle gut owner rest (pc + left.length + 1) tail restCost hRest rightProfile
      have leftNonempty : (bracedBlock body).code ≠ [] := by
        simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
          List.append_eq_empty, List.singleton_ne_nil, Bool.or_false, Bool.false_eq_true,
          not_false_eq_true]
      have s12 := seqBand_append_gleich leftNonempty (by simp only [List.singleton_ne_nil,
        not_false_eq_true]) leftBand midBand
      by_cases emptyRest : (variantArms rest).body.code = []
      · have rightRowsNil : right = [] := by
          obtain ⟨len, _⟩ := rightBand.1
          rw [emptyRest, List.length_nil] at len
          cases right with
          | nil => rfl
          | cons => simp only [List.length_cons] at len; omega
        rw [emptyRest, rightRowsNil, List.append_nil, List.map_append, List.nil_append]
        have topEq : (tail.zahle 1).zahle armCost = tail.zahle (armCost + 1 + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [topEq] using s12
      · have total := seqBand_append_nichtSeq (by simp only [List.cons_ne_nil,
          not_false_eq_true]) emptyRest s12 rightBand (by
          intro b last
          have bEq : b = .springe ((variantArms rest).body.code.length + 1) := by
            rw [show (((bracedBlock body).code ++
                [.springe ((variantArms rest).body.code.length + 1)]).length - 1) =
                (bracedBlock body).code.length by
              simp only [List.length_append, List.length_singleton]; omega] at last
            rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at last
          subst b
          exact nichtSeq_springe ((variantArms rest).body.code.length + 1))
        have topEq : (tail.zahle 1).zahle armCost = tail.zahle (armCost + 1 + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
          List.map_append, List.append_assoc, topEq] using total
  | payload label binder ordinary body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      obtain ⟨armCost, hArm, restCost, hRest, hcostEq⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeArme, hRest] using hcost)
      cases hcostEq
      have leftBand : SeqBand (bracedBlock body).code
          (left.map (fun r => some ⟨owner, r⟩)) ((tail.zahle 2).zahle armCost)
          (tail.zahle 2) owner :=
        bracedRestProfil_seqBand oracle gut owner body pc (tail.zahle 2) armCost hArm leftProfile
      have mid1 : SeqBand [.blockEnde 1] [some ⟨owner, tail.zahle 2⟩]
          (tail.zahle 2) (tail.zahle 2) owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .blockEnde 1 := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
          omega
        · intro nonempty
          exact ⟨tail.zahle 2, rfl, le_rfl, rfl⟩
      have mid2 : SeqBand [.springe ((variantArms rest).body.code.length + 1)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) (tail.zahle 1) owner := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro i b counts hi
          simp only [List.length_singleton] at hi
          omega
        · intro b counts last seq
          have bEq : b = .springe ((variantArms rest).body.code.length + 1) := Option.some.inj (by
            simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
          subst b
          exact (nichtSeq_springe ((variantArms rest).body.code.length + 1) seq).elim
        · intro nonempty
          exact ⟨tail.zahle 1, rfl, le_rfl, rfl⟩
      have rightBand : SeqBand (variantArms rest).body.code
          (right.map (fun r => some ⟨owner, r⟩)) (tail.zahle restCost) tail owner :=
        armsRestProfil_seqBand oracle gut owner rest (pc + left.length + 2) tail restCost hRest rightProfile
      have leftNonempty : (bracedBlock body).code ≠ [] := by
        simp only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
          List.append_eq_empty, List.singleton_ne_nil, Bool.or_false, Bool.false_eq_true,
          not_false_eq_true]
      have s12 := seqBand_append_gleich leftNonempty (by simp only [List.singleton_ne_nil,
        not_false_eq_true]) leftBand mid1
      have s123 : SeqBand ((bracedBlock body).code ++ [.blockEnde 1, .springe ((variantArms rest).body.code.length + 1)])
          ((left.map (fun r => some ⟨owner, r⟩)) ++ [some ⟨owner, tail.zahle 2⟩, some ⟨owner, tail.zahle 1⟩])
          ((tail.zahle 2).zahle armCost) (tail.zahle 1) owner := by
        have combined := seqBand_append_nichtSeq (by simp only [List.cons_ne_nil,
          not_false_eq_true]) (by simp only [List.singleton_ne_nil, not_false_eq_true]) s12 mid2 (by
          intro b last
          have bEq : b = .blockEnde 1 := by
            rw [show (((bracedBlock body).code ++ [.blockEnde 1]).length - 1) =
                (bracedBlock body).code.length by
              simp only [List.length_append, List.length_singleton]; omega] at last
            rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at last
          subst b
          intro seq
          simp only [sequentialArt, kostenTaktart, reduceCtorEq, false_or, or_false,
            not_false_eq_true] at seq)
        simpa only [List.append_assoc] using combined
      by_cases emptyRest : (variantArms rest).body.code = []
      · have rightRowsNil : right = [] := by
          obtain ⟨len, _⟩ := rightBand.1
          rw [emptyRest, List.length_nil] at len
          cases right with
          | nil => rfl
          | cons => simp only [List.length_cons] at len; omega
        rw [emptyRest, rightRowsNil, List.append_nil, List.map_append, List.nil_append]
        have topEq : (tail.zahle 2).zahle armCost = tail.zahle (armCost + 1 + 1 + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [topEq] using s123
      · have total := seqBand_append_nichtSeq (by simp only [List.cons_ne_nil,
          not_false_eq_true]) emptyRest s123 rightBand (by
          intro b last
          have bEq : b = .springe ((variantArms rest).body.code.length + 1) := by
            rw [show ((((bracedBlock body).code ++ [.blockEnde 1]) ++
                [.springe ((variantArms rest).body.code.length + 1)]).length - 1) =
                ((bracedBlock body).code ++ [.blockEnde 1]).length by
              simp only [List.length_append, List.length_singleton]; omega] at last
            rwa [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at last
          subst b
          exact nichtSeq_springe ((variantArms rest).body.code.length + 1))
        have topEq : (tail.zahle 2).zahle armCost = tail.zahle (armCost + 1 + 1 + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, List.map_append, List.append_assoc, topEq] using total
  | wildcard body _ _ => by
      exact bracedRestProfil_seqBand oracle gut owner body pc tail cost hcost profile

end

end Gabbro.Core.Beobachtung
