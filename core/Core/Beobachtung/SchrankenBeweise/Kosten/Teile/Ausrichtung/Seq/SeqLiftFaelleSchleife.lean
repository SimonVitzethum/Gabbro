module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftFaelle

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem stmt_seqBand_while (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) {result : Option (Ty .value)}
    {scope : Scope} {lo hi : Int}
    (condition : Expr scope .bool) (bound : Expr scope (.int lo hi))
    (staticBound : bound.static) (nonnegative : 0 ≤ lo) (overflow : Identifier)
    (body : BracedBlock result scope)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle
      (Stmt.whileBounded condition bound staticBound nonnegative overflow body) = some cost)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (Stmt.whileBounded condition bound staticBound nonnegative overflow body) = some rows)
    (hbraced : ∀ (body' : BracedBlock result scope) (pc' : Nat) (tail' : KostenRestZeile)
        (cost' : Nat) (hcost' : schaetzeBracedBlock oracle body' = some cost')
        {rows' : KostenRestProfil},
        bracedRestProfil oracle pc' tail' body' = some rows' →
        SeqBand (bracedBlock body').code (rows'.map (fun r => some ⟨owner, r⟩))
          (tail'.zahle cost') tail' owner) :
    SeqBand (stmt (Stmt.whileBounded condition bound staticBound nonnegative overflow body)).code
      (rows.map (fun r => some ⟨owner, r⟩)) (tail.zahle cost) tail owner := by
  simp only [stmtRestProfil] at profile
  obtain ⟨bodyCost, hbodyCost, profile⟩ := Option.bind_eq_some_iff.mp profile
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
    simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten,
      hbodyCost, Option.bind_eq_bind, Option.bind_some] at hcost
    cases hcost
    simp only [init, cond, trips, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have codeEq :
      (stmt (Stmt.whileBounded condition bound staticBound nonnegative overflow body)).code =
        ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
          (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow] ++
          (bracedBlock body).code) ++ [.zurueckSprung (cond + (bracedBlock body).code.length + 1)] := by
    rfl
  have s1Band : SeqBand
      ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)])
      ((setup.vor init).map (fun r => some ⟨owner, r⟩))
      (setup.zahle init) setup owner :=
    seqBand_of_versorgung (zeilenversorgung_vor setup
      ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)])
      (by simp only [init, List.length_append, List.length_singleton])) (owner := owner)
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
      have bEq : b = whileInstruction condition (bracedBlock body) overflow :=
        Option.some.inj (by
          simpa only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero] using last.symm)
      subst b
      exact (liftSeq_nichtSeq_while condition (bracedBlock body) overflow seq).elim
    · intro nonempty
      exact ⟨atTest, rfl, le_rfl, rfl⟩
  have s4Band : SeqBand (bracedBlock body).code
      (bodyRows.map (fun r => some ⟨owner, r⟩)) (layout.2.zahle bodyCost) layout.2 owner :=
    hbraced body (pc + layout.1.length) layout.2 bodyCost hbodyCost bodyProfile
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
      exact (liftSeq_nichtSeq_zurueckSprung (cond + (bracedBlock body).code.length + 1) seq).elim
    · intro nonempty
      exact ⟨layout.2, rfl, le_rfl, rfl⟩
  have s12 : SeqBand
      ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code)
      ((setup.vor init ++ atTest.vor cond).map (fun r => some ⟨owner, r⟩))
      (setup.zahle init) atTest owner := by
    by_cases condZero : cond = 0
    · have hlen : (expr 0 condition).code.length = 0 := by simpa only [cond] using condZero
      have codeEmpty : (expr 0 condition).code = [] := by
        by_contra ne
        have pos := (liftSeq_nichtLeer_iff_laeng _).1 ne
        omega
      have s1BandAt : SeqBand
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)])
          ((setup.vor init).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
          (setup.zahle init) atTest owner :=
        seqBand_footer_setze s1Band
          ((liftSeq_nichtLeer_iff_laeng _).2 (by
            simp only [List.length_append, List.length_singleton]; omega)) (by
            intro b last
            have hlast := liftSeq_last_append_singleton (expr 0 bound).code
              (.setzePasszahl 0 (cond + 1))
            rw [hlast] at last
            have bEq : b = .setzePasszahl 0 (cond + 1) := Option.some.inj last.symm
            subst b
            exact liftSeq_nichtSeq_setzePasszahl 0 (cond + 1))
      simpa only [codeEmpty, condZero, KostenRestZeile.vor, List.range_zero,
        List.append_nil, List.map_append, List.nil_append, List.map_nil] using s1BandAt
    · have nonempty2 : (expr 0 condition).code ≠ [] := by
        apply (liftSeq_nichtLeer_iff_laeng _).2
        have : 0 < cond := by omega
        simpa only [cond] using this
      have combined := seqBand_append_nichtSeq
        (liftSeq_nichtLeer_iff_laeng _ |>.2 (by
          simp only [List.length_append, List.length_singleton]; omega))
        nonempty2 s1Band s2Band (by
          intro b last
          have hlast := liftSeq_last_append_singleton (expr 0 bound).code
            (.setzePasszahl 0 (cond + 1))
          rw [hlast] at last
          have bEq : b = .setzePasszahl 0 (cond + 1) := Option.some.inj last.symm
          subst b
          exact liftSeq_nichtSeq_setzePasszahl 0 (cond + 1))
      simpa only [List.map_append, List.append_assoc] using combined
  have s123 : SeqBand
      ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code ++
        [whileInstruction condition (bracedBlock body) overflow])
      ((setup.vor init ++ atTest.vor cond ++ [atTest]).map (fun r => some ⟨owner, r⟩))
      (setup.zahle init) atTest owner := by
    have nonempty1 : ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
        (expr 0 condition).code) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append nonempty1
      ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
      s12 s3Band ⟨le_rfl, rfl⟩
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have s1234 : SeqBand
      (((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code ++
        [whileInstruction condition (bracedBlock body) overflow]) ++ (bracedBlock body).code)
      ((setup.vor init ++ atTest.vor cond ++ [atTest] ++ bodyRows).map
        (fun r => some ⟨owner, r⟩)) (setup.zahle init) layout.2 owner := by
    have nonempty1 : ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
        (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_nichtSeq nonempty1 (liftSeq_braced_code_nichtLeer body) s123
      (by simpa only [layoutEq] using s4Band) (by
        intro b last
        have hlast := liftSeq_last_append_singleton
          ((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code)
          (whileInstruction condition (bracedBlock body) overflow)
        rw [hlast] at last
        have bEq : b = whileInstruction condition (bracedBlock body) overflow :=
          Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_while condition (bracedBlock body) overflow)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have total : SeqBand
      ((((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code ++
        [whileInstruction condition (bracedBlock body) overflow]) ++ (bracedBlock body).code) ++
        [.zurueckSprung (cond + (bracedBlock body).code.length + 1)])
      (((setup.vor init ++ atTest.vor cond ++ [atTest] ++ bodyRows) ++
        [layout.2]).map (fun r => some ⟨owner, r⟩)) (setup.zahle init) tail owner := by
    have nonempty1 : (((expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
        (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]) ++
        (bracedBlock body).code) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_gleich nonempty1
      ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
      s1234 s5Band
    simpa only [List.map_append, List.map_cons, List.map_nil] using combined
  have topEq : setup.zahle init = tail.zahle cost := by
    simp only [setup, KostenRestZeile.zahle, KostenRestZeile.vor, init, cond, trips,
      schleifenTestRest, costEq]
    congr 1
    omega
  rw [codeEq]
  change SeqBand _ ((setup.vor init ++ atTest.vor cond ++ [atTest] ++ bodyRows ++
    [layout.2]).map (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle cost) tail owner
  simpa only [topEq, List.map_append, List.append_assoc, List.map_cons, List.map_nil] using total

theorem stmt_seqBand_for (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) {result : Option (Ty .value)}
    {scope : Scope} {name : Identifier} (ordinary : ordinaryLocal name)
    {low lowHi high highLo : Int}
    (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high))
    (staticBounds : lo.static ∧ hi.static) (overflow : Option Identifier)
    (body : BracedBlock result (rangeBinding name low high :: scope))
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle
      (Stmt.forRange name ordinary lo hi staticBounds overflow body) = some cost)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail
      (Stmt.forRange name ordinary lo hi staticBounds overflow body) = some rows)
    (hbraced : ∀ (body' : BracedBlock result (rangeBinding name low high :: scope))
        (pc' : Nat) (tail' : KostenRestZeile) (cost' : Nat)
        (hcost' : schaetzeBracedBlock oracle body' = some cost')
        {rows' : KostenRestProfil},
        bracedRestProfil oracle pc' tail' body' = some rows' →
        SeqBand (bracedBlock body').code (rows'.map (fun r => some ⟨owner, r⟩))
          (tail'.zahle cost') tail' owner) :
    SeqBand (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)).code
      (rows.map (fun r => some ⟨owner, r⟩)) (tail.zahle cost) tail owner := by
  simp only [stmtRestProfil] at profile
  obtain ⟨bodyCost, hbodyCost, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let init := (expr 0 lo).code.length + (expr 1 hi).code.length + 1
  let trips := forSchranke lo hi
  let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 trips
  let setup : KostenRestZeile := tail.zahle (schleifenTestRest 0 bodyCost 1 trips)
  let atTest : KostenRestZeile :=
    ⟨1 + 1 + tail.fest, (pc + init, bodyCost + 1 + 0 + 1) :: tail.paesse⟩
  have layoutEq : layout.1 = setup.vor init ++ [atTest] := by
    simp only [layout, schleifenRestZeilen, setup, atTest, KostenRestZeile.vor,
      List.range_zero, List.map_nil, List.nil_append, List.append_nil, List.append_assoc]
  have backEq : layout.2 = atTest.zahle (1 + 0) := by rfl
  have costEq : cost = init + 2 + trips * (bodyCost + 2) := by
    simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten,
      hbodyCost, Option.bind_eq_bind, Option.bind_some] at hcost
    cases hcost
    simp only [init, trips, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  let index := (rangeBinding name low high).type
  let jump := (bracedBlock body).code.length + 1
  have codeEq : (stmt (Stmt.forRange name ordinary lo hi staticBounds overflow body)).code =
      (((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)] ++
        [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code) ++
        [.forNaechster jump index, .blockEnde 1] := by
    simp only [stmt, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
      jump, index, List.append_assoc]
  have s1Band : SeqBand
      ((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)])
      ((setup.vor init).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (setup.zahle init) setup owner :=
    seqBand_of_versorgung (zeilenversorgung_vor setup
      ((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)])
      (by simp only [init, List.length_append, List.length_singleton])) (owner := owner)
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
      exact (liftSeq_nichtSeq_for (bracedBlock body) overflow seq).elim
    · intro nonempty
      exact ⟨atTest, rfl, le_rfl, rfl⟩
  have s3Band : SeqBand (bracedBlock body).code
      (bodyRows.map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (layout.2.zahle bodyCost) layout.2 owner :=
    hbraced body (pc + layout.1.length) layout.2 bodyCost hbodyCost bodyProfile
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
      exact (liftSeq_nichtSeq_forNaechster jump index seq).elim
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
    have combined := seqBand_append_nichtSeq
      ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
      ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
      v4a v4b (by
        intro b last
        have hlast := liftSeq_last_append_singleton [.forNaechster jump index] (.blockEnde 1)
        rw [hlast] at last
        have bEq : b = .forNaechster jump index := Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_forNaechster jump index)
    simpa only [List.map_cons, List.map_nil] using combined
  have s12 : SeqBand
      (((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
        [forInstruction (bracedBlock body) overflow])
      ((setup.vor init ++ [atTest]).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (setup.zahle init) atTest owner := by
    have nonempty1 : ((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_nichtSeq nonempty1
      ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega)) s1Band s2Band (by
        intro b last
        have hlast := liftSeq_last_append_singleton
          ((expr 0 lo).code ++ (expr 1 hi).code)
          (Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
            (BracedBlock.rangeUses name body).1
            ((BracedBlock.rangeUses name body).2 && overflow.isNone))
        have hlen : ((expr 0 lo).code ++ (expr 1 hi).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]).length =
            ((expr 0 lo).code ++ (expr 1 hi).code).length + 1 := by
          simp only [List.length_append, List.length_singleton]
        rw [hlen, hlast] at last
        have bEq : b = Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone) := Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone))
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have s123 : SeqBand
      ((((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
        [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code)
      ((setup.vor init ++ [atTest] ++ bodyRows).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (setup.zahle init) layout.2 owner := by
    have nonempty1 : (((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
        [forInstruction (bracedBlock body) overflow]) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_nichtSeq nonempty1
      (liftSeq_braced_code_nichtLeer body) s12
      (by simpa only [layoutEq] using s3Band) (by
        intro b last
        have hlast := liftSeq_last_append_singleton
          ((expr 0 lo).code ++ (expr 1 hi).code ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)])
          (forInstruction (bracedBlock body) overflow)
        have hlen : ((((expr 0 lo).code ++ (expr 1 hi).code) ++
            [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
              (BracedBlock.rangeUses name body).1
              ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
            [forInstruction (bracedBlock body) overflow]).length =
            ((expr 0 lo).code ++ (expr 1 hi).code ++
              [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
                (BracedBlock.rangeUses name body).1
                ((BracedBlock.rangeUses name body).2 && overflow.isNone)]).length + 1 := by
          simp only [List.length_append, List.length_singleton]
        rw [hlen, hlast] at last
        have bEq : b = forInstruction (bracedBlock body) overflow := Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_for (bracedBlock body) overflow)
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have total : SeqBand
      (((((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
        [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code) ++
        [.forNaechster jump index, .blockEnde 1])
      ((setup.vor init ++ [atTest] ++ bodyRows ++ [layout.2, tail.zahle 1]).map
        (fun r : KostenRestZeile => some ⟨owner, r⟩)) (setup.zahle init) tail owner := by
    have nonempty1 : ((((expr 0 lo).code ++ (expr 1 hi).code ++
        [Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
          (BracedBlock.rangeUses name body).1
          ((BracedBlock.rangeUses name body).2 && overflow.isNone)]) ++
        [forInstruction (bracedBlock body) overflow]) ++ (bracedBlock body).code) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_gleich nonempty1
      ((liftSeq_nichtLeer_iff_laeng _).2 (by
        simp only [List.length_append, List.length_singleton]; omega)) s123 s4Band
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have topEq : setup.zahle init = tail.zahle cost := by
    simp only [setup, KostenRestZeile.zahle, init, trips, schleifenTestRest, costEq]
    congr 1
    omega
  rw [codeEq]
  change SeqBand _ ((setup.vor init ++ [atTest] ++ bodyRows ++
    [layout.2, tail.zahle 1]).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
    (tail.zahle cost) tail owner
  simpa only [topEq, List.map_append, List.append_assoc, List.map_cons, List.map_nil] using total

end Gabbro.Core.Beobachtung
