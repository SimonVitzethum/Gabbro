module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftFaelleSchleife

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem stmt_seqBand_ite (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) {result : Option (Ty .value)}
    {scope : Scope} (condition : Expr scope .bool)
    (yes no : BracedBlock result scope)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle (Stmt.ite condition yes no) = some cost)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail (Stmt.ite condition yes no) = some rows)
    (hyes : ∀ (pc' : Nat) (tail' : KostenRestZeile) (cost' : Nat)
        (hcost' : schaetzeBracedBlock oracle yes = some cost')
        {rows' : KostenRestProfil},
        bracedRestProfil oracle pc' tail' yes = some rows' →
        SeqBand (bracedBlock yes).code (rows'.map (fun r => some ⟨owner, r⟩))
          (tail'.zahle cost') tail' owner)
    (hno : ∀ (pc' : Nat) (tail' : KostenRestZeile) (cost' : Nat)
        (hcost' : schaetzeBracedBlock oracle no = some cost')
        {rows' : KostenRestProfil},
        bracedRestProfil oracle pc' tail' no = some rows' →
        SeqBand (bracedBlock no).code (rows'.map (fun r => some ⟨owner, r⟩))
          (tail'.zahle cost') tail' owner) :
    SeqBand (stmt (Stmt.ite condition yes no)).code
      (rows.map (fun r => some ⟨owner, r⟩)) (tail.zahle cost) tail owner := by
  simp only [stmtRestProfil] at profile
  obtain ⟨noCost, hnoCost, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨yesCost, hyesCost, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let head := (expr 0 condition).code.length + 1
  have costEq : cost = (expr 0 condition).code.length + 1 + yesCost + 1 + noCost := by
    simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten,
      hnoCost, hyesCost, Option.bind_eq_bind, Option.bind_some] at hcost
    cases hcost
    omega
  have s1Band : SeqBand ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)])
      (((tail.zahle (yesCost + 1 + noCost)).vor head).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (tail.zahle cost) (tail.zahle (yesCost + 1 + noCost)) owner := by
    have v := seqBand_of_versorgung (zeilenversorgung_vor (tail.zahle (yesCost + 1 + noCost))
      ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)])
      (n := head) (by simp only [head, List.length_append, List.length_singleton])) (owner := owner)
    have topEq : (tail.zahle (yesCost + 1 + noCost)).zahle head = tail.zahle cost := by
      simp only [KostenRestZeile.zahle, head, costEq]
      congr 1
      omega
    simpa only [topEq] using v
  have s2Band : SeqBand (bracedBlock yes).code
      (yesRows.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ((tail.zahle 1).zahle yesCost)
      (tail.zahle 1) owner :=
    hyes (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yesCost
      hyesCost yesProfile
  have s3Band : SeqBand [.springe ((bracedBlock no).code.length + 1)]
      [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) (tail.zahle 1) owner := by
    apply seqBand_ein
    intro counts seq
    exact (liftSeq_nichtSeq_springe ((bracedBlock no).code.length + 1) seq).elim
  have s4Band : SeqBand (bracedBlock no).code
      (noRows.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle noCost) tail owner :=
    hno (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1)
      tail noCost hnoCost noProfile
  have s12 : SeqBand
      (((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
        (bracedBlock yes).code)
      ((((tail.zahle (yesCost + 1 + noCost)).vor head) ++ yesRows).map
        (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle cost) (tail.zahle 1) owner := by
    have nonempty1 : ((expr 0 condition).code ++
        [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_nichtSeq nonempty1
      (liftSeq_braced_code_nichtLeer yes) s1Band s2Band (by
        intro b last
        have hlast := liftSeq_last_append_singleton (expr 0 condition).code
          (.springeWenn 0 false ((bracedBlock yes).code.length + 2))
        rw [hlast] at last
        have bEq : b = .springeWenn 0 false ((bracedBlock yes).code.length + 2) :=
          Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_springeWenn 0 false ((bracedBlock yes).code.length + 2))
    simpa only [List.map_append, List.append_assoc] using combined
  have s123 : SeqBand
      ((((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
        (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)])
      ((((tail.zahle (yesCost + 1 + noCost)).vor head) ++ yesRows ++
        [tail.zahle 1]).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (tail.zahle cost) (tail.zahle 1) owner := by
    have nonempty1 : (((expr 0 condition).code ++
        [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
        (bracedBlock yes).code) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_gleich nonempty1
      ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
      s12 s3Band
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have total : SeqBand
      (((((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
        (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)]) ++
        (bracedBlock no).code)
      ((((tail.zahle (yesCost + 1 + noCost)).vor head) ++ yesRows ++
        [tail.zahle 1] ++ noRows).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
    have nonempty1 : ((((expr 0 condition).code ++
        [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
        (bracedBlock yes).code) ++ [.springe ((bracedBlock no).code.length + 1)]) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    have combined := seqBand_append_nichtSeq nonempty1
      (liftSeq_braced_code_nichtLeer no) s123 s4Band (by
        intro b last
        have hlast := liftSeq_last_append_singleton
          (((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
            (bracedBlock yes).code)
          (.springe ((bracedBlock no).code.length + 1))
        rw [hlast] at last
        have bEq : b = .springe ((bracedBlock no).code.length + 1) := Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_springe ((bracedBlock no).code.length + 1))
    simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have codeEq : (stmt (Stmt.ite condition yes no)).code =
      (((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]) ++
        (bracedBlock yes).code ++ [.springe ((bracedBlock no).code.length + 1)] ++
        (bracedBlock no).code) := by rfl
  rw [codeEq]
  simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using total

set_option maxHeartbeats 400000 in
theorem stmt_seqBand_variant (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) {result : Option (Ty .value)}
    {scope : Scope} {name : List Char} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (value : Expr scope (variantValueType name labels payloads))
    (arms : VariantArms result scope false labels payloads)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle (Stmt.variantMatch value arms) = some cost)
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail (Stmt.variantMatch value arms) = some rows)
    (harms : ∀ (tree : VariantArms result scope false labels payloads) (pc' : Nat)
        (tail' : KostenRestZeile) (cost' : Nat) (hcost' : schaetzeArme oracle tree = some cost')
        {rows' : KostenRestProfil},
        armsRestProfil oracle pc' tail' tree = some rows' →
        SeqBand (variantArms tree).body.code (rows'.map (fun r => some ⟨owner, r⟩))
          (tail'.zahle cost') tail' owner) :
    SeqBand (stmt (Stmt.variantMatch value arms)).code
      (rows.map (fun r => some ⟨owner, r⟩)) (tail.zahle cost) tail owner := by
  simp only [stmtRestProfil] at profile
  obtain ⟨armsCost, hArmsCost, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  let head := (expr 0 value).code.length + 1
  have costEq : cost = (expr 0 value).code.length + 1 + armsCost := by
    simp only [schaetzeStmt, fragmentKosten_laenge, Wirkungsklasse.kostenZeile_kosten,
      hArmsCost, Option.bind_eq_bind, Option.bind_some] at hcost
    cases hcost
    omega
  have s1Band : SeqBand
      ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches])
      (((tail.zahle armsCost).vor head).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
      (tail.zahle cost) (tail.zahle armsCost) owner := by
    have v := seqBand_of_versorgung (zeilenversorgung_vor (tail.zahle armsCost)
      ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches])
      (n := head) (by simp only [head, List.length_append, List.length_singleton])) (owner := owner)
    have topEq : (tail.zahle armsCost).zahle head = tail.zahle cost := by
      simp only [KostenRestZeile.zahle, head, costEq]
      congr 1
      omega
    simpa only [topEq] using v
  have s2Band : SeqBand (variantArms arms).body.code
      (armRows.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle armsCost) tail owner :=
    harms arms (pc + (expr 0 value).code.length + 1) tail armsCost hArmsCost armProfile
  have total : SeqBand
      (((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches]) ++
        (variantArms arms).body.code)
      ((((tail.zahle armsCost).vor head) ++ armRows).map
        (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle cost) tail owner := by
    have nonempty1 : ((expr 0 value).code ++
        [.waehleVariante 0 name labels payloads (variantArms arms).branches]) ≠ [] := by
      apply (liftSeq_nichtLeer_iff_laeng _).2
      simp only [List.length_append, List.length_singleton]
      omega
    by_cases emptyArms : (variantArms arms).body.code = []
    · have armsRowsNil : armRows = [] := by
        have lenEq := s2Band.1
        simp only [List.length_map] at lenEq
        rw [emptyArms, List.length_nil] at lenEq
        by_contra ne
        have pos := (liftSeq_nichtLeer_iff_laeng armRows).1 ne
        omega
      have s1BandTail : SeqBand
          ((expr 0 value).code ++
            [.waehleVariante 0 name labels payloads (variantArms arms).branches])
          (((tail.zahle armsCost).vor head).map (fun r : KostenRestZeile => some ⟨owner, r⟩))
          (tail.zahle cost) tail owner :=
        seqBand_footer_setze s1Band nonempty1 (by
          intro b last
          have hlast := liftSeq_last_append_singleton (expr 0 value).code
            (.waehleVariante 0 name labels payloads (variantArms arms).branches)
          rw [hlast] at last
          have bEq : b = .waehleVariante 0 name labels payloads (variantArms arms).branches :=
            Option.some.inj last.symm
          subst b
          exact liftSeq_nichtSeq_waehleVariante 0 name labels payloads (variantArms arms).branches)
      simpa only [emptyArms, armsRowsNil, List.append_nil, List.map_append, List.map_nil]
        using s1BandTail
    · have combined := seqBand_append_nichtSeq nonempty1 emptyArms s1Band s2Band (by
        intro b last
        have hlast := liftSeq_last_append_singleton (expr 0 value).code
          (.waehleVariante 0 name labels payloads (variantArms arms).branches)
        rw [hlast] at last
        have bEq : b = .waehleVariante 0 name labels payloads (variantArms arms).branches :=
          Option.some.inj last.symm
        subst b
        exact liftSeq_nichtSeq_waehleVariante 0 name labels payloads (variantArms arms).branches)
      simpa only [List.map_append, List.append_assoc, List.map_cons, List.map_nil] using combined
  have codeEq : (stmt (Stmt.variantMatch value arms)).code =
      ((expr 0 value).code ++ [.waehleVariante 0 name labels payloads (variantArms arms).branches]) ++
        (variantArms arms).body.code := by rfl
  rw [codeEq]
  simpa only [List.map_append, List.map_cons, List.map_nil] using total

end Gabbro.Core.Beobachtung
