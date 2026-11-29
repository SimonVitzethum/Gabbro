module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftFaelleVerzweig

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual

theorem stmtRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Stmt result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeStmt oracle tree = some cost) {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows) :
    SeqBand (stmt tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  match tree with
  | .whileBounded condition bound staticBound nonnegative overflow body =>
      exact stmt_seqBand_while oracle gut owner condition bound staticBound nonnegative
        overflow body pc tail cost hcost profile
        (by
          intro pc' tail' cost' hcost' rows' hprofile
          exact bracedRestProfil_seqBand oracle gut owner body pc' tail' cost' hcost' hprofile)
  | .forRange name ordinary lo hi staticBounds overflow body =>
      exact stmt_seqBand_for oracle gut owner ordinary lo hi staticBounds overflow body
        pc tail cost hcost profile
        (by
          intro pc' tail' cost' hcost' rows' hprofile
          exact bracedRestProfil_seqBand oracle gut owner body pc' tail' cost' hcost' hprofile)
  | .ite condition yes no =>
      exact stmt_seqBand_ite oracle gut owner condition yes no pc tail cost hcost profile
        (by
          intro pc' tail' cost' hcost' rows' hprofile
          exact bracedRestProfil_seqBand oracle gut owner yes pc' tail' cost' hcost' hprofile)
        (by
          intro pc' tail' cost' hcost' rows' hprofile
          exact bracedRestProfil_seqBand oracle gut owner no pc' tail' cost' hcost' hprofile)
  | .variantMatch value arms =>
      exact stmt_seqBand_variant oracle gut owner value arms pc tail cost hcost profile
        (by
          intro pc' tail' cost' hcost' rows' hprofile
          exact armsRestProfil_seqBand oracle gut owner arms pc' tail' cost' hcost' hprofile)
  | .forever _ _ => cases hcost
  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable ..
  | .directCall .. | .bindDirect .. | .tupleBind .. | .assignField ..
  | .letMutableValue .. | .letOption .. | .retOption .. | .letRegion ..
  | .access .. | .emit .. | .release .. | .narrowElse .. =>
      exact stmt_seqBand_leaf oracle gut owner _ pc tail cost hcost
        (by simp only [IstBlattStmt]) profile

theorem blockRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : Block result before after)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBlock oracle tree = some cost) {rows : KostenRestProfil}
    (profile : blockRestProfil oracle pc tail tree = some rows) :
    SeqBand (block tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  match tree with
  | .done =>
      cases profile
      cases hcost
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro i b counts hi
        simp only [block, Fragment.leer, List.length_nil] at hi
        omega
      · intro b counts last seq
        simp only [block, Fragment.leer, List.length_nil, Nat.zero_sub, List.getElem?_nil] at last
        cases last
      · intro nonempty
        exact (nonempty rfl).elim
  | .step first rest =>
      simp only [blockRestProfil] at profile
      obtain ⟨restCost, hRest, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      have hrows : rows = left ++ right := by
        have h := congrArg (fun o : Option KostenRestProfil => o.getD []) same.symm
        simpa only [Option.getD_some, Option.pure_def] using h
      obtain ⟨firstCost, hFirst, hcostEq⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeBlock, hRest, Option.bind_eq_bind] using hcost)
      have costEqNat : cost = firstCost + restCost := by
        have h := congrArg (fun o : Option Nat => o.getD 0) hcostEq.symm
        simpa only [Option.getD_some] using h
      rw [costEqNat]
      have leftBand : SeqBand (stmt first).code
          (left.map (fun r : KostenRestZeile => some ⟨owner, r⟩))
          ((tail.zahle restCost).zahle firstCost) (tail.zahle restCost) owner :=
        stmtRestProfil_seqBand oracle gut owner first pc (tail.zahle restCost) firstCost
          hFirst leftProfile
      have rightBand : SeqBand (block rest).code
          (right.map (fun r : KostenRestZeile => some ⟨owner, r⟩))
          (tail.zahle restCost) tail owner :=
        blockRestProfil_seqBand oracle gut owner rest (pc + left.length) tail restCost
          hRest rightProfile
      have leftNonempty : (stmt first).code ≠ [] := by
        apply (liftSeq_nichtLeer_iff_laeng _).2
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
      by_cases emptyRest : (block rest).code = []
      · have rightRowsNil : right = [] := by
          have lenEq := rightBand.1
          simp only [List.length_map] at lenEq
          rw [emptyRest, List.length_nil] at lenEq
          exact List.eq_nil_iff_length_eq_zero.mpr lenEq
        have leftBandTail : SeqBand (stmt first).code
            (left.map (fun r : KostenRestZeile => some ⟨owner, r⟩))
            (tail.zahle (firstCost + restCost)) tail owner := by
          obtain ⟨len, folge, ende, start⟩ := leftBand
          refine ⟨len, folge, ?_, ?_⟩
          · intro b counts last seq
            obtain ⟨row, hrow, paesse, drop⟩ := ende b counts last seq
            refine ⟨row, hrow, ?_, ?_⟩
            · simpa only [KostenRestZeile.zahle] using paesse
            · simp only [KostenRestZeile.wert, KostenRestZeile.zahle] at drop ⊢
              omega
          · intro nonempty
            obtain ⟨first, hfirst, bound, paesse⟩ := start nonempty
            refine ⟨first, hfirst, ?_, ?_⟩
            · simp only [KostenRestZeile.zahle] at bound ⊢
              omega
            · simpa only [KostenRestZeile.zahle] using paesse
        simpa only [hrows, block, Fragment.anhaengen, emptyRest, List.append_nil,
          rightRowsNil, List.map_append, List.nil_append] using leftBandTail
      · have combined := seqBand_append leftNonempty emptyRest leftBand rightBand ⟨le_rfl, rfl⟩
        have topEq : (tail.zahle restCost).zahle firstCost = tail.zahle (firstCost + restCost) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [hrows, block, Fragment.anhaengen, List.map_append, List.append_assoc, topEq] using combined

theorem bracedRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier) (tree : BracedBlock result before)
    (pc : Nat) (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeBracedBlock oracle tree = some cost) {rows : KostenRestProfil}
    (profile : bracedRestProfil oracle pc tail tree = some rows) :
    SeqBand (bracedBlock tree).code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  match tree with
  | .braces (after := after) body =>
      simp only [bracedRestProfil] at profile
      obtain ⟨inner, innerProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      obtain ⟨bodyCost, hBody, hcostEq⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeBracedBlock, Wirkungsklasse.kostenZeile_kosten,
          Option.bind_eq_bind] using hcost)
      cases hcostEq
      have innerBand : SeqBand (block body).code
          (inner.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ((tail.zahle 1).zahle bodyCost)
          (tail.zahle 1) owner :=
        blockRestProfil_seqBand oracle gut owner body pc (tail.zahle 1) bodyCost hBody innerProfile
      have endBand : SeqBand [.blockEnde (after.length - before.length)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) tail owner := by
        apply seqBand_ein
        intro counts seq
        refine ⟨rfl, ?_⟩
        simp only [KostenRestZeile.zahle_wert]
        omega
      by_cases emptyBody : (block body).code = []
      · have innerRowsNil : inner = [] := by
          have lenEq := innerBand.1
          simp only [List.length_map] at lenEq
          rw [emptyBody, List.length_nil] at lenEq
          exact List.eq_nil_iff_length_eq_zero.mpr lenEq
        have endBandTop : SeqBand [.blockEnde (after.length - before.length)]
            [some ⟨owner, tail.zahle 1⟩] (tail.zahle (bodyCost + 1)) tail owner :=
          seqBand_top_erhoehe endBand (by simp only [KostenRestZeile.zahle]; omega) rfl
        simpa only [bracedBlock, emptyBody, List.append_nil, Fragment.anhaengen,
          Fragment.mitScope_code, Fragment.einzel, List.map_append, List.nil_append,
          innerRowsNil, List.map_cons, List.map_nil] using endBandTop
      · have combined := seqBand_append_gleich emptyBody
          ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
          innerBand endBand
        have topEq : (tail.zahle 1).zahle bodyCost = tail.zahle (bodyCost + 1) := by
          simp only [KostenRestZeile.zahle]
          congr 1
          omega
        simpa only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
          List.map_append, List.append_assoc, topEq, List.map_cons, List.map_nil] using combined

theorem armsRestProfil_seqBand (oracle : Identifier → Nat → Option Nat)
    (gut : oracleGut oracle) (owner : Option Identifier)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat)
    (tail : KostenRestZeile) (cost : Nat)
    (hcost : schaetzeArme oracle tree = some cost) {rows : KostenRestProfil}
    (profile : armsRestProfil oracle pc tail tree = some rows) :
    SeqBand (variantArms tree).body.code (rows.map (fun r => some ⟨owner, r⟩))
      (tail.zahle cost) tail owner := by
  match tree with
  | .done =>
      cases profile
      cases hcost
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro i b counts hi
        simp only [variantArms, Fragment.leer, List.length_nil] at hi
        omega
      · intro b counts last seq
        simp only [variantArms, Fragment.leer, List.length_nil, Nat.zero_sub, List.getElem?_nil] at last
        cases last
      · intro nonempty
        exact (nonempty rfl).elim
  | .nullary label caseName body rest =>
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      have rowsEq : rows = left ++ [tail.zahle 1] ++ right := by
        injection same with h
        exact h.symm
      subst rows
      obtain ⟨armCost, hArm, profileCost⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeArme, Option.bind_eq_bind] using hcost)
      obtain ⟨restCost, hRest, hcostEq⟩ := Option.bind_eq_some_iff.mp profileCost
      cases hcostEq
      have leftBand : SeqBand (bracedBlock body).code
          (left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ((tail.zahle 1).zahle armCost)
          (tail.zahle 1) owner :=
        bracedRestProfil_seqBand oracle gut owner body pc (tail.zahle 1) armCost hArm leftProfile
      have midBand : SeqBand [Befehl.springe ((variantArms rest).body.code.length + 1)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) (tail.zahle 1) owner := by
        apply seqBand_ein
        intro counts seq
        exact (liftSeq_nichtSeq_springe ((variantArms rest).body.code.length + 1) seq).elim
      have rightBand : SeqBand (variantArms rest).body.code
          (right.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle restCost) tail owner :=
        armsRestProfil_seqBand oracle gut owner rest (pc + left.length + 1) tail restCost
          hRest rightProfile
      have s12 := seqBand_append_gleich (liftSeq_braced_code_nichtLeer body)
        ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
        leftBand midBand
      by_cases emptyRest : (variantArms rest).body.code = []
      · have rightRowsNil : right = [] := by
          have lenEq := rightBand.1
          simp only [List.length_map] at lenEq
          rw [emptyRest, List.length_nil] at lenEq
          exact List.eq_nil_iff_length_eq_zero.mpr lenEq
        have s12Tail : SeqBand ((bracedBlock body).code ++
            [Befehl.springe ((variantArms rest).body.code.length + 1)])
            ((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
              [some ⟨owner, tail.zahle 1⟩])
            ((tail.zahle 1).zahle armCost) tail owner :=
          seqBand_footer_setze s12
            ((liftSeq_nichtLeer_iff_laeng _).2 (by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega)) (by
              intro b last
              have hlast := liftSeq_last_append_singleton (bracedBlock body).code
                (Befehl.springe ((variantArms rest).body.code.length + 1))
              rw [hlast] at last
              have bEq : b = Befehl.springe ((variantArms rest).body.code.length + 1) :=
                Option.some.inj last.symm
              subst b
              exact liftSeq_nichtSeq_springe ((variantArms rest).body.code.length + 1))
        have s12Top : SeqBand ((bracedBlock body).code ++
            [Befehl.springe ((variantArms rest).body.code.length + 1)])
            ((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
              [some ⟨owner, tail.zahle 1⟩])
            (tail.zahle (armCost + befehlKosten (.springe 1) + restCost)) tail owner :=
          seqBand_top_erhoehe s12Tail (by
            simp only [KostenRestZeile.zahle, befehlKosten, Befehl.klasse,
              Wirkungsklasse.kostenZeile_kosten]
            omega) rfl
        simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, emptyRest, rightRowsNil, List.append_nil, List.map_append,
          List.nil_append, List.map_cons, List.map_nil, List.singleton_append] using s12Top
      · have total := seqBand_append_nichtSeq
          ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_append, List.length_singleton]; omega))
          emptyRest s12 rightBand (by
            intro b last
            have hlast := liftSeq_last_append_singleton (bracedBlock body).code
              (Befehl.springe ((variantArms rest).body.code.length + 1))
            rw [hlast] at last
            have bEq : b = Befehl.springe ((variantArms rest).body.code.length + 1) :=
              Option.some.inj last.symm
            subst b
            exact liftSeq_nichtSeq_springe ((variantArms rest).body.code.length + 1))
        have totalTop : SeqBand
            (((bracedBlock body).code ++
              [Befehl.springe ((variantArms rest).body.code.length + 1)]) ++
              (variantArms rest).body.code)
            (((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
              [some ⟨owner, tail.zahle 1⟩]) ++
              (right.map (fun r : KostenRestZeile => some ⟨owner, r⟩)))
            (tail.zahle (armCost + befehlKosten (Befehl.springe 1) + restCost)) tail owner :=
          seqBand_top_erhoehe total (by
            simp only [KostenRestZeile.zahle, befehlKosten, Befehl.klasse,
              Wirkungsklasse.kostenZeile_kosten]
            omega) rfl
        simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
          List.map_append, List.append_assoc, List.map_cons, List.map_nil] using totalTop
  | .payload (type := type) label binder ordinary body rest =>
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      have rowsEq : rows = left ++ [tail.zahle 2, tail.zahle 1] ++ right := by
        injection same with h
        exact h.symm
      subst rows
      obtain ⟨armCost, hArm, profileCost⟩ := Option.bind_eq_some_iff.mp (by
        simpa only [schaetzeArme, Option.bind_eq_bind] using hcost)
      obtain ⟨restCost, hRest, hcostEq⟩ := Option.bind_eq_some_iff.mp profileCost
      cases hcostEq
      have leftBand : SeqBand (bracedBlock body).code
          (left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ((tail.zahle 2).zahle armCost)
          (tail.zahle 2) owner :=
        bracedRestProfil_seqBand oracle gut owner body pc (tail.zahle 2) armCost hArm leftProfile
      have mid1 : SeqBand [Befehl.blockEnde 1] [some ⟨owner, tail.zahle 2⟩]
          (tail.zahle 2) (tail.zahle 1) owner := by
        apply seqBand_ein
        intro counts seq
        refine ⟨rfl, ?_⟩
        simp only [KostenRestZeile.zahle_wert]
        omega
      have mid2 : SeqBand [Befehl.springe ((variantArms rest).body.code.length + 1)]
          [some ⟨owner, tail.zahle 1⟩] (tail.zahle 1) (tail.zahle 1) owner := by
        apply seqBand_ein
        intro counts seq
        exact (liftSeq_nichtSeq_springe ((variantArms rest).body.code.length + 1) seq).elim
      have rightBand : SeqBand (variantArms rest).body.code
          (right.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) (tail.zahle restCost) tail owner :=
        armsRestProfil_seqBand oracle gut owner rest (pc + left.length + 2) tail restCost
          hRest rightProfile
      have s12 := seqBand_append_gleich (liftSeq_braced_code_nichtLeer body)
        ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
        leftBand mid1
      have s123 : SeqBand ((bracedBlock body).code ++ [.blockEnde 1,
          .springe ((variantArms rest).body.code.length + 1)])
          ((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
            [some ⟨owner, tail.zahle 2⟩, some ⟨owner, tail.zahle 1⟩])
          ((tail.zahle 2).zahle armCost) (tail.zahle 1) owner := by
        have combined := seqBand_append_gleich
          ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_append, List.length_singleton]; omega))
          ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_singleton]; omega))
          s12 mid2
        simpa only [List.append_assoc, List.map_append, List.map_cons, List.map_nil,
          List.singleton_append] using combined
      by_cases emptyRest : (variantArms rest).body.code = []
      · have rightRowsNil : right = [] := by
          have lenEq := rightBand.1
          simp only [List.length_map] at lenEq
          rw [emptyRest, List.length_nil] at lenEq
          exact List.eq_nil_iff_length_eq_zero.mpr lenEq
        have s123Tail : SeqBand ((bracedBlock body).code ++ [.blockEnde 1,
            .springe ((variantArms rest).body.code.length + 1)])
            ((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
              [some ⟨owner, tail.zahle 2⟩, some ⟨owner, tail.zahle 1⟩])
            ((tail.zahle 2).zahle armCost) tail owner :=
          seqBand_footer_setze s123
            ((liftSeq_nichtLeer_iff_laeng _).2 (by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega)) (by
              intro b last
              have last' : (((bracedBlock body).code ++ [Befehl.blockEnde 1]) ++
                  [Befehl.springe ((variantArms rest).body.code.length + 1)])[
                    (((bracedBlock body).code ++ [Befehl.blockEnde 1]) ++
                      [Befehl.springe ((variantArms rest).body.code.length + 1)]).length - 1]? =
                  some b := by
                simpa only [List.append_assoc, List.singleton_append] using last
              have hlast := liftSeq_last_append_singleton
                ((bracedBlock body).code ++ [Befehl.blockEnde 1])
                (Befehl.springe ((variantArms rest).body.code.length + 1))
              rw [hlast] at last'
              have bEq : b = Befehl.springe ((variantArms rest).body.code.length + 1) :=
                Option.some.inj last'.symm
              subst b
              exact liftSeq_nichtSeq_springe ((variantArms rest).body.code.length + 1))
        have s123Top : SeqBand ((bracedBlock body).code ++ [.blockEnde 1,
            .springe ((variantArms rest).body.code.length + 1)])
            ((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
              [some ⟨owner, tail.zahle 2⟩, some ⟨owner, tail.zahle 1⟩])
            (tail.zahle (armCost + befehlKosten (Befehl.blockEnde 1) +
              befehlKosten (.springe 1) + restCost)) tail owner :=
          seqBand_top_erhoehe s123Tail (by
            simp only [KostenRestZeile.zahle, befehlKosten, Befehl.klasse,
              Wirkungsklasse.kostenZeile_kosten]
            omega) rfl
        simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, emptyRest, rightRowsNil, List.append_nil, List.map_append,
          List.nil_append, List.map_cons, List.map_nil, List.singleton_append,
          List.append_assoc] using s123Top
      · have total := seqBand_append_nichtSeq
          ((liftSeq_nichtLeer_iff_laeng _).2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
          emptyRest s123 rightBand (by
            intro b last
            have last' : (((bracedBlock body).code ++ [Befehl.blockEnde 1]) ++
                [Befehl.springe ((variantArms rest).body.code.length + 1)])[
                  (((bracedBlock body).code ++ [Befehl.blockEnde 1]) ++
                    [Befehl.springe ((variantArms rest).body.code.length + 1)]).length - 1]? =
                some b := by
              simpa only [List.append_assoc, List.singleton_append] using last
            have hlast := liftSeq_last_append_singleton
              ((bracedBlock body).code ++ [Befehl.blockEnde 1])
              (Befehl.springe ((variantArms rest).body.code.length + 1))
            rw [hlast] at last'
            have bEq : b = Befehl.springe ((variantArms rest).body.code.length + 1) :=
              Option.some.inj last'.symm
            subst b
            exact liftSeq_nichtSeq_springe ((variantArms rest).body.code.length + 1))
        have totalTop : SeqBand
            (((bracedBlock body).code ++
              [Befehl.blockEnde 1, Befehl.springe ((variantArms rest).body.code.length + 1)]) ++
              (variantArms rest).body.code)
            (((left.map (fun r : KostenRestZeile => some ⟨owner, r⟩)) ++
              [some ⟨owner, tail.zahle 2⟩, some ⟨owner, tail.zahle 1⟩]) ++
              (right.map (fun r : KostenRestZeile => some ⟨owner, r⟩)))
            (tail.zahle (armCost + befehlKosten (Befehl.blockEnde 1) +
              befehlKosten (Befehl.springe 1) + restCost)) tail owner :=
          seqBand_top_erhoehe total (by
            simp only [KostenRestZeile.zahle, befehlKosten, Befehl.klasse,
              Wirkungsklasse.kostenZeile_kosten]
            omega) rfl
        simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
          Fragment.mitScope_code, List.map_append, List.append_assoc,
          List.map_cons, List.map_nil, List.singleton_append] using totalTop
  | .wildcard body _ _ =>
      exact bracedRestProfil_seqBand oracle gut owner body pc tail cost hcost profile
termination_by structural tree
end

end Gabbro.Core.Beobachtung
