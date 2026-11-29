module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyFHilfen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyF
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Rueckkante.ProfilLaenge

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem keinLoopBackjump (jump : Nat) :
    KeinLoopbefehl [.zurueckSprung jump] :=
  keinLoop_singletonF _ _ rfl
    (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)

private theorem keinLoopBlockEnde (n : Nat) :
    KeinLoopbefehl [.blockEnde n] :=
  keinLoop_singletonF _ _ rfl
    (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)

private theorem keinLoopSprung (distance : Nat) :
    KeinLoopbefehl [.springe distance] :=
  keinLoop_singletonF _ _ rfl
    (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)

private theorem keinLoopSpringeWenn (slot : Nat) (value : Bool) (distance : Nat) :
    KeinLoopbefehl [.springeWenn slot value distance] :=
  keinLoop_singletonF _ _ rfl
    (by simp only [kostenTaktart]; decide) (by simp only [kostenTaktart]; decide)


private theorem keinTestAusKeinLoop {code : List Befehl} (clean : KeinLoopbefehl code) :
    ∀ (i : Nat) (b : Befehl), code[i]? = some b → kostenTaktart b ≠ .schleifenTest := by
  intro i b lookup
  exact (clean i b lookup).2

private theorem keinTestAppend {code tail : List Befehl}
    (front : ∀ (i : Nat) (b : Befehl), code[i]? = some b → kostenTaktart b ≠ .schleifenTest)
    (back : ∀ (i : Nat) (b : Befehl), tail[i]? = some b → kostenTaktart b ≠ .schleifenTest) :
    ∀ (i : Nat) (b : Befehl), (code ++ tail)[i]? = some b → kostenTaktart b ≠ .schleifenTest := by
  intro i b lookup
  by_cases inside : i < code.length
  · exact front i b ((List.getElem?_append_left inside).symm.trans lookup)
  · exact back (i - code.length) b
      ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup)

private theorem keinTestSingletonF {b : Befehl} {art : KostenTaktart}
    (h : kostenTaktart b = art) (noTest : art ≠ .schleifenTest) :
    ∀ (i : Nat) (c : Befehl), [b][i]? = some c → kostenTaktart c ≠ .schleifenTest := by
  intro i c lookup
  cases i with
  | zero =>
      cases Option.some.inj lookup
      intro ht
      exact noTest (h.symm.trans ht)
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup

mutual

theorem stmtRestProfil_supplyF (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (name : Option Identifier)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil} {suffix : List (Option KostenRestOrt)}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (suffixHead : suffix[0]? = some (some ⟨name, tail⟩)) :
    LoopTestSupplyOrt pc (stmt tree).code (rows.map (fun r => some ⟨name, r⟩)) suffix :=
  match tree with
  | .whileBounded condition bound _ _ overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, estimate, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, computed, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 bound).code.length + 1
      let cond := (expr 0 condition).code.length
      let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost 0 (boundSchranke bound)
      let jump := cond + (bracedBlock body).code.length + 1
      let headCode := (expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
        (expr 0 condition).code ++ [whileInstruction condition (bracedBlock body) overflow]
      let bodyCode := (bracedBlock body).code
      have bodyFirst : bodyRows[0]? = some (layout.2.zahle bodyCost) := by
        simpa only [layout] using bracedRestProfil_ersteZeile oracle oracleBound
          (pc + layout.1.length) layout.2 body computed estimate
      have bodyLen : bodyRows.length = bodyCode.length := by
        simpa only [bodyCode] using bracedRestProfil_laenge oracle _ _ body computed
      have cleanPrefix : ∀ (i : Nat) (b : Befehl), ((expr 0 bound).code ++
          [.setzePasszahl 0 (cond + 1)] ++ (expr 0 condition).code)[i]? = some b →
          kostenTaktart b ≠ .schleifenTest := by
        apply keinTestAppend
        · apply keinTestAppend
          · exact keinTestAusKeinLoop (expr_keinLoop bound 0)
          · exact keinTestSingletonF (b := .setzePasszahl 0 (cond + 1)) rfl
              (by simp only [kostenTaktart]; decide)
        · exact keinTestAusKeinLoop (expr_keinLoop condition 0)
      have headSupply : LoopTestSupplyOrt pc headCode
          (layout.1.map (fun r => some ⟨name, r⟩))
          (bodyRows.map (fun r => some ⟨name, r⟩) ++ [some ⟨name, layout.2⟩] ++ suffix) := by
        dsimp only [headCode]
        simpa only [layout, KostenRestZeile.vor, List.range_zero, List.map_nil, List.nil_append,
          List.append_nil] using
          (loopTestSupplyOrtKopf (pc := pc) (init := init) (cond := cond)
          (bodyCost := bodyCost) (cleanup := 0) (passes := boundSchranke bound)
          (bodyLength := bodyCode.length) (tail := tail) (name := name)
          (vorCode := (expr 0 bound).code ++ [.setzePasszahl 0 (cond + 1)] ++
            (expr 0 condition).code)
          (testInst := whileInstruction condition (bracedBlock body) overflow)
          (bodyRows := bodyRows) (suffix := suffix) (by omega) (by simp only [List.length_append, List.length_singleton, init, cond])
          cleanPrefix (by simp only [whileInstruction, kostenTaktart])
          (by simp only [whileInstruction, kostenTestWeite, bodyCode]) bodyFirst
          (by simpa only [bodyCode] using bodyLen) suffixHead)
      have bodySupply : LoopTestSupplyOrt (pc + headCode.length) bodyCode
          (bodyRows.map (fun r => some ⟨name, r⟩))
          ([some ⟨name, layout.2⟩] ++ suffix) := by
        have inner := bracedRestProfil_supplyF oracle oracleBound name body
          (pc + layout.1.length) layout.2 (rows := bodyRows)
          (suffix := [some ⟨name, layout.2⟩] ++ suffix) computed (by simp only [List.getElem?_cons_zero])
        have hlen0 : layout.1.length = init + cond + 1 := by
          dsimp only [layout]
          exact schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
        have hlen : headCode.length = layout.1.length := by
          simp only [headCode, List.length_append, List.length_singleton, init, cond, hlen0]
        rw [hlen]
        simpa only [bodyCode, layout] using inner
      have postSupply : LoopTestSupplyOrt (pc + headCode.length + bodyCode.length)
          [.zurueckSprung jump] [some ⟨name, layout.2⟩] suffix :=
        LoopTestSupplyOrt.of_keinLoop rfl (keinLoopBackjump jump)
      let tailPlaces := bodyRows.map (fun r => some (KostenRestOrt.mk name r))
      let postPlaces := [some (KostenRestOrt.mk name layout.2)]
      have mid := LoopTestSupplyOrt.append (tailPlaces := postPlaces) bodySupply postSupply
      have total := LoopTestSupplyOrt.append
        (tailPlaces := tailPlaces ++ postPlaces) headSupply mid
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        headCode, bodyCode, layout, init, cond, jump, tailPlaces, postPlaces,
        List.append_assoc, List.map_append, List.map_cons, List.map_nil,
        Function.comp_apply] using total

  | .forRange nameVar ordinary lower upper _ overflow body => by
      rename_i loA loB hiA hiB hstat
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, estimate, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, computed, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let init := (expr 0 lower).code.length + (expr 1 upper).code.length + 1
      let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 (forSchranke lower upper)
      let jump := (bracedBlock body).code.length + 1
      let index := (rangeBinding nameVar loA hiB).type
      let forAnfangInst := Befehl.forAnfang 0 1 index ((bracedBlock body).code.length + 4)
        (BracedBlock.rangeUses nameVar body).1
        ((BracedBlock.rangeUses nameVar body).2 && overflow.isNone)
      let headCode := (expr 0 lower).code ++ (expr 1 upper).code ++ [forAnfangInst] ++
        [forInstruction (bracedBlock body) overflow]
      let bodyCode := (bracedBlock body).code
      have bodyFirst : bodyRows[0]? = some (layout.2.zahle bodyCost) := by
        simpa only [layout] using bracedRestProfil_ersteZeile oracle oracleBound
          (pc + layout.1.length) layout.2 body computed estimate
      have bodyLen : bodyRows.length = bodyCode.length := by
        simpa only [bodyCode] using bracedRestProfil_laenge oracle _ _ body computed
      have cleanPrefix : ∀ (i : Nat) (b : Befehl), ((expr 0 lower).code ++ (expr 1 upper).code ++
          [forAnfangInst])[i]? = some b → kostenTaktart b ≠ .schleifenTest := by
        apply keinTestAppend
        · apply keinTestAppend
          · exact keinTestAusKeinLoop (expr_keinLoop lower 0)
          · exact keinTestAusKeinLoop (expr_keinLoop upper 1)
        · exact keinTestSingletonF (b := forAnfangInst) rfl
            (by simp only [forAnfangInst, kostenTaktart]; decide)
      have headSupply := (loopTestSupplyOrtKopf (pc := pc) (init := init) (cond := 0)
          (bodyCost := bodyCost) (cleanup := 1) (passes := forSchranke lower upper)
          (bodyLength := bodyCode.length) (tail := tail) (name := name)
          (vorCode := (expr 0 lower).code ++ (expr 1 upper).code ++ [forAnfangInst])
          (testInst := forInstruction (bracedBlock body) overflow)
          (bodyRows := bodyRows) (suffix := suffix) (by omega)
          (by simp only [List.length_append, List.length_singleton, init])
          cleanPrefix (by simp only [forInstruction, kostenTaktart])
          (by simp only [forInstruction, kostenTestWeite, bodyCode]) bodyFirst
          (by simpa only [bodyCode] using bodyLen) suffixHead)
      let tailPlaces := bodyRows.map (fun r => some (KostenRestOrt.mk name r))
      let postPlaces : List (Option KostenRestOrt) :=
        [some (KostenRestOrt.mk name layout.2)] ++ [some (KostenRestOrt.mk name (tail.zahle 1))]
      have headSupply' : LoopTestSupplyOrt pc headCode
          (layout.1.map (fun r => some (KostenRestOrt.mk name r)))
          (tailPlaces ++ postPlaces ++ suffix) := by
        have vor1 : tail.vor 1 = [tail.zahle 1] := by
          simp only [KostenRestZeile.vor, List.range_succ, List.range_zero,
            List.nil_append, List.map_cons, List.map_nil, Nat.sub_zero]
        dsimp only [tailPlaces, postPlaces]
        simpa only [headCode, layout, vor1, Nat.add_zero, List.map_cons, List.map_nil,
          List.append_assoc] using headSupply
      have bodySupply : LoopTestSupplyOrt (pc + headCode.length) bodyCode
          tailPlaces (postPlaces ++ suffix) := by
        have inner := bracedRestProfil_supplyF oracle oracleBound name body
          (pc + layout.1.length) layout.2 (rows := bodyRows)
          (suffix := postPlaces ++ suffix) computed rfl
        have hlen0 : layout.1.length = init + 0 + 1 := by
          dsimp only [layout]
          exact schleifenRestZeilen_kopf_laenge _ _ _ _ _ _ _
        have hlen : headCode.length = layout.1.length := by
          simp only [headCode, List.length_append, List.length_singleton, init, hlen0]
        rw [hlen]
        simpa only [bodyCode, layout, tailPlaces] using inner
      have postSupply : LoopTestSupplyOrt (pc + headCode.length + bodyCode.length)
          [.forNaechster jump index, .blockEnde 1] postPlaces suffix := by
        apply LoopTestSupplyOrt.of_keinLoop
        · rfl
        · exact KeinLoopbefehl.append
            (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart]; decide)
              (by simp only [kostenTaktart]; decide)) (keinLoopBlockEnde 1)
      have mid := LoopTestSupplyOrt.append (tailPlaces := postPlaces) bodySupply postSupply
      have total := LoopTestSupplyOrt.append
        (tailPlaces := tailPlaces ++ postPlaces) headSupply' mid
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        headCode, bodyCode, forAnfangInst, layout, init, jump, index, tailPlaces, postPlaces,
        List.append_assoc, List.cons_append, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, Function.comp_apply, Nat.add_assoc] using total

  | .ite condition yes no => by
      simp only [stmtRestProfil] at profile
      obtain ⟨noCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesCost, _, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let headCode := (expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)]
      let midCode : List Befehl := [.springe ((bracedBlock no).code.length + 1)]
      let yesPlaces := yesRows.map (fun r => some (KostenRestOrt.mk name r))
      let midPlaces := [some (KostenRestOrt.mk name (tail.zahle 1))]
      let noPlaces := noRows.map (fun r => some (KostenRestOrt.mk name r))
      have headSupply : LoopTestSupplyOrt pc headCode
        (((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1)).map
          (fun r => some (KostenRestOrt.mk name r)))
        (yesPlaces ++ (midPlaces ++ (noPlaces ++ suffix))) := by
        apply LoopTestSupplyOrt.of_keinLoop
        · simp only [List.length_map, KostenRestZeile.vor_laenge, headCode,
            List.length_append, List.length_singleton]
        · exact KeinLoopbefehl.append (expr_keinLoop condition 0) (keinLoopSpringeWenn 0 false _)
      have yesProfile' : bracedRestProfil oracle (pc + headCode.length) (tail.zahle 1) yes =
          some yesRows := by
        simpa only [headCode, List.length_append, List.length_singleton] using yesProfile
      have yesSupply : LoopTestSupplyOrt (pc + headCode.length) (bracedBlock yes).code
          yesPlaces (midPlaces ++ (noPlaces ++ suffix)) := by
        have inner := bracedRestProfil_supplyF oracle oracleBound name yes
          (pc + headCode.length) (tail.zahle 1) (rows := yesRows)
          (suffix := midPlaces ++ (noPlaces ++ suffix)) yesProfile' rfl
        exact inner
      have midSupply : LoopTestSupplyOrt (pc + headCode.length + yesRows.length) midCode
          midPlaces (noPlaces ++ suffix) :=
        LoopTestSupplyOrt.of_keinLoop rfl (keinLoopSprung _)
      have noSupply : LoopTestSupplyOrt (pc + headCode.length + yesRows.length + 1) (bracedBlock no).code
          noPlaces suffix := by
        have noProfile' : bracedRestProfil oracle (pc + headCode.length + yesRows.length + 1)
            tail no = some noRows := by
          simpa only [headCode, List.length_append, List.length_singleton] using noProfile
        have inner := bracedRestProfil_supplyF oracle oracleBound name no
          (pc + headCode.length + yesRows.length + 1) tail (rows := noRows)
          (suffix := suffix) noProfile' suffixHead
        exact inner
      have m1 := LoopTestSupplyOrt.append (tailPlaces := yesPlaces) headSupply yesSupply
      have yesLen : (bracedBlock yes).code.length = yesRows.length := by
        exact (bracedRestProfil_laenge oracle (pc + headCode.length) (tail.zahle 1) yes yesProfile').symm
      rw [← yesLen] at midSupply
      have midSupply' : LoopTestSupplyOrt
          (pc + (headCode ++ (bracedBlock yes).code).length) midCode midPlaces
          (noPlaces ++ suffix) := by
        simpa only [List.length_append, Nat.add_assoc] using midSupply
      have m2 := LoopTestSupplyOrt.append (tailPlaces := midPlaces) m1 midSupply' 
      rw [← yesLen] at noSupply
      have noSupply' : LoopTestSupplyOrt
          (pc + (headCode ++ (bracedBlock yes).code ++ midCode).length) (bracedBlock no).code
          noPlaces suffix := by
        simpa only [List.length_append, Nat.add_assoc, midCode, List.length_singleton] using noSupply
      have total := LoopTestSupplyOrt.append (tailPlaces := noPlaces) m2 noSupply' 
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        headCode, midCode, yesPlaces, midPlaces, noPlaces, List.append_assoc,
        List.map_append, List.map_cons, List.map_nil, Function.comp_apply] using total

  | .variantMatch value arms => by
      rename_i nameVar labels payloads
      simp only [stmtRestProfil] at profile
      obtain ⟨armsCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let headCode := (expr 0 value).code ++
        [.waehleVariante 0 nameVar labels payloads (variantArms arms).branches]
      have headSupply : LoopTestSupplyOrt pc headCode
        (((tail.zahle armsCost).vor ((expr 0 value).code.length + 1)).map
          (fun r => some (KostenRestOrt.mk name r)))
        (armRows.map (fun r => some ⟨name, r⟩) ++ suffix) := by
        apply LoopTestSupplyOrt.of_keinLoop
        · simp only [List.length_map, KostenRestZeile.vor_laenge, headCode,
            List.length_append, List.length_singleton]
        · exact KeinLoopbefehl.append (expr_keinLoop value 0)
            (keinLoop_singletonF _ _ rfl (by simp only [kostenTaktart]; decide)
              (by simp only [kostenTaktart]; decide))
      have armSupply : LoopTestSupplyOrt (pc + headCode.length) (variantArms arms).body.code
          (armRows.map (fun r => some ⟨name, r⟩)) suffix := by
        have armProfile' : armsRestProfil oracle (pc + headCode.length) tail arms =
            some armRows := by
          simpa only [headCode, List.length_append, List.length_singleton] using armProfile
        have inner := armsRestProfil_supplyF oracle oracleBound name arms
          (pc + headCode.length) tail (rows := armRows) (suffix := suffix) armProfile' suffixHead
        exact inner
      have total := LoopTestSupplyOrt.append headSupply armSupply
      simpa only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        headCode, List.append_assoc, List.map_append, Function.comp_apply] using total

  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable .. |
    .directCall .. | .bindDirect .. | .tupleBind .. | .assignField .. |
    .letMutableValue .. | .letOption .. | .retOption .. | .letRegion .. |
    .access .. | .emit .. | .release .. | .narrowElse .. => by
      simp only [stmtRestProfil] at profile
      obtain ⟨cost, _, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      apply LoopTestSupplyOrt.of_keinLoop
      · simp only [KostenRestZeile.vor_laenge, List.length_map]
      · exact keinLoop_leafF _ (by simp only [IstBlattStmt])

  | .forever label body => by
      simp only [stmtRestProfil, schaetzeStmt] at profile
      cases profile

theorem blockRestProfil_supplyF (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (name : Option Identifier)
    (tree : Block result before after) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil} {suffix : List (Option KostenRestOrt)}
    (profile : blockRestProfil oracle pc tail tree = some rows)
    (suffixHead : suffix[0]? = some (some ⟨name, tail⟩)) :
    LoopTestSupplyOrt pc (block tree).code (rows.map (fun r => some ⟨name, r⟩)) suffix :=
  match tree with
  | .done => by
      cases profile
      exact LoopTestSupplyOrt.of_keinLoop rfl KeinLoopbefehl.nil
  | .step first rest => by
      simp only [blockRestProfil] at profile
      obtain ⟨cost, restEstimate, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have tailFirst : (right ++ [tail])[0]? = some (tail.zahle cost) :=
        blockFirstF oracleBound (pc + left.length) tail rest rightProfile restEstimate
      have leftSuffixHead : (right.map (fun r => some ⟨name, r⟩) ++ suffix)[0]? =
          some (some ⟨name, tail.zahle cost⟩) := by
        by_cases empty : right = []
        · subst right
          simp only [List.nil_append, List.getElem?_cons_zero] at tailFirst
          have hEq : tail = tail.zahle cost := Option.some.inj tailFirst
          have festEq : tail.fest = cost + tail.fest := by
            simpa only [KostenRestZeile.zahle] using congrArg KostenRestZeile.fest hEq
          have cost0 : cost = 0 := by omega
          subst cost
          simpa only [List.map_nil, List.nil_append, KostenRestZeile.zahle,
            Nat.zero_add] using suffixHead
        · have rightHead : right[0]? = some (tail.zahle cost) := by
            rw [← tailFirst]
            rw [List.getElem?_append_left (by cases right with | nil => contradiction | cons _ _ => simp only [List.length_cons]; omega)]
          rw [List.getElem?_append_left]
          · rw [List.getElem?_map, rightHead, Option.map_some]
          · simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp rightHead).1
      have leftSupply := stmtRestProfil_supplyF oracle oracleBound name first pc (tail.zahle cost)
        (rows := left) (suffix := right.map (fun r => some ⟨name, r⟩) ++ suffix)
        leftProfile leftSuffixHead
      have rightSupply := blockRestProfil_supplyF oracle oracleBound name rest (pc + left.length) tail
        (rows := right) (suffix := suffix) rightProfile suffixHead
      have leftLen : (stmt first).code.length = left.length := by
        exact (stmtRestProfil_laenge oracle pc (tail.zahle cost) first leftProfile).symm
      rw [← leftLen] at rightSupply
      have total := LoopTestSupplyOrt.append leftSupply rightSupply
      simpa only [block, Fragment.anhaengen, List.append_assoc, List.map_append,
        Function.comp_apply] using total

theorem bracedRestProfil_supplyF (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (name : Option Identifier)
    (tree : BracedBlock result before) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil} {suffix : List (Option KostenRestOrt)}
    (profile : bracedRestProfil oracle pc tail tree = some rows)
    (suffixHead : suffix[0]? = some (some ⟨name, tail⟩)) :
    LoopTestSupplyOrt pc (bracedBlock tree).code (rows.map (fun r => some ⟨name, r⟩)) suffix :=
  match tree with
  | .braces body => by
      rename_i after
      simp only [bracedRestProfil] at profile
      obtain ⟨inner, innerProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have innerSupply := blockRestProfil_supplyF oracle oracleBound name body pc (tail.zahle 1)
        (rows := inner) (suffix := [some ⟨name, tail.zahle 1⟩] ++ suffix) innerProfile (by simp only [List.getElem?_cons_zero])
      have innerLen : (block body).code.length = inner.length := by
        exact (blockRestProfil_laenge oracle pc (tail.zahle 1) body innerProfile).symm
      have endSupply : LoopTestSupplyOrt (pc + inner.length)
          [.blockEnde (after.length - before.length)] [some ⟨name, tail.zahle 1⟩] suffix :=
        LoopTestSupplyOrt.of_keinLoop rfl (keinLoopBlockEnde _)
      rw [← innerLen] at endSupply
      have total := LoopTestSupplyOrt.append innerSupply endSupply
      simpa only [bracedBlock, Fragment.anhaengen, Fragment.mitScope_code,
        Fragment.einzel, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
        Function.comp_apply] using total

theorem armsRestProfil_supplyF (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (name : Option Identifier)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil} {suffix : List (Option KostenRestOrt)}
    (profile : armsRestProfil oracle pc tail tree = some rows)
    (suffixHead : suffix[0]? = some (some ⟨name, tail⟩)) :
    LoopTestSupplyOrt pc (variantArms tree).body.code (rows.map (fun r => some ⟨name, r⟩)) suffix :=
  match tree with
  | .done => by
      cases profile
      exact LoopTestSupplyOrt.of_keinLoop rfl KeinLoopbefehl.nil
  | .nullary label caseName body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let leftPlaces := left.map (fun r => some (KostenRestOrt.mk name r))
      let midPlaces : List (Option KostenRestOrt) := [some (KostenRestOrt.mk name (tail.zahle 1))]
      let rightPlaces := right.map (fun r => some (KostenRestOrt.mk name r))
      have leftSupply := bracedRestProfil_supplyF oracle oracleBound name body pc (tail.zahle 1)
        (rows := left) (suffix := midPlaces ++ (rightPlaces ++ suffix))
        leftProfile rfl
      have leftLen : (bracedBlock body).code.length = left.length := by
        exact (bracedRestProfil_laenge oracle pc (tail.zahle 1) body leftProfile).symm
      have midSupply : LoopTestSupplyOrt (pc + left.length)
          [.springe ((variantArms rest).body.code.length + 1)] midPlaces
          (rightPlaces ++ suffix) :=
        LoopTestSupplyOrt.of_keinLoop rfl (keinLoopSprung _)
      rw [← leftLen] at midSupply
      have rightSupply := armsRestProfil_supplyF oracle oracleBound name rest
        (pc + left.length + 1) tail (rows := right) (suffix := suffix) rightProfile suffixHead
      rw [← leftLen] at rightSupply
      have rightSupply' : LoopTestSupplyOrt
          (pc + ((bracedBlock body).code ++
            [Befehl.springe ((variantArms rest).body.code.length + 1)]).length)
          (variantArms rest).body.code rightPlaces suffix := by
        simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using rightSupply
      have m1 := LoopTestSupplyOrt.append (tailPlaces := midPlaces) leftSupply midSupply
      have total := LoopTestSupplyOrt.append (tailPlaces := rightPlaces) m1 rightSupply' 
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        leftPlaces, midPlaces, rightPlaces, List.append_assoc,
        List.map_append, List.map_cons, List.map_nil, Function.comp_apply] using total
  | .payload label binder ordinary body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let leftPlaces := left.map (fun r => some (KostenRestOrt.mk name r))
      let mid1Places : List (Option KostenRestOrt) := [some (KostenRestOrt.mk name (tail.zahle 2))]
      let mid2Places : List (Option KostenRestOrt) := [some (KostenRestOrt.mk name (tail.zahle 1))]
      let rightPlaces := right.map (fun r => some (KostenRestOrt.mk name r))
      have leftSupply := bracedRestProfil_supplyF oracle oracleBound name body pc (tail.zahle 2)
        (rows := left) (suffix := mid1Places ++ (mid2Places ++ (rightPlaces ++ suffix)))
        leftProfile rfl
      have leftLen : (bracedBlock body).code.length = left.length := by
        exact (bracedRestProfil_laenge oracle pc (tail.zahle 2) body leftProfile).symm
      have mid1 : LoopTestSupplyOrt (pc + left.length) [.blockEnde 1]
          mid1Places (mid2Places ++ (rightPlaces ++ suffix)) :=
        LoopTestSupplyOrt.of_keinLoop rfl (keinLoopBlockEnde 1)
      have mid2 : LoopTestSupplyOrt (pc + left.length + 1)
          [.springe ((variantArms rest).body.code.length + 1)] mid2Places
          (rightPlaces ++ suffix) :=
        LoopTestSupplyOrt.of_keinLoop rfl (keinLoopSprung _)
      rw [← leftLen] at mid1
      rw [← leftLen] at mid2
      have rightSupply := armsRestProfil_supplyF oracle oracleBound name rest
        (pc + left.length + 2) tail (rows := right) (suffix := suffix) rightProfile suffixHead
      rw [← leftLen] at rightSupply
      have rightSupply' : LoopTestSupplyOrt
          (pc + (((bracedBlock body).code ++ [Befehl.blockEnde 1]) ++
            [Befehl.springe ((variantArms rest).body.code.length + 1)]).length)
          (variantArms rest).body.code rightPlaces suffix := by
        simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using rightSupply
      have mid2' : LoopTestSupplyOrt
          (pc + ((bracedBlock body).code ++ [Befehl.blockEnde 1]).length)
          [Befehl.springe ((variantArms rest).body.code.length + 1)] mid2Places
          (rightPlaces ++ suffix) := by
        simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using mid2
      have m1 := LoopTestSupplyOrt.append (tailPlaces := mid1Places) leftSupply mid1
      have m2 := LoopTestSupplyOrt.append (tailPlaces := mid2Places) m1 mid2' 
      have total := LoopTestSupplyOrt.append (tailPlaces := rightPlaces) m2 rightSupply' 
      simpa only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
        Fragment.mitScope_code, leftPlaces, mid1Places, mid2Places, rightPlaces,
        List.append_assoc, List.cons_append, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, Function.comp_apply] using total
  | .wildcard body _ _ => bracedRestProfil_supplyF oracle oracleBound name body pc tail profile suffixHead
termination_by structural tree
end

end Gabbro.Core.Beobachtung
