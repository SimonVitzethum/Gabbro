module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenBau
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem keinBack_prolog (measure : Option (Measure scope)) :
    KeinBackbefehl (measurePrologue measure).code := by
  cases measure with
  | none => simpa only [measurePrologue, Fragment.leer] using (KeinBackbefehl.nil : KeinBackbefehl [])
  | some m =>
      simpa only [measurePrologue, Fragment.anhaengen, Fragment.einzel] using
        KeinBackbefehl.append (expr_keinBack 0 m.expression)
          (keinBack_einzel_von (.pruefeMass 0) (fun d h => by
            rcases h with h | ⟨_, h⟩ <;> cases h))

def istFunktionDecl (tree : Decl before after) : Bool :=
  match tree with
  | .function .. => true
  | _ => false

private theorem keinBack_decl_leaf (tree : Decl before after) (notFun : istFunktionDecl tree = false) :
    KeinBackbefehl (decl tree).code := by
  match tree with
  | .function .. => cases notFun
  | .constant name ordinary written valid value static fits =>
      simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      exact KeinBackbefehl.append (expr_keinBack 0 value) (keinBack_einzel_von _ (fun d h => by
        rcases h with h | ⟨_, h⟩ <;> cases h))
  | .record exported name fields valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      apply KeinBackbefehl.einzel
      intro d h
      rcases h with h | ⟨_, h⟩ <;> cases h
  | .tagged exported name first tail valid distinct =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      apply KeinBackbefehl.einzel
      intro d h
      rcases h with h | ⟨_, h⟩ <;> cases h
  | .table item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      apply KeinBackbefehl.einzel
      intro d h
      rcases h with h | ⟨_, h⟩ <;> cases h
  | .effectGroup item =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      apply KeinBackbefehl.einzel
      intro d h
      rcases h with h | ⟨_, h⟩ <;> cases h
  | .environment name abi row secret =>
      simp only [decl, Fragment.mitScope_code, Fragment.einzel]
      apply KeinBackbefehl.einzel
      intro d h
      rcases h with h | ⟨_, h⟩ <;> cases h
  | .asyncFunction args =>
      simpa only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        asyncFunctionFragment] using KeinBackbefehl.nil

theorem funktionRestProfil_supplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) {result : Option (Ty .value)}
    (body : BracedBlock result scope) (owner : Option Identifier)
    {rows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil inner pc measure body = some rows) :
    BackPairSupplyOrt ((measurePrologue measure).code ++ (bracedBlock body).code ++ [.rueckVoid])
      (rows.map (Option.map (KostenRestOrt.mk owner))) := by
  let prolog := (measurePrologue measure).code.length
  let bodyCode := (bracedBlock body).code
  let returnRow : KostenRestZeile := ⟨1, []⟩
  cases inner with
  | none =>
      cases profile
      have prologSupply : BackPairSupply (measurePrologue measure).code
          ((⟨0, []⟩ : KostenRestZeile).vor prolog) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, prolog]) (keinBack_prolog measure)
      have disabled : BackPairSupplyOpt (bodyCode ++ [.rueckVoid])
          (List.replicate (bodyCode.length + 1) none) := by
        change BackPairSupplyOpt (bodyCode ++ [.rueckVoid])
          (List.replicate (bodyCode ++ [.rueckVoid]).length none)
        apply BackPairSupplyOpt.gesperrt
        exact (braced_rueckkanten body).append (.single rfl)
      have total := BackPairSupplyOpt.mapOwner owner
        (BackPairSupplyOpt.append (BackPairSupply.toOpt prologSupply) disabled)
      simpa only [funktionRestProfil, prolog, bodyCode, List.map_append, List.map_map,
        List.map_replicate, List.append_assoc] using total
  | some table =>
      simp only [funktionRestProfil] at profile
      obtain ⟨bodyCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨bodyRows, bodyProfile⟩ := Option.bind_eq_some_iff.mp profile
      let oracle := fun callee cost => (table.lookup callee).map (cost + ·)
      have prologSupply : BackPairSupply (measurePrologue measure).code
          ((returnRow.zahle bodyCost).vor prolog) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge, prolog]) (keinBack_prolog measure)
      have bodySupply : BackPairSupply bodyCode bodyRows :=
        bracedRestProfil_supply oracle body (pc + prolog) returnRow (rows := bodyRows) bodyProfile
      have endSupply : BackPairSupply [.rueckVoid] [returnRow] :=
        BackPairSupply.of_keinBack rfl (keinBack_einzel_von .rueckVoid (fun d h => by
          rcases h with h | ⟨_, h⟩ <;> cases h))
      have total := BackPairSupplyOpt.mapOwner owner
        (BackPairSupply.toOpt (BackPairSupply.append
          (BackPairSupply.append prologSupply bodySupply) endSupply))
      simpa only [prolog, bodyCode, returnRow, List.map_append, List.map_map,
        List.append_assoc] using total

theorem declRestProfil_supplyOrt (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after)
    {rows : List (Option KostenRestOrt)}
    (profile : declRestProfil inner pc continuation tree = some rows) :
    BackPairSupplyOrt (decl tree).code rows := by
  match tree with
  | .function name ordinary params result valid measure body distinct returns effects =>
      simp only [declRestProfil] at profile
      obtain ⟨funRows, funProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let instruction := functionInstruction before name params result measure.isSome
        (functionCode result measure body) (declaredEffects effects)
      have header : BackPairSupplyOrt [instruction] [some ⟨none, continuation.zahle 1⟩] :=
        BackPairSupply.mapOwner none (BackPairSupply.of_keinBack rfl
          (keinBack_einzel_von instruction (fun d h => by
            rcases h with h | ⟨_, h⟩ <;> cases h)))
      have body := funktionRestProfil_supplyOrt inner (pc + 1) measure body (some name)
        (rows := funRows) funProfile
      have total := BackPairSupplyOrt.append header body
      simpa only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
        functionCode, instruction, List.map_map] using total
  | .constant name ordinary written valid value static fits =>
      cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain
  | .record exported name fields valid distinct => cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain
  | .tagged exported name first tail valid distinct => cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain
  | .table item => cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain
  | .effectGroup item => cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain
  | .environment name abi row secret => cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain
  | .asyncFunction args => cases profile
      have plain : BackPairSupply (decl _).code (continuation.vor (decl _).code.length) :=
        BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge])
          (keinBack_decl_leaf _ (by simp only [istFunktionDecl]))
      simpa only [List.map_map] using BackPairSupply.mapOwner none plain

theorem unitBodyRestProfil_supplyOrt (inner : Option KostenTabelle) (pc dispatch : Nat)
    (tree : UnitBody before after) {rows : List (Option KostenRestOrt)}
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    BackPairSupplyOrt (unitBody tree).code rows := by
  match tree with
  | .done =>
      cases profile
      exact BackPairSupplyOrt.gesperrt [] RueckkantenImCode.nil
  | .step first rest =>
      simp only [unitBodyRestProfil] at profile
      obtain ⟨left, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨right, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have leftSupply := declRestProfil_supplyOrt inner pc continuation first (rows := left) leftProfile
      have rightSupply := unitBodyRestProfil_supplyOrt inner (pc + left.length) dispatch rest
        (rows := right) rightProfile
      have total := BackPairSupplyOrt.append leftSupply rightSupply
      simpa only [unitBody, Fragment.anhaengen, List.append_assoc] using total
termination_by structural tree
end

theorem unitRestProfil_supplyOrt {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)} (profile : unitRestProfil u depth = some rows) :
    BackPairSupplyOrt (programm u).code rows := by
  obtain ⟨table, main, inner, declRows, _, _, _, hdecls, same⟩ := unitRestProfil_zerlegung profile
  subst rows
  have declSupply : BackPairSupplyOrt (unitBody u.2).code declRows := by
    exact unitBodyRestProfil_supplyOrt inner 0 (1 + main + 1) u.2 (rows := declRows) hdecls
  let start : KostenRestZeile := ⟨1 + main + 1, []⟩
  let stop : KostenRestZeile := ⟨1, []⟩
  have startSupply : BackPairSupplyOrt [.starte mainName] [some ⟨none, start⟩] :=
    BackPairSupply.mapOwner none (BackPairSupply.of_keinBack rfl
      (keinBack_einzel_von (.starte mainName) (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h)))
  have stopSupply : BackPairSupplyOrt [.ende] [some ⟨none, stop⟩] :=
    BackPairSupply.mapOwner none (BackPairSupply.of_keinBack rfl
      (keinBack_einzel_von .ende (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h)))
  have total := BackPairSupplyOrt.append (BackPairSupplyOrt.append declSupply startSupply) stopSupply
  simpa only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    List.append_assoc, start, stop] using total

theorem unitRestProfil_rueckkante {u : Ast.Unit} {depth pc d : Nat} {b : Befehl}
    {rows : List (Option KostenRestOrt)} {name : Option Identifier}
    {counts : Nat → Option Nat} {current : Nat}
    (profile : unitRestProfil u depth = some rows)
    (code : (programm u).code[pc]? = some b) (back : Rueckkantenbefehl d b)
    (moving : Beweglich b)
    (here : kostenRestAmOrt u depth pc name counts = some current) :
    ∃ owner next, rows[pc]? = some (some ⟨owner, next.zahle 1⟩) ∧ d ≤ pc ∧
      rows[pc - d]? = some (some ⟨owner, next⟩) := by
  unfold kostenRestAmOrt at here
  rw [profile] at here
  simp only [Option.bind_eq_bind, Option.bind_some] at here
  cases slot : rows[pc]? with
  | none => simp only [slot, Option.bind_eq_bind, Option.bind_none] at here; cases here
  | some place =>
      simp only [slot, Option.bind_eq_bind, Option.bind_some, Option.join] at here
      cases place with
      | none => cases here
      | some place =>
          simp only [Option.bind_some] at here
          split at here
          · rename_i agrees
            obtain ⟨edge, target, edgeHere, bound, targetHere, pair⟩ :=
              (unitRestProfil_supplyOrt profile).2 pc d b code back moving
            rw [slot] at edgeHere
            have edgeEq : edge = some place := Option.some.inj edgeHere.symm
            subst edge
            rcases pair with ⟨next, edgeRow, targetRow⟩ | ⟨edgeNone, _⟩
            · exact ⟨next, next, edgeRow, bound, targetRow⟩
            · cases edgeNone
          · cases here

end Gabbro.Core.Beobachtung
