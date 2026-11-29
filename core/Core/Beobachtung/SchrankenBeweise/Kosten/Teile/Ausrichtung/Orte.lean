module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Laenge

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- Lifting a body band to the unit records which frame can use its rows.
    A body that is disabled at call depth zero still occupies its code slots. -/
inductive RestEinheitBand : Nat → List Befehl → List (Option KostenRestOrt) → Prop where
  | leer (pc : Nat) : RestEinheitBand pc [] []
  | belegt {pc : Nat} {code : List Befehl} {rows : KostenRestProfil}
      (owner : Option Identifier) (band : RestProfilBand pc code rows) :
      RestEinheitBand pc code (rows.map (fun row => some ⟨owner, row⟩))
  | gesperrt (pc : Nat) (code : List Befehl) :
      RestEinheitBand pc code (List.replicate code.length none)
  | folge {pc : Nat} {left right : List Befehl} {lrows rrows : List (Option KostenRestOrt)} :
      RestEinheitBand pc left lrows → RestEinheitBand (pc + left.length) right rrows →
      RestEinheitBand pc (left ++ right) (lrows ++ rrows)

theorem RestEinheitBand.laenge {pc : Nat} {code : List Befehl}
    {rows : List (Option KostenRestOrt)} (band : RestEinheitBand pc code rows) :
    rows.length = code.length := by
  induction band with
  | leer => rfl
  | belegt _ proof => rw [List.length_map, proof.laenge]
  | gesperrt => rw [List.length_replicate]
  | folge _ _ left right => simp only [List.length_append, left, right]

/-- The exact slot at the requested instruction, including its frame owner
    and the reservation that supplies it when the slot is occupied. -/
inductive RestEinheitZeilenform (pc : Nat) (b : Befehl) : Option KostenRestOrt → Prop where
  | belegt (owner : Option Identifier) {row : KostenRestZeile}
      (shape : RestProfilZeilenform pc b row) : RestEinheitZeilenform pc b (some ⟨owner, row⟩)
  | gesperrt : RestEinheitZeilenform pc b none

theorem RestEinheitBand.amOrt {start : Nat} {code : List Befehl} {rows : List (Option KostenRestOrt)}
    (band : RestEinheitBand start code rows) {i : Nat} {b : Befehl}
    (codeAt : code[i]? = some b) :
    ∃ slot, rows[i]? = some slot ∧ RestEinheitZeilenform (start + i) b slot := by
  induction band generalizing i with
  | leer => cases codeAt
  | belegt owner band =>
    obtain ⟨row, hrow, form⟩ := band.amOrt codeAt
    exact ⟨_, by rw [List.getElem?_map, hrow, Option.map_some], .belegt owner form⟩
  | gesperrt pc code =>
    have within : i < code.length := by
      by_cases h : i < code.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at codeAt
        cases codeAt
    exact ⟨none, by simp only [List.getElem?_replicate, if_pos within], .gesperrt⟩
  | @folge pc left right lrows rrows lband rband leftIH rightIH =>
    by_cases isLeft : i < left.length
    · rw [List.getElem?_append_left isLeft] at codeAt
      obtain ⟨row, atRow, form⟩ := leftIH codeAt
      rw [List.getElem?_append_left (by rwa [lband.laenge])]
      exact ⟨row, atRow, form⟩
    · have isRight := Nat.le_of_not_gt isLeft
      rw [List.getElem?_append_right isRight] at codeAt
      obtain ⟨row, atRow, form⟩ := rightIH codeAt
      rw [List.getElem?_append_right (by rwa [lband.laenge]), lband.laenge]
      have pcEq : pc + left.length + (i - left.length) = pc + i := by omega
      exact ⟨row, atRow, pcEq ▸ form⟩

private theorem declRestProfil_band (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after) (rows : List (Option KostenRestOrt))
    (profile : declRestProfil inner pc continuation tree = some rows) :
    RestEinheitBand pc (decl tree).code rows := by
  cases tree <;> simp only [declRestProfil] at profile
  case function name ordinary params result valid measure body distinct returns effects =>
    obtain ⟨funRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    have header : RestEinheitBand pc [_] [some ⟨none, continuation.zahle 1⟩] :=
      .belegt none (.einzel _ _ (continuation.zahle 1))
    change RestEinheitBand pc ([_] ++ (functionCode result measure body).code)
      ([some ⟨none, continuation.zahle 1⟩] ++ funRows.map (Option.map (KostenRestOrt.mk (some name))))
    apply RestEinheitBand.folge header
    cases inner with
    | none =>
      simp only [funktionRestProfil] at hfun
      cases hfun
      simp only [List.map_append, List.map_map, List.map_replicate, functionCode,
        Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      have prolog := RestEinheitBand.belegt (some name)
        (RestProfilBand.vor (pc + 1) (measurePrologue measure).code ⟨0, []⟩)
      rw [List.append_assoc]
      apply RestEinheitBand.folge prolog
      simpa only [List.length_append, List.length_singleton] using
        RestEinheitBand.gesperrt (pc + 1 + (measurePrologue measure).code.length)
          ((bracedBlock body).code ++ [.rueckVoid])
    | some table =>
      simp only [funktionRestProfil] at hfun
      obtain ⟨cost, _, hfun⟩ := Option.bind_eq_some_iff.mp hfun
      obtain ⟨bodyRows, hbody, same⟩ := Option.bind_eq_some_iff.mp hfun
      cases same
      have bodyBand := bracedRestProfil_band _ body _ _ bodyRows hbody
      let returnRow : KostenRestZeile := ⟨1, []⟩
      simp only [List.map_map, functionCode, Fragment.mitScope_code, Fragment.anhaengen,
        Fragment.einzel]
      apply RestEinheitBand.belegt (some name)
      apply RestProfilBand.folge
      · exact .folge (.vor _ _ (returnRow.zahle cost)) bodyBand
      · exact .einzel _ _ returnRow
  all_goals
    cases profile
    exact .belegt none (.vor _ _ continuation)

theorem unitBodyRestProfil_band (inner : Option KostenTabelle) (pc dispatch : Nat)
    (tree : UnitBody before after) (rows : List (Option KostenRestOrt))
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    RestEinheitBand pc (unitBody tree).code rows :=
  match tree with
  | .done => by
    cases profile
    exact .leer pc
  | .step first rest => by
    simp only [unitBodyRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have leftBand := declRestProfil_band inner pc _ first left hleft
    have rightBand := unitBodyRestProfil_band inner _ dispatch rest right hright
    rw [leftBand.laenge] at rightBand
    exact .folge leftBand rightBand
termination_by structural tree

theorem unitRestProfil_band {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    RestEinheitBand 0 (programm u).code rows := by
  unfold unitRestProfil at profile
  obtain ⟨table, _, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨main, _, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨inner, _, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨declRows, hdecls, same⟩ := Option.bind_eq_some_iff.mp profile
  cases same
  have declBand := unitBodyRestProfil_band inner 0 _ u.2 _ hdecls
  simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    ← List.append_assoc declRows [_] [_]]
  apply RestEinheitBand.folge
  · exact .folge declBand (.belegt none (.einzel _ _ ⟨1 + main + 1, []⟩))
  · exact .belegt none (.einzel _ _ ⟨1, []⟩)

/-- Each emitted instruction occupies exactly one slot in the unit profile. -/
theorem unitRestProfil_laenge {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    rows.length = (programm u).code.length :=
  (unitRestProfil_band profile).laenge

/-- The unit's selected instruction and residual slot are aligned at the same
    absolute program counter, with the reservation visible at that slot. -/
theorem unitRestProfil_zeilenform {u : Ast.Unit} {depth pc : Nat} {rows : List (Option KostenRestOrt)}
    {b : Befehl} (profile : unitRestProfil u depth = some rows)
    (code : (programm u).code[pc]? = some b) :
    ∃ slot, rows[pc]? = some slot ∧ RestEinheitZeilenform pc b slot := by
  simpa only [Nat.zero_add] using (unitRestProfil_band profile).amOrt code

/-- The machine's budget lookup evaluates an aligned row with the counters of
    its owning frame. -/
theorem kostenRestAmOrt_ausZeile {u : Ast.Unit} {depth pc : Nat}
    {rows : List (Option KostenRestOrt)} {place : KostenRestOrt} {name : Option Identifier}
    (profile : unitRestProfil u depth = some rows) (row : rows[pc]? = some (some place))
    (owner : place.name = name) (counts : Nat → Option Nat) :
    kostenRestAmOrt u depth pc name counts = some (place.zeile.wert counts) := by
  subst name
  simp only [kostenRestAmOrt, profile, row, Option.bind_eq_bind, Option.bind_some,
    Option.join, if_pos rfl]

/-- The ordinary entry begins at zero. Other contexts select their actual
    fragment entry, with the same fallback as the machine's boot frame. -/
@[expose] def kostenEintrittsPc (u : Ast.Unit) (c : Kontext) : Nat :=
  if c = eintritt then 0 else ((programm u).eintritte c).getD 0

theorem unitRestProfil_eintrittsform {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    {b : Befehl} (c : Kontext) (profile : unitRestProfil u depth = some rows)
    (code : (programm u).code[kostenEintrittsPc u c]? = some b) :
    ∃ slot, rows[kostenEintrittsPc u c]? = some slot ∧
      RestEinheitZeilenform (kostenEintrittsPc u c) b slot :=
  unitRestProfil_zeilenform profile code

end Gabbro.Core.Beobachtung
