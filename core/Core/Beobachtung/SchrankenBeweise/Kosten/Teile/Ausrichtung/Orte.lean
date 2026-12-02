module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Profil

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- Lifting a body band to the unit records which frame can use its rows.
    A body that is disabled at call depth zero still occupies its code slots. -/
inductive RestEinheitBand (depth : Nat) : Nat → List Befehl → List (Option KostenRestOrt) → Prop where
  | leer (pc : Nat) : RestEinheitBand depth pc [] []
  | belegt {pc : Nat} {code : List Befehl} {rows : KostenRestProfil}
      (owner : Option Identifier) (band : RestProfilBand pc code rows) :
      RestEinheitBand depth pc code (rows.map (fun row => some ⟨owner, row⟩))
  | gesperrt (pc : Nat) (code : List Befehl) (zero : depth = 0) :
      RestEinheitBand depth pc code (List.replicate code.length none)
  | folge {pc : Nat} {left right : List Befehl} {lrows rrows : List (Option KostenRestOrt)} :
      RestEinheitBand depth pc left lrows → RestEinheitBand depth (pc + left.length) right rrows →
      RestEinheitBand depth pc (left ++ right) (lrows ++ rrows)

theorem RestEinheitBand.laenge {depth pc : Nat} {code : List Befehl}
    {rows : List (Option KostenRestOrt)} (band : RestEinheitBand depth pc code rows) :
    rows.length = code.length := by
  induction band with
  | leer => rfl
  | belegt _ proof => rw [List.length_map, proof.laenge]
  | gesperrt => rw [List.length_replicate]
  | folge _ _ left right => simp only [List.length_append, left, right]

/-- The exact slot at the requested instruction, including its frame owner
    and the reservation that supplies it when the slot is occupied. -/
inductive RestEinheitZeilenform (depth pc : Nat) (b : Befehl) : Option KostenRestOrt → Prop where
  | belegt (owner : Option Identifier) {row : KostenRestZeile}
      (shape : RestProfilZeilenform pc b row) : RestEinheitZeilenform depth pc b (some ⟨owner, row⟩)
  | gesperrt (zero : depth = 0) : RestEinheitZeilenform depth pc b none

theorem RestEinheitBand.amOrt {depth start : Nat} {code : List Befehl} {rows : List (Option KostenRestOrt)}
    (band : RestEinheitBand depth start code rows) {i : Nat} {b : Befehl}
    (codeAt : code[i]? = some b) :
    ∃ slot, rows[i]? = some slot ∧ RestEinheitZeilenform depth (start + i) b slot := by
  induction band generalizing i with
  | leer => cases codeAt
  | belegt owner band =>
    obtain ⟨row, hrow, form⟩ := band.amOrt codeAt
    exact ⟨_, by rw [List.getElem?_map, hrow, Option.map_some], .belegt owner form⟩
  | gesperrt pc code zero =>
    have within : i < code.length := by
      by_cases h : i < code.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at codeAt
        cases codeAt
    exact ⟨none, by simp only [List.getElem?_replicate, if_pos within], .gesperrt zero⟩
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

private theorem declRestProfil_band (inner : Option KostenTabelle) {depth : Nat}
    (blank : inner = none → depth = 0) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after) (rows : List (Option KostenRestOrt))
    (profile : declRestProfil inner pc continuation tree = some rows) :
    RestEinheitBand depth pc (decl tree).code rows := by
  cases tree <;> simp only [declRestProfil] at profile
  case function name ordinary params result valid measure body distinct returns effects vertrag =>
    obtain ⟨funRows, hfun, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    let headerCode := functionInstruction _ name params result measure.isSome
      (functionCode result measure body) (declaredEffects effects)
    have header : RestEinheitBand depth pc [headerCode] [some ⟨none, continuation.zahle 1⟩] :=
      .belegt none (.einzel _ _ (continuation.zahle 1))
    change RestEinheitBand depth pc ([headerCode] ++ (functionCode result measure body).code)
      ([some ⟨none, continuation.zahle 1⟩] ++ funRows.map (Option.map (KostenRestOrt.mk (some name))))
    apply RestEinheitBand.folge header
    cases inner with
    | none =>
      simp only [funktionRestProfil] at hfun
      cases hfun
      simp only [List.map_append, List.map_map, List.map_replicate, functionCode,
        Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
      have prolog := RestEinheitBand.belegt (depth := depth) (some name)
        (RestProfilBand.vor (pc + 1) (measurePrologue measure).code ⟨0, []⟩)
      rw [List.append_assoc]
      apply RestEinheitBand.folge prolog
      have disabled := RestEinheitBand.gesperrt (pc + 1 + (measurePrologue measure).code.length)
        ((bracedBlock body).code ++ [.rueckVoid]) (blank rfl)
      rw [List.length_append, List.length_singleton] at disabled
      exact disabled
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

theorem declRestProfil_laenge (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after) (rows : List (Option KostenRestOrt))
    (profile : declRestProfil inner pc continuation tree = some rows) :
    rows.length = (decl tree).code.length :=
  (declRestProfil_band inner (depth := 0) (fun _ => rfl) pc continuation tree rows profile).laenge

/-- The current async declaration estimator charges the emitted poll code
    as a loader band, so those rows carry only the loader's pass terms. -/
theorem declRestProfil_async_amOrt (a : Surface.AsyncFunctionArgs scope)
    (inner : Option KostenTabelle) (pc offset : Nat) (tail : KostenRestZeile)
    (inside : offset < (decl (.asyncFunction a)).code.length) :
    ∃ rows, declRestProfil inner pc tail (.asyncFunction a) = some rows ∧
      rows[offset]? = some (some ⟨none,
        tail.zahle ((decl (.asyncFunction a)).code.length - offset)⟩) := by
  refine ⟨_, rfl, ?_⟩
  simp only [List.getElem?_map, KostenRestZeile.vor_an _ _ _ inside, Option.map_some]

theorem unitBodyRestProfil_band (inner : Option KostenTabelle) {depth : Nat}
    (blank : inner = none → depth = 0) (pc dispatch : Nat)
    (tree : UnitBody before after) (rows : List (Option KostenRestOrt))
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    RestEinheitBand depth pc (unitBody tree).code rows :=
  match tree with
  | .done => by
    cases profile
    exact .leer pc
  | .step first rest => by
    simp only [unitBodyRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have leftBand := declRestProfil_band inner blank pc _ first left hleft
    have rightBand := unitBodyRestProfil_band inner blank _ dispatch rest right hright
    rw [leftBand.laenge] at rightBand
    exact .folge leftBand rightBand
termination_by structural tree

/-- Split the generated unit rows at the boundary between its declarations and
    its two loader instructions. -/
theorem unitRestProfil_zerlegung {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    ∃ table main inner declRows, kostenEbene u depth = some table ∧
      table.lookup mainName = some main ∧ (inner = none → depth = 0) ∧
      unitBodyRestProfil inner 0 (1 + main + 1) u.2 = some declRows ∧
      rows = declRows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := by
  let innerAtDepth : Option (Option KostenTabelle) := match depth with
    | 0 => some none
    | n + 1 => (kostenEbene u n).map some
  have unfoldProfile : unitRestProfil u depth =
      (kostenEbene u depth).bind (fun table => (table.lookup mainName).bind (fun main =>
        innerAtDepth.bind (fun inner => (unitBodyRestProfil inner 0 (1 + main + 1) u.2).bind
          (fun ds => some (ds ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩]))))) := by
    cases depth <;> rfl
  rw [unfoldProfile] at profile
  obtain ⟨table, htable, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨main, hmain, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨inner, innerProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨declRows, hdecls, same⟩ := Option.bind_eq_some_iff.mp profile
  have blank : inner = none → depth = 0 := by
    intro empty
    subst inner
    cases depth with
    | zero => rfl
    | succ n =>
      cases computed : kostenEbene u n <;>
        simp only [innerAtDepth, computed, Option.map_none, Option.map_some,
          Option.some.injEq, reduceCtorEq] at innerProfile
  exact ⟨table, main, inner, declRows, htable, hmain, blank, hdecls, Option.some.inj same.symm⟩

theorem unitRestProfil_band {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    RestEinheitBand depth 0 (programm u).code rows := by
  obtain ⟨_, main, inner, declRows, _, _, blank, hdecls, rfl⟩ := unitRestProfil_zerlegung profile
  have declBand := unitBodyRestProfil_band inner blank 0 _ u.2 _ hdecls
  simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel]
  rw [List.append_assoc]
  exact .folge declBand
    (.folge (.belegt none (.einzel _ _ ⟨1 + main + 1, []⟩))
      (.belegt none (.einzel _ _ ⟨1, []⟩)))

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
    ∃ slot, rows[pc]? = some slot ∧ RestEinheitZeilenform depth pc b slot := by
  simpa only [Nat.zero_add] using (unitRestProfil_band profile).amOrt code

/-- A positive depth supplies a named or loader-owned row at every code PC. -/
theorem unitRestProfil_belegt {u : Ast.Unit} {depth pc : Nat} {rows : List (Option KostenRestOrt)}
    {b : Befehl} (positive : 0 < depth) (profile : unitRestProfil u depth = some rows)
    (code : (programm u).code[pc]? = some b) :
    ∃ place, rows[pc]? = some (some place) := by
  obtain ⟨slot, found, form⟩ := unitRestProfil_zeilenform profile code
  cases form with
  | belegt owner form => exact ⟨_, found⟩
  | gesperrt zero => omega

/-- The machine's budget lookup evaluates an aligned row with the counters of
    its owning frame. -/
theorem kostenRestAmOrt_ausZeile {u : Ast.Unit} {depth pc : Nat}
    {rows : List (Option KostenRestOrt)} {place : KostenRestOrt} {name : Option Identifier}
    (profile : unitRestProfil u depth = some rows) (row : rows[pc]? = some (some place))
    (owner : place.name = name) (counts : Nat → Option Nat) :
    kostenRestAmOrt u depth pc name counts = some (place.zeile.wert counts) := by
  subst name
  simp only [kostenRestAmOrt, profile, row, Option.bind_eq_bind, Option.bind_some,
    Option.join, id_eq, if_pos rfl, if_true]

/-- The ordinary entry begins at zero. Other contexts select their actual
    fragment entry, with the same fallback as the machine's boot frame. -/
@[expose] def kostenEintrittsPc (u : Ast.Unit) (c : Kontext) : Nat :=
  if c = eintritt then 0 else ((programm u).eintritte c).getD 0

theorem unitRestProfil_eintrittsform {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    {b : Befehl} (c : Kontext) (profile : unitRestProfil u depth = some rows)
    (code : (programm u).code[kostenEintrittsPc u c]? = some b) :
    ∃ slot, rows[kostenEintrittsPc u c]? = some slot ∧
      RestEinheitZeilenform depth (kostenEintrittsPc u c) b slot :=
  unitRestProfil_zeilenform profile code

end Gabbro.Core.Beobachtung
