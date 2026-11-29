module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Laenge

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem funktionRestProfil_laenge (inner : Option KostenTabelle) (pc : Nat)
    (result : Option WrittenType) (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) (rows : List (Option KostenRestZeile))
    (profile : funktionRestProfil inner pc measure body = some rows) :
    rows.length = (functionCode result measure body).code.length := by
  cases inner with
  | none =>
    simp only [funktionRestProfil] at profile
    cases profile
    simp only [functionCode, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton, List.length_map, List.length_replicate,
      KostenRestZeile.vor_laenge]
    omega
  | some table =>
    simp only [funktionRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨bodyRows, hbody, same⟩ := kostenProfil_bind_some profile
    cases same
    have bodyLength := bracedRestProfil_laenge _ body _ _ bodyRows hbody
    simp only [functionCode, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton, List.length_map, KostenRestZeile.vor_laenge,
      bodyLength]

theorem declRestProfil_laenge (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (tree : Decl before after) (rows : List (Option KostenRestOrt))
    (profile : declRestProfil inner pc continuation tree = some rows) :
    rows.length = (decl tree).code.length := by
  cases tree <;> simp only [declRestProfil] at profile
  case function name effects params result policy measure body terminates declared status =>
    obtain ⟨functionRows, hfunction, same⟩ := kostenProfil_bind_some profile
    cases same
    have length := funktionRestProfil_laenge inner (pc + 1) result measure body _ hfunction
    simp only [decl, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      List.length_cons, List.length_map, List.length_singleton, List.length_append, length,
      Nat.add_comm]
  all_goals
    cases profile
    simp only [List.length_map, KostenRestZeile.vor_laenge]

theorem unitBodyRestProfil_laenge (inner : Option KostenTabelle) (pc dispatch : Nat)
    (tree : UnitBody before after) (rows : List (Option KostenRestOrt))
    (profile : unitBodyRestProfil inner pc dispatch tree = some rows) :
    rows.length = (unitBody tree).code.length :=
  match tree with
  | .done => by
    cases profile
    rfl
  | .step first rest => by
    simp only [unitBodyRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftLength := declRestProfil_laenge inner pc _ first left hleft
    have rightLength := unitBodyRestProfil_laenge inner _ dispatch rest right hright
    simp only [unitBody, Fragment.anhaengen, List.length_append, leftLength, rightLength]
termination_by structural tree

/-- Each emitted instruction has one slot in a successful residual profile.
    A slot may intentionally have no row in a function body at depth zero. -/
theorem unitRestProfil_laenge {u : Ast.Unit} {depth : Nat} {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    rows.length = (programm u).code.length := by
  unfold unitRestProfil at profile
  obtain ⟨table, _, profile⟩ := kostenProfil_bind_some profile
  obtain ⟨main, _, profile⟩ := kostenProfil_bind_some profile
  obtain ⟨inner, _, profile⟩ := kostenProfil_bind_some profile
  obtain ⟨declRows, hdecls, same⟩ := kostenProfil_bind_some profile
  cases same
  have declLength := unitBodyRestProfil_laenge inner 0 _ u.2 _ hdecls
  simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel,
    List.length_append, List.length_cons, List.length_nil, declLength]
  omega

/-- Code and profile lookups use the same absolute program counter. -/
theorem unitRestProfil_amCode {u : Ast.Unit} {depth pc : Nat}
    {rows : List (Option KostenRestOrt)} {b : Befehl}
    (profile : unitRestProfil u depth = some rows) (code : (programm u).code[pc]? = some b) :
    ∃ row, rows[pc]? = some row := by
  have within : pc < (programm u).code.length := by
    by_contra! outside
    rw [List.getElem?_eq_none outside] at code
    cases code
  rw [← unitRestProfil_laenge profile] at within
  exact ⟨rows[pc], List.getElem?_eq_getElem within⟩

end Gabbro.Core.Beobachtung
