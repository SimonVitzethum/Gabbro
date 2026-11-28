module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestprofilePositiv

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every row of a function entry profile reserves at least one tick. -/
private theorem funktionRestProfil_positiv (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) :
    ∀ rows, funktionRestProfil inner pc measure body = some rows →
      ∀ ort, ort ∈ rows → ∀ zeile, ort = some zeile → 1 ≤ zeile.fest := by
  cases inner with
  | none =>
      intro rows eq
      simp only [funktionRestProfil, Option.some.injEq] at eq
      subst rows
      intro ort member zeile same
      simp only [List.mem_append] at member
      cases member with
      | inl front =>
          simp only [List.mem_map] at front
          obtain ⟨row, rowMem, rowEq⟩ := front
          rw [← rowEq] at same
          cases same
          exact vor_positiv ⟨0, []⟩ (measurePrologue measure).code.length row rowMem
      | inr back =>
          have equalNone : ort = none := List.eq_of_mem_replicate back
          subst ort
          cases same
  | some table =>
      let oracle := fun callee cost => (table.lookup callee).map (cost + ·)
      let returnRow : KostenRestZeile := ⟨1, []⟩
      cases bodyCost : schaetzeBracedBlock oracle body with
      | none =>
          simp only [funktionRestProfil, bodyCost, Option.bind_none]
          intro rows impossible
          cases impossible
      | some cost =>
          cases innerRows : bracedRestProfil oracle
              (pc + (measurePrologue measure).code.length) returnRow body with
          | none =>
              simp only [funktionRestProfil, bodyCost, innerRows, Option.bind_eq_bind,
                Option.bind_some, Option.bind_none]
              intro rows impossible
              cases impossible
          | some rows =>
              intro out eq
              simp only [funktionRestProfil, bodyCost, innerRows, Option.bind_eq_bind,
                Option.bind_some] at eq
              cases eq
              intro ort member zeile same
              simp only [List.mem_map] at member
              obtain ⟨row, rowMem, rowEq⟩ := member
              rw [← rowEq] at same
              cases same
              exact zeilenPositiv_append
                (zeilenPositiv_append
                  (vor_positiv (returnRow.zahle cost) (measurePrologue measure).code.length)
                  (bracedRestProfil_positiv oracle
                    (pc + (measurePrologue measure).code.length) returnRow
                    (by simp only [returnRow]; omega) body rows innerRows))
                (zeilenPositiv_single (by simp only [returnRow]; omega)) row rowMem

/-- A declaration profile keeps the positive reservation of every loaded row. -/
private theorem declRestProfil_positiv (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (contPos : 1 ≤ continuation.fest)
    (decl : Decl before after) :
    ∀ places, declRestProfil inner pc continuation decl = some places →
      ∀ ort, ort ∈ places → ∀ zeile, ort = some zeile → 1 ≤ zeile.fest := by
  cases decl with
  | function name ordinary parameters result valid decreases body distinct returns effects =>
      cases rows : funktionRestProfil inner (pc + 1) decreases body with
      | none =>
          simp only [declRestProfil, rows, Option.bind_eq_bind, Option.bind_none]
          intro places impossible
          cases impossible
      | some rowList =>
          intro out eq
          simp only [declRestProfil, rows, Option.bind_eq_bind, Option.bind_some] at eq
          cases eq
          intro ort member zeile same
          simp only [List.mem_cons] at member
          cases member with
          | inl head =>
              subst ort
              simp only [Option.some.injEq] at same
              subst zeile
              exact zahle_positiv contPos
          | inr tail =>
              simp only [List.mem_map] at tail
              obtain ⟨row, rowMem, rowEq⟩ := tail
              rw [← rowEq] at same
              cases same
              exact funktionRestProfil_positiv inner (pc + 1) decreases body rowList rows row rowMem
  | d =>
      intro out eq
      simp only [declRestProfil, Option.some.injEq] at eq
      subst out
      intro ort member zeile same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation (decl d).code.length row rowMem

/-- The whole declaration list of a unit keeps the same positive rows. -/
private theorem unitBodyRestProfil_positiv (inner : Option KostenTabelle) (pc dispatch : Nat)
    (dispatchPos : 1 ≤ dispatch) (body : UnitBody before after) :
    ∀ places, unitBodyRestProfil inner pc dispatch body = some places →
      ∀ ort, ort ∈ places → ∀ zeile, ort = some zeile → 1 ≤ zeile.fest := by
  cases body with
  | done =>
      intro places eq
      simp only [unitBodyRestProfil, Option.some.injEq] at eq
      subst places
      intro ort member
      simp only [List.not_mem_nil] at member
  | step first rest =>
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have contPos : 1 ≤ continuation.fest := by
        simp only [continuation]
        omega
      cases left : declRestProfil inner pc continuation first with
      | none =>
          simp only [unitBodyRestProfil, left, Option.bind_eq_bind, Option.bind_none]
          intro places impossible
          cases impossible
      | some leftRows =>
          cases right : unitBodyRestProfil inner (pc + leftRows.length) dispatch rest with
          | none =>
              simp only [unitBodyRestProfil, left, right, Option.bind_eq_bind, Option.bind_some,
                Option.bind_none]
              intro places impossible
              cases impossible
          | some rightRows =>
              intro out eq
              simp only [unitBodyRestProfil, left, right, Option.bind_eq_bind,
                Option.bind_some] at eq
              cases eq
              intro ort member zeile same
              simp only [List.mem_append] at member
              cases member with
              | inl here =>
                  exact declRestProfil_positiv inner pc continuation contPos first leftRows left
                    ort here zeile same
              | inr there =>
                  exact unitBodyRestProfil_positiv inner (pc + leftRows.length) dispatch
                    dispatchPos rest rightRows right ort there zeile same

/-- Every loaded row of a unit profile reserves at least one tick. -/
theorem unitRestProfil_positiv (u : Ast.Unit) (depth : Nat) :
    ∀ places, unitRestProfil u depth = some places →
      ∀ ort, ort ∈ places → ∀ zeile, ort = some zeile → 1 ≤ zeile.fest := by
  unfold unitRestProfil
  dsimp only
  cases table : kostenEbene u depth with
  | none =>
      simp only [table, Option.bind_eq_bind, Option.bind_none]
      intro places impossible
      cases impossible
  | some table =>
      cases main : table.lookup mainName with
      | none =>
          simp only [main, Option.bind_eq_bind, Option.bind_none]
          intro places impossible
          cases impossible
      | some main =>
          cases inner : match depth with
            | 0 => some none
            | n + 1 => (kostenEbene u n).map some with
          | none =>
              simp only [inner, Option.bind_eq_bind, Option.bind_none]
              intro places impossible
              cases impossible
          | some inner =>
              let dispatch := 1 + main + 1
              have dispatchPos : 1 ≤ dispatch := by omega
              cases decls : unitBodyRestProfil inner 0 dispatch u.2 with
              | none =>
                  simp only [decls, Option.bind_eq_bind, Option.bind_none]
                  intro places impossible
                  cases impossible
              | some rows =>
                  intro out eq
                  simp only [table, main, inner, decls, Option.bind_eq_bind,
                    Option.bind_some] at eq
                  cases eq
                  intro ort member zeile same
                  simp only [List.mem_append] at member
                  cases member with
                  | inl here =>
                      exact unitBodyRestProfil_positiv inner 0 dispatch dispatchPos u.2
                        rows decls ort here zeile same
                  | inr there =>
                      simp only [List.mem_cons] at there
                      cases there with
                      | inl first =>
                          subst ort
                          cases same
                          change 1 ≤ 1 + main + 1
                          omega
                      | inr last =>
                          simp only [List.mem_singleton] at last
                          subst ort
                          cases same
                          change 1 ≤ 1
                          omega

/-- A row value is never smaller than its fixed reservation. -/
private theorem wert_ge_fest (row : KostenRestZeile) (counts : Nat → Option Nat) :
    row.fest ≤ row.wert counts := by
  simp only [KostenRestZeile.wert]
  omega

/-- Every defined cost row of a live activation reserves a tick for that
    instruction. The profile reserves one tick on every loaded row, including
    the depth-zero prologue rows and the implicit return row. -/
theorem kostenRestAmOrt_ge_eins {u : Ast.Unit} {depth pc : Nat}
    {name : Option Identifier} {counts : Nat → Option Nat} {v : Nat}
    (value : kostenRestAmOrt u depth pc name counts = some v) : 1 ≤ v := by
  unfold kostenRestAmOrt at value
  dsimp only at value
  cases rows : unitRestProfil u depth with
  | none =>
      simp only [rows, Option.bind_eq_bind, Option.bind_none] at value
      cases value
  | some profile =>
      simp only [rows, Option.bind_eq_bind, Option.bind_some] at value
      cases placeOption : profile[pc]? with
      | none =>
          simp only [placeOption, Option.bind_eq_bind, Option.bind_none] at value
          cases value
      | some slot =>
          simp only [placeOption, Option.bind_eq_bind, Option.bind_some] at value
          cases slot with
          | none =>
              simp only [Option.join_none, Option.bind_eq_bind, Option.bind_none] at value
              cases value
          | some place =>
              simp only [Option.join_some, Option.bind_eq_bind, Option.bind_some] at value
              split at value
              · rename_i matches
                have member : place ∈ profile := List.mem_of_getElem? placeOption
                have positive := unitRestProfil_positiv u depth profile rows place member
                have festPos : 1 ≤ place.zeile.fest := positive place.zeile rfl
                have : 1 ≤ place.zeile.wert counts := festPos.trans (wert_ge_fest place.zeile counts)
                simp only [Option.some.injEq] at value
                subst v
                exact this
              · cases value

end Gabbro.Core.Beobachtung
