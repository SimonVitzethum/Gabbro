module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestprofilePositiv

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every loaded row of a location profile reserves at least one tick. -/
def OrtePositiv (places : List (Option KostenRestOrt)) : Prop :=
  ∀ ort, ort ∈ places → ∀ zeile, ort = some zeile → 1 ≤ zeile.zeile.fest

private theorem bind_some_orte {α : Type} {x : Option α}
    {f : α → Option (List (Option KostenRestOrt))}
    (step : ∀ a, x = some a → ∀ places, f a = some places → OrtePositiv places) :
    ∀ places, x.bind f = some places → OrtePositiv places := by
  intro places eq
  cases h : x with
  | none =>
      simp only [h, Option.bind_eq_bind, Option.bind_none] at eq
      cases eq
  | some a =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at eq
      exact step a h places eq

private theorem wert_ge_fest (row : KostenRestZeile) (counts : Nat → Option Nat) :
    row.fest ≤ row.wert counts := by
  simp only [KostenRestZeile.wert]
  omega

/-- Every row of a function entry profile reserves at least one tick. -/
private theorem funktionRestProfil_positiv (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) :
    ∀ rows, funktionRestProfil inner pc measure body = some rows →
      ∀ ort, ort ∈ rows → ∀ place, ort = some place → 1 ≤ place.fest := by
  cases inner with
  | none =>
      intro rows eq
      change some (_ : List (Option KostenRestZeile)) = some rows at eq
      cases eq
      intro ort member place same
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
      simp only [funktionRestProfil]
      apply bind_some_orte
      intro bodyCost _
      apply bind_some_orte
      intro rows _ out eq
      change some (List.map some (_ ++ rows ++ [_] : KostenRestProfil)) = some out at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact zeilenPositiv_append
        (zeilenPositiv_append
          (vor_positiv (returnRow.zahle bodyCost) (measurePrologue measure).code.length)
          (bracedRestProfil_positiv oracle (pc + (measurePrologue measure).code.length)
            returnRow (by simp only [returnRow]; omega) body rows rfl))
        (zeilenPositiv_single (by simp only [returnRow]; omega)) row rowMem

/-- A declaration profile keeps the positive reservation of every loaded row. -/
private theorem declRestProfil_positiv (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (contPos : 1 ≤ continuation.fest) :
    ∀ decl : Decl before after, ∀ places,
      declRestProfil inner pc continuation decl = some places → OrtePositiv places :=
  match decl with
  | .function name ordinary parameters result valid decreases body distinct returns effects => by
      intro places eq
      simp only [declRestProfil]
      apply bind_some_orte
      intro rows _ out eqOut
      change some (some ⟨none, continuation.zahle 1⟩ :: rows.map (Option.map (KostenRestOrt.mk (some name)))) =
        some out at eqOut
      cases eqOut
      intro ort member place same
      simp only [List.mem_cons] at member
      cases member with
      | inl head =>
          subst ort
          simp only [Option.some.injEq] at same
          subst place
          exact zahle_positiv contPos
      | inr tail =>
          simp only [List.mem_map] at tail
          obtain ⟨row, rowMem, rowEq⟩ := tail
          rw [← rowEq] at same
          cases same
          exact funktionRestProfil_positiv inner (pc + 1) decreases body rows rfl row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | .constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
/-- The whole declaration list of a unit keeps the same positive rows. -/
private theorem unitBodyRestProfil_positiv (inner : Option KostenTabelle) (pc dispatch : Nat)
    (dispatchPos : 1 ≤ dispatch) (body : UnitBody before after) :
    ∀ places, unitBodyRestProfil inner pc dispatch body = some places → OrtePositiv places :=
  match body with
  | .done => by
      intro places eq
      simp only [unitBodyRestProfil] at eq
      cases eq
      intro ort member
      simp only [List.not_mem_nil] at member
  | .step first rest => by
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have contPos : 1 ≤ continuation.fest := by
        simp only [continuation]
        omega
      simp only [unitBodyRestProfil]
      apply bind_some_orte
      intro leftRows _ left
      apply bind_some_orte
      intro rightRows _ out eq
      change some (leftRows ++ rightRows) = some out at eq
      cases eq
      intro ort member place same
      simp only [List.mem_append] at member
      cases member with
      | inl here => exact declRestProfil_positiv inner pc continuation contPos first leftRows left
          ort here place same
      | inr there => exact unitBodyRestProfil_positiv inner (pc + leftRows.length) dispatch
          dispatchPos rest rightRows rfl ort there place same

/-- Every loaded row of a unit profile reserves at least one tick. -/
theorem unitRestProfil_positiv (u : Ast.Unit) (depth : Nat) :
    ∀ places, unitRestProfil u depth = some places → OrtePositiv places := by
  unfold unitRestProfil
  dsimp only
  cases htable : kostenEbene u depth with
  | none =>
      simp only [htable, Option.bind_eq_bind, Option.bind_none]
      intro places impossible
      cases impossible
  | some tbl =>
      cases hmain : tbl.lookup mainName with
      | none =>
          simp only [hmain, Option.bind_eq_bind, Option.bind_none]
          intro places impossible
          cases impossible
      | some main =>
          cases hinner : match depth with
            | 0 => some none
            | n + 1 => (kostenEbene u n).map some with
          | none =>
              simp only [hinner, Option.bind_eq_bind, Option.bind_none]
              intro places impossible
              cases impossible
          | some inner =>
              let dispatch := 1 + main + 1
              have dispatchPos : 1 ≤ dispatch := by omega
              cases hdecls : unitBodyRestProfil inner 0 dispatch u.2 with
              | none =>
                  simp only [hdecls, Option.bind_eq_bind, Option.bind_none]
                  intro places impossible
                  cases impossible
              | some rows =>
                  intro out eq
                  simp only [htable, hmain, hinner, hdecls, Option.bind_eq_bind,
                    Option.bind_some, Option.some.injEq] at eq
                  cases eq
                  intro ort member place same
                  simp only [List.mem_append] at member
                  cases member with
                  | inl here =>
                      exact unitBodyRestProfil_positiv inner 0 dispatch dispatchPos u.2
                        rows rfl ort here place same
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

/-- Every defined cost row of a live activation reserves a tick for that
    instruction. -/
theorem kostenRestAmOrt_ge_eins {u : Ast.Unit} {depth pc : Nat}
    {name : Option Identifier} {counts : Nat → Option Nat} {v : Nat}
    (value : kostenRestAmOrt u depth pc name counts = some v) : 1 ≤ v := by
  unfold kostenRestAmOrt at value
  dsimp only at value
  cases hrows : unitRestProfil u depth with
  | none =>
      simp only [hrows, Option.bind_eq_bind, Option.bind_none] at value
      cases value
  | some profile =>
      simp only [hrows, Option.bind_eq_bind, Option.bind_some] at value
      cases hslot : profile[pc]? with
      | none =>
          simp only [hslot, Option.bind_eq_bind, Option.bind_none] at value
          cases value
      | some slot =>
          simp only [hslot, Option.bind_eq_bind, Option.bind_some] at value
          cases slot with
          | none =>
              simp only [Option.join_none, Option.bind_eq_bind, Option.bind_none] at value
              cases value
          | some place =>
              simp only [Option.join_some, Option.bind_eq_bind, Option.bind_some] at value
              split at value
              · rename_i agrees
                have member : place ∈ profile := List.mem_of_getElem? hslot
                have positive := unitRestProfil_positiv u depth profile rfl place member
                have festPos : 1 ≤ place.zeile.fest := positive place.zeile rfl
                have bound : 1 ≤ place.zeile.wert counts :=
                  festPos.trans (wert_ge_fest place.zeile counts)
                simp only [Option.some.injEq] at value
                subst v
                exact bound
              · cases value

end Gabbro.Core.Beobachtung
