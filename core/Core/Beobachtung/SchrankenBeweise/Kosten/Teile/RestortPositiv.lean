module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestprofilePositiv

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every loaded row of a location profile reserves at least one tick. -/
def OrtePositiv (places : List (Option KostenRestOrt)) : Prop :=
  ∀ ort, ort ∈ places → ∀ place, ort = some place → 1 ≤ place.zeile.fest

/-- Every loaded row of a function entry profile reserves one tick. -/
def ZeilenOptionPositiv (places : List (Option KostenRestZeile)) : Prop :=
  ∀ ort, ort ∈ places → ∀ place, ort = some place → 1 ≤ place.fest

private theorem bind_some_list {α β : Type} {x : Option α} {f : α → Option (List β)}
    (P : List β → Prop) (step : ∀ a, x = some a → ∀ rows, f a = some rows → P rows) :
    ∀ rows, x.bind f = some rows → P rows := by
  intro rows eq
  cases h : x with
  | none =>
      simp only [h, Option.bind_eq_bind, Option.bind_none] at eq
      cases eq
  | some a =>
      simp only [h, Option.bind_eq_bind, Option.bind_some] at eq
      exact step a h rows eq

private theorem bind_some_orte {α : Type} {x : Option α}
    {f : α → Option (List (Option KostenRestOrt))}
    (step : ∀ a, x = some a → ∀ rows, f a = some rows → OrtePositiv rows) :
    ∀ rows, x.bind f = some rows → OrtePositiv rows :=
  bind_some_list OrtePositiv step

/-- Every defined cost row of a live activation reserves a tick for that
    instruction. -/
private theorem wert_ge_fest (row : KostenRestZeile) (counts : Nat → Option Nat) :
    row.fest ≤ row.wert counts := by
  simp only [KostenRestZeile.wert]
  omega

/-- Every row of a function entry profile reserves at least one tick. -/
private theorem funktionRestProfil_positiv (inner : Option KostenTabelle) (pc : Nat)
    (measure : Option (Measure scope)) (body : BracedBlock result scope) :
    ∀ rows, funktionRestProfil inner pc measure body = some rows → ZeilenOptionPositiv rows := by
  cases inner with
  | none =>
      intro rows eq
      simp only [funktionRestProfil] at eq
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
          exact vor_positiv ⟨0, []⟩ (measurePrologue measure).code.length place rowMem
      | inr back =>
          have equalNone : ort = none := List.eq_of_mem_replicate back
          rw [equalNone] at same
          cases same
  | some table =>
      let oracle := fun callee cost => (table.lookup callee).map (cost + ·)
      let returnRow : KostenRestZeile := ⟨1, []⟩
      simp only [funktionRestProfil]
      apply bind_some_list ZeilenOptionPositiv
      intro bodyCost _
      apply bind_some_list ZeilenOptionPositiv
      intro innerRows hinnerRows out eq
      change some (List.map some (_ ++ innerRows ++ [_] : KostenRestProfil)) = some out at eq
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
            returnRow (by simp only [returnRow]; omega) body innerRows hinnerRows))
        (zeilenPositiv_single (by simp only [returnRow]; omega)) place rowMem

/-- A declaration profile keeps the positive reservation of every loaded row. -/
private theorem declRestProfil_positiv (inner : Option KostenTabelle) (pc : Nat)
    (continuation : KostenRestZeile) (contPos : 1 ≤ continuation.fest)
    (decl : Decl before after) : ∀ places,
      declRestProfil inner pc continuation decl = some places → OrtePositiv places :=
  match decl with
  | Decl.function name ordinary parameters result valid decreases body distinct returns effects vertrag => by
      intro places eq
      change (funktionRestProfil inner (pc + 1) decreases body).bind
        (fun (rows : List (Option KostenRestZeile)) => some (some ⟨none, continuation.zahle 1⟩ ::
          rows.map (Option.map (KostenRestOrt.mk (some name))))) = some places at eq
      cases hcost : funktionRestProfil inner (pc + 1) decreases body with
      | none =>
          simp only [hcost, Option.bind_eq_bind, Option.bind_none] at eq
          cases eq
      | some rows =>
          simp only [hcost, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at eq
          subst places
          intro ort member place same
          simp only [List.mem_cons] at member
          cases member with
          | inl head =>
              rw [head] at same
              simp only [Option.some.injEq] at same
              subst place
              exact zahle_positiv contPos
          | inr tail =>
              simp only [List.mem_map] at tail
              obtain ⟨row, rowMem, rowEq⟩ := tail
              cases row with
              | none =>
                  simp only [Option.map_none] at rowEq
                  cases rowEq
                  cases same
              | some rowValue =>
                  simp only [Option.map_some] at rowEq
                  have same' : some (KostenRestOrt.mk (some name) rowValue) = some place :=
                    rowEq.trans same
                  simp only [Option.some.injEq] at same'
                  subst place
                  exact funktionRestProfil_positiv inner (pc + 1) decreases body rows hcost
                    (some rowValue) rowMem rowValue rfl
  | Decl.constant .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | Decl.record .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | Decl.tagged .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | Decl.table .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | Decl.effectGroup .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | Decl.environment .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
  | Decl.asyncFunction .. => by
      intro places eq
      simp only [declRestProfil] at eq
      change some (_ : List (Option KostenRestOrt)) = some places at eq
      cases eq
      intro ort member place same
      simp only [List.mem_map] at member
      obtain ⟨row, rowMem, rowEq⟩ := member
      rw [← rowEq] at same
      cases same
      exact vor_positiv continuation _ row rowMem
/-- The whole declaration list of a unit keeps the same positive rows. -/
private theorem unitBodyRestProfil_positiv {before after : Scope}
    (inner : Option KostenTabelle) (pc dispatch : Nat)
    (dispatchPos : 1 ≤ dispatch) (body : UnitBody before after) :
    ∀ places, unitBodyRestProfil inner pc dispatch body = some places → OrtePositiv places := by
  induction body generalizing pc with
  | done =>
      intro places eq
      simp only [unitBodyRestProfil] at eq
      cases eq
      intro ort member
      simp only [List.not_mem_nil] at member
  | step first rest ih =>
      let continuation : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
      have contPos : 1 ≤ continuation.fest := by
        simp only [continuation]
        omega
      simp only [unitBodyRestProfil]
      apply bind_some_orte
      intro leftRows hleft _
      apply bind_some_orte
      intro rightRows hright final hfinal
      change some (leftRows ++ rightRows) = some final at hfinal
      cases hfinal
      intro ort member place same
      simp only [List.mem_append] at member
      cases member with
      | inl here =>
          exact declRestProfil_positiv inner pc continuation contPos first leftRows hleft
            ort here place same
      | inr there =>
          exact ih (pc + leftRows.length) rightRows hright ort there place same

/-- Every loaded row of a unit profile reserves at least one tick. -/
theorem unitRestProfil_positiv (u : Ast.Unit) (depth : Nat) :
    ∀ places, unitRestProfil u depth = some places → OrtePositiv places := by
  simp only [unitRestProfil]
  apply bind_some_orte
  intro tbl _ _
  apply bind_some_orte
  intro main _ _
  cases depth with
  | zero =>
      apply bind_some_orte
      intro inner _ _
      apply bind_some_orte
      intro declarations hdecls final hfinal
      change some (declarations ++ [_ , _] : List (Option KostenRestOrt)) = some final at hfinal
      cases hfinal
      intro ort member place same
      simp only [List.mem_append] at member
      cases member with
      | inl here =>
          exact unitBodyRestProfil_positiv inner 0 (1 + main + 1) (by omega) u.2
            declarations hdecls ort here place same
      | inr there =>
          simp only [List.mem_cons, List.mem_singleton] at there
          cases there with
          | inl first =>
              rw [same] at first
              simp only [Option.some.injEq] at first
              subst place
              change 1 ≤ 1 + main + 1
              omega
          | inr last =>
              rw [same] at last
              simp only [Option.some.injEq] at last
              rcases last with last | impossible
              · rw [last]
              · cases impossible
  | succ n =>
      apply bind_some_orte
      intro inner _ _
      apply bind_some_orte
      intro declarations hdecls final hfinal
      change some (declarations ++ [_ , _] : List (Option KostenRestOrt)) = some final at hfinal
      cases hfinal
      intro ort member place same
      simp only [List.mem_append] at member
      cases member with
      | inl here =>
          exact unitBodyRestProfil_positiv inner 0 (1 + main + 1)
            (by omega) u.2 declarations hdecls ort here place same
      | inr there =>
          simp only [List.mem_cons, List.mem_singleton] at there
          cases there with
          | inl first =>
              rw [same] at first
              simp only [Option.some.injEq] at first
              subst place
              change 1 ≤ 1 + main + 1
              omega
          | inr last =>
              rw [same] at last
              simp only [Option.some.injEq] at last
              rcases last with last | impossible
              · rw [last]
              · cases impossible

theorem kostenRestAmOrt_ge_eins {u : Ast.Unit} {depth pc : Nat}
    {name : Option Identifier} {counts : Nat → Option Nat} {v : Nat}
    (value : kostenRestAmOrt u depth pc name counts = some v) : 1 ≤ v := by
  unfold kostenRestAmOrt at value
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
              cases value
          | some place =>
              simp only [Option.join_some, Option.bind_eq_bind, Option.bind_some] at value
              split at value
              · rename_i agrees
                have positive := unitRestProfil_positiv u depth profile hrows (some place)
                  (List.mem_of_getElem? hslot)
                have festPos : 1 ≤ place.zeile.fest := positive place rfl
                have bound : 1 ≤ place.zeile.wert counts :=
                  festPos.trans (wert_ge_fest place.zeile counts)
                simp only [Option.some.injEq] at value
                subst v
                exact bound
              · cases value

end Gabbro.Core.Beobachtung
