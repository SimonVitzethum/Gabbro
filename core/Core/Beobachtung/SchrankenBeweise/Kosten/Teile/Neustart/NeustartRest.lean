module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Neustart.NeustartProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Neustart.NeustartBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestLader
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestortPositiv
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem funktionRestProfil_erfolg {inner : Option KostenTabelle} {pc : Nat}
    {measure : Option (Measure scope)} {body : BracedBlock result scope}
    (finite : ∀ table, inner = some table →
      ∃ b, schaetzeBracedBlock (fun callee cost => (table.lookup callee).map (cost + ·)) body = some b) :
    ∃ rows, funktionRestProfil inner pc measure body = some rows := by
  cases inner with
  | none =>
    exact ⟨((⟨0, []⟩ : KostenRestZeile).vor (measurePrologue measure).code.length).map some ++
      List.replicate ((bracedBlock body).code.length + 1) none, by rfl⟩
  | some table =>
    obtain ⟨b, hb⟩ := finite table rfl
    obtain ⟨rows, hrows⟩ := bracedRestProfil_erfolg
      (oracle := fun callee cost => (table.lookup callee).map (cost + ·))
      (pc := pc + (measurePrologue measure).code.length) (tail := (⟨1, []⟩ : KostenRestZeile)) (body := body) hb
    refine ⟨(((⟨1, []⟩ : KostenRestZeile).zahle b).vor (measurePrologue measure).code.length ++
      rows ++ [(⟨1, []⟩ : KostenRestZeile)]).map some, ?_⟩
    unfold funktionRestProfil
    dsimp only
    rw [hb, hrows]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem declRestProfil_erfolg {before after : Scope} (inner : Option KostenTabelle)
    (pc : Nat) (cont : KostenRestZeile) (d : Decl before after)
    (finite : ∀ {scope : Scope} {result : Option (Ty .value)}
      (measure : Option (Measure scope)) (body : BracedBlock result scope),
      ∃ rows, funktionRestProfil inner (pc + 1) measure body = some rows) :
    ∃ left, declRestProfil inner pc cont d = some left :=
  match d with
  | Decl.function name ordinary parameters result valid decreases body distinct returns effects => by
      obtain ⟨rows, hrows⟩ := finite (scope := functionScope before parameters)
        (result := writtenResult result) decreases body
      refine ⟨some ⟨none, cont.zahle 1⟩ :: rows.map (Option.map (KostenRestOrt.mk (some name))), ?_⟩
      change (funktionRestProfil inner (pc + 1) decreases body).bind
        (fun rows => some (some ⟨none, cont.zahle 1⟩ ::
          rows.map (Option.map (KostenRestOrt.mk (some name))))) = some _
      rw [hrows]
      simp only [Option.bind_eq_bind, Option.bind_some]
  | Decl.constant .. => by exact ⟨_, rfl⟩
  | Decl.record .. => by exact ⟨_, rfl⟩
  | Decl.tagged .. => by exact ⟨_, rfl⟩
  | Decl.table .. => by exact ⟨_, rfl⟩
  | Decl.effectGroup .. => by exact ⟨_, rfl⟩
  | Decl.environment .. => by exact ⟨_, rfl⟩
  | Decl.asyncFunction .. => by exact ⟨_, rfl⟩

private theorem unitBodyRestProfil_erfolg {before after : Scope} (inner : Option KostenTabelle)
    (pc dispatch : Nat) (body : UnitBody before after)
    (finite : ∀ (name : Identifier) (kern : FunktionsKern), ∃ b,
      schaetzeBracedBlock
        (fun callee site => (inner.bind (fun table => table.lookup callee)).map (site + ·))
        kern.koerper.2.2 = some b) :
    ∃ rows, unitBodyRestProfil inner pc dispatch body = some rows := by
  induction body generalizing pc with
  | done => exact ⟨[], rfl⟩
  | step first rest ih =>
    let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
    have funFinite : ∀ {scope : Scope} {result : Option (Ty .value)}
        (measure : Option (Measure scope)) (body : BracedBlock result scope),
        ∃ rows, funktionRestProfil inner (pc + 1) measure body = some rows := by
      intro scope result measure body
      exact funktionRestProfil_erfolg (inner := inner) (pc := pc + 1)
        (fun table htable => by
          subst inner
          simpa only [Option.bind_eq_bind, Option.bind_some] using finite mainName ⟨⟨_, _, body⟩, measure⟩)
    obtain ⟨left, hleft⟩ := declRestProfil_erfolg inner pc cont first funFinite
    obtain ⟨right, hright⟩ := ih (pc + left.length)
    refine ⟨left ++ right, ?_⟩
    dsimp only [unitBodyRestProfil, cont] at hleft hright ⊢
    rw [hleft]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hright]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Gabbro.Core.Beobachtung
