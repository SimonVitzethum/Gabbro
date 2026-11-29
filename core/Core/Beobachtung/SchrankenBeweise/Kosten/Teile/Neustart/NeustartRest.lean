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


private theorem funktionsKerne_step_sub {before mid after : Scope}
    (first : Decl before mid) (rest : UnitBody mid after)
    {name : Identifier} {kern : FunktionsKern} (mem : (name, kern) ∈ funktionsKerne rest) :
    (name, kern) ∈ funktionsKerne (UnitBody.step first rest) :=
  match first with
  | Decl.function name' ordinary parameters result valid decreases body distinct returns effects => by
      simp only [funktionsKerne]
      exact Or.inr mem
  | Decl.constant .. => by simpa only [funktionsKerne] using mem
  | Decl.record .. => by simpa only [funktionsKerne] using mem
  | Decl.tagged .. => by simpa only [funktionsKerne] using mem
  | Decl.table .. => by simpa only [funktionsKerne] using mem
  | Decl.effectGroup .. => by simpa only [funktionsKerne] using mem
  | Decl.environment .. => by simpa only [funktionsKerne] using mem
  | Decl.asyncFunction .. => by simpa only [funktionsKerne] using mem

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

private theorem decl_code_pos {before after : Scope} (d : Decl before after) :
    0 < (decl d).code.length := by
  cases d <;>
    simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
      asyncFunctionFragment, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero] <;> omega

private theorem vor_head (tail : KostenRestZeile) {ticks : Nat} (h : 0 < ticks) :
    (tail.vor ticks)[0]? = some (tail.zahle ticks) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Nat.sub_zero]

private theorem declRestProfil_firstRow {before mid : Scope} (d : Decl before mid)
    (table : KostenTabelle) (pc : Nat) (cont : KostenRestZeile) (noPaesse : cont.paesse = [])
    {left : List (Option KostenRestOrt)}
    (eqn : declRestProfil (some table) pc cont d = some left) :
    ∃ place, left[0]? = some (some place) ∧ place.name = none ∧
      place.zeile.wert (fun _ => none) = schaetzeDekl d + cont.fest :=
  match d with
  | Decl.function name ordinary parameters result valid decreases body distinct returns effects => by
      change (funktionRestProfil (some table) (pc + 1) decreases body).bind
        (fun frows => some (some ⟨none, cont.zahle 1⟩ ::
          frows.map (Option.map (KostenRestOrt.mk (some name))))) = some left at eqn
      cases hf : funktionRestProfil (some table) (pc + 1) decreases body with
      | none =>
        simp only [hf, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at eqn
      | some frows =>
        simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at eqn
        subst left
        refine ⟨⟨none, cont.zahle 1⟩, ?_, rfl, ?_⟩
        · simp only [List.getElem?_cons_zero]
        · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
            List.sum_nil, Nat.add_zero, schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
          rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
  | Decl.constant name ordinary written valid value staticValue fits => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos := decl_code_pos (Decl.constant name ordinary written valid value staticValue fits)
      refine ⟨⟨none, cont.zahle (decl (Decl.constant name ordinary written valid value staticValue fits)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
  | Decl.record exported name fields valid distinct => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos := decl_code_pos (Decl.record exported name fields valid distinct)
      refine ⟨⟨none, cont.zahle (decl (Decl.record exported name fields valid distinct)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
  | Decl.tagged exported name first tail valid distinct => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos := decl_code_pos (Decl.tagged exported name first tail valid distinct)
      refine ⟨⟨none, cont.zahle (decl (Decl.tagged exported name first tail valid distinct)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
  | Decl.table item => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos := decl_code_pos (Decl.table item)
      refine ⟨⟨none, cont.zahle (decl (Decl.table item)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
  | Decl.effectGroup item => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos := decl_code_pos (Decl.effectGroup item)
      refine ⟨⟨none, cont.zahle (decl (Decl.effectGroup item)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
  | Decl.environment name abi row secret => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos : 0 < (decl (Decl.environment name abi row secret : Decl before before)).code.length := by
        simp only [decl, Fragment.einzel, Fragment.mitScope_code, List.length_cons, List.length_nil]
        omega
      refine ⟨⟨none, cont.zahle (decl (Decl.environment name abi row secret : Decl before before)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
  | Decl.asyncFunction args => by
      simp only [declRestProfil] at eqn
      change some (_ : List (Option KostenRestOrt)) = some left at eqn
      cases eqn
      have hpos := decl_code_pos (Decl.asyncFunction args)
      refine ⟨⟨none, cont.zahle (decl (Decl.asyncFunction args)).code.length⟩, ?_, rfl, ?_⟩
      · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
      · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
          List.sum_nil, Nat.add_zero, schaetzeDekl]
        rw [noPaesse, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [fragmentKosten_laenge]
private theorem unitBodyRestProfil_first {before mid after : Scope}
    (first : Decl before mid) (rest : UnitBody mid after)
    {table : KostenTabelle} {pc dispatch : Nat} {rows : List (Option KostenRestOrt)}
    (computed : unitBodyRestProfil (some table) pc dispatch (UnitBody.step first rest) = some rows) :
    ∃ place, rows[0]? = some (some place) ∧ place.name = none ∧
      place.zeile.wert (fun _ => none) = summeDeklarationen (UnitBody.step first rest) + dispatch := by
  let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
  dsimp only [unitBodyRestProfil, cont] at computed ⊢
  cases h₁ : declRestProfil (some table) pc cont first with
  | none =>
    rw [h₁] at computed
    simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at computed
  | some left =>
    dsimp only [cont] at h₁
    obtain ⟨place, head, placeName, placeValue⟩ :=
      declRestProfil_firstRow first table pc cont (by rfl) h₁
    have hlen : 0 < left.length := by
      cases left with
      | nil => simp only [List.getElem?_nil] at head; cases head
      | cons l ls => simp only [List.length_cons, Nat.succ_pos]
    simp only [h₁, Option.bind_eq_bind, Option.bind_some] at computed
    cases h₂ : unitBodyRestProfil (some table) (pc + left.length) dispatch rest with
    | none => simp only [h₂, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at computed
    | some right =>
      simp only [h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at computed
      have rowsEq : rows = left ++ right := computed.symm
      subst rows
      rw [List.getElem?_append_left hlen]
      refine ⟨place, head, placeName, ?_⟩
      rw [placeValue]
      dsimp only [cont, summeDeklarationen]
      omega

end Gabbro.Core.Beobachtung
