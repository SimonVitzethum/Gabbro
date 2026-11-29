module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.NeustartProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem volleAufrufEbenen_letzte {kerne : List (Identifier × FunktionsKern)}
    {n : Nat} {inner out : KostenTabelle}
    (h : volleAufrufEbenen kerne (n + 1) inner = some out) :
    ∃ mid, volleAufrufEbenen kerne n inner = some mid ∧
      schaetzeAufrufebene kerne mid = some out := by
  induction n generalizing inner with
  | zero =>
    cases hl : schaetzeAufrufebene kerne inner with
    | none => simp only [volleAufrufEbenen, hl, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some m =>
      refine ⟨inner, rfl, ?_⟩
      simpa only [hl, volleAufrufEbenen, Option.bind_eq_bind, Option.bind_some] using h
  | succ n ih =>
    simp only [volleAufrufEbenen] at h
    cases layer : schaetzeAufrufebene kerne inner with
    | none => simp only [layer, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some mid =>
      simp only [layer, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨mid2, vorlauf, last⟩ := ih h
      refine ⟨mid2, ?_, last⟩
      simp only [volleAufrufEbenen, layer, Option.bind_eq_bind, Option.bind_some]
      exact vorlauf

private theorem schaetzeAufrufebene_finite {kerne : List (Identifier × FunktionsKern)}
    {mid derived : KostenTabelle}
    (layer : schaetzeAufrufebene kerne mid = some derived)
    {name : Identifier} {kern : FunktionsKern} (member : (name, kern) ∈ kerne) :
    ∃ b, schaetzeBracedBlock (fun callee site => (mid.lookup callee).map (site + ·))
      kern.koerper.2.2 = some b := by
  let oracle := fun callee site => (mid.lookup callee).map (site + ·)
  let f := fun x : Identifier × FunktionsKern =>
    do let body ← schaetzeBracedBlock oracle x.2.koerper.2.2
       some (x.1, x.2.prologKosten + body + befehlKosten .rueckVoid)
  change kerne.mapM f = some derived at layer
  induction kerne generalizing derived with
  | nil => cases member
  | cons entry rest ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | memRest
    · rw [List.mapM_cons] at layer
      cases hb : schaetzeBracedBlock oracle kern.koerper.2.2 with
      | none =>
        simp only [f, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at layer
      | some _ => exact ⟨_, rfl⟩
    · rw [List.mapM_cons] at layer
      rcases entry with ⟨name', kern'⟩
      cases hb : schaetzeBracedBlock oracle kern'.koerper.2.2 with
      | none =>
        simp only [f, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at layer
      | some b =>
        simp only [f, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at layer
        change (rest.mapM f).bind
          (fun rows => some ((name', kern'.prologKosten + b + befehlKosten .rueckVoid) :: rows)) =
            some derived at layer
        cases hrest : List.mapM f rest with
        | none =>
          rw [hrest] at layer
          cases layer
        | some _ => exact ih memRest hrest


private theorem unitBodyRestProfil_erfolg {before after} (body : UnitBody before after)
    (table : KostenTabelle) (pc dispatch : Nat)
    (allFinite : ∀ name kern, (name, kern) ∈ funktionsKerne body →
      ∃ b, schaetzeBracedBlock (fun callee site => (table.lookup callee).map (site + ·))
        kern.koerper.2.2 = some b) :
    ∃ rows, unitBodyRestProfil (some table) pc dispatch body = some rows := by
  induction body generalizing pc dispatch with
  | done => exact ⟨[], rfl⟩
  | step first rest ih =>
    let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
    have hfirst : ∃ left, declRestProfil (some table) pc cont first = some left := by
      match first with
    | .function name ordinary parameters result valid decreases fbody distinct returns effects =>
        have found : (name, ⟨⟨_, _, fbody⟩, decreases⟩) ∈ funktionsKerne
            (.step (.function name ordinary parameters result valid decreases fbody distinct returns effects) rest) := by
          simp only [funktionsKerne, List.mem_cons_self]
        obtain ⟨b, hb⟩ := allFinite name ⟨⟨_, _, fbody⟩, decreases⟩ found
        obtain ⟨rows, hrows⟩ := bracedRestProfil_erfolg
          (oracle := fun callee site => (table.lookup callee).map (site + ·))
          (pc := pc + 1 + (measurePrologue decreases).code.length) (tail := ⟨1, []⟩)
          (body := fbody) hb
        refine ⟨some ⟨none, cont.zahle 1⟩ :: rows.map (Option.map (KostenRestOrt.mk (some name))), ?_⟩
        unfold declRestProfil funktionRestProfil
        dsimp only
        rw [hb, hrows]
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | d =>
        cases d <;> exact ⟨(cont.vor (decl d).code.length).map (fun row => some ⟨none, row⟩), by
          simp only [declRestProfil]⟩
    obtain ⟨left, hleft⟩ := hfirst
    have restFinite : ∀ name kern, (name, kern) ∈ funktionsKerne rest →
        ∃ b, schaetzeBracedBlock (fun callee site => (table.lookup callee).map (site + ·))
          kern.koerper.2.2 = some b := by
      intro name kern mem
      exact allFinite name kern (by simp only [funktionsKerne, List.mem_cons]; exact Or.inr mem)
    obtain ⟨right, hright⟩ := ih (pc + left.length) dispatch restFinite
    refine ⟨left ++ right, ?_⟩
    dsimp only [unitBodyRestProfil, cont] at hleft hright ⊢
    simp only [hleft, hright, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem decl_code_pos {before after} (d : Decl before after) : 0 < (decl d).code.length := by
  cases d <;>
    simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
      asyncFunctionFragment, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero] <;> omega

private theorem vor_head (tail : KostenRestZeile) {ticks : Nat} (h : 0 < ticks) :
    (tail.vor ticks)[0]? = some (tail.zahle ticks) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Nat.sub_zero]

private theorem unitBodyRestProfil_first {before after} (body : UnitBody before after)
    {table : KostenTabelle} {pc dispatch : Nat} {rows : List (Option KostenRestOrt)}
    (computed : unitBodyRestProfil (some table) pc dispatch body = some rows) :
    body ≠ (UnitBody.done : UnitBody before after) →
    ∃ place, rows[0]? = some (some place) ∧ place.name = none ∧
      place.zeile.wert (fun _ => none) = summeDeklarationen body + dispatch := by
  intro hdone
  cases body with
  | done => exact False.elim (hdone rfl)
  | step first rest =>
    let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
    dsimp only [unitBodyRestProfil, cont] at computed
    cases hfirst : declRestProfil (some table) pc cont first with
    | none => simp only [hfirst, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at computed
    | some left =>
      cases hrest : unitBodyRestProfil (some table) (pc + left.length) dispatch rest with
      | none => simp only [hfirst, hrest, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at computed
      | some right =>
        simp only [hfirst, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at computed
        subst rows
        match first with
        | .function name ordinary parameters result valid decreases fbody distinct returns effects =>
          cases hfunk : funktionRestProfil (some table) (pc + 1) decreases fbody with
          | none => simp only [declRestProfil, hfunk, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at hfirst
          | some frows =>
            have hleftEq : left = some ⟨none, cont.zahle 1⟩ ::
                frows.map (Option.map (KostenRestOrt.mk (some name))) := by
              simpa only [declRestProfil, hfunk, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def] using hfirst
            subst left
            refine ⟨⟨none, cont.zahle 1⟩, ?_, rfl, ?_⟩
            · simp only [List.cons_append, List.getElem?_cons_zero]
            · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
                List.sum_nil, Nat.add_zero, schaetzeDekl, Wirkungsklasse.kostenZeile_kosten]
              dsimp only [cont]
              omega
        | d =>
          cases d
          all_goals
            have hleftEq : left = (cont.vor (decl d).code.length).map
                (fun row => some ⟨none, row⟩) := by
              simpa only [declRestProfil] using hfirst
          subst left
          have hpos := decl_code_pos d
          refine ⟨⟨none, cont.zahle (decl d).code.length⟩, ?_, rfl, ?_⟩
          · simp only [List.getElem?_map, vor_head cont hpos, Option.map_some]
          · simp only [KostenRestZeile.zahle, KostenRestZeile.wert, List.map_nil,
              List.sum_nil, Nat.add_zero]
            simp only [schaetzeDekl]
            rw [fragmentKosten_laenge]
            dsimp only [cont]
            omega

private theorem foldl_kosten_nichtkleiner (l : List (Identifier × FunktionsKern)) (start : Nat) :
    start ≤ l.foldl (fun acc (_, kern) => acc + kern.aktivierungen) start := by
  induction l generalizing start with
  | nil => exact Nat.le_refl start
  | cons e rest ih =>
    simp only [List.foldl_cons]
    exact (Nat.le_add_right start e.2.aktivierungen).trans (ih (start + e.2.aktivierungen))

private theorem kostenTiefe_pos {u : Ast.Unit} {z tab} {E : Nat}
    (estimate : schaetzeEinheit z tab u = some E) : 0 < kostenTiefe u := by
  obtain ⟨derived, entry, computed, ent, _, _⟩ := schaetzeEinheit_teilgrenzen estimate
  have hkerne : funktionsKerne u.2 ≠ [] := by
    intro hnil
    unfold berechneKostenTabelle at computed
    dsimp only at computed
    rw [hnil] at computed
    simp only [List.map_nil, List.nodup_nil, if_true, List.foldl_nil,
      schaetzeEbenen, Option.pure_def, Option.some.injEq] at computed
    subst derived
    simp only [schaetzeEintritt, KostenTabelle.lookup, List.find?_nil, Option.map_none,
      Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at ent
  unfold kostenTiefe
  cases hk : funktionsKerne u.2 with
  | nil => exact False.elim (hkerne hk)
  | cons e rest =>
    simp only [hk, List.foldl_cons, Nat.zero_add]
    have he : 0 < e.2.aktivierungen := by
      simp only [FunktionsKern.aktivierungen]
      omega
    have hle := foldl_kosten_nichtkleiner rest e.2.aktivierungen
    exact lt_of_lt_of_le he hle

end Gabbro.Core.Beobachtung
