module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.ProfilDefiniert

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem basisTabelle_namen (kerne : List (Identifier × FunktionsKern)) :
    (kerne.map (fun row => (row.1, row.2.prologKosten))).map Prod.fst =
      kerne.map Prod.fst := by
  induction kerne with
  | nil => rfl
  | cons row rows ih => simp only [List.map_cons, ih]

theorem volleAufrufEbenen_namen {kerne : List (Identifier × FunktionsKern)} {basis table : KostenTabelle} {n : Nat}
    (basisNames : basis.map Prod.fst = kerne.map Prod.fst)
    (computed : volleAufrufEbenen kerne n basis = some table) :
    table.map Prod.fst = kerne.map Prod.fst := by
  cases n with
  | zero =>
    exact (congrArg (fun t : KostenTabelle => t.map Prod.fst) (Option.some.inj computed)).symm.trans
      basisNames
  | succ n =>
    dsimp only [volleAufrufEbenen] at computed
    cases layer : schaetzeAufrufebene kerne basis with
    | none => simp only [layer, Option.bind_eq_bind, Option.bind_none] at computed; cases computed
    | some mid =>
      simp only [layer, Option.bind_some] at computed
      exact volleAufrufEbenen_namen (schaetzeAufrufebene_namen layer) computed

theorem volleAufrufEbenen_vorher {kerne : List (Identifier × FunktionsKern)}
    {basis table : KostenTabelle} :
    ∀ n, volleAufrufEbenen kerne (n + 1) basis = some table →
      ∃ mid, volleAufrufEbenen kerne n basis = some mid
  | 0, _ => ⟨basis, rfl⟩
  | n + 1, computed => by
    dsimp only [volleAufrufEbenen] at computed ⊢
    cases layer : schaetzeAufrufebene kerne basis with
    | none => simp only [layer, Option.bind_eq_bind, Option.bind_none] at computed; cases computed
    | some first =>
      simp only [layer, Option.bind_some] at computed
      obtain ⟨mid, hmid⟩ := volleAufrufEbenen_vorher (kerne := kerne) (basis := first) n computed
      exact ⟨mid, hmid⟩

theorem volleAufrufEbenen_erste {kerne : List (Identifier × FunktionsKern)} {basis table : KostenTabelle} {n : Nat}
    (computed : volleAufrufEbenen kerne (n + 1) basis = some table) :
    ∃ first, schaetzeAufrufebene kerne basis = some first := by
  dsimp only [volleAufrufEbenen] at computed
  cases layer : schaetzeAufrufebene kerne basis with
  | none => simp only [layer, Option.bind_eq_bind, Option.bind_none] at computed; cases computed
  | some first => exact ⟨first, rfl⟩

theorem schaetzeAufrufebene_erfolg {kerne : List (Identifier × FunktionsKern)} {inner outer : KostenTabelle}
    (computed : schaetzeAufrufebene kerne inner = some outer) :
    ∀ entry, entry ∈ kerne →
      ∃ cost, schaetzeBracedBlock
        (fun callee site => (inner.lookup callee).map (site + ·)) entry.2.koerper.2.2 = some cost := by
  let f := fun (row : Identifier × FunktionsKern) => do
    let ticks ← schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
      row.2.koerper.2.2
    pure (row.1, row.2.prologKosten + ticks + befehlKosten .rueckVoid)
  induction kerne generalizing outer with
  | nil => intro entry mem; cases mem
  | cons row rows ih =>
    intro entry mem
    change (row :: rows).mapM f = some outer at computed
    rw [List.mapM_cons] at computed
    cases hfirst : f row with
    | none => simp only [hfirst, Option.bind_eq_bind, Option.bind_none] at computed; cases computed
    | some firstRow =>
      cases hrest : rows.mapM f with
      | none =>
        simp only [hfirst, hrest, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at computed
        cases computed
      | some restRows =>
        simp only [hfirst, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at computed
        cases mem with
        | head =>
          dsimp only [f] at hfirst
          cases hb : schaetzeBracedBlock
              (fun callee site => (inner.lookup callee).map (site + ·)) row.2.koerper.2.2 with
          | none => simp only [hb, Option.bind_eq_bind, Option.bind_none] at hfirst; cases hfirst
          | some cost => exact ⟨cost, rfl⟩
        | tail _ mem =>
          exact ih (by change rows.mapM f = some restRows; exact hrest) entry mem


theorem funktionsKerne_step_subset {before mid after} (first : Decl before mid)
    (rest : UnitBody mid after) :
    ∀ entry, entry ∈ funktionsKerne rest → entry ∈ funktionsKerne (UnitBody.step first rest) := by
  intro entry mem
  cases first with
  | function name ordinary parameters result valid decreases body distinct returns effects _ =>
    simp only [funktionsKerne, List.mem_cons]
    exact Or.inr mem
  | constant name ordinary written valid value static fits =>
    simpa only [funktionsKerne] using mem
  | record exported name fields valid distinct =>
    simpa only [funktionsKerne] using mem
  | tagged exported name first' tail valid distinct =>
    simpa only [funktionsKerne] using mem
  | table item =>
    simpa only [funktionsKerne] using mem
  | effectGroup item =>
    simpa only [funktionsKerne] using mem
  | environment name abi row secret =>
    simpa only [funktionsKerne] using mem
  | asyncFunction args =>
    simpa only [funktionsKerne] using mem

theorem funktionRestProfil_erfolg {inner : Option KostenTabelle} {pc : Nat}
    {measure : Option (Measure scope)} {body : BracedBlock result scope}
    (computed : ∀ table, inner = some table →
      ∃ cost, schaetzeBracedBlock (fun callee site => (table.lookup callee).map (site + ·))
        body = some cost) :
    ∃ rows, funktionRestProfil inner pc measure body = some rows := by
  cases inner with
  | none =>
    exact ⟨((⟨0, []⟩ : KostenRestZeile).vor (measurePrologue measure).code.length).map some ++
      List.replicate ((bracedBlock body).code.length + 1) none, by rfl⟩
  | some table =>
    obtain ⟨cost, computed⟩ := computed table rfl
    obtain ⟨rows, hrows⟩ := bracedRestProfil_erfolg
      (oracle := fun callee site => (table.lookup callee).map (site + ·))
      (pc := pc + (measurePrologue measure).code.length) (tail := (⟨1, []⟩ : KostenRestZeile))
      (body := body) computed
    refine ⟨(((⟨1, []⟩ : KostenRestZeile).zahle cost).vor
      (measurePrologue measure).code.length ++ rows ++ [(⟨1, []⟩ : KostenRestZeile)]).map some, ?_⟩
    unfold funktionRestProfil
    dsimp only
    rw [computed, hrows]
    rfl

theorem unitBodyRestProfil_erfolg {before after : Scope} (inner : Option KostenTabelle)
    (pc dispatch : Nat) (body : UnitBody before after)
    (finite : ∀ table, inner = some table → ∀ entry, entry ∈ funktionsKerne body →
      ∃ cost, schaetzeBracedBlock (fun callee site => (table.lookup callee).map (site + ·))
        entry.2.koerper.2.2 = some cost) :
    ∃ rows, unitBodyRestProfil inner pc dispatch body = some rows := by
  induction body generalizing pc with
  | done => exact ⟨[], rfl⟩
  | step first rest ih =>
    let cont : KostenRestZeile := ⟨summeDeklarationen rest + dispatch, []⟩
    have firstRows : ∃ left, declRestProfil inner pc cont first = some left := by
      cases first with
      | function name ordinary params result valid decreases fbody distinct returns effects =>
        obtain ⟨frows, hfrows⟩ := funktionRestProfil_erfolg
          (inner := inner) (pc := pc + 1) (measure := decreases) (body := fbody) (by
            intro table hinner
            exact finite table hinner (name, ⟨⟨_, _, fbody⟩, decreases⟩) (by
              simp only [funktionsKerne, List.mem_cons_self]))
        refine ⟨some ⟨none, cont.zahle 1⟩ :: frows.map (Option.map (KostenRestOrt.mk (some name))), ?_⟩
        dsimp only [declRestProfil]
        rw [hfrows]
        rfl
      | constant _ _ _ _ _ _ _ => exact ⟨_, rfl⟩
      | record _ _ _ _ _ => exact ⟨_, rfl⟩
      | tagged _ _ _ _ _ _ => exact ⟨_, rfl⟩
      | table _ => exact ⟨_, rfl⟩
      | effectGroup _ => exact ⟨_, rfl⟩
      | environment _ _ _ _ => exact ⟨_, rfl⟩
      | asyncFunction _ => exact ⟨_, rfl⟩
    obtain ⟨left, hleft⟩ := firstRows
    have restFinite : ∀ table, inner = some table → ∀ entry, entry ∈ funktionsKerne rest →
        ∃ cost, schaetzeBracedBlock (fun callee site => (table.lookup callee).map (site + ·))
          entry.2.koerper.2.2 = some cost := by
      intro table hinner entry mem
      exact finite table hinner entry (funktionsKerne_step_subset first rest entry mem)
    obtain ⟨right, hright⟩ := ih (pc + left.length) restFinite
    refine ⟨left ++ right, ?_⟩
    dsimp only [unitBodyRestProfil, cont] at hleft hright ⊢
    simp only [hleft, hright, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem unitRestProfil_erfolg {u : Ast.Unit} {depth : Nat} {table : KostenTabelle}
    (computed : kostenEbene u depth = some table)
    (callee : table.lookup mainName = some main) :
    ∃ rows, unitRestProfil u depth = some rows := by
  let kerne := funktionsKerne u.2
  let basis := kerne.map (fun row => (row.1, row.2.prologKosten))
  have clean : unitHasAsyncLoop u.2 = false := by
    have probed := computed
    unfold kostenEbene at probed
    dsimp only at probed
    split at probed
    · rename_i hasLoop
      cases probed
    · rename_i h
      exact Bool.eq_false_iff.mpr h
  have computedFull : volleAufrufEbenen kerne depth basis = some table := by
    have probed := computed
    unfold kostenEbene at probed
    dsimp only at probed
    simpa only [clean, Bool.false_eq_true, if_false] using probed
  cases depth with
  | zero =>
    have body : ∃ rows, unitBodyRestProfil none 0 (1 + main + 1) u.2 = some rows := by
      apply unitBodyRestProfil_erfolg none 0 (1 + main + 1) u.2
      intro table hnone
      cases hnone
    obtain ⟨rows, hrows⟩ := body
    refine ⟨rows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩], ?_⟩
    unfold unitRestProfil
    dsimp only
    simp only [computed, callee, hrows, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | succ n =>
    obtain ⟨first, hfirst⟩ := volleAufrufEbenen_erste computedFull
    have basisNames : basis.map Prod.fst = kerne.map Prod.fst := basisTabelle_namen kerne
    obtain ⟨mid, hmid⟩ := volleAufrufEbenen_vorher (kerne := kerne) (basis := basis)
      (table := table) n computedFull
    have hlow : kostenEbene u n = some mid := by
      unfold kostenEbene
      dsimp only
      simp only [clean, Bool.false_eq_true, if_false]
      exact hmid
    have lowerNames : mid.map Prod.fst = kerne.map Prod.fst :=
      volleAufrufEbenen_namen basisNames hmid
    have entrySuccess : ∀ entry, entry ∈ kerne →
        ∃ cost, schaetzeBracedBlock (fun callee site => (mid.lookup callee).map (site + ·))
          entry.2.koerper.2.2 = some cost := by
      intro entry mem
      obtain ⟨c, hc⟩ := schaetzeAufrufebene_erfolg hfirst entry mem
      obtain ⟨c', hc'⟩ := option_isSome_exists
        (schaetzeBracedBlock_isSome_erhaelt (tabellenOracle_traegt
          (basisNames.trans lowerNames.symm)) entry.2.koerper.2.2 (by rw [hc]; rfl))
      exact ⟨c', hc'⟩
    have body : ∃ rows, unitBodyRestProfil (some mid) 0 (1 + main + 1) u.2 = some rows := by
      apply unitBodyRestProfil_erfolg (some mid) 0 (1 + main + 1) u.2
      intro table ht
      cases ht
      exact entrySuccess
    obtain ⟨rows, hrows⟩ := body
    refine ⟨rows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩], ?_⟩
    unfold unitRestProfil
    dsimp only
    simp only [computed, callee, hlow, hrows, Option.map_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

end Gabbro.Core.Beobachtung
