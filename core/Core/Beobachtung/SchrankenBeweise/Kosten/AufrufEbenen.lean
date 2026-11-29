module

public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast

private theorem mapM_namen (f : Identifier × FunktionsKern → Option (Identifier × Nat))
    (keeps : ∀ a b, f a = some b → b.1 = a.1)
    {source : List (Identifier × FunktionsKern)} {out : KostenTabelle}
    (mapped : source.mapM f = some out) : out.map Prod.fst = source.map Prod.fst := by
  induction source generalizing out with
  | nil =>
    change some [] = some out at mapped
    cases mapped
    rfl
  | cons head tail ih =>
    rw [List.mapM_cons] at mapped
    cases first : f head with
    | none =>
      simp only [first, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at mapped
    | some row =>
      cases rest : tail.mapM f with
      | none =>
        simp only [first, rest, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          reduceCtorEq] at mapped
      | some rows =>
        simp only [first, rest, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at mapped
        subst out
        simp only [List.map_cons, keeps head row first, ih rest]

/-- Each successful layer preserves the order and names of the declaration table. -/
theorem schaetzeAufrufebene_namen {kerne : List (Identifier × FunktionsKern)}
    {inner outer : KostenTabelle} (computed : schaetzeAufrufebene kerne inner = some outer) :
    outer.map Prod.fst = kerne.map Prod.fst := by
  apply mapM_namen _ _ computed
  rintro ⟨name, kern⟩ row h
  cases body : schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
      kern.koerper.2.2 with
  | none =>
    simp only [body, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some ticks =>
    simp only [body, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    exact (congrArg Prod.fst h).symm

private theorem tabelle_eq {left right : KostenTabelle}
    (namen : left.map Prod.fst = right.map Prod.fst)
    (kosten : left.map Prod.snd = right.map Prod.snd) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons row rest => cases namen
  | cons row rows ih =>
    cases right with
    | nil => cases namen
    | cons other others =>
      obtain ⟨headName, restNames⟩ := List.cons.inj namen
      obtain ⟨headCost, restCosts⟩ := List.cons.inj kosten
      rw [Prod.ext headName headCost, ih restNames restCosts]

/-- A stage can stop early only when the table is a fixed point of the layer
    computation. The comparison of numeric columns suffices because the
    name column is already determined by the source declarations. -/
theorem schaetzeAufrufebene_fixpunkt {kerne : List (Identifier × FunktionsKern)}
    {inner outer : KostenTabelle} (names : inner.map Prod.fst = kerne.map Prod.fst)
    (layer : schaetzeAufrufebene kerne inner = some outer)
    (values : outer.map Prod.snd = inner.map Prod.snd) : outer = inner :=
  tabelle_eq ((schaetzeAufrufebene_namen layer).trans names.symm) values

/-- The full depth recurrence used in proofs by induction on activations. -/
def volleAufrufEbenen (kerne : List (Identifier × FunktionsKern)) :
    Nat → KostenTabelle → Option KostenTabelle
  | 0, inner => some inner
  | n + 1, inner => (schaetzeAufrufebene kerne inner).bind (volleAufrufEbenen kerne n)

private theorem volleAufrufEbenen_stabil (stable : schaetzeAufrufebene kerne inner = some inner)
    (n : Nat) : volleAufrufEbenen kerne n inner = some inner := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [volleAufrufEbenen, stable, Option.bind_some, ih]

/-- The estimator's early exit has the same result as computing every layer. -/
theorem schaetzeEbenen_eq_volleAufrufEbenen (kerne : List (Identifier × FunktionsKern))
    (n : Nat) (inner : KostenTabelle) (names : inner.map Prod.fst = kerne.map Prod.fst) :
    schaetzeEbenen kerne n inner = volleAufrufEbenen kerne n inner := by
  induction n generalizing inner with
  | zero => rfl
  | succ n ih =>
    cases layer : schaetzeAufrufebene kerne inner with
    | none =>
      simp only [schaetzeEbenen, volleAufrufEbenen, layer, Option.bind_eq_bind, Option.bind_none]
    | some outer =>
      simp only [schaetzeEbenen, volleAufrufEbenen, layer, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i same
        have equal := schaetzeAufrufebene_fixpunkt names layer (beq_iff_eq.mp same)
        subst outer
        exact (volleAufrufEbenen_stabil layer n).symm
      · exact ih outer (schaetzeAufrufebene_namen layer)

private theorem namen_prolog (kerne : List (Identifier × FunktionsKern)) :
    (kerne.map (fun (name, kern) => (name, kern.prologKosten))).map Prod.fst =
      kerne.map Prod.fst := by
  induction kerne with
  | nil => rfl
  | cons row rest ih =>
    cases row
    simp only [List.map_cons, ih]

/-- The derived table starts with the prologue-only layer and computes the
    full activation depth, even when the implementation returns early. -/
theorem berechneKostenTabelle_eq_volleAufrufEbenen {u : Ast.Unit} {table : KostenTabelle}
    (computed : berechneKostenTabelle u = some table) :
    let kerne := funktionsKerne u.2
    let depth := kerne.foldl (fun acc (_, kern) => acc + kern.aktivierungen) 0
    let prolog := kerne.map (fun (name, kern) => (name, kern.prologKosten))
    (kerne.map (fun entry => entry.1.val)).Nodup ∧
      volleAufrufEbenen kerne depth prolog = some table := by
  unfold berechneKostenTabelle at computed
  dsimp only at computed ⊢
  split at computed
  · rename_i hasLoop
    cases computed
  · split at computed
    · rename_i unique
      exact ⟨unique, (schaetzeEbenen_eq_volleAufrufEbenen _ _ _ (namen_prolog _)).symm.trans computed⟩
    · cases computed


private theorem mapM_lookup {α : Type} (f : α → Option Nat) (name : Identifier)
    {source : List (Identifier × α)} {out : KostenTabelle}
    (computed : source.mapM (fun (id, a) => (f a).map (id, ·)) = some out) :
    out.lookup name = ((source.find? (fun p => p.1.val == name.val)).map Prod.snd).bind f := by
  induction source generalizing out with
  | nil =>
    change some [] = some out at computed
    cases computed
    rfl
  | cons head tail ih =>
    obtain ⟨id, a⟩ := head
    rw [List.mapM_cons] at computed
    cases cost : f a with
    | none =>
      simp only [cost, Option.map_none, Option.bind_eq_bind, Option.bind_none, reduceCtorEq]
        at computed
    | some ticks =>
      cases rest : tail.mapM (fun (id, a) => (f a).map (id, ·)) with
      | none =>
        simp only [cost, rest, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Option.bind_none, reduceCtorEq] at computed
      | some rows =>
        simp only [cost, rest, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at computed
        subst out
        simp only [KostenTabelle.lookup, List.find?_cons]
        split
        · simp only [Option.map_some, Option.bind_some, cost]
        · exact ih rest

private theorem funktionsKerne_lookup (body : UnitBody before after) (name : Identifier) :
    ((funktionsKerne body).find? (fun p => p.1.val == name.val)).map Prod.snd =
      findeKern body name := by
  induction body with
  | done => rfl
  | step first rest ih =>
    cases first <;> simp only [funktionsKerne, findeKern, ih]
    case function =>
      simp only [List.find?_cons]
      split
      · rename_i same
        simp only [if_pos same, Option.map_some]
      · rename_i different
        simpa only [different, Bool.false_eq_true, if_false] using ih

/-- Before any body can run, lookup charges only the source prologue. -/
theorem prologTabelle_lookup (u : Ast.Unit) (name : Identifier) :
    KostenTabelle.lookup ((funktionsKerne u.2).map (fun (id, kern) => (id, kern.prologKosten))) name =
      (findeKern u.2 name).map FunktionsKern.prologKosten := by
  rw [← funktionsKerne_lookup u.2 name]
  unfold KostenTabelle.lookup
  rw [List.find?_map]
  change ((List.find? (fun p => p.1.val == name.val) (funktionsKerne u.2)).map
    (fun (id, kern) => (id, kern.prologKosten))).map Prod.snd = _
  cases (funktionsKerne u.2).find? (fun p => p.1.val == name.val) <;> rfl

/-- The call oracle at the next depth spends exactly the callee's prologue,
    estimated body and implicit return. Missing source declarations give no entry. -/
theorem schaetzeAufrufebene_lookup {u : Ast.Unit} {inner outer : KostenTabelle}
    (computed : schaetzeAufrufebene (funktionsKerne u.2) inner = some outer)
    (name : Identifier) :
    outer.lookup name = (findeKern u.2 name).bind fun kern =>
      (schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
        kern.koerper.2.2).map (fun ticks => kern.prologKosten + ticks + befehlKosten .rueckVoid) := by
  let f (kern : FunktionsKern) :=
    (schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
      kern.koerper.2.2).map (fun ticks => kern.prologKosten + ticks + befehlKosten .rueckVoid)
  have same (row : Identifier × FunktionsKern) :
      (do
        let ticks ← schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
          row.2.koerper.2.2
        pure (row.1, row.2.prologKosten + ticks + befehlKosten .rueckVoid)) =
        (f row.2).map (row.1, ·) := by
    cases cost : schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
        row.2.koerper.2.2 <;>
      simp only [f, cost, Option.map_none, Option.map_some, Option.bind_eq_bind,
        Option.bind_none, Option.bind_some, Option.pure_def]
  have mapped : (funktionsKerne u.2).mapM (fun (id, kern) => (f kern).map (id, ·)) =
      some outer := by
    unfold schaetzeAufrufebene at computed
    have functions :
        (fun (row : Identifier × FunktionsKern) => do
          let ticks ← schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
            row.2.koerper.2.2
          pure (row.1, row.2.prologKosten + ticks + befehlKosten .rueckVoid)) =
        (fun (id, kern) => (f kern).map (id, ·)) := by
      funext row
      rcases row with ⟨id, kern⟩
      exact same ⟨id, kern⟩
    change (funktionsKerne u.2).mapM (fun row => do
      let ticks ← schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
        row.2.koerper.2.2
      pure (row.1, row.2.prologKosten + ticks + befehlKosten .rueckVoid)) = some outer at computed
    rw [functions] at computed
    exact computed
  change outer.lookup name = (findeKern u.2 name).bind f
  exact (mapM_lookup f name mapped).trans (congrArg (·.bind f) (funktionsKerne_lookup u.2 name))

/-- An unrolled computation splits off any number of initially computed layers. -/
theorem volleAufrufEbenen_add (kerne : List (Identifier × FunktionsKern))
    (n m : Nat) (inner : KostenTabelle) :
    volleAufrufEbenen kerne (n + m) inner =
      (volleAufrufEbenen kerne n inner).bind (volleAufrufEbenen kerne m) := by
  induction n generalizing inner with
  | zero => simp only [Nat.zero_add, volleAufrufEbenen, Option.bind_some]
  | succ n ih =>
    rw [Nat.succ_add]
    cases layer : schaetzeAufrufebene kerne inner with
    | none => simp only [volleAufrufEbenen, layer, Option.bind_none]
    | some next => simp only [volleAufrufEbenen, layer, Option.bind_some, ih]

private theorem tabelle_obergrenze (table : KostenTabelle) (initial : Nat) :
    (initial ≤ table.foldl (fun acc (_, cost) => max acc cost) initial) ∧
      ∀ row ∈ table, row.2 ≤ table.foldl (fun acc (_, cost) => max acc cost) initial := by
  induction table generalizing initial with
  | nil =>
    exact ⟨Nat.le_refl _, fun row mem => (List.not_mem_nil mem).elim⟩
  | cons row rows ih =>
    obtain ⟨name, ticks⟩ := row
    rw [List.foldl_cons]
    obtain ⟨first, rest⟩ := ih (max initial ticks)
    refine ⟨(Nat.le_max_left _ _).trans first, ?_⟩
    intro entry member
    rcases List.mem_cons.mp member with rfl | tail
    · exact (Nat.le_max_right _ _).trans first
    · exact rest entry tail

/-- A successful estimate bounds both the loader budget and every available
    function budget in the derived table. -/
theorem schaetzeEinheit_teilgrenzen {u : Ast.Unit} {z : Semantik.Wirkungsklasse → Semantik.KlassenKostenzeile}
    {tab : KostenTabelle} {E : Nat} (estimated : schaetzeEinheit z tab u = some E) :
    ∃ derived entry, berechneKostenTabelle u = some derived ∧
      schaetzeEintritt derived u = some entry ∧ entry ≤ E ∧
      ∀ name ticks, derived.lookup name = some ticks → ticks ≤ E := by
  unfold schaetzeEinheit at estimated
  split at estimated
  · cases computed : berechneKostenTabelle u with
    | none =>
      simp only [computed, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at estimated
    | some derived =>
      simp only [computed, Option.bind_eq_bind, Option.bind_some] at estimated
      split at estimated
      · cases entry : schaetzeEintritt derived u with
        | none => simp only [entry, Option.bind_none, reduceCtorEq] at estimated
        | some ticks =>
          simp only [entry, Option.bind_some, Option.pure_def, Option.some.injEq] at estimated
          subst E
          refine ⟨derived, ticks, rfl, entry, Nat.le_max_left _ _, ?_⟩
          intro name cost lookup
          unfold KostenTabelle.lookup at lookup
          cases found : derived.find? (fun p => p.1.val == name.val) with
          | none => simp only [found, Option.map_none, reduceCtorEq] at lookup
          | some row =>
            simp only [found, Option.map_some, Option.some.injEq] at lookup
            subst cost
            exact ((tabelle_obergrenze derived 0).2 row (List.mem_of_find?_eq_some found)).trans
              (Nat.le_max_right _ _)
      · cases estimated
  · cases estimated

end Gabbro.Core.Beobachtung
