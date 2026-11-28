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
  · rename_i unique
    exact ⟨unique, (schaetzeEbenen_eq_volleAufrufEbenen _ _ _ (namen_prolog _)).symm.trans computed⟩
  · cases computed

end Gabbro.Core.Beobachtung
