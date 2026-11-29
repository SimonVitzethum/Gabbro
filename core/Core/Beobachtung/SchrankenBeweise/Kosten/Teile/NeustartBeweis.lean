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


private theorem testDecl {before mid : Scope} (d : Decl before mid) (cont : KostenRestZeile)
    (hfun : ∀ (parameters : List (Parameter before)) (result : Option WrittenType)
      (decreases : Option (Measure (functionScope before parameters)))
      (body : BracedBlock (writtenResult result) (functionScope before parameters)),
      ∃ rows, funktionRestProfil (some []) 1 decreases body = some rows) :
    ∃ left, declRestProfil (some []) 0 cont d = some left := by
  cases d <;> first
    | (rename_i name ordinary parameters result valid decreases body distinct returns effects
       obtain ⟨rows, hrows⟩ := hfun parameters result decreases body
       refine ⟨some ⟨none, cont.zahle 1⟩ :: rows.map (Option.map (KostenRestOrt.mk (some name))), ?_⟩
       unfold declRestProfil
       rw [hrows]
       rfl)
    | exact ⟨_, rfl⟩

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
