module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.KostenRestMassBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A successful measure check keeps the caller's frame fields and advances by
    one instruction, whether or not the measure was fresh. -/
theorem Rahmen.setzeMass_aktivFelder {r : Rahmen} {slot : Nat}
    (active : (r.setzeMass slot).Aktiv) :
    (r.setzeMass slot).fortsetzungen = r.fortsetzungen ∧
      (r.setzeMass slot).pc = r.pc + 1 ∧
      (r.setzeMass slot).funktion = r.funktion ∧
      (r.setzeMass slot).zaehler = r.zaehler := by
  cases named : r.funktion with
  | none =>
    simp only [Rahmen.setzeMass, Id.run, Rahmen.Aktiv, Rahmen.halt, named,
      Option.some.injEq, reduceCtorEq] at active
    exact False.elim active.1
  | some name =>
    cases read : r.zahl slot with
    | none =>
      simp only [Rahmen.setzeMass, Id.run, Rahmen.Aktiv, Rahmen.halt, named, read,
        Option.some.injEq, reduceCtorEq] at active
      exact False.elim active.1
    | some value =>
      by_cases negative : value.zahl.wert < 0
      · simp only [Rahmen.setzeMass, Id.run, Rahmen.Aktiv, Rahmen.halt, named, read,
          if_pos negative, Option.some.injEq, reduceCtorEq] at active
        exact False.elim active.1
      · cases previous : r.fortsetzungen.find?
            (fun k => (k.funktion.map Subtype.val) == some name.val) with
        | none =>
          simp only [Rahmen.setzeMass, Id.run, named, read, if_neg negative,
            previous] at active ⊢
          exact ⟨rfl, rfl, rfl, rfl⟩
        | some saved =>
          cases measure : saved.mass with
          | none =>
            simp only [Rahmen.setzeMass, Id.run, Rahmen.Aktiv, Rahmen.halt, named, read,
              if_neg negative, previous, measure, Option.some.injEq, reduceCtorEq] at active
            exact False.elim active.1
          | some old =>
            by_cases excessive : old ≤ value.zahl.wert.toNat
            · simp only [Rahmen.setzeMass, Id.run, Rahmen.Aktiv, Rahmen.halt, named, read,
                if_neg negative, previous, measure, if_pos excessive, Option.some.injEq,
                reduceCtorEq] at active
              exact False.elim active.1
            · simp only [Rahmen.setzeMass, Id.run, named, read, if_neg negative,
                previous, measure, if_neg excessive] at active ⊢
              exact ⟨rfl, rfl, rfl, rfl⟩

private theorem unitRestProfil_zerlegung_null {u : Ast.Unit} {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u 0 = some rows) :
    ∃ table main declRows, kostenEbene u 0 = some table ∧
      table.lookup mainName = some main ∧
      unitBodyRestProfil none 0 (1 + main + 1) u.2 = some declRows ∧
      rows = declRows ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩] := by
  unfold unitRestProfil at profile
  simp only at profile
  obtain ⟨table, htable, profile⟩ := Option.bind_eq_some_iff.mp profile
  obtain ⟨main, hmain, profile⟩ := Option.bind_eq_some_iff.mp profile
  change (unitBodyRestProfil none 0 (1 + main + 1) u.2).bind
      (fun ds => some (ds ++ [some ⟨none, ⟨1 + main + 1, []⟩⟩, some ⟨none, ⟨1, []⟩⟩])) =
    some rows at profile
  obtain ⟨declRows, hdecls, same⟩ := Option.bind_eq_some_iff.mp profile
  exact ⟨table, main, declRows, htable, hmain, hdecls, (Option.some.inj same.symm)⟩

/-- At the loader layer the first body position of a measured function is a
    locked row, so no active frame can fund the check's successor. -/
theorem unitRestProfil_null_nachfolger {u : Ast.Unit} {rows : List (Option KostenRestOrt)}
    {pc slot : Nat} (profile : unitRestProfil u 0 = some rows)
    (head : (programm u).code[pc]? = some (.pruefeMass slot))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup) :
    rows[pc + 1]? = some none := by
  have progEq : (programm u).code = (unitBody u.2).code ++ [.starte mainName, .ende] := by
    simp only [programm, Fragment.anhaengen, Fragment.mitScope_code, Fragment.einzel]
    rw [List.append_assoc]
    rfl
  have headBody : (unitBody u.2).code[pc]? = some (.pruefeMass slot) := by
    rw [progEq] at head
    by_cases within : pc < (unitBody u.2).code.length
    · rwa [List.getElem?_append_left within] at head
    · have pcBound : pc < (unitBody u.2).code.length + 2 := by
        have hb := (List.getElem?_eq_some_iff.mp head).1
        simpa only [List.length_append, List.length_cons, List.length_nil] using hb
      have pcEq : pc = (unitBody u.2).code.length ∨ pc = (unitBody u.2).code.length + 1 := by omega
      rcases pcEq with rfl | rfl
      · rw [List.getElem?_append_right (Nat.le_refl _)] at head
        simp at head
      · rw [List.getElem?_append_right (by omega)] at head
        simp at head
  obtain ⟨table, main, declRows, htable, hmain, hdecls, rowsEq⟩ :=
    unitRestProfil_zerlegung_null profile
  obtain ⟨name, kern, m, pre, post, preRows, postRows, functionRows, found,
    declared, code, rowsEqDecl, preRowsLen, funProfile, position, zero⟩ :=
    massPC_profile none (1 + main + 1) u.2 headBody nodup hdecls
  have prologPos : 0 < (measurePrologue (some m)).code.length := by
    simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.zero_add, Nat.add_zero]
    omega
  let prolog := (measurePrologue (some m)).code.length
  have prologEq : prolog = (expr 0 m.expression).code.length + 1 := by
    dsimp only [prolog]
    simp only [measurePrologue, Fragment.anhaengen, Fragment.einzel,
      List.length_append, List.length_singleton]
  have positionPC : pc = preRows.length + (prolog - 1) := by
    rw [preRowsLen]
    omega
  have functionRowsShape : functionRows =
      ((⟨0, []⟩ : KostenRestZeile).vor prolog).map some ++
        List.replicate ((bracedBlock kern.koerper.2.2).code.length + 1) none := by
    have prof := funProfile
    rw [declared] at prof
    have prof2 : some (((⟨0, []⟩ : KostenRestZeile).vor prolog).map some ++
        List.replicate ((bracedBlock kern.koerper.2.2).code.length + 1) none) = some functionRows := by
      dsimp only [prolog]
      simpa only [funktionRestProfil, Option.pure_def] using prof
    exact (Option.some.inj prof2).symm
  have functionAt : functionRows[prolog]? = some none := by
    rw [functionRowsShape]
    have hlen : (((⟨0, []⟩ : KostenRestZeile).vor prolog).map some).length = prolog := by
      simp only [List.length_map, KostenRestZeile.vor_laenge]
    have hge : prolog ≥ (((⟨0, []⟩ : KostenRestZeile).vor prolog).map some).length := by
      rw [hlen]
    rw [List.getElem?_append_right hge]
    rw [hlen, Nat.sub_self]
    simp only [List.getElem?_replicate, List.getElem?_cons_zero, if_pos (Nat.succ_pos _)]
  have declLen : declRows.length = (unitBody u.2).code.length :=
    (unitBodyRestProfil_band none (depth := 0) (by intro h; cases h; rfl) 0 (1 + main + 1) u.2 declRows hdecls).laenge
  have codeLen : (unitBody u.2).code.length = pre.length + prolog +
      (bracedBlock kern.koerper.2.2).code.length + 1 + post.length := by
    rw [code]
    simp only [List.length_append, List.length_cons, List.length_nil, prolog,
      measurePrologue, Fragment.anhaengen, Fragment.einzel, List.length_singleton]
  have pcNextInDecl : pc + 1 < declRows.length := by omega
  rw [rowsEq, List.getElem?_append_left pcNextInDecl]
  rw [rowsEqDecl, List.append_assoc]
  have hpre : preRows.length ≤ pc + 1 := by omega
  rw [List.getElem?_append_right hpre]
  have functionRowsLen : functionRows.length = prolog +
      (bracedBlock kern.koerper.2.2).code.length + 1 := by
    rw [functionRowsShape]
    simp only [List.length_append, List.length_map, KostenRestZeile.vor_laenge, List.length_replicate]
    rw [Nat.add_assoc]
  have hidx : pc + 1 - preRows.length <
      (functionRows.map (Option.map (KostenRestOrt.mk (some name)))).length := by
    simp only [List.length_map]
    omega
  rw [List.getElem?_append_left hidx]
  have idxEq : pc + 1 - preRows.length = prolog := by omega
  rw [idxEq, List.getElem?_map, functionAt]
  rfl


/-- At positive call depth a successful measure check hands its successor the
    residual row of the first body slot, which is funded by the check's row. -/
theorem kostenRestMass_beiPositiverTiefe {u : Ast.Unit} {r next : Rahmen}
    {depth current : Nat} {slot : Nat}
    (head : (programm u).code[r.pc]? = some (.pruefeMass slot))
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (depthPos : 0 < depth)
    (here : kostenRestAmOrt u depth r.pc r.funktion r.zaehler = some current)
    (fields : next.fortsetzungen = r.fortsetzungen ∧ next.pc = r.pc + 1 ∧
      next.funktion = r.funktion ∧ next.zaehler = r.zaehler) :
    ∃ nextValue, kostenRestAmOrt u depth next.pc next.funktion next.zaehler =
      some nextValue ∧ nextValue + 1 ≤ current := by
  obtain ⟨rows, place, profile, rowSlot, owner, value⟩ := kostenRestAmOrt_zerlegung here
  obtain ⟨name, currentValue, nextValue, hereEq, nextEq, drop⟩ :=
    kostenRestAmOrt_massAbfall profile depthPos nodup head r.zaehler
  have named : r.funktion = some name := by
    obtain ⟨rows', place', profile', rowSlot', owner', value'⟩ :=
      kostenRestAmOrt_zerlegung hereEq
    have rowsEq : rows = rows' := Option.some.inj (profile.symm.trans profile')
    have rowSlot'' : rows[r.pc]? = some (some place') := by
      rw [rowsEq]
      exact rowSlot'
    have places : place = place' := Option.some.inj (Option.some.inj (rowSlot.symm.trans rowSlot''))
    exact owner.symm.trans (by rw [places]; exact owner')
  have hereEq' : kostenRestAmOrt u depth r.pc r.funktion r.zaehler = some currentValue := by
    rw [named]
    exact hereEq
  have nextEq' : kostenRestAmOrt u depth (r.pc + 1) r.funktion r.zaehler = some nextValue := by
    rw [named]
    exact nextEq
  have currentEq : current = currentValue := Option.some.inj (here.symm.trans hereEq')
  refine ⟨nextValue, ?_, ?_⟩
  · rcases fields with ⟨stackEq, pcEq, funEq, countEq⟩
    rw [pcEq, funEq, countEq]
    exact nextEq'
  · omega

end Gabbro.Core.Beobachtung
