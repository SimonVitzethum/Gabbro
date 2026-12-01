/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/DepthSchluss.lean
  Subject:   Counting saved named activations against the declared depth
             allowance. These frame-level bounds reduce a positive residual
             depth at a measure check to the mass-placement condition.
             No definition, model or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.StarkBasis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.KostenEndlichBeweise

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem gespeicherteNameAnzahl_null {name : List Char} {stack : List Fortsetzung}
    (absent : ∀ k ∈ stack, ∀ nm : Identifier, nm.val = name → k.funktion ≠ some nm) :
    gespeicherteNameAnzahl name stack = 0 := by
  induction stack with
  | nil => rfl
  | cons k rest ih =>
    have different : ((k.funktion.map Subtype.val) == some name) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      cases hk : k.funktion with
      | none => simp only [hk, Option.map_none] at eq; cases eq
      | some nm =>
        simp only [hk, Option.map_some] at eq
        exact absent k (List.mem_cons_self : k ∈ k :: rest) nm (Option.some.inj eq) hk
    simp only [gespeicherteNameAnzahl, different, reduceCtorEq, if_false, Nat.zero_add]
    apply ih
    intro j mem nm valEq
    exact absent j (List.mem_cons_of_mem k mem) nm valEq

/-- A saved continuation of a measured function has an installed measure, so
    its per-name count is the length of the installed-measure sublist. -/
private theorem gespeicherteNameAnzahl_gleichMasse {u : Ast.Unit} {r : Rahmen}
    (placed : MassLage u r) {name : Identifier} {kern : FunktionsKern}
    (found : findeKern u.2 name = some kern) (measured : kern.mass.isSome) :
    gespeicherteNameAnzahl name.val r.fortsetzungen =
      (gespeicherteMasse name.val r.fortsetzungen).length := by
  apply gespeicherteNameAnzahl_istMasse
  intro k kmem same
  have eqOpt : k.funktion.map Subtype.val = some name.val := beq_iff_eq.mp same
  have knamed : k.funktion = some name := by
    cases hk : k.funktion with
    | none => simp only [hk, Option.map_none] at eqOpt; cases eqOpt
    | some nm =>
      simp only [hk, Option.map_some] at eqOpt
      have nmEq : nm = name := Subtype.ext (Option.some.inj eqOpt)
      rw [nmEq]
  obtain ⟨kern', found', installed⟩ := placed.1 k kmem name knamed
  have kernEq : kern' = kern := Option.some.inj (found'.symm.trans found)
  subst kern'
  exact installed measured

/-- One declared kernel contributes at most its depth allowance to the number
    of saved activations bearing its name. -/
theorem gespeicherteNameAnzahl_le_aktivierungen {u : Ast.Unit} {r : Rahmen}
    (placed : MassLage u r) (good : (kostenGrenzen u).RahmenGut r) (ordered : r.MassOrdnung)
    {name : Identifier} {kern : FunktionsKern}
    (found : findeKern u.2 name = some kern) :
    gespeicherteNameAnzahl name.val r.fortsetzungen ≤ kern.aktivierungen := by
  cases mass : kern.mass with
  | some measure =>
    have countEq := gespeicherteNameAnzahl_gleichMasse placed found (by rw [mass]; trivial)
    rw [countEq]
    have subsetLen : (gespeicherteMasse name.val r.fortsetzungen).length ≤
        (r.aktiveMasse name.val).length := by
      simp only [Rahmen.aktiveMasse, List.length_append]
      omega
    have interval : kern.massIntervall = some (measure.lo, measure.hi) := by
      rw [FunktionsKern.massIntervall, mass]
      rfl
    exact subsetLen.trans (kostenMassAktivierungen_le good ordered found interval)
  | none =>
    by_cases present : ∃ k ∈ r.fortsetzungen, k.funktion = some name
    · obtain ⟨k, kmem, knamed⟩ := present
      have bound := placed.2.1 k kmem name kern knamed found mass
      simpa only [FunktionsKern.aktivierungen, FunktionsKern.massIntervall, mass,
        Option.map_none, Option.getD_none, Nat.zero_add] using bound
    · have count0 : gespeicherteNameAnzahl name.val r.fortsetzungen = 0 := by
        apply gespeicherteNameAnzahl_null
        intro k kmem nm valEq named
        apply present
        exact ⟨k, kmem, by simpa only [Subtype.ext valEq] using named⟩
      rw [count0]
      simp only [FunktionsKern.aktivierungen, FunktionsKern.massIntervall, mass,
        Option.map_none, Option.getD_none, Nat.zero_add, Nat.zero_le]

private theorem name_mem_alleFunktionen {before after : Scope} (tree : UnitBody before after)
    {name : Identifier} {kern : FunktionsKern} (mem : (name, kern) ∈ funktionsKerne tree) :
    name ∈ alleFunktionen tree := by
  induction tree with
  | done => cases mem
  | step first rest ih =>
    cases first with
    | function fn ordinary params result valid decreases body distinct returns effects _ =>
      simp only [funktionsKerne] at mem
      rcases List.mem_cons.mp mem with head | tail
      · cases head
        simp only [alleFunktionen]
        exact List.mem_cons_self
      · simp only [alleFunktionen]
        exact List.mem_cons_of_mem fn (ih tail)
    | _ =>
      simpa only [funktionsKerne, alleFunktionen] using ih mem

private theorem findeKern_aus_funktionsKerne {before after : Scope} (tree : UnitBody before after)
    (nodup : ((alleFunktionen tree).map Subtype.val).Nodup)
    {name : Identifier} {kern : FunktionsKern} (mem : (name, kern) ∈ funktionsKerne tree) :
    findeKern tree name = some kern := by
  induction tree with
  | done => cases mem
  | step d rest ih =>
    cases d with
    | function fn ordinary params result valid decreases body distinct returns effects _ =>
      simp only [funktionsKerne] at mem
      rcases List.mem_cons.mp mem with head | tail
      · cases head
        simp only [findeKern, beq_self_eq_true, if_true]
      · have nd := (List.nodup_map_iff (fun a b h => Subtype.ext h)).mp nodup
        have nodupRest : (alleFunktionen rest).Nodup := nd.of_cons
        have fnNotName : fn.val ≠ name.val := by
          intro same
          have nmem : name ∈ alleFunktionen rest := name_mem_alleFunktionen rest tail
          exact False.elim (by
            have nmemVals : name.val ∈ (alleFunktionen rest).map Subtype.val := by
              exact List.mem_map_of_mem nmem
            have fnVals : fn.val ∈ (alleFunktionen rest).map Subtype.val := by
              simpa only [same] using nmemVals
            have hVals : ((fn :: alleFunktionen rest).map Subtype.val).Nodup := by
              simpa only [alleFunktionen] using nodup
            have nodupVals : (fn.val :: (alleFunktionen rest).map Subtype.val).Nodup := by
              change ((fn :: alleFunktionen rest).map Subtype.val).Nodup
              exact hVals
            exact nodupVals.notMem fnVals)
        simp only [findeKern, beq_eq_false_iff_ne.mpr fnNotName, if_false]
        exact ih ((List.nodup_map_iff (fun a b h => Subtype.ext h)).mpr nodupRest) tail
    | _ =>
      simpa only [funktionsKerne, findeKern] using ih nodup mem

private theorem foldl_ge_ausPunkt {α : Type} (list : List α) (a b : α → Nat)
    (point : ∀ x ∈ list, a x ≤ b x) :
    ∀ start, list.foldl (fun acc x => acc + a x) start ≤
      list.foldl (fun acc x => acc + b x) start := by
  have gen : ∀ (rest : List α) (s t : Nat), s ≤ t →
      (∀ x ∈ rest, a x ≤ b x) →
      rest.foldl (fun acc x => acc + a x) s ≤ rest.foldl (fun acc x => acc + b x) t := by
    intro rest
    induction rest with
    | nil => intro s t hst _; exact hst
    | cons x xs ih =>
      intro s t hst p
      simp only [List.foldl_cons]
      apply ih
      · exact Nat.add_le_add hst (p x (List.mem_cons_self : x ∈ x :: xs))
      · intro y mem
        exact p y (List.mem_cons_of_mem x mem)
  intro start
  exact gen list start start le_rfl point

/-- The total number of saved named activations does not exceed the declared
    depth allowance of the unit. -/
theorem gespeicherteFunktionAnzahl_le_tiefe {u : Ast.Unit} {r : Rahmen}
    (placed : MassLage u r) (good : (kostenGrenzen u).RahmenGut r) (ordered : r.MassOrdnung)
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (declared : ∀ k ∈ r.fortsetzungen, ∀ name, k.funktion = some name →
      ∃ kern, findeKern u.2 name = some kern) :
    gespeicherteFunktionAnzahl r.fortsetzungen ≤ kostenTiefe u := by
  rw [gespeicherteFunktionAnzahl_alsSumme nodup declared]
  unfold kostenTiefe
  apply foldl_ge_ausPunkt
  intro entry mem
  exact gespeicherteNameAnzahl_le_aktivierungen placed good ordered
    (findeKern_aus_funktionsKerne u.2 nodup mem)

/-- A successful budget lookup counts the saved named activations against the
    declared depth, and the remaining depth is positive whenever the saved
    count leaves one allowance unused. -/
theorem gespeichertesRestbudget_depth_vonZahl {u : Ast.Unit} {stack : List Fortsetzung}
    {depth saved : Nat}
    (le : gespeicherteFunktionAnzahl stack + 1 ≤ kostenTiefe u)
    (budget : gespeichertesRestbudget u stack = some (depth, saved)) :
    depth + gespeicherteFunktionAnzahl stack = kostenTiefe u ∧ 0 < depth := by
  induction stack generalizing depth saved with
  | nil =>
    simp only [gespeichertesRestbudget, gespeicherteFunktionAnzahl] at budget ⊢
    cases budget
    omega
  | cons k rest ih =>
    change (gespeichertesRestbudget u rest).bind (fun p =>
      (kostenRestAmOrt u p.1 k.pc k.funktion k.zaehler).bind (fun current =>
        some (p.1 - (if k.funktion.isSome then 1 else 0), p.2 + current))) =
      some (depth, saved) at budget
    obtain ⟨⟨d, s⟩, budgetRest, budget2⟩ := Option.bind_eq_some_iff.mp budget
    obtain ⟨current, atRow, pairEq⟩ := Option.bind_eq_some_iff.mp budget2
    cases pairEq
    have leRest : gespeicherteFunktionAnzahl rest + 1 ≤ kostenTiefe u := by
      cases hk : k.funktion with
      | none =>
        simp only [gespeicherteFunktionAnzahl, hk, Option.isSome_none, reduceCtorEq, if_false,
          Nat.zero_add] at le
        exact le
      | some name =>
        simp only [gespeicherteFunktionAnzahl, hk, Option.isSome_some, reduceCtorEq, if_true] at le
        omega
    obtain ⟨sumRest, posRest⟩ := ih leRest budgetRest
    cases hk : k.funktion with
    | none =>
      simp only [gespeicherteFunktionAnzahl, hk, Option.isSome_none, reduceCtorEq, if_false,
        Nat.zero_add, Nat.sub_zero] at le ⊢
      omega
    | some name =>
      simp only [gespeicherteFunktionAnzahl, hk, Option.isSome_some, reduceCtorEq, if_true] at le ⊢
      have dPos : 0 < d := by omega
      omega

end Gabbro.Core.Beobachtung
