/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/StrictDepth.lean
  Subject:   The strict depth bound at a successful measure check. The active
              function owns the check and is not saved at its own site, so its
              activation allowance leaves one unit for the running activation.
              No definition, model or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.DepthSchluss
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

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

private theorem foldl_add_start {α : Type} (list : List α) (a : α → Nat) (start : Nat) :
    list.foldl (fun acc y => acc + a y) start = start + list.foldl (fun acc y => acc + a y) 0 := by
  induction list generalizing start with
  | nil => simp only [List.foldl_nil, Nat.add_zero]
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih (start + a y), ih (0 + a y)]
    omega

private theorem foldl_strict_ausPunkt {α : Type} (list : List α) (a b : α → Nat)
    (x : α) (hit : x ∈ list)
    (strict : a x + 1 ≤ b x) (point : ∀ y ∈ list, a y ≤ b y) :
    list.foldl (fun acc y => acc + a y) 0 + 1 ≤
      list.foldl (fun acc y => acc + b y) 0 := by
  induction list generalizing x with
  | nil => cases hit
  | cons y ys ih =>
      simp only [List.foldl_cons, List.mem_cons] at hit ⊢
      rcases hit with rfl | hit
      · have other : ∀ z ∈ ys, a z ≤ b z := by
          intro z mem
          exact point z (List.mem_cons_of_mem x mem)
        have rest := foldl_ge_ausPunkt ys a b other 0
        rw [foldl_add_start ys a (0 + a x), foldl_add_start ys b (0 + b x)]
        omega
      · have strictY : a y ≤ b y := point y (List.mem_cons_self : y ∈ y :: ys)
        have pointRest : ∀ z ∈ ys, a z ≤ b z := by
          intro z mem
          exact point z (List.mem_cons_of_mem y mem)
        have stepRest := ih x hit strict pointRest
        rw [foldl_add_start ys a (0 + a y), foldl_add_start ys b (0 + b y)]
        omega

private theorem name_mem_alleFunktionen {before after : Scope} (tree : UnitBody before after)
    {name : Identifier} {kern : FunktionsKern} (mem : (name, kern) ∈ funktionsKerne tree) :
    name ∈ alleFunktionen tree := by
  induction tree with
  | done => cases mem
  | step first rest ih =>
    cases first with
    | function fn ordinary params result valid decreases body distinct returns effects =>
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
    | function fn ordinary params result valid decreases body distinct returns effects =>
      simp only [funktionsKerne] at mem
      rcases List.mem_cons.mp mem with head | tail
      · cases head
        simp only [findeKern, beq_self_eq_true, if_true]
      · have nd := (List.nodup_map_iff (fun a b h => Subtype.ext h)).mp nodup
        have nodupRest : (alleFunktionen rest).Nodup := nd.of_cons
        have fnNotName : fn.val ≠ name.val := by
          intro same
          have nmem : name ∈ alleFunktionen rest := name_mem_alleFunktionen rest tail
          have nmemVals : name.val ∈ (alleFunktionen rest).map Subtype.val :=
            List.mem_map_of_mem nmem
          have fnVals : fn.val ∈ (alleFunktionen rest).map Subtype.val := by
            simpa only [same] using nmemVals
          have hVals : ((fn :: alleFunktionen rest).map Subtype.val).Nodup := by
            simpa only [alleFunktionen] using nodup
          exact hVals.notMem fnVals
        simp only [findeKern, beq_eq_false_iff_ne.mpr fnNotName, if_false]
        exact ih ((List.nodup_map_iff (fun a b h => Subtype.ext h)).mpr nodupRest) tail
    | _ =>
      simpa only [funktionsKerne, findeKern] using ih nodup mem

private theorem name_in_kernels {before after : Scope} (tree : UnitBody before after)
    {name : Identifier} {kern : FunktionsKern} (found : findeKern tree name = some kern) :
    (name, kern) ∈ funktionsKerne tree := by
  induction tree with
  | done => cases found
  | @step before middle after first rest ih =>
      cases first with
      | function fn ordinary params result valid measure body distinct returns effects =>
          rw [findeKern] at found
          split at found
          · rename_i eqn
            cases found
            have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
            subst fn
            simp only [funktionsKerne]
            exact List.mem_cons_self
          · simp only [funktionsKerne]
            exact List.mem_cons_of_mem _ (ih found)
      | _ =>
          simpa only [funktionsKerne, findeKern] using ih found

/-- The saved count of the function owning a fresh check leaves its own
    activation allowance unused, so the whole saved stack leaves one unit of
    the declared depth for the running activation. -/
theorem gespeicherteFunktionAnzahl_strict_amCheck {u : Ast.Unit} {r : Rahmen}
    (placed : MassLage u r) (good : (kostenGrenzen u).RahmenGut r) (ordered : r.MassOrdnung)
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (declared : ∀ k ∈ r.fortsetzungen, ∀ name, k.funktion = some name →
      ∃ kern, findeKern u.2 name = some kern)
    {name : Identifier} {kern : FunktionsKern}
    (named : r.funktion = some name) (found : findeKern u.2 name = some kern)
    (measured : kern.mass.isSome) (fresh : r.mass = none)
    (activeBefore : (r.aktiveMasse name.val).length + 1 ≤ kern.aktivierungen) :
    gespeicherteFunktionAnzahl r.fortsetzungen + 1 ≤ kostenTiefe u := by
  have equalMass : gespeicherteNameAnzahl name.val r.fortsetzungen =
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
  have hcond : (Option.map Subtype.val (some name) == some name.val) = true := by
    change ((some name).map (fun n : Identifier => n.val) == some name.val) = true
    simp only [Option.map_some, beq_self_eq_true]
  have eintrag : massEintrag name.val (some name) none = none := by
    rw [massEintrag, hcond, if_true]
  have aktiveGleich : (r.aktiveMasse name.val).length =
      (gespeicherteMasse name.val r.fortsetzungen).length := by
    rw [Rahmen.aktiveMasse, named, fresh, eintrag]
    rfl
  have strict : gespeicherteNameAnzahl name.val r.fortsetzungen + 1 ≤ kern.aktivierungen := by
    rw [equalMass, ← aktiveGleich]
    exact activeBefore
  rw [gespeicherteFunktionAnzahl_alsSumme nodup declared]
  unfold kostenTiefe
  apply foldl_strict_ausPunkt
  · exact name_in_kernels u.2 found
  · exact strict
  · intro entry mem
    exact gespeicherteNameAnzahl_le_aktivierungen placed good ordered
      (findeKern_aus_funktionsKerne u.2 nodup mem)

end Gabbro.Core.Beobachtung
