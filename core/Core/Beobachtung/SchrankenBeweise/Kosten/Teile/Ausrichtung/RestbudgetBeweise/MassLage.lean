/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/MassLage.lean
  Subject:   Counting of saved activations by function name for the measure debit.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.KostenRestMassFinal
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Number of saved continuations of one function name. -/
def gespeicherteNameAnzahl (name : List Char) : List Fortsetzung → Nat
  | [] => 0
  | k :: rest =>
      (if (k.funktion.map Subtype.val) == some name then 1 else 0) +
        gespeicherteNameAnzahl name rest

/-- Number of saved continuations that belong to a function at all. -/
def gespeicherteFunktionAnzahl : List Fortsetzung → Nat
  | [] => 0
  | k :: rest =>
      (if k.funktion.isSome then 1 else 0) + gespeicherteFunktionAnzahl rest

private def gespeicherteNamen : List Fortsetzung → List (List Char)
  | [] => []
  | k :: rest => (k.funktion.map (fun f => f.val)).toList ++ gespeicherteNamen rest

private theorem gespeicherteNameAnzahl_cons_some {name : List Char} {k : Fortsetzung}
    {stack : List Fortsetzung} (same : ((k.funktion.map Subtype.val) == some name) = true) :
    gespeicherteNameAnzahl name (k :: stack) = gespeicherteNameAnzahl name stack + 1 := by
  simp only [gespeicherteNameAnzahl, same, if_true]
  omega

private theorem gespeicherteNameAnzahl_cons_other {name : List Char} {k : Fortsetzung}
    {stack : List Fortsetzung} (different : ((k.funktion.map Subtype.val) == some name) = false) :
    gespeicherteNameAnzahl name (k :: stack) = gespeicherteNameAnzahl name stack := by
  simp only [gespeicherteNameAnzahl, different, reduceCtorEq, if_false, Nat.zero_add]

private theorem gespeicherteFunktionAnzahl_cons_some {k : Fortsetzung} {stack : List Fortsetzung}
    (isSome : k.funktion.isSome = true) :
    gespeicherteFunktionAnzahl (k :: stack) = gespeicherteFunktionAnzahl stack + 1 := by
  simp only [gespeicherteFunktionAnzahl, isSome, if_true]
  omega

private theorem gespeicherteFunktionAnzahl_cons_none {k : Fortsetzung} {stack : List Fortsetzung}
    (isNone : k.funktion.isSome = false) :
    gespeicherteFunktionAnzahl (k :: stack) = gespeicherteFunktionAnzahl stack := by
  simp only [gespeicherteFunktionAnzahl, isNone, reduceCtorEq, if_false, Nat.zero_add]

/-- Every saved activation of a measured function carries a measure. Then its
    count by name equals the length of its installed-measure sublist. -/
theorem gespeicherteNameAnzahl_istMasse {name : List Char} {stack : List Fortsetzung}
    (allSome : ∀ k ∈ stack, ((k.funktion.map Subtype.val) == some name) = true → k.mass.isSome) :
    gespeicherteNameAnzahl name stack = (gespeicherteMasse name stack).length := by
  induction stack with
  | nil => rfl
  | cons k rest ih =>
      have restSome : ∀ j ∈ rest, ((j.funktion.map Subtype.val) == some name) = true → j.mass.isSome := by
        intro j mem same
        exact allSome j (List.mem_cons_of_mem k mem) same
      rw [gespeicherteNameAnzahl]
      rw [ih restSome]
      by_cases same : ((k.funktion.map Subtype.val) == some name) = true
      · simp only [same, reduceCtorEq, if_true]
        have measured := allSome k ((List.mem_cons_self : k ∈ k :: rest)) same
        cases measure : k.mass with
        | none =>
          rw [measure] at measured
          simp only [Option.isSome_none, Bool.false_eq_true] at measured
        | some value =>
          simp only [gespeicherteMasse, List.filterMap_cons, massEintrag, if_pos same, measure,
            List.length_cons]
          omega
      · have different : ((k.funktion.map Subtype.val) == some name) = false :=
          Bool.of_not_eq_true same
        simp only [different, reduceCtorEq, if_false, Nat.zero_add]
        simp only [gespeicherteMasse, List.filterMap_cons, massEintrag, if_neg same]

private theorem sum_indikator_null {rest : List (List Char)} {x : List Char}
    (notIn : ∀ m ∈ rest, m ≠ x) :
    (rest.map (fun m => if m == x then 1 else 0)).sum = 0 := by
  induction rest with
  | nil => rfl
  | cons m more ih =>
    simp only [List.map_cons, List.sum_cons]
    have off : (m == x) = false :=
      beq_eq_false_iff_ne.mpr (notIn m (List.mem_cons_self : m ∈ m :: more))
    simp only [off, reduceCtorEq, if_false, Nat.zero_add]
    apply ih
    intro y mem
    exact notIn y (List.mem_cons_of_mem m mem)

private theorem sum_indikator_eins {names : List (List Char)}
    (nodup : names.Nodup) {x : List Char} (present : x ∈ names) :
    (names.map (fun n => if n == x then 1 else 0)).sum = 1 := by
  induction names with
  | nil => cases present
  | cons n rest ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases head : n = x
      · subst n
        simp only [beq_self_eq_true, reduceCtorEq, if_true]
        have notIn : ∀ m ∈ rest, m ≠ x := by
          intro m mem eq
          have nd : (x :: rest).Nodup := nodup
          exact (List.nodup_cons.mp nd).1 (eq ▸ mem)
        rw [sum_indikator_null notIn]
      · have off : (n == x) = false := beq_eq_false_iff_ne.mpr head
        simp only [off, reduceCtorEq, if_false, Nat.zero_add]
        apply ih
        · exact List.Nodup.of_cons nodup
        · rcases List.mem_cons.mp present with same | mem
          · exact False.elim (head same.symm)
          · exact mem

private def zaehleName (name : List Char) : List (List Char) → Nat
  | [] => 0
  | x :: rest => (if x == name then 1 else 0) + zaehleName name rest

private theorem beq_symm (a b : List Char) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst b
    rfl
  · have left : (a == b) = false := beq_eq_false_iff_ne.mpr h
    have right : (b == a) = false := beq_eq_false_iff_ne.mpr (fun eq => h eq.symm)
    rw [left, right]

private theorem sum_add_map {α : Type} (names : List α) (a b : α → Nat) :
    (names.map (fun n => a n + b n)).sum = (names.map a).sum + (names.map b).sum := by
  induction names with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    omega

private theorem sum_map_zero {α : Type} (list : List α) :
    (list.map (fun _ => (0 : Nat))).sum = 0 := by
  induction list with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]

private theorem sum_zaehleName_verteilt {names xs : List (List Char)} (nodup : names.Nodup)
    (sub : ∀ x ∈ xs, x ∈ names) :
    (names.map (fun n => zaehleName n xs)).sum = xs.length := by
  induction xs with
  | nil =>
      induction names with
      | nil => rfl
      | cons n more ih2 =>
        simp only [zaehleName, List.length_nil]
        exact sum_map_zero (n :: more)
  | cons x rest ih =>
      have restSub : ∀ y ∈ rest, y ∈ names := by
        intro y mem
        exact sub y (List.mem_cons_of_mem x mem)
      have present := sub x (List.mem_cons_self : x ∈ x :: rest)
      have increment :
          (names.map (fun n => zaehleName n (x :: rest))).sum =
            (names.map (fun n => zaehleName n rest)).sum +
              (names.map (fun n => if x == n then 1 else 0)).sum := by
        rw [← sum_add_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro n mem
        simp only [zaehleName]
        omega
      have hinweis : (names.map (fun n => if x == n then 1 else 0)).sum = 1 := by
        have converted : (names.map (fun n => if n == x then 1 else 0)).sum = 1 :=
          sum_indikator_eins nodup present
        rw [← converted]
        apply congrArg List.sum
        apply List.map_congr_left
        intro n mem
        by_cases eqn : x = n
        · subst n
          simp only [beq_self_eq_true, reduceCtorEq, if_true]
          exact converted
        · have left : (x == n) = false := beq_eq_false_iff_ne.mpr eqn
          have right : (n == x) = false := beq_eq_false_iff_ne.mpr (fun e => eqn e.symm)
          simp only [left, right, reduceCtorEq, if_false]
      rw [increment, hinweis, ih restSub]
      simp only [List.length_cons]

private theorem foldl_add_eq_map_sum {α : Type} (list : List α) (f : α → Nat) :
    list.foldl (fun acc x => acc + f x) 0 = (list.map f).sum := by
  have gen : ∀ (rest : List α) (acc : Nat),
      rest.foldl (fun a x => a + f x) acc = acc + (rest.map f).sum := by
    intro rest acc
    induction rest generalizing acc with
    | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      omega
  rw [gen]
  simp only [Nat.zero_add]

private theorem gespeicherteNamen_laenge (stack : List Fortsetzung) :
    (gespeicherteNamen stack).length = gespeicherteFunktionAnzahl stack := by
  induction stack with
  | nil => rfl
  | cons k rest ih =>
      cases named : k.funktion with
      | none =>
        simp only [gespeicherteNamen, gespeicherteFunktionAnzahl, named, Option.map_none,
          Option.toList_none, List.nil_append, Option.isSome_none, reduceCtorEq, if_false,
          Nat.zero_add, ih]
      | some f =>
        simp only [gespeicherteNamen, gespeicherteFunktionAnzahl, named, Option.map_some,
          Option.toList_some, List.cons_append, List.length_cons, Option.isSome_some,
          reduceCtorEq, if_true, List.nil_append, ih]
        omega

private theorem gespeicherteNamen_zaehler (name : List Char) (stack : List Fortsetzung) :
    zaehleName name (gespeicherteNamen stack) = gespeicherteNameAnzahl name stack := by
  induction stack with
  | nil => rfl
  | cons k rest ih =>
      cases named : k.funktion with
      | none =>
        simp only [gespeicherteNamen, gespeicherteNameAnzahl]
        rw [named]
        change zaehleName name ((none : Option (List Char)).toList ++ gespeicherteNamen rest) =
          (if (none : Option (List Char)) == some name then 1 else 0) + gespeicherteNameAnzahl name rest
        simp only [Option.toList_none, List.nil_append, zaehleName, Nat.zero_add]
        have noOption : ((none : Option (List Char)) == some name) = false := rfl
        simp only [noOption, reduceCtorEq, if_false, Nat.zero_add]
        exact ih
      | some f =>
        simp only [gespeicherteNamen, gespeicherteNameAnzahl]
        rw [named]
        change zaehleName name ((some f.val : Option (List Char)).toList ++ gespeicherteNamen rest) =
          (if (some f.val : Option (List Char)) == some name then 1 else 0) + gespeicherteNameAnzahl name rest
        simp only [Option.toList_some, List.cons_append, zaehleName, List.mem_cons, Option.some.injEq]
        change (if f.val == name then 1 else 0) + zaehleName name (gespeicherteNamen rest) =
          (if f.val == name then 1 else 0) + gespeicherteNameAnzahl name rest
        rw [ih]

private theorem kernelNamen_sublist_aux {before after} (source : UnitBody before after) :
    List.Sublist ((funktionsKerne source).map (fun entry => entry.1.val))
      ((alleFunktionen source).map Subtype.val) := by
  induction source with
  | done => exact List.Sublist.slnil
  | step first rest ih =>
      cases first with
      | function name ordinary params result valid measure body distinct returns effects _ =>
        simp only [funktionsKerne, alleFunktionen, List.map_cons]
        exact List.Sublist.cons_cons _ ih
      | _ => simpa only [funktionsKerne, alleFunktionen] using ih

private theorem kernelNamen_nodup_aux {before after} (source : UnitBody before after)
    (nodup : ((alleFunktionen source).map Subtype.val).Nodup) :
    ((funktionsKerne source).map (fun entry => entry.1.val)).Nodup :=
  List.Nodup.sublist (kernelNamen_sublist_aux source) nodup

private theorem name_in_kernels_aux {before after} (source : UnitBody before after) :
    ∀ (name : Identifier) (kern : FunktionsKern), findeKern source name = some kern →
      name.val ∈ (funktionsKerne source).map (fun entry => entry.1.val) := by
  induction source with
  | done => intro name kern found; cases found
  | step first rest ih =>
      intro name kern found
      cases first with
      | function fn ordinary params result valid measure body distinct returns effects _ =>
        rw [findeKern] at found
        split at found
        · rename_i eqn
          cases found
          have fnEq : fn = name := Subtype.ext (beq_iff_eq.mp eqn)
          subst fn
          simp only [funktionsKerne, List.map_cons]
          exact List.mem_cons_self
        · have mem := ih name kern found
          simp only [funktionsKerne, List.map_cons]
          exact List.mem_cons_of_mem _ mem
      | _ =>
        have mem := ih name kern found
        simpa only [funktionsKerne] using mem

private theorem gespeicherterName_deklariert_aux (u : Ast.Unit) (stack : List Fortsetzung)
    (declared : ∀ k ∈ stack, ∀ name, k.funktion = some name →
      ∃ kern, findeKern u.2 name = some kern) :
    ∀ x ∈ gespeicherteNamen stack, x ∈ (funktionsKerne u.2).map (fun entry => entry.1.val) := by
  induction stack with
  | nil => intro x mem; cases mem
  | cons k rest ih =>
      intro x mem
      have restDecl : ∀ j ∈ rest, ∀ name, j.funktion = some name →
          ∃ kern, findeKern u.2 name = some kern := by
        intro j mem name named
        exact declared j (List.mem_cons_of_mem k mem) name named
      cases named : k.funktion with
      | none =>
        simp only [gespeicherteNamen, named, Option.map_none, Option.toList_none, List.nil_append] at mem
        exact ih restDecl x mem
      | some f =>
        simp only [gespeicherteNamen, named, Option.map_some, Option.toList_some, List.cons_append,
          List.mem_cons] at mem
        rcases mem with eq | memRest
        · obtain ⟨kern, found⟩ := declared k (List.mem_cons_self : k ∈ k :: rest) f named
          simpa only [eq] using name_in_kernels_aux u.2 f kern found
        · exact ih restDecl x memRest

/-- The saved function count is the sum of the per-name counts over all declared
    kernels, provided every saved name is declared. -/
theorem gespeicherteFunktionAnzahl_alsSumme {u : Ast.Unit} {stack : List Fortsetzung}
    (nodup : ((alleFunktionen u.2).map Subtype.val).Nodup)
    (declared : ∀ k ∈ stack, ∀ name, k.funktion = some name →
      ∃ kern, findeKern u.2 name = some kern) :
    gespeicherteFunktionAnzahl stack =
      (funktionsKerne u.2).foldl (fun acc entry => acc + gespeicherteNameAnzahl entry.1.val stack) 0 := by
  let names := (funktionsKerne u.2).map (fun entry => entry.1.val)
  have namesNodup : names.Nodup := kernelNamen_nodup_aux u.2 nodup
  have listedSub : ∀ x ∈ gespeicherteNamen stack, x ∈ names := by
    dsimp only [names]
    exact gespeicherterName_deklariert_aux u stack declared
  have counted := sum_zaehleName_verteilt namesNodup listedSub
  have zaehlerEq :
      (names.map (fun n => zaehleName n (gespeicherteNamen stack))).sum =
        (funktionsKerne u.2).foldl (fun acc entry => acc + gespeicherteNameAnzahl entry.1.val stack) 0 := by
    rw [foldl_add_eq_map_sum]
    apply congrArg List.sum
    dsimp only [names]
    rw [List.map_map]
    apply List.map_congr_left
    intro entry mem
    exact gespeicherteNamen_zaehler entry.1.val stack
  have lengthEq : (gespeicherteNamen stack).length = gespeicherteFunktionAnzahl stack :=
    gespeicherteNamen_laenge stack
  rw [← lengthEq, ← counted]
  exact zaehlerEq

/-- Cut-level placement of installed measures. Every saved activation of a
    measured function carries a measure, a measure-less function is never held
    twice, and the running frame at its check is fresh. -/
def MassLage (u : Ast.Unit) (r : Rahmen) : Prop :=
  (∀ k ∈ r.fortsetzungen, ∀ name, k.funktion = some name →
      ∃ kern, findeKern u.2 name = some kern ∧
        (kern.mass.isSome → k.mass.isSome)) ∧
  (∀ k ∈ r.fortsetzungen, ∀ name kern, k.funktion = some name →
      findeKern u.2 name = some kern → kern.mass = none →
      gespeicherteNameAnzahl name.val r.fortsetzungen ≤ 1) ∧
  (∀ name kern slot, r.funktion = some name → findeKern u.2 name = some kern →
      kern.mass.isSome →
      (programm u).code[r.pc]? = some (Befehl.pruefeMass slot) → r.mass = none)

/-- The placement condition holds at every loaded cut of every admitted run.
    Its transport along the run is the open step of this slice. -/
def MassLageAussage : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) {h : Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)}, Laeufe (einheitMitSchranken P u) h ρ →
    ∀ t c s, ρ.zeit.zustand t = some s → MassLage u.baum (s.lokal c)

end Gabbro.Core.Beobachtung
