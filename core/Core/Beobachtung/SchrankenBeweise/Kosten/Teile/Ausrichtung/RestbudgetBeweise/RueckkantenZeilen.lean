module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Rueckschritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A back-edge instruction with its distance. -/
def Rueckkantenbefehl (d : Nat) (b : Befehl) : Prop :=
  b = .zurueckSprung d ∨ ∃ index, b = .forNaechster d index

theorem Rueckkantenbefehl.weite {d : Nat} {b : Befehl} (edge : Rueckkantenbefehl d b) :
    b.rueckweite = d := by
  rcases edge with rfl | ⟨_, rfl⟩ <;> rfl

/-- An instruction can still move an activation. -/
def Beweglich (b : Befehl) : Prop := ∃ r : Rahmen, (b.auswerten r).Aktiv

/-- No reachable back edge of a straight-line band can move an activation. -/
def KeinBackbefehl (code : List Befehl) : Prop :=
  ∀ (i d : Nat) (b : Befehl), code[i]? = some b → Rueckkantenbefehl d b → ¬ Beweglich b

private theorem halt_nichtAktiv (r : Rahmen) (reason : Abschluss) : ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

theorem KeinBackbefehl.nil : KeinBackbefehl [] := by
  unfold KeinBackbefehl
  intro i d b lookup
  simp only [List.getElem?_nil] at lookup
  cases lookup

theorem KeinBackbefehl.einzel {b : Befehl} (no : ∀ d, Rueckkantenbefehl d b → ¬ Beweglich b) :
    KeinBackbefehl [b] := by
  unfold KeinBackbefehl
  intro i d instr lookup edge
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst instr
      exact no d edge
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil] at lookup; cases lookup

theorem KeinBackbefehl.append {code tail : List Befehl}
    (front : KeinBackbefehl code) (back : KeinBackbefehl tail) :
    KeinBackbefehl (code ++ tail) := by
  unfold KeinBackbefehl at front back ⊢
  intro i d instr lookup edge moving
  by_cases inside : i < code.length
  · exact front i d instr ((List.getElem?_append_left inside).symm.trans lookup) edge moving
  · exact back (i - code.length) d instr
      ((List.getElem?_append_right (Nat.le_of_not_gt inside)).symm.trans lookup) edge moving

private theorem forNaechster_pc_null (index : Ty .value) (frame : Rahmen) :
    ((Befehl.forNaechster 0 index).auswerten frame).pc = frame.pc := by
  simp only [Befehl.auswerten, Id.run]
  repeat' first | rfl | split

private theorem ausdruckscode_keinBack {code : List Befehl} (h : Ausdruckscode code) :
    KeinBackbefehl code := by
  unfold KeinBackbefehl Rueckkantenbefehl
  intro i d b lookup back moving
  obtain ⟨r, active⟩ := moving
  have step := h i b lookup
  rcases back with rfl | ⟨index, rfl⟩
  · have hd : d = 0 := by
      simpa only [Befehl.Ausdrucksschritt, Befehl.rueckweite] using step.1
    subst d
    have moved := step.2 r
    rcases moved with ⟨lt, _, _⟩ | halted
    · simp only [Befehl.auswerten] at lt
      omega
    · rw [halted] at active
      exact (halt_nichtAktiv r _ active).elim
  · have hd : d = 0 := by
      simpa only [Befehl.Ausdrucksschritt, Befehl.rueckweite] using step.1
    subst d
    have moved := step.2 r
    rcases moved with ⟨lt, _, _⟩ | halted
    · rw [forNaechster_pc_null] at lt
      omega
    · rw [halted] at active
      exact (halt_nichtAktiv r _ active).elim

theorem expr_keinBack (slot : Nat) (tree : Expr scope type) :
    KeinBackbefehl (expr slot tree).code :=
  ausdruckscode_keinBack (expr_ausdruckscode slot tree)

theorem keinBack_einzel_von (b : Befehl) (no : ∀ d, ¬ Rueckkantenbefehl d b) :
    KeinBackbefehl [b] :=
  KeinBackbefehl.einzel (fun d edge => (no d edge).elim)

theorem optionOperand_keinBack (slot : Nat) (value : OptionInitializer scope count) :
    KeinBackbefehl (optionOperand slot value).code := by
  cases value with
  | absent =>
      simpa only [optionOperand, Fragment.leer] using (KeinBackbefehl.nil : KeinBackbefehl [])
  | present value _ => simpa only [optionOperand] using expr_keinBack slot value

theorem argsCode_keinBack (slot : Nat) (args : List (TypedExpr scope)) :
    KeinBackbefehl (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => simpa only [argsCode, Fragment.leer] using (KeinBackbefehl.nil : KeinBackbefehl [])
  | cons head tail ih =>
      simpa only [argsCode, Fragment.anhaengen] using
        KeinBackbefehl.append (expr_keinBack slot head.2) (ih (slot + 1))

theorem callInstruction_keinBack (call : DirectCall scope) (bind : Option (Ty .value)) :
    KeinBackbefehl (Fragment.einzel (callInstruction call bind)).code := by
  change KeinBackbefehl [callInstruction call bind]
  apply KeinBackbefehl.einzel
  intro d h
  simp only [callInstruction, Rueckkantenbefehl, reduceCtorEq, false_or, exists_false] at h

theorem optionInstruction_keinBack (slot : Nat) (value : OptionInitializer scope count) :
    KeinBackbefehl (Fragment.einzel (optionInstruction slot value)).code := by
  change KeinBackbefehl [optionInstruction slot value]
  apply KeinBackbefehl.einzel
  intro d h
  simp only [optionInstruction, Rueckkantenbefehl, reduceCtorEq, false_or, exists_false] at h

theorem accessCode_keinBack (form : Access before after) : KeinBackbefehl (accessCode form).code := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | apply KeinBackbefehl.append
      | exact expr_keinBack _ _
      | exact keinBack_einzel_von _ (fun d h => by rcases h with h | ⟨_, h⟩ <;> cases h)

/-- A reachable back edge of an aligned profile finds its target row one tick
    below the edge row, with the source and destination in the same band. -/
def BackPairSupply (code : List Befehl) (rows : KostenRestProfil) : Prop :=
  rows.length = code.length ∧
  ∀ (i d : Nat) (b : Befehl), code[i]? = some b → Rueckkantenbefehl d b → Beweglich b →
    ∃ next, rows[i]? = some (next.zahle 1) ∧ d ≤ i ∧ rows[i - d]? = some next

theorem BackPairSupply.of_keinBack {code : List Befehl} {rows : KostenRestProfil}
    (length : rows.length = code.length) (clean : KeinBackbefehl code) : BackPairSupply code rows := by
  refine ⟨length, ?_⟩
  intro i d b lookup back moving
  exact (clean i d b lookup back moving).elim

theorem BackPairSupply.append {code tail : List Befehl} {rows tailRows : KostenRestProfil}
    (front : BackPairSupply code rows) (back : BackPairSupply tail tailRows) :
    BackPairSupply (code ++ tail) (rows ++ tailRows) := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  constructor
  · simp only [List.length_append, len, tailLen]
  · intro i d b lookup edge moving
    by_cases inside : i < code.length
    · obtain ⟨next, row, bound, target⟩ :=
        step i d b ((List.getElem?_append_left inside).symm.trans lookup) edge moving
      refine ⟨next, ?_, bound, ?_⟩
      · rw [List.getElem?_append_left (by rwa [len] : i < rows.length)]
        exact row
      · rw [List.getElem?_append_left (by rw [len]; omega : i - d < rows.length)]
        exact target
    · have lower : code.length ≤ i := Nat.le_of_not_gt inside
      obtain ⟨next, row, bound, target⟩ :=
        tailStep (i - code.length) d b
          ((List.getElem?_append_right lower).symm.trans lookup) edge moving
      refine ⟨next, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by rw [len]; omega : rows.length ≤ i)]
        simpa only [len] using row
      · omega
      · rw [List.getElem?_append_right (by rw [len]; omega : rows.length ≤ i - d)]
        have idx : i - d - rows.length = (i - code.length) - d := by omega
        rw [idx]
        exact target

/-- The same supply after a frame owner has been attached to every row. The
    absent variant covers a body disabled at depth zero. -/
def BackPairSupplyOrt (code : List Befehl) (places : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ (i d : Nat) (b : Befehl), code[i]? = some b → Rueckkantenbefehl d b → Beweglich b →
    ∃ slot target, places[i]? = some slot ∧ d ≤ i ∧ places[i - d]? = some target ∧
      ((∃ owner next, slot = some ⟨owner, next.zahle 1⟩ ∧ target = some ⟨owner, next⟩) ∨
        (slot = none ∧ target = none))

/-- The same supply before an owner is attached to each optional row. -/
def BackPairSupplyOpt (code : List Befehl) (rows : List (Option KostenRestZeile)) : Prop :=
  rows.length = code.length ∧
  ∀ (i d : Nat) (b : Befehl), code[i]? = some b → Rueckkantenbefehl d b → Beweglich b →
    ∃ row target, rows[i]? = some row ∧ d ≤ i ∧ rows[i - d]? = some target ∧
      ((∃ next, row = some (next.zahle 1) ∧ target = some next) ∨
        (row = none ∧ target = none))

theorem BackPairSupply.toOpt {code : List Befehl} {rows : KostenRestProfil}
    (supply : BackPairSupply code rows) : BackPairSupplyOpt code (rows.map some) := by
  obtain ⟨len, step⟩ := supply
  constructor
  · simp only [List.length_map, len]
  · intro i d b lookup edge moving
    obtain ⟨next, row, bound, target⟩ := step i d b lookup edge moving
    refine ⟨some (next.zahle 1), some next, ?_, bound, ?_, Or.inl ⟨next, rfl, rfl⟩⟩
    · rw [List.getElem?_map, row, Option.map_some]
    · rw [List.getElem?_map, target, Option.map_some]

theorem BackPairSupplyOpt.append {code tail : List Befehl}
    {rows tailRows : List (Option KostenRestZeile)}
    (front : BackPairSupplyOpt code rows) (back : BackPairSupplyOpt tail tailRows) :
    BackPairSupplyOpt (code ++ tail) (rows ++ tailRows) := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  constructor
  · simp only [List.length_append, len, tailLen]
  · intro i d b lookup edge moving
    by_cases inside : i < code.length
    · obtain ⟨row, target, here, bound, there, pair⟩ :=
        step i d b ((List.getElem?_append_left inside).symm.trans lookup) edge moving
      refine ⟨row, target, ?_, bound, ?_, pair⟩
      · rw [List.getElem?_append_left (by rwa [len] : i < rows.length)]
        exact here
      · rw [List.getElem?_append_left (by rw [len]; omega : i - d < rows.length)]
        exact there
    · have lower : code.length ≤ i := Nat.le_of_not_gt inside
      obtain ⟨row, target, here, bound, there, pair⟩ :=
        tailStep (i - code.length) d b
          ((List.getElem?_append_right lower).symm.trans lookup) edge moving
      refine ⟨row, target, ?_, ?_, ?_, pair⟩
      · rw [List.getElem?_append_right (by rw [len]; omega : rows.length ≤ i)]
        simpa only [len] using here
      · omega
      · rw [List.getElem?_append_right (by rw [len]; omega : rows.length ≤ i - d)]
        have idx : i - d - rows.length = (i - code.length) - d := by omega
        rw [idx]
        exact there

theorem BackPairSupplyOpt.gesperrt (code : List Befehl) (well : RueckkantenImCode code) :
    BackPairSupplyOpt code (List.replicate code.length none) := by
  constructor
  · simp only [List.length_replicate]
  · intro i d b lookup edge moving
    have inside := (List.getElem?_eq_some_iff.mp lookup).1
    have bound : d ≤ i := by
      rw [← Rueckkantenbefehl.weite edge]
      exact well i b lookup
    refine ⟨none, none, ?_, bound, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [List.getElem?_replicate, if_pos inside]
    · have within : i - d < code.length := by omega
      simp only [List.getElem?_replicate, if_pos within]

theorem BackPairSupplyOpt.mapOwner (owner : Option Identifier) {code : List Befehl}
    {rows : List (Option KostenRestZeile)} (supply : BackPairSupplyOpt code rows) :
    BackPairSupplyOrt code (rows.map (Option.map (KostenRestOrt.mk owner))) := by
  obtain ⟨len, step⟩ := supply
  constructor
  · simp only [List.length_map, len]
  · intro i d b lookup edge moving
    obtain ⟨row, target, here, bound, there, pair⟩ := step i d b lookup edge moving
    rcases pair with ⟨next, rowEq, targetEq⟩ | ⟨rowNone, targetNone⟩
    · rw [rowEq] at here
      rw [targetEq] at there
      refine ⟨some ⟨owner, next.zahle 1⟩, some ⟨owner, next⟩, ?_, bound, ?_, Or.inl ?_⟩
      · rw [List.getElem?_map, here]
        rfl
      · rw [List.getElem?_map, there]
        rfl
      · exact ⟨owner, next, rfl, rfl⟩
    · rw [rowNone] at here
      rw [targetNone] at there
      refine ⟨none, none, ?_, bound, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · rw [List.getElem?_map, here]
        rfl
      · rw [List.getElem?_map, there]
        rfl

theorem BackPairSupply.mapOwner (owner : Option Identifier) {code : List Befehl}
    {rows : KostenRestProfil} (supply : BackPairSupply code rows) :
    BackPairSupplyOrt code (rows.map (fun row => some ⟨owner, row⟩)) := by
  obtain ⟨len, step⟩ := supply
  constructor
  · simp only [List.length_map, len]
  · intro i d b lookup edge moving
    obtain ⟨next, row, bound, target⟩ := step i d b lookup edge moving
    refine ⟨some ⟨owner, next.zahle 1⟩, some ⟨owner, next⟩, ?_, bound, ?_, Or.inl ?_⟩
    · rw [List.getElem?_map, row, Option.map_some]
    · rw [List.getElem?_map, target, Option.map_some]
    · exact ⟨owner, next, rfl, rfl⟩

theorem BackPairSupplyOrt.append {code tail : List Befehl}
    {places tailPlaces : List (Option KostenRestOrt)}
    (front : BackPairSupplyOrt code places) (back : BackPairSupplyOrt tail tailPlaces) :
    BackPairSupplyOrt (code ++ tail) (places ++ tailPlaces) := by
  obtain ⟨len, step⟩ := front
  obtain ⟨tailLen, tailStep⟩ := back
  constructor
  · simp only [List.length_append, len, tailLen]
  · intro i d b lookup edge moving
    by_cases inside : i < code.length
    · obtain ⟨slot, target, here, bound, there, pair⟩ :=
        step i d b ((List.getElem?_append_left inside).symm.trans lookup) edge moving
      refine ⟨slot, target, ?_, bound, ?_, pair⟩
      · rw [List.getElem?_append_left (by rwa [len] : i < places.length)]
        exact here
      · rw [List.getElem?_append_left (by rw [len]; omega : i - d < places.length)]
        exact there
    · have lower : code.length ≤ i := Nat.le_of_not_gt inside
      obtain ⟨slot, target, here, bound, there, pair⟩ :=
        tailStep (i - code.length) d b
          ((List.getElem?_append_right lower).symm.trans lookup) edge moving
      refine ⟨slot, target, ?_, ?_, ?_, pair⟩
      · rw [List.getElem?_append_right (by rw [len]; omega : places.length ≤ i)]
        simpa only [len] using here
      · omega
      · rw [List.getElem?_append_right (by rw [len]; omega : places.length ≤ i - d)]
        have idx : i - d - places.length = (i - code.length) - d := by omega
        rw [idx]
        exact there

theorem BackPairSupplyOrt.gesperrt (code : List Befehl) (well : RueckkantenImCode code) :
    BackPairSupplyOrt code (List.replicate code.length none) := by
  constructor
  · simp only [List.length_replicate]
  · intro i d b lookup edge moving
    have inside := (List.getElem?_eq_some_iff.mp lookup).1
    have bound : d ≤ i := by
      rw [← Rueckkantenbefehl.weite edge]
      exact well i b lookup
    refine ⟨none, none, ?_, bound, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [List.getElem?_replicate, if_pos inside]
    · have within : i - d < code.length := by omega
      simp only [List.getElem?_replicate, if_pos within]

end Gabbro.Core.Beobachtung
