module

public import Core.Ast.Semantik.ProgramForms

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Katalog Maschine

private def snapshotName : Identifier :=
  keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

private def snapshotType : WrittenType := .integer false 8 none

private def snapshotScope : Scope := [snapshotType.binding snapshotName true false]

private def snapshotArgs : Surface.NarrowArgs snapshotScope none :=
  ⟨.here, ⟨trivial, trivial⟩, rfl, 1, 1, le_rfl, .void rfl⟩

private def narrowInput (accepted : Bool) : Nat := if accepted then 1 else 2

private def narrowUnit (accepted : Bool) : Ast.Unit :=
  let source := Expr.lit (scope := []) (narrowInput accepted)
  let body := Block.step
    (Stmt.letMutable (result := none) snapshotName (directName_of_singleton (name := snapshotName) (c := 'x') rfl).1
      snapshotType (by change 1 ≤ 8 ∧ 8 ≤ 64 ∧ (0 : Int) ≤ 0 ∧ 0 ≤ 255 ∧ 255 ≤ 255; omega)
      source (by
        change (0 : Int) ≤ (narrowInput accepted : Int) ∧ (narrowInput accepted : Int) ≤ 255
        cases accepted
        · change (0 : Int) ≤ 2 ∧ (2 : Int) ≤ 255
          omega
        · change (0 : Int) ≤ 1 ∧ (1 : Int) ≤ 255
          omega))
    (.step snapshotArgs.tree.2 .done)
  ⟨[], .step (.function mainName mainName_direct [] none (fun _ member => nomatch member)
    none (.braces body) List.nodup_nil (fun impossible => nomatch impossible) none) .done⟩

private theorem snapshotSteps {p : Fragment} {platform : Plattform} {s : Zustand}
    (b : Befehl) (privat : b.Privat) (head : (p.einheit platform).system.kopf s eintritt = some b) :
    let E := p.einheit platform
    E.system.ISchritt eintritt s () [b.plan (s.lokal eintritt) 0] (b.nach eintritt s) ∧
    E.system.ImplSchritt eintritt s () [b.plan (s.lokal eintritt) 0] (b.nach eintritt s) :=
  ⟨⟨b, head, (b.ideal_privat privat eintritt s () [_] _).2 ⟨rfl, rfl⟩⟩,
   ⟨b, head, (b.impl_privat privat eintritt s () [_] _).2 ⟨rfl, rfl⟩⟩⟩

private theorem advance {p : Fragment} {platform : Plattform} {origin s : Zustand}
    (b : Befehl) (privat : b.Privat) (run : (p.einheit platform).system.IErreichbar origin s)
    (head : (p.einheit platform).system.kopf s eintritt = some b) :
    (p.einheit platform).system.IErreichbar origin (b.nach eintritt s) :=
  .schritt eintritt () [_] run (snapshotSteps b privat head).1

private def narrowHeader : Befehl :=
  .definiere mainName [] none 0 15 false [] none

private def narrowHead (platform : Plattform) (start : AussenStart) (accepted : Bool) : Zustand :=
  let E := (fragment .unit (narrowUnit accepted)).einheit platform
  let instructions := [narrowHeader, .starte mainName, .literal 0 (narrowInput accepted),
    .bindeWert 0 snapshotType.type false]
  instructions.foldl (fun s b => b.nach eintritt s) (I.startzustand E start).2

private def narrowDecision (platform : Plattform) (start : AussenStart) (accepted : Bool) : Zustand :=
  let tests : List Befehl := [.lesen 2 0, .literal 1 1, .vergleichen .le 1, .springeWenn 1 false 5,
    .literal 1 1, .vergleichen .lt 1, .springeWenn 1 true 2]
  let edge := tests.foldl (fun s b => b.nach eintritt s) (narrowHead platform start accepted)
  if accepted then (Befehl.springe 2).nach eintritt edge else edge

private theorem narrowHead_reached (platform : Plattform) (start : AussenStart) (accepted : Bool) :
    let E := (fragment .unit (narrowUnit accepted)).einheit platform
    E.system.IErreichbar (I.startzustand E start).2 (narrowHead platform start accepted) := by
  let p := fragment .unit (narrowUnit accepted)
  let E := p.einheit platform
  let s₀ := (I.startzustand E start).2
  have h₁ := advance (p := p) (platform := platform) (origin := s₀)
    narrowHeader (Or.inl rfl) .start (by cases accepted <;> rfl)
  have h₂ := advance (.starte mainName) (Or.inr (Or.inl rfl)) h₁ (by cases accepted <;> rfl)
  have h₃ := advance (.literal 0 (narrowInput accepted)) (Or.inl rfl) h₂ (by cases accepted <;> rfl)
  exact advance (.bindeWert 0 snapshotType.type false) (Or.inl rfl) h₃ (by cases accepted <;> rfl)

private theorem narrowDecision_reached (platform : Plattform) (start : AussenStart) (accepted : Bool) :
    let E := (fragment .unit (narrowUnit accepted)).einheit platform
    E.system.IErreichbar (narrowHead platform start accepted) (narrowDecision platform start accepted) := by
  let p := fragment .unit (narrowUnit accepted)
  let head := narrowHead platform start accepted
  have h₅ := advance (p := p) (platform := platform) (origin := head) (.lesen 2 0)
    (Or.inl rfl) .start (by cases accepted <;> rfl)
  have h₆ := advance (.literal 1 1) (Or.inl rfl) h₅ (by cases accepted <;> rfl)
  have h₇ := advance (.vergleichen .le 1) (Or.inl rfl) h₆ (by cases accepted <;> rfl)
  have h₈ := advance (.springeWenn 1 false 5) (Or.inl rfl) h₇ (by cases accepted <;> rfl)
  have h₉ := advance (.literal 1 1) (Or.inl rfl) h₈ (by cases accepted <;> rfl)
  have h₁₀ := advance (.vergleichen .lt 1) (Or.inl rfl) h₉ (by cases accepted <;> rfl)
  have h₁₁ := advance (.springeWenn 1 true 2) (Or.inl rfl) h₁₀ (by cases accepted <;> rfl)
  cases accepted
  · exact h₁₁
  · exact advance (.springe 2) (Or.inl rfl) h₁₁ rfl

private theorem narrowUnit_rejected (platform : Plattform) (start : AussenStart) :
    NarrowSourceOutcome platform start snapshotArgs 2 false := by
  let tree := narrowUnit false
  let p := fragment .unit tree
  let head := narrowHead platform start false
  let edge := narrowDecision platform start false
  refine ⟨tree, Ast.print (category := .unit) tree, head, edge, Ast.parse_print _,
    narrowHead_reached platform start false, rfl, rfl, narrowDecision_reached platform start false,
    rfl, rfl, ?_, rfl⟩
  exact snapshotSteps .rueckVoid (Or.inl rfl) (p := p) (platform := platform) (s := edge) rfl

private def narrowedOne : Dynamisch := ⟨.int 1 1, Zahl.literal 1⟩

private theorem acceptedSnapshot (platform : Plattform) (start : AussenStart) :
    (((narrowDecision platform start true).lokal eintritt).temp 2).bind (wertIn (.int 1 1)) =
      some narrowedOne := rfl

private theorem acceptedTail (platform : Plattform) (start : AussenStart) :
    ((narrowDecision platform start true).lokal eintritt).lokale =
      ((narrowHead platform start true).lokal eintritt).lokale := rfl

private theorem acceptedBinding (platform : Plattform) (start : AussenStart) :
    (((Befehl.bindeWert 2 (.int 1 1) false).nach eintritt (narrowDecision platform start true)).lokal
      eintritt).lokale = some narrowedOne :: ((narrowHead platform start true).lokal eintritt).lokale := by
  rw [Befehl.nach_lokal_eigener]
  change (((narrowDecision platform start true).lokal eintritt).temp 2).bind (wertIn (.int 1 1)) ::
    ((narrowDecision platform start true).lokal eintritt).lokale = _
  rw [acceptedSnapshot, acceptedTail]

private theorem narrowAcceptedHead (platform : Plattform) (start : AussenStart) :
    ((fragment .unit (narrowUnit true)).einheit platform).system.kopf
      (narrowDecision platform start true) eintritt = some (.bindeWert 2 (.int 1 1) false) := rfl

private theorem narrowUnit_accepted (platform : Plattform) (start : AussenStart) :
    NarrowSourceOutcome platform start snapshotArgs 1 true := by
  let tree := narrowUnit true
  let p := fragment .unit tree
  let head := narrowHead platform start true
  let edge := narrowDecision platform start true
  refine ⟨tree, Ast.print (category := .unit) tree, head, edge, Ast.parse_print _,
    narrowHead_reached platform start true, rfl, rfl, narrowDecision_reached platform start true,
    rfl, rfl, ?_, ?_⟩
  · exact snapshotSteps (.bindeWert 2 (.int 1 1) false) (Or.inl rfl)
      (p := p) (platform := platform) (s := edge) (narrowAcceptedHead platform start)
  · exact ⟨narrowedOne, acceptedBinding platform start, rfl, rfl⟩

theorem narrow_am_ort (scope : Scope) (result : Option (Ty .value)) : (narrowForm scope result).RegelAmOrt :=
  fun _ => rfl

theorem narrowSource_erfuellbar : NarrowJointAussage := by
  intro platform start
  let form := narrowForm snapshotScope none
  let s := (I.startzustand (form.einheit platform snapshotArgs) start).2
  refine ⟨snapshotScope, snapshotArgs, 1, 2, by omega, ?_,
    narrowUnit_accepted platform start, narrowUnit_rejected platform start⟩
  refine ⟨Ast.print (form.produktion.tree snapshotArgs), s, Ast.parse_print _, rfl, .start, ?_, ?_⟩
  · exact form.realisiert (narrow_am_ort _ _) platform snapshotArgs s rfl rfl rfl rfl
  · intro g guard
    cases guard

end Gabbro.Core.Ast.Semantik
