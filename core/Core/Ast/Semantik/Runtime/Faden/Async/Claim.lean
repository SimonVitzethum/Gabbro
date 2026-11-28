module

public import Core.Ast.Declaration.AsyncFrameTransfer
public import Core.Ast.Declaration.FutureOwnership
public import Core.Ast.Semantik.Pflichten
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine FutureOwnership

/-- Move the future from its physical local into the private dispatch
    temporary. The second temporary contains a value outside the generated
    frame type, so assigning it at that type clears the original local. -/
def asyncAwaitClaimCode (frameType : Ty .value) (localSlot scratch : Nat) : List Befehl :=
  [.lesen scratch localSlot, .wahrheitswert (scratch + 1) false,
    .zuweisen (scratch + 1) localSlot frameType]

/-- A successful source ownership check and an encoded frame agree on the
    claim. Deeper scopes may shift the physical slot while keeping the
    lexical ownership key fixed. -/
def AsyncAwaitClaimAussage : Prop :=
  ∀ (layout : AsyncFrameLayout) (key localSlot scratch : Nat) (live remaining : Live)
    (frame : Rahmen) (record : Wert layout.type),
    (Event.consume key .awaited).update live = some remaining →
    (frame.lokale[localSlot]?.join.bind (wertAls layout.type)) = some record →
    let claimed := (asyncAwaitClaimCode layout.type localSlot scratch).foldl
      (fun frame b => b.auswerten frame) frame
    Move live (.consume key .awaited) remaining ∧ key ∉ remaining ∧
      claimed.pc = frame.pc + 3 ∧
      claimed.lokale = frame.lokale.set localSlot none ∧
      claimed.lokale[localSlot]?.join = none ∧
      (claimed.temp scratch).bind (wertAls layout.type) = some record ∧
      ∀ other, other ≠ scratch → other ≠ scratch + 1 → claimed.temp other = frame.temp other

theorem asyncAwaitClaim : AsyncAwaitClaimAussage := by
  intro layout key localSlot scratch live remaining frame record checked read
  have move := (Event.update_iff (.consume key .awaited) live remaining).mp checked
  have consumed : key ∉ remaining := by
    cases move
    exact Finset.notMem_erase _ _
  let loaded := (Befehl.lesen scratch localSlot).auswerten frame
  let marked := (Befehl.wahrheitswert (scratch + 1) false).auswerten loaded
  let claimed := (Befehl.zuweisen (scratch + 1) localSlot layout.type).auswerten marked
  have scratchDistinct : scratch ≠ scratch + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  have value : marked.temp (scratch + 1) = some ⟨.bool, false⟩ := Function.update_self _ _ _
  have different : Ty.bool ≠ layout.type := by
    intro eq
    cases eq
  have cleared : claimed.lokale = frame.lokale.set localSlot none := by
    change marked.lokale.set localSlot ((marked.temp (scratch + 1)).bind (wertIn layout.type)) = _
    simp only [value, Option.bind_some, wertIn, wertAls, dif_neg different]
    rfl
  have inBounds : localSlot < frame.lokale.length := by
    by_contra outside
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt outside)] at read
    cases read
  refine ⟨move, consumed, rfl, cleared, ?_, ?_, ?_⟩
  · change claimed.lokale[localSlot]?.join = none
    rw [cleared, List.getElem?_set_self inBounds]
    rfl
  · change (marked.temp scratch).bind (wertAls layout.type) = _
    change ((Function.update loaded.temp (scratch + 1) (some ⟨.bool, false⟩)) scratch).bind
      (wertAls layout.type) = _
    rw [Function.update_of_ne scratchDistinct]
    change ((Function.update frame.temp scratch frame.lokale[localSlot]?.join) scratch).bind
      (wertAls layout.type) = _
    rw [Function.update_self]
    exact read
  · intro other notScratch notMark
    change Function.update (Function.update frame.temp scratch frame.lokale[localSlot]?.join)
      (scratch + 1) (some ⟨.bool, false⟩) other = frame.temp other
    rw [Function.update_of_ne notMark, Function.update_of_ne notScratch]

/-- Every instruction of the claim uses the existing private machine rule. -/
def AsyncAwaitClaimMachineAussage : Prop :=
  ∀ (e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit) (tick : Nat) (actor : Kontext)
    (s : Zustand) (frameType : Ty .value) (localSlot scratch : Nat),
    ∀ b ∈ asyncAwaitClaimCode frameType localSlot scratch,
      let plan := b.plan (s.lokal actor) 0
      let next := b.nach actor s
      (∀ plans u, b.ideal actor s () plans u ↔ plans = [plan] ∧ u = next) ∧
      (∀ plans u, b.impl actor s () plans u ↔ plans = [plan] ∧ u = next) ∧
      FuehrtSchrittAus e tick actor s next plan ⟨[], []⟩ next

theorem asyncAwaitClaimMachine : AsyncAwaitClaimMachineAussage := by
  intro e tick actor s frameType localSlot scratch b member
  have localStep : b.klasse = .lokal := by
    simp only [asyncAwaitClaimCode, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  have privateStep : b.Privat := Or.inl localStep
  refine ⟨b.ideal_privat privateStep actor s (), b.impl_privat privateStep actor s (), ?_⟩
  have executed := b.vollzug e tick actor s privateStep
  rw [b.maschinennach_lokal_ruf (Or.inl localStep)] at executed
  exact executed

def AsyncAwaitClaimErfuellbarAussage : Prop :=
  ∃ (call : AsyncColdCall) (frame : Rahmen) (record : Wert call.layout.type),
    (Event.consume 0 .awaited).update {0} = some ∅ ∧
      (frame.lokale[0]?.join.bind (wertAls call.layout.type)) = some record

theorem asyncAwaitClaim_erfuellbar : AsyncAwaitClaimErfuellbarAussage := by
  let name : Identifier := keywordName 'f' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let call := AsyncColdCall.ofParameters name []
  let record := variantInject call.layout.cases call.initial (PUnit.unit :
    Wert ((call.layout.cases.get call.initial).getD .productEnd))
  let frame := { Rahmen.start [] with lokale := [some ⟨call.layout.type, record⟩] }
  exact ⟨call, frame, record, (Event.update_iff _ _ _).mpr
    (Finset.erase_singleton (a := 0) ▸ .consume (Finset.mem_singleton_self 0)),
    wertAls_selbst record⟩

end Gabbro.Core.Ast.Semantik
