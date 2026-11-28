module

public import Core.Ast.Aggregate.InternalState.Bounds
public import Core.Ast.Semantik.Elaborierung
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A direct array read has no bounds branch. The index has already been shown in
    range at the source cut. Its proof is erased before execution. -/
def lowerArrayRead (frame : Rahmen) (dst : Nat) (element : Ty .value)
    (values : Vector (Wert element) count) (index : Fin count) : Rahmen :=
  frame.schreibe dst (some ⟨element, values[index]⟩)

def lowerTextRead (frame : Rahmen) (dst : Nat) (text : TextValue capacity)
    (offset : Fin text.bytes.size) : Rahmen :=
  frame.schreibe dst (some ⟨.int 0 255, byteValue text.bytes[offset]⟩)

def lowerSlice (frame : Rahmen) (dst : Nat) (text : TextValue capacity)
    (first past : Nat) (_ordered : first ≤ past) (_inBounds : past ≤ text.bytes.size) : Rahmen :=
  frame.schreibe dst (some ⟨.text capacity, text.slice first past⟩)

def lowerLocalRead (frame : Rahmen) (dst : Nat) (index : Fin frame.lokale.length) : Rahmen :=
  frame.schreibe dst (frame.lokale.get index)

def lowerDrop (frame : Rahmen) (n : Nat) (_fits : n ≤ frame.lokale.length) : Rahmen :=
  { frame with pc := frame.pc + 1, lokale := frame.lokale.drop n }

def lowerCell (region count : Nat) (index : Fin count) : Zelle :=
  .region region index.val

/-- The direct array transfer agrees with the reference at the actual array and index. -/
def DirectArrayReadAussage : Prop :=
  ∀ (frame : Rahmen) base element count (values : Vector (Wert element) count) (index : Ganzzahl)
      (nonnegative : 0 ≤ index.zahl.wert) (inBounds : index.zahl.wert.toNat < count),
    (frame.temp base).bind (wertAls (.array element count)) = some values →
    frame.zahl (base + 1) = some index →
    (Befehl.liesArray base element count).auswerten frame =
      lowerArrayRead frame base element values ⟨index.zahl.wert.toNat, inBounds⟩

/-- The direct byte read uses the current text length. -/
def DirectTextReadAussage : Prop :=
  ∀ (frame : Rahmen) base capacity (text : TextValue capacity) (index : Ganzzahl)
      (nonnegative : 0 ≤ index.zahl.wert) (inBounds : index.zahl.wert.toNat < text.bytes.size),
    (frame.temp base).bind (wertAls (.text capacity)) = some text →
    frame.zahl (base + 1) = some index →
    (Befehl.textIndex base capacity).auswerten frame =
      lowerTextRead frame base text ⟨index.zahl.wert.toNat, inBounds⟩

/-- The direct slice takes the ordered half-open span inside the current text. -/
def DirectSliceAussage : Prop :=
  ∀ (frame : Rahmen) base capacity (text : TextValue capacity) (first last : Ganzzahl)
      (valid : 0 ≤ first.zahl.wert ∧ first.zahl.wert ≤ last.zahl.wert ∧
        last.zahl.wert ≤ (text.bytes.size : Int)),
    (frame.temp base).bind (wertAls (.text capacity)) = some text →
    frame.zahl (base + 1) = some first → frame.zahl (base + 2) = some last →
    (Befehl.substring base capacity).auswerten frame =
      lowerSlice frame base text first.zahl.wert.toNat last.zahl.wert.toNat
        (by have := valid.2.1; omega) (by have := valid.1; have := valid.2; omega)

def DirectSlotLoweringAussage : Prop :=
  (∀ (frame : Rahmen) dst (index : Fin frame.lokale.length),
    (Befehl.lesen dst index.val).auswerten frame = lowerLocalRead frame dst index) ∧
  (∀ (frame : Rahmen) n (fits : n ≤ frame.lokale.length),
    (Befehl.blockEnde n).auswerten frame = lowerDrop frame n fits) ∧
  (∀ (frame : Rahmen) region slot count (index : Fin count),
    frame.ganz slot = some (index.val : Int) →
    frame.zelle region slot = lowerCell region count index)

theorem directSlotLowering : DirectSlotLoweringAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro frame dst index
    simp only [Befehl.auswerten, lowerLocalRead, List.get_eq_getElem,
      getElem?_pos frame.lokale index.val index.isLt, Option.join, Option.bind_some, id_eq]
  · exact fun _ _ _ => rfl
  · intro frame region slot count index found
    simp only [Rahmen.zelle, found, Int.natCast_nonneg, if_true, Int.toNat_natCast, lowerCell]

/-- Classify covered numeric operations and decode their operands with the same
    dispatch. An absent decoder means no obligation in this fragment. A decoder
    that fails means the operands have not been established. -/
def numericOperandDecoder : Befehl → Option (Rahmen → Option (List (Span Int)))
  | .lesen _ i | .zuweisen _ i _ | .setzeRecordFeld _ i .. =>
    some fun frame => some [Span.index i frame.lokale.length]
  | .blockEnde n => some fun frame => some [Span.length n frame.lokale.length]
  | .liesArray base _ count => some fun frame => do
    let i ← frame.ganz (base + 1)
    return [Span.index i count]
  | .textIndex base capacity => some fun frame => do
    let text ← (frame.temp base).bind (wertAls (.text capacity))
    let i ← frame.ganz (base + 1)
    return [Span.index i text.bytes.size]
  | .substring base capacity => some fun frame => do
    let text ← (frame.temp base).bind (wertAls (.text capacity))
    let first ← frame.ganz (base + 1)
    let last ← frame.ganz (base + 2)
    return [⟨first, last, text.bytes.size⟩]
  | .textLength base capacity => some fun frame => do
    let text ← (frame.temp base).bind (wertAls (.text capacity))
    return [Span.length text.bytes.size capacity]
  | _ => none

def NumericOperands (frame : Rahmen) (b : Befehl) : Option (List (Span Int)) :=
  match numericOperandDecoder b with
  | some decode => decode frame
  | none => some []

end Gabbro.Core.Ast.InternalState
