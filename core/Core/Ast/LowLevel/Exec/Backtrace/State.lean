module

public import Core.Ast.LowLevel.Exec.Backtrace.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Backtrace

/-- One generated stack frame descriptor with the offset inside its code item.
    The descriptor is a name resolved through the frame map, never a number used
    as a code address. `valid` is false when the compiler did not describe the
    frame; an invalid frame sends the walk to the else channel. -/
structure StackFrame where
  descriptor : Nat
  offset : Nat
  valid : Bool
  deriving DecidableEq

/-- One returned frame: a code item value and a position inside it. The code
    component is an identifier, so no returned entry is a raw integer address. -/
structure FrameValue where
  code : Identifier
  offset : Nat

/-- The state the generated walker reads: the current stack region, the frame
    map from descriptors to named code items, the stack bound that caps the walk
    depth, and the destination slots filled by a successful walk. -/
structure BacktraceState where
  stack : List StackFrame := []
  frameMap : List (Nat × Identifier) := []
  stackBound : Nat := 0
  buffers : Nat → List FrameValue := fun _ => []

/-- The frames written into one destination slot; an unwritten slot is empty. -/
def BacktraceState.bufferAt (s : BacktraceState) (buffer : Nat) : List FrameValue :=
  s.buffers buffer

/-- A successful walk replaces exactly one destination slot with the frames it
    read; every other slot keeps its content and the caller's frame is untouched. -/
def BacktraceState.writeBuffer (s : BacktraceState) (buffer : Nat) (values : List FrameValue) :
    BacktraceState :=
  { s with buffers := fun other => if other = buffer then values else s.buffers other }

theorem BacktraceState.writeBuffer_self (s : BacktraceState) (buffer : Nat)
    (values : List FrameValue) : (s.writeBuffer buffer values).bufferAt buffer = values := by
  simp only [BacktraceState.bufferAt, BacktraceState.writeBuffer, if_pos rfl, if_true]

theorem BacktraceState.writeBuffer_other (s : BacktraceState) (buffer other : Nat)
    (values : List FrameValue) (h : other ≠ buffer) :
    (s.writeBuffer buffer values).bufferAt other = s.bufferAt other := by
  simp only [BacktraceState.bufferAt, BacktraceState.writeBuffer, if_neg h]

/-- The named code item of a frame descriptor, resolved from the generated map. -/
def codeName (s : BacktraceState) (descriptor : Nat) : Option Identifier :=
  (s.frameMap.find? (fun p => p.1 == descriptor)).map Prod.snd

/-- The written depth is capped by the stack bound before the walk starts. -/
def backtraceLimit (s : BacktraceState) (depth : Nat) : Nat := min depth s.stackBound

/-- The generated frame walker. It reads only the current stack region and
    recurses on its strict tail, so it terminates on that region. A missing or
    undescribed frame makes the whole walk fail; it never invents a code item. -/
def walkBacktrace (s : BacktraceState) (frames : List StackFrame) (limit : Nat) :
    Option (List FrameValue) :=
  match frames, limit with
  | [], _ => some []
  | _, 0 => some []
  | frame :: rest, n + 1 =>
      if frame.valid = false then none
      else
        match codeName s frame.descriptor with
        | none => none
        | some code =>
            (walkBacktrace s rest n).map
              (fun values => { code := code, offset := frame.offset } :: values)

/-- The length of a successful walk is bounded by its limit. -/
theorem walkBacktrace_length_le (s : BacktraceState) (frames : List StackFrame)
    (limit : Nat) (values : List FrameValue)
    (h : walkBacktrace s frames limit = some values) : values.length ≤ limit := by
  induction frames generalizing limit values with
  | nil =>
      simp only [walkBacktrace] at h
      cases h
      simp only [List.length_nil]
      omega
  | cons frame rest ih =>
      cases hlim : limit with
      | zero =>
          simp only [walkBacktrace, hlim] at h
          cases h
          simp only [List.length_nil]
          omega
      | succ n =>
          cases hv : frame.valid with
          | false =>
              simp only [walkBacktrace, hlim, hv, if_true] at h
              cases h
          | true =>
              cases hc : codeName s frame.descriptor with
              | none =>
                  simp only [walkBacktrace, hlim, hv, if_false, hc] at h
                  cases h
              | some code =>
                  simp only [walkBacktrace, hlim, hv, if_false, hc] at h
                  cases hr : walkBacktrace s rest n with
                  | none =>
                      simp only [hr, Option.map_none] at h
                      cases h
                  | some vs =>
                      simp only [hr, Option.map_some] at h
                      cases h
                      have hle := ih n vs hr
                      simp only [List.length_cons]
                      omega

/-- Every returned code component is the named code item of a described frame. -/
theorem walkBacktrace_named (s : BacktraceState) (frames : List StackFrame)
    (limit : Nat) (values : List FrameValue)
    (h : walkBacktrace s frames limit = some values) :
    ∀ v ∈ values, ∃ descriptor, codeName s descriptor = some v.code := by
  induction frames generalizing limit values with
  | nil =>
      simp only [walkBacktrace] at h
      cases h
      intro v hv
      cases hv
  | cons frame rest ih =>
      cases hlim : limit with
      | zero =>
          simp only [walkBacktrace, hlim] at h
          cases h
          intro v hv
          cases hv
      | succ n =>
          cases hv : frame.valid with
          | false =>
              simp only [walkBacktrace, hlim, hv, if_true] at h
              cases h
          | true =>
              cases hc : codeName s frame.descriptor with
              | none =>
                  simp only [walkBacktrace, hlim, hv, if_false, hc] at h
                  cases h
              | some code =>
                  simp only [walkBacktrace, hlim, hv, if_false, hc] at h
                  cases hr : walkBacktrace s rest n with
                  | none =>
                      simp only [hr, Option.map_none] at h
                      cases h
                  | some vs =>
                      simp only [hr, Option.map_some] at h
                      cases h
                      intro v hvin
                      simp only [List.mem_cons] at hvin
                      rcases hvin with hsame | hmem
                      · cases hsame
                        exact ⟨frame.descriptor, hc⟩
                      · exact ih n vs hr v hmem

end Gabbro.Core.Ast.LowLevel.Backtrace
