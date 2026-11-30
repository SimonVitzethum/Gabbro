/-
  File:      Core/Ast/Aggregate/Protocol/Step.lean
  Subject:   The typed message queue and the one-step channel relation for session protocols
             (`dokumente/PLAN-COMPILER-READY.md` B34). Each endpoint carries its remaining
             protocol; messages in the shared queue carry the type declared by the sender.
-/
module

public import Core.Ast.Aggregate.Protocol.WellFormed

@[expose] public section

namespace Gabbro.Core.Ast.Protocol

/-- A queued item is either a typed data message or a selected branch label. -/
inductive Message where
  | data (t : Ty .value) (tag : Nat)
  | label (l : Label)
  deriving DecidableEq

/-- One connected channel: the two endpoint states and the messages in flight. -/
structure ChanConfig where
  left : Protocol
  right : Protocol
  queue : List Message

/-- A single action of one endpoint. `send`/`choose` append to the queue, `recv`/`offer` consume
    its head, and `tau` unfolds a recursion without touching the queue. Branch steps name the
    index of the selected arm, so a dual endpoint selects the mirrored arm at the same index. -/
inductive ChanStep : ChanConfig → ChanConfig → Prop where
  | sendL (t : Ty .value) (k pR : Protocol) (q : List Message) (v : Nat) :
      ChanStep ⟨.send t k, pR, q⟩ ⟨k, pR, q ++ [.data t v]⟩
  | sendR (t : Ty .value) (k pL : Protocol) (q : List Message) (v : Nat) :
      ChanStep ⟨pL, .send t k, q⟩ ⟨pL, k, q ++ [.data t v]⟩
  | recvL (t : Ty .value) (k pR : Protocol) (q : List Message) (v : Nat) :
      ChanStep ⟨.recv t k, pR, .data t v :: q⟩ ⟨k, pR, q⟩
  | recvR (t : Ty .value) (k pL : Protocol) (q : List Message) (v : Nat) :
      ChanStep ⟨pL, .recv t k, .data t v :: q⟩ ⟨pL, k, q⟩
  | chooseL (arms : List (Label × Protocol)) (idx : Nat) (l : Label) (k pR : Protocol)
      (q : List Message) (h : arms[idx]? = some (l, k)) :
      ChanStep ⟨.choose arms, pR, q⟩ ⟨k, pR, q ++ [.label l]⟩
  | chooseR (arms : List (Label × Protocol)) (idx : Nat) (l : Label) (k pL : Protocol)
      (q : List Message) (h : arms[idx]? = some (l, k)) :
      ChanStep ⟨pL, .choose arms, q⟩ ⟨pL, k, q ++ [.label l]⟩
  | offerL (arms : List (Label × Protocol)) (idx : Nat) (l : Label) (k pR : Protocol)
      (q : List Message) (h : arms[idx]? = some (l, k)) :
      ChanStep ⟨.offer arms, pR, .label l :: q⟩ ⟨k, pR, q⟩
  | offerR (arms : List (Label × Protocol)) (idx : Nat) (l : Label) (k pL : Protocol)
      (q : List Message) (h : arms[idx]? = some (l, k)) :
      ChanStep ⟨pL, .offer arms, .label l :: q⟩ ⟨pL, k, q⟩
  | tauL (n : Label) (body pR : Protocol) (q : List Message) :
      ChanStep ⟨.mu n body, pR, q⟩ ⟨(Protocol.mu n body).unfold, pR, q⟩
  | tauR (n : Label) (body pL : Protocol) (q : List Message) :
      ChanStep ⟨pL, .mu n body, q⟩ ⟨pL, (Protocol.mu n body).unfold, q⟩

/-- A complete (possibly empty) sequence of channel steps. -/
inductive ChanRun : ChanConfig → ChanConfig → Prop where
  | nil (c : ChanConfig) : ChanRun c c
  | cons {c c' c'' : ChanConfig} (step : ChanStep c c') (run : ChanRun c' c'') : ChanRun c c''

end Gabbro.Core.Ast.Protocol
