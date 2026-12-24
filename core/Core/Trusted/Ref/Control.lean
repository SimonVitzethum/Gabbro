module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees

/- The control of a context of machine A and what its instructions read from the reference state: registers with their
  labels, the open branches, the write a load names and the answer an effect cites. `Code` gives the instructions their
  meaning over these. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The handle an empty handle register holds: read-only and with no rights; it grants nothing a context does not hold
    already (an allocation at address zero, generation zero, shares its address and generation). -/
def noCap : Cap := { loc := 0, gen := 0, write := false }

/-- The control of context `c` at its entry. -/
def Ctl.init (code : Code) (c : Ctx) : Ctl :=
  { pc := code.entry c, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- The entry control with unknown provenance: every number and handle register at the top label
    (`1 <<< 64`), values zero. A register a program overwrites (`Ctl.set` at the open-control label,
    which is `0` before any branch) loses the top label; one it reads first carries it into every
    step, branch and store that uses it, so boot-code contents never pass as public data. -/
def Ctl.freeInit (code : Code) (c : Ctx) : Ctl :=
  { Ctl.init code c with lab := fun _ => 1 <<< 64, capLab := fun _ => 1 <<< 64 }

/-- The controls a loader may hand over at a start: every context at its entry, number registers any word `< 2 ^ 64`,
    handle registers any handle with location `< 2 ^ 64` (generations unbounded), all at the top label (`1 <<< 64`):
    unknown provenance is top, never public. No declarable public entry parameter: no text form hands a register over at
    a declared label, so a public boot argument must arrive by a declared answer or memory. Remaining bookkeeping
    canonical (no answer taken, no open branch, no release value): a loader forges no release/answer authority, but a
    value it leaves is marked unknown-origin, and reading a register before writing it branches/sends/stores at top
    label. -/
def AdmissibleCtlOne (code : Code) (c : Ctx) (l : Ctl) : Prop :=
  l.pc = code.entry c ∧ (∀ r, l.lab r = 1 <<< 64 ∧ l.capLab r = 1 <<< 64 ∧
    l.msgLab r = 0 ∧ l.rel r = false ∧ l.msg r = none ∧ l.taken r = 0 ∧
    l.reg r < 2 ^ 64 ∧ (l.cap r).loc < 2 ^ 64) ∧ l.ctl = []

/-- The controls a loader may hand over at a start: every context admissible (`AdmissibleCtlOne`). -/
def AdmissibleCtl (code : Code) (ctl : Ctx → Ctl) : Prop :=
  ∀ c, AdmissibleCtlOne code c (ctl c)

/-- Continue at the next address. -/
def Ctl.next (l : Ctl) : Ctl := { l with pc := l.pc + 1 }

/-- The control after protecting handle register `k`: continue at the next address, and every register of this context
    holding a copy of the same cell (same `loc` and `gen`) now holds its read-only copy, as the reference state's held
    list does; registers of other contexts are untouched (they are other controls), and a copy another context holds by
    grant or share is untouched. -/
def Ctl.protectNext (l : Ctl) (k : Reg) : Ctl :=
  { l.next with cap := fun r =>
      if (l.cap r).loc = (l.cap k).loc ∧ (l.cap r).gen = (l.cap k).gen
        then { l.cap r with write := false } else l.cap r }

/-- The control after a domain switch: the next instruction, with every register empty (no value, label, handle or
    message of the old domain stays in a register; data passes between domains only through memory). -/
def Ctl.cleared (l : Ctl) : Ctl :=
  { pc := l.pc + 1, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Set a register to a value of label `lb`, a word: the register keeps its low 64 bits, as the hardware does; it is no
result of a release function. -/
def Ctl.set (l : Ctl) (r : Reg) (v lb : Nat) : Ctl :=
  { l with reg := upd l.reg r (v % 2 ^ 64), lab := upd l.lab r lb, rel := upd l.rel r false }

/-- The control after a read-modify-write: `r` holds what it found, of label `lb`, and the register of an exchange
    whether it was made. -/
def Ctl.found (l : Ctl) (op : RmwOp Reg) (r : Reg) (v lb : Nat) (made : Bool) : Ctl := match op with
  | .cas e _ => (l.set r v lb).set e made.toNat (joinLabel lb (l.lab e))
  | _ => l.set r v lb

/-- Set a register to the result `v` of a release function (where `rel` says so), of label `lb`. -/
def Ctl.setRel (l : Ctl) (r : Reg) (v lb : Nat) (rel : Bool := true) : Ctl :=
  { l.set r v lb with rel := upd l.rel r rel }

/-- The label of the open control: every branch not yet joined. -/
def Ctl.ctlLab (l : Ctl) : Nat := l.ctl.foldl (fun a e => a ||| e.1) 0

/-- The control after a branch on `r` to `t`: the branch's label opens on the control. -/
def Ctl.branched (l : Ctl) (r : Reg) (t : Nat) : Ctl :=
  { l with pc := t, ctl := (l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0, l.pc) ::
      l.ctl.filter fun e => e.2 != l.pc }

/-- Put a handle into a handle register and continue at the next address. -/
def Ctl.withCap (l : Ctl) (k : Reg) (cap : Cap) : Ctl := { l with cap := upd l.cap k cap, pc := l.pc + 1 }

/-- The label of the handle in handle register `k`. -/
def Ctl.withCapLab (l : Ctl) (k : Reg) (cl : Nat) : Ctl := { l with capLab := upd l.capLab k cl }

/-- The kind of an allocation from its number. -/
def kindOf : Nat → Kind
  | 0 => .data
  | 1 => .key
  | 3 => .device
  | _ => .nonce

/-- The index of the last event that writes one of the bytes `p` of `l`, if any. -/
def lastWriteAt (es : List Event) (l : Loc) (p : Bytes := {}) : Option Nat :=
  (List.range es.length).reverse.find? fun i =>
    match es[i]? with
    | some e => e.kind.writes && decide (e.loc = l) && e.part.meets p
    | none => false

/-- The write a load of the bytes `p` of `l` reads from: the last write of one of them, while it still holds what the
    current word holds there. -/
def readsFrom (s : State) (l : Loc) (p : Bytes := {}) : Option Nat :=
  match lastWriteAt s.events l p with
  | some i => if (s.events[i]?.map fun e => p.keep e.value) = some (p.keep (s.word l)) then some i else none
  | none => none

/-- The newest answer to question `q` that context `c` received. -/
def newestReceived (s : State) (c : Ctx) (q : Nat) : Option Msg :=
  ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = q)).getLast?).map Prod.snd

/-- Context `c` has an open question `q`: in this start it asked `q` more often than answers to `q` reached it. Every
    answer counts, one that came before the question or came twice too: it is there for the next question. -/
def openAsk (s : State) (c : Ctx) (q : Nat) : Prop :=
  s.received.countP (fun p => p.1 == c && p.2.qid == q) < s.askedBy.count (c, q)

open Classical in
/-- What a take of question `q` shows context `c`: nothing while the question is open, else the newest answer. A
    question never asked shows what arrived, as the messages of a link. -/
noncomputable def shownAnswer (s : State) (c : Ctx) (q : Nat) : Option Msg :=
  if openAsk s c q then none else newestReceived s c q

/-- The answer an effect cites as its authority: the newest answer to the question in the register `q` that context `c`
    received, or, when the instruction names a question register (`some q`) but no answer to it has arrived, a phantom
    answer no receipt carries (payload `2 ^ 64`, which no receipt bears), so an effect citing a missing answer fails
    provenance and currency visibly instead of passing unauthorised. -/
def authMsg (s : State) (c : Ctx) (l : Ctl) : Option Reg → Option Msg
  | none => none
  | some q => (newestReceived s c (l.reg q)).getD ⟨l.reg q, 0, 2 ^ 64⟩

/-- The code is closed: every address an instruction can pass control to holds an instruction, so no run
    falls off the end, into a header or blank line, or behind a jump into nothing. -/
def Code.Closed (code : Code) : Prop := ∀ pc i, code.instr pc = some i → ∀ t ∈ i.succs pc, code.instr t ≠ none

/-- The control at its address with the branches that join there closed. -/
noncomputable def Ctl.atJoin (code : Code) (l : Ctl) : Ctl :=
  { l with ctl := l.ctl.filter fun e => code.joinAt e.2 != some l.pc }

/-- The address an access through handle register `k` and offset register `off` names, modulo `2 ^ 64`. -/
def Ctl.addr (l : Ctl) (k off : Reg) : Loc := wrapLoc ((l.cap k).loc + l.reg off)

end Gabbro.Core.Ref
