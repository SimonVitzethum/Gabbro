module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The factored generic B-thread invariant (assignment K3-BB1, step 1): no per-address
  case analysis in one giant proof. A B invariant is an instruction at the current
  address plus pc-indexed facts `F` about the whole control (the owed correspondence
  for the program at hand lives inside `F`, as the exact pc-indexed clauses dictate).
  One generic step lemma per B step kind (`Silent`, `Emits`, tick, touch, join) takes
  the instruction obligation for `(pc, ins)` as its premise; the obligation per
  instruction kind is a separate, small statement to be proved per segment. Nothing
  here mentions `p_big`: parameters are the code and the facts `F`.
-/

/-- The generic B-thread invariant: an instruction stands at the current address and
    the pc-indexed facts `F` hold of the control. -/
def BInv (code : Code) (F : Nat → TCtl → Prop) (t : TCtl) : Prop :=
  ∃ ins, code.instr t.pc = some ins ∧ F t.pc t

/-- The facts of a B invariant. -/
theorem bInv_facts {code : Code} {F : Nat → TCtl → Prop} {t : TCtl}
    (ht : BInv code F t) : F t.pc t := by
  obtain ⟨_, _, hf⟩ := ht
  exact hf

/-- Closing the branches at a join address keeps a generic B invariant, given that
    the facts `F` are stable under closing. -/
theorem bInv_atJoin {code : Code} {F : Nat → TCtl → Prop} {t : TCtl}
    (hF : ∀ {u : TCtl}, F u.pc u → F (u.atJoin code.joinAt).pc (u.atJoin code.joinAt))
    (ht : BInv code F t) : BInv code F (t.atJoin code.joinAt) := by
  obtain ⟨ins, hins, hfacts⟩ := ht
  exact ⟨ins, hins, hF hfacts⟩

/-- The starting control of a context keeps a generic B invariant, given an
    instruction at its entry address and the facts at the entry control. -/
theorem bInv_init {code : Code} {F : Nat → TCtl → Prop} {c : Ctx}
    (hins : ∃ ins, code.instr (code.entry c) = some ins)
    (hF : F (code.entry c) (TCtl.init code c)) : BInv code F (TCtl.init code c) := by
  obtain ⟨ins, hins⟩ := hins
  exact ⟨ins, hins, hF⟩

/-- The tick of an owed instruction keeps a generic B invariant, given that the
    facts `F` do not read the ticked flag in a way the tick breaks. -/
theorem bInv_tick {code : Code} {F : Nat → TCtl → Prop} {t : TCtl} {p : Pending}
    (ht : BInv code F t) (hown : t.owed = some p)
    (hF : F t.pc { t with owed := some { p with ticked := true } }) :
    BInv code F { t with owed := some { p with ticked := true } } := by
  obtain ⟨ins, hins, -⟩ := ht
  exact ⟨ins, hins, hF⟩

/-- The touch of an owed instruction keeps a generic B invariant, given that the
    facts `F` hold once nothing is owed any more. -/
theorem bInv_touch {code : Code} {F : Nat → TCtl → Prop} {t : TCtl} {p : Pending}
    (ht : BInv code F t) (hown : t.owed = some p)
    (hF : F t.pc { t with owed := none }) :
    BInv code F { t with owed := none } := by
  obtain ⟨ins, hins, -⟩ := ht
  exact ⟨ins, hins, hF⟩

/-- The instruction obligation of a silent instruction at `(t.pc, ins)`: every silent
    successor the machine can take, with every owed record the thread can attach whose
    view stands at the fetched address, keeps the invariant. Proved per instruction
    kind (const, arith, jump, branch, take, hash, message reads, pick, flush) in the
    segment files. -/
def SilentObl (code : Code) (F : Nat → TCtl → Prop) {x : Execution}
    {hashf : Nat → Nat → Nat} {c : Ctx} {n : Nat} (t : TCtl) (ins : Instr) : Prop :=
  ∀ t', Silent x hashf c n (t.atJoin code.joinAt) ins t' →
    ∀ (v : View) (tc : Touch) (cell w : Nat), v.pc = t.pc →
      BInv code F { t' with owed := some ⟨ins, v, tc, cell, w, false⟩ }

/-- A silent B step keeps a generic B invariant under its instruction obligation. -/
theorem bInv_silent_step {code : Code} {F : Nat → TCtl → Prop} {x : Execution}
    {hashf : Nat → Nat → Nat} {c : Ctx} {n : Nat} {t t' : TCtl} {ins : Instr}
    (hs : Silent x hashf c n (t.atJoin code.joinAt) ins t')
    (hobl : SilentObl code F (x := x) (hashf := hashf) (c := c) (n := n) t ins) :
    ∀ (v : View) (tc : Touch) (cell w : Nat), v.pc = t.pc →
      BInv code F { t' with owed := some ⟨ins, v, tc, cell, w, false⟩ } :=
  hobl t' hs

/-- The instruction obligation of an emitting instruction at `(t.pc, ins)`: every
    emitted event is allowed and every successor, with every owed record the thread
    can attach whose view stands at the fetched address, keeps the invariant. Proved
    per instruction kind in the segment files. -/
def EmitObl (code : Code) (F : Nat → TCtl → Prop) (Allowed : Ctx → Ev → Prop)
    {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} (t : TCtl)
    (ins : Instr) : Prop :=
  ∀ (e : Ev) (t' : TCtl) (v : View) (tc : Touch) (cell w : Nat),
    Emits x hw dur c i (t.atJoin code.joinAt) ins e t' → v.pc = t.pc →
    Allowed c e ∧ BInv code F { t' with owed := some ⟨ins, v, tc, cell, w, false⟩ }

/-- An emitting B step keeps a generic B invariant and emits an allowed event,
    under its instruction obligation. -/
theorem bInv_emit_step {code : Code} {F : Nat → TCtl → Prop}
    {Allowed : Ctx → Ev → Prop} {x : Execution} {hw : Hw} {dur : Instr → Nat}
    {c : Ctx} {i : Nat} {t t' : TCtl} {ins : Instr} {e : Ev}
    (hem : Emits x hw dur c i (t.atJoin code.joinAt) ins e t')
    (hobl : EmitObl code F Allowed (x := x) (hw := hw) (dur := dur) (c := c) (i := i) t ins) :
    Allowed c e ∧
    ∀ (v : View) (tc : Touch) (cell w : Nat), v.pc = t.pc →
      BInv code F { t' with owed := some ⟨ins, v, tc, cell, w, false⟩ } :=
  ⟨(hobl e t' (t.view ins) (t.touchOf t' ins) 0 0 hem rfl).1,
   fun v tc cell w hv => (hobl e t' v tc cell w hem hv).2⟩

end Gabbro.Core.Goal.M1.BigB
