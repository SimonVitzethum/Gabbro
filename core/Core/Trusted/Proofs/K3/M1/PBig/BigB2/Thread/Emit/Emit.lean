module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Dist

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitting step of the thread classification for `p_big` over machine B,
  with the generation facts indexed by the execution index: at the emitting
  index `i` the step keeps `GenB` at `i + 1`. A created handle is labelled `0`
  by `hall0`; a handle unchanged by the step and live at `i` stays live at
  `i + 1` unless the event at `i` ends it: an allocation at its base is
  excluded by disjointness (the free or crash between the overlapping cells
  would be an event of this thread before `i`, hence in its event list), a free
  at its base by the distinctness of active live bases (the freed register is
  active and live at the free address) or, for the freed register itself, by
  the successor address leaving its range; a freshly allocated handle is live
  at `i + 1` by its allocation over the top label. The full step to the next
  thread index is in `EmitB`.
-/

/-- The successor address of an emitting step of `p_big` advances by one, or stays
    (a waiting lock). -/
theorem emit_pc_big {M : CodeModel} (F : PBigFacts M) {x : Execution} {hw : Hw}
    {dur : Instr → Nat} {c : Ctx} {i : Nat} {e : Ev} {t t' : TCtl} {ins : Instr}
    (hins : (M.code p_big).instr t.pc = some ins)
    (hem : Emits x hw dur c i (t.atJoin (M.code p_big).joinAt) ins e t') :
    t'.pc = t.pc + 1 ∨ t'.pc = t.pc := by
  cases hem <;> first
    | exact Or.inl rfl
    | exact Or.inr rfl

end Gabbro.Core.Goal.M1.BigB
