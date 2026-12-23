module

public import Core.Trusted.Axiomatic.FlowB

/-
  The map of the answers a context took, along its visits in B: it goes on past the tick and the touch of one
  instruction to what the next one takes.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A visit passes the tick and the touch the context owes and then takes an answer: the answer `j` stands in the map
    for its question, whatever stood there before. -/
theorem takenVisitsB_tick_take {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t t' : TCtl} {tk : Nat → Option Nat}
    {p : Pending} {i i' j dm : Nat} {m q : Reg} {evs : List (Nat × Ev)}
    (ho : t.owed = some p) (hp : p.ticked = false) (hins : code.instr t.pc = some (.take m q))
    (hs : Silent x hw.hash c (nextIndex x evs) ({ t with owed := none }.atJoin code.joinAt) (.take m q) t')
    (hd : x.DomainAt c (nextIndex x evs) dm) (hj : (t'.msg m).map Prod.fst = some j)
    (hthr : Thread x code hw c { t' with owed := some ⟨.take m q,
      { t with owed := none }.view x (nextIndex x evs) (.take m q),
      { t with owed := none }.touchOf x (nextIndex x evs) t' (.take m q), hw.timingCell dm,
      x.uarchAt (nextIndex x evs) (hw.timingCell dm), false⟩ } evs) :
    ∃ u, TakenVisitsB x code hw c t tk
      ((i, .tick c (hw.dur p.ins p.w p.view) p.ins.readsArrival) ::
        (i', .touch c p.cell (hw.touch (x.uarchAt i' p.cell) p.ins p.touch)) :: evs) u
      (fun qq => if qq = t.reg q then some j else tk qq) evs :=
  ⟨_, .tick ho hp (.touch (p := { p with ticked := true }) rfl rfl
    (.silent (t := { t with owed := none }) dm _ rfl hins hs hd rfl
      (funext fun qq => by simp only [takenStepB, hj]) (.here hthr)))⟩

end Gabbro.Core.Axiomatic
