module

public import Core.Trusted.Platform.BaseImpl.Base
public import Core.Trusted.Runs.CodeTransient

/-
  The implementation rules of the base calculus on machine A (PERFECT-MODEL §3.5, step M4),
  first tranche: structured control and assignment. The state is A's `CSys` plus one control
  stack of base statements per context — no new machine: control steps are silent, assignment
  updates the acting context's control with the evaluated value and its label (as `Exec` sets
  a register), and `stop` is the `CStep.act` transition of the `stop` instruction, stack
  cleared. Effect constructs (`alloc` to `take`) get their rules in the next tranche, delegated
  to `Exec` on their mirror instructions with usable-cap premises and explicit error steps;
  a stack headed by one is stuck here. Two alignments are owed by `exec_refines_base` and
  named here rather than hidden: a silent assignment has no duration, where its instruction
  translation ticks (cost equality is up to those silent steps), and `stop`'s premises mirror
  `CStep.act`'s exactly. The same rules are stated per machine (A here; B as the axiomatic
  reading over executions, S as the image machine) — this file is the A instantiation only.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A state of the base implementation on A: the machine state plus, per context, the stack
    of base statements still to execute. -/
structure ImplStateA where
  sys : CSys
  stack : Ctx → List Base

/-- One step of the base implementation on A (first tranche: control, assignment, stop). -/
inductive ImplStepA (decl : Decl) (hw : Hw) : ImplStateA → Option CEv → ImplStateA → Prop where
  | skip {u : CSys} {st : Ctx → List Base} {c : Ctx} {rest : List Base}
      (hst : st c = .skip :: rest) :
      ImplStepA decl hw ⟨u, st⟩ none ⟨u, upd st c rest⟩
  | seq {u : CSys} {st : Ctx → List Base} {c : Ctx} {a b : Base} {rest : List Base}
      (hst : st c = .seq a b :: rest) :
      ImplStepA decl hw ⟨u, st⟩ none ⟨u, upd st c (a :: b :: rest)⟩
  | branchT {u : CSys} {st : Ctx → List Base} {c : Ctx} {cond : BaseExpr .word}
      {t e : Base} {rest : List Base}
      (hst : st c = .branch cond t e :: rest)
      (hc : BaseExpr.eval (u.ctl c) cond ≠ (0 : Nat)) :
      ImplStepA decl hw ⟨u, st⟩ none ⟨u, upd st c (t :: rest)⟩
  | branchF {u : CSys} {st : Ctx → List Base} {c : Ctx} {cond : BaseExpr .word}
      {t e : Base} {rest : List Base}
      (hst : st c = .branch cond t e :: rest)
      (hc : BaseExpr.eval (u.ctl c) cond = (0 : Nat)) :
      ImplStepA decl hw ⟨u, st⟩ none ⟨u, upd st c (e :: rest)⟩
  | loop0 {u : CSys} {st : Ctx → List Base} {c : Ctx} {body : Base} {rest : List Base}
      (hst : st c = .loop 0 body :: rest) :
      ImplStepA decl hw ⟨u, st⟩ none ⟨u, upd st c rest⟩
  | loopS {u : CSys} {st : Ctx → List Base} {c : Ctx} {fuel : Nat} {body : Base}
      {rest : List Base}
      (hst : st c = .loop (fuel + 1) body :: rest) :
      ImplStepA decl hw ⟨u, st⟩ none ⟨u, upd st c (.loop fuel body :: body :: rest)⟩
  | assign {u : CSys} {st : Ctx → List Base} {c : Ctx} {r : Reg} {e : BaseExpr .word}
      {rest : List Base}
      (hst : st c = .assign r e :: rest) :
      ImplStepA decl hw ⟨u, st⟩ none
        ⟨⟨u.ref, upd u.ctl c
            ((u.ctl c).set r (BaseExpr.eval (u.ctl c) e) (BaseExpr.labelEval (u.ctl c) e)),
          u.uarch, u.timeline⟩, upd st c rest⟩
  | stop {u : CSys} {st : Ctx → List Base} {c : Ctx} {rest : List Base}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .stop :: rest) :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c (some (.endCtx c)) (visibleTo u.ref (some (.endCtx c)))
          (hw.dur .stop (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView (u.ctl c) .stop))
          (hw.timingCell (u.ref.dom c))
          (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) .stop
            (touchOf (u.ctl c) (u.ctl c) .stop))))
        ⟨⟨Step.apply (applyOpt u.ref (some (.endCtx c)))
            (.tick c (hw.dur .stop (u.uarch (hw.timingCell (u.ref.dom c)))
              (ctlView (u.ctl c) .stop))),
          upd u.ctl c (u.ctl c),
          upd u.uarch (hw.timingCell (u.ref.dom c))
            (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) .stop
              (touchOf (u.ctl c) (u.ctl c) .stop)),
          u.timeline ++ [(c, hw.dur .stop (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView (u.ctl c) .stop))]⟩,
        upd st c []⟩

end Gabbro.Core.Ref
