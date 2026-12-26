module

public import Core.Trusted.Proofs.Platform.BaseImpl.Base
public import Core.Trusted.Runs.CodeTransient

/-
  The implementation rules of the base calculus on machine A (PERFECT-MODEL §3.5, step M₀.1),
  first tranche: structured control and assignment; second tranche: alloc, free, load, store,
  lock, unlock, spawn, join, send, ask and take, delegated to `Exec` on their mirror
  instructions under `CStep.act`'s premises, with usable-cap premises on the accesses
  (`UsableCap`/`LiveCap`); a stack headed by an effect whose usable-cap or `Exec` premise
  fails (unusable handle, lock ticket not served, join target not ended) is stuck here —
  `alloc` never waits for a base choice: where no base admits, `Exec.allocFail` gives the
  step (the handle register receives `noCap`), so the rule fires in both cases. Explicit
  error steps for discipline violations
  (PERFECT-MODEL §3.5) are owed with the `Den` tranche and are not modelled yet. The state is A's `CSys` plus one
  control stack of base statements per context — no new machine: control steps are silent,
  assignment updates the acting context's control with the evaluated value and its label
  (as `Exec` sets a register), and `stop` is the `CStep.act` transition of the `stop`
  instruction, stack cleared. Two alignments are owed by `exec_refines_base` and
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

/-- A handle is usable at `addr` for context `c` in state `s`: held by `c`, generation-live
    (the cell at its base is live with the handle's generation), and `addr` inside the cell. -/
def UsableCap (s : State) (c : Ctx) (cap : Cap) (addr : Loc) : Prop :=
  cap ∈ s.held c ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen ∧
    cell.state = .live ∧ cap.loc ≤ addr ∧ addr < cap.loc + cell.size

/-- A handle is generation-live for context `c` in state `s`: held, and the cell at its base
    is live with the handle's generation. -/
def LiveCap (s : State) (c : Ctx) (cap : Cap) : Prop :=
  cap ∈ s.held c ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen ∧
    cell.state = .live

/-- One step of the base implementation on A (control, assignment, stop, and the effect
    constructs alloc/free/load/store/lock/unlock/spawn/join/send/ask/take). -/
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
        (some (.act c (some (.endCtx c shp)) (visibleTo u.ref (some (.endCtx c shp)))
          (hw.dur .stop (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) .stop))
          (hw.timingCell (u.ref.dom c))
          (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) .stop
            (touchOf u.ref (u.ctl c) (u.ctl c) .stop)) false))
        ⟨⟨Step.apply (applyOpt u.ref (some (.endCtx c shp)))
            (.tick c (hw.dur .stop (u.uarch (hw.timingCell (u.ref.dom c)))
              (ctlView u.ref (u.ctl c) .stop)) false),
          upd u.ctl c (u.ctl c),
          upd u.uarch (hw.timingCell (u.ref.dom c))
            (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) .stop
              (touchOf u.ref (u.ctl c) (u.ctl c) .stop)),
          u.timeline ++ [(c, (applyOpt u.ref (some (.endCtx c shp))).dom c, hw.dur .stop (u.uarch (hw.timingCell (u.ref.dom
            c)))
            (ctlView u.ref (u.ctl c) .stop))]⟩,
        upd st c []⟩
  | free {u : CSys} {st : Ctx → List Base} {c : Ctx} {k : Reg} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .free k :: rest)
      (hlive : LiveCap u.ref c ((u.ctl c).cap k))
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.free k) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c)
        (.free k))) (u.ref.clockTicks hw.isolated c) (.free k) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.free k) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
          c) (.free k)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.free k) (touchOf u.ref (u.ctl c)
            l' (.free k))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.free k) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.free k))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.free k) (touchOf
            u.ref (u.ctl c) l' (.free k))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.free k) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.free k))))]⟩,
        upd st c rest⟩
  | load {u : CSys} {st : Ctx → List Base} {c : Ctx} {r k off : Reg} {order : Order} {ty : Nat} {width : Width} {rest :
      List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .load r k off order ty width :: rest)
      (huse : UsableCap u.ref c ((u.ctl c).cap k) ((u.ctl c).addr k off))
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.load r k off order ty width) (u.uarch (hw.timingCell (u.ref.dom c)))
        (ctlView u.ref (u.ctl c) (.load r k off order ty width))) (u.ref.clockTicks hw.isolated c)
            (.load r k off order ty width) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.load r k off order ty width) (u.uarch (hw.timingCell (u.ref.dom
          c))) (ctlView u.ref (u.ctl c) (.load r k off order ty width)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.load r k off order ty width)
            (touchOf u.ref (u.ctl c) l' (.load r k off order ty width))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.load r k off order ty width) (u.uarch (hw.timingCell
          (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.load r k off order ty width))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.load r k off
            order ty width) (touchOf u.ref (u.ctl c) l' (.load r k off order ty width))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.load r k off order ty width) (u.uarch (hw.timingCell
            (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.load r k off order ty width))))]⟩,
        upd st c rest⟩
  | store {u : CSys} {st : Ctx → List Base} {c : Ctx} {k off v : Reg} {order : Order} {ty : Nat} {width : Width} {auth
      : Option
    Reg} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .store k off v order ty width auth :: rest)
      (huse : UsableCap u.ref c ((u.ctl c).cap k) ((u.ctl c).addr k off))
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.store k off v order ty width auth) (u.uarch (hw.timingCell (u.ref.dom
        c))) (ctlView u.ref (u.ctl c) (.store k off v order ty width auth))) (u.ref.clockTicks hw.isolated c)
            (.store k off v order ty width
        auth) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.store k off v order ty width auth) (u.uarch (hw.timingCell
          (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.store k off v order ty width auth)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.store k off v order ty width
            auth) (touchOf u.ref (u.ctl c) l' (.store k off v order ty width auth))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.store k off v order ty width auth) (u.uarch (hw.timingCell
          (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.store k off v order ty width auth))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.store k off v
            order ty width auth) (touchOf u.ref (u.ctl c) l' (.store k off v order ty width auth))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.store k off v order ty width auth) (u.uarch
            (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.store k off v order ty width auth))))]⟩,
        upd st c rest⟩
  | lockWait {u : CSys} {st : Ctx → List Base} {c : Ctx} {l rank : Nat} {rest : List Base}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .lock l rank :: rest)
      (hticket : u.ref.ticket c l = none)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.lock l rank) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
        c) (.lock l rank))) (u.ref.clockTicks hw.isolated c) (.lock l rank) (some (.lockWait c l)) (u.ctl c)) :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c (some (.lockWait c l)) (visibleTo u.ref (some (.lockWait c l))) (hw.dur (.lock l rank) (u.uarch
          (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.lock l rank)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.lock l rank) (touchOf u.ref (u.ctl
            c) (u.ctl c) (.lock l rank))) false))
        ⟨⟨Step.apply (applyOpt u.ref (some (.lockWait c l))) (.tick c (hw.dur (.lock l rank) (u.uarch (hw.timingCell
          (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.lock l rank))) false),
          upd u.ctl c (u.ctl c),
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.lock l rank)
            (touchOf u.ref (u.ctl c) (u.ctl c) (.lock l rank))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.lock l rank) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.lock l rank))))]⟩,
        upd st c (.lock l rank :: rest)⟩
  | lockAcq {u : CSys} {st : Ctx → List Base} {c : Ctx} {l rank : Nat} {rest : List Base}
      {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .lock l rank :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.lock l rank) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
        c) (.lock l rank))) (u.ref.clockTicks hw.isolated c) (.lock l rank) (some (.lockAcquire c l rank)) l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c (some (.lockAcquire c l rank)) (visibleTo u.ref (some (.lockAcquire c l rank))) (hw.dur (.lock l
          rank) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.lock l rank)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.lock l rank) (touchOf u.ref (u.ctl
            c) l' (.lock l rank))) false))
        ⟨⟨Step.apply (applyOpt u.ref (some (.lockAcquire c l rank))) (.tick c (hw.dur (.lock l rank) (u.uarch
          (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.lock l rank))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.lock l rank)
            (touchOf u.ref (u.ctl c) l' (.lock l rank))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.lock l rank) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.lock l rank))))]⟩,
        upd st c rest⟩
  | unlock {u : CSys} {st : Ctx → List Base} {c : Ctx} {l : Nat} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .unlock l :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.unlock l) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c)
        (.unlock l))) (u.ref.clockTicks hw.isolated c) (.unlock l) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.unlock l) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.unlock l)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.unlock l) (touchOf u.ref (u.ctl c)
            l' (.unlock l))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.unlock l) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.unlock l))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.unlock l)
            (touchOf u.ref (u.ctl c) l' (.unlock l))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.unlock l) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.unlock l))))]⟩,
        upd st c rest⟩
  | spawn {u : CSys} {st : Ctx → List Base} {c : Ctx} {sr cr : Reg} {dom : Nat} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .spawn sr cr dom :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.spawn sr cr dom) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
        c) (.spawn sr cr dom))) (u.ref.clockTicks hw.isolated c) (.spawn sr cr dom) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.spawn sr cr dom) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.spawn sr cr dom)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.spawn sr cr dom) (touchOf
            u.ref (u.ctl c) l' (.spawn sr cr dom))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.spawn sr cr dom) (u.uarch (hw.timingCell (u.ref.dom c)))
          (ctlView u.ref (u.ctl c) (.spawn sr cr dom))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.spawn sr cr dom)
            (touchOf u.ref (u.ctl c) l' (.spawn sr cr dom))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.spawn sr cr dom) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.spawn sr cr dom))))]⟩,
        upd st c rest⟩
  | join {u : CSys} {st : Ctx → List Base} {c : Ctx} {cr : Reg} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .join cr :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.join cr) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c)
        (.join cr))) (u.ref.clockTicks hw.isolated c) (.join cr) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.join cr) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
          c) (.join cr)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.join cr) (touchOf u.ref (u.ctl c)
            l' (.join cr))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.join cr) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.join cr))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.join cr)
            (touchOf u.ref (u.ctl c) l' (.join cr))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.join cr) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.join cr))))]⟩,
        upd st c rest⟩
  | send {u : CSys} {st : Ctx → List Base} {c : Ctx} {qid payload : Reg} {label channel : Nat} {released : Bool} {auth :
    Option Reg} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .send qid payload label channel released auth :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.send qid payload label channel released auth) (u.uarch (hw.timingCell
        (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.send qid payload label channel released auth)))
            (u.ref.clockTicks hw.isolated c) (.send qid
        payload label channel released auth) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.send qid payload label channel released auth) (u.uarch
          (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.send qid payload label channel released auth)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.send qid payload label
            channel released auth) (touchOf u.ref (u.ctl c) l' (.send qid payload label channel released auth))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.send qid payload label channel released auth) (u.uarch
          (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.send qid payload label channel released auth))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.send qid payload
            label channel released auth) (touchOf u.ref (u.ctl c) l' (.send qid payload label channel released auth))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.send qid payload label channel released auth) (u.uarch
            (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.send qid payload label channel released auth))))]⟩,
        upd st c rest⟩
  | ask {u : CSys} {st : Ctx → List Base} {c : Ctx} {qid : Reg} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .ask qid :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.ask qid) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c)
        (.ask qid))) (u.ref.clockTicks hw.isolated c) (.ask qid) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.ask qid) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
          c) (.ask qid)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.ask qid) (touchOf u.ref (u.ctl c)
            l' (.ask qid))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.ask qid) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.ask qid))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.ask qid)
            (touchOf u.ref (u.ctl c) l' (.ask qid))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.ask qid) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.ask qid))))]⟩,
        upd st c rest⟩
  | take {u : CSys} {st : Ctx → List Base} {c : Ctx} {m qid : Reg} {rest : List Base}
      {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .take m qid :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.take m qid) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl
        c) (.take m qid))) (u.ref.clockTicks hw.isolated c) (.take m qid) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.take m qid) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.take m qid)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.take m qid) (touchOf u.ref (u.ctl
            c) l' (.take m qid))) true))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.take m qid) (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView
          u.ref (u.ctl c) (.take m qid))) true),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.take m qid)
            (touchOf u.ref (u.ctl c) l' (.take m qid))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.take m qid) (u.uarch (hw.timingCell (u.ref.dom c)))
            (ctlView u.ref (u.ctl c) (.take m qid))))]⟩,
        upd st c rest⟩
  | alloc {u : CSys} {st : Ctx → List Base} {c : Ctx} {k size : Reg}
      {label kind purpose : Nat} {layout : Nat → Option (Nat × Nat)} {exec : Bool}
      {rest : List Base} {r' : Option Step} {l' : Ctl}
      (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
      (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
      (hst : st c = .alloc k size label kind purpose layout exec :: rest)
      (hexec : Exec hw u.ref c (u.ctl c) (hw.dur (.alloc k size label kind purpose layout exec) (u.uarch (hw.timingCell
        (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.alloc k size label kind purpose layout exec)))
            (u.ref.clockTicks hw.isolated c) (.alloc k
        size label kind purpose layout exec) r' l') :
      ImplStepA decl hw ⟨u, st⟩
        (some (.act c r' (visibleTo u.ref r') (hw.dur (.alloc k size label kind purpose layout exec) (u.uarch
          (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.alloc k size label kind purpose layout exec)))
          (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.alloc k size label kind
            purpose layout exec) (touchOf u.ref (u.ctl c) l' (.alloc k size label kind purpose layout exec))) false))
        ⟨⟨Step.apply (applyOpt u.ref r') (.tick c (hw.dur (.alloc k size label kind purpose layout exec) (u.uarch
          (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.alloc k size label kind purpose layout exec))) false),
          upd u.ctl c l',
          upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) (.alloc k size
            label kind purpose layout exec) (touchOf u.ref (u.ctl c) l' (.alloc k size label kind purpose layout exec))),
          u.timeline ++ [(c, (applyOpt u.ref r').dom c, (hw.dur (.alloc k size label kind purpose layout exec) (u.uarch
            (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) (.alloc k size label kind purpose layout exec))))]⟩,
        upd st c rest⟩

end Gabbro.Core.Ref
