module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The generic `CStep` steps of the stale-answer text `r309stale` (NV:309): one
  acting successor with unit duration, touch `0` and timing cell `0`, the steps
  and successor controls of its instruction forms in the successor operations
  `CStep.act` takes, and the environment step of receiving an answer.
-/

/-- One acting successor with unit duration, touch `0` and timing cell `0`. -/
noncomputable def r309staleSucc (u : CSys) (c : Ctx) (r : Option Step)
    (l : Ctl) : CSys :=
  { ref := Step.apply (applyOpt u.ref r) (.tick c 1 false), ctl := upd u.ctl c l,
    uarch := upd u.uarch 0 0,
    timeline := u.timeline ++ [(c, (applyOpt u.ref r).dom c, 1)] }

/-- The ask step of `r309stale` from a state `u` by context `c`. -/
noncomputable def r309staleAskStep (M : CodeModel) (u : CSys) (c : Ctx) : Step :=
  .ask c (((u.ctl c).atJoin (M.code r309stale)).reg 3)

/-- The store step of `r309stale` from a state `u` by context `c`. -/
noncomputable def r309staleStoreStep (M : CodeModel) (u : CSys) (c : Ctx) : Step :=
  let l := (u.ctl c).atJoin (M.code r309stale)
  .access c (l.cap 0)
    ⟨c, .write, l.addr 0 5, .rlx, l.reg 4, none, 8, 0,
      joinLabel (joinLabel (l.lab 4) (l.lab 5)) (joinLabel (l.capLab 0) l.ctlLab)⟩ none 1

/-- The control after the constant of `r309stale`. -/
noncomputable def r309staleConstCtl (M : CodeModel) (u : CSys) (c : Ctx) : Ctl :=
  let l := (u.ctl c).atJoin (M.code r309stale)
  (l.set 3 7 l.ctlLab).next

/-- The control after the take of `r309stale`. -/
noncomputable def r309staleTakeCtl (M : CodeModel) (u : CSys) (c : Ctx) : Ctl :=
  let l := (u.ctl c).atJoin (M.code r309stale)
  { l with
    msg := upd l.msg 9 (newestReceived u.ref c (l.reg 3)),
    msgLab := upd l.msgLab 9 (joinLabel
      (joinLabel (l.lab 3) ((newestReceived u.ref c (l.reg 3)).elim 0 Msg.label)) l.ctlLab),
    taken := upd l.taken 9 u.ref.received.length,
    pc := l.pc + 1 }

/-- The control after the payload read of `r309stale`. -/
noncomputable def r309stalePayloadCtl (M : CodeModel) (u : CSys) (c : Ctx) : Ctl :=
  let l := (u.ctl c).atJoin (M.code r309stale)
  (l.set 4 ((l.msg 9).elim 0 Msg.payload)
    (joinLabel (joinLabel ((l.msg 9).elim 0 Msg.label) (l.msgLab 9)) l.ctlLab)).next

/-- A started, not ended context is not final in `r309stale`. -/
theorem r309stale_notFinal {M : CodeModel} {u : CSys} {c : Ctx}
    (hs : u.ref.started c = true) (he : u.ref.ended c = false) :
    ¬ CodeFinal (M.decl r309stale) u := by
  intro hfin
  have hcont := hfin c hs (r309stale_outside (M := M) c)
  rw [he] at hcont
  cases hcont

/-- The constant step of `r309stale` (an invisible step). -/
theorem r309stale_step_const {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r309stale).instr (u.ctl c).pc = some (.const 3 7)) :
    CStep (M.code r309stale) (M.decl r309stale) h u
      (some (.act c none false 1 0 0 false))
      (r309staleSucc u c none (r309staleConstCtl M u c)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r309stale))
      (h.dur (.const 3 7) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.const 3 7)))
      u.wallTimeline (.const 3 7) r l :=
    ⟨_, _, Exec.const 3 7⟩
  have hstep0 := CStep.act (r309stale_notFinal (M := M) hstart hend)
    (r309stale_outside (M := M) c) hstart hend hinstr hexec
  cases hexec with
  | const r v =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The ask step of `r309stale`. -/
theorem r309stale_step_ask {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r309stale).instr (u.ctl c).pc = some (.ask 3)) :
    CStep (M.code r309stale) (M.decl r309stale) h u
      (some (.act c (some (r309staleAskStep M u c)) true 1 0 0 false))
      (r309staleSucc u c (some (r309staleAskStep M u c))
        (((u.ctl c).atJoin (M.code r309stale)).next)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r309stale))
      (h.dur (.ask 3) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.ask 3)))
      u.wallTimeline (.ask 3) r l :=
    ⟨_, _, Exec.ask 3⟩
  have hstep0 := CStep.act (r309stale_notFinal (M := M) hstart hend)
    (r309stale_outside (M := M) c) hstart hend hinstr hexec
  cases hexec with
  | ask qid =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The take step of `r309stale` (an invisible step that reads arrival). -/
theorem r309stale_step_take {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r309stale).instr (u.ctl c).pc = some (.take 9 3)) :
    CStep (M.code r309stale) (M.decl r309stale) h u
      (some (.act c none false 1 0 0 true))
      (r309staleSucc u c none (r309staleTakeCtl M u c)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r309stale))
      (h.dur (.take 9 3) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.take 9 3)))
      u.wallTimeline (.take 9 3) r l :=
    ⟨_, _, Exec.take 9 3⟩
  have hstep0 := CStep.act (r309stale_notFinal (M := M) hstart hend)
    (r309stale_outside (M := M) c) hstart hend hinstr hexec
  cases hexec with
  | take m qid =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The payload step of `r309stale` (an invisible step). -/
theorem r309stale_step_payload {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r309stale).instr (u.ctl c).pc = some (.msgPayload 4 9)) :
    CStep (M.code r309stale) (M.decl r309stale) h u
      (some (.act c none false 1 0 0 false))
      (r309staleSucc u c none (r309stalePayloadCtl M u c)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r309stale))
      (h.dur (.msgPayload 4 9) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.msgPayload 4 9)))
      u.wallTimeline (.msgPayload 4 9) r l :=
    ⟨_, _, Exec.msgPayload 4 9⟩
  have hstep0 := CStep.act (r309stale_notFinal (M := M) hstart hend)
    (r309stale_outside (M := M) c) hstart hend hinstr hexec
  cases hexec with
  | msgPayload r m =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The store step of `r309stale`. -/
theorem r309stale_step_store {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r309stale).instr (u.ctl c).pc =
      some (.store 0 5 4 .rlx 0 8 none)) :
    CStep (M.code r309stale) (M.decl r309stale) h u
      (some (.act c (some (r309staleStoreStep M u c)) true 1 0 0 false))
      (r309staleSucc u c (some (r309staleStoreStep M u c))
        (((u.ctl c).atJoin (M.code r309stale)).next)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r309stale))
      (h.dur (.store 0 5 4 .rlx 0 8 none) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.store 0 5 4 .rlx 0 8 none)))
      u.wallTimeline (.store 0 5 4 .rlx 0 8 none) r l :=
    ⟨_, _, Exec.store 0 5 4 .rlx 0 8 none⟩
  have hstep0 := CStep.act (r309stale_notFinal (M := M) hstart hend)
    (r309stale_outside (M := M) c) hstart hend hinstr hexec
  cases hexec with
  | store k off v order ty width auth =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, authMsg,
      Order.atomic, Bool.true_or] at hstep0
    exact hstep0

/-- The receive step of `r309stale`: the environment delivers an answer. -/
theorem r309stale_step_recv {M : CodeModel} {h : Hw} {u : CSys} {c : Ctx} {m : Msg}
    (hstart : u.ref.started c = true)
    (hlab : m.label = (M.decl r309stale).qlabel m.qid)
    (hpay : m.payload < 2 ^ 64) :
    CStep (M.code r309stale) (M.decl r309stale) h u
      (some (.env (.recv c m)))
      ⟨(Step.recv c m).apply u.ref, u.ctl, u.uarch, u.timeline⟩ :=
  CStep.env (Or.inr (Or.inr ⟨c, m, rfl⟩)) ⟨hstart, hlab, hpay⟩

end Gabbro.Core.Goal.M1.RefNamed
