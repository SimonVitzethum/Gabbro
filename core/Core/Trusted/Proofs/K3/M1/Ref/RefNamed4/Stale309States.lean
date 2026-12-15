module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Steps

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The run of the stale-answer text `r309stale` (NV:309) over A as a successor
  chain: context `0` sets its question register, asks, receives answer `A`
  (payload `1`), takes it, reads its payload, receives answer `B` (payload `2`)
  to the same question, takes `B`, and stores the register that still depends
  on `A`.
-/

/-- The first answer to question `7`: payload `1`. -/
def r309staleAnsA : Msg := ⟨7, 0, 1⟩

/-- The second answer to question `7`: payload `2`. -/
def r309staleAnsB : Msg := ⟨7, 0, 2⟩

/-- The successor of an environment receive: the reference records the answer. -/
noncomputable def r309staleRecvSucc (u : CSys) (c : Ctx) (m : Msg) : CSys :=
  ⟨(Step.recv c m).apply u.ref, u.ctl, u.uarch, u.timeline⟩

/-- State `0`: the initial state. -/
noncomputable def r309staleU0 {M : CodeModel} : CSys := M.init r309stale

/-- State `1`: after the constant. -/
noncomputable def r309staleU1 {M : CodeModel} : CSys :=
  r309staleSucc (r309staleU0 (M := M)) 0 none (r309staleConstCtl M (r309staleU0 (M := M)) 0)

/-- State `2`: after the ask. -/
noncomputable def r309staleU2 {M : CodeModel} : CSys :=
  r309staleSucc (r309staleU1 (M := M)) 0 (some (r309staleAskStep M (r309staleU1 (M := M)) 0))
    ((((r309staleU1 (M := M)).ctl 0).atJoin (M.code r309stale)).next)

/-- State `3`: after the environment delivered answer `A`. -/
noncomputable def r309staleU3 {M : CodeModel} : CSys :=
  r309staleRecvSucc (r309staleU2 (M := M)) 0 r309staleAnsA

/-- State `4`: after the first take. -/
noncomputable def r309staleU4 {M : CodeModel} : CSys :=
  r309staleSucc (r309staleU3 (M := M)) 0 none (r309staleTakeCtl M (r309staleU3 (M := M)) 0)

/-- State `5`: after the payload read. -/
noncomputable def r309staleU5 {M : CodeModel} : CSys :=
  r309staleSucc (r309staleU4 (M := M)) 0 none (r309stalePayloadCtl M (r309staleU4 (M := M)) 0)

/-- State `6`: after the environment delivered answer `B`. -/
noncomputable def r309staleU6 {M : CodeModel} : CSys :=
  r309staleRecvSucc (r309staleU5 (M := M)) 0 r309staleAnsB

/-- State `7`: after the second take. -/
noncomputable def r309staleU7 {M : CodeModel} : CSys :=
  r309staleSucc (r309staleU6 (M := M)) 0 none (r309staleTakeCtl M (r309staleU6 (M := M)) 0)

/-- State `8`: after the store. -/
noncomputable def r309staleU8 {M : CodeModel} : CSys :=
  r309staleSucc (r309staleU7 (M := M)) 0 (some (r309staleStoreStep M (r309staleU7 (M := M)) 0))
    ((((r309staleU7 (M := M)).ctl 0).atJoin (M.code r309stale)).next)

/-- The trace of the stale run: eight steps from the initial state. -/
noncomputable def r309staleTr {M : CodeModel} : List (Option CEv × CSys) :=
  [(some (.act 0 none false 1 0 0 false), r309staleU1 (M := M)),
    (some (.act 0 (some (r309staleAskStep M (r309staleU1 (M := M)) 0)) true 1 0 0 false),
      r309staleU2 (M := M)),
    (some (.env (.recv 0 r309staleAnsA)), r309staleU3 (M := M)),
    (some (.act 0 none false 1 0 0 true), r309staleU4 (M := M)),
    (some (.act 0 none false 1 0 0 false), r309staleU5 (M := M)),
    (some (.env (.recv 0 r309staleAnsB)), r309staleU6 (M := M)),
    (some (.act 0 none false 1 0 0 true), r309staleU7 (M := M)),
    (some (.act 0 (some (r309staleStoreStep M (r309staleU7 (M := M)) 0)) true 1 0 0 false),
      r309staleU8 (M := M))]

/-- Every context starts at address `1` in the initial state. -/
theorem r309stale_init_pc {M : CodeModel} (hE : M.elaborate = elaborateText) (c : Ctx) :
    ((M.init r309stale).ctl c).pc = 1 := by
  show (Ctl.init (M.code r309stale) c).pc = 1
  simp only [Ctl.init, r309stale_entry_all hE]

theorem r309staleU0_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU0 (M := M)).ctl 0).pc = 1 :=
  r309stale_init_pc hE 0

theorem r309staleU1_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU1 (M := M)).ctl 0).pc = 2 := by
  simp only [r309staleU1, r309staleU0, r309staleSucc, upd, ↓reduceIte, r309staleConstCtl,
    Ctl.next, Ctl.set, Ctl.atJoin, r309stale_init_pc hE]

theorem r309staleU2_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU2 (M := M)).ctl 0).pc = 3 := by
  simp only [r309staleU2, r309staleSucc, upd, ↓reduceIte, Ctl.next, Ctl.atJoin,
    r309staleU1_pc hE]

theorem r309staleU3_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU3 (M := M)).ctl 0).pc = 3 := by
  simp only [r309staleU3, r309staleRecvSucc, r309staleU2_pc hE]

theorem r309staleU4_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU4 (M := M)).ctl 0).pc = 4 := by
  simp only [r309staleU4, r309staleSucc, upd, ↓reduceIte, r309staleTakeCtl, Ctl.atJoin,
    r309staleU3_pc hE]

theorem r309staleU5_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU5 (M := M)).ctl 0).pc = 5 := by
  simp only [r309staleU5, r309staleSucc, upd, ↓reduceIte, r309stalePayloadCtl, Ctl.next,
    Ctl.set, Ctl.atJoin, r309staleU4_pc hE]

theorem r309staleU6_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU6 (M := M)).ctl 0).pc = 5 := by
  simp only [r309staleU6, r309staleRecvSucc, r309staleU5_pc hE]

theorem r309staleU7_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ((r309staleU7 (M := M)).ctl 0).pc = 6 := by
  simp only [r309staleU7, r309staleSucc, upd, ↓reduceIte, r309staleTakeCtl, Ctl.atJoin,
    r309staleU6_pc hE]

theorem r309staleU7_reg3 {M : CodeModel} :
    (((r309staleU7 (M := M)).ctl 0).atJoin (M.code r309stale)).reg 3 = 7 := by rfl

theorem r309staleU3_received {M : CodeModel} :
    (r309staleU3 (M := M)).ref.received = [(0, r309staleAnsA)] := by rfl

theorem r309staleU6_received {M : CodeModel} :
    (r309staleU6 (M := M)).ref.received = [(0, r309staleAnsA), (0, r309staleAnsB)] := by rfl

theorem r309staleU4_msg9 {M : CodeModel} :
    ((r309staleU4 (M := M)).ctl 0).msg 9 = some r309staleAnsA := by rfl

theorem r309staleU7_msg9 {M : CodeModel} :
    ((r309staleU7 (M := M)).ctl 0).msg 9 = some r309staleAnsB := by rfl

theorem r309staleU7_reg4 {M : CodeModel} :
    ((r309staleU7 (M := M)).ctl 0).reg 4 = 1 := by rfl

/-- The instruction at the store step of the stale run. -/
theorem r309staleU7_instr {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r309stale).instr ((r309staleU7 (M := M)).ctl 0).pc =
      some (.store 0 5 4 .rlx 0 8 none) := by
  rw [r309staleU7_pc hE]
  simp only [r309stale_code hE, ↓reduceIte,
    show ¬ ((1 : Nat) = 6) by omega, show ¬ ((2 : Nat) = 6) by omega,
    show ¬ ((3 : Nat) = 6) by omega, show ¬ ((4 : Nat) = 6) by omega,
    show ¬ ((5 : Nat) = 6) by omega]

theorem r309staleU0_started {M : CodeModel} :
    (r309staleU0 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU1_started {M : CodeModel} :
    (r309staleU1 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU2_started {M : CodeModel} :
    (r309staleU2 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU3_started {M : CodeModel} :
    (r309staleU3 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU4_started {M : CodeModel} :
    (r309staleU4 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU5_started {M : CodeModel} :
    (r309staleU5 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU6_started {M : CodeModel} :
    (r309staleU6 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU7_started {M : CodeModel} :
    (r309staleU7 (M := M)).ref.started 0 = true := by rfl

theorem r309staleU0_ended {M : CodeModel} :
    (r309staleU0 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU1_ended {M : CodeModel} :
    (r309staleU1 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU2_ended {M : CodeModel} :
    (r309staleU2 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU3_ended {M : CodeModel} :
    (r309staleU3 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU4_ended {M : CodeModel} :
    (r309staleU4 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU5_ended {M : CodeModel} :
    (r309staleU5 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU6_ended {M : CodeModel} :
    (r309staleU6 (M := M)).ref.ended 0 = false := by rfl

theorem r309staleU7_ended {M : CodeModel} :
    (r309staleU7 (M := M)).ref.ended 0 = false := by rfl

/-- The stale run is a trace of A. -/
theorem r309stale_trace {M : CodeModel} {h : Hw} (hE : M.elaborate = elaborateText)
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) :
    Trace (M.step r309stale h) (r309staleU0 (M := M)) (r309staleTr (M := M)) := by
  have hinstr0 : (M.code r309stale).instr ((r309staleU0 (M := M)).ctl 0).pc =
      some (.const 3 7) := by
    rw [r309staleU0_pc hE]
    simp only [r309stale_code hE, ↓reduceIte]
  have hinstr1 : (M.code r309stale).instr ((r309staleU1 (M := M)).ctl 0).pc =
      some (.ask 3) := by
    rw [r309staleU1_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((1 : Nat) = 2) by omega]
  have hinstr3 : (M.code r309stale).instr ((r309staleU3 (M := M)).ctl 0).pc =
      some (.take 9 3) := by
    rw [r309staleU3_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((1 : Nat) = 3) by omega,
      show ¬ ((2 : Nat) = 3) by omega]
  have hinstr4 : (M.code r309stale).instr ((r309staleU4 (M := M)).ctl 0).pc =
      some (.msgPayload 4 9) := by
    rw [r309staleU4_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((1 : Nat) = 4) by omega,
      show ¬ ((2 : Nat) = 4) by omega, show ¬ ((3 : Nat) = 4) by omega]
  have hinstr6 : (M.code r309stale).instr ((r309staleU6 (M := M)).ctl 0).pc =
      some (.take 9 3) := by
    rw [r309staleU6_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((1 : Nat) = 5) by omega,
      show ¬ ((2 : Nat) = 5) by omega, show ¬ ((3 : Nat) = 5) by omega,
      show ¬ ((4 : Nat) = 5) by omega]
  have hstep0 := r309stale_step_const (M := M) hdurEq htouchEq htcellEq
    r309staleU0_started r309staleU0_ended hinstr0
  have hstep1 := r309stale_step_ask (M := M) hdurEq htouchEq htcellEq
    r309staleU1_started r309staleU1_ended hinstr1
  have hstep2 : CStep (M.code r309stale) (M.decl r309stale) h (r309staleU2 (M := M))
      (some (.env (.recv 0 r309staleAnsA))) (r309staleU3 (M := M)) :=
    r309stale_step_recv r309staleU2_started (r309stale_qlabel (M := M)).symm
      (by omega : (1 : Nat) < 2 ^ 64)
  have hstep3 := r309stale_step_take (M := M) hdurEq htouchEq htcellEq
    r309staleU3_started r309staleU3_ended hinstr3
  have hstep4 := r309stale_step_payload (M := M) hdurEq htouchEq htcellEq
    r309staleU4_started r309staleU4_ended hinstr4
  have hstep5 : CStep (M.code r309stale) (M.decl r309stale) h (r309staleU5 (M := M))
      (some (.env (.recv 0 r309staleAnsB))) (r309staleU6 (M := M)) :=
    r309stale_step_recv r309staleU5_started (r309stale_qlabel (M := M)).symm
      (by omega : (2 : Nat) < 2 ^ 64)
  have hstep6 := r309stale_step_take (M := M) hdurEq htouchEq htcellEq
    r309staleU6_started r309staleU6_ended hinstr6
  have hstep7 := r309stale_step_store (M := M) hdurEq htouchEq htcellEq
    r309staleU7_started r309staleU7_ended (r309staleU7_instr hE)
  exact Trace.cons hstep0 (Trace.cons hstep1 (Trace.cons hstep2 (Trace.cons hstep3
    (Trace.cons hstep4 (Trace.cons hstep5 (Trace.cons hstep6 (Trace.cons hstep7
      (Trace.nil _))))))))

end Gabbro.Core.Goal.M1.RefNamed
