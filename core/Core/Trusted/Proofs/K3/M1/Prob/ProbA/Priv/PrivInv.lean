module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInstr

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Declaration facts of `p_priv` and its reachable-state invariant:
  context `0` walks its twenty-six addresses in order, registers `0` and
  `1` staying `0`, the dedicated question registers `7`, `8`, `9` holding
  `0`, `1`, `2` until they are cleared before the send, register `2`
  holding the payload of the first taken answer, register `3` that of the
  second, register `4` that of the third, register `5` first the low bit
  of the first (`land` with register `8`) and then its `lor` with the
  third, register `6` the `land` result, and from body index `9` on the
  frozen combination `PrivCombo` of the three answer payloads (each
  either `0`, when no answer arrived, or the payload of a received
  answer), which the clearing `const`s before the send do not disturb.
  The message register holds an answer that arrived (or none).
-/

/-- No context is outside in `p_priv`. -/
theorem priv_decl_outside : ∀ c, (Decl.ofText p_priv).outside c = false := by
  intro c
  simp only [p_priv, decl_outside_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- Every answer to `p_priv` carries label `0`. -/
theorem priv_decl_qlabel : ∀ q, (Decl.ofText p_priv).qlabel q = 0 := by
  intro q
  simp only [p_priv, decl_qlabel_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- The message register of `p_priv` holds nothing or an answer to question
    `q` that arrived. -/
def MsgFrozenQ (q : Nat) (u : CSys) : Prop :=
  (u.ctl 0).msg 1 = none ∨
    ∃ m, (u.ctl 0).msg 1 = some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = q

/-- Register `r` of `p_priv` holds `0` or the payload of an answer to
    question `q` that arrived. -/
def RegFrozenQ (q r : Nat) (u : CSys) : Prop :=
  (u.ctl 0).reg r = 0 ∨
    ∃ m, (0, m) ∈ u.ref.received ∧ m.qid = q ∧
      (u.ctl 0).reg r = m.payload % 2 ^ 64

/-- The send payload combination of `p_priv` from the three answer
    payloads `a` (question `0`), `b` (question `1`) and `c` (question
    `2`): `b ∧ ((a ∧ 1) ∨ c)`, with the machine's `% 2 ^ 64` at each
    step. -/
def PrivCombo (a b c : Nat) : Nat :=
  (Nat.land (b % 2 ^ 64)
    (Nat.lor ((Nat.land (a % 2 ^ 64) 1) % 2 ^ 64) (c % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64

/-- A payload value `a` is `0` or the payload of a received answer to
    question `q`. -/
def FrozenPayload (q a : Nat) (u : CSys) : Prop :=
  a = 0 ∨ ∃ m, (0, m) ∈ u.ref.received ∧ m.qid = q ∧ a = m.payload

/-- Register `6` of `p_priv` holds the frozen combination of the three
    answer payloads. -/
def Reg6Frozen (u : CSys) : Prop :=
  ∃ a b c, (u.ctl 0).reg 6 = PrivCombo a b c ∧ FrozenPayload 0 a u ∧
    FrozenPayload 1 b u ∧ FrozenPayload 2 c u

/-- The reachable-state invariant of `p_priv`. -/
def InvPriv (u : CSys) : Prop :=
  RefCore u.ref ∧ (∀ c, c ≠ 0 → u.ctl c = Ctl.init (elaborateText p_priv) c) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧ (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
  (((u.ctl 0).pc = pPrivD.length ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 1 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 2 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 3 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 4 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ (u.ctl 0).msg 1 = none ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 5 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 6 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧ (u.ctl 0).reg 5 = 0 ∧
      (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 7 ∧ RegFrozenQ 0 2 u ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 0 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 8 ∧ RegFrozenQ 0 2 u ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 9 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 10 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 1 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 11 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧
      u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 12 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧
      (u.ctl 0).reg 4 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 5 = 0 ∧
      (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 13 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 = (Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64 ∧
      (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 14 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 =
        (Nat.lor ((Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64)
          ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 15 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 =
        (Nat.lor ((Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64)
          ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 16 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 =
        (Nat.lor ((Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64)
          ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 17 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 =
        (Nat.lor ((Nat.land ((u.ctl 0).reg 2) ((u.ctl 0).reg 8)) % 2 ^ 64)
          ((u.ctl 0).reg 4)) % 2 ^ 64 ∧
      Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 18 ∧ RegFrozenQ 0 2 u ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 19 ∧ (u.ctl 0).reg 2 = 0 ∧ RegFrozenQ 1 3 u ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 20 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ RegFrozenQ 2 4 u ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 21 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 22 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 1 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 23 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧
      (u.ctl 0).reg 9 = 2 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 24 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧
      (u.ctl 0).reg 9 = 0 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 25 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧
      (u.ctl 0).reg 9 = 0 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = pPrivD.length + 25 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧
      (u.ctl 0).reg 5 = 0 ∧ Reg6Frozen u ∧ (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).reg 8 = 0 ∧
      (u.ctl 0).reg 9 = 0 ∧ MsgFrozenQ 2 u ∧ u.ref.ended 0 = true ∧ True))

/-- The start state of `p_priv` keeps the invariant, at the first const. -/
theorem invPriv_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InvPriv (M.init p_priv) := by
  have hinit : M.init p_priv =
      codeInit (elaborateText p_priv) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, priv_code_eq hE, pPriv_text.2.2.2.2]
    have hdom : domainsOfText p_priv = fun _ => 0 := by
      funext c
      simp only [p_priv, domainsOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
      simp only [pPrivD]
      rfl
    rw [hdom]
  rw [hinit]
  refine ⟨refCore_init, fun c _ => rfl, fun c _ => rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_priv) 0).pc = pPrivD.length
  simp only [Ctl.init, priv_entry_elab]

/-- A frozen payload value stays frozen when the received answers grow. -/
theorem frozenPayload_of_received {u v : CSys} {q a : Nat}
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received)
    (h : FrozenPayload q a u) : FrozenPayload q a v := by
  rcases h with h0 | ⟨m, hm, hqid, ha⟩
  · exact Or.inl h0
  · exact Or.inr ⟨m, hrcv _ hm, hqid, ha⟩

/-- The invariant is preserved by a successor with the same control and
    ended flags and at least the same received answers, over a core
    reference state. -/
theorem invPriv_of_ctl_received {u v : CSys} (hu : InvPriv u) (hctl : v.ctl = u.ctl)
    (hended : ∀ c, v.ref.ended c = u.ref.ended c)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) (hcore : RefCore v.ref) :
    InvPriv v := by
  have hmsgT : ∀ q, MsgFrozenQ q u → MsgFrozenQ q v := by
    intro q hq
    rcases hq with h1 | ⟨m, hm, hmem, hqid⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, by rw [congrFun hctl 0]; exact hm, hrcv _ hmem, hqid⟩
  have hregT : ∀ q r, RegFrozenQ q r u → RegFrozenQ q r v := by
    intro q r hr
    rcases hr with h1 | ⟨m, hmem, hqid, hreg⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, hrcv _ hmem, hqid, by rw [congrFun hctl 0]; exact hreg⟩
  have hreg6T : Reg6Frozen u → Reg6Frozen v := by
    intro h
    obtain ⟨a, b, c, h6, ha, hb, hc⟩ := h
    exact ⟨a, b, c, by rw [congrFun hctl 0]; exact h6,
      frozenPayload_of_received hrcv ha, frozenPayload_of_received hrcv hb,
      frozenPayload_of_received hrcv hc⟩
  obtain ⟨_, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hctl0 : v.ctl 0 = u.ctl 0 := congrFun hctl 0
  refine ⟨hcore, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hctl]
    exact hctlOther c hc
  · intro c hc
    rw [hended]
    exact hendedOther c hc
  · rw [hctl0]
    exact hreg0
  · rw [hctl0]
    exact hreg1
  · rcases hphase with ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h4, h5, h6, h7, h8, h9, hm, hend, -⟩
    · exact Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩
    · exact Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, by rw [hctl0]; exact hm, by rw [hended]; exact hend,
        True.intro⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, by rw [hctl0]; exact hm,
        by rw [hended]; exact hend, True.intro⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, by rw [hctl0]; exact hm,
        by rw [hended]; exact hend, True.intro⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 1 hm, by rw [hended]; exact hend, True.intro⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 1 hm, by rw [hended]; exact hend, True.intro⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 1 hm, by rw [hended]; exact hend, True.intro⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 2 hm, by rw [hended]; exact hend, True.intro⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, hregT 1 3 h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 2 hm, by rw [hended]; exact hend, True.intro⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2,
        hregT 1 3 h3, hregT 2 4 h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 2 hm, by rw [hended]; exact hend, True.intro⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2,
        hregT 1 3 h3, hregT 2 4 h4, by rw [hctl0]; exact h5, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 2 hm, by rw [hended]; exact hend, True.intro⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, hregT 1 3 h3, hregT 2 4 h4, by rw [hctl0]; exact h5, hreg6T h6,
        by rw [hctl0]; exact h7, by rw [hctl0]; exact h8, by rw [hctl0]; exact h9,
        hmsgT 2 hm, by rw [hended]; exact hend, True.intro⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, hregT 1 3 h3, hregT 2 4 h4, by rw [hctl0]; exact h5,
        hreg6T h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, hmsgT 2 hm, by rw [hended]; exact hend,
        True.intro⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, hregT 1 3 h3, hregT 2 4 h4, by rw [hctl0]; exact h5,
        hreg6T h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, hmsgT 2 hm, by rw [hended]; exact hend,
        True.intro⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, hregT 1 3 h3, hregT 2 4 h4,
        by rw [hctl0]; exact h5, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 2 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2, hregT 1 3 h3,
        hregT 2 4 h4, by rw [hctl0]; exact h5, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 2 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, hregT 2 4 h4, by rw [hctl0]; exact h5,
        hreg6T h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, hmsgT 2 hm, by rw [hended]; exact hend,
        True.intro⟩))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        hreg6T h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, hmsgT 2 hm, by rw [hended]; exact hend,
        True.intro⟩)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        hreg6T h6, by rw [hctl0]; exact h7, by rw [hctl0]; exact h8,
        by rw [hctl0]; exact h9, hmsgT 2 hm, by rw [hended]; exact hend,
        True.intro⟩))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 2 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 2 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 2 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, hreg6T h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact h8, by rw [hctl0]; exact h9, hmsgT 2 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))))))))))))))))))

/-- The invariant after a crash: the start phase. -/
theorem invPriv_crash {u : CSys} (hu : InvPriv u) :
    InvPriv ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_priv),
      u.uarch, u.timeline⟩ := by
  obtain ⟨hcore, -, -, -, -, -⟩ := hu
  refine ⟨refCore_crash hcore, fun c _ => rfl, fun c _ => rfl, rfl, rfl,
    Or.inl ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_priv) 0).pc = pPrivD.length
  simp only [Ctl.init, priv_entry_elab]

/-- A received answer in a core state carries a word payload. -/
theorem priv_refCore_payload_lt {s : State} (hs : RefCore s) {m : Msg}
    (hm : (0, m) ∈ s.received) : m.payload < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h17, _, _⟩ := hs
  exact (h17 (0, m) hm).2.2

end Gabbro.Core.Goal.M1
