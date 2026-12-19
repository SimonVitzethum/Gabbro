module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenRunsA
public import Core.Trusted.Proofs.K3.Goal.FreeInoutRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A invariant for `p_sessC` (the output-first session body) from a free
  admissible start: the reference invariant is the canonical `SessGenRefInv true`
  (a catalogue-conformant start is empty, so it is kept verbatim); the control
  invariant keeps the canonical label, message and taken bookkeeping of
  `Session.SessCtlInv` while the number registers (the free question in register
  `0`, the free payload in register `2` at the head, and every other register) and
  the handle registers are unconstrained, and a held answer's question is
  unconstrained. At the head address nothing was asked and no answer is held;
  from address `5` on nothing was ever asked. The send correlation is required
  only at the loop send and jump, where register `2` is the payload of the held
  answer (or `0`); at the head the first send carries the free registers.
-/

/-- The control invariant of context `0` for `p_sessC` from a free start. -/
def SessCtlInvFree (l : Ctl) : Prop :=
  True ∧ True ∧ (∀ r, l.lab r = 0) ∧
  (∀ r, l.rel r = false) ∧ True ∧ (∀ r, l.capLab r = 0) ∧
  (∀ r, l.msgLab r = 0) ∧ l.ctl = [] ∧ (∀ r, r ≠ 1 → l.msg r = none) ∧
  (∀ m, l.msg 1 = some m → m.label = 0 ∧ m.payload < 2 ^ 64) ∧
  ∀ r, r ≠ 1 → l.taken r = 0

/-- The invariant of `p_sessC` over machine A from a free start. -/
def SessGenInvFree (u : CSys) : Prop :=
  SessGenRefInv true u.ref ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨
    (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = 4 ∧ Inout.CtlZeroInvFree (u.ctl c)) ∧
  SessCtlInvFree (u.ctl 0) ∧
  ((u.ctl 0).pc = 4 → u.ref.askedBy = [] ∧ u.ref.asked = [] ∧
    (u.ctl 0).msg 1 = none ∧ (u.ctl 0).taken 1 = 0) ∧
  (5 ≤ (u.ctl 0).pc → u.ref.askedBy = [] ∧ u.ref.asked = []) ∧
  (u.ctl 0).taken 1 ≤ u.ref.received.length ∧
  (∀ m, (u.ctl 0).msg 1 = some m → (0, m) ∈ u.ref.received) ∧
  (((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8) →
    (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload)

/-- The steps a classified free-start event of `p_sessC` emits are allowed steps:
    the head send carries the free question and payload registers, the loop send
    carries the free question and a word payload. -/
def AllowedStepSessCFree (r : Step) : Prop :=
  (∃ q v, r = .send 0 ⟨q, 0, v⟩ 0 false none) ∨
  (∃ q v, r = .send 0 ⟨q, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d _rd, r = .tick 0 d _rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  ∃ cell w, r = .noise cell w

/-- An event of a step of `p_sessC` from a free start. -/
def SessGenEvFormFree (u : CSys) (e : Option CEv) : Prop :=
  (∃ q v d cell w, e = some (.act 0 (some (.send 0 ⟨q, 0, v⟩ 0 false none)) true d cell w
      false) ∧ (u.ctl 0).pc = 4) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w true) ∧
    (u.ctl 0).pc = 5) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = 6) ∨
  (∃ q v d cell w, e = some (.act 0 (some (.send 0 ⟨q, 0, v⟩ 0 false none)) true d cell w
      false) ∧ (u.ctl 0).pc = 7 ∧ v < 2 ^ 64) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = 8) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨
      (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8)) ∨
  ∃ cell w, e = some (.noise cell w)

/-- The canonical reference invariant of `p_sessC` at a catalogue-conformant free
    start (no durable region, every domain `0`). -/
theorem sessGenRefInvFree_init {s : State} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdurn : s.durRegion = none) :
    SessGenRefInv true s := by
  obtain ⟨hcells, hword, _hheld, hended, _hevents, _helapsed, _hnonces, _hkeysUsed,
    _hkeysOnce, _hlocks, hasked, _hmarked, hdurableS, hdirty, hreceived, hprompted,
    haskedBy, _hlockRank, _hsecret, _hwritten, hstarted, _hacqAt, _hacqDom, _hshared,
    hstartDom, _hnextTicket, _hserving, _hticket, _hbypass, _hsince, _hrevoked,
    _hcreator, _hspawner, _hforced, _hshape, _harch, hdevCache, hdevPending, hfreshFree⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdurn]
  refine ⟨fun c => congrFun hstarted c, fun c => congrFun hended c, hdom, fun c => ?_,
    fun l => congrFun hcells l, fun l => ?_, fun l => ?_, hdurn, hdirty, Or.inl ⟨hasked, haskedBy⟩,
    ?_, ?_, hdevPending, hdevCache⟩
  · rw [congrFun hstartDom c]
    exact hdom c
  · rw [congrFun hword l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · rw [congrFun hdurableS l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · intro p hp
    rw [hprompted] at hp
    cases hp
  · intro p hp
    rw [hreceived] at hp
    cases hp

/-- A free admissible start at `p_sessC` keeps the free-start invariant. -/
theorem sessGenInvFree_init {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {s : State} {ctl : Ctx → Ctl}
    (hs : AdmissibleStart s) (hdom : s.dom = M.initDom txt)
    (hdurn : s.durRegion = none) (hctl : AdmissibleCtl (M.code txt) ctl) :
    SessGenInvFree ⟨s, ctl, fun _ => 0, []⟩ := by
  have hdom0 : ∀ c, s.dom c = 0 := fun c => (congrFun hdom c).trans (F.domainsF c)
  have hzero : ∀ c, Inout.CtlZeroInvFree (ctl c) := fun c =>
    ⟨fun r => (hctl c).2.1 r |>.1, fun r => (hctl c).2.1 r |>.2.2.2.1,
      fun r => (hctl c).2.1 r |>.2.2.2.2.1, fun r => (hctl c).2.1 r |>.2.1,
      fun r => (hctl c).2.1 r |>.2.2.1, fun r => (hctl c).2.1 r |>.2.2.2.2.2, (hctl c).2.2⟩
  have hsA := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hasked0, -, -, -, hreceived0, -, haskedBy0, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hs
  have hpcinit : (ctl 0).pc = 4 := (hctl 0).1.trans (F.entryEq 0)
  have hmsg1 : (ctl 0).msg 1 = none := (hctl 0).2.1 1 |>.2.2.2.2.1
  refine ⟨sessGenRefInvFree_init hsA hdom0 hdurn, Or.inl hpcinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _
    exact ⟨(hctl c).1.trans (F.entryEq c), hzero c⟩
  · refine ⟨True.intro, True.intro, fun r => (hctl 0).2.1 r |>.1,
      fun r => (hctl 0).2.1 r |>.2.2.2.1, True.intro, fun r => (hctl 0).2.1 r |>.2.1,
      fun r => (hctl 0).2.1 r |>.2.2.1, (hctl 0).2.2,
      fun r _ => (hctl 0).2.1 r |>.2.2.2.2.1, ?_,
      fun r _ => (hctl 0).2.1 r |>.2.2.2.2.2⟩
    intro m hm
    rw [hmsg1] at hm
    cases hm
  · intro _
    exact ⟨haskedBy0, hasked0, hmsg1, (hctl 0).2.1 1 |>.2.2.2.2.2⟩
  · intro hle
    rw [hpcinit] at hle
    omega
  · show (ctl 0).taken 1 ≤ s.received.length
    rw [(hctl 0).2.1 1 |>.2.2.2.2.2, hreceived0]
    exact Nat.zero_le _
  · intro m hm
    rw [hmsg1] at hm
    cases hm
  · intro hbad
    rw [hpcinit] at hbad
    rcases hbad with hbad | hbad <;> omega

/-- The context starting in a free-start invariant state of `p_sessC` is `0`. -/
theorem sessGen_ctx_eq_zero_free {u : CSys} (hu : SessGenInvFree u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- Closing the branches of a free-start invariant control of `p_sessC` keeps the
    invariant. -/
theorem sessCtlInvFree_atJoin {l : Ctl} (hl : SessCtlInvFree l) (code : Code) :
    SessCtlInvFree (l.atJoin code) := by
  obtain ⟨-, -, h3, h4, -, h6, h7, h8, h9, h10, h11⟩ := hl
  have haj := ctl_atJoin_fields h8 code
  refine ⟨True.intro, True.intro, fun r => by rw [haj.2.2.1 r]; exact h3 r,
    fun r => by rw [haj.2.2.2.1 r]; exact h4 r, True.intro, h6, h7, haj.2.2.2.2.2.2,
    fun r hr => by rw [haj.2.2.2.2.2.1 r]; exact h9 r hr,
    fun m hm => h10 m (by rw [← haj.2.2.2.2.2.1 1]; exact hm),
    fun r hr => h11 r hr⟩

/-- Closing the branches and advancing the address keeps the free-start control
    invariant. -/
theorem sessCtlInvFree_atJoin_next {l : Ctl} (hl : SessCtlInvFree l) (code : Code) :
    SessCtlInvFree (l.atJoin code).next :=
  sessCtlInvFree_atJoin hl code

/-- An outside step at `p_sessC` from a free-start invariant state is a receive of
    context `0` at label `0`, a crash, or a write-back. -/
theorem outsideStep_sessGenFree_class {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) {h : Hw} (hf : h.faults = false) {s : State}
    (hs : SessGenRefInv true s) {r : Step}
    (hOut : OutsideStep (M.decl txt) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    ∃ l, r = .writeBack l :=
  outsideStep_sessGen_class F hf hs hOut

/-- The steps a classified free-start event emits are allowed steps. -/
theorem allowed_emit_sessGenFree {u : CSys} {e : Option CEv}
    (he : @SessGenEvFormFree u e) :
    ∀ st ∈ CEv.emit e, AllowedStepSessCFree st := by
  intro st hst
  rcases he with (⟨q, v, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨q, v, d, cell, w, rfl, -, hv⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨q, v, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨q, v, rfl, hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨cell, w, rfl⟩)))))))

end Gabbro.Core.Goal.M1.Session2
