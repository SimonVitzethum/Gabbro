module

public import Core.Trusted.Proofs.AB.Several.Even
public import Core.Trusted.Proofs.AB.Sim.Base
public import Core.Trusted.Proofs.Runs.Flow.Same.Steps

/-
  An instruction of a context runs in A as in B: one without an event (`alike_silent`), and one with an event, where the
  state of A stands beside the execution (`alike_emits`). What a load returns is left to the race freedom of A.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The instructions of a program with several contexts that share memory by locks: computing, jumps, plain accesses,
    locks, starts, joins and the end. -/
def _root_.Gabbro.Core.Ref.Instr.Threaded : Instr → Prop
  | .const .. | .arith .. | .jump _ | .branch .. | .hash .. | .lock .. | .unlock _ | .spawn .. | .join _ | .stop => True
  | .load _ _ _ o _ _ => o = .na
  | .store _ _ _ o _ _ a => o = .na ∧ a = none
  | _ => False

theorem _root_.Gabbro.Core.Ref.Instr.Threaded.quiet {ins : Instr} (h : ins.Threaded) : ins.readsArrival = false := by
  cases ins <;> first | rfl | exact h.elim

variable {x : Execution} {hw : Hw} {n c : Nat} {s : State} {l : Ctl} {t v : TCtl} {ins : Instr} {e : Ev}

/-- An instruction without an event runs in A as in B. -/
theorem alike_silent (C : CtlRel [] c 0 l t) (hi : ins.Threaded) (h : Silent x hw.hash c n t ins v) :
    ∃ l', (∀ d tl, Exec hw s c l d tl ins none l') ∧ CtlRel [] c 0 l' v := by
  cases h with
  | const r w =>
    refine ⟨_, fun _ _ => .const r w, ?_⟩
    rw [← C.ctlLab]
    exact (C.set _ _ _).next
  | arith o r a b =>
    refine ⟨_, fun _ _ => .arith o r a b, ?_⟩
    rw [← C.ctlLab, ← C.reg, ← C.lab]
    exact (C.set _ _ _).next
  | jump k => exact ⟨_, fun _ _ => .jump k, C.jump k⟩
  | branchTaken r k h => exact ⟨_, fun _ _ => .branchTaken r k (by rw [C.reg]; exact h), C.branched r k⟩
  | branchNext r k h =>
    refine ⟨_, fun _ _ => .branchNext r k (by rw [C.reg]; exact h), ?_⟩
    rw [← C.pc]
    exact C.branched r _
  | hash r a b =>
    refine ⟨_, fun _ _ => .hash r a b, ?_⟩
    rw [← C.ctlLab, ← C.reg, ← C.lab]
    exact (C.set _ _ _).next
  | _ => exact hi.elim

theorem _root_.Gabbro.Core.AB.CtlRel.addr (C : CtlRel [] c 0 l t) (k off : Reg) : l.addr k off = t.addr k off := by
  show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
  rw [← C.cap k, C.reg]
  rfl

/-- No cell exists, so what a read returns is of unknown origin in both machines. -/
theorem Even.label (E : Even x n s) (cap : Cap) (m : Loc) : s.wordLabel cap m = 1 <<< 64 := by
  unfold State.wordLabel cellLabel
  rw [E.fresh, E.cells, if_neg List.not_mem_nil]

theorem Execution.word_label (hP : ∀ i e, x.event i = some e → e.Shared) {h : Handle} {lb m : Nat}
    (hl : x.CellLabel n h lb) : x.wordLabel n m lb = 1 <<< 64 := by
  have : lb = 1 <<< 64 := by
    rcases hl with ⟨a, _, _, _, _, _, -, h1 | h1, -⟩ | ⟨-, h1⟩
    · obtain ⟨_, _, _, _, h1⟩ := h1
      exact (hP _ _ h1).elim
    · obtain ⟨_, _, _, _, _, h1⟩ := h1
      exact (hP _ _ h1).elim
    · exact h1
  unfold Execution.wordLabel
  rw [this]
  split <;> rfl

/-- What a read of an event says it returned. -/
def Ev.Returns (P : Nat → Option Nat → Nat → Prop) (e : Ev) : Prop :=
  ∀ h ev a d, e = .access h ev a d → ev.kind = .read → P ev.loc ev.rf ev.value

/-- An instruction with an event runs in A as in B, where A holds what it asks of locks and joins. Where a load returns
    the word of A it leaves the same control and reads as the same event. -/
theorem alike_emits {dur : Instr → Nat} (hP : ∀ i e, x.event i = some e → e.Shared) (E : Even x n s)
    (C : CtlRel [] c 0 l t) (hi : ins.Threaded) (h : Emits x hw dur c n t ins e v)
    (h1 : ∀ m r, e = .lockAcquire c m r → s.locks m = none ∧ s.ticket c m = some (s.serving m))
    (h2 : ∀ m, e = .lockWait c m → s.ticket c m = none) (h3 : ∀ c', e = .join c c' → s.ended c' = true)
    (d : Nat) (tl : List (Ctx × Nat)) :
    ∃ st l', Exec hw s c l d tl ins (some st) l' ∧ Does st e ∧ StepFits s st e ∧ e.Returns (ReadValue x) ∧
      (e.Returns (fun m _ w => w = s.word m) →
        CtlRel [] c 0 l' v ∧ ∀ evs, (readStep s evs st).untimed = e.untimed) := by
  cases h with
  | load r k off o ty w rf v lb h4 h5 h6 =>
    cases hi
    have ha := C.addr k off
    refine ⟨_, _, .load r k off .na ty w, ?_, ?_, ?_, fun h7 => ?_⟩
    · exact .access rfl rfl rfl ha.symm rfl
    · exact fun h => (by cases h)
    · intro _ _ _ _ h _
      cases h
      exact h4
    · have hv : v = s.word (t.addr k off) := h7 _ _ _ _ rfl rfl
      constructor
      · rw [E.label, x.word_label hP h6, ha, ← hv, C.lab, C.capLab, C.ctlLab]
        exact (C.set _ _ _).next
      · intro evs
        show Ev.access (toHandle (l.cap k))
            ⟨c, .read, l.addr k off, .na, s.word (l.addr k off), none, w, ty, 0⟩ none 0 =
          .access (t.cap k) ⟨c, .read, t.addr k off, .na, v, none, w, ty, 0⟩ none 0
        rw [C.cap k, ha, ← hv]
  | store k off q o ty w au ai h4 =>
    obtain ⟨rfl, rfl⟩ := hi
    cases h4
    have ha := C.addr k off
    refine ⟨_, _, .store k off q .na ty w none, ?_, ?_, fun _ _ _ _ h h' => (by cases h; cases h'),
      fun _ => ⟨C.next, fun evs => ?_⟩⟩
    · exact .access rfl rfl rfl ha.symm rfl
    · exact fun _ => congrFun C.reg q
    show Ev.access (toHandle (l.cap k)) ⟨c, .write, l.addr k off, .na, l.reg q, none, w, ty,
        joinLabel (joinLabel (l.lab q) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab)⟩ none 0 =
      .access (t.cap k) ⟨c, .write, t.addr k off, .na, t.reg q, none, w, ty,
        joinLabel (joinLabel (t.lab q) (t.lab off)) (joinLabel (t.capLab k) t.ctlLab)⟩ none 0
    rw [C.cap k, ha, C.reg, C.lab, C.capLab, C.ctlLab]
  | spawn st r d' =>
    refine ⟨_, _, .spawn st r d', by rw [C.reg]; exact .spawn _ _ _, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨?_, fun evs => ?_⟩⟩
    · rw [C.lab, C.ctlLab, E.shape]
      exact (C.set _ _ _).next
    · rw [C.reg]; rfl
  | spawnFail st r d' =>
    refine ⟨_, _, .spawnFail st r d', by rw [C.reg]; exact .spawnFail _ _ _, trivial,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨?_, fun evs => ?_⟩⟩
    · rw [C.lab, C.ctlLab, E.shape]
      exact (C.set _ _ _).next
    · rw [C.reg]; rfl
  | join r =>
    refine ⟨_, _, .join r (by rw [C.reg]; exact h3 _ rfl), by rw [C.reg]; exact .join _ _, trivial,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun evs => ?_⟩⟩
    rw [C.reg]; rfl
  | lock m r =>
    exact ⟨_, _, .lock m r (h1 _ _ rfl).1 (h1 _ _ rfl).2, .lockAcquire _ _ _, (h1 _ _ rfl).2,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun _ => rfl⟩⟩
  | lockWait m r =>
    exact ⟨_, _, .lockWait m r (h2 _ rfl), .lockWait _ _, h2 _ rfl,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C, fun _ => rfl⟩⟩
  | unlock m =>
    exact ⟨_, _, .unlock m, .lockRelease _ _, trivial,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun _ => rfl⟩⟩
  | _ => exact hi.elim

/-- A step ends no context but that of its event. -/
theorem Does.ended {st : Step} (h : Does st e) (s : State) {c' : Ctx} (hn : ∀ shp, e ≠ .endCtx c' shp) :
    (st.apply s).ended c' = s.ended c' := by
  cases h with
  | endCtx c shp =>
    show (if c' = c then true else s.ended c') = _
    exact if_neg fun h => hn shp (by rw [h])
  | _ => rfl

end Gabbro.Core.Axiomatic
