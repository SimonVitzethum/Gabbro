module

public import Core.Trusted.Proofs.Axiomatic.Thread
public import Core.Trusted.Proofs.Code
public import Core.Trusted.Proofs.AB.Several.Beside.Place
public import Core.Trusted.Proofs.AB.Several.Beside.Hands
public import Core.Trusted.Proofs.AB.Sim.Base
public import Core.Trusted.Proofs.Solo.Tally
public import Core.Trusted.Proofs.Solo.Threads
public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Proofs.Runs.Flow.Same.Steps

/-
  An instruction of a context runs in A as in B: one without an event (`alike_silent`), and one with an event, where the
  state of A stands beside the execution (`alike_emits`). What a load returns is left to the race freedom of A.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The instructions of a program with several contexts that share memory by locks: computing, jumps, plain accesses,
    creating, freeing and passing on cells, finding a passed handle, locks, starts, joins, points, sends that cite no
    answer, questions, taking and reading an answer, clauses and the end. -/
def _root_.Gabbro.Core.Ref.Instr.Threaded : Instr → Prop
  | .const .. | .arith .. | .jump _ | .branch .. | .hash .. | .lock .. | .unlock _ | .spawn .. | .join _ | .stop
  | .alloc .. | .allocS .. | .allocP .. | .free _ | .share .. | .pick .. | .ask _ | .assert _ | .mark _
  | .require _ | .take .. | .msgPresent .. | .msgPayload .. => True
  | .grant _ _ a => a = none
  | .send _ _ _ _ r a => r = false ∧ a = none
  | .load _ _ _ o _ w => o = .na ∧ w = 1
  | .store _ _ _ o _ w a => o = .na ∧ a = none ∧ w = 1
  | _ => False

theorem _root_.Gabbro.Core.Ref.Instr.Threaded.quiet {ins : Instr} (h : ins.Threaded)
    (hp : ∀ k i, ins ≠ .pick k i ∧ ins ≠ .take k i) : ins.readsArrival = false := by
  cases ins <;> first | rfl | exact h.elim | exact absurd rfl (hp _ _).1 | exact absurd rfl (hp _ _).2

variable {x : Execution} {hw : Hw} {k₀ n c : Nat} {s : State} {l : Ctl} {t v : TCtl} {ins : Instr} {e : Ev}

/-- The events of the execution as a list. -/
@[irreducible] def Execution.log (x : Execution) : List Ev := x.eventsTo x.size

theorem Execution.log_get (x : Execution) (hw : x.WellFormed) (k : Nat) : x.log[k]? = x.event k := by
  have h : ∀ n, n ≤ x.size → (x.eventsTo n).length = n ∧ ∀ k, k < n → (x.eventsTo n)[k]? = x.event k := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hw.domain n).mpr hn)
      rw [x.eventsTo_succ he]
      refine ⟨by rw [List.length_append, h1]; rfl, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h3 | rfl
      · rw [List.getElem?_append_left (by rw [h1]; exact h3)]
        exact h2 k h3
      · rw [List.getElem?_append_right (Nat.le_of_eq h1), h1, Nat.sub_self]
        exact he.symm
  obtain ⟨h1, h2⟩ := h _ (Nat.le_refl _)
  rw [Execution.log]
  by_cases hk : k < x.size
  · exact h2 k hk
  · rw [List.getElem?_eq_none (by rw [h1]; exact Nat.le_of_not_lt hk)]
    cases h3 : x.event k with
    | none => rfl
    | some e => exact absurd ((hw.domain k).mp (by rw [h3]; rfl)) hk

/-- No answer comes to a context by an event that is time alone and no answer. -/
theorem Answered.idle (M : Answered x c n s) (he : x.event n = some e) (hi : e.idle = true)
    (hn : ∀ m, e ≠ .recv c m) : Answered x c (n + 1) s := by
  refine M.next ?_ (fun m h => hn m (Option.some.inj (he.symm.trans h))) (fun q h => ?_) (fun _ => rfl) fun _ => rfl
  · rintro (h | h) <;> (cases he.symm.trans h; cases hi)
  · cases he.symm.trans h
    cases hi

theorem Answered.pace {st : Step} (M : Answered x c n s) (h : st.Paces) : Answered x c n (st.apply s) := by
  cases st <;> first | exact h.elim | exact M.congr rfl rfl

/-- A step that does what the next event does asks and answers alike. -/
theorem Answered.does {st : Step} (M : Answered x c n s) (he : x.event n = some e) (h : Does st e) :
    Answered x c (n + 1) (st.apply s) := by
  have hd : ¬ x.Down n := by rintro (h' | h') <;> (cases he.symm.trans h'; cases h)
  cases h with
  | ask c' q =>
    by_cases hc : c' = c
    · subst hc
      exact M.ask he rfl rfl
    · refine M.next hd (fun m h => by cases he.symm.trans h) (fun q h => ?_) (fun _ => rfl) fun q' => ?_
      · cases he.symm.trans h
        exact hc rfl
      · show (s.askedBy ++ [(c', q)]).count (c, q') = _
        rw [List.count_append, List.count_singleton, if_neg]
        · rfl
        · rw [beq_iff_eq]
          exact fun h => hc (Prod.mk.inj h).1
  | recv c' m =>
    by_cases hc : c' = c
    · subst hc
      exact M.recv he rfl rfl
    · refine M.next hd (fun m h => ?_) (fun q h => by cases he.symm.trans h) (fun q => ?_) fun _ => rfl
      · cases he.symm.trans h
        exact hc rfl
      · rw [heardBy_recv (s := s) (a := m) (c := c') rfl, if_neg fun h => hc h.1, List.append_nil]
  | _ =>
    exact M.next hd (fun m h => by cases he.symm.trans h) (fun q h => by cases he.symm.trans h) (fun _ => rfl) fun _ =>
      rfl

/-- An instruction without an event that does not read what arrived runs at any point alike. -/
theorem Silent.move {f : Nat → Nat → Nat} {i : Nat} (h : Silent x f c i t ins v) (hr : ¬ AtTick x c i) (n : Nat) :
    Silent x f c n t ins v := by
  cases h <;> first | exact absurd (by assumption) hr | (constructor <;> assumption)

/-- An instruction without an event runs in A as in B. -/
theorem alike_silent (hwf : x.WellFormed) (he : x.event n = some e) (hce : e.ctx = c) (heh : e.ofHw = false)
    (M : Answered x c n s) (C : CtlRel x.log c n l t) (hi : ins.Threaded) (hs : s.shapeLab = x.shapeAt n)
    (hh : x.heldList c n = (s.held c).map toHandle) (h : Silent x hw.hash c n t ins v) :
    ∃ l', (∀ d tl, Exec hw s c l d tl ins none l') ∧ CtlRel x.log c n l' v := by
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
  | pick k i =>
    refine ⟨_, fun _ _ => .pick k i, ?_⟩
    have h1 : ((x.heldList c n)[t.reg i]?).getD noHandle = toHandle (((s.held c)[l.reg i]?).getD noCap) := by
      rw [hh, ← C.reg, List.getElem?_map]
      cases (s.held c)[l.reg i]? <;> rfl
    rw [h1, C.lab, C.ctlLab, hs]
    exact C.withCapLab k _ _
  | take m q j a h3 h4 h5 h6 h7 hq =>
    refine ⟨_, fun _ _ => .take m q, C.take m q _ _ (.inr ?_)⟩
    rw [C.reg, shown_closed fun h => hq ((M.openAsk hwf _).mp h)]
    obtain ⟨b, h8, h9⟩ := Option.map_eq_some_iff.mp (M.took hwf he hce heh h3 h4 h5 h6 h7)
    subst h9
    refine ⟨b, j, h8, rfl, hwf.hbForward _ _ h5, (x.log_get hwf j).trans h3, fun k h1 h2 h10 => h6 ?_⟩
    exact (hwf.crash_iff he).mpr ⟨k, .inl ((x.log_get hwf k).symm.trans h10), h1, h2⟩
  | takeNone m q h3 =>
    refine ⟨_, fun _ _ => .take m q, C.take m q _ _ (.inl ⟨?_, rfl⟩)⟩
    rw [C.reg]
    refine Classical.byCases shown_open fun hq => ?_
    rw [shown_closed hq]
    exact M.tookNone hwf he hce heh (h3.resolve_left fun h => hq ((M.openAsk hwf _).mpr h))
  | msgPresent r m =>
    refine ⟨_, fun _ _ => .msgPresent r m, ?_⟩
    rw [C.msgLab, C.ctlLab]
    rcases C.msg m with ⟨h1, h2⟩ | ⟨a, j, h1, h2, -⟩ <;> (rw [h1, h2]; exact (C.set _ _ _).next)
  | msgPayload r m =>
    refine ⟨_, fun _ _ => .msgPayload r m, ?_⟩
    rw [C.msgLab, C.ctlLab]
    rcases C.msg m with ⟨h1, h2⟩ | ⟨a, j, h1, h2, -⟩ <;> (rw [h1, h2]; exact (C.set _ _ _).next)
  | _ => exact hi.elim

theorem _root_.Gabbro.Core.AB.CtlRel.addr {evs : List Ev} {τ : Nat} (C : CtlRel evs c τ l t) (k off : Reg) :
    l.addr k off = t.addr k off := by
  show wrapLoc ((l.cap k).loc + l.reg off) = wrapLoc ((t.cap k).base + t.reg off)
  rw [← C.cap k, C.reg]
  rfl

/-- No word is fresh here, so a read carries the label of its cell in both machines. -/
theorem Even.word_label (hP : ∀ i e, x.event i = some e → e.Shared) (hw : x.WellFormed) (hr : Runtime x)
    (E : Even x k₀ n s)
    (hn : n ≤ x.size) {cap : Cap} {lb : Nat} (hl : x.CellLabel n (toHandle cap) lb) (m : Nat) :
    s.wordLabel cap m = x.wordLabel n m lb := by
  unfold State.wordLabel Execution.wordLabel
  rw [E.fresh, if_neg List.not_mem_nil, E.cell_label hP hw hr hn hl, if_neg]
  rintro ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩, -⟩
  exact hP _ _ h

/-- What a read of an event says it returned. -/
def Ev.Returns (P : Nat → Option Nat → Nat → Prop) (e : Ev) : Prop :=
  ∀ h ev a d, e = .access h ev a d → ev.kind = .read → P ev.loc ev.rf ev.value

/-- An instruction runs in A as in B: it makes a step that does what the event does, and where a load returns the word
    of A it leaves the same control and reads as the same event. -/
def Matches (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (ins : Instr) (x : Execution)
    (n : Nat) (e : Ev) (v : TCtl) : Prop :=
  ∃ st l', Exec hw s c l d tl ins (some st) l' ∧ Does st e ∧ StepFits s st e ∧ e.Returns (ReadValue x) ∧
    (e.Returns (fun m _ w => w = s.word m) → CtlRel x.log c n l' v ∧ ∀ evs, (readStep s evs st).untimed = e.untimed)

/-- The control after an allocation, with the handle and the label of its register. -/
theorem _root_.Gabbro.Core.AB.CtlRel.laid {evs : List Ev} {τ : Nat} (C : CtlRel evs c τ l t) {a b : Nat}
    (hab : a = b) (k size : Reg) (cap : Cap) :
    CtlRel evs c τ ((l.withCap k cap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) a))
      { t with
        cap := fun r => if r = k then toHandle cap else t.cap r,
        capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) b else t.capLab r,
        pc := t.pc + 1 } := by
  rw [C.lab, C.ctlLab, hab]
  exact C.withCapLab k cap _

/-- An `alloc` finds the same room where there is no pool of sizes. -/
theorem Even.room (E : Even x k₀ n s) (h : hw.pool = none) : s.room hw = x.roomAt hw n := by
  rw [State.room_none h, Execution.roomAt_none h, E.shape]

/-- An instruction with an event runs in A as in B, where A holds what it asks of locks and joins. -/
theorem alike_emits {dur : Instr → Nat} (hP : ∀ i e, x.event i = some e → e.Shared) (hwf : x.WellFormed)
    (hr : Runtime x) (hz : hw.zeroesFresh = true) (hpool : hw.pool = none) (E : Even x k₀ n s)
    (N : Neat x n) (he : x.event n = some e)
    (C : CtlRel x.log c n l t) (hi : ins.Threaded) (h : Emits x hw dur c n t ins e v)
    (h1 : ∀ m r, e = .lockAcquire c m r → s.locks m = none ∧ s.ticket c m = some (s.serving m))
    (h2 : ∀ m, e = .lockWait c m → s.ticket c m = none) (h3 : ∀ c', e = .join c c' → s.ended c' = true)
    (hO : ∀ o, x.DomainAt c n o → o = s.dom c) (d : Nat) (tl : List (Ctx × Nat)) :
    Matches hw s c l d tl ins x n e v := by
  have hn : n ≤ x.size := Nat.le_of_lt (hwf.lt_size he)
  have hdur : ∀ {p : Nat → Nat → Prop} b n, s.durRegion = some (b, n) → p b n := fun _ _ h => by
    rw [E.dur] at h; cases h
  cases h with
  | load r k off o ty w rf v lb h4 h5 h6 =>
    obtain ⟨rfl, rfl⟩ := hi
    have ha := C.addr k off
    refine ⟨_, _, .load r k off .na ty 1, ?_, ?_, ?_, fun h7 => ?_⟩
    · rw [← C.cap k]
      exact .access rfl rfl rfl ha.symm rfl rfl fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact fun h _ => (by cases h)
    · intro _ _ _ _ h _
      cases h
      exact h4
    · have hv : v = s.word (t.addr k off) := h7 _ _ _ _ rfl rfl
      constructor
      · rw [E.word_label hP hwf hr hn (cap := l.cap k) (by rw [C.cap k]; exact h6), ha, ← hv, C.lab, C.capLab, C.ctlLab]
        exact (C.set _ _ _).next
      · intro evs
        show Ev.access (toHandle (l.cap k))
            ⟨c, .read, l.addr k off, .na, s.word (l.addr k off), none, 1, ty, 0, {}, none, none⟩ none 0 =
          .access (t.cap k) ⟨c, .read, t.addr k off, .na, v, none, 1, ty, 0, {}, none, none⟩ none 0
        rw [C.cap k, ha, ← hv]
  | store k off q o ty w au ai b old h4 h5 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    cases h4
    cases (if_pos (rfl : (1 : Width).bytes _ = {})).mp h5
    have ha := C.addr k off
    refine ⟨_, _, .store k off q .na ty 1 none, ?_, ?_, fun _ _ _ _ h h' => (by cases h; cases h'),
      fun _ => ⟨C.next, fun evs => ?_⟩⟩
    · rw [← C.cap k]
      refine .access rfl rfl rfl ha.symm rfl rfl fun _ => ⟨?_, rfl, rfl, rfl⟩
      show joinLabel (joinLabel (t.lab q) (t.lab off)) (joinLabel (t.capLab k) t.ctlLab) =
        joinLabel (joinLabel (l.lab q) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab)
      rw [C.lab, C.capLab, C.ctlLab]
    · exact fun _ _ => congrFun C.reg q
    show Ev.access (toHandle (l.cap k)) ⟨c, .write, l.addr k off, .na, l.reg q, none, 1, ty,
        joinLabel (joinLabel (l.lab q) (l.lab off)) (joinLabel (l.capLab k) l.ctlLab), {}, none, none⟩ none 0 =
      .access (t.cap k) ⟨c, .write, t.addr k off, .na, t.reg q, none, 1, ty,
        joinLabel (joinLabel (t.lab q) (t.lab off)) (joinLabel (t.capLab k) t.ctlLab), {}, none, none⟩ none 0
    rw [C.cap k, ha, C.reg, C.lab, C.capLab, C.ctlLab]
  | alloc k sz lb kd pu ly ex b g o h4 h5 h6 h7 h8 _ h9 =>
    obtain ⟨h10, h11⟩ := E.place hP hwf hr N he h9
    rw [E.count] at h9
    subst h9
    cases hO o h4
    rw [← C.reg] at h5 h6 h7 h10
    refine ⟨_, _, .alloc k sz lb kd pu ly ex b h5 h6 h10 h11 h7 hdur (Hw.inPool_none hpool), ?_, ?_, fun _ _ _ _ h =>
        (by cases h),
      fun _ => ⟨C.laid (E.room hpool) k sz ⟨b, _, true⟩, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .alloc
    · exact ⟨rfl, (toCellKind_kindOf kd ex).symm⟩
    · show Ev.alloc c b (l.reg sz) _ _ lb (toCellKind (kindOf kd) ex) pu 0 ly (joinLabel (l.lab sz) l.ctlLab) = _
      rw [C.reg, C.lab, C.ctlLab, toCellKind_kindOf]; rfl
  | allocS k r sz lb kd pu ly ex b g o h4 h5 h6 h7 h8 _ h9 =>
    obtain ⟨h10, h11⟩ := E.place hP hwf hr N he h9
    rw [E.count] at h9
    subst h9
    cases hO o h4
    rw [← C.reg] at h5 h6 h7 h10
    refine ⟨_, _, .allocS k r sz lb kd pu ly ex b h5 h6 h10 h11 h7 hdur (Hw.inPool_none hpool), ?_, ?_, fun _ _ _ _ h =>
        (by cases h),
      fun _ => ⟨?_, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .alloc
    · exact ⟨rfl, (toCellKind_kindOf kd ex).symm⟩
    · have h13 := (C.laid (E.room hpool) k sz ⟨b, (s.cells b).elim 0 fun c => c.gen + 1, true⟩).set r 1
              (joinLabel (joinLabel (l.lab sz) l.ctlLab) (s.room hw))
      rw [C.lab, C.ctlLab, E.room hpool] at h13 ⊢
      exact h13
    · show Ev.alloc c b (l.reg sz) _ _ lb (toCellKind (kindOf kd) ex) pu 0 ly (joinLabel (l.lab sz) l.ctlLab) = _
      rw [C.reg, C.lab, C.ctlLab, toCellKind_kindOf]; rfl
  | allocP k r pg lb pu b g o h4 h5 h6 h7 h8 _ h9 =>
    obtain ⟨h10, h11⟩ := E.place hP hwf hr N he h9
    rw [E.count] at h9
    subst h9
    cases hO o h4
    rw [← C.reg] at h5 h7 h10
    refine ⟨_, _, .allocP k r pg lb pu b h5 h6 h10 h11 h7 hdur (Hw.offPool_none hpool), ?_, ?_, fun _ _ _ _ h => (by
        cases h),
      fun _ => ⟨?_, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .alloc
    · refine ⟨rfl, ?_⟩
      rw [PageUse.kind]
      cases pu.device <;> rfl
    · have h12 := (C.laid E.shape k pg ⟨b, (s.cells b).elim 0 fun c => c.gen + 1, true⟩).set r 1
              (joinLabel (joinLabel (l.lab pg) l.ctlLab) s.shapeLab)
      rw [C.lab, C.ctlLab, E.shape] at h12 ⊢
      exact h12
    · show Ev.alloc c b (l.reg pg * hw.pageWords) _ _ lb _ pu.purpose 0 (rawLayout (l.reg pg * hw.pageWords))
        (joinLabel (l.lab pg) l.ctlLab) = _
      rw [C.reg, C.lab, C.ctlLab, PageUse.kind]; cases pu.device <;> rfl
  | allocFail k sz lb kd pu ly ex o h4 _ =>
    cases hO o h4
    refine ⟨_, _, .allocFail k sz lb kd pu ly ex (Hw.refuses_none hpool), ?_, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨C.laid (E.room hpool) k sz noCap, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .allocFail
    · show Ev.allocFail c (l.reg sz) lb (toCellKind (kindOf kd) ex) pu 0 ly ex _ (joinLabel (l.lab sz) l.ctlLab) = _
      rw [C.reg, C.lab, C.ctlLab, toCellKind_kindOf]; rfl
  | allocSFail k r sz lb kd pu ly ex o h4 _ =>
    cases hO o h4
    refine ⟨_, _, .allocSFail k r sz lb kd pu ly ex (Hw.refuses_none hpool), ?_, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨?_, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .allocFail
    · have h12 := (C.laid (E.room hpool) k sz noCap).set r 0 (joinLabel (joinLabel (l.lab sz) l.ctlLab) (s.room hw))
      rw [C.lab, C.ctlLab, E.room hpool] at h12 ⊢
      exact h12
    · show Ev.allocFail c (l.reg sz) lb (toCellKind (kindOf kd) ex) pu 0 ly ex _ (joinLabel (l.lab sz) l.ctlLab) = _
      rw [C.reg, C.lab, C.ctlLab, toCellKind_kindOf]; rfl
  | allocPFail k r pg lb pu o h4 =>
    cases hO o h4
    refine ⟨_, _, .allocPFail k r pg lb pu, ?_, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨?_, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .allocFail
    · have h12 := (C.laid E.shape k pg noCap).set r 0 (joinLabel (joinLabel (l.lab pg) l.ctlLab) s.shapeLab)
      rw [C.lab, C.ctlLab, E.shape] at h12 ⊢
      exact h12
    · show Ev.allocFail c (l.reg pg * hw.pageWords) lb _ pu.purpose 0 (rawLayout (l.reg pg * hw.pageWords)) false _
        (joinLabel (l.lab pg) l.ctlLab) = _
      rw [C.reg, C.lab, C.ctlLab, PageUse.kind]; cases pu.device <;> rfl
  | allocFresh _ _ _ _ _ _ _ _ _ _ _ h4 => rw [hz] at h4; cases h4
  | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h4 => rw [hz] at h4; cases h4
  | allocPFresh _ _ _ _ _ _ _ _ _ h4 => rw [hz] at h4; cases h4
  | free k lb h4 =>
    rw [← C.cap k] at h4 ⊢
    have h5 := E.cell_label hP hwf hr hn h4
    refine ⟨_, _, .free k, ?_, trivial, fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun evs => ?_⟩⟩
    · rw [h5, C.capLab, C.ctlLab]; exact .free
    · show Ev.free c (toHandle (l.cap k)) 0 _ = .free c (toHandle (l.cap k)) 0 _
      rw [h5, C.capLab, C.ctlLab]
  | grant k q au ai h4 =>
    cases hi
    cases h4
    rw [← C.cap k, E.created_label]
    refine ⟨_, _, .grant k q none, ?_, trivial, fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun evs => ?_⟩⟩
    · rw [C.capLab, C.ctlLab, C.reg]; exact .grant
    · show Ev.grant c (l.reg q) (toHandle (l.cap k)) none _ = .grant c (t.reg q) (toHandle (l.cap k)) none _
      rw [C.capLab, C.ctlLab, C.reg]
  | share k q =>
    rw [← C.cap k, E.created_label]
    refine ⟨_, _, .share k q, ?_, trivial, fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun evs => ?_⟩⟩
    · rw [C.capLab, C.ctlLab, C.reg]; exact .share
    · show Ev.share c (l.reg q) (toHandle (l.cap k)) _ = .share c (t.reg q) (toHandle (l.cap k)) _
      rw [C.capLab, C.ctlLab, C.reg]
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
    exact ⟨_, _, .lock m r (h1 _ _ rfl).1 (h1 _ _ rfl).2, .lockAcquire _ _ _, h1 _ _ rfl,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun _ => rfl⟩⟩
  | lockWait m r =>
    exact ⟨_, _, .lockWait m r (h2 _ rfl), .lockWait _ _, h2 _ rfl,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C, fun _ => rfl⟩⟩
  | unlock m =>
    exact ⟨_, _, .unlock m, .lockRelease _ _, trivial,
      fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun _ => rfl⟩⟩
  | send q r lb ch rel au ai h4 =>
    obtain ⟨rfl, rfl⟩ := hi
    cases h4
    refine ⟨_, _, .send q r lb ch false none, ?_, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨C.next, fun evs => ?_⟩⟩
    · rw [C.reg, C.lab, C.ctlLab]; exact .send
    · rw [C.reg, C.lab, C.ctlLab]; rfl
  | ask q =>
    exact ⟨_, _, .ask q, by rw [C.reg]; exact .ask _ _, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨C.next, fun _ => by rw [C.reg]; rfl⟩⟩
  | assert r =>
    exact ⟨_, _, .assert r, by rw [C.reg]; exact .clause _ _, trivial, fun _ _ _ _ h => (by cases h),
      fun _ => ⟨C.next, fun _ => by rw [C.reg]; rfl⟩⟩
  | mark p =>
    exact ⟨_, _, .mark p, .mark _ _, trivial, fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun _ => rfl⟩⟩
  | require p =>
    exact ⟨_, _, .require p, .require _ _, trivial, fun _ _ _ _ h => (by cases h), fun _ => ⟨C.next, fun _ => rfl⟩⟩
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
