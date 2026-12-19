module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification for the sending-loop family (assignment K3-W1b, part 1): in every
  execution of a family program under hardware satisfying its rows, context `0` runs the
  send/jump loop at head address `head` (its send event with label `lbl`, and the tick and
  touch each instruction owes, transient runs standing at `head` or `head + 1`, and answers
  arriving at the label the text declares for their question; the hardware adds noise,
  write-backs, faults and crashes) and every other context does nothing but crash (a context
  acts only after a spawn, and no spawn occurs). The fault disjunct is kept in the form: the
  hardware choice of `p_fault` satisfies no row `3`, so its executions may carry faults where
  the legacy data of the proof forced none. The classification is by induction on the
  `Thread` derivations, over a control invariant that the send and the jump alone preserve;
  it is the `p0` classification (`B/RunsB.lean`) with the head address and send label as
  parameters.
-/

/-- The control invariant of a context thread of a family program: every register, label,
    flag, handle and message register empty and zero, no open branch, and the program counter
    and the owed tick and touch are those of the send at `head` or the jump at `head + 1`,
    before or after the tick. -/
def f1BInv (head lbl ch : Nat) (t : TCtl) : Prop :=
  (∀ r, t.reg r = 0) ∧ (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧
  ((t.owed = none ∧ (t.pc = head ∨ t.pc = head + 1 ∨ t.pc = head + 2)) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 lbl ch false none ∧ p.ticked = false ∧
     t.pc = head + 2) ∨
   (∃ p, t.owed = some p ∧ p.ins = .send 0 0 lbl ch false none ∧ p.ticked = true ∧
     t.pc = head + 2) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump head ∧ p.ticked = false ∧ t.pc = head) ∨
   (∃ p, t.owed = some p ∧ p.ins = .jump head ∧ p.ticked = true ∧ t.pc = head) ∨
   (∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧ p.ticked = false ∧ t.pc = head + 1) ∨
   ∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧ p.ticked = true ∧ t.pc = head + 1)

/-- An event of a thread of a family program: the send of its context, a tick or a touch of
    that context, an answer to it, a crash, or a transient run of it standing at the head or
    after it. -/
def f1AllowedBEv (head lbl ch : Nat) (c : Ctx) (e : Ev) : Prop :=
  e = .send c ⟨0, lbl, 0⟩ ch false none ∨
  (∃ d rd, e = .tick c d rd) ∨
  (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨
  e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧ (pc = head ∨ pc = head + 1 ∨ pc = head + 2)

/-- An event of an execution of a family program: the send of context `0`, a tick or touch
    of it, an answer to it at the label `qlab` declares for its question with a word payload,
    a transient run of it standing at the head or after it, a crash, a fault, or a hardware
    noise or write-back. -/
def f1BEventForm (head lbl ch : Nat) (qlab : Nat → Nat) (e : Ev) : Prop :=
  e = .send 0 ⟨0, lbl, 0⟩ ch false none ∨
  (∃ d rd, e = .tick 0 d rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨
  e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧ (pc = head ∨ pc = head + 1 ∨ pc = head + 2)) ∨
  (∃ l v, e = .fault l v) ∨
  (∃ cell w, e = .noise cell w) ∨
  (∃ l, e = .writeBack l) ∨
  ∃ l, e = .drainDev l

/-- The starting control of every context of a family program keeps the invariant: it
    stands at the head entry with nothing owed. -/
theorem f1BInv_init {C : Code} {head lbl ch : Nat}
    (hentry : ∀ c, C.entry c = head) (c : Ctx) : f1BInv head lbl ch (TCtl.init C c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, Or.inl ⟨rfl, Or.inl (hentry c)⟩⟩

/-- Thread classification for a family code (`thread_f1_class`): by induction on the thread
    derivation, every event of a context starting from an invariant control (every context
    starts at the head) is allowed, under hardware whose registers do not fault. The send is
    the only emitting instruction and the jump the only silent one; a stop never stands at
    the head or after it. -/
theorem thread_f1_class {head lbl ch : Nat} {C : Code}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .const 0 0) ∨ (pc = head + 1 ∧ i = .send 0 0 lbl ch false none) ∨
        (pc = head + 2 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs → f1BInv head lbl ch t →
      ∀ p ∈ evs, f1AllowedBEv head lbl ch c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs with
        | const r v =>
          have hctl' : (t.atJoin C.joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
            simp only [TCtl.ctlLab, hctl', List.foldl_nil]
          have hreg' : ∀ x, (((t.atJoin C.joinAt).put 0 0
                ((t.atJoin C.joinAt).ctlLab)).next).reg x = 0 := by
            intro x
            by_cases hx : x = 0
            · subst hx
              show (if (0 : Reg) = 0 then (0 : Nat) % 2 ^ 64 else
                (t.atJoin C.joinAt).reg 0) = 0
              simp only [↓reduceIte]
            · show (if x = 0 then (0 : Nat) % 2 ^ 64 else (t.atJoin C.joinAt).reg x) = 0
              rw [if_neg hx]
              exact hreg x
          have hlab' : ∀ x, (((t.atJoin C.joinAt).put 0 0
                ((t.atJoin C.joinAt).ctlLab)).next).lab x = 0 := by
            intro x
            by_cases hx : x = 0
            · subst hx
              show (if (0 : Reg) = 0 then (t.atJoin C.joinAt).ctlLab else
                (t.atJoin C.joinAt).lab 0) = 0
              simp only [↓reduceIte, hctlLab]
            · show (if x = 0 then (t.atJoin C.joinAt).ctlLab else (t.atJoin C.joinAt).lab x) = 0
              rw [if_neg hx]
              exact hlab x
          have hrel' : ∀ x, (((t.atJoin C.joinAt).put 0 0
                ((t.atJoin C.joinAt).ctlLab)).next).rel x = false := by
            intro x
            by_cases hx : x = 0
            · subst hx
              show (if (0 : Reg) = 0 then false else
                (t.atJoin C.joinAt).rel 0) = false
              simp only [↓reduceIte]
            · show (if x = 0 then false else (t.atJoin C.joinAt).rel x) = false
              rw [if_neg hx]
              exact hrel x
          have hpc' : (((t.atJoin C.joinAt).put 0 0
                ((t.atJoin C.joinAt).ctlLab)).next).pc = head + 1 := by
            show t.pc + 1 = head + 1
            rw [hpc]
          exact ih ⟨hreg', hlab', hrel', hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc'⟩)))))⟩ q hq
      · rw [rins] at hs
        cases hs
      · rw [rins] at hs
        have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | jump k =>
          exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rins, rfl, rfl⟩)))⟩ q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hem
        cases hem
      · rw [rins] at hem
        have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := hreg 0
        have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := hlab 0
        have hrel0 : (t.atJoin C.joinAt).rel 0 = false := hrel 0
        have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
          simp only [TCtl.ctlLab, hctl', List.foldl_nil]
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = head + 2 := by
          show t.pc + 1 = head + 2
          rw [hpc]
        cases hem with
        | send q0 p0 lb ch rel auth ai hA =>
          have hai : ai = none := hA
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · simp only [f1AllowedBEv, hreg0, hlab0, hrel0, hctlLab, hai, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, joinLabel, Nat.or_zero]
            exact Or.inl True.intro
          · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rins, rfl, hpc1⟩)⟩ q hq
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))))⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inl ⟨hw.dur qd.ins qd.w qd.view, qd.ins.readsArrival, rfl⟩)
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hsucc : f1BInv head lbl ch { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr (Or.inr hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨pd.cell,
          hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch, rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hsucc : f1BInv head lbl ch { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpc⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨pd.cell,
          hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch, rfl⟩))
      · exact ih hsucc q hq
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hsucc : f1BInv head lbl ch { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨pd.cell,
          hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch, rfl⟩))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl,
          ?_⟩))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact ih (f1BInv_init hentry c) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

/-- Execution classification for the family (`f1_b_class`): every event of every execution
    of a family program has the classified form. A hardware event is a crash, a fault, a
    noise or a write-back; an event of a context other than `0` would need a spawn of it
    since the last crash, and no spawn occurs. -/
theorem f1_b_class {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .const 0 0) ∨ (pc = head + 1 ∧ i = .send 0 0 lbl ch false none) ∨
        (pc = head + 2 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) :
    ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e := by
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hspawn : ∀ (s : Nat) (c₀ c' d : Nat), x.event s ≠ some (.spawn c₀ c' d) := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs :=
      hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hform := thread_f1_class hInstr hentry hcpu (hcInfo.1 (hout c₀)).1
      (f1BInv_init hentry c₀) (s, .spawn c₀ c' d) hmem
    rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
      ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hform := thread_f1_class hInstr hentry hcpu (hcInfo.1 (hout e.ctx)).1
      (f1BInv_init hentry e.ctx) (i, e) hmem
    by_cases hc0 : e.ctx = 0
    · rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .send e.ctx ⟨0, lbl, 0⟩ ch false none := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl ⟨dd, _rd, rfl⟩)
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
      · have hh' : e = .recv e.ctx m := hh
        have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
        rw [hh', hc0]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩)))
        · rw [hlab, hlabel]
        · exact (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl,
          hpc⟩)))))
    · by_cases hcr : e = .crash
      · rw [hcr]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · obtain ⟨s, c₀, d, hs, -, -⟩ :=
          (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
        exact absurd hs (hspawn s c₀ e.ctx d)

end Gabbro.Core.Goal.M1.FamB
