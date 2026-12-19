module

public import Core.Trusted.Proofs.K3.RunsA
public import Core.Trusted.Proofs.K3.M1.Programs

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A classification for the sending-loop family F1 (assignment K3-W1a): the programs
  `p_det`, `p_fault`, `p_share`, `p_secret` (head at line `1`, send label `0` on channel `0`) and
  `p_blind` (head at line `2`, label `1` on channel `1`) share the body
  `[const 0 0; send 0 0 ℓ ch; jump head]`.
  The lemmas here are the `p0` classification of `Proofs/K3/RunsA.lean` parametrised by the head
  address `K`, send label `Ls`, send channel `Ch` and the declarations (`qlabel` fixes receipt labels);
  the fault-free hardware assumption of the `p0` version is dropped and an environment fault
  step is classified instead, so the same classification serves the fault-declaring program.
  Word and durable contents are unconstrained (a fault may rewrite them; no instruction of the
  family reads memory).
-/

/-- Joining the label `0` on the right changes nothing. -/
theorem joinLabel_zero_right (a : Nat) : joinLabel a 0 = a := by
  simp only [joinLabel, Nat.or_zero]

/-- The reference invariant of the states reachable at F1: only context `0` is started, no
    context has ended, every domain is `0`, no cell exists, nothing is asked, prompted or
    dirty, and every received answer is one for context `0` at its declared label with a word
    payload. -/
def F1RefInv (decl : Decl) (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧
  s.durRegion = none ∧ s.asked = [] ∧ s.askedBy = [] ∧ s.prompted = [] ∧ s.dirty = [] ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = decl.qlabel p.2.qid ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = [] ∧ s.devCache = []

/-- The invariant of the states reachable at F1: context `0` stands at the head `K` or just
    past it, every other context at `K`, and every control register is empty and zero. -/
def F1Inv (decl : Decl) (K : Nat) (u : CSys) : Prop :=
  F1RefInv decl u.ref ∧ ((u.ctl 0).pc = K ∨ (u.ctl 0).pc = K + 1 ∨ (u.ctl 0).pc = K + 2) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = K) ∧
  ∀ c r, (u.ctl c).reg r = 0 ∧ (u.ctl c).lab r = 0 ∧ (u.ctl c).rel r = false ∧
    (u.ctl c).cap r = noCap ∧ (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧
    (u.ctl c).msgLab r = 0 ∧ (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []

/-- A fault-free reference step of a run at F1. -/
def F1AllowedNF (decl : Decl) (Ls Ch : Nat) (r : Step) : Prop :=
  r = .send 0 ⟨0, Ls, 0⟩ Ch false none ∨ (∃ d _rd, r = .tick 0 d _rd) ∨
  (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  ∃ cell w, r = .noise cell w

/-- A reference step of a run at F1: a fault-free step, or a memory fault with a word value. -/
def F1Allowed (decl : Decl) (Ls Ch : Nat) (r : Step) : Prop :=
  F1AllowedNF decl Ls Ch r ∨ (∃ l v, r = .fault l v ∧ v < 2 ^ 64)

/-- An event of a step at F1. -/
def F1EvForm (decl : Decl) (K Ls Ch : Nat) (h : Hw) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨0, Ls, 0⟩ Ch false none)) true d cell w false) ∧
    (u.ctl 0).pc = K + 1) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = K) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = K + 2) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ l v, e = some (.env (.fault l v)) ∧ v < 2 ^ 64 ∧ h.faults = true) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    (pc = K ∨ pc = K + 1 ∨ pc = K + 2)) ∨
  ∃ cell w, e = some (.noise cell w)

/-- The context of a step from an invariant state which has started is `0`. -/
theorem f1_ctx_eq_zero {decl : Decl} {K : Nat} {u : CSys} (hu : F1Inv decl K u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- Context `0` has started in an invariant state. -/
theorem f1_started_zero {decl : Decl} {K : Nat} {u : CSys} (hu : F1Inv decl K u) :
    u.ref.started 0 = true := (hu.1.1 0).trans rfl

/-- A tick keeps the reference invariant. -/
theorem f1RefInv_tick {decl : Decl} {s : State} (hs : F1RefInv decl s) (c : Ctx) (d : Nat)
    (rd : Bool) : F1RefInv decl (Step.apply s (.tick c d rd)) := hs

/-- A transient run keeps the reference invariant. -/
theorem f1RefInv_spec {decl : Decl} {s : State} (hs : F1RefInv decl s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    F1RefInv decl (Step.apply s (.spec c pc n cell w sc ds)) := hs

/-- A receive of context `0` at its declared label keeps the reference invariant. -/
theorem f1RefInv_recv {decl : Decl} {s : State} (hs : F1RefInv decl s) {m : Msg}
    (hl : m.label = decl.qlabel m.qid) (hp : m.payload < 2 ^ 64) :
    F1RefInv decl (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, ?_, h12, h13⟩
  · show (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted) = []
    rw [h8]
    simp only [List.not_mem_nil, ↓reduceIte]
    exact h9
  · intro p hp
    change p ∈ s.received ++ [(0, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h11 p hp
    · exact ⟨rfl, hl, hp⟩

/-- A crash keeps the reference invariant. -/
theorem f1RefInv_crash {decl : Decl} {s : State} (hs : F1RefInv decl s) :
    F1RefInv decl (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨fun c => rfl, fun c => rfl, fun c => h4 c, h4, ?_, h6, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  · intro l
    show (s.cells l).map (fun cell => { cell with state := CellState.freed }) = none
    rw [h5 l]
    rfl
  · intro p hp
    cases hp

/-- A write-back keeps the reference invariant. -/
theorem f1RefInv_writeBack {decl : Decl} {s : State} (hs : F1RefInv decl s) (l : Loc) :
    F1RefInv decl (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13⟩
  show s.dirty.filter (fun p => !decide (p.1 = l)) = []
  rw [h10]
  rfl

/-- A memory fault keeps the reference invariant. -/
theorem f1RefInv_fault {decl : Decl} {s : State} (hs : F1RefInv decl s) (l : Loc) (v : Nat) :
    F1RefInv decl (Step.apply s (.fault l v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, ?_, h11, h12, h13⟩
  · show s.durRegion = none
    exact h6
  · show s.dirty.filter (fun p => !decide (p.1 = l)) = []
    rw [h10]
    rfl

/-- The steps a classified event emits are allowed steps. -/
theorem f1_allowed_emit {decl : Decl} {K Ls Ch : Nat} {h : Hw} {u : CSys} {e : Option CEv}
    (he : @F1EvForm decl K Ls Ch h u e) :
    ∀ st ∈ CEv.emit e, F1Allowed decl Ls Ch st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, hv, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inl (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inl (Or.inr (Or.inl ⟨d, false, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
  · rcases hst with rfl
    exact Or.inr ⟨l, v, rfl, hv⟩
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩)))))))

/-- An outside step at F1 is a receive of context `0`, a crash, a write-back or a memory
    fault: no outside party exists, so no outside access, allocation, grant or share stands. -/
theorem outsideStep_f1_class {decl : Decl} (hout : ∀ c, decl.outside c = false) {h : Hw}
    {s : State} (hs : F1RefInv decl s) {r : Step}
    (hOut : OutsideStep decl h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64) ∨
    r = .crash ∨ (∃ l, r = .writeBack l) ∨ ∃ l v, r = .fault l v ∧ v < 2 ^ 64 := by
  cases r <;> simp only [OutsideStep, hout, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · exact hOut.2.1
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hOut.2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · obtain ⟨-, c1, v1, hp, -⟩ := hOut
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.1] at hp
    cases hp

/-- Step classification at F1: from an invariant state, a step of machine A under
    register-fault-free hardware keeps the invariant, its event is classified, and the
    reference steps it emits are allowed. -/
theorem cstep_f1_class {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hcode : ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .const 0 0) ∨ (pc = K + 1 ∧ i = .send 0 0 Ls Ch false none) ∨
        (pc = K + 2 ∧ i = .jump K))
    (hentry : ∀ c, code.entry c = K) (hout : ∀ c, decl.outside c = false)
    {h : Hw} (hc : h.cpuFaults = false)
    {u : CSys} (hu : F1Inv decl K u) {e : Option CEv} {v : CSys}
    (hstep : CStep code decl h u e v) :
    F1Inv decl K v ∧ @F1EvForm decl K Ls Ch h u e ∧ (∀ st ∈ CEv.emit e, F1Allowed decl Ls Ch st) := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hstep with
  | act hfin hout' hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    obtain ⟨hctlReg0, hctlLab0, -, -, -, -, -, -, hctl0⟩ := hctlInv 0 0
    have haj := ctl_atJoin_fields hctl0 code
    have hregA : ((u.ctl 0).atJoin code).reg 0 = 0 := (haj.2.1 0).trans hctlReg0
    have hlabA : ((u.ctl 0).atJoin code).lab 0 = 0 := (haj.2.2.1 0).trans hctlLab0
    have hctlLabA : ((u.ctl 0).atJoin code).ctlLab = 0 := by
      simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
    have h1 : (some (.send 0 ⟨((u.ctl 0).atJoin code).reg 0,
        joinLabel (joinLabel (joinLabel Ls (((u.ctl 0).atJoin code).lab 0))
          (if false && ((u.ctl 0).atJoin code).rel 0 then 0
            else ((u.ctl 0).atJoin code).lab 0))
          (((u.ctl 0).atJoin code).ctlLab),
        ((u.ctl 0).atJoin code).reg 0⟩ Ch
        (false && ((u.ctl 0).atJoin code).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin code) none)) : Option Step) =
        some (.send 0 ⟨0, Ls, 0⟩ Ch false none) := by
      simp only [hregA, hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
        joinLabel_zero_right, authMsg, Option.some.injEq, reduceCtorEq]
    have hvis : visibleTo u.ref (some (.send 0 ⟨((u.ctl 0).atJoin code).reg 0,
        joinLabel (joinLabel (joinLabel Ls (((u.ctl 0).atJoin code).lab 0))
          (if false && ((u.ctl 0).atJoin code).rel 0 then 0
            else ((u.ctl 0).atJoin code).lab 0))
          (((u.ctl 0).atJoin code).ctlLab),
        ((u.ctl 0).atJoin code).reg 0⟩ Ch
        (false && ((u.ctl 0).atJoin code).rel 0)
        (authMsg u.ref 0 ((u.ctl 0).atJoin code) none))) = true := by
      simp only [h1, visibleTo]
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩ | ⟨hpc2, rfl⟩) := hcode _ _ hinstr
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inr (Or.inl ?_)
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin code).pc + 1 = K + 1
        rw [haj.1, hpc0]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show upd ((u.ctl 0).atJoin code).reg 0 (0 % 2 ^ 64) r = 0
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin code).reg 0 (0 % 2 ^ 64) 0 = 0
              rw [updAtSelf]
            · show upd ((u.ctl 0).atJoin code).reg 0 (0 % 2 ^ 64) r = 0
              rw [updAtOther _ _ hr, haj.2.1 r]
              exact (hctlInv 0 r).1
          · show upd ((u.ctl 0).atJoin code).lab 0
                (((u.ctl 0).atJoin code).ctlLab) r = 0
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin code).lab 0
                  (((u.ctl 0).atJoin code).ctlLab) 0 = 0
              rw [updAtSelf, hctlLabA]
            · show upd ((u.ctl 0).atJoin code).lab 0
                  (((u.ctl 0).atJoin code).ctlLab) r = 0
              rw [updAtOther _ _ hr, haj.2.2.1 r]
              exact (hctlInv 0 r).2.1
          · show upd ((u.ctl 0).atJoin code).rel 0 false r = false
            by_cases hr : r = 0
            · subst hr
              show upd ((u.ctl 0).atJoin code).rel 0 false 0 = false
              rw [updAtSelf]
            · show upd ((u.ctl 0).atJoin code).rel 0 false r = false
              rw [updAtOther _ _ hr, haj.2.2.2.1 r]
              exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin code).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin code).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin code).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0) ((((u.ctl 0).atJoin code).set 0 0
              (((u.ctl 0).atJoin code).ctlLab)).next) (.const 0 0)), ?_, hpc0⟩)
        simp only [visibleTo, Instr.readsArrival]
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inl ⟨h.dur (.const 0 0) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.const 0 0)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.const 0 0)
            (touchOf (u.ctl 0) ((((u.ctl 0).atJoin code).set 0 0
              (((u.ctl 0).atJoin code).ctlLab)).next) (.const 0 0)), ?_, hpc0⟩)
        simp only [visibleTo, Instr.readsArrival]
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inr (Or.inr ?_)
        simp only [upd, ↓reduceIte]
        show ((u.ctl 0).atJoin code).pc + 1 = K + 2
        rw [haj.1, hpc1]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin code).reg r = 0
            rw [haj.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin code).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin code).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin code).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin code).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin code).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inl ⟨h.dur (.send 0 0 Ls Ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 Ls Ch false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 Ls Ch false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin code).next)
              (.send 0 0 Ls Ch false none)), ?_, hpc1⟩
        rw [hvis, h1]
        simp only [Instr.readsArrival]
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inl ⟨h.dur (.send 0 0 Ls Ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 Ls Ch false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 Ls Ch false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin code).next)
              (.send 0 0 Ls Ch false none)), ?_, hpc1⟩
        rw [hvis, h1]
        simp only [Instr.readsArrival]
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inl ?_
        simp only [upd, ↓reduceIte]
      · intro c hcne
        simp only [upd, hcne, ↓reduceIte]
        exact hpcOther c hcne
      · intro c r
        by_cases hc0' : c = 0
        · subst hc0'
          simp only [upd, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin code).reg r = 0
            rw [haj.2.1 r]
            exact (hctlInv 0 r).1
          · show ((u.ctl 0).atJoin code).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).2.1
          · show ((u.ctl 0).atJoin code).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin code).cap r = noCap
            rw [haj.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin code).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.2.2.1
          · show ((u.ctl 0).atJoin code).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inr (Or.inr (Or.inl ⟨h.dur (.jump K) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump K)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump K)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin code) with pc := K }) (.jump K)),
          ?_, hpc2⟩)))
        simp only [visibleTo, Instr.readsArrival]
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inl ⟨h.dur (.jump K) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump K)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump K)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin code) with pc := K }) (.jump K)),
          ?_, hpc2⟩)))
        simp only [visibleTo, Instr.readsArrival]
  | env houtStep =>
    rcases outsideStep_f1_class hout href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, v, rfl, hv⟩)
    · subst hc0
      refine ⟨⟨f1RefInv_recv href hl hp, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
    · refine ⟨⟨f1RefInv_crash href, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Or.inl ?_
        show (Ctl.init code 0).pc = K
        simp only [Ctl.init, hentry 0]
      · intro c _
        show (Ctl.init code c).pc = K
        simp only [Ctl.init, hentry c]
      · intro c r
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · refine ⟨⟨f1RefInv_writeBack href l, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
    · have hftrue : h.faults = true := by
        simp only [OutsideStep] at houtStep
        exact houtStep.1
      refine ⟨⟨f1RefInv_fault href l v, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl, hv, hftrue⟩))))))
      · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl, hv, hftrue⟩))))))
  | spec hfin hout' hstarted hended hpcEq hwin htrans =>
    have hc0 := f1_ctx_eq_zero ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · exact f1RefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS,
        h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩)))))))
    · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS,
        h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩)))))))
  | noise htouches =>
    refine ⟨⟨href, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))))
    · refine f1_allowed_emit (h := h) (K := K) (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))))
  | glitch hfin hcpu hout' hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

/-- Reachable-state classification at F1 (`f1_class`): by induction on the run. -/
theorem f1_class {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hcode : ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .const 0 0) ∨ (pc = K + 1 ∧ i = .send 0 0 Ls Ch false none) ∨
        (pc = K + 2 ∧ i = .jump K))
    (hentry : ∀ c, code.entry c = K) (hout : ∀ c, decl.outside c = false)
    {h : Hw} (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, F1Inv decl K s →
    ReachesBy (CStep code decl h) s es u →
    F1Inv decl K u ∧ (∀ e ∈ es, ∃ s, @F1EvForm decl K Ls Ch h s e) ∧
      (∀ st ∈ emitted CEv.emit es, F1Allowed decl Ls Ch st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_f1_class hcode hentry hout hc hs hstep
    obtain ⟨ihinv, ihevs, ihsteps⟩ := ih hinv
    refine ⟨ihinv, ?_, ?_⟩
    · intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨_, hev⟩
      · exact ihevs e' he'
    · intro st hst
      simp only [emitted, List.flatMap_cons, List.mem_append] at hst
      rcases hst with hst | hst
      · exact hemit st hst
      · exact ihsteps st hst

/-- Under fault-free hardware the emitted steps of a classified event are fault-free allowed. -/
theorem f1_allowedNF_emit {decl : Decl} {K Ls Ch : Nat} {h : Hw} (hf : h.faults = false)
    {u : CSys} {e : Option CEv} (he : @F1EvForm decl K Ls Ch h u e) :
    ∀ st ∈ CEv.emit e, F1AllowedNF decl Ls Ch st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, hv, hftrue⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩)
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
  · have hcontra : (false : Bool) = true := hf.symm.trans hftrue
    cases hcontra
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨pc, n, cell, w, sc, ds, rfl⟩))))))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))))


end Gabbro.Core.Goal.M1.FamA
