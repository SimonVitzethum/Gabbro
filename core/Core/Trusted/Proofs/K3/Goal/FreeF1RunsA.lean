module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.RunsA
public import Core.Trusted.Proofs.K3.M1.F1.FamA.Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A classification for the F1 family from a free admissible start: the reference
  invariant of `F1RefInv` (which a catalogue-conformant start at the declared domains and
  the empty durable region satisfies verbatim), context `0` at the head or just past it,
  every other context at the head, and canonical label bookkeeping in every control;
  number and handle registers are free, as a loader may leave them. The send of the head
  then carries the free register `0` as question and payload, at the declared label, and
  every guarantee of A still holds (the declarations of the five F1 programs admit no
  budget, limit, protocol or reach, and the send label is the declared one).
-/

/-- The invariant of the states reachable at F1 from a free admissible start. -/
def F1InvFree (decl : Decl) (K : Nat) (u : CSys) : Prop :=
  F1RefInv decl u.ref ∧ ((u.ctl 0).pc = K ∨ (u.ctl 0).pc = K + 1) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = K) ∧
  ∀ c r, (u.ctl c).lab r = 0 ∧ (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    (u.ctl c).rel r = false ∧ (u.ctl c).msg r = none ∧ (u.ctl c).taken r = 0 ∧
    (u.ctl c).ctl = []

/-- A fault-free reference step of a run at F1 from a free start. -/
def F1AllowedNFFree (decl : Decl) (Ls Ch : Nat) (r : Step) : Prop :=
  (∃ x, r = .send 0 ⟨x, Ls, x⟩ Ch false none) ∨ (∃ d _rd, r = .tick 0 d _rd) ∨
  (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨ (∃ d, r = .resetDev d) ∨ ∃ c d, r = .clockJump c d

/-- A reference step of a run at F1 from a free start: a fault-free step, or a memory
    fault with a word value. -/
def F1AllowedFree (decl : Decl) (Ls Ch : Nat) (r : Step) : Prop :=
  F1AllowedNFFree decl Ls Ch r ∨ (∃ l v, r = .fault l v ∧ v < 2 ^ 64)

/-- An event of a step at F1 from a free start. -/
def F1EvFormFree (decl : Decl) (K Ls Ch : Nat) (h : Hw) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w x, e = some (.act 0 (some (.send 0 ⟨x, Ls, x⟩ Ch false none)) true d cell w false) ∧
    (u.ctl 0).pc = K) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧ (u.ctl 0).pc = K + 1) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ l v, e = some (.env (.fault l v)) ∧ v < 2 ^ 64 ∧ (h.faults = true ∨ h.stableHw = false)) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧ (pc = K ∨ pc = K + 1)) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ (∃ d, e = some (.env (.resetDev d))) ∨
  ∃ c d, e = some (.clockJump c d)

/-- A partial reset keeps the free-start reference invariant. -/
theorem f1RefInvFree_resetDev {decl : Decl} {s : State} (hs : F1RefInv decl s) (d : Ctx) :
    F1RefInv decl (Step.apply s (.resetDev d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, h8, ?_, h10, h11, rfl⟩
  · intro l
    show (if (List.range (l + 1)).any (fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false) then 0 else s.word l) = 0
    split
    · rfl
    · exact h6 l
  · intro l
    show (if (List.range (l + 1)).any (fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false) then 0 else s.durable l) = 0
    split
    · rfl
    · exact h7 l
  · have hd : (Step.apply s (.resetDev d)).dirty =
        s.dirty.filter (fun p => !((List.range (p.1 + 1)).any fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ p.1 < b + cell.size)
          | none => false)) := rfl
    rw [hd, h10]
    rfl

/-- The context of a step from a free-start invariant state which has started is `0`. -/
theorem f1_ctx_eq_zero_free {decl : Decl} {K : Nat} {u : CSys} (hu : F1InvFree decl K u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- The steps a classified free-start event emits are allowed steps. -/
theorem f1_allowedFree_emit {decl : Decl} {K Ls Ch : Nat} {h : Hw} {u : CSys} {e : Option CEv}
    (he : @F1EvFormFree decl K Ls Ch h u e) :
    ∀ st ∈ CEv.emit e, F1AllowedFree decl Ls Ch st := by
  intro st hst
  rcases he with (⟨d, cell, w, x, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, hv, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨d, rfl⟩ | ⟨c, d, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨x, rfl⟩)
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
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cell, w, rfl⟩))))))))
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨d, rfl⟩))))))))
  · rcases hst with rfl
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨c, d, rfl⟩))))))))))

/-- Under fault-free hardware the emitted steps of a classified free-start event are
    fault-free allowed. -/
theorem f1_allowedNFFree_emit {decl : Decl} {K Ls Ch : Nat} {h : Hw} (hf : h.faults = false)
    (hstable : h.stableHw = true)
    {u : CSys} {e : Option CEv} (he : @F1EvFormFree decl K Ls Ch h u e) :
    ∀ st ∈ CEv.emit e, F1AllowedNFFree decl Ls Ch st := by
  intro st hst
  rcases he with (⟨d, cell, w, x, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, hv, hftrue⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, false, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
  · rcases hftrue with hftrue | hftrue
    · have hcontra : (false : Bool) = true := hf.symm.trans hftrue
      cases hcontra
    · have hcontra : (true : Bool) = false := hstable.symm.trans hftrue
      cases hcontra
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨pc, n, cell, w, sc, ds, rfl⟩))))))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.mem_cons, List.not_mem_nil,
      or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rfl⟩)))))))
  · simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨c, d, rfl⟩))))))))

/-- Step classification at F1 from a free start. -/
theorem cstep_f1_class_free {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hcode : ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K))
    (hentry : ∀ c, code.entry c = K) (hout : ∀ c, decl.outside c = false)
    {h : Hw} (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {u : CSys} (hu : F1InvFree decl K u) {e : Option CEv} {v : CSys}
    (hstep : CStep code decl h u e v) :
    F1InvFree decl K v ∧ @F1EvFormFree decl K Ls Ch h u e ∧
      (∀ st ∈ CEv.emit e, F1AllowedFree decl Ls Ch st) := by
  obtain ⟨href, hpcInv, hpcOther, hctlInv⟩ := hu
  cases hstep with
  | act hfin hout' hstarted hended hinstr hexec =>
    have hc0 := f1_ctx_eq_zero_free ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    have hctl0 : (u.ctl 0).ctl = [] := (hctlInv 0 0).2.2.2.2.2.2
    have haj := ctl_atJoin_fields hctl0 code
    have hlabA : ((u.ctl 0).atJoin code).lab 0 = 0 :=
      (haj.2.2.1 0).trans (hctlInv 0 0).1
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
        some (.send 0 ⟨((u.ctl 0).atJoin code).reg 0, Ls,
          ((u.ctl 0).atJoin code).reg 0⟩ Ch false none) := by
      simp only [hlabA, hctlLabA, Bool.false_and, ↓reduceIte, ite_false,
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
    obtain (⟨hpc0, rfl⟩ | ⟨hpc1, rfl⟩) := hcode _ _ hinstr
    · cases hexec
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact f1RefInv_tick href _ _ false
      · refine Or.inr ?_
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
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin code).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin code).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin code).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show ((u.ctl 0).atJoin code).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inl ⟨h.dur (.send 0 0 Ls Ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 Ls Ch false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 Ls Ch false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin code).next)
              (.send 0 0 Ls Ch false none)), ((u.ctl 0).atJoin code).reg 0, ?_, hpc0⟩
        rw [hvis, h1]
        simp only [Instr.readsArrival]
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inl ⟨h.dur (.send 0 0 Ls Ch false none) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.send 0 0 Ls Ch false none)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.send 0 0 Ls Ch false none)
            (touchOf (u.ctl 0) (((u.ctl 0).atJoin code).next)
              (.send 0 0 Ls Ch false none)), ((u.ctl 0).atJoin code).reg 0, ?_, hpc0⟩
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
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show ((u.ctl 0).atJoin code).lab r = 0
            rw [haj.2.2.1 r]
            exact (hctlInv 0 r).1
          · show (u.ctl 0).capLab r = 0
            exact (hctlInv 0 r).2.1
          · show (u.ctl 0).msgLab r = 0
            exact (hctlInv 0 r).2.2.1
          · show ((u.ctl 0).atJoin code).rel r = false
            rw [haj.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.1
          · show ((u.ctl 0).atJoin code).msg r = none
            rw [haj.2.2.2.2.2.1 r]
            exact (hctlInv 0 r).2.2.2.2.1
          · show (u.ctl 0).taken r = 0
            exact (hctlInv 0 r).2.2.2.2.2.1
          · show ((u.ctl 0).atJoin code).ctl = []
            exact haj.2.2.2.2.2.2
        · simp only [upd, hc0', ↓reduceIte]
          exact hctlInv c r
      · refine Or.inr (Or.inl ⟨h.dur (.jump K) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump K)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump K)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin code) with pc := K }) (.jump K)),
          ?_, hpc1⟩)
        simp only [visibleTo, Instr.readsArrival]
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inl ⟨h.dur (.jump K) (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.jump K)), h.timingCell (u.ref.dom 0),
          h.touch (u.uarch (h.timingCell (u.ref.dom 0))) (.jump K)
            (touchOf (u.ctl 0) ({ ((u.ctl 0).atJoin code) with pc := K }) (.jump K)),
          ?_, hpc1⟩)
        simp only [visibleTo, Instr.readsArrival]
  | env houtStep =>
    rcases outsideStep_f1_class hout href houtStep with
      (⟨c, m, rfl, hc0, hl, hp⟩ | rfl | ⟨l, rfl⟩ | ⟨l, v, rfl, hv⟩ | ⟨d, rfl⟩)
    · subst hc0
      refine ⟨⟨f1RefInv_recv href hl hp, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))
    · refine ⟨⟨f1RefInv_crash href, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine Or.inl ?_
        show (Ctl.init code 0).pc = K
        simp only [Ctl.init, hentry 0]
      · intro c _
        show (Ctl.init code c).pc = K
        simp only [Ctl.init, hentry c]
      · intro c r
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine ⟨⟨f1RefInv_writeBack href l, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))
    · have hftrue : h.faults = true ∨ h.stableHw = false := by
        simp only [OutsideStep] at houtStep
        exact houtStep.1
      refine ⟨⟨f1RefInv_fault href l v, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl, hv, hftrue⟩)))))
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl, hv, hftrue⟩)))))
    · refine ⟨⟨f1RefInvFree_resetDev href d, ?_, ?_, ?_⟩, ?_, ?_⟩
      · by_cases hd0 : d = 0
        · subst hd0
          refine Or.inl ?_
          show ((Ctl.init code) 0).pc = K
          simp only [Ctl.init, hentry 0]
        · simp only [afterOutside, upd, if_neg (show ¬ ((0 : Ctx) = d) from fun hh => hd0 hh.symm)]
          exact hpcInv
      · intro c hcne
        show (upd u.ctl d (Ctl.init code d) c).pc = K
        by_cases hcd : c = d
        · subst hcd
          simp only [afterOutside, upd, if_pos rfl, ↓reduceIte, Ctl.init, hentry c]
        · simp only [afterOutside, upd, if_neg hcd]
          exact hpcOther c hcne
      · intro c r
        by_cases hcd : c = d
        · subst hcd
          simp only [afterOutside, upd, eq_self_iff_true, if_true, Ctl.init]
          exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro⟩
        · simp only [afterOutside, upd, if_neg hcd]
          exact hctlInv c r
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))))))))
      · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))))))))
  | spec hfin hout' hstarted hended hpcEq hwin htrans =>
    have hc0 := f1_ctx_eq_zero_free ⟨href, hpcInv, hpcOther, hctlInv⟩ hstarted
    subst hc0
    rename_i pcS nS wS dsS scS
    refine ⟨⟨?_, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · exact f1RefInv_spec href 0 pcS nS (h.timingCell (u.ref.dom 0)) wS scS dsS
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS,
        h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩))))))
    · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pcS, nS,
        h.timingCell (u.ref.dom 0), wS, scS, dsS, rfl, hpcEq.symm ▸ hpcInv⟩))))))
  | noise htouches =>
    refine ⟨⟨href, hpcInv, hpcOther, hctlInv⟩, ?_, ?_⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))))
    · refine f1_allowedFree_emit (h := h) (K := K) (u := u) ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))))
  | glitch hfin hcpu hout' hstarted hended =>
    rcases hcpu with h | h <;>
      first
        | exact absurd h (fun hh => by rw [hc] at hh; cases hh)
        | exact absurd h (fun hh => by rw [hstable] at hh; cases hh)
  | clockJump _ =>
    refine ⟨⟨href, hpcInv, hpcOther, hctlInv⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))))), ?_⟩
    exact f1_allowedFree_emit (h := h) (K := K) (u := u) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))))))

/-- Reachable-state classification at F1 from a free start (`f1_class_free`). -/
theorem f1_class_free {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hcode : ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K))
    (hentry : ∀ c, code.entry c = K) (hout : ∀ c, decl.outside c = false)
    {h : Hw} (hc : h.cpuFaults = false) (hstable : h.stableHw = true) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, F1InvFree decl K s →
    ReachesBy (CStep code decl h) s es u →
    F1InvFree decl K u ∧ (∀ e ∈ es, ∃ s, @F1EvFormFree decl K Ls Ch h s e) ∧
      (∀ st ∈ emitted CEv.emit es, F1AllowedFree decl Ls Ch st) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    refine ⟨hs, ?_, ?_⟩
    · intro e he
      cases he
    · intro st hst
      cases hst
  | cons e hstep _ ih =>
    obtain ⟨hinv, hev, hemit⟩ := cstep_f1_class_free hcode hentry hout hc hstable hs hstep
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

/-- Fault-free reachable classification at F1 from a free start. -/
theorem f1_class_free_progNF {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hcode : ∀ pc i, code.instr pc = some i →
      (pc = K ∧ i = .send 0 0 Ls Ch false none) ∨ (pc = K + 1 ∧ i = .jump K))
    (hentry : ∀ c, code.entry c = K) (hout : ∀ c, decl.outside c = false)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : F1InvFree decl K s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep code decl h) s0 es u) :
    F1InvFree decl K u ∧ (∀ st ∈ emitted CEv.emit es, F1AllowedNFFree decl Ls Ch st) := by
  obtain ⟨hi, hev, -⟩ := f1_class_free hcode hentry hout hc hinit hr
  refine ⟨hi, ?_⟩
  intro st hst
  simp only [emitted, List.mem_flatMap] at hst
  obtain ⟨e, he, hst⟩ := hst
  obtain ⟨s, hsform⟩ := hev e he
  exact f1_allowedNFFree_emit hf hsform st hst

/-- A free admissible start at F1 keeps the free-start invariant. -/
theorem f1InvFree_init {decl : Decl} {K : Nat} {code : Code}
    (hentry : ∀ c, code.entry c = K)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdurn : s.durRegion = none)
    (hctl : AdmissibleCtl code ctl) :
    F1InvFree decl K ⟨s, ctl, fun _ => 0, []⟩ := by
  obtain ⟨hcells, -, -, hended, -, -, -, -, -, -, hasked, -, -, hdirty, hreceived,
    hprompted, haskedBy, -, -, -, hstarted, -, -, -, hstartDom, -, -, -, -, -, -, -, -, -, -,
    -, hdevCache, hdevPending, hfreshFree⟩ := hs
  refine ⟨⟨fun c => congrFun hstarted c, fun c => congrFun hended c, hdom, fun c => ?_,
    fun l => congrFun hcells l, hdurn, hasked, haskedBy, hprompted, hdirty,
    (fun p hp => by rw [hreceived] at hp; cases hp), hdevPending, hdevCache⟩, ?_, ?_, ?_⟩
  · rw [congrFun hstartDom c]
    exact hdom c
  · exact Or.inl ((hctl 0).1.trans (hentry 0))
  · intro c _
    exact (hctl c).1.trans (hentry c)
  · intro c r
    exact ⟨(hctl c).2.1 r |>.1, (hctl c).2.1 r |>.2.1, (hctl c).2.1 r |>.2.2.1,
      (hctl c).2.1 r |>.2.2.2.1, (hctl c).2.1 r |>.2.2.2.2.1,
      (hctl c).2.1 r |>.2.2.2.2.2, (hctl c).2.2⟩

end Gabbro.Core.Goal.M1.FamA
