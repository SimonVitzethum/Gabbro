module

public import Core.Trusted.Proofs.K3.M1.Inout.ClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Per-step predicates on the emitted run of the ask-once family (assignment K3-W2):
  `AllSteps` closures under cons and append, the reference state after an event, and
  the two state-reading guarantees, ask-once and ask provenance, by induction on the
  run from the step classification.
-/

/-- `AllSteps` on the empty run. -/
theorem allSteps_nil {s : State} {P : State → Step → Prop} : AllSteps s [] P := by
  intro k st hk
  simp only [List.getElem?_nil] at hk
  cases hk

/-- `AllSteps` on a cons run, from the head step and the tail. -/
theorem allSteps_cons {s : State} {r : Step} {rs : Run} {P : State → Step → Prop}
    (h1 : P s r) (h2 : AllSteps (r.apply s) rs P) : AllSteps s (r :: rs) P := by
  intro k st hk
  cases k with
  | zero =>
    have hkr : st = r := by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact hk.symm
    subst hkr
    exact h1
  | succ k =>
    have hk' : rs[k]? = some st := hk
    have htake : (r :: rs).take (k + 1) = r :: rs.take k := by
      simp only [List.take_succ_cons]
    rw [htake]
    exact h2 k st hk'

/-- `AllSteps` on an append run, from the two parts. -/
theorem allSteps_append {s : State} {l1 l2 : Run} {P : State → Step → Prop}
    (h1 : AllSteps s l1 P) (h2 : AllSteps (s.after l1) l2 P) :
    AllSteps s (l1 ++ l2) P := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append]
    exact h2
  | cons r rs ih =>
    simp only [List.cons_append]
    refine allSteps_cons ?_ (ih ?_ ?_)
    · exact h1 0 r rfl
    · intro k st hk
      exact h1 (k + 1) st hk
    · exact h2

/-- The reference state after a step of machine A is the state after its emitted steps. -/
theorem ref_after_emit {code : Code} {decl : Decl} {h : Hw} {u : CSys} {e : Option CEv}
    {v : CSys} (hstep : CStep code decl h u e v) :
    v.ref = u.ref.after (CEv.emit e) := by
  have htoList : ∀ (r : Option Step) (s : State), s.after r.toList = applyOpt s r := by
    intro r s
    cases r with
    | none => rfl
    | some r => rfl
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    simp only [State.after, CEv.emit, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show List.foldl Step.apply u.ref (Option.toList _) = applyOpt u.ref _ from
      htoList _ _]
    rfl
  | env hout => rfl
  | spec hfin hout hstarted hended hpcEq hwin htrans => rfl
  | noise htouches => rfl
  | glitch hfin hcpu hout hstarted hended => rfl

/-- A per-step predicate proved at every event of an ask-once run holds on the emitted
    run. -/
theorem allSteps_reaches_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, InoutInv base u → CStep (M.code txt) (M.decl txt) h u e v →
      InoutInv base v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InoutInv base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    InoutInv base u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact allSteps_append hstepP ihall

/-- The question `0` is asked at most once unanswered in an ask-once run: the ask step
    stands at the head address, where nothing was asked in this start. -/
theorem askOnceRun_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) (M.init txt) es u) :
    AskOnceRun (M.start txt) (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout F hf hc
    (P := fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class F hf hc hstable hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, rfl, hpc⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) true d cell w false)) =
            [.ask 0 0, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine allSteps_cons ?_ (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil)
    (inoutInv_init F) hr).2
  exact hall

/-- Ask provenance in an ask-once run: an ask cites no answer, and the question was
    asked at most once unanswered when it is asked. -/
theorem askProvenance_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) (M.init txt) es u) :
    AskProvenance (M.start txt) (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout F hf hc
    (P := fun s r => askProvenanceAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class F hf hc hstable hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, rfl, hpc⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) true d cell w false)) =
            [.ask 0 0, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine allSteps_cons ?_ (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil)
    (inoutInv_init F) hr).2
  exact hall

end Gabbro.Core.Goal.M1.Inout
