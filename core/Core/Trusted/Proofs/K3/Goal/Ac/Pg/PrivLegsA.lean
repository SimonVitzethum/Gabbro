module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivNeA
public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Memory safety at `p_priv` from a free start. -/
theorem priv_memorySafe_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    (hstable : hw.stableHw = true)
    {s0 : CSys} (hinit : InvPrivFree s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (elaborateText p_priv) (Decl.ofText p_priv) hw) s0 es u) :
    MemorySafe s0.ref (emitted CEv.emit es) := by
  have hall := (priv_allSteps_reaches hf hc
    (P := fun s r => memorySafeAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := priv_class_free hf hc hstable hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ |
        ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨d, cell, w, vv, rd, v, rfl, -⟩ |
        ⟨d, cell, w, vv, rd, rfl⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) vv d cell w rd)) =
            [.ask 0 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 1)) vv d cell w rd)) =
            [.ask 0 1, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 2)) vv d cell w rd)) =
            [.ask 0 2, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none))
            vv d cell w rd)) =
            [.send 0 ⟨0, 0, v⟩ 0 false none, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none vv d cell w rd)) =
            [.tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.endCtx 0)) vv d cell w rd)) =
            [.endCtx 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
    hinit hr).2
  exact hall

/-- Ask-once at `p_priv` from a free start. -/
theorem priv_askOnce_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) (hstable : hw.stableHw = true)
    {s0 : CSys} (hinit : InvPrivFree s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (elaborateText p_priv) (Decl.ofText p_priv) hw) s0 es u) :
    AskOnceRun s0.ref (emitted CEv.emit es) := by
  have hall := (priv_allSteps_reaches hf hc
    (P := fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := priv_class_free hf hc hstable hu hstep
      obtain ⟨_, _, _, _, _, _, _, _, _, hask0, hask1, hask2, _, _, _⟩ := hu
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, vv, rd, rfl, hpc⟩ | ⟨d, cell, w, vv, rd, rfl, hpc⟩ |
        ⟨d, cell, w, vv, rd, rfl, hpc⟩ | ⟨d, cell, w, vv, rd, v, rfl, -⟩ |
        ⟨d, cell, w, vv, rd, rfl⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) vv d cell w rd)) =
            [.ask 0 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [hask0 (by omega)]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 1)) vv d cell w rd)) =
            [.ask 0 1, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        show u.ref.askedBy.count (0, 1) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 1)
        rw [hask1 (by omega) (by omega)]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 2)) vv d cell w rd)) =
            [.ask 0 2, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        show u.ref.askedBy.count (0, 2) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 2)
        rw [hask2 (by omega) (by omega)]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none))
            vv d cell w rd)) =
            [.send 0 ⟨0, 0, v⟩ 0 false none, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none vv d cell w rd)) =
            [.tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.endCtx 0)) vv d cell w rd)) =
            [.endCtx 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
    hinit hr).2
  exact hall

/-- Ask provenance at `p_priv` from a free start. -/
theorem priv_askProv_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) (hstable : hw.stableHw = true)
    {s0 : CSys} (hinit : InvPrivFree s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (elaborateText p_priv) (Decl.ofText p_priv) hw) s0 es u) :
    AskProvenance s0.ref (emitted CEv.emit es) := by
  have hall := (priv_allSteps_reaches hf hc
    (P := fun s r => askProvenanceAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := priv_class_free hf hc hstable hu hstep
      obtain ⟨_, _, _, _, _, _, _, _, _, hask0, hask1, hask2, _, _, _⟩ := hu
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, vv, rd, rfl, hpc⟩ | ⟨d, cell, w, vv, rd, rfl, hpc⟩ |
        ⟨d, cell, w, vv, rd, rfl, hpc⟩ | ⟨d, cell, w, vv, rd, v, rfl, -⟩ |
        ⟨d, cell, w, vv, rd, rfl⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) vv d cell w rd)) =
            [.ask 0 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [hask0 (by omega)]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 1)) vv d cell w rd)) =
            [.ask 0 1, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        show u.ref.askedBy.count (0, 1) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 1)
        rw [hask1 (by omega) (by omega)]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 2)) vv d cell w rd)) =
            [.ask 0 2, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        show u.ref.askedBy.count (0, 2) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 2)
        rw [hask2 (by omega) (by omega)]
        exact Nat.zero_le _
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none))
            vv d cell w rd)) =
            [.send 0 ⟨0, 0, v⟩ 0 false none, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none vv d cell w rd)) =
            [.tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.endCtx 0)) vv d cell w rd)) =
            [.endCtx 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
    hinit hr).2
  exact hall

/-- Leak freedom at `p_priv` from a free start. -/
theorem priv_leakFree_free {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) (hstable : hw.stableHw = true)
    {s0 : CSys} (hinit : InvPrivFree s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (elaborateText p_priv) (Decl.ofText p_priv) hw) s0 es u) :
    LeakFree s0.ref (emitted CEv.emit es) := by
  have hall := (priv_allSteps_reaches hf hc
    (P := fun s r => leakFreeAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := priv_class_free hf hc hstable hu hstep
      obtain ⟨hcore, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hu
      obtain ⟨_, _, _, _, _, _, _, hlocks, hticket, hheld, _, _, _, _, _, _, _, _, _⟩ :=
        hcore
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ |
        ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨d, cell, w, vv, rd, v, rfl, -⟩ |
        ⟨d, cell, w, vv, rd, rfl⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) vv d cell w rd)) =
            [.ask 0 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 1)) vv d cell w rd)) =
            [.ask 0 1, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 2)) vv d cell w rd)) =
            [.ask 0 2, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none))
            vv d cell w rd)) =
            [.send 0 ⟨0, 0, v⟩ 0 false none, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none vv d cell w rd)) =
            [.tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.endCtx 0)) vv d cell w rd)) =
            [.endCtx 0, .tick 0 d rd, .touch 0 cell w] := rfl
        rw [hemit]
        refine Gabbro.Core.Goal.M1.Inout.allSteps_cons ?_ (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro
          (Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil))
        refine ⟨?_, ?_, ?_⟩
        · intro cap hcap
          rw [hheld 0] at hcap
          cases hcap
        · intro l r hl
          rw [hlocks l] at hl
          cases hl
        · intro l
          exact hticket 0 l
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact Gabbro.Core.Goal.M1.Inout.allSteps_cons True.intro Gabbro.Core.Goal.M1.Inout.allSteps_nil)
    hinit hr).2
  exact hall

end Gabbro.Core.Goal.M1.Ac
