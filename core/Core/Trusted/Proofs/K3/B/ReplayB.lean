module

public import Core.Trusted.Proofs.K3.B.CounterExecB
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Sequential consistency for `p0` fails over machine B (assignment K3-B5): in every run of A at
  `p0` the send step reads as send, tick and touch in immediate succession, so in the surviving
  untimed thread of context `0` every send is immediately followed by its tick
  (`adjOK_replay`, by induction on the A trace over the classified steps). The counterexample
  execution `xSC` of `CounterExecB` is an execution of `p0` in B whose untimed thread is
  `[send, recv, tick]`: an answer arrives between the send and its tick, which no run of A
  reproduces. Hence the SC conjunct of `GabbroGoal` does not hold for `M0` at `p0`, although
  its premises (sequentially consistent atomics only, no clock read, no outside writes) do.
-/

/-- A list of events in which no send stands last or is followed by anything but its tick. -/
def AdjOK : List Ev → Prop
  | [] => True
  | [a] => a ≠ sendEvN
  | a :: b :: l => (a ≠ sendEvN ∨ b = .tick 0 0) ∧ AdjOK (b :: l)

/-- The last event of an `AdjOK` list is no send. -/
theorem adjOK_last : ∀ {l : List Ev}, AdjOK l → ∀ {pre : List Ev} {a : Ev},
    l = pre ++ [a] → a ≠ sendEvN := by
  intro l
  induction l with
  | nil =>
    intro _ pre a h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hfalse : False := by omega
    exact hfalse.elim
  | cons x l ih =>
    intro hl pre a h
    cases l with
    | nil =>
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, List.not_mem_nil, and_true] at h
        subst h
        exact hl
      | cons c pre' =>
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hfalse : False := by omega
        exact hfalse.elim
    | cons b l' =>
      cases pre with
      | nil =>
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hfalse : False := by omega
        exact hfalse.elim
      | cons c pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨-, h2⟩ := h
        exact ih hl.2 h2

/-- Prepending a non-send event whose predecessor condition is met keeps `AdjOK`. -/
theorem adjOK_prepend_single {x : Ev} (hx : x ≠ sendEvN) {l : List Ev} (hl : AdjOK l) :
    AdjOK (x :: l) := by
  cases l with
  | nil => exact hx
  | cons a l => exact ⟨Or.inl hx, hl⟩

/-- Prepending the send with its tick keeps `AdjOK`. -/
theorem adjOK_prepend_sendTick {l : List Ev} (hl : AdjOK l) :
    AdjOK ([sendEvN, .tick 0 0] ++ l) := by
  show AdjOK (sendEvN :: .tick 0 0 :: l)
  exact ⟨Or.inr rfl, adjOK_prepend_single
    (by intro h; simp only [sendEvN, reduceCtorEq] at h) hl⟩

/-- Reading one step with the events read so far empty, then the rest. -/
theorem readRun_cons_allowed {σ : State} {r : Step} {rs : List Step}
    (h : ∀ st ∈ rs, AllowedStep st) :
    AB.readRun σ [] (r :: rs) = [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs := by
  have h2 := readRun_append_allowed (σ := r.apply σ) (acc := [AB.readStep σ [] r])
    (rs := rs) h
  exact h2

/-- Reading two runs in succession reads the first, then the second from the state it leaves. -/
theorem readRun_append_steps : ∀ {rs1 rs2 : List Step} {σ : State},
    (∀ st ∈ rs1 ++ rs2, AllowedStep st) →
    AB.readRun σ [] (rs1 ++ rs2) =
      AB.readRun σ [] rs1 ++ AB.readRun (rs1.foldl (fun s r => Step.apply s r) σ) [] rs2 := by
  intro rs1 rs2
  induction rs1 with
  | nil =>
    intro σ _
    exact (List.nil_append _).symm
  | cons r rs ih =>
    intro σ h
    have h1 : ∀ st ∈ rs ++ rs2, AllowedStep st :=
      fun st hst => h st (List.mem_cons_of_mem _ hst)
    have h2 : ∀ st ∈ rs, AllowedStep st :=
      fun st hst => h1 st (List.mem_append_left _ hst)
    have h3 : ∀ st ∈ (r :: rs), AllowedStep st :=
      fun st hst => h st (List.mem_append_left _ hst)
    calc AB.readRun σ [] ((r :: rs) ++ rs2) =
          [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] (rs ++ rs2) :=
        readRun_cons_allowed h1
      _ = [AB.readStep σ [] r] ++
            (AB.readRun (r.apply σ) [] rs ++
              AB.readRun (rs.foldl (fun s r => Step.apply s r) (r.apply σ)) [] rs2) := by
        rw [ih h1]
      _ = ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) ++
            AB.readRun (rs.foldl (fun s r => Step.apply s r) (r.apply σ)) [] rs2 := by
        rw [List.append_assoc]
      _ = AB.readRun σ [] (r :: rs) ++
            AB.readRun ((r :: rs).foldl (fun s r => Step.apply s r) σ) [] rs2 := by
        simp only [readRun_cons_allowed h2, List.foldl_cons]

/-- Every run of A at `p0` reads, in context `0`'s surviving untimed thread, with every send
    immediately followed by its tick: the send step of A reads as send, tick, touch in immediate
    succession, the jump reads as tick and touch, an answer or a crash as themselves, and a
    transient run, noise and a write-back survive nowhere. -/
theorem adjOK_replay {h : Hw} (hrows : M0.rowsHold p0 h) :
    ∀ {s0 : CSys} {es : List (Option CEv)} {u : CSys},
      ReachesBy (M0.step p0 h) s0 es u → P0Inv s0 → ∀ σ : State,
        AdjOK (threadSurvEvs (AB.readRun σ [] (emitted CEv.emit es)) 0) := by
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  intro s0 es u hr
  induction hr with
  | refl s =>
    intro _ _
    exact True.intro
  | cons e0 hstep hr ih =>
    rename_i s0 v0 u0 tr'
    intro hinv σ
    obtain ⟨-, hevform, -⟩ := cstep_p0_class hf hc hinv hstep
    have hall : ∀ st ∈ emitted CEv.emit (e0 :: tr'), AllowedStep st :=
      (a_class hf hc hinv (ReachesBy.cons _ hstep hr)).2.2
    have hseg : emitted CEv.emit (e0 :: tr') =
        CEv.emit e0 ++ emitted CEv.emit tr' := by
      simp only [emitted, List.flatMap_cons]
    have hallapp : ∀ st ∈ CEv.emit e0 ++ emitted CEv.emit tr', AllowedStep st := by
      intro st hst
      apply hall
      rw [hseg]
      exact hst
    have hallow_emit : ∀ st ∈ CEv.emit e0, AllowedStep st :=
      fun st hst => hallapp st (List.mem_append_left _ hst)
    rw [hseg, readRun_append_steps hallapp, threadSurvEvs_append]
    have hinvv : P0Inv v0 := (cstep_p0_class hf hc hinv hstep).1
    rcases hevform with ⟨d, cell, w, rfl, hpc0⟩ | ⟨d, cell, w, rfl, hpc1⟩ |
      ⟨m, rfl, hlab, hpay⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d
            cell w)))) 0 = [sendEvN, .tick 0 0] := by
        have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell
            w)) = [.send 0 ⟨0, 0, 0⟩ 0 false none, .tick 0 d, .touch 0 cell w] := rfl
        have ht1 : ∀ st ∈ ([.tick 0 d, .touch 0 cell w] : List Step), AllowedStep st :=
          fun st hst => hallow_emit st (by rw [hemit]; exact List.mem_cons_of_mem _ hst)
        have ht2 : ∀ st ∈ ([.touch 0 cell w] : List Step), AllowedStep st :=
          fun st hst => hallow_emit st (by rw [hemit]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hst))
        rw [hemit, readRun_cons_allowed ht1, readRun_cons_allowed ht2,
          readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append, threadSurvEvs_append, threadSurvEvs_append]
        have e1 : AB.readStep σ [] (.send 0 ⟨0, 0, 0⟩ 0 false none) = sendEvN := rfl
        have e2 : ∀ σ', AB.readStep σ' [] (.tick 0 d) = .tick 0 d := fun _ => rfl
        have e3 : ∀ σ', AB.readStep σ' [] (.touch 0 cell w) = .touch 0 cell w := fun _ => rfl
        rw [e1, e2, e3]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, sendEvN, ↓reduceIte, ite_true, ite_false,
          Bool.true_eq_false, List.nil_append, List.cons_append, List.append_nil,
          Option.toList_some, Option.toList_none, and_true, true_and]
      rw [hcontrib]
      exact adjOK_prepend_sendTick (ih hinvv _)
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.act 0 none false d cell w)))) 0 = [.tick 0 0] := by
        have hemit : CEv.emit (some (.act 0 none false d cell w)) =
            [.tick 0 d, .touch 0 cell w] := rfl
        have ht1 : ∀ st ∈ ([.touch 0 cell w] : List Step), AllowedStep st :=
          fun st hst => hallow_emit st (by rw [hemit]; exact List.mem_cons_of_mem _ hst)
        rw [hemit, readRun_cons_allowed ht1,
          readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append, threadSurvEvs_append]
        have e2 : ∀ σ', AB.readStep σ' [] (.tick 0 d) = .tick 0 d := fun _ => rfl
        have e3 : ∀ σ', AB.readStep σ' [] (.touch 0 cell w) = .touch 0 cell w := fun _ => rfl
        rw [e2, e3]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
          Option.toList_none, and_true, true_and]
      rw [hcontrib]
      exact adjOK_prepend_single
        (by intro hcontra; simp only [sendEvN, reduceCtorEq] at hcontra) (ih hinvv _)
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.env (.recv 0 m))))) 0 = [.recv 0 (AB.toMessage m)] := by
        have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit, readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append]
        have e1 : ∀ σ', AB.readStep σ' [] (.recv 0 m) = .recv 0 (AB.toMessage m) :=
          fun _ => rfl
        rw [e1]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, List.cons_append, List.append_nil, Option.toList_some,
          Option.toList_none, and_true, true_and, AB.toMessage]
      rw [hcontrib]
      exact adjOK_prepend_single
        (by intro hcontra; simp only [sendEvN, reduceCtorEq] at hcontra) (ih hinvv _)
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.env .crash)))) 0 = [] := by
        have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit, readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append]
        have e1 : ∀ σ', AB.readStep σ' [] (.crash) = .crash := fun _ => rfl
        rw [e1]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, Option.toList_some, Option.toList_none, and_true, true_and,
          Bool.false_and, false_and]
      rw [hcontrib]
      simp only [List.nil_append]
      exact ih hinvv _
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.env (.writeBack l))))) 0 = [] := by
        have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit, readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append]
        have e1 : ∀ σ', AB.readStep σ' [] (.writeBack l) = .writeBack l := fun _ => rfl
        rw [e1]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, Option.toList_some, Option.toList_none, and_true, true_and,
          Bool.false_and, false_and]
      rw [hcontrib]
      simp only [List.nil_append]
      exact ih hinvv _
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.spec 0 pc n cell w sc ds)))) 0 = [] := by
        have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) = [.spec 0 pc n cell w sc ds] :=
          rfl
        rw [hemit, readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append]
        have e1 : ∀ σ', AB.readStep σ' [] (.spec 0 pc n cell w sc ds) =
            .spec 0 pc n cell w sc ds := fun _ => rfl
        rw [e1]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, Option.toList_some, Option.toList_none, and_true, true_and,
          Bool.false_and, false_and]
      rw [hcontrib]
      simp only [List.nil_append]
      exact ih hinvv _
    · have hcontrib : threadSurvEvs
          (AB.readRun σ [] (CEv.emit (some (.noise cell w)))) 0 = [] := by
        have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit, readRun_cons_allowed (fun st hst => absurd hst List.not_mem_nil),
          threadSurvEvs_append]
        have e1 : ∀ σ', AB.readStep σ' [] (.noise cell w) = .noise cell w := fun _ => rfl
        rw [e1]
        simp only [threadSurvEvs, threadSurvEv, AB.readRun, List.filterMap_cons, List.filterMap_nil, Ev.ctx,
          Ev.ofHw, Ev.timing, Ev.untimed, ↓reduceIte, ite_true, ite_false, Bool.true_eq_false,
          List.nil_append, Option.toList_some, Option.toList_none, and_true, true_and,
          Bool.false_and, false_and]
      rw [hcontrib]
      simp only [List.nil_append]
      exact ih hinvv _

/-- The SC conjunct of `GabbroGoal` does not hold for `M0` at `p0`: the counterexample execution
    of `CounterExecB` is an execution of `p0` in B, the code is sequentially consistent and
    clock-free, no outside party writes in it, yet no run of A has its untimed threads, since in
    every A run the send is immediately followed by its tick while here an answer stands
    between them. -/
theorem k3_sc_false : ¬ (∀ p h, M0.accepts p → M0.rowsHold p h → Code.ScOnly (M0.code p) →
    Code.ClockFree (M0.code p) → ∀ x, M0.execsB p h x →
      (x.NoOutsideWrites (M0.decl p).outside ∨ h.mca = true) →
      ∃ y, M0.execsA p h y ∧ SameThreads Ev.untimed x y) := by
  intro hcon
  obtain ⟨h, hrows, hdur, htouch, tcell, htouches⟩ := hwNoise_erfuellbar
  have hsc : Code.ScOnly (M0.code p0) := by
    intro pc i hi
    obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) := p0_code_instr_cases pc i hi <;> rfl
  have hclock : Code.ClockFree (M0.code p0) := by
    intro pc r hi
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases pc (.clock r) hi <;> cases heq
  have hnow : xSC.NoOutsideWrites (M0.decl p0).outside := by
    intro i hh e a d hi _
    exact (evsSC_no_access hi).elim
  obtain ⟨y, hyA, hsame⟩ := hcon p0 h m0_accepts_p0 hrows hsc hclock xSC
    (xSC_execsB hdur htouch tcell htouches) (Or.inl hnow)
  obtain ⟨es, u, hr, hyeq⟩ := hyA
  have hthr : y.ThreadIs Ev.untimed 0 [sendEvN, recvEv, .tick 0 0] :=
    (hsame 0 [sendEvN, recvEv, .tick 0 0]).mp xSC_threadIs
  rw [hyeq, threadIs_ofList_iff] at hthr
  have hadj : AdjOK (threadSurvEvs (AB.readRun (M0.start p0) [] (emitted CEv.emit es)) 0) :=
    adjOK_replay hrows hr p0Inv_init (M0.start p0)
  rw [← hthr] at hadj
  have h1 : sendEvN ≠ sendEvN ∨ recvEv = .tick 0 0 := hadj.1
  rcases h1 with h1 | h1
  · exact h1 rfl
  · simp only [recvEv, reduceCtorEq] at h1

end Gabbro.Core.Goal
