module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementBase
public import Core.Trusted.Goal.StatementNonVacuous2

/-
  The goal statement: the model is not degenerate (`CodeModel.NonVacuous`), and every accepted program keeps
  every leg over A, B and S (`GabbroGoal`). The model and the legs are in `Goal.Legs` and `Goal.LegsS`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The model is not degenerate. Accepted programs exist, their selected rows can hold (on S together with a
    host that keeps the selected contract), and the premise
    bundles of the conditional legs hold for accepted programs at full strength (their hardware fields and
    eventually clauses): a deterministic program on hardware whose registers do not fault; a program that masks
    faults on hardware that faults, over A and on S; an infinite fair run of A with a context that has started
    and not ended, eventually free of faults, register faults and crashes; an infinite run of A fair with a bound and a
    started context of a domain with a declared share, eventually free of faults, register faults and crashes; fair
    chains in B, strongly and with a bound, in both cases eventually free of faults, register faults and crashes,
    with a context of the program that has started (whether or not it has acted) and has not ended, of a
    domain with a share in the bounded case; fair infinite runs on S, strongly and with a bound, with a thread that has
    not exited (of a domain with a share in the bounded case); a program with sequentially
    consistent atomics and no clock with an execution in B in which the outside writes no memory, and one on
    multi-copy atomic hardware in which the outside writes; two
    different admitted hardware choices of the same kinds; accepted programs linked by dual sessions over a
    ranked wiring, with a fair system run of A that no link breaks, an intact system execution of B, a
    system run on S over links that go up with a thread that has not exited, and a run of A that asked and
    received an answer with no outside grant or share (the backward S premise), premise witnesses for
    the three group-extension conjuncts (a waiting group, after the last loss or crash on A, crash-free on B and on S).
    Every kind of event of S and every marked operation occurs in an `S.Runs` run of an accepted program (the host maps
    fresh memory, the outside writes only what it was given), every kind of transient step runs there (its head choice
    fits where the thread stands, so that choice is not squashed) but a faulting division (where it would fit, the
    division faults for real, which no run of an accepted program on S does: S could not realise the trap on A; deeper
    in a run a division by zero does run transiently, as a sampled zero word at a division, which no architectural
    division of an accepted program produces), every kind of source gives a sampled or transiently loaded word,
    and every kind of observation is seen but a host read (an accepted program's call makes the host read no memory:
    A sends none with an output) and a trap; and so does an output, and an output that is no declared
    release and sends data above the lowest label (under a contract whose output path is blind,
    `S.SysIO.blind`), so the clearances of channels are not vacuous on S. The legs listed here that a program can break
    are each broken by some refused program: each
    guarantee of A (`AList`) and of B (`BList`) but those that hold by the construction of the machines
    (`aBuiltIn`, `bBuiltIn`; `execsA` to `execsB` and portability hold by the construction of the machines
    and are named with them below), each guarantee of a run on S (`sRunList`, on a run along which the operating
    system maps fresh memory) and of the code on S (`sImageList`); noninterference over A and over B;
    refinement of the ideal run over A and over B, on hardware that faults and on hardware that does not;
    noninterference in probability over A and over B, whose premises two adversaries of an accepted program
    meet that choose differently on a history both reach; well-formed declarations and a host contract of the catalogue;
    progress on a fair run of A and in B and continuing on A; sequential
    consistency; determinism over A and over B; the probabilistic guarantees, shares, effects, flows and current answers
    and masked
    faults over A and B (portability holds by the construction of A and B: a run of code that reads no clock
    depends on no field of the hardware that the premise leaves free, so no program breaks it); site reaching over A and
    over B; the entry, boundedness and closedness legs, the device tail and the text leg, each broken by a refused
    well-formed text (the text leg by a text that does not strip); durable mappability on S, broken by a refused
    well-formed text that declares an empty durable region; the definitional conjuncts (the unconditional elaboration
    and site-map pinning, `AdmissibleStart (M.start p)` (definitional, since `M.start` is the empty start by
    definition), the unconditional `Splits` of the rules and the image length bound, which depends on the
    rules' templates rather than on a text alone) carry no program refuter, and pinning the rules' templates to
    reference rules is M0.2; every refuter here is over a well-formed text except the `DeclsWellFormed` refuter, the
    text-leg refuter, the plain-`alloc`-line and halt-entry text refuters and the plain-`alloc`-in-code refuters
    (a well-formed text has no plain `alloc` line, so no well-formed text carries one in its code);
    the `WaitsOn`/`StuckOn`
    extension conjuncts are sub-conjuncts of the system legs and are refuted with them; an accepted program with a
    secret above a level that sends at that level
    with its time, over A and over B, so noninterference speaks of programs that hold secrets; the systems of linked
    programs, among them one whose links respect labels and
    deliver a message, over A and over B; and running on S as meant. The refinement of the ideal run has satisfiable
    premises: an accepted program has a run that takes a unit of two steps (its context inside the unit between them)
    and ends where no context is inside a unit, over A and in B, and on S one on hardware that samples, with a sample
    of a register taken inside a unit of its thread, between an invisible step of it and the next. Each declared
    probabilistic bound has satisfiable premises that are not met trivially, over A and in B, under an adversary
    that lets each random answer arrive once per ask: an accepted program declares a bound on ending above
    zero, of a context whose ending is uncertain (it has not ended with a probability strictly between zero
    and one), a context that ends almost surely and a bound on the expected
    steps, each of a context that acts under a valid adversary; a privacy bound of a question that is not
    random, with two valid blind neighbouring adversaries that choose differently on a history both reach
    before any crash or fault and under which what the program sends differs in probability (so the bound
    speaks of a program whose output depends on the private answer); and a guessing bound below one, of a random
    question, with a valid blind
    adversary under which its answer arrives within the bound on answers and the view differs where only
    the answer does (every other answer the same; so the bound speaks of a program that reveals something of
    the answer); and so on S, with noninterference
    in probability of two valid adversaries that pick alike where the observer sees alike and differ on a
    history both reach. Each kind of probabilistic bound is
    broken by a refused program that declares bounds of that kind only, over A and over B. Every kind of
    reference step is taken, and every kind of event of a code run of A occurs, in some run of an accepted
    program on A, and every kind of event occurs in some execution of an accepted program in B, a fault of a
    register (row 7 holds for every program) and a clock reading (no host has a clock call: no image on S) aside; every
    kind of
    transient choice occurs in a transient run that takes its whole script, over A and in B; on S a fault of a register,
    a fault of a division and a trap aside: S assumes reliable registers, and a division of an accepted program
    never faults (S could not realise it on A). The progress, shares and system witnesses carry the
    row-19 premise bundle (the fair field with its positive bound, bounded runs at that bound, and on
    systems `SystemFair` (with buffer delivery) / `SystemFairB` / `SystemFairS` (scheduler fairness
    only; delivery duties live in the stuck and extension clauses)), and rows 19 and 20 have
    refused-program witnesses beside row 7's. -/
def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false) ∧
  (∃ p h ℓ tr, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    Trace (M.step p h) (M.init p) tr ∧
    ¬ (M.readOf p tr).SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧ ∃ c ch q v t,
      (Obs.sent c ch q v, t) ∈ (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).level h.isolated ℓ) ∧
  (∃ p h ℓ x, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ M.execsB p h x ∧
    ¬ x.SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧
    ∃ c ch q v t, (Obs.sent c ch q v, t) ∈ x.lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
      (M.decl p).release (M.decl p).level h.isolated ℓ) ∧
  (∃ p os hw ℓ tr, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧
    (∃ y ∈ S.inputs (M.simage p) false ℓ tr, y.2.1 ≠ 0) ∧
    ∃ ch q v b t, S.SObs.out ch q v b t ∈ S.observe (M.simage p) hw ℓ tr) ∧
  (∃ p h k pt, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ h.faults = true ∧ 0 < k ∧
    ∃ x, M.execsA p h x ∧ x.FaultsAtMost k ∧ ∃ i l v, x.event i = some (.fault l v)) ∧
  (∃ p os hw k pt, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ (M.decl p).faults = some (k, pt) ∧
    hw.faults = true ∧ 0 < k ∧ ∃ tr, S.Runs (M.simage p) os hw tr ∧ 0 < S.faultsIn tr ∧ S.faultsIn tr ≤ k) ∧
  (∃ p h state label n c, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.crashes = false ∧
    h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ M.rowsOf p ∧
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ (∀ c pc r v cap, label m ≠ some (.glitch c pc r v
      cap)) ∧ label m ≠ some (.env .crash)) ∧
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    FairRun (M.code p) (M.decl p) h state label ∧ (state n).ref.started c = true ∧ (M.decl p).outside c = false ∧
      deviceCtx p c = false ∧
    (state n).ref.ended c = false) ∧
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    x.NoOutsideWrites (M.decl p).outside) ∧
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    h.mca = true ∧ ¬ x.NoOutsideWrites (M.decl p).outside) ∧
  (∃ p h h', M.accepts p ∧ M.rowsHold p h ∧ M.rowsHold p h' ∧ h ≠ h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧
    h.mac = h'.mac ∧ h.keyOf = h'.keyOf ∧
    h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧ h.crashes = h'.crashes ∧ h.pageWords = h'.pageWords ∧
    (h'.mca = true → h.mca = true) ∧ Code.ClockFree (M.code p)) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    state 0 = ((fun k => M.init (ps.getD k "")), []) ∧
    (∀ t, SysStep (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w (state t) (label t)
      (state (t + 1))) ∧
    SystemFair (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w state label ∧
    (∀ k, k < ps.length → (hs k).fair = true ∧ 0 < (hs k).fairBound) ∧
    (∀ t, ¬ Broken w ps.length state label t) ∧
    LinksFlow (fun k => M.decl (ps.getD k "")) w ∧
    ∃ t k, (deliver (w.out k) (label t k)).isSome) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Execution) (dlv : DlvB),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧ DualSessions (fun k => M.decl (ps.getD k "")) ps.length w
      ∧
    SysExecB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel)
      (fun k => (hs k).authenticLink) ps.length w xs dlv ∧
      SysIntactB w ps.length xs dlv ∧
    LinksFlow (fun k => M.decl (ps.getD k "")) w ∧ ∃ k i j, dlv k i j = true) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink) (trs : Nat → S.STrace)
    (dlv : Nat → Nat → Option Nat), w ≠ [] ∧
    (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysRun (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlv ∧
    ∃ l ∈ w, ∃ e ∈ l.ends, ∃ i j v, dlv e.1 i = some j ∧ S.SendsOn (M.simage (ps.getD e.1 "")) (trs e.1) i e.2.1 v ∧
    ∃ kk tt th, S.AtEndS (fun k => M.simage (ps.getD k "")) oss hws trs kk tt th ∧ th.done = false ∧
      ∀ k, k < ps.length → ∀ (i : Nat) (s : S.SState), (trs k)[i]? ≠ some (s, S.SEv.crash)) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Nat → Execution) (dlvs : Nat → DlvB),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    SysChainB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel)
      (fun k => (hs k).authenticLink) ps.length w xs dlvs ∧
    SystemFairB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel)
      (fun k => (hs k).authenticLink) ps.length w xs dlvs ∧
    (∀ t k i, k < ps.length → (xs t k).event i ≠ some .crash) ∧
    (∀ k, k < ps.length → (hs k).fair = true ∧ 0 < (hs k).fairBound)) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink) (trs : Nat → Nat → S.STrace)
    (dlvs : Nat → Nat → Nat → Option Nat), w ≠ [] ∧
    (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysChainS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
    S.SystemFairS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
    (∀ t k (i : Nat) (s : S.SState), k < ps.length → (trs t k)[i]? ≠ some (s, S.SEv.crash)) ∧
    (∀ k, k < ps.length → (oss k).fairSched = true ∧ 0 < (oss k).fairBound)) ∧
  M.WaitsGroupWitnessA ∧ M.WaitsGroupWitnessB ∧ M.WaitsGroupWitnessS ∧
  (∃ p h k state label i c n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.crashes = false ∧
    h.cpuFaults = false ∧
    h.fair = true ∧ k = h.fairBound ∧ 19 ∈ M.rowsOf p
    ∧ IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    0 < k ∧ BoundedFairRun (M.code p) (M.decl p) h k state label ∧ (∃ N', ∀ m, N' ≤ m → label m ≠ some (.env .crash)) ∧
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ (∀ c pc r v cap, label m ≠ some (.glitch c pc r
      v cap))) ∧
    (state i).ref.started c = true ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (state i).ref.ended c = false ∧ (M.decl p).share ((state
      i).ref.dom c) = some n ∧ 0 < n) ∧
  (∃ p h xs n c, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.crashes = false ∧
    h.fair = true ∧ 0 < h.fairBound ∧ 19 ∈ M.rowsOf p ∧ ChainB
    (M.execsB p h) xs ∧
    FairChainB (M.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧ (∀ c pc r v h,
      chainEvent xs m ≠ some (.glitch c pc r v h)) ∧ chainEvent xs m ≠ some .crash) ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c) ∧
  (∃ p h b xs k c d n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.crashes = false ∧ h.cpuFaults = false ∧
    h.fair = true ∧ b = h.fairBound ∧ 19 ∈ M.rowsOf p ∧ ChainB (M.execsB p h) xs ∧
    0 < b ∧ BoundedFairChainB (M.execsB p h) (fun d => ((M.decl p).outside d || deviceCtx p d) && !(deviceCtx p d)) b xs
      ∧ (∃ N', ∀ m, N' ≤ m → chainEvent xs m ≠ some .crash) ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some
        (.fault l v)) ∧ (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h))) ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (M.decl p).share d = some n ∧ 0 < n ∧
    (xs k).StartedThisStart c ∧ (xs k).LastDomain c d ∧ (xs k).NotEnded c) ∧
  (∃ p os hw st lb n k t, M.accepts p ∧ M.hwOkS p hw ∧ hw.faults = false ∧ hw.cpuFaults = false ∧ S.OsOk (M.scontract p)
    os ∧ os.fairSched = true ∧ 0 < os.fairBound ∧ 19 ∈ M.rowsOfS p ∧
    S.InfRun (M.simage p) os hw st lb ∧ S.Fair (M.simage p) os hw st lb ∧
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧ lb m ≠ .crash) ∧
    (st n).threads k = some t ∧
    t.done = false) ∧
  (∃ p os hw b st lb n k t d sh, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    os.fairSched = true ∧ b = os.fairBound ∧ 19 ∈ M.rowsOfS p ∧
    S.InfRun (M.simage p) os hw st lb ∧ S.BoundedFair (M.simage p) os hw b st lb ∧
    (∃ N, ∀ m, N ≤ m → lb m ≠ .crash) ∧
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v)) ∧ (st n).threads k = some t ∧
    t.done = false ∧ (M.simage p).decl.share d = some sh ∧ S.DomainAt (S.prefixOf st lb (n + 1)) (M.simage p) k n d) ∧
  (∀ e : S.SEv, (∀ k r v, e ≠ .glitch k r v) → (∀ k, e ≠ .trap k) → ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st :
    S.SState) (e' : S.SEv), M.accepts p ∧
    M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, e') ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ ch : S.SpecStep, (∀ q v, ch ≠ .divFault q v) → ∃ p os hw, ∃ tr : S.STrace, ∃ (i k : Nat) (st : S.SState) (t :
    S.Thread) (ch' : S.SpecStep)
      (sc : List S.SpecStep) (obs : List (Nat × Nat × Nat)), M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, .spec k (ch' :: sc) obs) ∧ st.threads k = some t ∧
    ch'.Fits (M.simage p).code hw (st.sampleOf hw k) st.starts t st.mem ∧ ch'.ctorIdx = ch.ctorIdx) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ (i k a : Nat) (st : S.SState) (sc : List S.SpecStep) (obs : List (Nat × Nat × Nat)),
    M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, .spec k sc obs) ∧ (1, a, 0) ∈ obs) ∧
  (∀ src : S.Src, ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st : S.SState) (src' : S.Src), M.accepts p ∧
    M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧ src'.ctorIdx = src.ctorIdx ∧
    ((∃ v, tr[i]? = some (st, .sampled src' v)) ∨
      ∃ k t sc obs, tr[i]? = some (st, .spec k (.sample src' :: sc) obs) ∧ st.threads k = some t ∧
        (S.SpecStep.sample src').Fits (M.simage p).code hw (st.sampleOf hw k) st.starts t st.mem)) ∧
  (∀ o : S.SObs, (∀ a v t, o ≠ .hostRead a v t) → (∀ t, o ≠ .trap t) → ∃ p os hw ℓ, ∃ tr : S.STrace,
    ∃ o' : S.SObs, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧
    o' ∈ S.observe (M.simage p) hw ℓ tr ∧ o'.ctorIdx = o.ctorIdx) ∧
  (∀ o : S.SOpV, ∃ p os hw, ∃ tr : S.STrace, ∃ i, ∃ o' : S.SOpV, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os
    ∧
    S.Runs (M.simage p) os hw tr ∧ tr.op (M.simage p) i = some o' ∧ o'.ctorIdx = o.ctorIdx) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.output (M.simage p) i k ch q v) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.output (M.simage p) i k ch q v ∧
    (M.simage p).io.blind = true ∧ ¬ S.DeclaredRelease tr (M.simage p) i k ch ∧
    ¬ S.LFlows (tr.outLabel (M.simage p) i k) 0) ∧
  (∀ j, j < (M.AList "" hwZero []).length → j ∉ aBuiltIn → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
    h.faults = false ∧ h.cpuFaults = false ∧ ∃
    es u, ReachesBy (M.step p h) (M.init p) es u ∧ ¬ (M.AList p h es).getD j True) ∧
  (∀ j, j < (M.BList "" hwZero (Execution.ofList [] fun _ => 0)).length → j ∉ bBuiltIn → ∃ p h, ¬ M.accepts p ∧
    WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ ∃ x, M.execsB p h x ∧
      ¬ (M.BList p h x).getD j True) ∧
  (∀ j, j < (sRunList [] (M.simage "") S.shwZero (S.SState.start S.genericOs)).length → ∃ p os hw tr s, ¬ M.accepts p ∧
    WellFormedText p ∧ M.hwOkS p hw ∧
    S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧ S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (M.simage p) hw hw.confined ∧ ¬
      (sRunList tr (M.simage p) hw s).getD j True) ∧
  (∀ j, j < (sImageList (M.simage "") ⟨fun _ _ _ _ _ _ _ => False, fun _ _ => none, fun _ => false,
    fun _ => false, fun _ => 0, ⟨false, false, false, false, false, false, false⟩, fun _ _ _ _ _ => 0,
    fun _ _ _ _ => ⟨false, false, false,
    false, false, false, false⟩, fun _ _ => none,
      fun _ _ => 0, fun _ => ⟨false, false, false, false, false, false, false⟩, fun _ _ regs _ => regs, fun _ _ _ f =>
        f, fun _ _ => false, fun _ _ _ => none, fun _ => false, true, 1, true, fun _ => 0⟩
      ⟨false, false, none, false, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => ⟨false, false, false, false,
        false, false, false⟩, fun _ _ _ => ⟨false, false, false, false, false, false, false⟩, fun _ => 0, fun _ => 0,
        false, false, false, false,
        fun _ _ _ _ => (0, 0, ⟨false, false, false, false, false, false, false⟩), false, false, fun _ => false, 4096,
          false, false, false⟩).length →
    ∃ p os hw, ¬ M.accepts p ∧ WellFormedText p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
      ¬ (sImageList (M.simage p) os hw).getD j True) ∧
  -- The visible-row conjuncts of `GabbroGoal` are not vacuous, and each pins the ground of refusal: the
  -- refused text is well formed and carries every other row `GabbroGoal` forces for it.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 7 ∉ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ q, (M.decl p).random q ≠ []) ∧
    17 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p h, h.freshRandom = false ∧ (∃ q, (M.decl p).random q ≠ []) ∧
    ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0 (M.initDom p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 19 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) ∧
    20 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  -- Row 18: refused with every other forced row present (above); satisfiable with `PlatformOk`.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 18 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ h : Hw, h.PlatformOk ∧ h.imageIntact = true) ∧
  -- The secret, confinement and crypto row conjuncts are not vacuous, each with the refusal ground pinned.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
    ((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) ∧
    12 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) → 5 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p c, ¬ M.accepts p ∧ WellFormedText p ∧ (M.decl p).outside c = true ∧
    (32 * c) ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) ∧
    (∀ c', (M.decl p).outside c' = true → c' ≠ c → 32 * c' ∈ rowsOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
    ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) ∧
    23 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  M.NonVacuousRest

end Gabbro.Core.Goal
