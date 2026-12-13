module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate

/-
  The goal statement: the model is not degenerate (`CodeModel.NonVacuous`), and every accepted program keeps
  every leg over A, B and S (`GabbroGoal`). The model and the legs are in `Goal.Legs` and `Goal.LegsS`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A choice of a transient script that runs an instruction (a redirect runs none). -/
def choiceRuns : TChoice → Bool
  | .redirect _ => false
  | _ => true

/-- A transient run of `n` instructions took its whole script `sc`: every choice that runs an instruction ran
    one, and the script ends with such a choice, so no choice of it was squashed. -/
def TakenWhole (n : Nat) (sc : List TChoice) : Prop :=
  n = (sc.filter choiceRuns).length ∧ 0 < n ∧ sc.getLast?.any choiceRuns = true

/-- The declarations `d` declare probabilistic bounds of the kind `k` only: `0` bounds on ending, `1` ending
    almost surely, `2` bounds on the expected steps, `3` privacy bounds, `4` guessing bounds. -/
def ProbOnly (d : Decl) (k : Nat) : Prop :=
  (k ≠ 0 → d.ends = []) ∧ (k ≠ 1 → ∀ c, d.terminates c = false) ∧ (k ≠ 2 → ∀ c, d.expected c = none) ∧
    (k ≠ 3 → ∀ q, d.privacy q = none) ∧ (k ≠ 4 → ∀ q, d.guess q = none)

/-- The model is not degenerate. Accepted programs exist, their selected rows can hold (on S together with a
    host that keeps the selected contract), and the premise
    bundles of the conditional legs hold for accepted programs at full strength (their hardware fields and
    eventually clauses): a deterministic program on hardware whose registers do not fault; a program that masks
    faults on hardware that faults, over A and on S; an infinite fair run of A with a context that has started
    and not ended, eventually free of faults, register faults and crashes; an infinite run of A fair with a
    bound and a started context of a domain with a declared share, eventually free of crashes, faults and
    register faults; fair chains of executions in B, strongly and with a bound, with a context of the program that has
    started (whether or not it has acted) and has not ended, of a domain with a share in the bounded case, eventually
    free of faults, glitches and crashes along the chain; fair infinite runs on S, strongly and with a bound, with a
    thread that has not exited (of a domain with a share in the bounded case); a program with sequentially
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
    `S.SysIO.blind`), so the clearances of channels are not vacuous on S. The legs listed here that a program can break are each broken by some refused program: each
    guarantee of A (`AList`) and of B (`BList`) but those that hold by the construction of the machines
    (`aBuiltIn`, `bBuiltIn`; `execsA` to `execsB` and portability hold by the construction of the machines
    and are named with them below), each guarantee of a run on S (`sRunList`, on a run along which the operating
    system maps fresh memory) and of the code on S (`sImageList`); noninterference over A and over B;
    refinement of the ideal run over A and over B, on hardware that faults and on hardware that does not;
    noninterference in probability over A and over B, whose premises two adversaries of an accepted program
    meet that choose differently on a history both reach; well-formed declarations and a host contract of the catalogue; progress on a fair run of A and in B and continuing on A; sequential
    consistency; determinism over A and over B; the probabilistic guarantees, shares, effects, flows and current answers and masked
    faults over A and B (portability holds by the construction of A and B: a run of code that reads no clock
    depends on no field of the hardware that the premise leaves free, so no program breaks it); site reaching over A and over B; the entry, boundedness and closedness legs, the device tail and the text leg, each broken by a refused well-formed text (the text leg by a text that does not strip); durable mappability on S, broken by a refused well-formed text that declares an empty durable region; the definitional conjuncts (the unconditional elaboration and site-map pinning, the unconditional `Splits` of the rules and the image length bound, which depends on the rules' templates rather than on a text alone) carry no program refuter, and pinning the rules' templates to reference rules is M0.2; every refuter here is over a well-formed text except the `DeclsWellFormed` refuter and the text-leg refuter; the `WaitsOn`/`StuckOn`
    extension conjuncts are sub-conjuncts of the system legs and are refuted with them; an accepted program with a secret above a level that sends at that level
    with its time, over A and over B, so noninterference speaks of programs that hold secrets; the systems of linked programs, among them one whose links respect labels and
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
    speaks of a program whose output depends on the private answer); and a guessing bound below one, of a random question, with a valid blind
    adversary under which its answer arrives within the bound on answers and the view differs where only
    the answer does (every other answer the same; so the bound speaks of a program that reveals something of
    the answer); and so on S, with noninterference
    in probability of two valid adversaries that pick alike where the observer sees alike and differ on a
    history both reach. Each kind of probabilistic bound is
    broken by a refused program that declares bounds of that kind only, over A and over B. Every kind of
    reference step is taken, and every kind of event of a code run of A occurs, in some run of an accepted
    program on A, and every kind of event occurs in some execution of an accepted program in B, a fault of a
    register (row 7 holds for every program) and a clock reading (no host has a clock call: no image on S) aside; every kind of
    transient choice occurs in a transient run that takes its whole script, over A and in B; on S a fault of a register,
    a fault of a division and a trap aside: S assumes reliable registers, and a division of an accepted program
    never faults (S could not realise it on A). -/
def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false) ∧
  (∃ p h ℓ tr, M.accepts p ∧ M.rowsHold p h ∧ Trace (M.step p h) (M.init p) tr ∧
    ¬ (M.readOf p tr).SecretsZero (M.decl p).outside ℓ ∧ ∃ c ch q v t,
      (Obs.sent c ch q v, t) ∈ (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).level h.isolated ℓ) ∧
  (∃ p h ℓ x, M.accepts p ∧ M.rowsHold p h ∧ M.execsB p h x ∧ ¬ x.SecretsZero (M.decl p).outside ℓ ∧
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
    (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧ label m ≠ some (.env .crash)) ∧
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    FairRun (M.code p) (M.decl p) h state label ∧ (state n).ref.started c = true ∧ (M.decl p).outside c = false ∧ deviceCtx p c = false ∧
    (state n).ref.ended c = false) ∧
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    x.NoOutsideWrites (M.decl p).outside) ∧
  (∃ p h x, M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧ M.execsB p h x ∧
    h.mca = true ∧ ¬ x.NoOutsideWrites (M.decl p).outside) ∧
  (∃ p h h', M.accepts p ∧ M.rowsHold p h ∧ M.rowsHold p h' ∧ h ≠ h' ∧ h.confined = h'.confined ∧ h.hash = h'.hash ∧ h.mac = h'.mac ∧ h.keyOf = h'.keyOf ∧
    h.faults = h'.faults ∧ h.cpuFaults = h'.cpuFaults ∧ h.crashes = h'.crashes ∧ h.pageWords = h'.pageWords ∧
    (h'.mca = true → h.mca = true) ∧ Code.ClockFree (M.code p)) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (state : Nat → Nat → CSys) (label : Nat → Nat → Option CEv),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧ state 0 = (fun k => M.init (ps.getD k "")) ∧
    (∀ t, SysStep (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w (state t) (label t)
      (state (t + 1))) ∧
    (∀ k, k < ps.length → FairRun (M.code (ps.getD k "")) (M.decl (ps.getD k "")) (hs k) (fun t => state t k)
      (fun t => label t k)) ∧ (∀ t, ¬ Broken w ps.length label t) ∧ LinksFlow (fun k => M.decl (ps.getD k "")) w ∧
    ∃ t k, (deliver (w.out k) (label t k)).isSome) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Execution) (dlv : Nat → Nat → Option Nat),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧ DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    SysExecB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel) ps.length w xs dlv ∧ SysIntactB w ps.length xs dlv ∧
    LinksFlow (fun k => M.decl (ps.getD k "")) w ∧ ∃ k i j, dlv k i = some j) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink) (trs : Nat → S.STrace)
    (dlv : Nat → Nat → Option Nat), w ≠ [] ∧
    (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysRun (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlv ∧
    ∃ l ∈ w, ∃ e ∈ l.ends, ∃ i j v, dlv e.1 i = some j ∧ S.SendsOn (M.simage (ps.getD e.1 "")) (trs e.1) i e.2.1 v ∧
    ∃ kk tt th, S.AtEndS (fun k => M.simage (ps.getD k "")) oss hws trs kk tt th ∧ th.done = false ∧
      ∀ k, k < ps.length → ∀ (i : Nat) (s : S.SState), (trs k)[i]? ≠ some (s, S.SEv.crash)) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Nat → Execution) (dlvs : Nat → Nat → Nat → Option Nat),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    SysChainB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel) ps.length w xs dlvs ∧
    FairSysChainB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => (M.decl (ps.getD k "")).qlabel) ps.length w xs dlvs ∧
    (∀ t k i, k < ps.length → (xs t k).event i ≠ some .crash) ∧
    (∀ t k i, (sendWire w (xs t) k i).isSome → ∃ t', (dlvs t' k i).isSome)) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink) (trs : Nat → Nat → S.STrace)
    (dlvs : Nat → Nat → Nat → Option Nat), w ≠ [] ∧
    (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysChainS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
    S.FairSysS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
    (∀ t k (i : Nat) (s : S.SState), k < ps.length → (trs t k)[i]? ≠ some (s, S.SEv.crash)) ∧
    (∀ t, ∀ l ∈ w, ∀ e ∈ l.ends, ∀ i v, S.SendsOn (M.simage (ps.getD e.1 "")) (trs t e.1) i e.2.1 v →
      ∃ t', (dlvs t' e.1 i).isSome)) ∧
  M.WaitsGroupWitnessA ∧ M.WaitsGroupWitnessB ∧ M.WaitsGroupWitnessS ∧
  (∃ p h k state label i c n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.crashes = false ∧ h.cpuFaults = false ∧ IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
    0 < k ∧ BoundedFairRun (M.code p) (M.decl p) h k state label ∧ (∃ N', ∀ m, N' ≤ m → label m ≠ some (.env .crash)) ∧
    (∀ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ ∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧ (state i).ref.started c = true ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (state i).ref.ended c = false ∧ (M.decl p).share ((state i).ref.dom c) = some n ∧ 0 < n) ∧
  (∃ p h xs n c, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧ h.crashes = false ∧ ChainB (M.execsB p h) xs ∧
    FairChainB (M.execsB p h) xs ∧ (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧ (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧ chainEvent xs m ≠ some .crash) ∧
    (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (xs n).StartedThisStart c ∧ (xs n).NotEnded c) ∧
  (∃ p h b xs k c d n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.crashes = false ∧ h.cpuFaults = false ∧ ChainB (M.execsB p h) xs ∧
    0 < b ∧ BoundedFairChainB (M.execsB p h) (fun d => ((M.decl p).outside d || deviceCtx p d) && !(deviceCtx p d)) b xs ∧ (∃ N', ∀ m, N' ≤ m → chainEvent xs m ≠ some .crash) ∧
    (∀ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧ ∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧ (M.decl p).outside c = false ∧ deviceCtx p c = false ∧ (M.decl p).share d = some n ∧ 0 < n ∧
    (xs k).StartedThisStart c ∧ (xs k).LastDomain c d ∧ (xs k).NotEnded c) ∧
  (∃ p os hw st lb n k t, M.accepts p ∧ M.hwOkS p hw ∧ hw.faults = false ∧ hw.cpuFaults = false ∧ S.OsOk (M.scontract p) os ∧
    S.InfRun (M.simage p) os hw st lb ∧ S.Fair (M.simage p) os hw st lb ∧ (st n).threads k = some t ∧
    t.done = false) ∧
  (∃ p os hw b st lb n k t d sh, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.InfRun (M.simage p) os hw st lb ∧ S.BoundedFair (M.simage p) os hw b st lb ∧ (st n).threads k = some t ∧
    t.done = false ∧ (M.simage p).decl.share d = some sh ∧ S.DomainAt (S.prefixOf st lb (n + 1)) (M.simage p) k n d) ∧
  (∀ e : S.SEv, (∀ k r v, e ≠ .glitch k r v) → (∀ k, e ≠ .trap k) → ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st : S.SState) (e' : S.SEv), M.accepts p ∧
    M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, e') ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ ch : S.SpecStep, (∀ q v, ch ≠ .divFault q v) → ∃ p os hw, ∃ tr : S.STrace, ∃ (i k : Nat) (st : S.SState) (t : S.Thread) (ch' : S.SpecStep)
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
  (∀ o : S.SOpV, ∃ p os hw, ∃ tr : S.STrace, ∃ i, ∃ o' : S.SOpV, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.op (M.simage p) i = some o' ∧ o'.ctorIdx = o.ctorIdx) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.output (M.simage p) i k ch q v) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.Runs (M.simage p) os hw tr ∧ tr.output (M.simage p) i k ch q v ∧
    (M.simage p).io.blind = true ∧ ¬ S.DeclaredRelease tr (M.simage p) i k ch ∧
    ¬ S.LFlows (tr.outLabel (M.simage p) i k) 0) ∧
  (∀ j, j < (M.AList "" hwZero []).length → j ∉ aBuiltIn → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧ ¬ (M.AList p h es).getD j True) ∧
  (∀ j, j < (M.BList "" hwZero (Execution.ofList [] fun _ => 0)).length → j ∉ bBuiltIn → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD j True) ∧
  (∀ j, j < (sRunList [] (M.simage "") S.shwZero (S.SState.start S.genericOs)).length → ∃ p os hw tr s, ¬ M.accepts p ∧ WellFormedText p ∧ M.hwOkS p hw ∧
    S.OsOk (M.scontract p) os ∧ S.Runs (M.simage p) os hw tr ∧ S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧ ¬ (sRunList tr (M.simage p) hw s).getD j True) ∧
  (∀ j, j < (sImageList (M.simage "") ⟨fun _ _ _ _ _ _ => False, fun _ _ => none, fun _ => false, fun _ => false, fun _ => 0, ⟨false, false, false, false, false, false, false⟩, fun _ _ _ _ _ => 0, fun _ _ _ _ => ⟨false, false, false, false, false, false, false⟩, fun _ _ => none,
      fun _ _ => 0, fun _ => ⟨false, false, false, false, false, false, false⟩, fun _ _ regs _ => regs, fun _ _ _ f => f, fun _ _ => false, fun _ _ _ => none, fun _ => false⟩
      ⟨false, false, none, false, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ _ => ⟨false, false, false, false, false, false, false⟩, fun _ _ _ => ⟨false, false, false, false, false, false, false⟩, fun _ => 0, fun _ => 0, false, false, false, false,
        fun _ _ _ _ => (0, 0, ⟨false, false, false, false, false, false, false⟩), false, false, fun _ => false, 4096, false⟩).length →
    ∃ p os hw, ¬ M.accepts p ∧ WellFormedText p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
      ¬ (sImageList (M.simage p) os hw).getD j True) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ M.SRealises p) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ∃ ℓ, ¬ M.SecureA p h ℓ) ∧
  (∃ p h ℓ, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ)) ∧
  (∃ p h ℓ, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ ProbNoninterferentB (M.execsB p h) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ)) ∧
  (∃ p h ℓ, ∃ A A' : Adversary, M.accepts p ∧ M.rowsHold p h ∧
    (∃ hs, Reached (M.decl p) (M.init p) A hs ∧ Reached (M.decl p) (M.init p) A' hs ∧ A hs ≠ A' hs) ∧
    A.Valid (M.code p) (M.decl p) h (M.init p) ∧ A'.Valid (M.code p) (M.decl p) h (M.init p) ∧
    A.BlindAt (M.decl p) (M.init p) ℓ (M.lowObs p h ℓ) ∧ A'.BlindAt (M.decl p) (M.init p) ℓ (M.lowObs p h ℓ) ∧
    A.SameLow (M.decl p) (M.init p) ℓ (M.lowObs p h ℓ) A') ∧
  (∃ p h ℓ, ∃ A A' : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧
    (∃ hs, ReachedB (M.decl p) (M.initDom p) A hs ∧ ReachedB (M.decl p) (M.initDom p) A' hs ∧ A hs ≠ A' hs) ∧
    A.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧ A'.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧
    A.BlindAt (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ) ∧ A'.BlindAt (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ) ∧
    A.SameLow (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ) A') ∧
  (∃ p, ¬ M.accepts p ∧ ¬ DeclsWellFormed p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (S.osCatalogue (osOfText p)).isNone) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ∃ ℓ, ¬ M.Secure p h ℓ (M.execsB p h)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = true ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = true ∧
    ¬ IdealRun.RefinesIdeal (implB (fun x => ∃ w, M.execsB p { h with isolated := fun _ => false, wall := w } x)
      (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (implB (fun x => ∃ w, M.execsB p { h with isolated := fun _ => false, wall := w } x)
      (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ∃ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧ FairRun (M.code p) (M.decl p) h state label ∧
    ¬ M.Progresses p state label) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ M.Continues p h) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ ProgressesB (M.execsB p h) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧
    ∃ x, M.execsB p h x ∧ x.NoOutsideWrites (M.decl p).outside ∧ ∀ y, M.execsA p h y → ¬ SameThreads Ev.untimed x y) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsA p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ k, k < 5 → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) k ∧
    ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p) 0) ∧
  (∀ k, k < 5 → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) k ∧
    ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated 0 (M.initDom p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ SharesKeptB (M.execsB p h) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside
      (sitesOf p) (M.siteOf p) (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ AnswersCurrent (M.step p h) (M.code p) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ¬ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked (M.execsA p h) (M.decl p).outside k pt) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked (M.execsB p h) (M.decl p).outside k pt) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈ ps, WellFormedText p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    ¬ SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
    ¬ SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
        (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈ ps, WellFormedText p) ∧ w ≠ [] ∧
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧ S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    ¬ S.SystemKept (fun k => M.simage (ps.getD k "")) oss hws ps.length w) ∧
  (∃ p s, ¬ M.accepts p ∧ WellFormedText p ∧ s < (sitesOf p).length ∧ (∃ h, M.rowsHold p h) ∧ ∀ h, M.rowsHold p h →
    ¬ SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
    ¬ SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p)
      (deviceCtx p) s) ∧
  (∃ p h s, M.accepts p ∧ M.rowsHold p h ∧ s < (sitesOf p).length ∧
    SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
    SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p) (deviceCtx p) s) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ M.EntryBound p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ Code.Bounded (M.code p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ Code.Closed (M.elaborate p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) → t < deviceBaseOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r t) → t < deviceBaseOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i → (∃ t, i = .jump t) ∨ i = .stop)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ durableMappableS p) ∧
  (∃ p, ¬ M.accepts p ∧ (stripText? 0 p.toList) = none) ∧
  (∀ p, M.accepts p → ∃ h, M.rowsHold p h) ∧
  (∀ p, M.accepts p → ∃ hw os, M.hwOkS p hw ∧ S.OsOk (M.scontract p) os) ∧
  (∃ p h es u, M.accepts p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    AnswersAsked (emitted CEv.emit es) ∧ (∃ (i : Nat) (c : Ctx) (m : Msg), (emitted CEv.emit es)[i]? = some (Step.recv c m)) ∧
    (∀ c d cap a, (M.decl p).outside c = true → Step.grant c d cap a ∉ emitted CEv.emit es) ∧
    (∀ c d cap, (M.decl p).outside c = true → Step.share c d cap ∉ emitted CEv.emit es)) ∧
  (∃ p h c n pr r, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (c, n, pr, r) ∈ (M.decl p).ends ∧ 0 < pr ∧
    (pr : ℚ) < (r : ℚ) ∧ A.Valid (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAsk (M.decl p) (M.init p) ∧
    (∃ hs, Reached (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs)) ∧
    ∃ k, 0 < probOf (M.decl p) (M.init p) A (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh)) k ∧
      probOf (M.decl p) (M.init p) A (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh)) k < 1) ∧
  (∃ p h c, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).terminates c = true ∧
    A.Valid (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAsk (M.decl p) (M.init p) ∧
    ∃ hs, Reached (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probOf (M.decl p) (M.init p) A
      (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh)) k ≤ ε)) ∧
  (∃ p h c b, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).expected c = some b ∧
    A.Valid (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAsk (M.decl p) (M.init p) ∧
    ∃ hs, Reached (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
    ∃ k, 0 < expOf (M.decl p) (M.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ∧
      expOf (M.decl p) (M.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ≤ b) ∧
  (∃ p h q pr r ℓ, ∃ A A' : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).privacy q = some (pr, r) ∧
    (M.decl p).random q = [] ∧
    A.Valid (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAsk (M.decl p) (M.init p) ∧ A.Blind (M.code p) (M.decl p) h (M.init p) ℓ ∧
    A'.Valid (M.code p) (M.decl p) h (M.init p) ∧ A'.OncePerAsk (M.decl p) (M.init p) ∧ A'.Blind (M.code p) (M.decl p) h (M.init p) ℓ ∧ Neighbour (M.init p) q A A' ∧
    (∃ hs, Reached (M.decl p) (M.init p) A hs ∧ Reached (M.decl p) (M.init p) A' hs ∧ A hs ≠ A' hs ∧ beforeHw hs = hs) ∧
    ∃ k, ∃ T : List (Ctx × Nat × Nat × Nat) × List Nat → Prop, probOf (M.decl p) (M.init p) A (fun hs => T (sendsOf hs, sendTimes h hs)) k ≠
      probOf (M.decl p) (M.init p) A' (fun hs => T (sendsOf hs, sendTimes h hs)) k) ∧
  (∃ p h q pr r b ℓ, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).guess q = some (pr, r, b) ∧
    (M.decl p).random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    A.Valid (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAsk (M.decl p) (M.init p) ∧ A.Blind (M.code p) (M.decl p) h (M.init p) ℓ ∧
    (∃ hs, Reached (M.decl p) (M.init p) A hs ∧ (firstAnswer q (beforeHw hs)).isSome ∧ answersAll (beforeHw hs) ≤ b) ∧
    ∃ hs hs' a a', Reached (M.decl p) (M.init p) A hs ∧ Reached (M.decl p) (M.init p) A hs' ∧
      hs.length = hs'.length ∧ firstAnswer q (beforeHw hs) = some a ∧ firstAnswer q (beforeHw hs') = some a' ∧
      a ≠ a' ∧ answersBut q (beforeHw hs) = answersBut q (beforeHw hs') ∧ advView (M.decl p) h (beforeHw hs) ≠ advView (M.decl p) h (beforeHw hs')) ∧
  (∃ p h c n pr r, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (c, n, pr, r) ∈ (M.decl p).ends ∧ 0 < pr ∧
    (pr : ℚ) < (r : ℚ) ∧ A.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧
    A.OncePerAsk (M.decl p) (M.initDom p) ∧
    (∃ hs, ReachedB (M.decl p) (M.initDom p) A hs ∧ 0 < (lastExec (M.initDom p) (beforeHwB hs)).actsOf c) ∧
    ∃ k, 0 < probB (M.decl p) (M.initDom p) A (fun hh => StepsWithoutEndB (M.execsB p h) (M.decl p).outside (M.initDom p) c n (beforeHwB hh)) k ∧
      probB (M.decl p) (M.initDom p) A (fun hh => StepsWithoutEndB (M.execsB p h) (M.decl p).outside (M.initDom p) c n (beforeHwB hh)) k < 1) ∧
  (∃ p h c, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).terminates c = true ∧
    A.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAsk (M.decl p) (M.initDom p) ∧
    ∃ hs, ReachedB (M.decl p) (M.initDom p) A hs ∧ 0 < (lastExec (M.initDom p) (beforeHwB hs)).actsOf c ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probB (M.decl p) (M.initDom p) A
      (fun hh => StepsWithoutEndB (M.execsB p h) (M.decl p).outside (M.initDom p) c n (beforeHwB hh)) k ≤ ε)) ∧
  (∃ p h c b, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).expected c = some b ∧
    A.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAsk (M.decl p) (M.initDom p) ∧
    ∃ hs, ReachedB (M.decl p) (M.initDom p) A hs ∧ 0 < (lastExec (M.initDom p) (beforeHwB hs)).actsOf c ∧
    ∃ k, 0 < expB (M.decl p) (M.initDom p) A (fun h => ((lastExec (M.initDom p) (beforeHwB h)).actsOf c : ℚ)) k ∧
      expB (M.decl p) (M.initDom p) A (fun h => ((lastExec (M.initDom p) (beforeHwB h)).actsOf c : ℚ)) k ≤ b) ∧
  (∃ p h q pr r ℓ, ∃ A A' : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).privacy q = some (pr, r) ∧
    (M.decl p).random q = [] ∧
    A.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAsk (M.decl p) (M.initDom p) ∧ A.Blind (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p) ∧
    A'.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧ A'.OncePerAsk (M.decl p) (M.initDom p) ∧ A'.Blind (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p) ∧
    NeighbourB (M.initDom p) q A A' ∧
    (∃ hs, ReachedB (M.decl p) (M.initDom p) A hs ∧ ReachedB (M.decl p) (M.initDom p) A' hs ∧ A hs ≠ A' hs ∧ beforeHwB hs = hs) ∧
    ∃ k, ∃ T : List (Ctx × Nat × Nat × Nat) × List Nat → Prop,
      probB (M.decl p) (M.initDom p) A (fun hs => T ((lastExec (M.initDom p) hs).sends, (lastExec (M.initDom p) hs).sendTimes h.wall h.isolated)) k ≠
        probB (M.decl p) (M.initDom p) A' (fun hs => T ((lastExec (M.initDom p) hs).sends, (lastExec (M.initDom p) hs).sendTimes h.wall h.isolated)) k) ∧
  (∃ p h q pr r b ℓ, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).guess q = some (pr, r, b) ∧
    (M.decl p).random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    A.Valid (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAsk (M.decl p) (M.initDom p) ∧ A.Blind (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p) ∧
    (∃ hs, ReachedB (M.decl p) (M.initDom p) A hs ∧ ((lastExec (M.initDom p) (beforeHwB hs)).firstAnswer q).isSome ∧ (lastExec (M.initDom p) (beforeHwB hs)).answersAll ≤ b) ∧
    ∃ hs hs' a a', ReachedB (M.decl p) (M.initDom p) A hs ∧ ReachedB (M.decl p) (M.initDom p) A hs' ∧
      hs.length = hs'.length ∧ (lastExec (M.initDom p) (beforeHwB hs)).firstAnswer q = some a ∧
      (lastExec (M.initDom p) (beforeHwB hs')).firstAnswer q = some a' ∧ a ≠ a' ∧
      (lastExec (M.initDom p) (beforeHwB hs)).answersBut q = (lastExec (M.initDom p) (beforeHwB hs')).answersBut q ∧
      (beforeHwB hs).map (viewB (M.decl p) h.outsideTouches h.wall h.isolated) ≠ (beforeHwB hs').map (viewB (M.decl p) h.outsideTouches h.wall h.isolated)) ∧
  (∃ p os hw ℓ, ∃ A A' : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.ValidS (M.simage p) os hw A ∧ S.ValidS (M.simage p) os hw A' ∧ S.BlindS (M.simage p) os hw ℓ A A ∧
    S.BlindS (M.simage p) os hw ℓ A' A' ∧ S.BlindS (M.simage p) os hw ℓ A A' ∧
    ∃ h, S.ReachedS (M.simage p) os hw A h ∧ S.ReachedS (M.simage p) os hw A' h ∧ A h ≠ A' h) ∧
  (∃ p os hw c n pr r, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (c, n, pr, r) ∈ (M.simage p).decl.ends ∧ 0 < pr ∧ (pr : ℚ) < (r : ℚ) ∧ S.ValidS (M.simage p) os hw A ∧
    ∃ m, 0 < S.probS (M.simage p) os hw A (fun h => S.WithoutEndS (M.simage p) os c n (S.beforeHwS h)) m ∧
      S.probS (M.simage p) os hw A (fun h => S.WithoutEndS (M.simage p) os c n (S.beforeHwS h)) m < 1) ∧
  (∃ p os hw c, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.terminates c = true ∧ S.ValidS (M.simage p) os hw A ∧
    ∃ h, S.ReachedS (M.simage p) os hw A h ∧ 0 < S.stepsOfS (M.simage p) os c (S.beforeHwS h) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ m, S.probS (M.simage p) os hw A
      (fun hh => S.WithoutEndS (M.simage p) os c n (S.beforeHwS hh)) m ≤ ε)) ∧
  (∃ p os hw c b, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.expected c = some b ∧ S.ValidS (M.simage p) os hw A ∧
    ∃ h, S.ReachedS (M.simage p) os hw A h ∧ 0 < S.stepsOfS (M.simage p) os c (S.beforeHwS h) ∧
    ∃ m, 0 < S.expS (M.simage p) os hw A (fun hh => (S.stepsOfS (M.simage p) os c (S.beforeHwS hh) : ℚ)) m ∧
      S.expS (M.simage p) os hw A (fun hh => (S.stepsOfS (M.simage p) os c (S.beforeHwS hh) : ℚ)) m ≤ b) ∧
  (∃ p os hw q pr r ℓ, ∃ A A' : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.privacy q = some (pr, r) ∧ (M.simage p).decl.random q = [] ∧
    S.ValidS (M.simage p) os hw A ∧ S.ValidS (M.simage p) os hw A' ∧ S.NeighbourS (M.simage p) q A A' ∧
    S.BlindS (M.simage p) os hw ℓ A A ∧ S.BlindS (M.simage p) os hw ℓ A' A' ∧ S.PayloadBlindS (M.simage p) os hw ℓ A ∧
    S.PayloadBlindS (M.simage p) os hw ℓ A' ∧
    (∃ h, S.ReachedS (M.simage p) os hw A h ∧ S.ReachedS (M.simage p) os hw A' h ∧ A h ≠ A' h ∧ S.beforeHwS h = h) ∧
    ∃ m, ∃ T : List S.SObs → Prop,
      S.probS (M.simage p) os hw A (fun h => T (S.observe (M.simage p) hw ℓ (S.traceOf os (S.beforeHwS h)))) m ≠
        S.probS (M.simage p) os hw A' (fun h => T (S.observe (M.simage p) hw ℓ (S.traceOf os (S.beforeHwS h)))) m) ∧
  (∃ p os hw q pr r b, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.guess q = some (pr, r, b) ∧ (M.simage p).decl.random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    S.ValidS (M.simage p) os hw A ∧ S.BlindS (M.simage p) os hw 0 A A ∧ S.PayloadBlindS (M.simage p) os hw 0 A ∧
    (∃ h, S.ReachedS (M.simage p) os hw A h ∧ (S.firstAnswerS (M.simage p) q (S.beforeHwS h)).isSome ∧ S.answersAllS (M.simage p) (S.beforeHwS h) ≤ b) ∧
    ∃ h h' a a', S.ReachedS (M.simage p) os hw A h ∧ S.ReachedS (M.simage p) os hw A h' ∧ h.length = h'.length ∧
      S.firstAnswerS (M.simage p) q (S.beforeHwS h) = some a ∧ S.firstAnswerS (M.simage p) q (S.beforeHwS h') = some a' ∧
      a ≠ a' ∧ S.answersButS (M.simage p) os q (S.beforeHwS h) = S.answersButS (M.simage p) os q (S.beforeHwS h') ∧
      S.observe (M.simage p) hw 0 (S.traceOf os (S.beforeHwS h)) ≠ S.observe (M.simage p) hw 0 (S.traceOf os (S.beforeHwS h'))) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ IdealRun.RunWithUnit (impl M p h) (M.init p)) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ IdealRun.RunWithUnit (implB (fun x => ∃ w, M.execsB p { h with isolated := fun _ => false, wall := w } x) (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ s, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ hw.sampling = true ∧
    S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (M.simage p) hw hw.confined ∧ (∀ c, IdealRun.Done (S.implS (M.simage p) os hw) c s) ∧
    (∃ pre post j a₁ a₂ r v, ∃ s₁ s₂ s₃ : S.SState,
      tr = pre ++ (s₁, .exec j a₁) :: (s₂, .sampled (.reg j r) v) :: (s₃, .exec j a₂) :: post ∧
      (S.implS (M.simage p) os hw).visible (some (.exec j a₁, S.touchedWords (M.simage p) os s₁ (.exec j a₁))) = false ∧
      ¬ IdealRun.Done (S.implS (M.simage p) os hw) j s₂) ∧
    ((tr.map fun q => some (q.2, S.touchedWords (M.simage p) os q.1 q.2)).filter
      (S.implS (M.simage p) os hw).shown).length ≥ 2) ∧
  (∀ e : CEv, (∀ c pc r v cap, e ≠ .glitch c pc r v cap) → ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t e', Reaches (M.step p h) (M.init p) s ∧ M.step p h s (some e') t ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ r : Step, (∀ c pc g v cap, r ≠ .glitch c pc g v cap) → (∀ c v, r ≠ .clockRead c v) → ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧ M.step p h s e t ∧ r' ∈ CEv.emit e ∧ r'.ctorIdx = r.ctorIdx) ∧
  (∀ e : Ev, (∀ c pc r v h, e ≠ .glitch c pc r v h) → (∀ c v, e ≠ .clockRead c v) → ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ x i e', M.execsB p h x ∧ x.event i = some e' ∧
    e'.ctorIdx = e.ctorIdx) ∧
  (∀ ch : TChoice, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
    Reaches (M.step p h) (M.init p) s ∧ M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
    ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc) ∧
  ∀ ch : TChoice, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ x i c pc n cell w ch' sc ds, M.execsB p h x ∧
    x.event i = some (.spec c pc n cell w sc ds) ∧ ch' ∈ sc ∧ ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc

/-- The goal over the trusted base for the model `M`, under the one catalogue of rows (and the program's own code
    ends below its declared device base, so no device program replaces any of it). -/
def GabbroGoal (M : CodeModel) : Prop :=
  M.NonVacuous ∧
  (∀ p, M.accepts p → DeclsWellFormed p) ∧
  (∀ p, M.accepts p → WellFormedText p) ∧
  (∀ p, M.accepts p → (stripText? 0 p.toList).isSome) ∧
  -- The unconditional site-map pinning below, with the range property of `siteOfAddr`, bounds every named site.
  (∀ p, M.elaborate p = Gabbro.Core.Ref.elaborateText p) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    M.AGuarantees p h es) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → ∀ x, M.execsB p h x → M.BGuarantees p h x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsA p h x → M.execsB p h x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → ∀ ℓ, M.SecureA p h ℓ ∧ M.Secure p h ℓ (M.execsB p h) ∧
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) ∧
    ProbNoninterferentB (M.execsB p h) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → IdealRun.RefinesIdeal (impl M p h) (M.init p) ∧
    IdealRun.RefinesIdeal (implB (fun x => ∃ w, M.execsB p { h with isolated := fun _ => false, wall := w } x)
      (M.decl p).outside (durableOfText p)) [] ∧
    (∀ os hw, M.hwOkS p hw → S.OsOk (M.scontract p) os → (S.implS (M.simage p) os hw).Lawful)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → M.Continues p h) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ProgressesB (M.execsB p h) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → (x.NoOutsideWrites (M.decl p).outside ∨ h.mca = true) →
      ∃ y, M.execsA p h y ∧ SameThreads Ev.untimed x y) ∧
  (∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → h.confined = h'.confined → h.hash = h'.hash → h.mac = h'.mac → h.keyOf = h'.keyOf →
    h.faults = h'.faults → h.cpuFaults = h'.cpuFaults → h.crashes = h'.crashes → h.pageWords = h'.pageWords → Code.ClockFree (M.code p) →
    (∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y) ∧
    ((h'.mca = true → h.mca = true) → ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → (M.decl p).deterministic = true → h.cpuFaults = false →
    DeterministicRuns (M.execsA p h) (M.decl p).outside ∧ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p) (M.decl p) h (M.init p) ℓ ∧ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p) ∧
      SharesKeptB (M.execsB p h) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share) ∧
  (∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w →
    SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
    SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
      (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (deviceCtx p) ∧
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p)
      (M.siteOf p) (deviceCtx p) ∧
    FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.init p) ∧ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level ∧
    AnswersCurrent (M.step p h) (M.code p) (M.init p) ∧ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside) ∧
  (∀ p, M.accepts p → ∀ s, s < (sitesOf p).length → ∃ h, M.rowsHold p h ∧
    SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
    SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p)
      (deviceCtx p) s) ∧
  (∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    FaultsMasked (M.execsA p h) (M.decl p).outside k pt ∧ FaultsMasked (M.execsB p h) (M.decl p).outside k pt) ∧
  (∀ p, M.srules.Splits p) ∧
  S.SGoal M.srules M.sdeclOf M.scontract (fun p => M.accepts p = true) M.hwOkS ∧
  ∀ p, M.accepts p → (S.osCatalogue (osOfText p)).isSome ∧ durableMappableS p ∧ (M.srules.code p).length ≤ 2 ^ 32 ∧ M.SRealises p ∧ M.EntryBound p ∧ Code.Bounded (M.code p) ∧
    Code.Closed (M.elaborate p) ∧
    (∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none) ∧
    (∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) → t < deviceBaseOfText p) ∧
    (∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r t) → t < deviceBaseOfText p) ∧
    (∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i →
      (∃ t, i = .jump t) ∨ i = .stop) ∧
  (∀ p pc, M.siteOf p pc = siteOfAddr p pc)

end Gabbro.Core.Goal
