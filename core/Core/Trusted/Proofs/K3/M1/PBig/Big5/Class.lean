module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.RunsA
public import Core.Trusted.Goal.Statement
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Family classification hypotheses for the A guarantees of `p_big` (assignment K3-BA2):
  the escape-free, state-tied step classification `PBigStepClass` (the per-step form of
  the escape-free `pBig_a_class` that K3-BA1 is to deliver, over the extended step form
  `PBigFormX`), the precise harmlessness conditions `PBigEnvOk` for the outside steps of
  context `1` (an access only inside a live cell held by context `1`, an allocation only
  of at most 512 words disjoint from every live cell), and the run-global segment-order
  conditions `PBigRunOk`. Nothing here changes `PBigForm`, `PBigInv` or the classification
  in `Big4/RunsA.lean`; the extra per-step facts of `PBigExtra` are exactly the state facts
  the guarantee legs read at the steps where `PBigForm` alone states none (faithfulness of
  an access, the lock ticket facts, the leak facts at an end, the secret writes at a domain
  switch, the mark at a requirement, the page filling of a cell passed to the outside
  party, and the since-start origin of every handle a program step uses).
-/

/-- The part of outside clearance a grant or a share to an outside party must show. -/
def PBigOutsidePart (h : Hw) (s : State) (d : Ctx) (cap : Cap) : Prop :=
  (Decl.ofText p_big).outside d = true → (∃ cell, s.cells cap.loc = some cell) ∧
    Flows ((s.cells cap.loc).elim 0 Cell.label) ((Decl.ofText p_big).clearance d) ∧
    (∀ cell, s.cells cap.loc = some cell → cell.kind ≠ .key) ∧
    ∀ cell, s.cells cap.loc = some cell → cap.loc % h.pageWords = 0 ∧ cell.size % h.pageWords = 0

/-- The extra state facts at a step that the A guarantees read and `PBigForm` does not state. -/
def PBigExtra (h : Hw) (s : State) (r : Step) : Prop :=
  match r with
  | .alloc _ _ _ _ _ _ _ layout _ shp => ∀ off ty w, layout off = some (ty, w) → 0 < w
  | .free .. => True
  | .access c via ev _ _ => (ev.kind.writes = true → via.write = true) ∧
      (∀ cell, s.cells via.loc = some cell → via.loc + cell.size ≤ 2 ^ 64) ∧ ev.ctx = c ∧
      (∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧ w.loc = ev.loc ∧
        (ev.kind ≠ .write → w.value = s.word ev.loc) ∧ (ev.kind = .read → ev.value = w.value) ∧
        (∀ j w' shp, i < j → s.events[j]? = some w' → w'.kind.writes = true → w'.loc ≠ ev.loc)) ∧
      (ev.rf = none → ev.kind = .read → ev.value = s.word ev.loc)
  | .send .. => True
  | .recv .. => True
  | .grant _ d cap _ _ => PBigOutsidePart h s d cap
  | .quarantine .. => True
  | .endCtx c shp => leakFreeAt s (.endCtx c shp)
  | .spawn .. => True
  | .join .. => True
  | .switchDomain c d shp => SecretsErased (Decl.ofText p_big).outside s (s.dom c) ∧
      (∀ w ∈ s.secretWrites shp, w.1 ≠ s.dom c) ∧ leakFreeAt s (.switchDomain c d shp)
  | .clockRead .. => True
  | .crypto c key .. => Usable s c key
  | .wrap c key dest => Usable s c key ∧
      ∃ cell, s.cells dest = some cell ∧ cell.state = .live ∧ cell.exec = false
  | .lockAcquire c l rk => lockDisciplineAt s (.lockAcquire c l rk)
  | .lockRelease c l => lockDisciplineAt s (.lockRelease c l)
  | .ask c q => s.askedBy.count (c, q) ≤ s.received.countP (fun p => p.1 == c && p.2.qid == q)
  | .ctEq c a b _ => Usable s c a ∧ Usable s c b
  | .protect .. => True
  | .fence .. => True
  | .revoke .. => True
  | .erase .. => True
  | .mark .. => True
  | .require _ p => p ∈ s.marked
  | .persist .. => True
  | .crash => True
  | .clause .. => True
  | .share _ d cap _ => PBigOutsidePart h s d cap
  | .fault .. => True
  | .lockWait c l => lockDisciplineAt s (.lockWait c l)
  | .tick .. => True
  | .touch .. => True
  | .spec .. => True
  | .noise .. => True
  | .writeBack .. => True
  | .glitch .. => True
  | .preempt .. => True
  | .allocFail .. => True
  | .devWrite .. => True
  | .drainDev .. => True
  | .flushDev .. => True

/-- Every handle a step of a program context uses names a cell created in this start. -/
def PBigExtraCap (s : State) (r : Step) : Prop :=
  ∀ cap, r.capUsed = some cap → (Decl.ofText p_big).outside r.ctx = false →
    cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen

/-- The extended classified form of a step at `p_big` under hardware `h`. -/
def PBigFormX (h : Hw) (s : State) (r : Step) : Prop :=
  PBigForm s r ∧ PBigExtra h s r ∧ PBigExtraCap s r

/-- The escape-free step classification at `p_big` under hardware `h`, tied to the state
    before the step: an invariant step keeps the invariant with every emitted step in
    extended classified form at that state. There are no outside steps and no
    grant/share steps of `p_big` to classify separately (the header declares no
    outside party); this is the hypothesis K3-BA1 discharges after the text repair. -/
def PBigStepClass {M : CodeModel} (h : Hw) : Prop :=
  ∀ {s : CSys} {e : Option CEv} {v : CSys}, PBigInv s →
    CStep (M.code p_big) (M.decl p_big) h s e v →
    PBigInv v ∧ ∀ st ∈ CEv.emit e, PBigFormX h s.ref st

/-- The declaration facts of `p_big` the A guarantees read, as hypotheses (the facts
    bundle K3-BA1/the lead instantiates after the text repair: no outside party, no
    protocol, reach, budget or limit, recovery everywhere, no constant duration, the
    one declared release and the two declared domain switches, no durable region). -/
structure PBigDeclFacts (M : CodeModel) : Prop where
  outsideFalse : ∀ c, (M.decl p_big).outside c = false
  protocolNone : ∀ ch, (M.decl p_big).protocol ch = none
  reachNone : ∀ c, (M.decl p_big).reach c = none
  budgetNone : ∀ d, (M.decl p_big).budget d = none
  memLimitNone : ∀ d, (M.decl p_big).memLimit d = none
  holdLimitNone : ∀ l, (M.decl p_big).holdLimit l = none
  recoverAll : ∀ w, (M.decl p_big).recover w = true
  constDurationNone : (M.decl p_big).constDuration = none
  release00 : (M.decl p_big).release 0 0 = true
  switches01 : (M.decl p_big).switches 0 1 = true
  switches10 : (M.decl p_big).switches 1 0 = true
  durableNone : durableOfText p_big = none
  deviceFalse : ∀ c, (M.decl p_big).device c = false
  deviceCtxFalse : ∀ c, deviceCtx p_big c = false

/-- The facts bundle of `p_big` for the A guarantees: the declaration facts, the
    escape-free step classification, and the startedness a grant or share to a
    non-outside context must show (vacuous while no such step is classified). -/
structure PBigFacts (M : CodeModel) (h : Hw) : Prop where
  decl : PBigDeclFacts M
  stepClass : PBigStepClass (M := M) h
  grantStarted : ∀ {s : State} {c dst : Ctx} {cap : Cap} {a : Option Msg} {shp : Label},
    PBigFormX h s (.grant c dst cap a shp) → (M.decl p_big).outside c = false →
    (M.decl p_big).outside dst = false → s.started dst = true ∧ s.ended dst = false
  shareStarted : ∀ {s : State} {c dst : Ctx} {cap : Cap} {shp : Label},
    PBigFormX h s (.share c dst cap shp) → (M.decl p_big).outside c = false →
    (M.decl p_big).outside dst = false → s.started dst = true ∧ s.ended dst = false

/-- The race-relevant interactions of two steps of a run, without the happens-before
    clauses of `StepRace`. -/
def PBigRaceRaw (init : State) (run : Run) (i j : Nat) : Prop :=
  (∃ c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[i]? = some (.access c1 v1 e1 a1 d1) ∧
    run[j]? = some (.access c2 v2 e2 a2 d2) ∧ Conflict e1 e2 ∧
    (e1.order.atomic = false ∨ e2.order.atomic = false)) ∨
  (∃ u e, (run[i]?).bind Step.capUsed = some u ∧ (run[j]?).bind Step.capEnded = some e ∧
    u.loc = e.loc ∧ u.gen = e.gen ∧ i < j) ∨
  (∃ c key dest e, run[i]? = some (.wrap c key dest) ∧ (run[j]?).bind Step.capEnded = some e ∧
    e.loc = dest ∧ i < j) ∨
  (∃ c v ev a d c' e, run[i]? = some (.access c v ev a d) ∧ run[j]? = some (.erase c' e) ∧
    e.loc = v.loc ∧ e.gen = v.gen) ∨
  (∃ ri l c2 v2 e2 a2 d2, run[i]? = some ri ∧ (ri.ReadsMem l ∨ ri.WritesMem l) ∧
    run[j]? = some (.access c2 v2 e2 a2 d2) ∧ e2.loc = l ∧ (e2.kind.writes = true ∨ ri.WritesMem l)) ∨
  (∃ ri rj l, run[i]? = some ri ∧ run[j]? = some rj ∧ ri.WritesMem l ∧ (rj.ReadsMem l ∨ rj.WritesMem l) ∧
    i ≠ j) ∨
  (∃ c a b d e, run[i]? = some (.ctEq c a b d) ∧ (run[j]?).bind Step.capEnded = some e ∧
    ((e.loc = a.loc ∧ e.gen = a.gen) ∨ (e.loc = b.loc ∧ e.gen = b.gen)) ∧ i < j) ∨
  (∃ c key n p al d e, run[i]? = some (.crypto c key (some n) p al d) ∧
    (run[j]?).bind Step.capEnded = some e ∧ e.loc = n ∧ i < j) ∨
  (∃ ri l c' e, run[i]? = some ri ∧ (ri.ReadsMem l ∨ ri.WritesMem l) ∧
    run[j]? = some (.erase c' e) ∧ e.loc ≤ l ∧
    l < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size) ∨
  (∃ c v ev a d c' e, run[i]? = some (.access c v ev a d) ∧ run[j]? = some (.erase c' e) ∧
    e.loc ≤ ev.loc ∧
    ev.loc < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size)

/-- A step of context `1` stands at an index of the run. -/
def PBigCtx1At (run : Run) (i : Nat) : Prop :=
  ∃ r, run[i]? = some r ∧ r.ctx = 1

/-- The run-global segment-order conditions at `p_big` that no per-step form states:
    every race-relevant interaction involving a step of the outside party `1` has a crash
    between the two steps (which orders them by happens-before); after a wrap, a later
    read, comparison or persist of its destination is preceded by a converging step; every
    requirement is preceded by its mark with no crash between; and a second acquisition of
    a lock is preceded by a release or a crash. -/
def PBigRunOk (init : State) (run : Run) : Prop :=
  (∀ (i j : Nat), i ≠ j → (PBigCtx1At run i ∨ PBigCtx1At run j) → PBigRaceRaw init run i j →
    ∃ k, ((i < k ∧ k < j) ∨ (j < k ∧ k < i)) ∧ run[k]? = some Step.crash) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₁ : Ctx) (via₀ : Cap) (ev : Event)
      (authBy₀ : Option Msg) (dur₀ : Nat),
    run[i]? = some (Step.wrap c₀ key₀ dest) → run[j]? = some (Step.access c₁ via₀ ev authBy₀ dur₀) →
    i < j → ev.loc = dest → ev.kind ≠ .write →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ run[k]? = some r ∧
      r.writeConverges (init.after (run.take k)) dest) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₂ : Ctx) (a b : Cap) (dur₁ : Nat),
    run[i]? = some (Step.wrap c₀ key₀ dest) → run[j]? = some (Step.ctEq c₂ a b dur₁) →
    i < j → ((a.loc = dest ∧ b.loc ≠ dest) ∨ (b.loc = dest ∧ a.loc ≠ dest)) →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ run[k]? = some r ∧
      r.writeConverges (init.after (run.take k)) dest) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₂ : Ctx) (via : Cap),
    run[i]? = some (Step.wrap c₀ key₀ dest) → run[j]? = some (Step.persist c₂ via) →
    i < j → via.loc = dest →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ run[k]? = some r ∧
      r.writeConverges (init.after (run.take k)) dest) ∧
  (∀ (i : Nat) (c : Ctx) (p : Nat), run[i]? = some (Step.require c p) →
    ∃ (j : Nat) (c' : Ctx), run[j]? = some (Step.mark c' p) ∧ j < i ∧
    ∀ k : Nat, j < k → k < i → run[k]? ≠ some Step.crash) ∧
  (∀ (i j : Nat) (c c' : Ctx) (l r r' : Nat), i < j → run[i]? = some (Step.lockAcquire c l r) →
    run[j]? = some (Step.lockAcquire c' l r') →
    (∃ t : Nat, i < t ∧ t < j ∧ run[t]? = some (Step.lockRelease c l)) ∨
    ∃ k : Nat, i < k ∧ k < j ∧ run[k]? = some Step.crash)

/-- `AllSteps` on the empty run. -/
theorem pBig_allSteps_nil {s : State} {P : State → Step → Prop} : AllSteps s [] P := by
  intro k st hk
  simp only [List.getElem?_nil] at hk
  cases hk

/-- `AllSteps` on a cons run, from the head step and the tail. -/
theorem pBig_allSteps_cons {s : State} {r : Step} {rs : Run} {P : State → Step → Prop}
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
theorem pBig_allSteps_append {s : State} {l1 l2 : Run} {P : State → Step → Prop}
    (h1 : AllSteps s l1 P) (h2 : AllSteps (s.after l1) l2 P) :
    AllSteps s (l1 ++ l2) P := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append]
    exact h2
  | cons r rs ih =>
    simp only [List.cons_append]
    refine pBig_allSteps_cons ?_ (ih ?_ ?_)
    · exact h1 0 r rfl
    · intro k st hk
      exact h1 (k + 1) st hk
    · exact h2

/-- The reference state after a step of machine A is the state after its emitted steps. -/
theorem pBig_ref_after_emit {code : Code} {decl : Decl} {h : Hw} {u : CSys} {e : Option CEv}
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

/-- The start state of machine A at `p_big` is the reference start state. -/
theorem pBig_init_ref {M : CodeModel} : (M.init p_big).ref = M.start p_big := by
  simp only [CodeModel.init, CodeModel.start, codeInit]

/-- A tick of context `0` is in extended classified form at every state. -/
theorem pBigFormX_tick {h : Hw} {s : State} {d : Nat} {rd : Bool} :
    PBigFormX h s (.tick 0 d rd) := by
  refine ⟨Or.inl ⟨0, d, rd, rfl, rfl⟩, True.intro, ?_⟩
  intro cap hcap
  cases hcap

/-- A touch of context `0` is in extended classified form at every state. -/
theorem pBigFormX_touch {h : Hw} {s : State} {cell w : Nat} :
    PBigFormX h s (.touch 0 cell w) := by
  refine ⟨Or.inr (Or.inl ⟨0, cell, w, rfl, rfl⟩), True.intro, ?_⟩
  intro cap hcap
  cases hcap

/-- Taking `n` of an append of length at least `n` is taking `n` of the first list. -/
theorem pBig_take_append_of_le {α : Type} {l1 l2 : List α} {n : Nat}
    (hn : n ≤ l1.length) : (l1 ++ l2).take n = l1.take n := by
  induction l1 generalizing n with
  | nil =>
    simp only [List.length_nil] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons]
      rw [ih (by simp only [List.length_cons] at hn ⊢; omega)]

/-- Taking a whole list and then `k` more of an append. -/
theorem pBig_take_append_length_add {α : Type} (L T : List α) (k : Nat) :
    (L ++ T).take (L.length + k) = L ++ T.take k := by
  induction L generalizing k with
  | nil => simp only [List.length_nil, Nat.zero_add, List.nil_append]
  | cons a L ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show L.length + 1 + k = (L.length + k) + 1 by omega, List.take_succ_cons, ih]

/-- The state after an append is the state after the two parts in order. -/
theorem pBig_after_append {s : State} {l1 l2 : Run} :
    s.after (l1 ++ l2) = (s.after l1).after l2 := by
  simp only [State.after, List.foldl_append]



/-- The residual per-step facts of `PBigStepClass` that the step classification
    `cstep_pBig_class` and the invariant do not supply: for every step from an
    invariant state, every emitted step is in `PBigExtra` form and satisfies
    `PBigExtraCap` at the state before the step. The components of `PBigExtra`
    that no per-step form or invariant fact discharges are: the layout tail of
    an allocation (slots at or beyond the size), an access write right, its
    context field and both reads-from clauses (the cell bound is discharged by
    `pBigInv_cell_bound`), leak freedom at an end, secret erasure at a domain
    switch (the invariant records no secret writes), the wrap key usability and
    destination liveness, lock discipline (all three lock steps), the ask count
    (needs the ask program counter), comparison usability, the requirement mark
    (needs the requirement program counter), usability of a nonce-less crypto
    step (the with-nonce case is `pBigExtra_crypto_usable`, and the grant and
    share cases are vacuous since `PBigForm` has no grant or share case), and
    `PBigExtraCap`'s since-start origin; at a domain switch also leak freedom there. -/
def PBigExtraOk {M : CodeModel} (h : Hw) : Prop :=
  ∀ {s : CSys} {e : Option CEv} {v : CSys}, PBigInv s →
    CStep (M.code p_big) (M.decl p_big) h s e v →
    ∀ st ∈ CEv.emit e, PBigExtra h s.ref st ∧ PBigExtraCap s.ref st

/-- The run-global conditions of `PBigRunOk` beyond the context-`1` race clause:
    the three wrap-convergence conditions (a later read, comparison or persist
    of a wrapped destination is preceded by a converging step; these need the
    wrapped cell's identity across segments, including base reuse), the
    mark-before-requirement order with no crash between, and the
    release-or-crash order between two acquisitions of one lock. -/
def PBigRunOkResid (init : State) (run : Run) : Prop :=
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₁ : Ctx) (via₀ : Cap) (ev : Event)
      (authBy₀ : Option Msg) (dur₀ : Nat),
    run[i]? = some (Step.wrap c₀ key₀ dest) → run[j]? = some (Step.access c₁ via₀ ev authBy₀ dur₀) →
    i < j → ev.loc = dest → ev.kind ≠ .write →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ run[k]? = some r ∧
      r.writeConverges (init.after (run.take k)) dest) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₂ : Ctx) (a b : Cap) (dur₁ : Nat),
    run[i]? = some (Step.wrap c₀ key₀ dest) → run[j]? = some (Step.ctEq c₂ a b dur₁) →
    i < j → ((a.loc = dest ∧ b.loc ≠ dest) ∨ (b.loc = dest ∧ a.loc ≠ dest)) →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ run[k]? = some r ∧
      r.writeConverges (init.after (run.take k)) dest) ∧
  (∀ (i j : Nat) (c₀ : Ctx) (key₀ : Cap) (dest : Loc) (c₂ : Ctx) (via : Cap),
    run[i]? = some (Step.wrap c₀ key₀ dest) → run[j]? = some (Step.persist c₂ via) →
    i < j → via.loc = dest →
    ∃ (k : Nat) (r : Step), i < k ∧ k < j ∧ run[k]? = some r ∧
      r.writeConverges (init.after (run.take k)) dest) ∧
  (∀ (i : Nat) (c : Ctx) (p : Nat), run[i]? = some (Step.require c p) →
    ∃ (j : Nat) (c' : Ctx), run[j]? = some (Step.mark c' p) ∧ j < i ∧
    ∀ k : Nat, j < k → k < i → run[k]? ≠ some Step.crash) ∧
  (∀ (i j : Nat) (c c' : Ctx) (l r r' : Nat), i < j → run[i]? = some (Step.lockAcquire c l r) →
    run[j]? = some (Step.lockAcquire c' l r') →
    (∃ t : Nat, i < t ∧ t < j ∧ run[t]? = some (Step.lockRelease c l)) ∨
    ∃ k : Nat, i < k ∧ k < j ∧ run[k]? = some Step.crash)

/-- A cell of an invariant state ends inside the address word. -/
theorem pBigInv_cell_bound {u : CSys} (hu : PBigInv u) {via : Cap} {cell : Cell}
    (hcell : u.ref.cells via.loc = some cell) : via.loc + cell.size ≤ 2 ^ 64 :=
  (hu.cells via.loc cell hcell).2.2.2.2.1

/-- No grant step is in classified form at `p_big`. -/
theorem pBigForm_no_grant {s : State} {c dst : Ctx} {cap : Cap} {a : Option Msg} {shp : Label} :
    ¬ PBigForm s (.grant c dst cap a shp) := by
  intro hf
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ |
    ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
    ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
    ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq |
    heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq

/-- No share step is in classified form at `p_big`. -/
theorem pBigForm_no_share {s : State} {c dst : Ctx} {cap : Cap} {shp : Label} :
    ¬ PBigForm s (.share c dst cap shp) := by
  intro hf
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ |
    ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
    ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
    ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq |
    heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq

/-- The extra fact of a grant step holds vacuously at `p_big`. -/
theorem pBigExtra_grant_of_form {h : Hw} {s : State} {c dst : Ctx} {cap : Cap} {a : Option Msg}
    {shp : Label} (hf : PBigForm s (.grant c dst cap a shp)) :
    PBigExtra h s (.grant c dst cap a shp) :=
  (pBigForm_no_grant hf).elim

/-- The extra fact of a share step holds vacuously at `p_big`. -/
theorem pBigExtra_share_of_form {h : Hw} {s : State} {c dst : Ctx} {cap : Cap} {shp : Label}
    (hf : PBigForm s (.share c dst cap shp)) : PBigExtra h s (.share c dst cap shp) :=
  (pBigForm_no_share hf).elim

/-- A classified crypto step with a nonce uses a usable key handle. -/
theorem pBigExtra_crypto_usable {s : State} {c : Ctx} {key : Cap} {nloc purpose d : Nat}
    {alg : Option Msg}
    (hf : PBigForm s (.crypto c key (some nloc) purpose alg d)) : Usable s c key := by
  rcases hf with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
    ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ |
    ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
    ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key', nloc', purpose', alg', dd', cell', ncell, ncap, heq, -, -, hUs, -⟩ |
    ⟨key', purpose', dd', cell', heq, -⟩ |
    ⟨key', dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq |
    heq | heq | heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq
  exact hUs

/-- Every step in classified form at `p_big` is a step of context `0`. -/
theorem pBigForm_ctx_ne_one {s : State} {r : Step} (hf : PBigForm s r) : r.ctx ≠ 1 := by
  rcases hf with ⟨c, d, rd, rfl, hc⟩ | ⟨c, cell, w, rfl, hc⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, hc⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨cap, ev, a, d, cell, rfl, -⟩ |
    ⟨base, size, label, kind, purpose, d, layout, exec, shp, rfl, -⟩ |
    ⟨size, label, kind, purpose, d, layout, exec, rfl, -⟩ | ⟨cap, d, shp, rfl, -⟩ |
    ⟨cap, rfl, -⟩ | ⟨cap, rfl, -⟩ | ⟨cap, rfl, -⟩ | ⟨cap, rfl, -⟩ | ⟨cap, rfl, -⟩ |
    ⟨key, nloc, purpose, alg, d, cell, ncell, ncap, rfl, -⟩ | ⟨key, purpose, d, cell, rfl, -⟩ |
    ⟨key, dest, dcell, dcap, rfl, -⟩ | ⟨a, b, d, rfl, -⟩ | ⟨o, rfl, -⟩ | rfl | rfl | rfl | rfl |
    rfl | rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl | ⟨m, ch, rfl, -⟩ | ⟨m, rfl, -⟩ | ⟨m, rfl, -⟩ | rfl <;>
    subst_vars <;> show (0 : Nat) ≠ 1 <;> omega

/-- The step classification at `p_big` from the classification of K3-BA1 and the
    residual extra facts: the invariant is kept and every emitted step is in
    extended classified form. -/
theorem pBigStepClass_of_core_extra {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    (hextra : PBigExtraOk (M := M) h) : PBigStepClass (M := M) h := by
  intro s e v hu hstep
  obtain ⟨hinv, -, hform⟩ := cstep_pBig_class hM hc hf hpw hu hstep
  refine ⟨hinv, fun st hst => ⟨hform st hst, ?_, ?_⟩⟩
  · exact (hextra hu hstep st hst).1
  · exact (hextra hu hstep st hst).2

end Gabbro.Core.Goal.M1
