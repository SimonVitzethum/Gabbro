module

public import Core.Trusted.Proofs.AB.Several.Beside.Alike
public import Core.Trusted.Proofs.AB.Several.Beside.Beyond
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremUnd
public import Core.Trusted.Proofs.Code.FairProgress
public import Core.Trusted.Proofs.Solo.Answers
public import Core.Trusted.Proofs.Solo.Threads

/-
  A run of A beside an execution of B with several contexts, up to an event (`Standing`): the run is tracked, its state
  stands where the execution does (`Footing`), and every context of the program has done the same in both. An event that
  is only time needs no step of A (`Standing.idle`); an instruction is one step of A (`Reached.act`), and so is what an
  outside party does (`Reached.env`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {n c : Nat} {u u' : CSys}
  {run : Run} {ix : List Nat} {L : List Ev} {evs : List (Nat × Ev)} {e : Ev}

/-- A context of the program runs an instruction or is answered, or an outside party accesses, makes or shares a
    cell. -/
def _root_.Gabbro.Core.Ref.CEv.Acts : Option CEv → Prop
  | some (.act ..) => True
  | some (.env st) => st.Lends
  | _ => False

/-- No run of the code on A by its instructions and what outside parties do has a data race. -/
def NoRaceOnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  ∀ es u, ReachesBy (CStep code decl hw) (codeInit code dom none) es u → (∀ o ∈ es, CEv.Acts o) → ∀ i j,
    ¬ StepRace (State.empty dom none) (emitted CEv.emit es) i j

/-- Every run of the code on A by its instructions and what outside parties do is memory safe and confined. -/
def SafeOnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  ∀ es u, ReachesBy (CStep code decl hw) (codeInit code dom none) es u → (∀ o ∈ es, CEv.Acts o) →
    MemorySafe (State.empty dom none) (emitted CEv.emit es) ∧ Confinement (State.empty dom none) (emitted CEv.emit es)

/-- The run `run` of A, of instructions and what outside parties do, reaches `u` and reads as `L`. -/
structure Reached (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (u : CSys) (run : Run) (L : List Ev) :
    Prop where
  by_ : ∃ es, ReachesBy (CStep code decl hw) (codeInit code dom none) es u ∧ (∀ o ∈ es, CEv.Acts o) ∧
    run = emitted CEv.emit es
  reads : L = readRun (State.empty dom none) [] run
  ref : u.ref = run.foldl Step.apply (State.empty dom none)

theorem Reached.start : Reached code decl hw dom (codeInit code dom none) [] [] :=
  ⟨⟨[], .refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩, rfl, rfl⟩

theorem Reached.step (h : Reached code decl hw dom u run L) {o : Option CEv} (hs : CStep code decl hw u o u')
    (ha : CEv.Acts o) (hr : u'.ref = (CEv.emit o).foldl Step.apply u.ref) :
    Reached code decl hw dom u' (run ++ CEv.emit o) (readRun u.ref L (CEv.emit o)) := by
  obtain ⟨⟨es, h1, h2, rfl⟩, rfl, h3⟩ := h
  refine ⟨⟨es ++ [o], fairProgress_reachesBy_snoc h1 hs, fun o h => ?_, ?_⟩, ?_, ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact h2 o h
    · rw [List.mem_singleton.mp h]; exact ha
  · unfold emitted
    rw [List.flatMap_append, List.flatMap_singleton]
  · rw [readRun_append, h3]
    rfl
  · rw [List.foldl_append, ← h3, hr]

/-- The tick of an instruction that does not read what arrived is in no thread. -/
theorem threadOf_quiet {ins : Instr} (h : ins.readsArrival = false) (c c' : Ctx) (L : List Ev) :
    L ++ threadOf c' [.tick c 0 ins.readsArrival] = L := by
  rw [threadOf_nil (.inr (by rw [h]; rfl)), List.append_nil]

/-- The time an instruction of context `c` takes in `u`. -/
abbrev _root_.Gabbro.Core.Ref.CSys.cost (hw : Hw) (u : CSys) (c : Ctx) (ins : Instr) : Nat :=
  hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) ins)

/-- A context of A runs an instruction. -/
theorem Reached.act (h : Reached code decl hw dom u run L) (hc : decl.outside c = false)
    (hs : u.ref.started c = true) (h0 : u.ref.ended c = false) {ins : Instr} {r : Option Step} {l' : Ctl}
    (hi : code.instr (u.ctl c).pc = some ins)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c) ins r l') :
    ∃ u' L' p q, p.Paces ∧ q.Paces ∧ p.ctx = c ∧ q.ctx = c ∧ p.ofHw = false ∧ q.ofHw = false ∧
      Reached code decl hw dom u' (run ++ (r.toList ++ [p, q])) L' ∧ u'.ctl = upd u.ctl c l' ∧
      u'.ref = q.apply (p.apply (applyOpt u.ref r)) ∧
      ∀ c', threadOf c' L' = threadOf c' L ++ (threadOf c' (r.toList.map (readStep u.ref L)) ++
        threadOf c' [.tick c 0 ins.readsArrival]) := by
  have hf : ¬ CodeFinal decl u := fun h => by
    have := h c hs hc
    rw [h0] at this
    cases this
  refine ⟨_, _, .tick c _ _, .touch c _ _, trivial, trivial, rfl, rfl, rfl, rfl,
    h.step (.act hf hc hs h0 hi hx) trivial (by cases r <;> rfl), rfl, rfl, fun c' => ?_⟩
  have h1 : ∀ d, threadOf c' [Ev.tick c d ins.readsArrival] = threadOf c' [.tick c 0 ins.readsArrival] :=
    fun d => threadOf_untimed rfl
  have h2 : ∀ a b, threadOf c' [Ev.touch c a b] = [] := fun a b => threadOf_nil (.inl rfl)
  cases r with
  | none =>
    show threadOf c' ((L ++ [Ev.tick c _ ins.readsArrival]) ++ [.touch c _ _]) = _
    rw [threadOf_append, threadOf_append, h1, h2, List.append_nil]
    rfl
  | some r =>
    show threadOf c' (((L ++ [readStep u.ref L r]) ++ [Ev.tick c _ ins.readsArrival]) ++ [.touch c _ _]) = _
    rw [threadOf_append, threadOf_append, threadOf_append, h1, h2, List.append_nil, List.append_assoc]
    rfl

/-- An outside party of A takes a step. -/
theorem Reached.env (h : Reached code decl hw dom u run L) {st : Step} (hl : st.Lends)
    (ho : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref st) :
    ∃ u', Reached code decl hw dom u' (run ++ [st]) (L ++ [readStep u.ref L st]) ∧ u'.ctl = u.ctl ∧
      u'.ref = st.apply u.ref := by
  refine ⟨⟨st.apply u.ref, u.ctl, u.uarch, u.timeline⟩, h.step (.env ho ⟨fun h => ?_, fun _ => ?_⟩) hl rfl, rfl, rfl⟩
  · rcases h with rfl | rfl <;> exact hl.elim
  · cases st <;> first | rfl | exact hl.elim

/-- Words of A are words of the hardware. -/
theorem Reached.word (h : Reached code decl hw dom u run L) (hT : ∀ (i : Nat) (st : Step), run[i]? = some st →
    st.tracked = true) (hfit : Fits run) (l : Nat) : u.ref.word l < 2 ^ 64 := by
  obtain ⟨⟨es, h1, -, rfl⟩, -, h3⟩ := h
  have none : ∀ {st : Step}, st.tracked = false → st ∉ emitted CEv.emit es := fun h4 h5 => by
    obtain ⟨i, h6⟩ := List.mem_iff_getElem?.mp h5
    rw [hT i _ h6] at h4
    cases h4
  have h4 := word_lt_take h1 (fun _ _ => Nat.two_pow_pos 64) (fun _ => Nat.two_pow_pos 64) (fun _ => Nat.two_pow_pos 64)
    (fun _ h => by cases h) (fun _ => none rfl) (fun _ _ => none rfl) hfit (emitted CEv.emit es).length l
  rw [List.take_length] at h4
  rw [h3]
  exact h4

/-- The accesses of a run of A stay in their words: it is memory safe. -/
theorem Reached.fits (h : Reached code decl hw dom u run L) (hs : SafeOnA code decl hw dom) : Fits run := by
  obtain ⟨⟨es, h1, h2, rfl⟩, -, -⟩ := h
  exact fits_of_memorySafe (hs es u h1 h2).1

/-- Where a context of A stands against its stage in B. -/
def Abeam (x : Execution) (n : Nat) (u : CSys) (c : Ctx) : ThreadStage → Prop
  | .run t => u.ref.ended c = false ∧ CtlRel x.log c n (u.ctl c) t ∧ ∀ p, t.owed = some p → p.ticked = false →
      p.ins.readsArrival = false
  | .over .. => True

/-- A context of A stands where it stands in B before event `n`, with the rest of its events before it, and the answers
    `as` behind it that came where it may still run an instruction without an event before them. -/
def Along (x : Execution) (code : Code) (hw : Hw) (n : Nat) (u : CSys) (c : Ctx) : Prop :=
  ∃ s as evs, Left x c n evs ∧ (∀ p ∈ as, x.event p.1 = some p.2 ∧ ∃ m, p.2 = .recv c m) ∧
    ThreadSteps x code hw c s (as ++ evs) ∧ Abeam x n u c s

/-- A run of A and its state beside the events of `x` before `n`. -/
structure Footing (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) (n : Nat) (u : CSys)
    (run : Run) (ix : List Nat) (L : List Ev) : Prop where
  reached : Reached code decl hw dom u run L
  track : Track x n run ix
  even : Even x n u.ref
  hands : Hands decl.outside x n u.ref
  neat : Neat x n
  beyond : Beyond decl hw x n u.ref
  answered : ∀ c, decl.outside c = false → Answered x c n u.ref

/-- A run of A stands beside the events of `x` before `n`: each context of the program did the same in both. -/
structure Standing (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) (n : Nat) (u : CSys)
    (run : Run) (ix : List Nat) (L : List Ev) : Prop extends Footing code decl hw dom x n u run ix L where
  same : ∀ c, decl.outside c = false → threadOf c L = threadOf c (x.eventsTo n)
  along : ∀ c, decl.outside c = false → Along x code hw n u c

/-- The answers that reach a context of the program are words with the label of their question, and none is drawn at
    random. -/
def Execution.Heeds (x : Execution) (decl : Decl) : Prop :=
  ∀ i c m, x.event i = some (.recv c m) → decl.outside c = false → m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64 ∧
    decl.random m.qid = []

/-- What the execution is to be: contexts of the program share its memory by plain accesses and locks, and outside
    parties act as B lets them, in a machine that does not crash and whose fresh memory is zero (row 31); the code is
    memory safe, confined and race free on A. Where there is an outside party, a revoke flushes its translations
    (row 21) and pages are not empty. -/
structure Several (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) : Prop where
  wf : x.WellFormed
  rt : Runtime x
  handoff : x.handoff = canonicalHandoff x.event
  dur : x.durRegion = none
  dom0 : x.domain0 = dom
  zero : hw.zeroesFresh = true
  pages : ∀ c, decl.outside c = true → hw.iommuFlushOnRevoke = true ∧ hw.pageWords ≠ 0
  plain : ∀ i e, x.event i = some e → e.Shared
  doing : ∀ i e, x.event i = some e → (∃ cell w, e = .noise cell w) ∨ e.ofHw = false
  own : ∀ i h ev a d, x.event i = some (.access h ev a d) → decl.outside ev.ctx = false → ev.order = .na
  foreign : ∀ i e, x.event i = some e → e.ofHw = false → decl.outside e.ctx = true →
    e.idle = false → Foreign x decl hw i e
  begun : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → decl.outside e.ctx = false →
    ∃ s c₀ d, s < i ∧ x.event s = some (.spawn c₀ e.ctx d)
  heeds : x.Heeds decl
  threaded : ∀ pc ins, code.instr pc = some ins → ins.Threaded
  safe : SafeOnA code decl hw dom
  free : NoRaceOnA code decl hw dom

theorem Several.up (S : Several code decl hw dom x) : x.Up := fun k h => by
  rcases h with h | h <;> exact (S.plain _ _ h).elim

/-- Another context goes on. -/
theorem Left.pass (hw : x.WellFormed) (h : Left x c n evs) (he : x.event n = some e) (hn : ¬ e.Of c) :
    Left x c (n + 1) evs where
  le := hw.lt_size he
  is q hq := by
    obtain ⟨h1, h2, h3⟩ := h.is q hq
    refine ⟨Nat.lt_of_le_of_ne h1 fun h4 => hn ?_, h2, h3⟩
    rw [← h4, he] at h2
    rw [Option.some.inj h2]
    exact h3
  sorted := h.sorted
  all i e' hi := h.all i e' (Nat.le_of_succ_le hi)

/-- The event of a context comes first of what it has left. -/
theorem Left.head (h : Left x c n evs) (he : x.event n = some e) (ho : e.Of c) : ∃ rest, evs = (n, e) :: rest := by
  have h1 := h.all n e (Nat.le_refl _) he ho
  cases evs with
  | nil => cases h1
  | cons p evs =>
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact ⟨_, rfl⟩
    · exact absurd ((List.pairwise_cons.mp h.sorted).1 _ h2) (Nat.not_lt.mpr (h.is p List.mem_cons_self).1)

theorem Ev.Shared.of (h : e.Shared) : e.Of c ↔ e.ctx = c ∧ e.ofHw = false := by
  refine ⟨fun h1 => ?_, .inl⟩
  rcases h1 with h1 | h1 | h1
  · exact h1
  all_goals rw [h1] at h; exact h.elim

/-- An event that is no crash and leaves the context alone. -/
theorem Abeam.pass (hw : x.WellFormed) {s : ThreadStage} (A : Abeam x n u c s) (hn : x.event n ≠ some .crash)
    (h1 : u'.ctl c = u.ctl c) (h2 : u'.ref.ended c = u.ref.ended c) : Abeam x (n + 1) u' c s := by
  cases s with
  | run t =>
    refine ⟨h2.trans A.1, ?_, A.2.2⟩
    rw [h1]
    refine A.2.1.mono (Nat.le_succ n) fun k h3 h4 => ?_
    rw [x.log_get hw, Nat.le_antisymm (Nat.le_of_lt_succ h4) h3]
    exact hn
  | over => trivial

/-- A context goes on through an event of another. -/
theorem Along.pass (hw' : x.WellFormed) (A : Along x code hw n u c) (he : x.event n = some e) (hn : ¬ e.Of c)
    (h1 : u'.ctl c = u.ctl c) (h2 : u'.ref.ended c = u.ref.ended c) : Along x code hw (n + 1) u' c := by
  obtain ⟨s, as, evs, h3, h4, h5, h6⟩ := A
  exact ⟨s, as, evs, h3.pass hw' he hn, h4, h5, h6.pass hw' (fun h => hn (by rw [h] at he; cases he; exact .inr (.inl
    rfl))) h1 h2⟩

/-- An event that is only time needs no step of A. -/
theorem Standing.idle (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hi : e.idle = true) (ht : ∀ c, decl.outside c = false → threadOf c [e] = [])
    (ha : ∀ c, e.Of c → decl.outside c = false → Along x code hw (n + 1) u c) :
    Standing code decl hw dom x (n + 1) u run ix L where
  reached := H.reached
  track := H.track.skip he hi
  even := H.even.idle he hi
  neat := H.neat.idle he hi
  hands := H.hands.idle he hi
  beyond := H.beyond.idle he hi
  answered c hc := (H.answered c hc).idle he hi fun m h => by
    have h1 := ht c hc
    rw [h, threadOf, List.filter_cons_of_pos (by exact Ev.inThread_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩)] at h1
    cases h1
  same c hc := by rw [H.same c hc, x.eventsTo_succ he, threadOf_append, ht c hc, List.append_nil]
  along c hc := by
    by_cases h : e.Of c
    · exact ha c h hc
    · exact (H.along c hc).pass S.wf he h rfl rfl

end Gabbro.Core.Axiomatic
