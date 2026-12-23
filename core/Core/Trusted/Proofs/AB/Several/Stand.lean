module

public import Core.Trusted.Proofs.AB.Several.Alike
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.Code.FairProgress
public import Core.Trusted.Proofs.Solo.Answers
public import Core.Trusted.Proofs.Solo.Threads

/-
  A run of A beside an execution of B with several contexts, up to an event (`Standing`): the run is tracked, its state
  stands where the execution does, and every context of the program has done the same in both. An event that is only
  time needs no step of A (`Standing.idle`); an instruction is one step of A (`Reached.act`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {n c : Nat} {u u' : CSys}
  {run : Run} {ix : List Nat} {L : List Ev} {evs : List (Nat × Ev)} {e : Ev}

/-- A context of the program runs an instruction. -/
def _root_.Gabbro.Core.Ref.CEv.Acts : Option CEv → Prop
  | some (.act ..) => True
  | _ => False

/-- No run of the code on A by its instructions alone has a data race. -/
def NoRaceOnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  ∀ es u, ReachesBy (CStep code decl hw) (codeInit code dom none) es u → (∀ o ∈ es, CEv.Acts o) → ∀ i j,
    ¬ StepRace (State.empty dom none) (emitted CEv.emit es) i j

/-- Every run of the code on A by its instructions alone is memory safe and confined. -/
def SafeOnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  ∀ es u, ReachesBy (CStep code decl hw) (codeInit code dom none) es u → (∀ o ∈ es, CEv.Acts o) →
    MemorySafe (State.empty dom none) (emitted CEv.emit es) ∧ Confinement (State.empty dom none) (emitted CEv.emit es)

/-- The run `run` of A, of instructions alone, reaches `u` and reads as `L`. -/
structure Reached (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (u : CSys) (run : Run) (L : List Ev) :
    Prop where
  by_ : ∃ es, ReachesBy (CStep code decl hw) (codeInit code dom none) es u ∧ (∀ o ∈ es, CEv.Acts o) ∧
    run = emitted CEv.emit es
  reads : L = readRun (State.empty dom none) [] run
  ref : u.ref = run.foldl Step.apply (State.empty dom none)

theorem Reached.start : Reached code decl hw dom (codeInit code dom none) [] [] :=
  ⟨⟨[], .refl _, nofun, rfl⟩, rfl, rfl⟩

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

/-- The time an instruction of context `c` takes in `u`. -/
abbrev _root_.Gabbro.Core.Ref.CSys.cost (hw : Hw) (u : CSys) (c : Ctx) (ins : Instr) : Nat :=
  hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) ins)

/-- A context of A runs an instruction. -/
theorem Reached.act (h : Reached code decl hw dom u run L) (hc : decl.outside c = false)
    (hs : u.ref.started c = true) (h0 : u.ref.ended c = false) {ins : Instr} {r : Option Step} {l' : Ctl}
    (hi : code.instr (u.ctl c).pc = some ins) (hq : ins.readsArrival = false)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c) ins r l') :
    ∃ u' L' p q, p.Paces ∧ q.Paces ∧ p.ctx = c ∧ q.ctx = c ∧ p.ofHw = false ∧ q.ofHw = false ∧
      Reached code decl hw dom u' (run ++ (r.toList ++ [p, q])) L' ∧ u'.ctl = upd u.ctl c l' ∧
      u'.ref = q.apply (p.apply (applyOpt u.ref r)) ∧
      ∀ c', threadOf c' L' = threadOf c' L ++ threadOf c' (r.toList.map (readStep u.ref L)) := by
  have hf : ¬ CodeFinal decl u := fun h => by
    have := h c hs hc
    rw [h0] at this
    cases this
  refine ⟨_, _, .tick c _ _, .touch c _ _, trivial, trivial, rfl, rfl, rfl, rfl,
    h.step (.act hf hc hs h0 hi hx) trivial (by cases r <;> rfl), rfl, rfl, fun c' => ?_⟩
  have h1 : ∀ d, threadOf c' [Ev.tick c d ins.readsArrival] = [] := fun d => threadOf_nil (.inr (by rw [hq]; rfl))
  have h2 : ∀ a b, threadOf c' [Ev.touch c a b] = [] := fun a b => threadOf_nil (.inl rfl)
  cases r with
  | none =>
    show threadOf c' ((L ++ [Ev.tick c _ ins.readsArrival]) ++ [.touch c _ _]) = _
    rw [threadOf_append, threadOf_append, h1, h2, List.append_nil]
    rfl
  | some r =>
    show threadOf c' (((L ++ [readStep u.ref L r]) ++ [Ev.tick c _ ins.readsArrival]) ++ [.touch c _ _]) = _
    rw [threadOf_append, threadOf_append, threadOf_append, h1, h2, List.append_nil, List.append_nil]
    rfl

/-- Where a context of A stands against its stage in B. -/
def Abeam (u : CSys) (c : Ctx) : ThreadStage → Prop
  | .run t => u.ref.ended c = false ∧ CtlRel [] c 0 (u.ctl c) t ∧ ∀ p, t.owed = some p → p.ins.readsArrival = false
  | .over .. => True

/-- A context of A stands where it stands in B before event `n`, with the rest of its events before it. -/
def Along (x : Execution) (code : Code) (hw : Hw) (n : Nat) (u : CSys) (c : Ctx) : Prop :=
  ∃ s evs, Left x c n evs ∧ ThreadSteps x code hw c s evs ∧ Abeam u c s

/-- A run of A stands beside the events of `x` before `n`. -/
structure Standing (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) (n : Nat) (u : CSys)
    (run : Run) (ix : List Nat) (L : List Ev) : Prop where
  reached : Reached code decl hw dom u run L
  track : Track x n run ix
  even : Even x n u.ref
  neat : Neat x n
  same : ∀ c, decl.outside c = false → threadOf c L = threadOf c (x.eventsTo n)
  along : ∀ c, decl.outside c = false → Along x code hw n u c

/-- What the execution is to be: contexts of the program alone share its memory, in a machine that does not crash and
    whose fresh memory is zero (row 31), and the code is memory safe, confined and race free on A. -/
structure Several (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) : Prop where
  wf : x.WellFormed
  rt : Runtime x
  handoff : x.handoff = canonicalHandoff x.event
  dur : x.durRegion = none
  dom0 : x.domain0 = dom
  zero : hw.zeroesFresh = true
  plain : ∀ i e, x.event i = some e → e.Shared
  inside : ∀ i e, x.event i = some e → (∃ cell w, e = .noise cell w) ∨ (decl.outside e.ctx = false ∧ e.ofHw = false)
  begun : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → decl.outside e.ctx = false →
    ∃ s c₀ d, s < i ∧ x.event s = some (.spawn c₀ e.ctx d)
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

/-- A context goes on through an event of another. -/
theorem Along.pass (hw' : x.WellFormed) (A : Along x code hw n u c) (he : x.event n = some e) (hn : ¬ e.Of c)
    (h1 : u'.ctl c = u.ctl c) (h2 : u'.ref.ended c = u.ref.ended c) : Along x code hw (n + 1) u' c := by
  obtain ⟨s, evs, h3, h4, h5⟩ := A
  refine ⟨s, evs, h3.pass hw' he hn, h4, ?_⟩
  cases s with
  | run t => exact ⟨h2.trans h5.1, by rw [h1]; exact h5.2.1, h5.2.2⟩
  | over => trivial

/-- An event that is only time needs no step of A. -/
theorem Standing.idle (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hi : e.idle = true) (ht : ∀ c, threadOf c [e] = [])
    (ha : ∀ c, e.Of c → decl.outside c = false → Along x code hw (n + 1) u c) :
    Standing code decl hw dom x (n + 1) u run ix L where
  reached := H.reached
  track := H.track.skip he hi
  even := H.even.idle he hi
  neat := H.neat.idle he hi
  same c hc := by rw [H.same c hc, x.eventsTo_succ he, threadOf_append, ht, List.append_nil]
  along c hc := by
    by_cases h : e.Of c
    · exact ha c h hc
    · exact (H.along c hc).pass S.wf he h rfl rfl

end Gabbro.Core.Axiomatic
