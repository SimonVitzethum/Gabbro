module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Code
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.CodePreempt
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Machine-A invariant and allowed steps for `p_preempt` (assignment K3-W6), over the trusted
  elaboration. Context `0` runs `const 2; send; spawn 2; preempt 2; const 0; send; stop`;
  context `2` would loop `send; jump` from address `8`, but it is ended by the preempt.
  The reference invariant keeps every domain `0`, no cell, no lock, ticket or handle, every
  word `0`, and answers only for contexts `0` and `2` at label `0`; the control invariant ties
  context `0`'s register `0` (the value `2` at addresses `2`, `3`, `4`, read by the send, the
  spawn and the preempt; `0` with the phantom label `1 <<< 64` at address `5`, after the
  preempt wrote it; `0` at label `0` after the overwriting `const`) and the started/ended
  state of context `2` to the program counter of context `0`.
-/

/-- The reference invariant of states reachable at `p_preempt`. -/
def PMRefInv (s : State) : Prop :=
  s.started 0 = true ∧ (∀ c, c ≠ 0 ∧ c ≠ 2 → s.started c = false) ∧
  (∀ c, c ≠ 0 ∧ c ≠ 2 → s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ s.asked = [] ∧ s.askedBy = [] ∧ s.prompted = [] ∧ s.dirty = [] ∧
  (∀ lk, s.locks lk = none) ∧ (∀ c lk, s.ticket c lk = none) ∧ (∀ c, s.held c = []) ∧
  (∀ p ∈ s.received, (p.1 = 0 ∨ p.1 = 2) ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = []

/-- The invariant of control states reachable at `p_preempt`. -/
def PmInv (u : CSys) : Prop :=
  PMRefInv u.ref ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨
    (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 → u.ref.started 2 = false) ∧
  ((u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 → u.ref.ended 2 = true) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 →
    u.ref.ended 2 = false) ∧
  ((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 →
    u.ref.started 2 = true) ∧
  (u.ref.ended 0 = false ∨ (u.ctl 0).pc = 10) ∧
  ((u.ctl 2).pc = 11 ∨ (u.ctl 2).pc = 12) ∧ (∀ c, c ≠ 0 ∧ c ≠ 2 → (u.ctl c).pc = 4) ∧
  (∀ c r, (u.ctl c).reg r =
      (if c = 0 ∧ r = 0 ∧ ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7) then 2 else 0) ∧
    (u.ctl c).lab r = (if c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8 then 1 <<< 64 else 0) ∧
    (u.ctl c).rel r = false ∧ (u.ctl c).cap r = noCap ∧
    (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []) ∧
  ((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 →
    u.ref.spawner 2 = some 0)

/-- A reference step of a run at `p_preempt`. -/
def PmAllowedStep (r : Step) : Prop :=
  r = .send 0 ⟨2, 0, 2⟩ 0 false none ∨ r = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
  r = .send 2 ⟨0, 0, 0⟩ 0 false none ∨ r = .spawn 0 2 0 ∨ (∃ shp, r = .preempt 0 2 shp) ∨
  (∃ shp, r = .endCtx 0 shp) ∨
  (∃ c d rd, r = .tick c d rd ∧ (c = 0 ∨ c = 2)) ∨
  (∃ c cell w, r = .touch c cell w ∧ (c = 0 ∨ c = 2)) ∨
  (∃ c m, r = .recv c m ∧ (c = 0 ∨ c = 2) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  r = .crash ∨ (∃ l, r = .writeBack l) ∨
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)) ∨
      (c = 2 ∧ (pc = 11 ∨ pc = 12)))) ∨
  (∃ cell w, r = .noise cell w) ∨ ∃ l, r = .drainDev l

/-- An event at `p_preempt`: an instruction act of context `0` (invisible `const`s, the sends,
    the spawn, the preempt, its `stop`) or of context `2` (its sending loop), an environment
    receive, crash or write-back, a transient run, or noise. The spawn act also records that
    context `2` is not yet started, and the preempt act that it is started and not ended. -/
def PmEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 8)) ∨
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 0).pc = 5) ∨
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 0).pc = 9) ∨
  (∃ d cell w, e = some (.act 0 (some (.spawn 0 2 0)) true d cell w false) ∧
    (u.ctl 0).pc = 6 ∧ u.ref.started 2 = false) ∨
  (∃ d cell w shp, e = some (.act 0 (some (.preempt 0 2 shp)) true d cell w false) ∧
    (u.ctl 0).pc = 7 ∧ u.ref.started 2 = true ∧ u.ref.ended 2 = false) ∨
  (∃ d cell w shp, e = some (.act 0 (some (.endCtx 0 shp)) true d cell w false) ∧
    (u.ctl 0).pc = 10) ∨
  (∃ d cell w, e = some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 2).pc = 11) ∨
  (∃ d cell w, e = some (.act 2 none false d cell w false) ∧ (u.ctl 2).pc = 12) ∨
  (∃ c m, e = some (.env (.recv c m)) ∧ (c = 0 ∨ c = 2) ∧ m.label = 0 ∧
    m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)) ∨
      (c = 2 ∧ (pc = 11 ∨ pc = 12)))) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ ∃ l, e = some (.env (.drainDev l))

/-- The reference invariant at the start state of `p_preempt`. -/
theorem pmRefInv_init {dom : Ctx → Domain} (hdom : ∀ c, dom c = 0) :
    PMRefInv (State.empty dom none) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains,
    hdurable⟩ := pPreempt_declAt
  refine ⟨rfl, ?_, fun _ _ => rfl, hdom, hdom, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, rfl⟩
  · intro c hc
    show (decide (c = 0)) = false
    simp only [hc.1, ↓reduceIte]
    rfl
  · intro p hp
    cases hp

/-- The invariant of the start control state of `p_preempt`. -/
theorem pmInv_init : PmInv (codeInit (elaborateText p_preempt)
    (domainsOfText p_preempt) none) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, -⟩ :=
    pPreempt_declAt
  have hpc0 : (Ctl.init (elaborateText p_preempt) 0).pc = 4 := by
    simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
  have hpc2 : (Ctl.init (elaborateText p_preempt) 2).pc = 11 := by
    simp only [Ctl.init, pPreempt_entry_all, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show PMRefInv (State.empty (domainsOfText p_preempt) none)
    exact pmRefInv_init hdomains
  · refine Or.inl ?_
    exact hpc0
  · intro _
    rfl
  · intro h
    exfalso
    have hpc0' : ((codeInit (elaborateText p_preempt) (domainsOfText p_preempt) none).ctl 0).pc
        = 4 := hpc0
    rw [hpc0'] at h
    rcases h with h | h | h <;> omega
  · intro _
    rfl
  · intro h
    exfalso
    have hpc0' : ((codeInit (elaborateText p_preempt) (domainsOfText p_preempt) none).ctl 0).pc
        = 4 := hpc0
    rw [hpc0'] at h
    rcases h with h | h | h | h <;> omega
  · exact Or.inl rfl
  · exact Or.inl hpc2
  · intro c hc
    show (Ctl.init (elaborateText p_preempt) c).pc = 4
    simp only [Ctl.init, pPreempt_entry_all, hc.2, ↓reduceIte]
  · intro c r
    have hreg : (Ctl.init (elaborateText p_preempt) c).reg r = 0 := rfl
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · show (0 : Nat) = if c = 0 ∧ r = 0 ∧ ((Ctl.init (elaborateText p_preempt) 0).pc = 5 ∨
          (Ctl.init (elaborateText p_preempt) 0).pc = 6 ∨ (Ctl.init (elaborateText p_preempt) 0).pc = 7)
        then 2 else 0
      by_cases hcond : c = 0 ∧ r = 0 ∧ ((Ctl.init (elaborateText p_preempt) 0).pc = 5 ∨
          (Ctl.init (elaborateText p_preempt) 0).pc = 6 ∨ (Ctl.init (elaborateText p_preempt) 0).pc = 7)
      · exfalso
        rw [hpc0] at hcond
        rcases hcond.2.2 with h1 | h1 | h1 <;> omega
      · simp only [hcond, ↓reduceIte]
    · show (0 : Nat) = if c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_preempt) 0).pc = 8
        then 1 <<< 64 else 0
      by_cases hcond : c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_preempt) 0).pc = 8
      · exfalso
        rw [hpc0] at hcond
        omega
      · simp only [hcond, ↓reduceIte]
  · intro h
    exfalso
    have hpc0' : ((codeInit (elaborateText p_preempt) (domainsOfText p_preempt) none).ctl 0).pc
        = 4 := hpc0
    rw [hpc0'] at h
    rcases h with h | h | h | h <;> omega

/-- A tick keeps the reference invariant. -/
theorem pmRefInv_tick {s : State} (hs : PMRefInv s) (c : Ctx) (d : Nat) (rd : Bool) :
    PMRefInv (Step.apply s (.tick c d rd)) := hs

/-- A transient run keeps the reference invariant. -/
theorem pmRefInv_spec {s : State} (hs : PMRefInv s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    PMRefInv (Step.apply s (.spec c pc n cell w sc ds)) := hs

/-- A receive for context `0` or `2` at label `0` with a word payload keeps the invariant. -/
theorem pmRefInv_recv {s : State} (hs : PMRefInv s) {c : Ctx} (hc : c = 0 ∨ c = 2) {m : Msg}
    (hl : m.label = 0) (hp : m.payload < 2 ^ 64) :
    PMRefInv (Step.apply s (.recv c m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, h16, ?_, h18⟩
  · show (if (c, m.qid) ∈ s.askedBy then s.prompted ++ [(c, m)] else s.prompted) = []
    rw [h11]
    simp only [List.not_mem_nil, ↓reduceIte]
    exact h12
  · intro p hp
    change p ∈ s.received ++ [(c, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h17 p hp
    · exact ⟨hc, hl, hp⟩

/-- A crash keeps the reference invariant. -/
theorem pmRefInv_crash {s : State} (hs : PMRefInv s) :
    PMRefInv (Step.apply s .crash) := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, -, -, -, -, -, -, -, -, -⟩ := hs
  refine ⟨rfl, ?_, fun _ _ => rfl, h5, h5, ?_, fun l => h8 l, h8, h9, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, rfl⟩
  · intro c hc
    show decide (c = 0) = false
    simp only [hc.1, ↓reduceIte]
    rfl
  · intro l
    show (s.cells l).map (fun cell => { cell with state := CellState.freed }) = none
    rw [h6 l]
    rfl
  · intro p hp
    cases hp

/-- A write-back keeps the reference invariant. -/
theorem pmRefInv_writeBack {s : State} (hs : PMRefInv s) (l : Loc) :
    PMRefInv (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  refine ⟨h1, h2, h3, fun c => h4 c, h5, h6, h7, ?_, h9, h10, h11, h12, ?_, h14, h15, h16, h17, h18⟩
  · intro x
    show upd s.durable l (s.word l) x = 0
    by_cases hx : x = l
    · rw [hx, updAtSelf]
      exact h7 l
    · rw [updAtOther _ _ hx]
      exact h8 x
  · show s.dirty.filter (fun p => !decide (p.1 = l)) = []
    rw [h13]
    rfl

/-- A drain keeps the reference invariant: no device write is pending, so the word is
    unchanged and the pending list stays empty. -/
theorem pmRefInv_drainDev {s : State} (hs : PMRefInv s) (l : Loc) :
    PMRefInv (Step.apply s (.drainDev l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, h12, ?_, h14, h15, h16, h17, ?_⟩
  · intro x
    show (if x = l then ((s.devPending.find? fun p => p.2.loc = l).elim (s.word x)
      (fun p => p.2.value)) else s.word x) = 0
    split
    · rw [h18]
      simp only [List.find?_nil, Option.elim_none]
      exact h7 x
    · exact h7 x
  · show (s.devPending.find? fun p => p.2.loc = l).elim s.dirty
      (fun p => (l, p.2.value) :: s.dirty) = []
    rw [h18]
    simp only [List.find?_nil, Option.elim_none]
    exact h13
  · show s.devPending.filter (fun p => p.2.loc ≠ l) = []
    rw [h18]
    rfl

/-- The spawn of context `2` in domain `0` keeps the reference invariant. -/
theorem pmRefInv_spawn {s : State} (hs : PMRefInv s) :
    PMRefInv (Step.apply s (.spawn 0 2 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  have h02 : (0 : Ctx) ≠ 2 := by decide
  refine ⟨?_, ?_, h3, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  · show upd s.started 2 true 0 = true
    rw [updAtOther _ _ h02]
    exact h1
  · intro c hc
    show upd s.started 2 true c = false
    by_cases hce : c = 2
    · subst hce
      exact absurd rfl hc.2
    · rw [updAtOther _ _ hce]
      exact h2 c hc
  · intro c
    show upd s.dom 2 0 c = 0
    by_cases hce : c = 2
    · subst hce
      rw [updAtSelf]
    · rw [updAtOther _ _ hce]
      exact h4 c
  · intro c
    show upd s.startDom 2 0 c = 0
    by_cases hce : c = 2
    · subst hce
      rw [updAtSelf]
    · rw [updAtOther _ _ hce]
      exact h5 c

/-- The spawn of the context named by a register holding `2` keeps the reference invariant. -/
theorem pmRefInv_spawn_gen {s : State} (hs : PMRefInv s) {t : Nat} (ht : t = 2) :
    PMRefInv (Step.apply s (.spawn 0 t 0)) := by
  subst ht
  exact pmRefInv_spawn hs

/-- The preempt of context `2` by context `0` keeps the reference invariant: context `2`
    ends and every held list stays empty. -/
theorem pmRefInv_preempt {s : State} (hs : PMRefInv s) :
    PMRefInv (Step.apply s (.preempt 0 2 shp)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_, h17, h18⟩
  · intro c hc
    show upd s.ended 2 true c = false
    rw [updAtOther _ _ hc.2]
    exact h3 c hc
  · intro c
    show upd (upd s.held 0 (s.held 0 ++ s.held 2)) 2 [] c = []
    by_cases hc2 : c = 2
    · subst hc2
      rw [updAtSelf]
    · rw [updAtOther _ _ hc2]
      by_cases hc0 : c = 0
      · subst hc0
        rw [updAtSelf, h16 0, h16 2]
        rfl
      · rw [updAtOther _ _ hc0]
        exact h16 c

/-- The end of context `0` keeps the (weakened) reference invariant. -/
theorem pmRefInv_endCtx {s : State} (hs : PMRefInv s) :
    PMRefInv (Step.apply s (.endCtx 0 shp)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hs
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_, h17, h18⟩
  · intro c hc
    show upd s.ended 0 true c = false
    rw [updAtOther _ _ hc.1]
    exact h3 c hc
  · intro c
    show upd s.held 0 [] c = []
    by_cases hc0 : c = 0
    · subst hc0
      rw [updAtSelf]
    · rw [updAtOther _ _ hc0]
      exact h16 c

/-- The context of a step from an invariant state which has started is `0` or `2`. -/
theorem pm_ctx_started {u : CSys} (hu : PmInv u) {c : Ctx} (hst : u.ref.started c = true) :
    c = 0 ∨ c = 2 := by
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · by_cases hc2 : c = 2
    · exact Or.inr hc2
    · have hfalse := hu.1.2.1 c ⟨hc0, hc2⟩
      rw [hfalse] at hst
      cases hst

/-- Context `0` has started in an invariant state. -/
theorem pm_started_zero {u : CSys} (hu : PmInv u) : u.ref.started 0 = true := hu.1.1

/-- Context `0` has not ended in an invariant state at an address before its `stop`. -/
theorem pm_not_ended_zero {u : CSys} (hu : PmInv u) (hpc : (u.ctl 0).pc ≠ 10) :
    u.ref.ended 0 = false := by
  rcases hu.2.2.2.2.2.2.1 with h | h
  · exact h
  · exact absurd h hpc

/-- No context is outside at `p_preempt`. -/
theorem pm_not_outside : ∀ c, (Decl.ofText p_preempt).outside c = false :=
  pPreempt_declAt.1

/-- `p_preempt` is not in a final state from an invariant state in which context `0` has not
    ended: context `0` has started and not ended. -/
theorem pm_not_codeFinalS {u : CSys} (hu : PmInv u) (hended0 : u.ref.ended 0 = false) :
    ¬ CodeFinal (Decl.ofText p_preempt) u := by
  intro hfin
  have hended := hfin 0 (pm_started_zero hu) (pm_not_outside 0)
  rw [hended0] at hended
  cases hended

/-- `p_preempt` is not in a final state from an invariant state in which some context has
    started and not ended. -/
theorem pm_not_codeFinal_of {u : CSys} (hu : PmInv u) {c : Ctx}
    (hst : u.ref.started c = true) (hend : u.ref.ended c = false) :
    ¬ CodeFinal (Decl.ofText p_preempt) u := by
  intro hfin
  have hended := hfin c hst (pm_not_outside c)
  rw [hend] at hended
  cases hended

/-- The steps a classified event at `p_preempt` emits are allowed steps. -/
theorem pm_allowed_emit {u : CSys} {e : Option CEv} (he : PmEvForm u e) :
    ∀ st ∈ CEv.emit e, PmAllowedStep st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -, -, -⟩ |
    ⟨d, cell, w, shp, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨c, m, rfl, hc, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, d, false, rfl, Or.inr rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, cell, w, rfl, Or.inr rfl⟩)))))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, d, false, rfl, Or.inr rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, cell, w, rfl, Or.inr rfl⟩)))))))
  · rcases hst with rfl
    have hc02 : c = 0 ∨ c = 2 := hc
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc02, hl, hp⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, pc, n, cell, w, sc, ds, rfl, hpc⟩)))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cell, w, rfl⟩))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨l, rfl⟩))))))))))))

end Gabbro.Core.Goal.M1
