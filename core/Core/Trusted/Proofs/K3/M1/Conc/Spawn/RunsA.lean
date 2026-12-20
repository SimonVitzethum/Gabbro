module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Code
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Machine-A invariant and allowed steps for `p_spawnjoin` (assignment K3-W6), over the trusted
  elaboration. Context `0` runs `const 1; send; spawn 1; send; join 1; send; jump` into a sending
  tail; context `1` runs the single `stop` at address `8`. The reference invariant keeps every
  domain `0`, no cell, no lock, ticket or handle, every word `0`, and answers only for contexts
  `0` and `1` at label `0`; the control invariant ties context `0`'s register `0` (the value `1`
  after the `const`, on which the spawn and the sends read) and the started/ended state of
  context `1` to its program counter.
-/

/-- The reference invariant of states reachable at `p_spawnjoin`. -/
def SJRefInv (s : State) : Prop :=
  s.started 0 = true ∧ (∀ c, c ≠ 0 ∧ c ≠ 1 → s.started c = false) ∧
  (∀ c, c ≠ 1 → s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ s.asked = [] ∧ s.askedBy = [] ∧ s.prompted = [] ∧ s.dirty = [] ∧
  (∀ lk, s.locks lk = none) ∧ (∀ c lk, s.ticket c lk = none) ∧ (∀ c, s.held c = []) ∧
  (∀ p ∈ s.received, (p.1 = 0 ∨ p.1 = 1) ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.devPending = [] ∧ s.devCache = []

/-- The invariant of control states reachable at `p_spawnjoin`. -/
def SjInv (u : CSys) : Prop :=
  SJRefInv u.ref ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨
    (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 12 ∨
    (u.ctl 0).pc = 13) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 → u.ref.started 1 = false) ∧
  ((u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 →
    u.ref.ended 1 = true) ∧
  ((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨
    (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 → u.ref.started 1 = true) ∧
  (u.ctl 1).pc = 11 ∧ (∀ c, c ≠ 0 ∧ c ≠ 1 → (u.ctl c).pc = 4) ∧
  ∀ c r, (u.ctl c).reg r = (if c = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4 then 1 else 0) ∧
    (u.ctl c).lab r = 0 ∧ (u.ctl c).rel r = false ∧ (u.ctl c).cap r = noCap ∧
    (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []

/-- A reference step of a run at `p_spawnjoin`. -/
def SjAllowedStep (r : Step) : Prop :=
  r = .send 0 ⟨1, 0, 1⟩ 0 false none ∨ r = .spawn 0 1 0 ∨ r = .join 0 1 ∨
  r = .endCtx 1 ∨
  (∃ c d rd, r = .tick c d rd ∧ (c = 0 ∨ c = 1)) ∨
  (∃ c cell w, r = .touch c cell w ∧ (c = 0 ∨ c = 1)) ∨
  (∃ c m, r = .recv c m ∧ (c = 0 ∨ c = 1) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  r = .crash ∨ (∃ l, r = .writeBack l) ∨
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 12 ∨
      pc = 13)) ∨ (c = 1 ∧ pc = 11))) ∨
  (∃ cell w, r = .noise cell w) ∨ (∃ d, r = .resetDev d) ∨ ∃ c d, r = .clockJump c d

/-- An event at `p_spawnjoin`: an instruction act of context `0` (invisible `const`/`jump`, the
    sends, the spawn, the join) or of context `1` (its `stop`), an environment receive, crash or
    write-back, a transient run, or noise. The spawn act also records that context `1` is not yet
    started (the control correlation of `SjInv`). -/
def SjEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 13)) ∨
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d cell w false) ∧
    ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 12)) ∨
  (∃ d cell w, e = some (.act 0 (some (.spawn 0 1 0)) true d cell w false) ∧
    (u.ctl 0).pc = 6 ∧ u.ref.started 1 = false) ∨
  (∃ d cell w, e = some (.act 0 (some (.join 0 1)) true d cell w false) ∧
    (u.ctl 0).pc = 8 ∧ u.ref.ended 1 = true) ∨
  (∃ d cell w, e = some (.act 1 (some (.endCtx 1)) true d cell w false) ∧
    (u.ctl 1).pc = 11) ∨
  (∃ c m, e = some (.env (.recv c m)) ∧ (c = 0 ∨ c = 1) ∧ m.label = 0 ∧
    m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 12 ∨
      pc = 13)) ∨ (c = 1 ∧ pc = 11))) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ (∃ d, e = some (.env (.resetDev d))) ∨
  ∃ c d, e = some (.clockJump c d)

/-- The reference invariant at the start state of `p_spawnjoin`. -/
theorem sjRefInv_init {dom : Ctx → Domain} (hdom : ∀ c, dom c = 0) :
    SJRefInv (State.empty dom none) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains,
    hdurable⟩ := pSpawnJoin_declAt
  refine ⟨rfl, ?_, fun _ _ => rfl, hdom, hdom, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, rfl, rfl⟩
  · intro c hc
    show (decide (c = 0)) = false
    simp only [hc.1, ↓reduceIte]
    rfl
  · intro p hp
    cases hp

/-- The invariant of the start control state of `p_spawnjoin`. -/
theorem sjInv_init : SjInv (codeInit (elaborateText p_spawnjoin)
    (domainsOfText p_spawnjoin) none) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, -⟩ :=
    pSpawnJoin_declAt
  have hpc0 : (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4 := by
    simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
  have hpc1 : (Ctl.init (elaborateText p_spawnjoin) 1).pc = 11 := by
    simp only [Ctl.init, pSpawnJoin_entry_all, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, hpc1, ?_, ?_⟩
  · show SJRefInv (State.empty (domainsOfText p_spawnjoin) none)
    exact sjRefInv_init hdomains
  · refine Or.inl ?_
    exact hpc0
  · intro _
    rfl
  · intro h
    exfalso
    have hpc0' : ((codeInit (elaborateText p_spawnjoin) (domainsOfText p_spawnjoin)
        none).ctl 0).pc = 4 := hpc0
    rw [hpc0'] at h
    rcases h with h | h | h | h <;> omega
  · intro h
    exfalso
    have hpc0' : ((codeInit (elaborateText p_spawnjoin) (domainsOfText p_spawnjoin)
        none).ctl 0).pc = 4 := hpc0
    rw [hpc0'] at h
    rcases h with h | h | h | h | h | h <;> omega
  · intro c hc
    show (Ctl.init (elaborateText p_spawnjoin) c).pc = 4
    simp only [Ctl.init, pSpawnJoin_entry_all, hc.2, ↓reduceIte]
  · intro c r
    have hreg : (Ctl.init (elaborateText p_spawnjoin) c).reg r = 0 := rfl
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    show (0 : Nat) = (if c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_spawnjoin) 0).pc ≠ 4
      then 1 else 0)
    by_cases hcond : c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_spawnjoin) 0).pc ≠ 4
    · exact (hcond.2.2 hpc0).elim
    · simp only [hcond, ↓reduceIte]

/-- A tick keeps the reference invariant. -/
theorem sjRefInv_tick {s : State} (hs : SJRefInv s) (c : Ctx) (d : Nat) (rd : Bool) :
    SJRefInv (Step.apply s (.tick c d rd)) := hs

/-- A transient run keeps the reference invariant. -/
theorem sjRefInv_spec {s : State} (hs : SJRefInv s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    SJRefInv (Step.apply s (.spec c pc n cell w sc ds)) := hs

/-- A receive for context `0` or `1` at label `0` with a word payload keeps the invariant. -/
theorem sjRefInv_recv {s : State} (hs : SJRefInv s) {c : Ctx} (hc : c = 0 ∨ c = 1) {m : Msg}
    (hl : m.label = 0) (hp : m.payload < 2 ^ 64) :
    SJRefInv (Step.apply s (.recv c m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, h16, ?_, h18, h19⟩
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
theorem sjRefInv_crash {s : State} (hs : SJRefInv s) :
    SJRefInv (Step.apply s .crash) := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, -, -, -, -, -, -, -, -, -, -⟩ := hs
  refine ⟨rfl, ?_, fun _ _ => rfl, h5, h5, ?_, fun l => h8 l, h8, h9, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, rfl, rfl⟩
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

/-- A partial reset keeps the reference invariant. -/
theorem sjRefInv_resetDev {s : State} (hs : SJRefInv s) (d : Ctx) :
    SJRefInv (Step.apply s (.resetDev d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, h9, h10, h11, h12, ?_, h14, h15, ?_, h17, rfl, rfl⟩
  · intro l
    show (if (List.range (l + 1)).any (fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false) then 0 else s.word l) = 0
    split
    · rfl
    · exact h7 l
  · intro l
    show (if (List.range (l + 1)).any (fun b => match s.cells b with
        | some cell => decide (s.creator b cell.gen = d ∧ l < b + cell.size)
        | none => false) then 0 else s.durable l) = 0
    split
    · rfl
    · exact h8 l
  · have hd : (Step.apply s (.resetDev d)).dirty =
        s.dirty.filter (fun p => !((List.range (p.1 + 1)).any fun b => match s.cells b with
          | some cell => decide (s.creator b cell.gen = d ∧ p.1 < b + cell.size)
          | none => false)) := rfl
    rw [hd, h13]
    rfl
  · intro c
    by_cases hcd : c = d
    · show (upd s.held d [] c) = []
      rw [hcd, updAtSelf]
    · show (upd s.held d [] c) = []
      rw [updAtOther _ _ hcd]
      exact h16 c

/-- A write-back keeps the reference invariant. -/
theorem sjRefInv_writeBack {s : State} (hs : SJRefInv s) (l : Loc) :
    SJRefInv (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hs
  refine ⟨h1, h2, h3, fun c => h4 c, h5, h6, h7, ?_, h9, h10, h11, h12, ?_, h14, h15, h16, h17, h18, h19⟩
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

/-- The spawn of context `1` in domain `0` keeps the reference invariant. -/
theorem sjRefInv_spawn {s : State} (hs : SJRefInv s) :
    SJRefInv (Step.apply s (.spawn 0 1 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hs
  have h10' : (0 : Ctx) ≠ 1 := Nat.zero_ne_one
  refine ⟨?_, ?_, h3, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  · show upd s.started 1 true 0 = true
    rw [updAtOther _ _ h10']
    exact h1
  · intro c hc
    show upd s.started 1 true c = false
    by_cases hce : c = 1
    · subst hce
      exact absurd rfl hc.2
    · rw [updAtOther _ _ hce]
      exact h2 c hc
  · intro c
    show upd s.dom 1 0 c = 0
    by_cases hce : c = 1
    · subst hce
      rw [updAtSelf]
    · rw [updAtOther _ _ hce]
      exact h4 c
  · intro c
    show upd s.startDom 1 0 c = 0
    by_cases hce : c = 1
    · subst hce
      rw [updAtSelf]
    · rw [updAtOther _ _ hce]
      exact h5 c

/-- The spawn of the context named by a register holding `1` keeps the reference invariant. -/
theorem sjRefInv_spawn_gen {s : State} (hs : SJRefInv s) {t : Nat} (ht : t = 1) :
    SJRefInv (Step.apply s (.spawn 0 t 0)) := by
  subst ht
  exact sjRefInv_spawn hs

/-- The end of context `1` keeps the reference invariant. -/
theorem sjRefInv_endCtx {s : State} (hs : SJRefInv s) :
    SJRefInv (Step.apply s (.endCtx 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := hs
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_, h17, h18, h19⟩
  · intro c hc
    show upd s.ended 1 true c = false
    rw [updAtOther _ _ hc]
    exact h3 c hc
  · intro c
    show upd s.held 1 [] c = []
    by_cases hce : c = 1
    · subst hce
      rw [updAtSelf]
    · rw [updAtOther _ _ hce]
      exact h16 c

/-- The steps a classified event at `p_spawnjoin` emits are allowed steps. -/
theorem sj_allowed_emit {u : CSys} {e : Option CEv} (he : SjEvForm u e) :
    ∀ st ∈ CEv.emit e, SjAllowedStep st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ |
    ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, hc, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, d, false, rfl, Or.inr rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, cell, w, rfl, Or.inr rfl⟩)))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc, hl, hp⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, pc, n, cell, w, sc, ds, rfl, hpc⟩)))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨cell, w, rfl⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨d, rfl⟩)))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨c, d, rfl⟩)))))))))))

/-- The context of a step from an invariant state which has started is `0` or `1`. -/
theorem sj_ctx_started {u : CSys} (hu : SjInv u) {c : Ctx} (hst : u.ref.started c = true) :
    c = 0 ∨ c = 1 := by
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · by_cases hc1 : c = 1
    · exact Or.inr hc1
    · have hfalse := hu.1.2.1 c ⟨hc0, hc1⟩
      rw [hfalse] at hst
      cases hst

/-- Context `0` has started and not ended in an invariant state. -/
theorem sj_started_zero {u : CSys} (hu : SjInv u) : u.ref.started 0 = true := hu.1.1

/-- Context `0` has not ended in an invariant state. -/
theorem sj_not_ended_zero {u : CSys} (hu : SjInv u) : u.ref.ended 0 = false :=
  hu.1.2.2.1 0 Nat.zero_ne_one

/-- No context is outside at `p_spawnjoin`. -/
theorem sj_not_outside : ∀ c, (Decl.ofText p_spawnjoin).outside c = false :=
  pSpawnJoin_declAt.1

/-- `p_spawnjoin` is not in a final state from an invariant state: context `0` has started and not
    ended. -/
theorem sj_not_codeFinal {u : CSys} (hu : SjInv u) :
    ¬ CodeFinal (Decl.ofText p_spawnjoin) u := by
  intro hfin
  have hended := hfin 0 (sj_started_zero hu) (sj_not_outside 0)
  rw [sj_not_ended_zero hu] at hended
  cases hended

end Gabbro.Core.Goal.M1
