module

public import Core.Trusted.Proofs.K3.M1.Inout.MemCode
public import Core.Trusted.Proofs.K3.M1.Inout.RunsA
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A invariant for `p_mem` (assignment K3-W2b): context `0` alone started, at one
  of the eleven body addresses. Register `0` holds the size `512` from the second line,
  register `2` the value `7` from the fifth, register `4` always `0`, register `3`
  `0`, then `7` after the load and `14` after the addition. The `allocS` at the second
  line either succeeds (status register `8` is `1`, handle register `1` holds a writable
  handle of the one live cell: 512 words, label `0`, data kind, total layout, generation
  matching the cell and held by context `0`) or fails (status `0`, empty handle, no cell
  ever created); the branch on the status then goes to the value lines on success and to
  the send loop at the tenth line on failure, where the empty handle is never used. Before
  the allocation no cell is live. The word at the cell base is `0` up to the store and `7`
  from the store on. Every stored word and durable word is `0` or `7`; secret writes never
  occur (the stored label is `0`). The memory shape label is `0` throughout: the size is
  the constant `512` at control label `0`, and nothing is ever freed.
-/

/-- The reference invariant of `p_mem`. -/
def MemRefInv (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.ended c = false) ∧
  (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧ s.durRegion = none ∧
  (∀ l cell, s.cells l = some cell → cell.size = 512 ∧ cell.owner = 0 ∧
    cell.label = 0 ∧ cell.kind = .data ∧ cell.purpose = 0 ∧
    cell.layout = (fun _ => some (0, 1)) ∧ cell.exec = false ∧
    l + 512 ≤ 2 ^ 64 ∧ (cell.state = .live ∨ cell.state = .freed)) ∧
  (∀ l₁ l₂ c₁ c₂, s.cells l₁ = some c₁ → c₁.state = .live → s.cells l₂ = some c₂ →
    c₂.state = .live → l₁ = l₂) ∧
  (∀ l, s.word l = 0 ∨ s.word l = 7) ∧ (∀ l, s.durable l = 0 ∨ s.durable l = 7) ∧
  (∀ p ∈ s.dirty, p.2 = 7) ∧ (∀ p ∈ s.written, p.1 = 0) ∧ s.secretWrites = [] ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  s.prompted = [] ∧ s.asked = [] ∧ s.askedBy = [] ∧ s.marked = [] ∧
  (∀ c, c ≠ 0 → s.held c = []) ∧ (∀ l ∈ s.sinceStart, l + 512 ≤ 2 ^ 64) ∧
  (∀ p ∈ s.bypass, p.1 = 0 ∧ p.2.2.1 ≤ 7) ∧
  (∀ ev ∈ s.events, ev.ctx = 0 ∧ ev.label = 0 ∧ ev.ty = 0 ∧ ev.width = 1 ∧
    ev.value ≤ 7 ∧ ev.loc < 2 ^ 64) ∧
  s.noncesSeen = [] ∧ s.keysUsed = [] ∧ s.keysOnce = [] ∧ s.sharedCells = [] ∧
  s.revoked = [] ∧ s.forced = [] ∧ (∀ l, s.locks l = none) ∧
  (∀ c l, s.ticket c l = none) ∧ (∀ l, s.lockRank l = none) ∧
  (∀ c, s.spawner c = none) ∧ (∀ l g, s.creator l g = 0) ∧ s.devPending = []

/-- The control invariant of context `0` for `p_mem`, apart from the registers and the
    handle correlated with the address in `MemInv`. The open branch labels all carry `0`
    (the branch on the allocation status opens one), and the status register `8` holds
    `0` or `1`. -/
def MemCtlInv (l : Ctl) : Prop :=
  (∀ r, l.lab r = 0) ∧ (∀ r, l.rel r = false) ∧ (∀ r, l.msg r = none) ∧
  (∀ r, l.msgLab r = 0) ∧ (∀ r, l.taken r = 0) ∧ (∀ e ∈ l.ctl, e.1 = 0) ∧
  (∀ r, r ≠ 1 → l.cap r = noCap) ∧ (∀ r, l.capLab r = 0) ∧
  l.reg 4 = 0 ∧ l.reg 1 = 0 ∧
  (∀ r, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 8 → l.reg r = 0) ∧
  (l.reg 8 = 0 ∨ l.reg 8 = 1)

/-- The open-control label of a control whose branch labels are all `0` is `0`. -/
theorem memCtlLab_eq_zero {l : Ctl} (hl : ∀ e ∈ l.ctl, e.1 = 0) : l.ctlLab = 0 := by
  have aux : ∀ (xs : List (Nat × Nat)) (a : Nat), a = 0 → (∀ e ∈ xs, e.1 = 0) →
      xs.foldl (fun acc e => acc ||| e.1) a = 0 := by
    intro xs
    induction xs with
    | nil =>
      intro a ha _
      exact ha
    | cons e xs ih =>
      intro a ha he
      subst ha
      have he0 : e.1 = 0 := he e List.mem_cons_self
      have hz : (0 : Nat) ||| 0 = 0 := joinLabel_zero_zero
      rw [List.foldl_cons, he0, hz]
      exact ih 0 rfl (fun f hf => he f (List.mem_cons_of_mem e hf))
  exact aux l.ctl 0 rfl hl

/-- The invariant of `p_mem` over machine A. From the allocation line the state is
    either on the success path (a live 512-word cell, status `1`) or on the failure
    path (no cell, empty handle, status `0`, at the branch, the failure jump or the
    send loop); the success path never stands at the failure jump. -/
def MemInv (base : Nat) (u : CSys) : Prop :=
  MemRefInv u.ref ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
    (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4 ∨ (u.ctl 0).pc = base + 5 ∨
    (u.ctl 0).pc = base + 6 ∨ (u.ctl 0).pc = base + 7 ∨ (u.ctl 0).pc = base + 8 ∨
    (u.ctl 0).pc = base + 9 ∨ (u.ctl 0).pc = base + 10) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = base ∧ CtlZeroInv (u.ctl c)) ∧
  MemCtlInv (u.ctl 0) ∧
  ((u.ctl 0).pc = base → (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 2 = 0 ∧
    (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∧
  (base + 1 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 512) ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
    (u.ctl 0).pc = base + 3 → (u.ctl 0).reg 2 = 0) ∧
  (base + 5 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ base + 8 → (u.ctl 0).reg 2 = 7) ∧
  ((u.ctl 0).pc ≤ base + 7 → (u.ctl 0).reg 3 = 0) ∧
  ((u.ctl 0).pc = base + 8 → (u.ctl 0).reg 3 = 7) ∧
  (base + 9 ≤ (u.ctl 0).pc → (u.ctl 0).reg 3 = 0 ∨ (u.ctl 0).reg 3 = 14) ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 →
    ∀ l cell, u.ref.cells l = some cell → cell.state = .freed) ∧
  (u.ref.shapeLab = 0 ∧ (base + 2 ≤ (u.ctl 0).pc →
    ((∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
      (∃ cell, u.ref.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
        cell.size = 512) ∧
      (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 ∧ b + 512 ≤ 2 ^ 64 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).pc ≠ base + 3 ∧
      ((u.ctl 0).pc ≤ base + 6 → u.ref.word b = 0) ∧
      (base + 7 ≤ (u.ctl 0).pc → u.ref.word b = 7) ∧
      (base + 9 ≤ (u.ctl 0).pc → (u.ctl 0).reg 3 = 14)) ∨
    ((u.ctl 0).cap 1 = noCap ∧ (u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).reg 2 = 0 ∧
      (u.ctl 0).reg 3 = 0 ∧
      (∀ l cell, u.ref.cells l = some cell → cell.state = .freed) ∧
      ((u.ctl 0).pc = base + 2 ∨ (u.ctl 0).pc = base + 3 ∨
        (u.ctl 0).pc = base + 9 ∨ (u.ctl 0).pc = base + 10)))))

/-- The reference invariant at the start of `p_mem`. -/
theorem memRefInv_init {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) : MemRefInv (M.start txt) := by
  refine ⟨fun c => rfl, fun c => rfl, fun c => F.domainsF c, fun c => F.domainsF c,
    F.durableF, ?_, ?_, fun l => Or.inl rfl, fun l => Or.inl rfl, ?_, ?_, rfl, ?_,
    rfl, rfl, rfl, rfl, fun c _ => rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    fun l => rfl, fun c l => rfl, fun l => rfl, fun c => rfl, fun l g => rfl, rfl⟩
  · intro l cell hl
    cases hl
  · intro l₁ l₂ c₁ c₂ h1 _ h2 _
    rw [show M.start txt = State.empty (M.initDom txt) (durableOfText txt) from rfl] at h1 h2
    cases h1
  · intro p hp
    cases hp
  · intro p hp
    cases hp
  · intro p hp
    cases hp
  · intro l hl
    cases hl
  · intro p hp
    cases hp
  · intro ev hev
    cases hev

/-- The start state of `p_mem` keeps the invariant. -/
theorem memInv_init {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) : MemInv base (M.init txt) := by
  have hpcinit : ((M.init txt).ctl 0).pc = base := F.entryEq 0
  refine ⟨memRefInv_init F, Or.inl hpcinit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _
    refine ⟨?_, ctlZeroInv_init⟩
    show (Ctl.init (M.code txt) c).pc = base
    simp only [Ctl.init, F.entryEq c]
  · refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun e he => (List.not_mem_nil he).elim, fun r _ => rfl, fun _ => rfl, rfl, rfl,
      ⟨fun r _ _ _ _ _ _ => rfl, Or.inl rfl⟩⟩
  · intro _
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hle
    rw [hpcinit] at hle
    omega
  · intro _
    rfl
  · intro hle
    obtain ⟨hle1, -⟩ := hle
    rw [hpcinit] at hle1
    omega
  · intro _
    rfl
  · intro hle
    rw [hpcinit] at hle
    omega
  · intro hle
    rw [hpcinit] at hle
    omega
  · intro hpc l cell hl
    have hnone : ((M.init txt).ref).cells l = none := rfl
    rw [hnone] at hl
    cases hl
  · refine ⟨rfl, ?_⟩
    intro hle
    rw [hpcinit] at hle
    omega

/-- The context starting in an invariant state of `p_mem` is `0`. -/
theorem mem_ctx_eq_zero {base : Nat} {u : CSys} (hu : MemInv base u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A tick keeps the reference invariant of `p_mem`. -/
theorem memRefInv_tick {s : State} (hs : MemRefInv s) (c : Ctx) (d : Nat) (rd : Bool) :
    MemRefInv (Step.apply s (.tick c d rd)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

/-- A transient run keeps the reference invariant of `p_mem`. -/
theorem memRefInv_spec {s : State} (hs : MemRefInv s) (c : Ctx) (pc n cell w : Nat)
    (sc : List TChoice) (ds : Nat) :
    MemRefInv (Step.apply s (.spec c pc n cell w sc ds)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

/-- A receive of context `0` at label `0` with a word payload keeps the reference
    invariant of `p_mem` (no question was asked, so nothing is prompted). -/
theorem memRefInv_recv {s : State} (hs : MemRefInv s) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    MemRefInv (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, ?_, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
  · intro p hpmem
    change p ∈ s.received ++ [(0, m)] at hpmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpmem
    rcases hpmem with hp' | rfl
    · exact h13 p hp'
    · exact ⟨rfl, hl, hp⟩
  · show (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted) = []
    rw [h16]
    simp only [List.not_mem_nil, ↓reduceIte]
    exact h14

/-- A crash keeps the reference invariant of `p_mem`, with every cell freed. -/
theorem memRefInv_crash {s : State} (hs : MemRefInv s) :
    MemRefInv (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  refine ⟨fun c => rfl, fun c => rfl, fun c => h4 c, h4, h5, ?_, ?_, h9, h9, ?_, ?_,
    ?_, ?_, rfl, rfl, rfl, rfl, fun c _ => rfl, ?_, h20, h21, h22, h23, h24, h25,
    h26, rfl, fun l => rfl, fun c l => rfl, h30, fun c => rfl, h32, rfl⟩
  · intro l cell hl
    change (s.cells l).map (fun cell => { cell with state := CellState.freed }) =
      some cell at hl
    cases hcl : s.cells l with
    | none =>
      simp only [hcl, Option.map_none] at hl
      cases hl
    | some cell0 =>
      simp only [hcl, Option.map_some, Option.some_inj] at hl
      subst hl
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, -⟩ := h6 l cell0 hcl
      exact ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, Or.inr rfl⟩
  · intro l₁ l₂ c₁ c₂ h1 hc1 h2 hc2
    change (s.cells l₁).map (fun cell => { cell with state := CellState.freed }) =
      some c₁ at h1
    cases hcl : s.cells l₁ with
    | none =>
      simp only [hcl, Option.map_none] at h1
      cases h1
    | some cell0 =>
      simp only [hcl, Option.map_some, Option.some_inj] at h1
      subst h1
      cases hc1
  · intro p hp
    cases hp
  · intro p hp
    have hmem := List.mem_filter.mp hp
    have h2 : s.inDurable p.2 = true := hmem.2
    have hfalse : s.inDurable p.2 = false := by
      simp only [State.inDurable, h5]
    rw [hfalse] at h2
    cases h2
  · show s.secretWrites.filter (fun w => s.inDurable w.2.1) = []
    simp only [h12, List.filter_nil]
  · intro p hp
    cases hp
  · intro l hl
    cases hl

/-- A write-back keeps the reference invariant of `p_mem`. -/
theorem memRefInv_writeBack {s : State} (hs : MemRefInv s) (l : Loc) :
    MemRefInv (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
  · intro x
    show upd s.durable l (s.word l) x = 0 ∨ upd s.durable l (s.word l) x = 7
    by_cases hx : x = l
    · rw [hx, updAtSelf]
      exact h8 l
    · rw [updAtOther _ _ hx]
      exact h9 x
  · intro p hp
    exact h10 p (List.mem_filter.mp hp).1

/-- A drain keeps the reference invariant of `p_mem`: no device write is pending, so the
    word, the bypass list and the pending list are unchanged. -/
theorem memRefInv_drainDev {s : State} (hs : MemRefInv s) (l : Loc) :
    MemRefInv (Step.apply s (.drainDev l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, ?_, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, ?_, fun ev hev => h21 ev (by
      have hevents : (Step.apply s (.drainDev l)).events = s.events := by
        show ((s.devPending.find? fun p => p.2.loc = l).elim s.events
          (fun p => s.events ++ [{p.2 with loc := l, ctx := p.1, rf := none}])) = s.events
        rw [h33]
        rfl
      rwa [hevents] at hev), h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, ?_⟩
  · intro x
    show (if x = l then ((s.devPending.find? fun p => p.2.loc = l).elim (s.word x)
      (fun p => p.2.value)) else s.word x) = 0 ∨
      (if x = l then ((s.devPending.find? fun p => p.2.loc = l).elim (s.word x)
      (fun p => p.2.value)) else s.word x) = 7
    split
    · rw [h33]
      simp only [List.find?_nil, Option.elim_none]
      exact h8 x
    · exact h8 x
  · intro p hp
    have hp' : p ∈ (s.devPending.find? fun p => p.2.loc = l).elim s.dirty
        (fun p => (l, p.2.value) :: s.dirty) := hp
    rw [h33] at hp'
    simp only [List.find?_nil, Option.elim_none] at hp'
    exact h10 p hp'
  · intro p hp
    have hbyp : (Step.apply s (.drainDev l)).bypass = s.bypass := by
      show ((s.devPending.find? fun p => p.2.loc = l).elim s.bypass
        (fun p => (p.1, l, s.word l, false) :: s.bypass)) = s.bypass
      rw [h33]
      rfl
    rw [hbyp] at hp
    exact h20 p hp
  · show s.devPending.filter (fun p => p.2.loc ≠ l) = []
    rw [h33]
    rfl

/-- An outside step at `p_mem` is a receive of context `0` at label `0`, a crash, a
    write-back, or a drain. -/
theorem outsideStep_mem_class {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) {s : State}
    (hs : MemRefInv s) {r : Step}
    (hOut : OutsideStep (M.decl txt) h h.confined h.faults h.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    (∃ l, r = .writeBack l) ∨ ∃ l, r = .drainDev l := by
  cases r <;> simp only [OutsideStep, F.outsideF, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [F.qlabelF] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- The steps a classified event of `p_mem` emits are allowed steps. -/
def AllowedStepMem (r : Step) : Prop :=
  (∃ b d shp, r = .alloc 0 b 512 0 .data 0 d (fun _ => some (0, 1)) false shp ∧
    b + 512 ≤ 2 ^ 64) ∨
  (∃ b g d, r = .access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d) ∨
  (∃ b g d rf, r = .access 0 ⟨b, g, true⟩ ⟨0, .read, b, .sc, 7, rf, 1, 0, 0⟩ none d) ∨
  (∃ d _rd, r = .tick 0 d _rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨
  r = .send 0 ⟨512, 0, 512⟩ 0 false none ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨
  (∃ d, r = .allocFail 0 512 0 .data 0 d (fun _ => some (0, 1)) false) ∨
  ∃ l, r = .drainDev l

/-- An event of a step of `p_mem`. -/
def MemEvForm (base : Nat) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base) ∨
  (∃ b d shp cell w, e = some (.act 0 (some (.alloc 0 b 512 0 .data 0 d
      (fun _ => some (0, 1)) false shp)) false d cell w false) ∧
    (u.ctl 0).pc = base + 1 ∧ b + 512 ≤ 2 ^ 64) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 2) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 3) ∨
  (∃ b g d cell w, e = some (.act 0 (some (.access 0 ⟨b, g, true⟩
      ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) true d cell w false) ∧
    (u.ctl 0).pc = base + 6 ∧ (u.ctl 0).cap 1 = ⟨b, g, true⟩) ∨
  (∃ b g d cell w, e = some (.act 0 (some (.access 0 ⟨b, g, true⟩
      ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) true d cell w false) ∧
    (u.ctl 0).pc = base + 7 ∧ (u.ctl 0).cap 1 = ⟨b, g, true⟩) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 8) ∨
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none))
      true d cell w false) ∧ (u.ctl 0).pc = base + 9) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 10) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4 ∨
      pc = base + 5 ∨ pc = base + 6 ∨ pc = base + 7 ∨ pc = base + 8 ∨
      pc = base + 9 ∨ pc = base + 10)) ∨
  (∃ cell w, e = some (.noise cell w)) ∨
  (∃ d cell w, e = some (.act 0 (some (.allocFail 0 512 0 .data 0 d
      (fun _ => some (0, 1)) false)) false d cell w false) ∧
    (u.ctl 0).pc = base + 1) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 4) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    (u.ctl 0).pc = base + 5) ∨
  ∃ l, e = some (.env (.drainDev l))

/-- The steps a classified event emits are allowed steps. -/
theorem allowed_emit_mem {base : Nat} {u : CSys} {e : Option CEv}
    (he : @MemEvForm base u e) :
    ∀ st ∈ CEv.emit e, AllowedStepMem st := by
  intro st hst
  rcases he with ⟨d, cell, w, rfl, -⟩ | ⟨b, d, shp, cell, w, rfl, -, hb⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨b, g, d, cell, w, rfl, -, -⟩ |
    ⟨b, g, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨l, rfl⟩ <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨b, d, shp, rfl, hb⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨b, g, d, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨b, g, d, readsFrom u.ref b, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rfl⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, false, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨l, rfl⟩)))))))))))

/-- Closing the branches of an invariant control of `p_mem` keeps the invariant. -/
theorem memCtlInv_atJoin {l : Ctl} (hl : MemCtlInv l) (code : Code) :
    MemCtlInv (l.atJoin code) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hl
  have haj := RefAB.ctl_atJoin_fields_gen code (l := l)
  refine ⟨fun r => by rw [haj.2.2.1 r]; exact h1 r,
    fun r => by rw [haj.2.2.2.2.2.1 r]; exact h2 r,
    fun r => by rw [haj.2.2.2.2.1 r]; exact h3 r, h4, h5,
    fun e he => h6 e (List.mem_filter.mp he).1,
    fun r hr => by rw [haj.2.2.2.1 r]; exact h7 r hr,
    h8,
    by rw [haj.2.1 4]; exact h9, by rw [haj.2.1 1]; exact h10,
    ⟨fun r hr1 hr2 hr3 hr4 hr5 hr6 => by rw [haj.2.1 r]; exact h11.1 r hr1 hr2 hr3 hr4 hr5 hr6,
    by rw [haj.2.1 8]; exact h11.2⟩⟩

end Gabbro.Core.Goal.M1.Inout
