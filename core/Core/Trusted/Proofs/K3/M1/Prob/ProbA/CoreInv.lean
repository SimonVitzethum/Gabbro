module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.ExpOf
public import Core.Trusted.Proofs.K3.M1.Programs2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The reference-state core shared by the classifications of the probabilistic
  programs: only context `0` runs, in domain `0`, with no cell, no lock, no
  ticket, no held handle and all words zero; every received answer is at label
  `0` with a word payload. The programs use no allocation, access, lock,
  clock, crypto or share instruction, so the core is preserved by every step
  they and the outside can take (a fault is excluded by the hardware).
-/

/-- The reference core of the states the probabilistic programs reach. -/
def RefCore (s : State) : Prop :=
  (∀ c, s.started c = decide (c = 0)) ∧ (∀ c, s.dom c = 0) ∧ (∀ c, s.startDom c = 0) ∧
  (∀ l, s.cells l = none) ∧ (∀ l, s.word l = 0) ∧ (∀ l, s.durable l = 0) ∧
  s.durRegion = none ∧ (∀ l, s.locks l = none) ∧ (∀ c l, s.ticket c l = none) ∧
  (∀ c, s.held c = []) ∧ s.written = [] ∧ s.dirty = [] ∧ s.secretWrites = [] ∧
  (∀ l, s.serving l = 0) ∧ (∀ l, s.nextTicket l = 0) ∧ s.marked = [] ∧
  (∀ p ∈ s.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  (∀ p ∈ s.prompted, p.1 = 0) ∧ (∀ p ∈ s.askedBy, p.1 = 0) ∧ s.devPending = []

/-- A context that has started in a core state is context `0`. -/
theorem started_eq_zero_core {s : State} (hs : RefCore s) {c : Ctx}
    (hst : s.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hs.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- A state that is not final: context `0` has started and not ended. -/
theorem not_codeFinal_core {decl : Decl} {u : CSys} (hst : u.ref.started 0 = true)
    (hend : u.ref.ended 0 = false) (hout : decl.outside 0 = false) :
    ¬ CodeFinal decl u := by
  intro hfin
  have h := hfin 0 hst hout
  rw [hend] at h
  cases h

/-- Charging time keeps the core. -/
theorem refCore_tick {s : State} (hs : RefCore s) (c : Ctx) (d : Nat) (rd : Bool) :
    RefCore (Step.apply s (.tick c d rd)) :=
  hs

/-- A transient run keeps the core. -/
theorem refCore_spec {s : State} (hs : RefCore s) (c : Ctx) (pc n cell w ds : Nat)
    (sc : List TChoice) :
    RefCore (Step.apply s (.spec c pc n cell w sc ds)) :=
  hs

/-- A send keeps the core. -/
theorem refCore_send_apply {s : State} (hs : RefCore s) (c : Ctx) (m : Msg) (ch : Nat)
    (rel : Bool) (a : Option Msg) :
    RefCore (Step.apply s (.send c m ch rel a)) :=
  hs

/-- Asking keeps the core: the asked-by list gains the asking context `0`. -/
theorem refCore_ask {s : State} (hs : RefCore s) (q : Nat) :
    RefCore (Step.apply s (.ask 0 q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, ?_, h20⟩
  intro p hp
  change p ∈ s.askedBy ++ [(0, q)] at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl
  · exact h19 p hp
  · rfl

/-- Ending a context keeps the core: its held handles become empty. -/
theorem refCore_endCtx {s : State} (hs : RefCore s) (c : Ctx) :
    RefCore (Step.apply s (.endCtx c shp)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  intro x
  change upd s.held c [] x = []
  by_cases hx : x = c
  · rw [hx, updAtSelf]
  · rw [updAtOther _ _ hx]
    exact h10 x

/-- Receiving an answer at label `0` with a word payload keeps the core. -/
theorem refCore_recv {s : State} (hs : RefCore s) {m : Msg} (hl : m.label = 0)
    (hp : m.payload < 2 ^ 64) :
    RefCore (Step.apply s (.recv 0 m)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_, ?_, h19, h20⟩
  · intro p hp
    change p ∈ s.received ++ [(0, m)] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl
    · exact h17 p hp
    · exact ⟨rfl, hl, hp⟩
  · intro p hp
    change p ∈ (if (0, m.qid) ∈ s.askedBy then s.prompted ++ [(0, m)] else s.prompted) at hp
    by_cases hmem : (0, m.qid) ∈ s.askedBy
    · rw [if_pos hmem] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl
      · exact h18 p hp
      · rfl
    · rw [if_neg hmem] at hp
      exact h18 p hp

/-- A write-back keeps the core: the word written back is `0`. -/
theorem refCore_writeBack {s : State} (hs : RefCore s) (l : Loc) :
    RefCore (Step.apply s (.writeBack l)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hs
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, ?_, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · intro x
    change upd s.durable l (s.word l) x = 0
    by_cases hx : x = l
    · rw [hx, updAtSelf]
      exact h5 l
    · rw [updAtOther _ _ hx]
      exact h6 x
  · change s.dirty.filter (fun p => !decide (p.1 = l)) = []
    rw [h12]
    rfl

/-- A crash keeps the core and restarts it. -/
theorem refCore_crash {s : State} (hs : RefCore s) :
    RefCore (Step.apply s .crash) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hs
  refine ⟨fun c => rfl, h3, h3, ?_, h6, h6, h7, fun l => rfl, fun c l => rfl, fun c => rfl, ?_, rfl,
    ?_, h15, h15, rfl, ?_, ?_, ?_, rfl⟩
  · intro l
    show (s.cells l).map (fun cell : Cell => { cell with state := CellState.freed }) = none
    rw [h4 l]
    rfl
  · show s.written.filter (fun p => s.inDurable p.2) = []
    rw [h11]
    rfl
  · show s.secretWrites.filter (fun w => s.inDurable w.2.1) = []
    rw [h13]
    rfl
  · intro p hp
    cases hp
  · intro p hp
    cases hp
  · intro p hp
    cases hp

/-- The reference state after an acting step of the probabilistic programs keeps the core:
    an ask, a send, an end or no reference step, then the tick. -/
theorem refCore_actRef {s : State} (hs : RefCore s) {r : Option Step}
    (hr : r = none ∨ (∃ q, r = some (.ask 0 q)) ∨
      (∃ m ch rel a, r = some (.send 0 m ch rel a)) ∨ (∃ shp, r = some (.endCtx 0 shp)))
    (c : Ctx) (d : Nat) (rd : Bool) :
    RefCore (Step.apply (applyOpt s r) (.tick c d rd)) := by
  rcases hr with rfl | ⟨q, rfl⟩ | ⟨m, ch, rel, a, rfl⟩ | ⟨_shp, rfl⟩
  · exact refCore_tick hs c d rd
  · exact refCore_tick (refCore_ask hs q) c d rd
  · exact refCore_tick (refCore_send_apply hs 0 m ch rel a) c d rd
  · exact refCore_tick (refCore_endCtx hs 0) c d rd

/-- The newest answer to a question is one that arrived. -/
theorem newestReceived_some_mem {s : State} {c : Ctx} {q : Nat} {m : Msg}
    (h : newestReceived s c q = some m) : (c, m) ∈ s.received ∧ m.qid = q := by
  simp only [newestReceived, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, hpm⟩ := h
  have hmem : p ∈ s.received.filter (fun p => decide (p.1 = c ∧ p.2.qid = q)) := by
    have hlast : ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = q)).getLast?) = some p := hp
    exact List.mem_of_getLast? hlast
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨hmem1, hm1, hm2⟩ := hmem
  have hpeq : p = (c, m) := by
    rw [← hpm]
    exact Prod.ext hm1 rfl
  exact ⟨by rw [← hpeq]; exact hmem1, by rw [← hpm]; exact hm2⟩

/-- After an answer arrives, it is the newest answer to its question. -/
theorem newestReceived_recv {s : State} {c : Ctx} {m : Msg} :
    newestReceived (Step.apply s (.recv c m)) c m.qid = some m := by
  simp only [newestReceived]
  change ((s.received ++ [(c, m)]).filter
    (fun p => decide (p.1 = c ∧ p.2.qid = m.qid))).getLast?.map Prod.snd = some m
  rw [List.filter_append]
  have hpc : (fun p => decide (p.1 = c ∧ p.2.qid = m.qid)) (c, m) = true := by
    show decide (c = c ∧ m.qid = m.qid) = true
    rw [decide_eq_true_eq]
    exact ⟨rfl, rfl⟩
  have hf1 : ([(c, m)]).filter (fun p => decide (p.1 = c ∧ p.2.qid = m.qid)) = [(c, m)] := by
    rw [List.filter_cons_of_pos]
    · simp only [List.filter_nil, List.cons_append, List.append_nil]
    · exact hpc
  rw [hf1]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some]

/-- The core at the start state of a program with no domain and no durable region. -/
theorem refCore_init {code : Code} :
    RefCore (codeInit code (fun _ => 0)).ref := by
  refine ⟨fun c => rfl, fun c => rfl, fun c => rfl, fun l => rfl, fun l => rfl, fun l => rfl,
    rfl, fun l => rfl, fun c l => rfl, fun c => rfl, rfl, rfl, rfl, fun l => rfl, fun l => rfl,
    rfl, ?_, ?_, ?_, rfl⟩ <;> intro p hp <;> cases hp

end Gabbro.Core.Goal.M1
