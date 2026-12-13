module

public import Core.Trusted.Proofs.K3.Model

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A classification for `p0` (assignment K3-A2, part 1): every state reachable from the
  start of `M0` at `p0` keeps context `0` alone started and unended, at program counter `0` or
  `1`, with every register empty and zero; every step of `CStep (M0.code p0) (M0.decl p0) h`
  from such a state (faults and cpu faults off) is a send, a jump, an environment receive,
  crash or write-back, a transient run, or noise -- no glitch, fault, outside access,
  allocation, grant or share. The step classification (`cstep_p0_class`) is kept as its own
  lemma, and the reachable-state classification (`a_class`) is proved from it by induction on
  `ReachesBy`, so that later changes to the goal's step or unit notions touch these two lemmas
  only.
-/

/-- The declarations of `p0` at `M0.decl p0`, in the fields the A classification reads. -/
theorem p0_declAt : (∀ c, (M0.decl p0).outside c = false) ∧
    (∀ q, (M0.decl p0).qlabel q = 0) ∧ (∀ ch, (M0.decl p0).protocol ch = none) ∧
    (∀ c, (M0.decl p0).reach c = none) ∧ (∀ d, (M0.decl p0).budget d = none) ∧
    (∀ d, (M0.decl p0).memLimit d = none) ∧ (∀ l, (M0.decl p0).holdLimit l = none) ∧
    (∀ w, (M0.decl p0).recover w = true) ∧ (M0.decl p0).constDuration = none ∧
    (∀ c, domainsOfText p0 c = 0) ∧ durableOfText p0 = none := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, hconst,
    hrecover, -, -, -, hdurable, hdomains, -⟩ := p0_decl
  exact ⟨ho, hq, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, hdomains, hdurable⟩

/-- Row `7` and row `3`, the rows of `p0`, hold only of fault-free hardware: a hardware choice
    satisfying the selected rows of `p0` has no memory faults and no cpu faults. -/
theorem p0_rowsHold_faultfree {h : Hw} (hr : M0.rowsHold p0 h) :
    h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h := hr.1 7 (by rw [p0_rowsOf]; exact List.mem_cons_self _ _)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

/-- The invariant of the states reachable at `p0`: only context `0` is started, no context has
    ended, every domain is `0`, no cell exists, every word and durable word is `0`, nothing is
    asked, prompted or dirty, every received answer is one for context `0` at label `0` with a
    word payload, context `0` stands at `0` or `1` and every other context at its entry `0`,
    and every control register is empty and zero with no branch label open. -/
def P0Inv (u : CSys) : Prop :=
  (∀ c, u.ref.started c = decide (c = 0)) ∧ (∀ c, u.ref.ended c = false) ∧
  (∀ c, u.ref.dom c = 0) ∧ (∀ c, u.ref.startDom c = 0) ∧
  (∀ l, u.ref.cells l = none) ∧ (∀ l, u.ref.word l = 0) ∧ (∀ l, u.ref.durable l = 0) ∧
  u.ref.durRegion = none ∧ u.ref.asked = [] ∧ u.ref.askedBy = [] ∧ u.ref.prompted = [] ∧
  u.ref.dirty = [] ∧
  (∀ p ∈ u.ref.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64) ∧
  ((u.ctl 0).pc = 0 ∨ (u.ctl 0).pc = 1) ∧ (∀ c, c ≠ 0 → (u.ctl c).pc = 0) ∧
  (∀ c r, (u.ctl c).reg r = 0 ∧ (u.ctl c).lab r = 0 ∧ (u.ctl c).rel r = false ∧
    (u.ctl c).cap r = noCap ∧ (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧
    (u.ctl c).msgLab r = 0 ∧ (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = [])

/-- A reference step of a run at `p0`: the send of context `0` (question, label and payload `0`,
    channel `0`, no release, no authority), its tick or touch, a receive of context `0` at
    label `0` with a word payload, a crash, a write-back, a transient run of context `0`, or
    noise. -/
def AllowedStep (r : Step) : Prop :=
  r = .send 0 ⟨0, 0, 0⟩ 0 false none ∨ (∃ d, r = .tick 0 d) ∨
  (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨ (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  ∃ cell w, r = .noise cell w

/-- An event of a step at `p0`: the send or jump of context `0`, an environment receive of
    context `0` at label `0` with a word payload, a crash, a write-back, a transient run of
    context `0` standing at `0` or `1`, or noise. -/
def P0EvForm (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w)) ∨
  (∃ d cell w, e = some (.act 0 none false d cell w)) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧ (pc = 0 ∨ pc = 1)) ∨
  ∃ cell w, e = some (.noise cell w)

/-- Function update at its own point. -/
theorem updAtSelf {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by
  simp only [upd, ↓reduceIte]

/-- Function update away from its point. -/
theorem updAtOther {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by
  simp only [upd, h, ↓reduceIte]

/-- Closing the branch labels of a control with none open changes no field but the (empty)
    branch list. -/
theorem ctl_atJoin_fields {l : Ctl} (hl : l.ctl = []) (code : Code) :
    (l.atJoin code).pc = l.pc ∧ (∀ r, (l.atJoin code).reg r = l.reg r) ∧
    (∀ r, (l.atJoin code).lab r = l.lab r) ∧ (∀ r, (l.atJoin code).rel r = l.rel r) ∧
    (∀ r, (l.atJoin code).cap r = l.cap r) ∧ (∀ r, (l.atJoin code).msg r = l.msg r) ∧
    (l.atJoin code).ctl = [] := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  simp only [Ctl.atJoin, hl, List.filter_nil]

/-- Joining the label `0` changes nothing. -/
theorem joinLabel_zero_zero : joinLabel 0 0 = 0 := by
  simp only [joinLabel, Nat.or_zero]

/-- The start state of `M0` at `p0` keeps the invariant. -/
theorem p0Inv_init : P0Inv (M0.init p0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hdurable, hdomains⟩ := p0_declAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_, ?_, ?_⟩
  · intro c
    rfl
  · intro c
    rfl
  · intro c
    show domainsOfText p0 c = 0
    exact hdomains c
  · intro c
    show domainsOfText p0 c = 0
    exact hdomains c
  · intro l
    rfl
  · intro l
    rfl
  · intro l
    rfl
  · show durableOfText p0 = none
    exact hdurable
  · rfl
  · rfl
  · rfl
  · rfl
  · intro p hp
    simp only [List.not_mem_nil] at hp
    cases hp
  · show (Ctl.init (M0.code p0) 0).pc = 0
    simp only [Ctl.init, p0_code_entry]
  · intro c _
    show (Ctl.init (M0.code p0) c).pc = 0
    simp only [Ctl.init, p0_code_entry]
  · intro c r
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The context of a step from an invariant state which has started is `0`. -/
theorem p0_ctx_eq_zero {u : CSys} (hu : P0Inv u) {c : Ctx} (hst : u.ref.started c = true) :
    c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

end Gabbro.Core.Goal
