module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.RaceSteps
public import Core.Trusted.Proofs.Ref.Owed
public import Core.Trusted.Proofs.Properties
public import Core.Trusted.Proofs.RunGuarantees
public import Core.Trusted.Proofs.Memory.Bytes
import Mathlib.Tactic.IntervalCases

/-!
  The pinned positive witnesses for the reference machine: one non-empty run satisfies the
  trace guarantees together for a non-trivial declaration (recovery at word `0`, memory limit
  64, hold limit 1000), with a crash and, in `NonEmpty2`, a lock cycle.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem allSteps_singleton_of {P : State → Step → Prop} (s : State) (t : Step)
    (hPt : P s t) : AllSteps s [t] P := by
  intro k st hk
  cases k with
  | zero =>
      change some t = some st at hk
      cases hk
      exact hPt
  | succ k =>
      change none = some st at hk
      cases hk

theorem allSteps_double_of {P : State → Step → Prop} (s : State) (t₁ t₂ : Step)
    (h1 : P s t₁) (h2 : P (s.after [t₁]) t₂) : AllSteps s [t₁, t₂] P := by
  intro k st hk
  cases k with
  | zero =>
      change some t₁ = some st at hk
      cases hk
      exact h1
  | succ k =>
      cases k with
      | zero =>
          change some t₂ = some st at hk
          cases hk
          exact h2
      | succ k =>
          change none = some st at hk
          cases hk

/-- Every step of a cons run satisfies `P` when its head does and the tail does in the state after it. -/
theorem allSteps_cons_of {P : State → Step → Prop} {s : State} {t : Step} {rest : Run}
    (h1 : P s t) (h2 : AllSteps (t.apply s) rest P) : AllSteps s (t :: rest) P := by
  intro k st hk
  cases k with
  | zero =>
      change some t = some st at hk
      cases hk
      exact h1
  | succ k =>
      exact h2 k st hk


/-- Declarations that ask for nothing: no budget, no memory limit, every clause and the recovery invariant
    true, no outside party. -/
def trivialDecl : Decl :=
  { channel := fun _ => some (1, 0), constDuration := some 7, budget := fun _ => none, memLimit := fun _ => none, holdLimit := fun _ => none,
    recover := fun _ => true, outside := fun _ => false, clearance := fun _ => 0,
    release := fun _ _ => false,
    level := fun _ => 0, deterministic := false,
    items := fun _ => false, random := fun _ => [], ends := [], terminates := fun _ => false, expected := fun _ => none,
    privacy := fun _ => none, guess := fun _ => none, protocol := fun _ => none, share := fun _ => none, session := fun _ => none, reach := fun _ => none, faults := none }

theorem boundsMet_trivial {init : State} {run : Run} : BoundsMet trivialDecl init run := by
  intro k st _
  refine ⟨fun d lim hlim => ?_, fun l lim c rank hlim => ?_, fun c d _shp _ l lim rank hlim => ?_⟩
  · cases hlim
  · cases hlim
  · cases hlim

/-- The pinned declaration of the positive witnesses: recovery at word `0`, a memory limit of 64 words and a hold limit of 1000. -/
def pinnedDecl : Decl :=
  { { { trivialDecl with recover := fun img => decide (img 0 = 0) } with memLimit := fun _ => some 64 } with
    holdLimit := fun _ => some 1000 }

/-- A state whose cells created in this start are only at word `1` and at most one word large lives within 64 words in domain `0`. -/
theorem liveWithin64_of_le_one {s : State}
    (hbase : ∀ b ∈ s.sinceStart, b = 1)
    (hsize : ∀ b ∈ s.sinceStart, ∀ cell, s.cells b = some cell → cell.size ≤ 1) :
    ∀ d, LiveWithin s d 64 := by
  intro d bs hnd hmem
  have hsub : ∀ b ∈ bs, b = 1 := fun b hb => hbase b (hmem b hb).1
  have hlen : bs.length ≤ 1 := by
    cases bs with
    | nil => exact Nat.zero_le 1
    | cons b bs' =>
        cases bs' with
        | nil => exact Nat.le_refl 1
        | cons c bs'' =>
            exfalso
            have hb : b = 1 := hsub b List.mem_cons_self
            have hc : c = 1 := hsub c (List.mem_cons_of_mem b List.mem_cons_self)
            have hbc : b ≠ c := by
              intro hbcEq
              apply (List.nodup_cons.mp hnd).1
              rw [hbcEq]
              exact List.mem_cons_self
            exact hbc (by rw [hb, hc])
  have hterm : ∀ b ∈ bs, ((s.cells b).elim 0 Cell.size) ≤ 1 := by
    intro b hb
    obtain ⟨_, cell, hcell, _⟩ := hmem b hb
    rw [hcell]
    exact hsize b (hmem b hb).1 cell hcell
  have hsumAux : ∀ l : List Nat, (∀ b ∈ l, ((s.cells b).elim 0 Cell.size) ≤ 1) →
      (l.map fun b => (s.cells b).elim 0 Cell.size).sum ≤ l.length := by
    intro l hl
    induction l with
    | nil => exact Nat.le_refl 0
    | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hb1 := hl b List.mem_cons_self
        have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem b hx))
        omega
  have hsum := hsumAux bs hterm
  omega

/-- `boundsMetAt` for the pinned declaration at a step whose post-state lives within 64 words, never holds a lock past 1000, and is no domain switch. -/
theorem boundsMetAt_pinned {s : State} {r : Step}
    (hmem : ∀ d, LiveWithin (r.apply s) d 64)
    (hhold : ∀ l c rank, (r.apply s).locks l = some (c, rank) →
      (r.apply s).archElapsed ((r.apply s).dom c) - (r.apply s).acquiredAt l ≤ 1000 ∧
        (r.apply s).archElapsed ((r.apply s).acquiredDom l) - (r.apply s).acquiredAt l ≤ 1000)
    (hswitch : ∀ c d shp, r ≠ .switchDomain c d shp) :
    boundsMetAt pinnedDecl s r := by
  refine ⟨fun d lim hlim => ?_, fun l lim c rank hlim hl => ?_, fun c d hr => ?_⟩
  · have hlim64 : lim = 64 := by
      have h : (some 64 : Option Nat) = some lim := hlim
      cases h
      rfl
    subst hlim64
    exact hmem d
  · have hlim1000 : lim = 1000 := by
      have h : (some 1000 : Option Nat) = some lim := hlim
      cases h
      rfl
    subst hlim1000
    exact hhold l c rank hl
  · exact (hswitch c d hr).elim

/-- A read of the acting context that names no write and returns the current word is faithful. -/
theorem faithfulAt_access_read {s : State} {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (hc : ev.ctx = c) (hrf : ev.rf = none) (hv : ev.value = s.word ev.loc)
    (hk : ev.kind = .read) (hp : ev.part = {}) :
    faithfulAt s (.access c cap ev a d) := by
  simp only [faithfulAt]
  refine ⟨hc, fun i h => ?_, fun _ _ => ?_, fun h => ?_⟩
  · rw [hrf] at h
    cases h
  · rw [hp, Bytes.keep_whole]
    exact hv
  · rw [hk] at h
    cases h

/-- A write of the acting context that names no write is faithful. -/
theorem faithfulAt_access_write {s : State} {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (hc : ev.ctx = c) (hrf : ev.rf = none) (hk : ev.kind = .write)
    (hp : ev.part = {}) :
    faithfulAt s (.access c cap ev a d) := by
  simp only [faithfulAt]
  refine ⟨hc, fun i h => ?_, fun _ h => ?_, fun _ => ?_⟩
  · rw [hrf] at h
    cases h
  · rw [hk] at h
    cases h
  · rw [hp, Bytes.set_whole, Bytes.get_whole]

/-- An access that stores data of label zero lets no data flow down. -/
theorem noDownFlowAt_access {chan : Nat → Nat} {s : State} {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (h : ev.label = 0) : noDownFlowAt chan s (.access c cap ev a d) := by
  intro _
  rw [h]
  exact Nat.zero_and _


/-- A word whose every byte is `0` is `0`. -/
theorem eq_zero_of_forall_byte_zero : ∀ x : Nat, (∀ i, (x / 256 ^ i) % 256 = 0) → x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases hx0 : x = 0
    · exact hx0
    · have hlt : x / 256 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0)
        (Nat.succ_lt_succ (Nat.zero_lt_succ 254))
      have hdiv : x / 256 = 0 := ih _ hlt (fun i => by
        have h1 := hx (i + 1)
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at h1
        exact h1)
      have hlt256 : x < 256 := by
        by_contra hge
        have hpos : 0 < x / 256 := Nat.div_pos (Nat.not_lt.mp hge) (Nat.zero_lt_succ 255)
        rw [hdiv] at hpos
        exact Nat.not_succ_le_zero 0 hpos
      have hmod := hx 0
      simp only [pow_zero, Nat.div_one] at hmod
      rw [Nat.mod_eq_of_lt hlt256] at hmod
      exact hmod

theorem refSatisfyingRunNonTrivial :
    ∃ decl dom dur steps, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
      (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧ (∀ img, decl.recover img = decide (img 0 = 0)) ∧
      decl.memLimit = (fun _ => some 64) ∧ decl.holdLimit = (fun _ => some 1000) ∧ (∃ k : Nat, steps[k]? = some Step.crash) ∧
      MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
      ToctouFree (State.empty dom dur) steps ∧
      LeakFree (State.empty dom dur) steps ∧ NoDownFlow (fun ch => ch) (State.empty dom dur) steps ∧
      CryptoHygienic (State.empty dom dur) steps ∧
      Erasure (fun _ => false) (State.empty dom dur) steps ∧ Confinement (State.empty dom dur) steps ∧
      ClausesHold (State.empty dom dur) steps ∧ CrashConsistent decl (State.empty dom dur) steps false ∧
      BoundsMet decl (State.empty dom dur) steps ∧
      Faithful (State.empty dom dur) steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false 0
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [allocStep, accessStep, .crash]
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨pinnedDecl, fun _ => 0, none, steps, ?_, ?_, ?_, fun _ => rfl, rfl, rfl, ⟨2, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [allocStep, accessStep, Step.crash] = [] at h
    cases h
  · exact ⟨allocStep, List.mem_cons_self, Option.some_ne_none _⟩
  · exact ⟨allocStep, List.mem_cons_self, Or.inr rfl⟩
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_))
    · refine ⟨?_, ?_, fun h => (by cases h), by omega, by show (1 : Nat) + 1 ≤ 2 ^ 64; omega, ?_, fun _ _ hd => (by cases hd)⟩
      · intro b cell hmem hlive
        change none = some cell at hmem
        cases hmem
      · intro cell hmem
        change none = some cell at hmem
        cases hmem
      · intro off ty w hoff hl
        simp only [hoff, ite_true] at hl
        injection hl with hp
        cases hp
        omega
    · refine ⟨?_, ?_, dataCell, rfl, Nat.le_refl 1, Nat.lt_succ_self 1, ?_, rfl, ?_, ?_, ?_⟩
      · refine ⟨?_, dataCell, rfl, rfl, rfl⟩
        · change cap ∈ [cap]
          exact List.mem_cons_self
      · change (1 : Nat) < 2 ^ 64
        omega
      · intro hwrite
        rfl
      · intro hwrite
        rfl
      · exact Nat.le_refl 1
      · exact ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩
    · exact True.intro
  · exact raceFree_of_cells (Nat.le_of_ble_eq_true rfl)
  · exact allSteps_cons_of True.intro (allSteps_cons_of (by first | exact True.intro | exact noDownFlowAt_access rfl) (allSteps_singleton_of _ _ True.intro))
  · exact leakFree_of_all
      (allSteps_cons_of True.intro (allSteps_cons_of (by first | exact True.intro | exact noDownFlowAt_access rfl) (allSteps_singleton_of _ _ True.intro)))
  · exact allSteps_cons_of True.intro (allSteps_cons_of (by first | exact True.intro | exact noDownFlowAt_access rfl) (allSteps_singleton_of _ _ True.intro))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_))
      · exact True.intro
      · intro cell hc
        change some dataCell = some cell at hc
        cases hc
        intro h
        cases h
      · exact True.intro
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 3 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
  · exact allSteps_cons_of True.intro (allSteps_cons_of (by first | exact True.intro | exact noDownFlowAt_access rfl) (allSteps_singleton_of _ _ True.intro))
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro))
  · exact allSteps_cons_of True.intro (allSteps_cons_of True.intro (allSteps_singleton_of _ _ True.intro))
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_))
    · exact True.intro
    · exact True.intro
    · intro img himg
      change decide (img 0 = 0) = true
      have hdurable : (accessStep.apply (allocStep.apply init)).durable 0 = 0 := rfl
      have hdirty : (accessStep.apply (allocStep.apply init)).dirty = [(1, 5)] := rfl
      apply decide_eq_true
      apply eq_zero_of_forall_byte_zero
      intro i
      obtain ⟨a, ha, hbe⟩ := himg 0 i
      have ha0 : a = 0 := by
        rcases ha with h | h
        · rw [h, hdurable]
        · rw [hdirty] at h
          simp only [List.mem_singleton] at h
          have hfst := congrArg Prod.fst h
          cases hfst
      rw [ha0, Nat.zero_div, Nat.mod_eq_of_lt (Nat.zero_lt_succ 255)] at hbe
      exact hbe
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_))
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          have hc1 : (allocStep.apply init).cells 1 = some dataCell := rfl
          rw [hc1] at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        have hnone : (allocStep.apply init).locks l = none := rfl
        rw [hnone] at hl
        cases hl
      · intro c d shp h
        simp only [allocStep] at h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          exact hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([1] : List Nat) := hb
          simp only [List.mem_singleton] at hb1
          subst hb1
          have hc1 : (accessStep.apply (allocStep.apply init)).cells 1 = some dataCell := rfl
          rw [hc1] at hc
          cases hc
          exact Nat.le_refl 1
      · intro l c rank hl
        have hnone : (accessStep.apply (allocStep.apply init)).locks l = none := rfl
        rw [hnone] at hl
        cases hl
      · intro c d shp h
        simp only [accessStep] at h
        cases h
    · apply boundsMetAt_pinned
      · apply liveWithin64_of_le_one
        · intro b hb
          have hb1 : b ∈ ([] : List Nat) := hb
          cases hb1
        · intro b hb cell hc
          have hb1 : b ∈ ([] : List Nat) := hb
          cases hb1
      · intro l c rank hl
        have hnone : (Step.crash.apply (accessStep.apply (allocStep.apply init))).locks l = none := rfl
        rw [hnone] at hl
        cases hl
      · intro c d shp h
        cases h
  · refine allSteps_cons_of ?_ (allSteps_cons_of ?_ (allSteps_singleton_of _ _ ?_))
    · exact True.intro
    · exact faithfulAt_access_write rfl rfl rfl rfl
    · exact True.intro


/-- A transient run meets a budget of exactly its summed duration: it charges no architectural time. -/
theorem budgetsMet_spec : BudgetsMet (fun _ => some 5) (State.empty fun _ => 0) ([.spec 0 0 0 0 0 [] 5] : Run) := by
  intro d b hb j k _ _
  have hb5 : b = 5 := by
    have h : (some 5 : Option Nat) = some b := hb
    injection h with h5
    exact h5.symm
  subst hb5
  have hle : ∀ n, ((State.empty fun _ => 0).after (List.take n ([.spec 0 0 0 0 0 [] 5] : Run))).archElapsed d ≤ 5 := by
    intro n
    cases n with
    | zero => exact Nat.zero_le 5
    | succ n =>
        have ht : List.take (n + 1) ([.spec 0 0 0 0 0 [] 5] : Run) = [.spec 0 0 0 0 0 [] 5] := by
          cases n <;> rfl
        rw [ht]
        exact Nat.zero_le 5
  have hk5 := hle k
  omega


end Gabbro.Core.Ref
