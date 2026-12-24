module

public import Core.Trusted.Proofs.Runs.Flow.Same.Shown

/-
  An execution of a program with a last event: the events of its context are those before it and it, and its thread runs
  through them (`ExecutionOfFrom.last`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {code : Code} {hw : Hw} {decl : Decl} {device : Ctx → Bool} {clearance : Ctx → Nat}
  {dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {c : Ctx} {n : Nat}

/-- The event is the context's own or a crash: one of the events its thread runs through. -/
def Ev.Of (c : Ctx) (e : Ev) : Prop := (e.ctx = c ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm

/-- Two lists of events in the order of their indices with the same members are one. -/
theorem sorted_unique : ∀ {l l' : List (Nat × Ev)}, l.Pairwise (fun p q => p.1 < q.1) →
    l'.Pairwise (fun p q => p.1 < q.1) → (∀ p, p ∈ l ↔ p ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', _, _, h => ((List.not_mem_nil) ((h b).mpr List.mem_cons_self)).elim
  | a :: l, [], _, _, h => ((List.not_mem_nil) ((h a).mp List.mem_cons_self)).elim
  | a :: l, b :: l', ha, hb, h => by
    obtain ⟨ha₁, ha₂⟩ := List.pairwise_cons.mp ha
    obtain ⟨hb₁, hb₂⟩ := List.pairwise_cons.mp hb
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with h1 | h1
      · exact h1
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with h2 | h2
        · exact h2.symm
        · exact absurd (ha₁ b h2) (Nat.lt_asymm (hb₁ a h1))
    subst hab
    refine congrArg (a :: ·) (sorted_unique ha₂ hb₂ fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
    · rcases List.mem_cons.mp ((h p).mp (List.mem_cons_of_mem _ hp)) with rfl | h1
      · exact absurd (ha₁ p hp) (Nat.lt_irrefl _)
      · exact h1
    · rcases List.mem_cons.mp ((h p).mpr (List.mem_cons_of_mem _ hp)) with rfl | h1
      · exact absurd (hb₁ p hp) (Nat.lt_irrefl _)
      · exact h1

/-- The events of the context of the last event are those before it and it. -/
theorem Execution.EventsOf.last (hx : x.WellFormed) (hs : x.size = n + 1) {evs : List (Nat × Ev)}
    (hE : x.EventsOf c evs) {e : Ev} (he : x.event n = some e) (ho : e.Of c) :
    ∃ pre, evs = pre ++ [(n, e)] ∧ pre.Pairwise (fun p q => p.1 < q.1) ∧
      ∀ p, p ∈ pre ↔ p.1 < n ∧ x.event p.1 = some p.2 ∧ p.2.Of c := by
  obtain ⟨h1, h2, h3⟩ := hE
  have h3 : evs.Pairwise (fun p q => p.1 < q.1) := h3.imp fun h => hx.hbForward _ _ h
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem (h1 n e he ho)
  obtain ⟨h4, h5, h6⟩ := List.pairwise_append.mp h3
  have hpost : post = [] := by
    cases post with
    | nil => rfl
    | cons q post =>
      have h7 := (List.pairwise_cons.mp h5).1 q List.mem_cons_self
      have h8 := (h2 q (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
      have h9 := (hx.domain q.1).mp (by rw [h8]; rfl)
      rw [hs] at h9
      exact absurd h7 (Nat.not_lt.mpr (Nat.le_of_lt_succ h9))
  subst hpost
  refine ⟨pre, rfl, h4, fun p => ⟨fun hp => ⟨h6 p hp _ List.mem_cons_self, h2 p (List.mem_append_left _ hp)⟩,
    fun ⟨h7, h8, h9⟩ => ?_⟩⟩
  rcases List.mem_append.mp (h1 p.1 p.2 h8 h9) with h | h
  · exact h
  · cases List.mem_singleton.mp h
    exact absurd h7 (Nat.lt_irrefl _)

section
variable (X : ExecutionOfFrom code hw decl.outside device clearance dom0 t0 img ua0 x)
include X

/-- What an execution of a program is made of, as far as the reading of its last event uses it. -/
theorem ExecutionOfFrom.parts : x.img0 = img ∧ x.ua0 = ua0 ∧ x.WellFormed ∧ x.domain0 = dom0 ∧ Runtime x ∧
    x.handoff = canonicalHandoff x.event := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h6⟩ := X
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem ExecutionOfFrom.steps (ho : decl.outside c = false) :
    ∃ evs, x.EventsOf c evs ∧ ThreadSteps x code hw c (.run (t0 c)) evs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
  obtain ⟨evs, h1, h2, -⟩ := h c
  exact ⟨evs, h1, (h2 ho).1.steps⟩

/-- An event of an outside party is no register fault and no transient run, and creates no cell with old contents on
    hardware that zeroes what it creates. -/
theorem ExecutionOfFrom.outside_plain (ho : decl.outside c = true) {k : Nat} {e : Ev} (he : x.event k = some e)
    (hc : e.ctx = c) (hh : e.ofHw = false) : glitchOfB e = none ∧ (∀ pc m cell w sc ds, e ≠ .spec c pc m cell w sc ds) ∧
      (hw.zeroesFresh = true → ∀ b s g o l kd p d ly shp ct, e ≠ .allocFresh c b s g o l kd p d ly shp ct) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X
  obtain ⟨evs, h1, -, h2⟩ := h c
  have h3 := h2 ho _ (h1.1 k e he (Or.inl ⟨hc, hh⟩))
  dsimp only at h3
  rcases h3 with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | rfl | rfl | ⟨_, _, _, _, _, _, _, -, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, rfl, hz, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl⟩ |
        ⟨_,
        rfl⟩
  case inr.inr.inr.inr.inr.inr.inl =>
    exact ⟨rfl, nofun, fun h => nomatch hz.symm.trans h⟩
  all_goals exact ⟨rfl, nofun, fun _ => nofun⟩

/-- No creation of an execution on hardware that zeroes what it creates leaves old contents behind. -/
theorem ExecutionOfFrom.zeroed (hz : hw.zeroesFresh = true) (k : Nat) (c : Ctx) (b s g o l : Nat) (kd : CellKind)
    (p d : Nat) (ly : Nat → Option (Nat × Nat)) (shp : Nat) (ct : Loc → Nat) :
    x.event k ≠ some (.allocFresh c b s g o l kd p d ly shp ct) := by
  intro he
  cases ho : decl.outside c with
  | true => exact (X.outside_plain ho he rfl rfl).2.2 hz _ _ _ _ _ _ _ _ _ _ _ rfl
  | false =>
    obtain ⟨evs, h1, h2⟩ := X.steps ho
    obtain ⟨s₁, s₂, h3⟩ := h2.mem _ (h1.1 k _ he (Or.inl ⟨rfl, rfl⟩))
    dsimp only at h3
    cases h3 with
    | emit _ _ _ _ _ _ _ h =>
      cases h with
      | allocFresh _ _ _ _ _ _ _ _ _ _ _ h => exact nomatch h.symm.trans hz
      | allocSFresh _ _ _ _ _ _ _ _ _ _ _ _ h => exact nomatch h.symm.trans hz
      | allocPFresh _ _ _ _ _ _ _ _ _ h => exact nomatch h.symm.trans hz

theorem ExecutionOfFrom.settled (hz : hw.zeroesFresh = true)
    (hsp : ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) → x.event j = some (.spawn c₂ c' d₂) → i ≠ j →
      x.CrashBetween i j ∨ x.CrashBetween j i) : Settled x where
  wf := X.parts.2.2.1
  zeroed := X.zeroed hz
  freshGen := X.parts.2.2.2.2.1.freshGen
  spawns := hsp

/-- The context of the last event runs through the events before it and it, and reads there what may still hold. -/
theorem ExecutionOfFrom.last (hz : hw.zeroesFresh = true) (hs : x.size = n + 1) {e : Ev} (he : x.event n = some e)
    (hc : e.ctx = c) (hh : e.ofHw = false) (ho : decl.outside c = false) :
    ∃ pre, ThreadSteps x code hw c (.run (t0 c)) (pre ++ [(n, e)]) ∧ x.ReadsReal n e ∧
      pre.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p, p ∈ pre ↔ p.1 < n ∧ x.event p.1 = some p.2 ∧ p.2.Of c := by
  obtain ⟨evs, h1, h2⟩ := X.steps ho
  obtain ⟨pre, rfl, h3, h4⟩ := h1.last X.parts.2.2.1 hs he (Or.inl ⟨hc, hh⟩)
  obtain ⟨s₁, s₂, h5⟩ := h2.mem _ (List.mem_append_right _ List.mem_cons_self)
  exact ⟨pre, h2, h5.readsReal X.parts.2.2.2.2.1 (X.zeroed hz) he, h3, h4⟩

end

end Gabbro.Core.Axiomatic
