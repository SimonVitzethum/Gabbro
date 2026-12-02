/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotNull.lean
  Subject:   SLOTS AS REF CELLS III: ZERO-INITIALISED CONTENTS (PERFECT-MODEL §8.3 items 6, 10).

  First reads observe zero (`slotLiesNull`, proved); the `Ref` word lemma
  (`refLaufErhaeltNull`, proved: an unread location reads `0` until its first write);
  `SlotNullWortAussage` for fresh slot objects (proved by `slotNullWort` via
  `lauf_ohneCrash`); and the pinned root `SlotZellenAussagen`.
  Builds on `SlotDisziplin` (and through it `SlotZellen`).
-/
module

public import Core.Ast.Aggregate.Carrier.SlotDisziplin

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref

/-- The boundary read rule for slots: outside the written set, a slot reads as zero. -/
def slotLiesNull (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc) : Nat :=
  if loc ∈ geschrieben then inhalt loc else 0

/-- **A first read observes zero.** Every read of a slot outside the written set observes
    zero through the boundary rule. -/
def SlotErstleseNullAussage : Prop :=
  ∀ (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc),
    loc ∉ geschrieben → slotLiesNull inhalt geschrieben loc = 0

theorem slotErstleseNull : SlotErstleseNullAussage := by
  intro inhalt geschrieben loc frisch
  unfold slotLiesNull
  rw [if_neg frisch]

/-- Jointly satisfiable: an unwritten slot reads as zero. -/
theorem slotErstleseNull_erfuellbar :
    ∃ (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc),
      loc ∉ geschrieben ∧ slotLiesNull inhalt geschrieben loc = 0 :=
  ⟨fun _ => 7, [], 100, List.not_mem_nil, rfl⟩

/-- A direct read bypassing the boundary rule can observe anything: only the loader duty
    (`LaderSetztSlotNullAussage` in `SlotObjekte`) and the checker exclude the bypass. -/
theorem slotErstleseNull_nichtTrivial :
    ∃ (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc),
      loc ∉ geschrieben ∧ inhalt loc ≠ 0 :=
  ⟨fun _ => 7, [], 100, List.not_mem_nil,
    fun h => absurd (congrArg id h) (by show (7 : Nat) ≠ 0; omega)⟩

/-- One `Ref` step preserves the zero-read: an unread location still reads `0`. -/
theorem refSchrittErhaeltNull (s : State) (r : Step) (loc : Loc) (hcrash : r ≠ .crash)
    (hP : loc ∉ s.written → s.word loc = 0) :
    loc ∉ (Step.apply s r).written → (Step.apply s r).word loc = 0 := by
  cases r with
  | alloc c base size label kind purpose dur layout exec =>
    intro h'
    simp only [Step.apply] at h' ⊢
    show (if base ≤ loc ∧ loc < base + size then 0 else s.word loc) = 0
    by_cases hmem : base ≤ loc ∧ loc < base + size
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      apply hP
      intro hmem'
      apply h'
      show loc ∈ List.filter (fun l => !decide (base ≤ l ∧ l < base + size)) s.written
      rw [List.mem_filter]
      refine ⟨hmem', ?_⟩
      show (!decide (base ≤ loc ∧ loc < base + size)) = true
      rw [decide_eq_false hmem]
      decide
  | free c via dur =>
    intro h'
    exact hP h'
  | access c via ev authBy dur =>
    intro h'
    simp only [Step.apply, State.charge] at h' ⊢
    by_cases hw : ev.kind.writes = true
    · rw [if_pos hw]
      simp only [Ref.upd]
      by_cases heq : ev.loc = loc
      · exfalso
        rw [heq] at h'
        refine h' ?_
        rw [if_pos hw]
        exact List.mem_cons_self
      · rw [if_neg (Ne.symm heq)]
        apply hP
        intro hmem'
        apply h'
        rw [if_pos hw]
        exact List.mem_cons_of_mem _ hmem'
    · rw [if_neg hw]
      have hmem : loc ∉ s.written := by
        simpa only [if_neg hw] using h'
      exact hP hmem
  | send c m channel released authBy =>
    intro h'
    exact hP h'
  | recv c m =>
    intro h'
    exact hP h'
  | grant c d cap authBy =>
    intro h'
    exact hP h'
  | quarantine c via =>
    intro h'
    exact hP h'
  | endCtx c =>
    intro h'
    exact hP h'
  | spawn c c' d =>
    intro h'
    exact hP h'
  | join c c' =>
    intro h'
    exact hP h'
  | switchDomain c d =>
    intro h'
    exact hP h'
  | clockRead c o =>
    intro h'
    exact hP h'
  | crypto c key nonce purpose algoFrom dur =>
    intro h'
    exact hP h'
  | wrap c key dest =>
    intro h'
    exact hP h'
  | lockAcquire c l rank =>
    intro h'
    exact hP h'
  | lockRelease c l =>
    intro h'
    exact hP h'
  | ask c qid =>
    intro h'
    exact hP h'
  | ctEq c a b dur =>
    intro h'
    exact hP h'
  | protect c via rights =>
    intro h'
    exact hP h'
  | fence c order =>
    intro h'
    exact hP h'
  | revoke c via =>
    intro h'
    exact hP h'
  | erase c via =>
    intro h'
    simp only [Step.apply] at h' ⊢
    show (if via.loc ≤ loc ∧ loc < via.loc + _ then 0 else s.word loc) = 0
    by_cases hmem : via.loc ≤ loc ∧ loc < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size)
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      apply hP
      intro hmem'
      apply h'
      show loc ∈ List.filter (fun l => !decide (via.loc ≤ l ∧ l < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size))) s.written
      rw [List.mem_filter]
      refine ⟨hmem', ?_⟩
      show (!decide (via.loc ≤ loc ∧ loc < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size))) = true
      rw [decide_eq_false hmem]
      decide
  | mark c p =>
    intro h'
    exact hP h'
  | require c p =>
    intro h'
    exact hP h'
  | persist c via =>
    intro h'
    exact hP h'
  | crash =>
    intro _
    exact absurd rfl hcrash
  | clause c id holds =>
    intro h'
    exact hP h'
  | bound c kind used limit =>
    intro h'
    exact hP h'

/-- A crash-free `Ref` run preserves the zero-read at every prefix: an unread location reads
    `0` until its first write. -/
theorem refLaufErhaeltNull (s : State) (rs : Run) (loc : Loc)
    (hcrash : ∀ r ∈ rs, r ≠ .crash) (h0 : loc ∉ s.written → s.word loc = 0) :
    ∀ k, loc ∉ (s.after (rs.take k)).written → (s.after (rs.take k)).word loc = 0 := by
  induction rs generalizing s with
  | nil =>
    intro k hk
    cases k with
    | zero => exact h0 hk
    | succ k => exact h0 hk
  | cons r rest ih =>
    intro k hk
    cases k with
    | zero => exact h0 hk
    | succ k =>
      have hstep := refSchrittErhaeltNull s r loc (hcrash r (List.mem_cons_self))
        (fun hnw => h0 hnw)
      have hrest : ∀ r ∈ rest, r ≠ .crash := fun r hr => hcrash r (List.mem_cons_of_mem _ hr)
      exact ih (Step.apply s r) hrest hstep k hk

/-- No image step is a crash: every arm of `schritt` emits a memory step. -/
theorem lauf_ohneCrash (st : SlotStand) (spur : List SlotEreignis)
    (st' : SlotStand) (rs : List Step)
    (h : st.lauf spur = some (st', rs)) :
    ∀ r ∈ rs, r ≠ .crash := by
  revert st st' rs h
  induction spur with
  | nil =>
    intro st st' rs h
    simp only [lauf_nil_eq] at h
    cases h
    intro r hr
    exact (List.not_mem_nil hr).elim
  | cons e rest ih =>
    intro st st' rs h
    cases hsch : st.schritt e with
    | none =>
      simp only [lauf_cons_eq, hsch] at h
      cases h
    | some p =>
      obtain ⟨st1, r0⟩ := p
      cases h1 : st1.lauf rest with
      | none =>
        simp only [lauf_cons_eq, hsch, h1] at h
        cases h
      | some q =>
        obtain ⟨st2, rs1⟩ := q
        simp only [lauf_cons_eq, hsch, h1] at h
        cases h
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hmem
        · cases e with
          | alloc c o d =>
            simp only [schritt_alloc_eq] at hsch
            cases hall : st.arena.alloc with
            | halt x =>
              simp only [hall] at hsch
              cases hsch
            | weiter s a =>
              simp only [hall] at hsch
              cases hsch
              intro hcon
              cases hcon
          | free c hh o d =>
            simp only [schritt_free_eq] at hsch
            split at hsch
            · next _ =>
              cases hsch
              intro hcon
              cases hcon
            · next _ =>
              cases hsch
          | zugriff c hh o ev d =>
            simp only [schritt_zugriff_eq] at hsch
            split at hsch
            · next _ =>
              cases hsch
              intro hcon
              cases hcon
            · next _ =>
              cases hsch
        · exact ih _ _ _ h1 r hmem

/-- **Zero words for fresh slot objects.** The `Ref` image of a disciplined slot trace
    starts from the empty state, whose words are all `0` and whose written set is empty; no
    image step is a crash, so `refLaufErhaeltNull` gives: at every prefix, every unwritten
    slot object reads `0`. Closed by `slotNullWort` below. -/
def SlotNullWortAussage : Prop :=
  ∀ (st : SlotStand) (spur : List SlotEreignis) (obj : Nat → Nat)
    (st' : SlotStand) (rs : List Step),
    st.lauf spur = some (st', rs) →
    ∀ k loc, loc ∉ ((State.empty fun _ => 0).after (rs.take k)).written →
      ((State.empty fun _ => 0).after (rs.take k)).word loc = 0

/-- **Zero words for fresh slot objects, closed.** The image starts from the empty state
    and emits no crash, so `refLaufErhaeltNull` applies. -/
theorem slotNullWort : SlotNullWortAussage := by
  intro st spur obj st' rs hlauf k loc hloc
  have hcrash : ∀ r ∈ rs, r ≠ .crash := lauf_ohneCrash st spur st' rs hlauf
  have h0 : loc ∉ (State.empty fun _ => 0).written →
      (State.empty fun _ => 0).word loc = 0 := fun _ => rfl
  exact refLaufErhaeltNull _ _ _ hcrash h0 k hloc

/-- All MK slot statements under one pinned root for the lead's pin measurement. -/
def SlotZellenAussagen : Prop :=
  SlotBildSicherAussage ∧ SlotErstleseNullAussage ∧ SlotNullWortAussage

end Gabbro.Core.Ast.Semantik