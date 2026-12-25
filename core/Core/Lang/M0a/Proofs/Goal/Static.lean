module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.Front.Held
public import Core.Lang.M0a.Proofs.Goal.Bounded
public import Core.Lang.M0a.Proofs.Goal.Entry

/-
  The conjuncts of the goal about the text, the start, the rows and the image of the code, one theorem each, in the
  order of the goal, for every model with the checker and the elaboration of the stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

theorem goal_loader (M : CodeModel) (hl : M.loadFree = canonicalLoaderFreeCtl) : LoaderOkFreeCtl M.loadFree := by
  rw [hl]
  exact fun _ _ _ _ => rfl

theorem goal_start (M : CodeModel) (p : String) : AdmissibleStart (M.start p) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · exact funext fun l => (ite_self 0).symm
  · exact funext fun l => (ite_self 0).symm
  · first
      | exact rfl
      | exact ⟨rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem goal_admissibleStart (M : CodeModel) : ∀ p, M.accepts p → AdmissibleStart (M.start p) :=
  fun p _ => goal_start M p

/-- What the lines of an accepted text declare. -/
theorem accepts_headed {t : String} (h : accepts t = true) : ∃ a b c d e, Headed a b c d e t := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact ⟨_, _, _, _, _, hp.headed⟩

theorem mem_named {i : Nat} (h : i = 3 ∨ i = 7 ∨ i = 9 ∨ i = 13 ∨ i = 18 ∨ i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 24 ∨ i = 25 ∨
    i = 26 ∨ i = 27 ∨ i = 31 ∨ i = 56) : i ∈ rowsNamed ∨ i = 29 ∨ i = 30 := by
  refine .inl ?_
  simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false]
  exact h

/-- While the stage has no form of its own, each instruction is one of the plain ones. -/
theorem model_form (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
    {t : String} (h : M.accepts t = true) {pc : Nat} {i : Instr} (hi : (M.code t).instr pc = some i) :
    InstrForm i := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  refine hp.instrForm (pc := pc) ?_
  rw [CodeModel.code, hp.headed.devices, he] at hi
  exact hi

/-- The text of a program in order, of one context or of several. -/
def Ordered (t : String) : Prop := ∃ p : Prog, p.Ok ∧ p.text = t

theorem Ordered.headed {t : String} (h : Ordered t) : ∃ a b c d e, Headed a b c d e t := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨_, _, _, _, _, hp.headed⟩

theorem Ordered.row {t : String} (h : Ordered t) {i : Nat} (hi : i ∈ rowsNamed ∨ i = 29 ∨ i = 30) :
    i ∈ rowsOfText t := by
  obtain ⟨p, hp, rfl⟩ := h
  exact hp.rows hi

theorem Ordered.form {t : String} (h : Ordered t) (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t)
    {pc : Nat} {i : Instr} (hi : (M.code t).instr pc = some i) : TeamForm i := by
  obtain ⟨p, hp, rfl⟩ := h
  refine (Prog.heldForm (p := p) (pc := pc) ?_).team
  rw [CodeModel.code, hp.headed.devices, he] at hi
  exact hi

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)

include ha

theorem model_ordered {t : String} (h : M.accepts t = true) : Ordered t := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact ⟨p, hp.toOk, rfl⟩

theorem model_headed {t : String} (h : M.accepts t = true) : ∃ a b c d e, Headed a b c d e t := by
  rw [ha] at h
  exact accepts_headed h

theorem goal_declsWellFormed : ∀ p, M.accepts p → DeclsWellFormed p := by
  intro p h
  rw [ha] at h
  exact (accepts_wellFormed h).1

theorem goal_wellFormed : ∀ p, M.accepts p → WellFormedText p := by
  intro p h
  rw [ha] at h
  exact (accepts_wellFormed h).2.1

theorem goal_strip : ∀ p, M.accepts p → (stripText? 0 p.toList).isSome := by
  intro p h
  rw [ha] at h
  exact (accepts_wellFormed h).2.2

/-- The rows a text of the stage always selects: the conjuncts for rows 3, 7, 18, 19, 24 to 27, 29, 30 and
    31, and row 56, which no conjunct names. -/
theorem goal_row {i : Nat} (hi : i ∈ rowsNamed ∨ i = 29 ∨ i = 30) : ∀ p, M.accepts p → i ∈ M.rowsOf p := by
  intro p h
  rw [ha] at h
  exact accepts_rows h hi

theorem goal_row7 : ∀ p, M.accepts p → 7 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row18 : ∀ p, M.accepts p → 18 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row29 : ∀ p, M.accepts p → 29 ∈ M.rowsOf p := goal_row M ha (.inr (.inl rfl))
theorem goal_row30 : ∀ p, M.accepts p → 30 ∈ M.rowsOf p := goal_row M ha (.inr (.inr rfl))
theorem goal_row19 : ∀ p, M.accepts p → 19 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row24 : ∀ p, M.accepts p → 24 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row25 : ∀ p, M.accepts p → 25 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row26 : ∀ p, M.accepts p → 26 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row27 : ∀ p, M.accepts p → 27 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))
theorem goal_row31 : ∀ p, M.accepts p → 31 ∈ M.rowsOf p := goal_row M ha (mem_named (by omega))

theorem goal_noFaults : ∀ p, M.accepts p → (M.decl p).faults = none → 3 ∈ M.rowsOf p :=
  fun p h _ => goal_row M ha (mem_named (by omega)) p h

theorem goal_durable : ∀ p, M.accepts p → durableOfText p ≠ none → 8 ∉ M.rowsOf p ∧ 11 ∈ M.rowsOf p := by
  intro p h hd
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha h
  exact absurd hc.durable hd

theorem goal_confined : ∀ p c, M.accepts p → (M.decl p).outside c = true → 32 * (c % 2 ^ 64) ∈ M.rowsOf p := by
  intro p c h hc
  rw [ha] at h
  exact accepts_confined h hc

theorem goal_parties : ∀ p, M.accepts p → (devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
    9 ∈ M.rowsOf p ∧ 13 ∈ M.rowsOf p ∧ 21 ∈ M.rowsOf p ∧ 22 ∈ M.rowsOf p ∧ 30 ∈ M.rowsOf p :=
  fun p h _ => ⟨goal_row M ha (mem_named (by omega)) p h, goal_row M ha (mem_named (by omega)) p h,
    goal_row M ha (mem_named (by omega)) p h, goal_row M ha (mem_named (by omega)) p h, goal_row30 M ha p h⟩

theorem goal_isolated : ∀ p n, M.accepts p → DeclLine.isolated n ∈ declLines p →
    32 * n + 2 ∈ M.rowsOf p ∧ 14 ∈ M.rowsOf p := by
  intro p n h hn
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha h
  exact (hc _ hn).elim

variable (he : ∀ t, M.elaborate t = elaborateText t)

include he

theorem goal_clockRow : ∀ p, M.accepts p → (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.1

theorem goal_session : ∀ p, M.accepts p → (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) →
    20 ∈ M.rowsOf p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.2.2.2.1

theorem goal_bounds : ∀ p, M.accepts p →
    ((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) →
    ∃ m, 32 * m + 4 ∈ M.rowsOf p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.2.2.2.2.2.1

theorem goal_randomRow : ∀ p, M.accepts p → (∃ q, (M.decl p).random q ≠ []) → 17 ∈ M.rowsOf p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem goal_guessRow : ∀ p, M.accepts p → (∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ M.rowsOf p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem goal_keyRows : ∀ p, M.accepts p →
    ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) →
    TimingStated p ∧ 10 ∈ M.rowsOf p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ 23 ∈ M.rowsOf p ∧ FrequencyStated p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem goal_secretRows : ∀ p, M.accepts p →
    ((∃ q, labelOfText p q ≠ 0) ∨
      (∃ c, (M.decl p).clearance c ≠ 0) ∨
      (∃ d, (M.decl p).level d ≠ 0) ∨
      (∃ n, (M.decl p).channelLevel n ≠ 0) ∨
      (∃ q, (M.decl p).random q ≠ []) ∨
      (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
      (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
      (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
      (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧
        lb ≠ 0) ∨
      (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
      (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
      ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
    TimingStated p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ osOfText p = 1 ∧ FrequencyStated p :=
  (static_conjuncts M ha he).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end model

end Gabbro.Core.Lang.M0a
