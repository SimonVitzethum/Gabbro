module

public import Core.Lang.M0a.Proofs.Front.Held

public import Core.Lang.M0a.Proofs.Decls.Taken
public import Core.Trusted.Goal.Statement

/-
  What the goal asks of the declarations, the rows and the code of every accepted text, for the checker of the stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- Accepted texts are well declared, well formed, and strip. -/
theorem accepts_wellFormed {t : String} (h : accepts t = true) :
    DeclsWellFormed t ∧ WellFormedText t ∧ (stripText? 0 t.toList).isSome := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact ⟨hp.wellFormed.2.2.1, hp.wellFormed, hp.wellFormed.1⟩

/-- The rows every program selects. -/
theorem Prog.Ok.rows {p : Prog} (hp : p.Ok) {i : Nat} (hi : i ∈ rowsNamed ∨ i = 29 ∨ i = 30) :
    i ∈ rowsOfText p.text := by
  refine hp.headed.rows ?_
  rcases hi with hi | hi | hi
  · refine .inr (.inr (List.mem_map.mpr ⟨_, ?_, rfl⟩))
    rw [show p.text = coreText (headerWith _ _ _ _ _) p.whole from rfl, declLines_core]
    refine List.mem_map.mpr ⟨.row i, ?_, rfl⟩
    rw [headerWith, headerLines_eq]
    exact List.mem_append_left _ <| List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _
      (List.mem_map.mpr ⟨i, hi, rfl⟩))))
  · exact .inl hi
  · exact .inr (.inl hi)

theorem accepts_rows {t : String} (h : accepts t = true) {i : Nat} (hi : i ∈ rowsNamed ∨ i = 29 ∨ i = 30) :
    i ∈ rowsOfText t := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact hp.rows hi

/-- The rows that confine the declared parties. -/
theorem Prog.Ok.confinedRows {p : Prog} (hp : p.Ok) {c : Nat} (hc : (Decl.ofText p.text).outside c = true) :
    c < 2 ^ 64 ∧ 32 * c ∈ rowsOfText p.text := by
  have hl := hp.headed.outside hc
  have hb := hp.head.parties_lt
  refine ⟨Nat.lt_of_le_of_lt (hl.2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))) hb, ?_⟩
  refine hp.headed.rows (.inr (.inr (List.mem_map.mpr ⟨_, ?_, rfl⟩)))
  rw [show p.text = coreText (headerWith _ _ _ _ _) p.whole from rfl, declLines_core]
  refine List.mem_map.mpr ⟨.confined c, ?_, rfl⟩
  rw [headerWith, headerLines_eq]
  exact List.mem_append_left _ <| List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, numbers_mem hl, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)))

theorem accepts_confined {t : String} (h : accepts t = true) {c : Nat} (hc : (Decl.ofText t).outside c = true) :
    32 * (c % 2 ^ 64) ∈ rowsOfText t := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  obtain ⟨h1, h2⟩ := hp.confinedRows hc
  rw [Nat.mod_eq_of_lt h1]
  exact h2

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)

include ha he

theorem model_instr {t : String} (h : M.accepts t = true) {pc : Nat} {i : Instr}
    (hi : (M.code t).instr pc = some i) : TeamForm i := by
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  refine (Prog.heldForm (p := p) (pc := pc) ?_).team
  rw [CodeModel.code, hp.headed.devices, he] at hi
  exact hi

/-- The conjuncts of the goal about the declarations and the rows of accepted texts, in the order of the goal. -/
theorem static_conjuncts :
    (∀ p, M.accepts p → DeclsWellFormed p) ∧
    (∀ p, M.accepts p → WellFormedText p) ∧
    (∀ p, M.accepts p → (stripText? 0 p.toList).isSome) ∧
    (∀ p, M.accepts p → 7 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 18 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 29 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 30 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 19 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → durableOfText p ≠ none → 8 ∉ M.rowsOf p ∧ 11 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) →
      20 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → (M.decl p).faults = none → 3 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p →
      ((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) →
      ∃ m, 32 * m + 4 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → (∃ q, (M.decl p).random q ≠ []) → 17 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → (∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p →
      ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
          some (.allocS k st sz lb 1 pu ly ex)) →
      TimingStated p ∧ 10 ∈ M.rowsOf p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ 23 ∈ M.rowsOf p ∧ FrequencyStated p) ∧
    (∀ p, M.accepts p →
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
      TimingStated p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ osOfText p = 1 ∧ FrequencyStated p) ∧
    (∀ p c, M.accepts p → (M.decl p).outside c = true → 32 * (c % 2 ^ 64) ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → (devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      9 ∈ M.rowsOf p ∧ 13 ∈ M.rowsOf p ∧ 21 ∈ M.rowsOf p ∧ 22 ∈ M.rowsOf p ∧ 30 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 24 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 25 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 26 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 27 ∈ M.rowsOf p) ∧
    (∀ p, M.accepts p → 31 ∈ M.rowsOf p) := by
  have hm := fun {t : String} (h : M.accepts t = true) {pc : Nat} {i : Instr} => @model_instr M ha he t h pc i
  have ha' : ∀ {t}, M.accepts t = true → accepts t = true := fun {t} h => by rw [ha] at h; exact h
  have row : ∀ (i : Nat), i ∈ rowsNamed ∨ i = 29 ∨ i = 30 → ∀ p, M.accepts p = true → i ∈ M.rowsOf p :=
    fun i hi p h => accepts_rows (ha' h) hi
  have named : ∀ {i : Nat}, i ∈ rowsNamed → i ∈ rowsNamed ∨ i = 29 ∨ i = 30 := .inl
  have mem : ∀ {i : Nat}, (i = 3 ∨ i = 7 ∨ i = 9 ∨ i = 13 ∨ i = 18 ∨ i = 19 ∨ i = 21 ∨ i = 22 ∨ i = 24 ∨ i = 25 ∨
      i = 26 ∨ i = 27 ∨ i = 31 ∨ i = 56) → i ∈ rowsNamed ∨ i = 29 ∨ i = 30 := by
    intro i h
    refine .inl ?_
    simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false]
    exact h
  have cls : ∀ {t}, M.accepts t = true → ∃ a b c d e, Headed a b c d e t := by
    intro t h
    obtain ⟨p, hp, rfl⟩ := accepts_program (ha' h)
    exact ⟨_, _, _, _, _, hp.headed⟩
  refine ⟨fun p h => (accepts_wellFormed (ha' h)).1, fun p h => (accepts_wellFormed (ha' h)).2.1,
    fun p h => (accepts_wellFormed (ha' h)).2.2, row 7 (mem (by omega)), row 18 (mem (by omega)),
    row 29 (.inr (.inl rfl)), row 30 (.inr (.inr rfl)), ?_, row 19 (mem (by omega)), ?_, ?_,
    fun p h _ => row 3 (mem (by omega)) p h, ?_, ?_, ?_, ?_, ?_, fun p c h hc => accepts_confined (ha' h) hc,
    fun p h _ => ⟨row 9 (mem (by omega)) p h, row 13 (mem (by omega)) p h, row 21 (mem (by omega)) p h,
      row 22 (mem (by omega)) p h, row 30 (.inr (.inr rfl)) p h⟩, row 24 (mem (by omega)), row 25 (mem (by omega)),
    row 26 (mem (by omega)), row 27 (mem (by omega)), row 31 (mem (by omega))⟩
  · rintro p h ⟨pc, r, hi⟩
    exact (hm h hi).elim
  · intro p h hd
    obtain ⟨_, _, _, _, _, hc⟩ := cls h
    exact absurd hc.durable hd
  · rintro p h ⟨ch, q, side, ts, hs⟩
    obtain ⟨_, _, _, _, _, hc⟩ := cls h
    exact absurd (hs.symm.trans (hc.session ch)) (Option.some_ne_none _)
  · rintro p h (⟨c, n, hs⟩ | ⟨c, n, hs⟩) <;> obtain ⟨_, _, _, _, _, hc⟩ := cls h
    · exact absurd (hs.symm.trans (hc.budget c)) (Option.some_ne_none _)
    · exact absurd (hs.symm.trans (hc.holdLimit c)) (Option.some_ne_none _)
  · rintro p h ⟨q, hs⟩
    obtain ⟨_, _, _, _, _, hc⟩ := cls h
    exact absurd (hc.random q) hs
  · rintro p h ⟨q, a, b, k, hs⟩
    obtain ⟨_, _, _, _, _, hc⟩ := cls h
    exact absurd (hs.symm.trans (hc.guess q)) (Option.some_ne_none _)
  · rintro p h (⟨pc, r, k, d, pu, hi⟩ | ⟨pc, k, n, pu, al, hi⟩ | ⟨pc, k, d, hi⟩ | ⟨pc, k, sz, lb, pu, ly, ex, hi⟩ |
      ⟨pc, k, st, sz, lb, pu, ly, ex, hi⟩)
    · exact (hm h hi).elim
    · exact (hm h hi).elim
    · exact (hm h hi).elim
    · exact (hm h hi).elim
    · exact absurd (hm h hi).2.1 Nat.one_ne_zero
  · intro p h hs
    obtain ⟨_, _, _, _, _, hc⟩ := cls h
    exfalso
    rcases hs with ⟨q, hs⟩ | ⟨c, hs⟩ | ⟨d, hs⟩ | ⟨n, hs⟩ | ⟨q, hs⟩ | ⟨q, a, b, hs⟩ | ⟨q, a, b, k, hs⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hi, hs⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hi, hs⟩ |
      ⟨pc, k, st, pg, lb, pu, hi, hs⟩ | ⟨pc, q, pl, lb, ch, rel, au, hi, hs⟩ | ⟨pc, r, a, b, hi⟩
    · exact hs (hc.label q)
    · exact hs (hc.clearance c)
    · exact hs (hc.level d)
    · refine hs ?_
      show ((channelOfText p n).elim 0 Prod.snd) = 0
      cases hx : channelOfText p n with
      | none => rfl
      | some x => exact hc.channel (p := x.1) (l := x.2) hx
    · exact hs (hc.random q)
    · exact absurd (hs.symm.trans (hc.privacy q)) (Option.some_ne_none _)
    · exact absurd (hs.symm.trans (hc.guess q)) (Option.some_ne_none _)
    · exact (hm h hi).elim
    · exact hs (hm h hi).1
    · exact (hm h hi).elim
    · exact hs (hm h hi).1
    · exact (hm h hi).elim

end model

end Gabbro.Core.Lang.M0a
