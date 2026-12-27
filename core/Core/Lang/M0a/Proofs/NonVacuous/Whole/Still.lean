module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Moved

/-
  On hardware that lets nobody but the program act, no thread changes before the first step of a thread
  (`still_until`). So no run there does what an undeclared party made the small text do: its image is not portable to
  such hardware (`no_port`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The hardware lets no party, fault or restore touch a thread. -/
structure OwnHw (hw : S.SHw) : Prop where
  crashes : hw.crashes = false
  cpu : hw.cpuFaults = false
  und : hw.noUndeclaredAccess = true
  reset : hw.noPartialReset = true
  restores : hw.noRestore = true
  stable : hw.stableHw = true

/-- The thread whose step the event is, as a trace counts it. -/
def mover : S.SEv → Option Nat
  | .exec k _ | .call k .. | .flush k _ | .trap k | .wait k | .intr k | .miss k => some k
  | _ => none

section still

variable {code : Nat → Option S.SInstr} {os : S.Os} {hw : S.SHw} {s s' s₀ : S.SState} {e : S.SEv}

/-- The threads are those of `s₀`, with no store waiting and no stop pending. -/
structure AsBegun (s₀ s : S.SState) : Prop where
  same : s.threads = s₀.threads
  quiet : s.stopping = []

theorem still_step (C : OwnHw hw) (hb : ∀ j t, s₀.threads j = some t → t.buf = []) (U : AsBegun s₀ s)
    (h : S.SStep code os hw s e s') (he : mover e = none) : AsBegun s₀ s' := by
  have no : ∀ {b c : Bool} {P : Prop}, b = false → c = true → (b = true ∨ c = false) → P := fun h1 h2 h => by
    rcases h with h | h
    · rw [h1] at h
      cases h
    · rw [h2] at h
      cases h
  have un : ∀ {P : Prop}, hw.noUndeclaredAccess = false → P := fun h => by
    rw [C.und] at h
    cases h
  cases h with
  | exec | call | flush | trap | splitTrap | udTrap | memTrap | wait | intr | miss => cases he
  | drain h1 h2 =>
    rw [U.same] at h1
    rw [hb _ _ h1] at h2
    cases h2
  | crash h1 =>
    rw [C.crashes] at h1
    cases h1
  | crashWarm h1 =>
    rw [C.reset] at h1
    cases h1.2
  | glitch h1 | glitchPc h1 => exact no C.cpu C.stable h1
  | stopNow _ _ h1 =>
    rw [U.quiet] at h1
    cases h1
  | resetDev h1 =>
    rw [C.reset] at h1
    cases h1
  | undSet h1 | undRip h1 | undFlagsSet h1 => exact un h1
  | restore h1 =>
    rw [C.restores] at h1
    cases h1
  | _ => exact ⟨U.same, U.quiet⟩

/-- Up to the first step of a thread, the threads are as they were. -/
theorem still_until {img : S.SImage} {tr : S.STrace} (C : OwnHw hw) (hb : ∀ j t, s₀.threads j = some t → t.buf = [])
    (h : S.SRun img os hw s tr s') (U : AsBegun s₀ s) : ∀ (i : Nat) (st : S.SState) (e : S.SEv), tr[i]? = some (st, e) →
      (∀ j, j < i → ∀ q : S.SState × S.SEv, tr[j]? = some q → mover q.2 = none) → AsBegun s₀ st := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | cons h _ ih =>
    intro i st e hi hj
    match i with
    | 0 =>
      cases hi
      exact U
    | i + 1 =>
      exact ih (still_step C hb U h (hj 0 (Nat.succ_pos i) _ rfl)) i st e hi fun j h1 =>
        hj (j + 1) (Nat.succ_lt_succ h1)

theorem step_of {img : S.SImage} {tr : S.STrace} (h : S.SRun img os hw s tr s') : ∀ (i : Nat) (st : S.SState)
    (e : S.SEv), tr[i]? = some (st, e) → ∃ st', S.SStep img.code os hw st e st' := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | cons h _ ih =>
    intro i st e hi
    match i with
    | 0 =>
      cases hi
      exact ⟨_, h⟩
    | i + 1 => exact ih i st e hi

/-- The first step of a thread executes the first instruction. -/
theorem first_step {img : S.SImage} {tr : S.STrace} {d : S.GReg} {w : Nat} (C : OwnHw hw)
    (hc : img.code 0 = some (.movRI d w)) (he : (S.SInstr.movRI d w).encodable = true)
    (h : S.SRun img os hw (S.SState.start os) tr s') (hs : ∃ i : Nat,
      ∃ q : S.SState × S.SEv, tr[i]? = some q ∧ mover q.2 ≠ none) :
    ∃ (i : Nat) (st : S.SState), tr[i]? = some (st, S.SEv.exec 0 0) ∧ st.threads = (S.SState.start os).threads := by
  classical
  obtain ⟨i, ⟨q, hq, hm⟩, hf⟩ : ∃ i : Nat, (∃ q : S.SState × S.SEv, tr[i]? = some q ∧ mover q.2 ≠ none) ∧
      ∀ j, j < i → ¬ ∃ q : S.SState × S.SEv, tr[j]? = some q ∧ mover q.2 ≠ none :=
    ⟨Nat.find hs, Nat.find_spec hs, fun j => Nat.find_min hs⟩
  obtain ⟨st, e⟩ := q
  have hb : ∀ j t, (S.SState.start os).threads j = some t → t.buf = [] := fun j t h => by
    change (if j = 0 then _ else none) = some t at h
    split at h
    · cases h
      rfl
    · cases h
  have U := still_until C hb h ⟨rfl, rfl⟩ i st e hq fun j h1 q h2 => by
    by_contra h3
    exact hf j h1 ⟨q, h2, h3⟩
  obtain ⟨st', hs'⟩ := step_of h i st e hq
  have at0 : ∀ {k t}, st.threads k = some t → k = 0 ∧ t.rip = 0 ∧ t.blocked = false := fun {k t} h => by
    rw [U.same] at h
    change (if k = 0 then _ else none) = some t at h
    split at h
    · cases h
      exact ⟨by assumption, rfl, rfl⟩
    · cases h
  have no : ∀ {i : S.SInstr} {k t} {P : Prop}, st.threads k = some t → img.code t.rip = some i →
      (∀ d w, i ≠ .movRI d w) → P := fun h1 h2 h3 => by
    rw [(at0 h1).2.1, hc] at h2
    exact (h3 d w (Option.some.inj h2).symm).elim
  refine ⟨i, st, ?_, U.same⟩
  rw [hq]
  cases hs' with
  | exec h1 =>
    obtain ⟨rfl, h2, -⟩ := at0 h1
    rw [h2]
  | call h1 _ h2 | wait h1 _ h2 | miss h1 _ h2 | intr h1 _ _ h2 | flush h1 _ _ h2 | trap h1 _ _ h2
    | splitTrap h1 _ _ _ _ h2 => exact no h1 h2 nofun
  | udTrap h1 _ _ h2 =>
    rw [(at0 h1).2.1, hc] at h2
    rcases h2 with h | ⟨_, h, h2⟩
    · cases h
    · cases h
      rw [he] at h2
      cases h2
  | memTrap h1 _ _ _ h2 =>
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> exact no h1 h nofun
  | _ => exact (hm rfl).elim

end still

theorem own_hw : OwnHw (someHw false false false false false) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mover_of {tr : S.STrace} {i k : Nat} (h : tr.thread i = some k) : ∃ i : Nat, ∃ q : S.SState × S.SEv,
    tr[i]? = some q ∧ mover q.2 ≠ none := by
  obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨i, q, h1, fun h3 => ?_⟩
  obtain ⟨s, e⟩ := q
  cases e <;> first | cases h2; done | cases h3

theorem behaviour_mem {img : S.SImage} {tr : S.STrace} {i k c : Nat} {b : _} (hi : i < tr.length)
    (h1 : tr.thread i = some k) (h2 : tr.ctx img i k = some c) (h3 : S.stepRecord img tr i = some b) :
    b ∈ S.behaviour img tr c := by
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [h1]
  exact (if_pos h2).trans h3

theorem behaviour_thread {img : S.SImage} {tr : S.STrace} {c : Nat} {b : _} (h : b ∈ S.behaviour img tr c) :
    ∃ i k, tr.thread i = some k := by
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp h
  match hk : tr.thread i with
  | none =>
    rw [hk] at h
    cases h
  | some k => exact ⟨i, k, hk⟩

namespace Spins

variable {p : String} (T : Spins spinDecls p)

include T

open Classical in
theorem calls_only (n : Nat) (args : List Nat) (b : _)
    (h : b ∈ S.behaviour (stage.simage p) (calling p n args 0 []) 0) : b.2.1 = n := by
  obtain ⟨i, hi, h⟩ := List.mem_filterMap.mp h
  match i, List.mem_range.mp hi with
  | 0, _ => cases h
  | 1, _ => cases h
  | 2, _ =>
    have e := (if_pos (show (calling p n args 0 []).ctx (stage.simage p) 2 0 = some 0 from T.starts)).symm.trans h
    exact (congrArg (·.2.1) (Option.some.inj e)).symm

theorem calls_some (n : Nat) (args : List Nat) : ∃ b, b ∈ S.behaviour (stage.simage p) (calling p n args 0 []) 0 :=
  ⟨_, behaviour_mem (i := 2) (k := 0) (Nat.le_refl 3) rfl T.starts rfl⟩

/-- What an undeclared party made the text do, it does on no hardware that lets nobody act on it. -/
theorem no_port : WRefuted 6 := by
  refine T.refuted false false false true false nofun fun h => ?_
  obtain ⟨tr, hr, -, hb⟩ := (show S.Portable _ _ _ from h) (someHw false false false false false) _ rfl rfl rfl rfl rfl
    rfl rfl rfl (T.calls (n := 20) (small_word (Nat.le_of_ble_eq_true rfl)) (by omega) (by omega) (by omega) (by omega)
      (r := 0) (ps := []) fun _ _ _ _ => ⟨rfl, rfl⟩)
  obtain ⟨b, h1⟩ := T.calls_some 20 (caller p 20).args
  rw [← hb 0] at h1
  obtain ⟨i, k, h2⟩ := behaviour_thread h1
  obtain ⟨s', hr⟩ := hr.1
  obtain ⟨j, st, h3, h4⟩ := first_step own_hw (T.at_line rfl).1 rfl hr (mover_of h2)
  have h5 : tr.thread j = some 0 := by
    unfold S.STrace.thread
    rw [h3]
    rfl
  have h6 : tr.ctx (stage.simage p) j 0 = some 0 := by
    unfold S.STrace.ctx S.STrace.threadAt
    rw [h3]
    show (st.threads 0).bind _ = _
    rw [h4]
    exact T.starts
  have h7 : ∃ b, S.stepRecord (stage.simage p) tr j = some b ∧ b.2.1 = 0 := by
    unfold S.stepRecord
    rw [h3]
    dsimp only
    rw [h4, (T.at_line (a := 0) rfl).1]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨b', h8, h9⟩ := h7
  have h10 := behaviour_mem (List.getElem?_eq_some_iff.mp h3).1 h5 h6 h8
  rw [hb 0] at h10
  have := T.calls_only 20 _ b' h10
  omega

end Spins

end Gabbro.Core.Lang.M0a
