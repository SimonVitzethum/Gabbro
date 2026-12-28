module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Round
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Script
public import Core.Trusted.Proofs.Platform.S.Stalls

/-
  The small text runs in its loop for ever where nobody but the program and the declared parties act (`Sole`): it makes
  no call and carries no mark, so it never advances. It does not go on, and its endless run makes no progress.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- One thread, on its way to the loop or in it. -/
structure Sole (s : S.SState) : Prop where
  first : ∃ t, s.threads 0 = some t ∧ Spinning t
  only : ∀ j t, s.threads j = some t → j = 0
  quiet : s.stopping = []

theorem Sole.at {s : S.SState} (B : Sole s) {k : Nat} {t : S.Thread} (h : s.threads k = some t) :
    k = 0 ∧ Spinning t := by
  obtain rfl := B.only k t h
  obtain ⟨u, h1, h2⟩ := B.first
  rw [h] at h1
  cases h1
  exact ⟨rfl, h2⟩

theorem sole_start (os : S.Os) : Sole (S.SState.start os) := by
  refine ⟨⟨_, rfl, rfl, rfl, rfl, Nat.zero_lt_succ _, nofun, nofun, nofun, nofun⟩, fun j t h => ?_, rfl⟩
  by_contra h1
  change (if j = 0 then _ else none) = some t at h
  rw [if_neg h1] at h
  cases h

theorem Sole.put {s : S.SState} (B : Sole s) {t : S.Thread} (h : Spinning t) : Sole (putT s t) := by
  refine ⟨⟨t, rfl, h⟩, fun j u hu => ?_, B.quiet⟩
  by_contra h1
  change (if j = 0 then some t else s.threads j) = some u at hu
  rw [if_neg h1] at hu
  exact h1 (B.only j u hu)

namespace Spins

variable {ds : List DeclLine} {p : String} (T : Spins ds p)

include T

/-- The instruction of a thread in the loop. -/
theorem line {t : S.Thread} (B : Spinning t) : ∃ i, (stage.simage p).code t.rip = some i ∧ easy i = true ∧
    i.encodable = true ∧ (KCode.whole.image spinTree)[t.rip]? = some (i, none) := by
  obtain ⟨i, h1, h2, h3⟩ := spin_line _ B.place
  exact ⟨i, (T.at_line h1).1, h2, h3, h1⟩

theorem unmarked (a : Nat) : (stage.simage p).ann a = none := by
  have h0 : ((KCode.whole.image spinTree).all fun x => x.2.isNone) = true := rfl
  rw [(image_of T.code a).2]
  match h : (KCode.whole.image spinTree)[a]? with
  | none => rfl
  | some x => exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h0 x (List.mem_of_getElem? h))

/-- A step of S keeps the thread in the loop, and is no call. -/
theorem sole_step {os : S.Os} {hw : S.SHw} (C : OwnHw hw) {s s' : S.SState} {e : S.SEv} (B : Sole s)
    (h : S.SStep (stage.simage p).code os hw s e s') : Sole s' ∧ (∀ k n args r ps, e ≠ .call k n args r ps) ∧
      ∀ k, e.thread = some k → k = 0 := by
  by_cases he : mover e = none
  · have hb : ∀ j t, s.threads j = some t → t.buf = [] := fun j t h => (B.at h).2.empty
    have U := still_step C hb ⟨rfl, B.quiet⟩ h he
    refine ⟨⟨?_, ?_, U.quiet⟩, ?_, ?_⟩
    · rw [U.same]
      exact B.first
    · rw [U.same]
      exact B.only
    · rintro k n args r ps rfl
      cases he
    · intro k h1
      cases h with
      | stopNow _ _ h2 =>
        rw [B.quiet] at h2
        cases h2
      | _ => first | cases he; done | cases h1
  · have no : ∀ {i : S.SInstr} {k t} {P : Prop}, s.threads k = some t → (stage.simage p).code t.rip = some i →
        easy i = false → P := fun h1 h2 h3 => by
      obtain ⟨i, h4, h5, -⟩ := T.line (B.at h1).2
      rw [h4] at h2
      cases h2
      rw [h5] at h3
      cases h3
    cases h with
    | exec h1 _ _ h2 _ h3 =>
      obtain ⟨rfl, B1⟩ := B.at h1
      obtain ⟨i, h4, h5, -, h6⟩ := T.line B1
      rw [h4] at h2
      cases h2
      obtain ⟨rfl, rfl⟩ := easy_only h5 h3
      have B2 := B.put (spinning_step B1 _ _ rfl h6)
      exact ⟨⟨B2.first, B2.only, B.quiet⟩, nofun, fun k h => (Option.some.inj h).symm⟩
    | call h1 _ h2 | wait h1 _ h2 | miss h1 _ h2 | intr h1 _ _ h2 | flush h1 _ _ h2 | trap h1 _ _ h2
      | splitTrap h1 _ _ _ _ h2 => exact no h1 h2 rfl
    | udTrap h1 _ _ h2 =>
      obtain ⟨i, h4, -, h5, -⟩ := T.line (B.at h1).2
      rw [h4] at h2
      rcases h2 with h | ⟨_, h, h2⟩
      · cases h
      · cases h
        rw [h5] at h2
        cases h2
    | memTrap h1 _ _ _ h2 =>
      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> exact no h1 h rfl
    | _ => exact (he rfl).elim

theorem sole_run {img : S.SImage} (hi : img = stage.simage p) {os : S.Os} {hw : S.SHw} (C : OwnHw hw) {s s' : S.SState}
    {tr : S.STrace} (h : S.SRun img os hw s tr s') (B : Sole s) :
    ∀ (i : Nat) (st : S.SState) (e : S.SEv), tr[i]? = some (st, e) → ∀ k n args r ps, e ≠ .call k n args r ps := by
  induction h with
  | nil => exact fun _ _ _ h => nomatch h
  | cons h _ ih =>
    subst hi
    intro i st e hi
    have h1 := T.sole_step C B h
    match i with
    | 0 =>
      cases hi
      exact h1.2.1
    | i + 1 => exact ih h1.1 i st e hi

/-- Only a call is an advance of the text. -/
theorem advance {os : S.Os} {hw : S.SHw} {st : Nat → S.SState} {lb : Nat → S.SEv} {m k : Nat}
    (h : S.Advances (stage.simage p) os hw st lb m k) : ∃ n args r ps, lb m = .call k n args r ps := by
  rcases h with ⟨n, args, r, ps, h, -⟩ | ⟨t, o, -, -, h, -⟩
  · exact ⟨n, args, r, ps, h⟩
  · rw [T.unmarked] at h
    cases h

theorem no_wait {s : S.SState} (B : Sole s) (k : Nat) : ¬ S.WaitsOutside (stage.simage p) s k := by
  rintro ⟨t, h1, -, h2, -⟩
  obtain ⟨i, h3, h4, -⟩ := T.line (B.at h1).2
  rw [h3] at h2
  cases h2
  cases h4

/-- In no run from a state in the loop, whatever came before it, is there an advance. -/
theorem no_advance {os : S.Os} {hw : S.SHw} (C : OwnHw hw) {s s' : S.SState} {tr : S.STrace}
    (hr : S.SRun (stage.simage p) os hw s tr s') (B : Sole s) (l : S.STrace) (m k : Nat) (hm : l.length ≤ m)
    (h : S.Advances (stage.simage p) os hw (fun i => ((l ++ tr)[i]?).elim s' Prod.fst)
      (fun i => ((l ++ tr)[i]?).elim .crash Prod.snd) m k) : False := by
  obtain ⟨n, args, r, ps, h1⟩ := T.advance h
  change ((l ++ tr)[m]?).elim .crash Prod.snd = S.SEv.call k n args r ps at h1
  rw [List.getElem?_append_right hm] at h1
  match h2 : tr[m - l.length]? with
  | none =>
    rw [h2] at h1
    cases h1
  | some (st, e) =>
    rw [h2] at h1
    exact T.sole_run rfl C hr B _ st e h2 _ _ _ _ _ h1

/-- It never goes on. -/
theorem going_broken {hw : S.SHw} (C : OwnHw hw) : ¬ S.Continues (stage.simage p) (textHost p) hw := by
  intro h
  rcases h [] _ 0 _ (.nil _) (T.runs (runs_inner (.nil _) rfl) rfl) rfl rfl
    List.not_mem_nil with h | ⟨tr, s', m, hr, _, _, _, _, _, ha⟩
  · exact T.no_wait (sole_start _) 0 h
  · exact T.no_advance C hr (sole_start _) [] m 0 (Nat.zero_le m) ha

/-- The threads of its endless run. -/
def walk (p : String) : Nat → S.Thread
  | 0 => first p
  | n + 1 => ((KCode.whole.image spinTree)[(walk p n).rip]?).elim (walk p n) fun i => after i.1 (walk p n)

omit T in
theorem walks : ∀ n, Spinning (walk p n)
  | 0 => ⟨rfl, rfl, rfl, Nat.zero_lt_succ _, nofun, nofun, nofun, nofun⟩
  | n + 1 => by
    have B := walks n
    obtain ⟨i, h1, -⟩ := spin_line _ B.place
    rw [walk, h1]
    exact spinning_step B _ i rfl h1

omit T in
theorem putT_putT (s : S.SState) (t u : S.Thread) : putT (putT s t) u = putT s u := by
  unfold putT
  congr 1
  funext j
  dsimp only
  split <;> rfl

omit T in
theorem putT_same {s : S.SState} {t : S.Thread} (h : s.threads 0 = some t) : putT s t = s := by
  have e : (fun j => if j = 0 then some t else s.threads j) = s.threads := by
    funext j
    split
    · rename_i h1
      rw [h1, h]
    · rfl
  unfold putT
  rw [e]

/-- The states and steps of its endless run. -/
def ever (p : String) (n : Nat) : S.SState := putT (S.SState.start (textHost p)) (walk p n)

def endlessly (p : String) (n : Nat) : S.SEv := .exec 0 (walk p n).rip

theorem endless_step {hw : S.SHw} (hl : hw.bufLimit = some 7) (n : Nat) :
    S.SStep (stage.simage p).code (textHost p) hw (ever p n) (endlessly p n) (ever p (n + 1)) := by
  have B := walks (p := p) n
  obtain ⟨i, h1, h2, h3, h4⟩ := T.line B
  have U : On (ever p n) (walk p n) (walk p n).rip :=
    ⟨rfl, B.runs, B.awake, rfl, rfl, by rw [B.empty]; exact Nat.zero_le _⟩
  have e : walk p (n + 1) = after i (walk p n) := by
    rw [walk, h4]
    rfl
  have h5 := U.ran (os := textHost p) (hw := hw) hl h1 h3 (easy_exec h2)
    (by cases i <;> first | cases h2; done | rfl | (unfold after; dsimp only; split <;> rfl))
    (by cases i <;> first | cases h2; done | rfl)
  unfold ever at h5 ⊢
  rw [putT_putT, ← e] at h5
  exact h5

theorem endless_run {hw : S.SHw} (hl : hw.bufLimit = some 7) : S.InfRun (stage.simage p) (textHost p) hw (ever p)
    (endlessly p) :=
  ⟨putT_same rfl, T.endless_step hl, fun _ =>
    ⟨fun _ _ _ _ _ h => (nomatch congrArg Prod.snd (S.prefixOf_getElem? h)),
      fun _ _ _ _ h => (nomatch congrArg Prod.snd (S.prefixOf_getElem? h))⟩⟩

omit T in
theorem soles (n : Nat) : Sole (ever p n) := (sole_start _).put (walks n)

omit T in
/-- No step of its endless run is a fault. -/
theorem endless_inside (n : Nat) : S.InEnvelope (stage.simage p) (S.prefixOf (ever p) (endlessly p) n) :=
  fun k pt _ => by
    rw [unfaulted fun q hq a v e => ?_]
    · exact Nat.zero_le _
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hq
      have := congrArg Prod.snd (S.prefixOf_getElem? hj)
      rw [e] at this
      cases this

/-- Its endless run is fair: its one thread steps every time. -/
theorem endless_fair {hw : S.SHw} (C : OwnHw hw) : S.Fair (stage.simage p) (textHost p) hw (ever p)
    (endlessly p) :=
  ⟨fun k hk n => ⟨n, Nat.le_refl n, .inl (by
      obtain ⟨m, _, e, s', h1, h2⟩ := hk 0
      rw [(T.sole_step C (soles m) h1).2.2 k h2]
      rfl)⟩, fun n k t ht hb => (hb ((soles n).at ht).2.empty).elim, fun n k a h => nomatch h⟩

/-- Nowhere in it does its thread wait for the outside. -/
theorem endless_busy {hw : S.SHw} (C : OwnHw hw) (m : Nat) : ¬ S.SpinsOnOutside (stage.simage p) (textHost p) hw
    (ever p) (endlessly p) m 0 := by
  rintro ⟨-, -, tr, s', i, j, hr, -, -, -, h1, h2, -, -, -, ha⟩
  exact T.no_advance C hr (soles m) (S.prefixOf (ever p) (endlessly p) m) i 0
    (by unfold S.prefixOf; rw [List.length_map, List.length_range]; exact Nat.le_trans h1 (Nat.le_of_lt h2)) ha

theorem progress_broken {hw : S.SHw} (C : OwnHw hw) (hl : hw.bufLimit = some 7) :
    ¬ S.Progresses (stage.simage p) (textHost p) hw := by
  intro h
  obtain ⟨m, _, h1⟩ := h (ever p) (endlessly p) (T.endless_run hl) endless_inside (T.endless_fair C)
    ⟨0, fun m _ => ⟨nofun, nofun, nofun, nofun, nofun⟩⟩ 0 0 (walk p 0) rfl rfl
  rcases h1 with h | h | h | h | h | ⟨t, h1, h2⟩
  · obtain ⟨_, _, _, _, h⟩ := T.advance h
    cases h
  · exact T.no_wait (soles m) 0 h
  · exact T.endless_busy C m h
  · cases h
  · cases h
  · rw [((soles m).at h1).2.runs] at h2
    cases h2

/-- Its thread never ends, and no declaration says that it may run for ever. -/
theorem finish_broken {hw : S.SHw} (C : OwnHw hw) (hl : hw.bufLimit = some 7)
    (hd : ∀ c, (stage.simage p).decl.endless c = false) : ¬ S.Finishes (stage.simage p) (textHost p) hw := by
  intro h
  obtain ⟨m, _, ⟨t, h1, h2⟩ | h1⟩ := h (ever p) (endlessly p) (T.endless_run hl) endless_inside (T.endless_fair C) 0
    (fun m _ => ⟨nofun, nofun, nofun, nofun, nofun⟩) 0 0 (walk p 0) (Nat.le_refl 0) rfl fun c _ => hd c
  · rw [((soles m).at h1).2.runs] at h2
    cases h2
  · rcases h1 m (Nat.le_refl m) with h | h
    · exact T.no_wait (soles m) 0 h
    · exact T.endless_busy C m h

end Spins

theorem Spins.no_going {p : String} (T : Spins spinDecls p) : WRefuted 9 :=
  T.refuted false false false false false nofun (T.going_broken own_hw)

theorem Spins.no_progress {p : String} (T : Spins spinDecls p) : WRefuted 7 :=
  T.refuted false false false false false nofun (T.progress_broken own_hw rfl)

theorem Spins.no_finish {p : String} (T : Spins spinDecls p) : WRefuted 13 :=
  T.refuted false false false false false nofun (T.finish_broken own_hw rfl T.endless)

end Gabbro.Core.Lang.M0a
