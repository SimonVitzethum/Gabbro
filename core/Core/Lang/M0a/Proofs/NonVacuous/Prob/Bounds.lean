module

public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Asked
public import Core.Lang.M0a.Proofs.NonVacuous.Single.Flow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.TakeWhile

/-
  Refused texts that break one bound in probability over machine A: an end within a number of steps, an end at all, a
  number of steps, the likelihood of what is sent for two private answers, and the likelihood of a guess.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {fresh : Bool} {ℓ : Nat} {f g : Nat → Choice}

theorem alike_views {n m : Nat} (h : advView decl hw (runOf f n) = advView decl hw (runOf g m)) : n = m := by
  have h1 := congrArg (fun v => v.1.length) h
  simp only [advView, List.length_map, runOf_length] at h1
  exact h1

/-- An adversary that follows a sequence decides from its view. -/
theorem follow_reads (hd : Undrawn fresh decl f) : (follow f).BlindF fresh code decl hw u₀ ℓ := by
  intro h h' hr hr' hv _
  rw [follow_reached hd hr, follow_reached hd hr'] at hv
  have h1 : follow f h' = follow f h := congrArg f (alike_views hv).symm
  rw [h1]
  refine ⟨rfl, fun x y hx hy => ?_, rfl, fun _ _ => rfl, .inl rfl, fun x y hx hy => ?_, rfl, fun x y hx hy => ?_⟩
  all_goals exact Option.some.inj (hx.symm.trans hy)

/-- Two sequences whose choices are alike one by one, but for one private answer. -/
theorem follow_alike (hf : Undrawn fresh decl f) (hg : Undrawn fresh decl g) {q : Nat}
    (h1 : ∀ n, actOf (f n).1 = actOf (g n).1 ∧ allocBase (f n).1 = none ∧ glitchOf (f n).1 = glitchOf (g n).1 ∧
      viewOf decl (f n) = viewOf decl (g n) ∧ allocOutcome (f n).1 = none ∧ SameLeft (f n) (g n))
    (h2 : ∀ n, privPayload decl (f n).1 = privPayload decl (g n).1 ∨
      n = 0 ∧ ∃ c m, (f n).1 = some (.env (.recv c m)) ∧ m.qid = q) :
    (follow f).AlikeF fresh code decl hw u₀ ℓ (some (q, 0)) (follow g) := by
  intro h h' hr hr' hv _
  rw [follow_reached hf hr, follow_reached hg hr'] at hv
  have h3 := alike_views hv
  have h4 : follow g h' = g h.length := congrArg g h3.symm
  rw [h4]
  obtain ⟨a, b, c, d, e, l⟩ := h1 h.length
  refine ⟨a, fun x y hx _ => ?_, c, fun _ _ => d, ?_, fun x y hx _ => ?_, l⟩
  · exact nomatch b.symm.trans hx
  · refine (h2 h.length).imp_right fun ⟨h5, c, m, h6, h7⟩ => ⟨q, 0, c, m, rfl, ?_, h6, h7⟩
    rw [List.eq_nil_of_length_eq_zero h5]
    rfl
  · exact nomatch e.symm.trans hx

/-- A history in which the hardware does nothing of its own counts whole. -/
theorem beforeHw_all (h : ∀ n, (f n).byHardware = false) (n : Nat) : beforeHw (runOf f n) = runOf f n := by
  refine List.takeWhile_eq_self_iff.mpr fun x hx => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  rw [h k]
  rfl

end Gabbro.Core.Ref

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- The same of a field that asks which entry a context belongs to, where the text declares none. -/
local macro "field_of" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; unfold headOfText familiesOfText; rw [($S).lines]; rfl))

/-- Without a declared number of faults every history is within the envelope. -/
theorem within_all {d : Decl} (h : d.faults = none) (es : List (Option CEv)) : WithinEnvelope d es :=
  fun _ _ h1 => nomatch h.symm.trans h1

/-- The choices of the context that jumps for ever. -/
def roundsOn (n : Nat) : Choice := (some (didEv (spinning n) none false), spinning (n + 1))

theorem spins_before : ∀ n, before (spinning 0) roundsOn n = spinning n
  | 0 => rfl
  | _ + 1 => rfl

theorem spins_undrawn {d : Decl} {fresh : Bool} : Undrawn fresh d roundsOn := undrawn_of fun _ => rfl

theorem spins_acts (n : Nat) : actsCount 0 (beforeHw (runOf roundsOn n)) = n := by
  rw [beforeHw_all fun _ => rfl]
  unfold actsCount
  rw [List.filter_eq_self.mpr, runOf_length]
  intro x hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  rfl

theorem spins_goes {code : Code} {d : Decl} {h : Hw} {u₀ : CSys} (hu : u₀.ref.started 0 = true) (n : Nat) :
    StepsWithoutEnd code d h u₀ 0 n (beforeHw (runOf roundsOn n)) := by
  refine ⟨.inl ?_, .inl (Nat.le_of_eq (spins_acts n).symm), fun ch hc => ?_⟩
  · rw [beforeHw_all fun _ => rfl]
    cases n with
    | zero => exact hu
    | succ n =>
      rw [lastState_runOf]
      show (spinning (n + 1)).ref.started 0 = true
      rw [(spinning_at _).1]
      rfl
  · rw [beforeHw_all fun _ => rfl] at hc
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact nofun

/-- The adversary that lets the context jump is a valid one. -/
theorem spins_valid (S : Solo ds spinText) (hl : ds.length = 1) (hb : beginAt ds = spinning 0) {fresh : Bool} :
    (follow roundsOn).ValidF fresh (stage.code (refText ds spinText)) (stage.decl (refText ds spinText))
      (shakyHw (refText ds spinText) false) (stage.init (refText ds spinText)) := by
  rw [S.init, hb]
  refine follow_valid spins_undrawn fun n => ?_
  rw [spins_before]
  exact .inl (spinning_run S hl n)

/-- **A context that is to end in one step goes on.** -/
theorem ends_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ ProbOnly (stage.decl p) 0 ∧
    h.cpuFaults = false ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h) := by
  have P : Unrowed [.ends 0 1 1 1] spinText := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.shaky false, ⟨fun h => absurd rfl h, fun _ _ => by field S, fun _ _ => by field S,
    fun _ _ => by field S, fun _ _ => by field S⟩, rfl, fun h => ?_⟩
  have h1 := (h.2 (follow roundsOn) (spins_valid S rfl rfl) (follow_once spins_undrawn)
    fun _ _ => within_all (by field S) _).1 0 1 1 1
    (by rw [show (stage.decl (refText [.ends 0 1 1 1] spinText)).ends = [(0, 1, 1, 1)] by field S]; exact .head _) 1
  rw [follow_prob spins_undrawn, if_pos (spins_goes (by rw [S.init]; rfl) 1), Nat.cast_one, div_one, sub_self] at h1
  exact absurd h1 (not_le.mpr one_pos)

/-- **A context that is to end jumps for ever.** -/
theorem terminates_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧
    ProbOnly (stage.decl p) 1 ∧ h.cpuFaults = false ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h) := by
  have P : Unrowed [.terminates 0] spinText := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.shaky false, ⟨fun _ => by field S, fun h => absurd rfl h, fun _ _ => by field S,
    fun _ _ => by field S, fun _ _ => by field S⟩, rfl, fun h => ?_⟩
  obtain ⟨n, h1⟩ := (h.2 (follow roundsOn) (spins_valid S rfl rfl) (follow_once spins_undrawn)
    fun _ _ => within_all (by field S) _).2.1 0
    (by field_of S) _ one_half_pos
  have h1 := h1 n
  rw [follow_prob spins_undrawn, if_pos (spins_goes (by rw [S.init]; rfl) n)] at h1
  exact absurd h1 (not_le.mpr one_half_lt_one)

/-- **A context of which no step is expected takes one.** -/
theorem expected_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧
    ProbOnly (stage.decl p) 2 ∧ h.cpuFaults = false ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h) := by
  have P : Unrowed [.expected 0 0] spinText := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.shaky false, ⟨fun _ => by field S, fun _ _ => by field S, fun h => absurd rfl h,
    fun _ _ => by field S, fun _ _ => by field S⟩, rfl, fun h => ?_⟩
  have h1 := (h.2 (follow roundsOn) (spins_valid S rfl rfl) (follow_once spins_undrawn)
    fun _ _ => within_all (by field S) _).2.2.1 0 0
    (by field_of S) 1
  rw [follow_expects spins_undrawn, spins_acts, Nat.cast_one, Nat.cast_zero] at h1
  exact absurd h1 (not_le.mpr one_pos)

/-- An answer of the outside that arrives. -/
def arrives (u : CSys) (m : Msg) : Choice :=
  (some (.env (.recv 0 m)), ⟨(Step.recv 0 m).apply u.ref, u.ctl, u.uarch, u.timeline⟩)

theorem arrives_step {code : Code} {d : Decl} {h : Hw} {u : CSys} {m : Msg} (h1 : u.ref.started 0 = true)
    (h2 : m.label = d.qlabel m.qid) (h3 : m.payload < 2 ^ 64)
    (h4 : d.random m.qid = [] ∨ h.freshRandom = false) :
    CStep code d h u (arrives u m).1 (arrives u m).2 :=
  .env (r := .recv 0 m) ⟨h1, h2, h3, fun h5 h6 => (h4.elim h5 fun h => nomatch h.symm.trans h6).elim⟩
    ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩

/-- A text that sends on what it is told. -/
def passOnText : List Stmt := [.take (.num 0) (.num 0), .msgPayload (.num 1) (.num 0),
  .send (.num 0) (.num 1) 0 0 false none, .stop]

/-- The text, whose first answer is private. -/
abbrev passOn : String := refText [.label 0 1, .privacy 0 1 1] passOnText

/-- The choice number `n` in the state `u`, where the answer is `v`; behind the message nothing happens. -/
def passes (v : Nat) : Nat → CSys → Choice
  | 0, u => arrives u ⟨0, 1, v⟩
  | 1, u => doing u none { u.ctl 0 with
        msg := upd (u.ctl 0).msg 0 (some ⟨0, 1, v⟩),
        msgLab := upd (u.ctl 0).msgLab 0 (joinLabel ((u.ctl 0).lab 0) (u.ctl 0).ctlLab),
        taken := upd (u.ctl 0).taken 0 u.ref.received.length, pc := (u.ctl 0).pc + 1 } true
  | 2, u => doing u none ((u.ctl 0).set 1 (((u.ctl 0).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel
        (((u.ctl 0).msg 0).elim 0 Msg.label) ((u.ctl 0).msgLab 0)) (u.ctl 0).ctlLab)).next false
  | 3, u => doing u (some (.send 0 ⟨(u.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 ((u.ctl 0).lab 0))
        (if false && (u.ctl 0).rel 1 then 0 else (u.ctl 0).lab 1)) (u.ctl 0).ctlLab, (u.ctl 0).reg 1⟩ 0
        (false && (u.ctl 0).rel 1) none)) (u.ctl 0).next false
  | _, u => (none, u)

/-- The states, and the choices. -/
def passAt (v : Nat) : Nat → CSys
  | 0 => beginAt [.label 0 1, .privacy 0 1 1]
  | n + 1 => (passes v n (passAt v n)).2

def passing (v n : Nat) : Choice := passes v n (passAt v n)

theorem passing_before (v : Nat) : ∀ n, before (passAt v 0) (passing v) n = passAt v n
  | 0 => rfl
  | _ + 1 => rfl

theorem passing_undrawn {d : Decl} (hr : d.random 0 = []) (v : Nat) {fresh : Bool} :
    Undrawn fresh d (passing v) := by
  refine undrawn_of fun n => ?_
  match n with
  | 1 | 2 | 3 | _ + 4 => rfl
  | 0 => exact if_pos hr

theorem passing_steps (S : Solo [.label 0 1, .privacy 0 1 1] passOnText) {h : Hw} (hh : PlainHw h)
    (hr : (stage.decl passOn).random 0 = [])
    (hq : (stage.decl passOn).qlabel 0 = 1) {v : Nat} (hv : v < 2 ^ 64) (n : Nat) :
    CStepOrWait (stage.code passOn) (stage.decl passOn) h
      (before (passAt v 0) (passing v) n) (passing v n).1 (passing v n).2 := by
  rw [passing_before]
  match n with
  | 0 => exact .inl (arrives_step rfl hq.symm hv (.inl hr))
  | 1 => exact .inl (S.act (u := passAt v 1) hh rfl rfl rfl rfl (take_newest 0 0 (some ⟨0, 1, v⟩) rfl rfl))
  | 2 => exact .inl (S.act (u := passAt v 2) hh rfl rfl rfl rfl (.msgPayload 1 0))
  | 3 => exact .inl (S.act (u := passAt v 3) hh rfl rfl rfl rfl (.send 0 1 0 0 false none))
  | _ + 4 => exact .inr ⟨rfl, rfl⟩

theorem passing_sends (v : Nat) : sendsOf (runOf (passing v) 4) = [(0, 0, 0, v % 2 ^ 64)] := rfl

/-- The choices for two answers look the same. -/
theorem passes_alike {d : Decl} (hp : (d.privacy 0).isSome = true) (v w n : Nat) (u u' : CSys) :
    actOf (passes v n u).1 = actOf (passes w n u').1 ∧ allocBase (passes v n u).1 = none ∧
      glitchOf (passes v n u).1 = glitchOf (passes w n u').1 ∧ viewOf d (passes v n u) = viewOf d (passes w n u') ∧
      allocOutcome (passes v n u).1 = none ∧ SameLeft (passes v n u) (passes w n u') := by
  match n with
  | 0 =>
    have seen : ∀ v u, viewOf d (passes v 0 u) = some (.env (.recv 0 ⟨0, 1, 0⟩)) := fun v u => if_pos (.inr hp)
    exact ⟨rfl, rfl, rfl, by rw [seen, seen], rfl, rfl, nofun⟩
  | 1 | 2 | 3 | _ + 4 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem passes_private (d : Decl) (v w n : Nat) (u u' : CSys) :
    privPayload d (passes v n u).1 = privPayload d (passes w n u').1 ∨
      n = 0 ∧ ∃ c m, (passes v n u).1 = some (.env (.recv c m)) ∧ m.qid = 0 := by
  match n with
  | 0 => exact .inr ⟨rfl, _, _, rfl, rfl⟩
  | 1 | 2 | 3 | _ + 4 => exact .inl rfl

/-- **What is sent tells one private answer from another.** -/
theorem privacy_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧
    ProbOnly (stage.decl p) 3 ∧ h.cpuFaults = false ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h) := by
  have P : Unrowed [.label 0 1, .privacy 0 1 1] passOnText := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.shaky false, ⟨fun _ => by field S, fun _ _ => by field S, fun _ _ => by field S,
    fun h => absurd rfl h, fun _ _ => by field S⟩, rfl, fun h => ?_⟩
  have hr : (stage.decl passOn).random 0 = [] := by field S
  have hp : (stage.decl passOn).privacy 0 = some (1, 1) := by field S
  have hq : (stage.decl passOn).qlabel 0 = 1 := by
    show labelOfText _ _ = _
    unfold labelOfText channelOfText
    rw [S.lines]
    rfl
  have hw : ∀ es, WithinEnvelope (stage.decl passOn) es := within_all (by field S)
  have kept : timeKept passOn (shakyHw passOn false) :=
    fun h1 => by
      unfold opensTiming at h1
      rw [S.lines] at h1
      cases h1
  have val : ∀ v, v < 2 ^ 64 → (follow (passing v)).ValidF
      (shakyHw passOn false).freshRandom (stage.code passOn)
      (stage.decl passOn) (shakyHw passOn false)
      (stage.init passOn) := fun v hv => by
    rw [S.init]
    exact follow_valid (passing_undrawn hr v) (passing_steps S (shaky_plain _ _) hr hq hv)
  have h1 := (h.2 (follow (passing 0)) (val 0 (Nat.two_pow_pos 64)) (follow_once (passing_undrawn hr 0))
    fun _ _ => hw _).2.2.2.1 0 1 1
    (follow (passing 1)) hp kept (follow_reads (passing_undrawn hr 0)) (val 1 (Nat.one_lt_two_pow (by omega)))
    (follow_once (passing_undrawn hr 1)) (fun _ _ => hw _) (follow_reads (passing_undrawn hr 1))
    ⟨0, follow_alike (passing_undrawn hr 0) (passing_undrawn hr 1) (fun n => passes_alike (by rw [hp]; rfl) 0 1 n _ _)
      fun n => passes_private _ 0 1 n _ _⟩ 4 fun o => o.1 = [(0, 0, 0, 0)]
  have sent : sendsOf (runOf (passing 0) 4) = [(0, 0, 0, 0)] := by rw [passing_sends, Nat.zero_mod]
  have other : ¬ sendsOf (runOf (passing 1) 4) = [(0, 0, 0, 0)] := by
    rw [passing_sends, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    exact nofun
  rw [follow_prob (passing_undrawn hr 0), follow_prob (passing_undrawn hr 1), if_pos sent, if_neg other, mul_zero] at h1
  exact absurd h1 (not_le.mpr one_pos)

/-- One answer, and then nothing. -/
def drawn (u : CSys) : Nat → Choice
  | 0 => arrives u ⟨0, 1, 0⟩
  | _ + 1 => (none, (arrives u ⟨0, 1, 0⟩).2)

/-- Hardware on which nobody answers for how a random answer is drawn. -/
abbrev fixedHw (p : String) : Hw := { shakyHw p false with freshRandom := false }

theorem Unrowed.fixed (P : Unrowed ds ss) : stage.rowsHold (refText ds ss) (fixedHw (refText ds ss)) := by
  refine ⟨fun i hi => ?_, ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl⟩
  have hi : i ∈ rowsOfText (refText ds ss) := hi
  rw [P.rows] at hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact rfl
  · rcases List.mem_singleton.mp hi with rfl
    exact rfl

/-- A text whose first answer is random and is to be hard to guess. -/
abbrev guessed : String := refText [.label 0 1, .random 0 [1], .guess 0 1 2 1] [.const (.num 0) 0, .stop]

/-- **An answer that is always the same is guessed.** -/
theorem guess_broken : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧
    ProbOnly (stage.decl p) 4 ∧ h.cpuFaults = false ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h) := by
  have P : Unrowed [.label 0 1, .random 0 [1], .guess 0 1 2 1] [.const (.num 0) 0, .stop] := unrowed_of rfl
  have S := P.solo
  refine ⟨_, _, P.no, P.well, P.fixed, ⟨fun _ => by field S, fun _ _ => by field S, fun _ _ => by field S,
    fun _ _ => by field S, fun h => absurd rfl h⟩, rfl, fun h => ?_⟩
  have hd : ∀ {d u}, Undrawn false d (drawn u) := fun _ => rfl
  have kept : timeKept guessed
      (fixedHw guessed) := fun h1 => by
    unfold opensTiming at h1
    rw [S.lines] at h1
    cases h1
  rw [S.init] at h
  have h1 := (h.2 (follow (drawn (beginAt [.label 0 1, .random 0 [1], .guess 0 1 2 1])))
    (follow_valid hd fun n => ?_) nofun
    fun _ _ => within_all (by field S) _).2.2.2.2 0 1 2 1 (by field S) kept
      (by rw [show (stage.decl guessed).random 0 = [1] by
        field S]; exact nofun) (follow_reads hd) (fun _ => 0) 1
  · rw [follow_prob hd, if_pos ⟨Nat.le_refl 1, rfl⟩, Nat.cast_one, Nat.cast_ofNat] at h1
    exact absurd h1 (not_le.mpr one_half_lt_one)
  · match n with
    | 0 =>
      refine .inl (arrives_step rfl (.symm ?_) (Nat.two_pow_pos 64) (.inr rfl))
      show labelOfText _ _ = _
      unfold labelOfText channelOfText
      rw [S.lines]
      rfl
    | 1 | _ + 2 => exact .inr ⟨rfl, rfl⟩

/-- Each bound in probability of machine A is broken by a refused text that declares it alone. -/
theorem bounds_broken : ∀ k, k < 5 → ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧
    ProbOnly (stage.decl p) k ∧ h.cpuFaults = false ∧ ¬ ProbGuarantees (stage.code p) (stage.decl p) h (stage.init p) 0
      (WithinEnvelope (stage.decl p)) (timeKept p h)
  | 0, _ => ends_broken
  | 1, _ => terminates_broken
  | 2, _ => expected_broken
  | 3, _ => privacy_broken
  | 4, _ => guess_broken
  | _ + 5, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 _))

end Gabbro.Core.Lang.M0a
