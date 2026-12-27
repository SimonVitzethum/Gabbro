module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Steps

/-
  Legs of the list of a run on S that fail at a system call faults steer to: a message no protocol and no channel
  allows, a start of a context that runs already or that the text does not name, and an answer that is no longer the
  newest.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section calls

variable {p : String} {a : Nat} {s : S.SState} {t : S.Thread}

/-- A call that neither waits nor stops nor starts a thread takes the answer of the host. -/
theorem On.answered {cr fa cp un re : Bool} (U : On s t a) (hc : (stage.simage p).code a = some .syscall) {n : Nat}
    (hn : t.reg .rax = n) (h0 : n ≠ 0) (h3 : n ≠ 3) (h8 : n ≠ 8) (h11 : n ≠ 11) {r : Nat} {ps : List S.Pending}
    (h : (textHost p).answer s.hist n t.args (t.view s.mem) s.mapped r ps) :
    S.SStep (stage.simage p).code (textHost p) (someHw cr fa cp un re) s (.call 0 n t.args r ps)
      (S.callState (textHost p) (someHw cr fa cp un re) s 0 t r ps) := by
  have H := host_ok stage p
  subst hn
  obtain rfl := U.place
  have e1 : (textHost p).stops (t.reg .rax) t.args = none := if_neg h8
  have e2 : (textHost p).spawn s.hist (t.reg .rax) t.args = none := if_neg h3
  have e3 : (textHost p).awaits (t.reg .rax) t.args = none := if_neg h11
  have e4 : (textHost p).blocks (t.reg .rax) t.args = false := beq_false_of_ne h0
  exact .call U.first U.runs hc (by rw [e1]; exact nofun) (by rw [e2]; exact nofun)
    (fun _ => room_fits (Nat.le_succ_of_le U.room)) (by rw [e4]; exact nofun) (H.answerWord _ _ _ _ _ _ _ h)
    (fun q hq => (H.stores _ _ _ _ _ _ _ h q hq).1) h U.calm (by rw [e3]; exact nofun)

/-- Such a call is answered. -/
theorem On.call {cr fa cp un re : Bool} (U : On s t a) (hc : (stage.simage p).code a = some .syscall) {n : Nat}
    (hn : t.reg .rax = n) (h0 : n ≠ 0) (h3 : n ≠ 3) (h8 : n ≠ 8) (h11 : n ≠ 11) :
    ∃ r ps, S.SStep (stage.simage p).code (textHost p) (someHw cr fa cp un re) s (.call 0 n t.args r ps)
      (S.callState (textHost p) (someHw cr fa cp un re) s 0 t r ps) := by
  obtain ⟨r, ps, h⟩ := (host_ok stage p).total s.hist n t.args (t.view s.mem) s.mapped
  exact ⟨r, ps, U.answered hc hn h0 h3 h8 h11 h⟩

theorem contract_output (p : String) : (contractOf p).io.output = S.genericContract.io.output := by
  unfold contractOf
  match osOfText p with
  | 0 | 1 | _ + 2 => rfl

/-- The message a call of number `1` sends. -/
theorem image_output (p : String) (args : List Nat) :
    (stage.simage p).io.output 1 args = some (args.getD 0 0, args.getD 1 0, args.getD 2 0) :=
  (congrFun (congrFun (contract_output p) _) _).trans rfl

/-- The first thread makes the call that sends. -/
theorem said (na : a < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall) :
    ∃ r ps s', S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p))
      [(S.SState.start (textHost p), .glitchPc 0 .rax 1 a flat),
        (putT (S.SState.start (textHost p)) (jumped (first p) .rax 1 a),
          .call 0 1 (jumped (first p) .rax 1 a).args r ps)]
      s' := by
  have h1 : 1 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  obtain ⟨r, ps, h⟩ := ((on_start (textHost p)).jumped .rax 1 a).call hc (n := 1) (Nat.mod_eq_of_lt h1)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨r, ps, _, .cons ((on_start _).jump .rax h1 na) (.cons h (.nil _))⟩

theorem said_first (p : String) (a : Nat) : (jumped (first p) .rax 1 a).args.getD 0 0 = 0 := Nat.zero_mod _

/-- A message on a channel the text does not declare. -/
theorem steer_reachKept (L : Driven p) (na : a < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall)
    (hd : (stage.simage p).decl.channel 0 = none) : SRefuted 20 := by
  obtain ⟨r, ps, s', hs⟩ := said na hc
  refine .of_inner L hs rfl fun h => ?_
  have h1 := (show S.ReachKept _ _ from h).1 1 0 0 _ _ ⟨_, _, _, _, _, rfl, by rw [image_output, said_first]⟩
  rw [hd] at h1
  cases h1

/-- A message on a channel whose protocol allows none. -/
theorem steer_protocolsKept (L : Driven p) (na : a < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall)
    (hd : (stage.simage p).decl.protocol 0 = some []) : SRefuted 19 := by
  obtain ⟨r, ps, s', hs⟩ := said na hc
  refine .of_inner L hs rfl fun h => ?_
  have h1 := ((show S.ProtocolsKept _ _ from h) 0 [] hd).1 0 2 (.inl rfl) (by
    rintro ⟨c, _, h1, h2, h3⟩
    obtain rfl : c = 1 := by omega
    cases h3)
  unfold S.sentKinds at h1
  have hr : List.range (2 - 0) = [0, 1] := rfl
  rw [hr, List.filterMap_cons_none rfl, List.filterMap_cons_some (b := (jumped (first p) .rax 1 a).args.getD 1 0) (by
    show (match (stage.simage p).io.output 1 (jumped (first p) .rax 1 a).args with
      | some (ch', q, _) => if ch' = 0 then some q else none
      | none => none) = _
    rw [image_output, said_first]
    rfl)] at h1
  cases h1

/-- Alone, the first thread starts a second one. -/
theorem On.spawn {cr fa cp un re : Bool} (U : On s t a) (hc : (stage.simage p).code a = some .syscall)
    (hn : t.reg .rax = 3) (hb : t.buf = [])
    (hs : ∀ j, s.threads (j + 1) = none) :
    S.SStep (stage.simage p).code (textHost p) (someHw cr fa cp un re) s (.call 0 3 t.args 1 [])
      (S.callState (textHost p) (someHw cr fa cp un re) s 0 t 1 []) := by
  have h1 : 1 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  obtain rfl := U.place
  have e1 : (textHost p).stops (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e3 : (textHost p).awaits (t.reg .rax) t.args = none := by rw [hn]; rfl
  have e4 : (textHost p).blocks (t.reg .rax) t.args = false := by rw [hn]; rfl
  have e5 : (textHost p).answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped 1 [] := by
    rw [hn]
    exact ⟨rfl, h1⟩
  have h := S.SStep.call (code := (stage.simage p).code) (os := textHost p) (hw := someHw cr fa cp un re) (r := 1)
    (ps := []) U.first U.runs hc (by rw [e1]; exact nofun) (fun _ => ⟨hb, fun j h1 h2 => ?_⟩)
    (fun _ => room_fits (Nat.le_succ_of_le U.room)) (by rw [e4]; exact nofun) h1 (fun _ h => nomatch h) e5 U.calm
    (by rw [e3]; exact nofun)
  · rw [hn] at h
    exact h
  · match j with
    | 0 =>
      rw [U.first] at h1
      cases h1
    | 1 => exact ⟨rfl, Nat.lt_sub_of_add_lt (small_word (Nat.le_of_ble_eq_true rfl))⟩
    | _ + 2 =>
      have h3 := h2 1 (Nat.succ_lt_succ (Nat.succ_pos _))
      rw [hs 0] at h3
      cases h3

/-- The thread it starts. -/
theorem On.second {cr fa cp un re : Bool} (U : On s t a) (hn : t.reg .rax = 3) (hs : ∀ j, s.threads (j + 1) = none) :
    ∃ u, (S.callState (textHost p) (someHw cr fa cp un re) s 0 t 1 []).threads 1 = some u ∧
      u.entry = (t.args.getD 0 0, t.args.getD 2 0) ∧ u.done = false ∧ u.blocked = false ∧ u.buf = [] := by
  have e2 : (textHost p).spawn s.hist (t.reg .rax) t.args = some (t.args.getD 0 0, t.args.getD 1 0) := by rw [hn]; rfl
  unfold S.callState
  dsimp only
  rw [if_neg Nat.one_ne_zero, e2]
  dsimp only
  rw [if_pos ⟨by rw [hs 0]; rfl, fun j h => by obtain rfl := Nat.lt_one_iff.mp h; rw [U.first]; rfl⟩]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The first thread starts another one at the address `e`. -/
theorem started {e : Nat} (na : a < 2 ^ 64) (ne : e < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall) :
    ∃ s₀ s₁ s₂ s₃ args, S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p))
      [(s₀, .glitch 0 .rdi e), (s₁, .glitchPc 0 .rax 3 a flat), (s₂, .call 0 3 args 1 []), (s₃, .hwFlip 18 0)] s₃ ∧
      s₂.threads 1 = none ∧ ∃ u, s₃.threads 1 = some u ∧ u.entry = (e, 0) := by
  have h3 : 3 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  have U := (on_start (textHost p)).turned .rdi e
  have V := U.jumped .rax 3 a
  have hn : (jumped ((first p).set .rdi e) .rax 3 a).reg .rax = 3 := Nat.mod_eq_of_lt h3
  have hx : (jumped ((first p).set .rdi e) .rax 3 a).args.getD 0 0 = e := Nat.mod_eq_of_lt ne
  have hz : (jumped ((first p).set .rdi e) .rax 3 a).args.getD 2 0 = 0 := Nat.zero_mod _
  obtain ⟨u, hu, he, -⟩ := V.second (p := p) hn fun _ => rfl
  rw [hx, hz] at he
  exact ⟨_, _, _, _, _, .cons ((on_start _).turn .rdi ne) (.cons (U.jump .rax h3 na)
    (.cons (V.spawn hc hn rfl fun _ => rfl) (.cons (.hwFlip (.inr ⟨rfl, rfl⟩)) (.nil _)))), rfl, u, hu, he⟩

/-- A thread no context of the text names. -/
theorem steer_ctxKnown (L : Driven p) (na : a < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall) {e : Nat}
    (ne : e < 2 ^ 64) (hd : (stage.simage p).decl.ctxOf (e, 0) = none) : SRefuted 23 := by
  obtain ⟨_, _, _, _, _, hs, -, u, hu, he⟩ := started na ne hc
  refine .of_inner L hs rfl fun h => ?_
  obtain ⟨c, h1⟩ := (show S.CtxKnown _ _ from h) 3 1 u hu
  rw [he, hd] at h1
  cases h1

/-- The first context started once more. -/
theorem steer_oncePerStart (L : Driven p) (na : a < 2 ^ 64) (hc : (stage.simage p).code a = some .syscall) :
    SRefuted 22 := by
  obtain ⟨_, _, _, s₃, _, hs, hn, u, hu, he⟩ := started na nought_word hc
  refine .of_inner L hs rfl fun h => ?_
  refine (show S.OncePerStart _ _ from h).2 2 1 ⟨_, _, _, _, _, _, rfl, by rw [hn]; rfl, ?_⟩ ?_
  · show (s₃.threads 1).isSome = true
    rw [hu]
    rfl
  · show (s₃.threads 1).bind _ = _
    rw [hu, ← he]
    rfl

end calls

end Gabbro.Core.Lang.M0a
