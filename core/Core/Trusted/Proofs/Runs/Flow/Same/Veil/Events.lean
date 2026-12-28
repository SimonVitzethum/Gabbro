module

public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.OfEvents

/-
  Two executions of B that differ in the payload of answers above an observer and of what is sent on channels above it
  alone (`Execution.Beside`): their cells, updates, order and domains are the same.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event without the payload an observer at `ℓ` must not learn: of an answer above `ℓ`, and of what goes out on a
    channel above `ℓ`. -/
def Ev.hide (chan : Nat → Nat) (ℓ : Nat) : Ev → Ev
  | .send c m ch rel a => .send c (if Flows (chan ch) ℓ then m else { m with payload := 0 }) ch rel a
  | .recv c m => .recv c (if Flows m.label ℓ then m else { m with payload := 0 })
  | e => e

/-- The event carries no message. -/
def Ev.silent : Ev → Bool
  | .send .. | .recv .. => false
  | _ => true

/-- Event lists that differ in such payloads alone. -/
def BesideAt (chan : Nat → Nat) (ℓ : Nat) (E E' : Nat → Option Ev) : Prop :=
  ∀ i, (E' i).map (Ev.hide chan ℓ) = (E i).map (Ev.hide chan ℓ)

variable {chan : Nat → Nat} {ℓ : Nat} {E E' : Nat → Option Ev}

theorem Ev.of_hide {e e' : Ev} (h : e'.hide chan ℓ = e.hide chan ℓ) : e' = e ∨
    (∃ c m m' ch rel a, e = .send c m ch rel a ∧ e' = .send c m' ch rel a ∧ m'.qid = m.qid ∧ m'.label = m.label ∧
      (Flows (chan ch) ℓ → m' = m)) ∨
    ∃ c m m', e = .recv c m ∧ e' = .recv c m' ∧ m'.qid = m.qid ∧ m'.label = m.label ∧ (Flows m.label ℓ → m' = m) := by
  cases e with
  | send c m ch rel a =>
    refine .inr (.inl ?_)
    cases e' with
    | send c' m' ch' rel' a' =>
      injection h with h1 h2 h3 h4 h5
      subst h1; subst h3; subst h4; subst h5
      by_cases hc : Flows (chan ch') ℓ
      · rw [if_pos hc, if_pos hc] at h2
        subst h2
        exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · rw [if_neg hc, if_neg hc] at h2
        exact ⟨_, _, _, _, _, _, rfl, rfl, (Message.mk.inj h2).1, (Message.mk.inj h2).2.1, fun h => (hc h).elim⟩
    | _ => cases h
  | recv c m =>
    refine .inr (.inr ?_)
    cases e' with
    | recv c' m' =>
      injection h with h1 h2
      subst h1
      have hl : m'.label = m.label := by
        have h3 := congrArg Message.label h2
        split at h3 <;> split at h3 <;> exact h3
      by_cases hc : Flows m.label ℓ
      · rw [if_pos hc, if_pos (hl ▸ hc)] at h2
        subst h2
        exact ⟨_, _, _, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · rw [if_neg hc, if_neg (hl ▸ hc)] at h2
        exact ⟨_, _, _, rfl, rfl, (Message.mk.inj h2).1, hl, fun h => (hc h).elim⟩
    | _ => cases h
  | _ =>
    refine .inl ?_
    cases e' <;> first | exact h | cases h

theorem Ev.hide_ctx (e : Ev) : (e.hide chan ℓ).ctx = e.ctx ∧ (e.hide chan ℓ).ofHw = e.ofHw := by
  cases e <;> exact ⟨rfl, rfl⟩

namespace BesideAt

theorem symm (h : BesideAt chan ℓ E E') : BesideAt chan ℓ E' E := fun i => (h i).symm

/-- At each index the two hold the same event, or two messages that differ in the payload alone. -/
theorem cases (h : BesideAt chan ℓ E E') (i : Nat) : E' i = E i ∨
    (∃ c m m' ch rel a, E i = some (.send c m ch rel a) ∧ E' i = some (.send c m' ch rel a) ∧ m'.qid = m.qid ∧
      m'.label = m.label ∧ (Flows (chan ch) ℓ → m' = m)) ∨
    ∃ c m m', E i = some (.recv c m) ∧ E' i = some (.recv c m') ∧ m'.qid = m.qid ∧ m'.label = m.label ∧
      (Flows m.label ℓ → m' = m) := by
  have h1 := h i
  cases h2 : E i with
  | none =>
    rw [h2] at h1
    exact .inl (Option.map_eq_none_iff.mp h1)
  | some e =>
    rw [h2] at h1
    obtain ⟨e', h3, h4⟩ := Option.map_eq_some_iff.mp h1
    rw [h3]
    rcases Ev.of_hide h4 with rfl | ⟨c, m, m', ch, rel, a, rfl, rfl, h5⟩ | ⟨c, m, m', rfl, rfl, h5⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨c, m, m', ch, rel, a, rfl, rfl, h5⟩)
    · exact .inr (.inr ⟨c, m, m', rfl, rfl, h5⟩)

/-- An event that carries no message stands in both. -/
theorem at_ (h : BesideAt chan ℓ E E') {i : Nat} {e : Ev} (he : e.silent = true) : E' i = some e ↔ E i = some e := by
  rcases h.cases i with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩
  · rw [h1]
  · rw [h1, h2]
    constructor <;> intro h3 <;> cases h3 <;> cases he
  · rw [h1, h2]
    constructor <;> intro h3 <;> cases h3 <;> cases he

/-- The same, for each event that carries no message: the rewriting rules of what follows. -/
theorem all (h : BesideAt chan ℓ E E') :
    (∀ i a b c d f g m n p q r, E' i = some (.alloc a b c d f g m n p q r) ↔ E i = some
        (.alloc a b c d f g m n p q r)) ∧
    (∀ i a b c d f g m n p q r s, E' i = some (.allocFresh a b c d f g m n p q r s) ↔ E i = some
        (.allocFresh a b c d f g m n p q r s)) ∧
    (∀ i a b c d, E' i = some (.free a b c d) ↔ E i = some (.free a b c d)) ∧
    (∀ i a b c d, E' i = some (.access a b c d) ↔ E i = some (.access a b c d)) ∧
    (∀ i a b c d f, E' i = some (.grant a b c d f) ↔ E i = some (.grant a b c d f)) ∧
    (∀ i a b c, E' i = some (.quarantine a b c) ↔ E i = some (.quarantine a b c)) ∧
    (∀ i a b, E' i = some (.endCtx a b) ↔ E i = some (.endCtx a b)) ∧
    (∀ i a b c, E' i = some (.spawn a b c) ↔ E i = some (.spawn a b c)) ∧
    (∀ i a b, E' i = some (.join a b) ↔ E i = some (.join a b)) ∧
    (∀ i a b c, E' i = some (.switchDomain a b c) ↔ E i = some (.switchDomain a b c)) ∧
    (∀ i a b, E' i = some (.clockRead a b) ↔ E i = some (.clockRead a b)) ∧
    (∀ i a b c d f g m, E' i = some (.crypto a b c d f g m) ↔ E i = some (.crypto a b c d f g m)) ∧
    (∀ i a b c, E' i = some (.wrap a b c) ↔ E i = some (.wrap a b c)) ∧
    (∀ i a b c, E' i = some (.lockAcquire a b c) ↔ E i = some (.lockAcquire a b c)) ∧
    (∀ i a b, E' i = some (.lockRelease a b) ↔ E i = some (.lockRelease a b)) ∧
    (∀ i a b, E' i = some (.ask a b) ↔ E i = some (.ask a b)) ∧
    (∀ i a b c d f g m, E' i = some (.ctEq a b c d f g m) ↔ E i = some (.ctEq a b c d f g m)) ∧
    (∀ i a b c, E' i = some (.protect a b c) ↔ E i = some (.protect a b c)) ∧
    (∀ i a b, E' i = some (.fence a b) ↔ E i = some (.fence a b)) ∧
    (∀ i a b c, E' i = some (.revoke a b c) ↔ E i = some (.revoke a b c)) ∧
    (∀ i a b, E' i = some (.erase a b) ↔ E i = some (.erase a b)) ∧
    (∀ i a b, E' i = some (.mark a b) ↔ E i = some (.mark a b)) ∧
    (∀ i a b, E' i = some (.require a b) ↔ E i = some (.require a b)) ∧
    (∀ i a b, E' i = some (.persist a b) ↔ E i = some (.persist a b)) ∧
    (∀ i, E' i = some .crash ↔ E i = some .crash) ∧
    (∀ i, E' i = some .crashWarm ↔ E i = some .crashWarm) ∧
    (∀ i a b, E' i = some (.clause a b) ↔ E i = some (.clause a b)) ∧
    (∀ i a b c d, E' i = some (.share a b c d) ↔ E i = some (.share a b c d)) ∧
    (∀ i a b, E' i = some (.fault a b) ↔ E i = some (.fault a b)) ∧
    (∀ i a b, E' i = some (.lockWait a b) ↔ E i = some (.lockWait a b)) ∧
    (∀ i a b c, E' i = some (.tick a b c) ↔ E i = some (.tick a b c)) ∧
    (∀ i a b c, E' i = some (.touch a b c) ↔ E i = some (.touch a b c)) ∧
    (∀ i a b c d f g m, E' i = some (.spec a b c d f g m) ↔ E i = some (.spec a b c d f g m)) ∧
    (∀ i a b, E' i = some (.noise a b) ↔ E i = some (.noise a b)) ∧
    (∀ i a, E' i = some (.writeBack a) ↔ E i = some (.writeBack a)) ∧
    (∀ i a b c d f, E' i = some (.glitch a b c d f) ↔ E i = some (.glitch a b c d f)) ∧
    (∀ i a b c d f g, E' i = some (.glitchPc a b c d f g) ↔ E i = some (.glitchPc a b c d f g)) ∧
    (∀ i a b c d, E' i = some (.preempt a b c d) ↔ E i = some (.preempt a b c d)) ∧
    (∀ i a b c d f g m n p q, E' i = some (.allocFail a b c d f g m n p q) ↔ E i = some
        (.allocFail a b c d f g m n p q)) ∧
    (∀ i a b, E' i = some (.devWrite a b) ↔ E i = some (.devWrite a b)) ∧
    (∀ i a, E' i = some (.drainDev a) ↔ E i = some (.drainDev a)) ∧
    (∀ i a b c, E' i = some (.drainDevTo a b c) ↔ E i = some (.drainDevTo a b c)) ∧
    (∀ i a b c, E' i = some (.flushDev a b c) ↔ E i = some (.flushDev a b c)) ∧
    (∀ i a b, E' i = some (.undRead a b) ↔ E i = some (.undRead a b)) ∧
    (∀ i a b, E' i = some (.undWrite a b) ↔ E i = some (.undWrite a b)) ∧
    (∀ i a b c d f g, E' i = some (.undSet a b c d f g) ↔ E i = some (.undSet a b c d f g)) ∧
    (∀ i a b c, E' i = some (.undRegRead a b c) ↔ E i = some (.undRegRead a b c)) ∧
    (∀ i a b, E' i = some (.copyOut a b) ↔ E i = some (.copyOut a b)) ∧
    (∀ i a b, E' i = some (.physObs a b) ↔ E i = some (.physObs a b)) ∧
    (∀ i a b c, E' i = some (.physObsCF a b c) ↔ E i = some (.physObsCF a b c)) ∧
    (∀ i, E' i = some .restore ↔ E i = some .restore) ∧
    (∀ i, E' i = some .fork ↔ E i = some .fork) ∧
    (∀ i a b c, E' i = some (.aliasPage a b c) ↔ E i = some (.aliasPage a b c)) ∧
    (∀ i a b, E' i = some (.hwFlip a b) ↔ E i = some (.hwFlip a b)) ∧
    (∀ i a, E' i = some (.resetDev a) ↔ E i = some (.resetDev a)) ∧
    (∀ i a b, E' i = some (.clockJump a b) ↔ E i = some (.clockJump a b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> exact h.at_ rfl

/-- What looks at no payload holds of the event of both. -/
theorem some_ (h : BesideAt chan ℓ E E') {P : Ev → Prop}
    (hP : ∀ e e', e'.hide chan ℓ = e.hide chan ℓ → P e → P e') (i : Nat) :
    (∃ e, E' i = some e ∧ P e) ↔ ∃ e, E i = some e ∧ P e := by
  have one : ∀ {E E' : Nat → Option Ev}, BesideAt chan ℓ E E' → (∃ e, E i = some e ∧ P e) → ∃ e, E' i = some
      e ∧ P e := by
    rintro E E' h ⟨e, h1, h2⟩
    have h3 := h i
    rw [h1] at h3
    obtain ⟨e', h4, h5⟩ := Option.map_eq_some_iff.mp h3
    exact ⟨e', h4, hP e e' h5 h2⟩
  exact ⟨one h.symm, one h⟩

theorem ctx_ (h : BesideAt chan ℓ E E') (i : Nat) (P : Ctx → Bool → Prop) :
    (∃ e, E' i = some e ∧ P e.ctx e.ofHw) ↔ ∃ e, E i = some e ∧ P e.ctx e.ofHw :=
  h.some_ (P := fun e => P e.ctx e.ofHw) (fun e e' h1 h2 => by
    rw [← (Ev.hide_ctx (chan := chan) (ℓ := ℓ) e').1, ← (Ev.hide_ctx (chan := chan) (ℓ := ℓ) e').2, h1,
      (Ev.hide_ctx e).1, (Ev.hide_ctx e).2]
    exact h2) i

theorem crash (h : BesideAt chan ℓ E E') (k : Nat) :
    (E' k = some .crash ∨ E' k = some .crashWarm) ↔ (E k = some .crash ∨ E k = some .crashWarm) := by
  rw [h.at_ rfl, h.at_ rfl]

theorem deviceAt (h : BesideAt chan ℓ E E') (i : Nat) (hd : Handle) : DeviceAt E' i hd ↔ DeviceAt E i hd := by
  unfold DeviceAt
  simp only [h.all]

theorem deviceWord (h : BesideAt chan ℓ E E') (i l : Nat) : DeviceWord E' i l ↔ DeviceWord E i l := by
  unfold DeviceWord
  simp only [h.all]

theorem identStep (h : BesideAt chan ℓ E E') (l : Nat) (hd : Handle) (e : Event) (w : Nat) :
    identStep E' l hd e w = identStep E l hd e w := by
  funext st k
  unfold Axiomatic.identStep
  rcases h.cases k with h1 | ⟨_, _, _, _, _, _, h1, h2, -⟩ | ⟨_, _, _, h1, h2, -⟩
  · rw [h1]
  · rw [h1, h2]
  · rw [h1, h2]

theorem identAlive (h : BesideAt chan ℓ E E') (l : Nat) (hd : Handle) (e : Event) (w u : Nat) :
    identAlive E' l hd e w u = identAlive E l hd e w u := by
  unfold Axiomatic.identAlive identState
  rw [h.identStep]

theorem newestDevWriteAt (h : BesideAt chan ℓ E E') (l w u : Nat) (hd : Handle) (e : Event) :
    newestDevWriteAt E' l w u hd e ↔ newestDevWriteAt E l w u hd e := by
  unfold Axiomatic.newestDevWriteAt
  simp only [h.all, h.identAlive, ne_eq]

theorem pendingDevWriteAt (h : BesideAt chan ℓ E E') (l w u : Nat) (hd : Handle) (e : Event) :
    pendingDevWriteAt E' l w u hd e ↔ pendingDevWriteAt E l w u hd e := by
  unfold Axiomatic.pendingDevWriteAt
  simp only [h.all, h.identAlive, ne_eq]

end BesideAt

end Gabbro.Core.Axiomatic
