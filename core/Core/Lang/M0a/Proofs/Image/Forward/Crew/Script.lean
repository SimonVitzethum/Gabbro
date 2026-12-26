module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Wish

/-
  A run of the lines of all contexts, whoever does them (`Plays`): the contexts go on one after the other, each line
  exchanges and marks what it says, a lock is taken while no other context holds it, and a context is waited for once
  it is over. The places of the rooms are left open. Machine A plays every run of it, and machine S can.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Where the contexts are: the line of each, without the places of its rooms; which were started; and what was left in
    the places of the locks. -/
structure Posture where
  lines : Ctx → Mid
  live : Ctx → Bool
  left : Nat → Option Nat

/-- A line without the places of the rooms. -/
def bare (R : Regs) (k : KCode) (K : List KCode) (o : Bool := false) : Mid := ⟨R, fun _ => 0, [], k, K, o⟩

/-- The exchanges `ev` of context `c` fit to where the others are. -/
def Posture.Free (X : Posture) (c : Ctx) : List Exchange → Prop
  | [.lock l w] => (∀ d, d ≠ c → X.live d = true → (X.lines d).over = false → (X.lines d).regs.mine l = none) ∧
      ∀ v ∈ w, X.left l = some v
  | [.wait d] => X.live d = true ∧ (X.lines d).over = true
  | [.start d true] => X.live d = false
  | _ => True

/-- What lies in the places of the locks after the exchanges `ev`. -/
def leaves (left : Nat → Option Nat) : List Exchange → Nat → Option Nat
  | [.unlock l w] => upd left l w
  | _ => left

/-- Whether a thread was asked for, and what came of it. -/
def tried : List Exchange → List Bool
  | [.start _ b] => [b]
  | _ => []

/-- After the exchanges `ev` context `c` is at the line `v`. -/
def Posture.next (X : Posture) (c : Ctx) (ev : List Exchange) (v : Mid) : Posture :=
  ⟨upd X.lines c v, fun d => X.live d || decide (d ∈ startsOf ev), leaves X.left ev⟩

/-- From `X₀` on the contexts come to `X`. They exchange `E` with the outside, context `c` marks `K c`, and `T` says
    which starts succeeded. `Law` holds of every line, and with `cr` there are crashes. -/
inductive Plays (Law : Ctx → Regs → Atom → Prop) (cr : Bool) (X₀ : Posture) :
    List Bool → List Shown → (Ctx → List (Nat × Nat)) → Posture → Prop
  | nil : Plays Law cr X₀ [] [] (fun _ => []) X₀
  | quiet {T : List Bool} {E : List Shown} {K : Ctx → List (Nat × Nat)} {X : Posture} {c : Ctx} {v : Mid} :
      Plays Law cr X₀ T E K X → X.live c = true → (X.lines c).Step none v → (∀ a k, (X.lines c).now ≠ .atom a k) →
      Plays Law cr X₀ T E K { X with lines := upd X.lines c v }
  | does {T : List Bool} {E : List Shown} {K : Ctx → List (Nat × Nat)} {X : Posture} {c : Ctx} {R V : Regs} {a : Atom}
      {k : KCode} {Ks : List KCode} {ev : List Exchange} :
      Plays Law cr X₀ T E K X → X.live c = true → X.lines c = bare R (.atom a k) Ks → a ≠ .stop → Law c R a →
      a.Does R ev V → X.Free c ev →
      Plays Law cr X₀ (T ++ tried ev) (E ++ saidBy c ev) (upd K c (K c ++ toldBy R a ev)) (X.next c ev (bare V k Ks))
  | stop {T : List Bool} {E : List Shown} {K : Ctx → List (Nat × Nat)} {X : Posture} {c : Ctx} {R : Regs}
      {k : KCode} {Ks : List KCode} :
      Plays Law cr X₀ T E K X → X.live c = true → X.lines c = bare R (.atom .stop k) Ks → Law c R .stop →
      Plays Law cr X₀ T E K { X with lines := upd X.lines c (bare R k Ks true) }
  | crash {T : List Bool} {E : List Shown} {K : Ctx → List (Nat × Nat)} {X : Posture} :
      cr = true → Plays Law cr X₀ T E K X → Plays Law cr X₀ T (E ++ [crashExchange]) K X₀

/-- Two lines with the same registers, wherever their rooms are. -/
structure Alike (m u : Mid) : Prop where
  regs : m.regs = u.regs
  now : m.now = u.now
  rest : m.rest = u.rest
  over : m.over = u.over

variable {m u v w : Mid} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a : Atom} {k : KCode} {K : List KCode}
  {ev : List Exchange} {c : Nat}

theorem Alike.bare (h : Alike (bare R k K) u) : u = ⟨R, u.base, u.rooms, k, K, false⟩ := by
  obtain ⟨R', B, L, k', K', o⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  rfl

/-- A step between two lines does not ask where the rooms are. -/
theorem Alike.step (h : Alike m u) (hs : m.Step none v) (hn : ∀ a k, m.now ≠ .atom a k) :
    ∃ w, u.Step none w ∧ Alike v w ∧ w.base = u.base ∧ w.rooms = u.rooms ∧ v.over = false := by
  obtain ⟨R', B, L, k', K', o⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  cases hs with
  | pop => exact ⟨_, .pop, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | set => exact ⟨_, .set, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | skip h => exact ⟨_, .skip h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | enter h => exact ⟨_, .enter h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | other h => exact ⟨_, .other h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | one h => exact ⟨_, .one h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | leave h => exact ⟨_, .leave h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | again h => exact ⟨_, .again h, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | _ => exact absurd rfl (hn _ _)

/-- **An instruction line** either is a step no instruction of machine S shows, and exchanges and marks nothing, or no
    such step leads on from it. -/
theorem hushed (hd : a.Does R ev V) (hs : a ≠ .stop) (hr : ∀ g s w, a = .allocS g s w → ev = [.room (R.num w) true] →
    R.num w ≤ mapWords) :
    (Hush ⟨R, B, L, .atom a k, K, false⟩ ⟨V, B, L, k, K, false⟩ ∧ saidBy c ev = [] ∧ toldBy R a ev = [] ∧
      startsOf ev = [] ∧ tried ev = [] ∧ (∀ f, leaves f ev = f) ∧ V.mine = R.mine) ∨
      ∀ v, ¬ Hush ⟨R, B, L, .atom a k, K, false⟩ v := by
  have loud : (∀ e v, Mid.Step ⟨R, B, L, .atom a k, K, false⟩ e v → ¬ Quiet e) →
      (∀ x i on, a ≠ .more (.pick x i) on) → ∀ v, ¬ Hush ⟨R, B, L, .atom a k, K, false⟩ v := fun h h' v hv => by
    cases hv with
    | quiet h1 h2 => exact h _ _ h1 h2
    | pick => exact h' _ _ _ rfl
  cases hd with
  | load h1 h2 => exact .inl ⟨.quiet (.load h1 h2) trivial, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | store h1 h2 => exact .inl ⟨.quiet (.store h1 h2) trivial, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | present => exact .inl ⟨.quiet .present trivial, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | payload => exact .inl ⟨.quiet .payload trivial, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | ask => exact .inl ⟨.quiet .ask trivial, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | granted h1 =>
    refine .inr (loud (fun e v h => ?_) nofun)
    cases h with
    | room => exact id
    | noRoom => exact Nat.not_lt_of_le (hr _ _ _ rfl rfl)
  | refused h1 =>
    by_cases h2 : mapWords < R.num ‹_›
    · exact .inl ⟨.quiet (.noRoom h1) h2, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    · refine .inr (loud (fun e v h => ?_) nofun)
      cases h with
      | room => exact id
      | noRoom => exact h2
  | free | send | take | assert => exact .inr (loud (fun e v h => by cases h <;> exact id) nofun)
  | more hd =>
    cases hd with
    | pick h1 h2 h3 => exact .inl ⟨.pick (.pick h1 h2 h3), rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    | _ => exact .inr (loud (fun e v h => nomatch h) nofun)

end Gabbro.Core.Lang.M0a.OnS.Forward
