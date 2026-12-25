module

public import Core.Trusted.Proofs.AB.Several.Beside.Track
public import Core.Trusted.Proofs.Solo.Next.Snoc
public import Core.Trusted.Proofs.Runs.Flow.Same.Reads

/-
  An execution of B with several contexts and one more event of one of them (`Ev.AddsOf`), an event that starts no
  context, makes no cell and is no answer: below it the two are the same (`snoc_peers`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event the context `c` can add by itself, when nothing outside of it moves: every one but a new cell, a new
    context and an answer. -/
def Ev.AddsOf (c : Ctx) : Ev → Prop
  | .tick c' _ _ | .touch c' _ _ | .allocFail c' .. | .free c' _ _ _ | .ask c' _ | .clause c' _ | .endCtx c' _
  | .spawnFail c' _ _ | .join c' _ | .lockAcquire c' _ _ | .lockWait c' _ | .lockRelease c' _ | .mark c' _
  | .require c' _ | .share c' _ _ _ => c' = c
  | .send c' _ _ r a => c' = c ∧ r = false ∧ a = none
  | .grant c' _ _ a _ => c' = c ∧ a = none
  | .access _ e a _ => e.ctx = c ∧ a = none
  | _ => False

theorem Ev.AddsOf.ctx_eq {c : Ctx} {e : Ev} (h : e.AddsOf c) : e.ctx = c ∧ e.ofHw = false := by
  cases e <;> first | exact ⟨h, rfl⟩ | exact ⟨h.1, rfl⟩ | exact h.elim

/-- What the event `e` accesses after `x`: it writes, or it reads the last update of its word, made since the last
    crash. -/
def Execution.Takes (x : Execution) (e : Ev) : Prop :=
  ∀ h ev a d, e = .access h ev a d → (ev.order = .na ∧ ev.part = {} ∧ ev.base = none) ∧ ((ev.kind = .write ∧ ev.rf =
      none) ∨ (ev.kind = .read ∧
    ∃ w, ev.rf = some w ∧ w < x.size ∧
      (∀ k, w < k → k < x.size → ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∧
      (∀ u, u < x.size → x.Updates u ev.loc → ¬ Hb x w u) ∧
      ((∃ h' e' a' d', x.event w = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = ev.loc ∧
        ev.value = e'.value) ∨ (x.Zeroes w ev.loc ∧ ev.value = 0))))

namespace Kin

variable {x y : Execution} {n : Nat} (T : Kin x y n)
include T

theorem old {k : Nat} {e : Ev} (hk : k < n) (h : x.event k = some e) : y.event k = some e := (T.event k hk).trans h

theorem ltl {j k : Nat} (h : Hb x j k) (hk : k < n) : j < n := Nat.lt_trans (T.wx.hbForward _ _ h) hk

theorem crashBetween {a b : Nat} (hb : b < n) (h : x.CrashBetween a b) : y.CrashBetween a b := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hk := T.ltl h3 hb
  exact ⟨k, T.crash hk h1, (T.hb _ _ hk).mpr h2, (T.hb _ _ hb).mpr h3⟩

end Kin

/-- `x` and `y` are the same below `n`, their events are those of several contexts, and each context starts in its own
    domain. -/
structure Peers (x y : Execution) (n : Nat) : Prop extends Kin x y n where
  px : ∀ i e, x.event i = some e → e.Shared
  py : ∀ i e, y.event i = some e → e.Shared
  hx : ∀ s c₁ c d, x.event s = some (.spawn c₁ c d) → d = x.domain0 c
  hy : ∀ s c₁ c d, y.event s = some (.spawn c₁ c d) → d = y.domain0 c

theorem Peers.symm {x y : Execution} {n : Nat} (T : Peers x y n) : Peers y x n :=
  { T.toKin.symm with px := T.py, py := T.px, hx := T.hy, hy := T.hx }

variable {x : Execution} {c : Ctx} {e : Ev} (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
  (ha : e.AddsOf c)
include hx hh ha

theorem snoc_kin : Kin x (x.snoc c e) x.size where
  toBelow := snoc_below hx hh
  wx := hx
  wy := snoc_wellFormed hx hh ha.ctx_eq.1 ha.ctx_eq.2
  cx k b s g o l kd p h := by
    rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact hx.lt h
  cy k b s g o l kd p h := by
    rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rcases snoc_cases hx h with ⟨h, _⟩ | ⟨_, rfl⟩ <;>
      first | exact h | exact ha.elim

theorem snoc_shared (hs : ∀ i e, x.event i = some e → e.Shared) (ht : x.Takes e) (i : Nat) (d : Ev)
    (h : (x.snoc c e).event i = some d) : d.Shared := by
  rcases snoc_cases hx h with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact hs _ _ h
  · cases d <;> first
      | trivial
      | exact ha.elim
      | exact ha.2
      | (obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht _ _ _ _ rfl
         refine ⟨.inl h1, fun h5 => ?_, ha.2, h2, h3⟩
         rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> cases h4.symm.trans h5)

theorem snoc_peers (hs : ∀ i e, x.event i = some e → e.Shared) (ht : x.Takes e)
    (hd : ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c') : Peers x (x.snoc c e) x.size where
  toKin := snoc_kin hx hh ha
  px := hs
  py := snoc_shared hx hh ha hs ht
  hx := hd
  hy s c₁ c' d h := by
    rcases snoc_cases hx h with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact hd _ _ _ _ h
    · exact ha.elim

end Gabbro.Core.Axiomatic
