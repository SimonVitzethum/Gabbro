module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremCache
public import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremBounds

/- The word-bounds and attacker-step facts along a code run (`word_lt_take`, `emitted_und_bounds`,
   `reading_undRead` on), split out of `AB.Run.Theorem` so that file stays below the size guard. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {ctl₀ : Ctx → Ctl}

/-- Along a code run from a starting state with registers, words, durable contents and queued
device values below `2 ^ 64`, and with no restore or undeclared write emitted, every reached
word is below `2 ^ 64`: inside a block it is the starting word, the instruction's word, or that
word under a tick or a touch; across blocks it is the invariant of `cstep_bounds`. -/
theorem word_lt_take {code : Code} {decl : Decl} {hw : Hw} :
    ∀ {u₀ es u}, ReachesBy (CStep code decl hw) u₀ es u →
      (∀ c r, (u₀.ctl c).reg r < 2 ^ 64) → (∀ l, u₀.ref.word l < 2 ^ 64) →
      (∀ l, u₀.ref.durable l < 2 ^ 64) → (∀ p ∈ u₀.ref.devPending, p.2.2.value < 2 ^ 64) →
      (∀ snap : Snap, .restore snap ∉ emitted CEv.emit es) →
      (∀ l v, .undWrite l v ∉ emitted CEv.emit es) → Fits (emitted CEv.emit es) →
      ∀ i l, (u₀.ref.after ((emitted CEv.emit es).take i)).word l < 2 ^ 64 := by
  intro u₀ es u hreach
  induction hreach with
  | refl =>
    intro _ hword _ _ _ _ _ i l
    simp only [emitted, List.flatMap_nil, List.take_nil, State.after]
    exact hword l
  | @cons u₀ u₁ u₂ e es hst _ ih =>
    intro hreg0 hword0 hdurable0 hpend0 hres huw hfit i l
    have hfit0 : Fits (CEv.emit e) := fun _ _ _ _ _ h => hfit _ _ _ _ _ (List.mem_append_left _ h)
    have hfit1 : Fits (emitted CEv.emit es) := fun _ _ _ _ _ h => hfit _ _ _ _ _ (List.mem_append_right _ h)
    have hres_tail : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es :=
      fun snap hmem => hres snap (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inr hmem)
    have huw_tail : ∀ l v, .undWrite l v ∉ emitted CEv.emit es :=
      fun l v hmem => huw l v (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inr hmem)
    have hb := cstep_bounds hst hreg0 hword0 hdurable0 hpend0
      (fun snap hmem => hres snap (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inl hmem))
      (fun l v hmem => huw l v (by
        simp only [emitted, List.flatMap_cons, List.mem_append]
        exact Or.inl hmem)) hfit0
    obtain ⟨hreg1, hword1, hdurable1, hpend1⟩ := hb
    by_cases hi : i < (CEv.emit e).length
    · have htake : (emitted CEv.emit (e :: es)).take i = (CEv.emit e).take i := by
        have h0 : i - (CEv.emit e).length = 0 := by omega
        simp only [emitted, List.flatMap_cons, List.take_append, h0, List.take_zero,
          List.append_nil]
      rw [htake]
      cases hst with
      | @act c ins ro ctl0 _ _ _ _ _ hx =>
        cases ro with
        | none =>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.length_cons,
            List.length_nil] at hi
          interval_cases i
          · simp only [State.after, List.take_zero, List.foldl_nil]
            exact hword0 l
          · simp only [State.after, List.foldl_cons, List.foldl_nil]
            exact hword0 l
        | some r =>
          have hi3 : i < 3 := by
            have hi' := hi
            simp only [CEv.emit, Option.toList_some, List.length_cons, List.length_singleton,
              List.length_append, List.length_nil] at hi'
            omega
          interval_cases i
          · simp only [State.after, List.take_zero, List.foldl_nil]
            exact hword0 l
          · simp only [State.after, List.foldl_cons, List.foldl_nil, applyOpt]
            exact (exec_state_lt hx hword0 hdurable0 (fun q => hreg0 c q) fun _ _ _ _ _ h =>
              hfit0 _ _ _ _ _ (List.mem_append_left _ h)).1 l
          · simp only [State.after, List.foldl_cons, List.foldl_nil, Step.apply]
            exact (exec_state_lt hx hword0 hdurable0 (fun q => hreg0 c q) fun _ _ _ _ _ h =>
              hfit0 _ _ _ _ _ (List.mem_append_left _ h)).1 l
      | @env r' ctl' ho hnd =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | spec =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | noise =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | glitch =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | glitchPc =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | clockJump =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | undSet =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | undRegRead =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | physObsCF =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
      | restore =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [State.after, List.take_zero, List.foldl_nil]
        exact hword0 l
    · have hblock : u₀.ref.after (CEv.emit e) = u₁.ref := by
        cases hst with
        | @act c ins ro l _ _ _ _ _ hx =>
          cases ro <;> simp only [State.after, CEv.emit, State.charge, Step.apply, applyOpt, Option.toList_none, Option.toList_some, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil] <;> rfl
        | _ => simp only [State.after, CEv.emit, State.charge, Step.apply, List.foldl_cons, List.foldl_nil, List.foldl_nil]
      have htake : (emitted CEv.emit (e :: es)).take i =
          CEv.emit e ++ (emitted CEv.emit es).take (i - (CEv.emit e).length) := by
        simp only [emitted, List.flatMap_cons]
        rw [List.take_append, List.take_of_length_le (by omega : (CEv.emit e).length ≤ i)]
      have happ : u₀.ref.after (CEv.emit e ++ (emitted CEv.emit es).take (i - (CEv.emit e).length)) =
          (u₀.ref.after (CEv.emit e)).after ((emitted CEv.emit es).take (i - (CEv.emit e).length)) := by
        simp only [State.after, List.foldl_append]
      rw [htake, happ, hblock]
      exact ih hreg1 hword1 hdurable1 hpend1 hres_tail huw_tail hfit1 (i - (CEv.emit e).length) l

/-- The hardware facts of the attacker steps an emitted code run can contain: an undeclared
read, write or register setting, a copy out, a physical observation and a restore each come
from their guarded step, with the guard's bounds. -/
theorem emitted_und_bounds {code : Code} {decl : Decl} {hw : Hw} :
    ∀ {u₀ es u}, ReachesBy (CStep code decl hw) u₀ es u → ∀ (i : Nat) (r : Step),
      (emitted CEv.emit es)[i]? = some r →
      (∀ l, r = Step.undRead l → hw.noUndeclaredAccess = false ∧ l < 2 ^ 64) ∧
      (∀ l v, r = Step.undWrite l v → hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64) ∧
      (∀ c pc r' v cap npc, r = Step.undReg c pc r' v cap npc →
        hw.noUndeclaredAccess = false ∧ decl.outside c = false ∧ v < 2 ^ 64 ∧ npc < 2 ^ 64) ∧
      (∀ l, r = Step.copyOut l → hw.residentPrivate = false ∧ l < 2 ^ 64) ∧
      (∀ l, r = Step.physObs l → hw.noPhysicalObservation = false ∧ l < 2 ^ 64) ∧
      (∀ snap, r = Step.restore snap → hw.noRestore = false) ∧
      (∀ c r' v, r = Step.undRegRead c r' v → hw.noUndeclaredAccess = false ∧ v < 2 ^ 64) ∧
      (∀ virt phys size, r = Step.aliasPage virt phys size → hw.residentPrivate = false ∧
        virt ≠ phys ∧ 0 < size ∧ virt + size ≤ 2 ^ 64 ∧ phys + size ≤ 2 ^ 64) ∧
      (∀ c pc nxt, r = Step.physObsCF c pc nxt → hw.noPhysicalObservation = false ∧
        nxt < 2 ^ 64) ∧
      (∀ k v, r = Step.hwFlip k v → hw.stableHw = false ∨ (k = 18 ∧ hw.imageIntact = false)) ∧
      (∀ snap, r = Step.fork snap → hw.noRestore = false) := by
  intro u₀ es u hreach
  induction hreach with
  | refl =>
    intro i r hr
    simp only [emitted, List.flatMap_nil, List.getElem?_nil, reduceCtorEq] at hr
  | @cons u₀ u₁ u₂ e es hst _ ih =>
    intro i r hr
    by_cases hi : i < (CEv.emit e).length
    · have hrfoo : (emitted CEv.emit (e :: es))[i]? = (CEv.emit e)[i]?
        := by
          simp only [emitted, List.flatMap_cons]
          exact List.getElem?_append_left hi
      rw [hrfoo] at hr
      cases hst with
      | @act c ins ro l _ _ _ _ _ hx =>
        cases ro with
        | none =>
          simp only [CEv.emit, Option.toList_none, List.nil_append, List.length_cons,
            List.length_nil] at hi
          interval_cases i <;> simp only [CEv.emit, Option.toList_none, List.nil_append,
            List.getElem?_cons_zero, List.getElem?_cons_succ] at hr <;> cases hr <;>
            exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
              fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
              fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
              fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
              fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
              fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | some r0 =>
          have hi3 : i < 3 := by
            have hi' := hi
            simp only [CEv.emit, Option.toList_some, List.length_cons, List.length_singleton,
              List.length_append, List.length_nil] at hi'
            omega
          interval_cases i <;> simp only [CEv.emit, Option.toList_some, List.getElem?_append_left,
            List.getElem?_cons_zero, List.getElem?_cons_succ] at hr
          · cases hx <;> (try simp only [CEv.emit, Option.toList_some, List.getElem?_append_left,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.toList_none, List.nil_append] at hr) <;>
              cases hr <;>
              exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
          · cases hx <;> (try simp only [CEv.emit, Option.toList_some, List.getElem?_append_left,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.toList_none, List.nil_append] at hr) <;>
              cases hr <;>
              exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
          · cases hx <;> (try simp only [CEv.emit, Option.toList_some, List.getElem?_append_left,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.toList_none, List.nil_append] at hr) <;>
              cases hr <;>
              exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
                fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | @env r' ctl' ho hnd =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        cases r' with
        | undRead l =>
          exact ⟨(fun _ h => by cases h; exact ho), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | undWrite l v =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ h => by cases h; exact ho),
            fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | undReg c pc r' v cap npc =>
          exact (ho : False).elim
        | copyOut l =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            (fun _ h => by cases h; exact ho), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | physObs l =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ h => by cases h; exact ho), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | aliasPage virt phys size =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ _ h => by cases h; exact ho), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | undRegRead o r' v =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ _ h => by cases h; exact ho), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | physObsCF o pc nxt =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ _ h => by cases h; exact ho), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | hwFlip k v =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ h => by cases h; exact ho), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
        | fork snap =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ h => by cases h; exact ho)⟩
        | restore snap =>
          exact (ho : False).elim
        | _ =>
          exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
            fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | spec =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero] at hr
        cases hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | noise =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero] at hr
        cases hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | glitch =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero] at hr
        cases hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | glitchPc =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero] at hr
        cases hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | clockJump =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero] at hr
        cases hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | @undSet c0 r0 v0 cap0 npc0 hfin hno hout hstart hend hv hn =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hr
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          (fun _ _ _ _ _ _ h => by cases h; exact ⟨hno, hout, hv, hn⟩),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | @undRegRead c0 r0 v0 hno hv _ =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          (fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ _ h => by cases h; exact ⟨hno, hv⟩), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | @physObsCF c0 pc0 nxt0 hno _ hnxt =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          (fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), (fun _ _ _ h => by cases h; exact ⟨hno, hnxt⟩), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
      | @restore snap0 hno =>
        simp only [CEv.emit, List.length_cons, List.length_nil] at hi
        interval_cases i
        simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq] at hr
        obtain rfl := hr
        exact ⟨fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]),
          fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ => hno, fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true]), fun _ h => absurd h (by simp only [reduceCtorEq, not_false_eq_true])⟩
    · have hsh : ∀ k, (CEv.emit e ++ emitted CEv.emit es)[(CEv.emit e).length + k]? =
          (emitted CEv.emit es)[k]? :=
        fun k => by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      obtain ⟨n, rfl⟩ : ∃ n, i = (CEv.emit e).length + n := ⟨i - (CEv.emit e).length, by omega⟩
      rw [show emitted CEv.emit (e :: es) = CEv.emit e ++ emitted CEv.emit es from rfl, hsh] at hr
      exact ih n r hr

/-- An undeclared read in the reading: hardware without the row, and the word read is below
`2 ^ 64` by the word invariant along the run. -/
theorem reading_undRead {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreg : ∀ c r, (ctl₀ c).reg r < 2 ^ 64)
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u)
    (hres : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es)
    (huw : ∀ l v, .undWrite l v ∉ emitted CEv.emit es) (hfit : Fits (emitted CEv.emit es)) :
    ∀ i l v, (readX dom dR ua (emitted CEv.emit es)).event i = some (.undRead l v) →
      hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64 := by
  intro i l v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hkw : ∀ i l, ((State.empty dom dR).after ((emitted CEv.emit es).take i)).word l < 2 ^ 64 :=
    word_lt_take hreach hreg (fun l => by show (0 : Nat) < 2 ^ 64; positivity)
      (fun l => by show (0 : Nat) < 2 ^ 64; positivity) (fun p hp => by cases hp) hres huw hfit
  have hb := emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | undRead l' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact ⟨(hb.1 l rfl).1, (hb.1 l rfl).2, hkw i l⟩
  | _ => rw [hr] at he; cases he

/-- An undeclared write in the reading: hardware without the row, with the written value
below `2 ^ 64`. -/
theorem reading_undWrite {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u) :
    ∀ i l v, (readX dom dR ua (emitted CEv.emit es)).event i = some (.undWrite l v) →
      hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64 := by
  intro i l v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | undWrite l' v' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb l v rfl
  | _ => rw [hr] at he; cases he

/-- An undeclared register setting in the reading: hardware without the row, the context not
outside, and the value, address and register below their bounds. -/
theorem reading_undSet {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u) :
    ∀ i c pc r v h npc, (readX dom dR ua (emitted CEv.emit es)).event i = some (.undSet c pc r v h npc) →
      hw.noUndeclaredAccess = false ∧ decl.outside c = false ∧ v < 2 ^ 64 ∧ npc < 2 ^ 64 := by
  intro i c pc r v h npc hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | undReg c' pc' r' v' cap' npc' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb c pc r v cap' npc rfl
  | _ => rw [hr] at he; cases he

/-- A copy out in the reading: memory not resident-private, and the copied word below
`2 ^ 64` by the word invariant along the run. -/
theorem reading_copyOut {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreg : ∀ c r, (ctl₀ c).reg r < 2 ^ 64)
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u)
    (hres : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es)
    (huw : ∀ l v, .undWrite l v ∉ emitted CEv.emit es) (hfit : Fits (emitted CEv.emit es)) :
    ∀ i l v, (readX dom dR ua (emitted CEv.emit es)).event i = some (.copyOut l v) →
      hw.residentPrivate = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64 := by
  intro i l v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hkw : ∀ i l, ((State.empty dom dR).after ((emitted CEv.emit es).take i)).word l < 2 ^ 64 :=
    word_lt_take hreach hreg (fun l => by show (0 : Nat) < 2 ^ 64; positivity)
      (fun l => by show (0 : Nat) < 2 ^ 64; positivity) (fun p hp => by cases hp) hres huw hfit
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | copyOut l' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact ⟨(hb l rfl).1, (hb l rfl).2, hkw i l⟩
  | _ => rw [hr] at he; cases he

/-- A physical observation in the reading: hardware with physical observation, and the
observed word below `2 ^ 64` by the word invariant along the run. -/
theorem reading_physObs {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreg : ∀ c r, (ctl₀ c).reg r < 2 ^ 64)
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u)
    (hres : ∀ snap : Snap, .restore snap ∉ emitted CEv.emit es)
    (huw : ∀ l v, .undWrite l v ∉ emitted CEv.emit es) (hfit : Fits (emitted CEv.emit es)) :
    ∀ i l v, (readX dom dR ua (emitted CEv.emit es)).event i = some (.physObs l v) →
      hw.noPhysicalObservation = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64 := by
  intro i l v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hkw : ∀ i l, ((State.empty dom dR).after ((emitted CEv.emit es).take i)).word l < 2 ^ 64 :=
    word_lt_take hreach hreg (fun l => by show (0 : Nat) < 2 ^ 64; positivity)
      (fun l => by show (0 : Nat) < 2 ^ 64; positivity) (fun p hp => by cases hp) hres huw hfit
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | physObs l' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact ⟨(hb l rfl).1, (hb l rfl).2, hkw i l⟩
  | _ => rw [hr] at he; cases he

/-- A restore in the reading: hardware without the row. -/
theorem reading_restore {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u) :
    ∀ i, (readX dom dR ua (emitted CEv.emit es)).event i = some .restore → hw.noRestore = false := by
  intro i hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | restore snap =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb snap rfl
  | _ => rw [hr] at he; cases he

end Gabbro.Core.AB
