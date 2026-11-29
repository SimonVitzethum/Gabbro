module

public import Core.Ast.Declaration.AsyncExecutorLibrary
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I

private theorem epochPrefixHistory (u : AsyncExecutorUnit capacity) (steps : AsyncExecutorEpochStepsAussage u)
    {ideal : I.Lauf u.sourceMachine} (valid : I.Laeufe u.sourceMachine ideal) {start length : Nat}
    (segment : AsyncExecutorEpochPrefix u ideal start length) :
    LockFreeLinearisiert (u.prefixHistory ideal.zeit.spur start length)
      (AsyncExecutorState.start capacity) (fun before op reply after => before.step op = (reply, after)) := by
  let history := u.prefixHistory ideal.zeit.spur start length
  let commit (offset : Nat) :=
    if offset < length then u.readCommit (ideal.zeit.spur (start + offset)) else none
  have point (offset : Nat) : (history offset).bind LockFreeTakt.punkt = commit offset := by
    by_cases within : offset < length
    · simpa only [history, AsyncExecutorUnit.prefixHistory, commit, ite_eq_left within] using
        u.decodedPoint (ideal.zeit.spur (start + offset))
    · simp only [history, AsyncExecutorUnit.prefixHistory, commit, ite_eq_right within, Option.bind_none]
  have occurs {offset id op reply} (seen : commit offset = some (id, op, reply)) :
      offset < length ∧ u.readCommit (ideal.zeit.spur (start + offset)) = some (id, op, reply) := by
    by_cases within : offset < length
    · exact ⟨within, by simpa only [commit, ite_eq_left within] using seen⟩
    · simp only [commit, ite_eq_right within, reduceCtorEq] at seen
  have sameEpoch (offset) (within : offset ≤ length) :
      (ideal.zeit.zustand (start + offset)).epoche = (ideal.zeit.zustand start).epoche := by
    apply Nat.le_antisymm
    · rw [segment.2]
      exact I.epoche_monoton valid (by omega)
    · exact I.epoche_monoton valid (by omega)
  have unique {id op₁ op₂ r₁ r₂ x y}
      (first : commit x = some (id, op₁, r₁)) (second : commit y = some (id, op₂, r₂)) : x = y := by
    obtain ⟨insideX, atX⟩ := occurs first
    obtain ⟨insideY, atY⟩ := occurs second
    have epoch := (sameEpoch x (Nat.le_of_lt insideX)).trans (sameEpoch y (Nat.le_of_lt insideY)).symm
    rcases Nat.le_total x y with ordered | ordered
    · have same := u.epochSerial_unique steps valid (by omega) epoch atX atY
      omega
    · have same := u.epochSerial_unique steps valid (by omega) epoch.symm atY atX
      omega
  have invocation {offset id op} (seen : (history offset).bind LockFreeTakt.aufruf = some (id, op)) :
      ∃ reply, commit offset = some (id, op, reply) := by
    by_cases within : offset < length
    · simp only [history, AsyncExecutorUnit.prefixHistory, ite_eq_left within, AsyncExecutorUnit.sight] at seen
      cases cut : u.readCommit (ideal.zeit.spur (start + offset)) with
      | none => simp only [cut, Option.map_none, Option.bind_none, reduceCtorEq] at seen
      | some entry =>
        obtain ⟨serial, argument, reply⟩ := entry
        simp only [cut, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at seen
        obtain ⟨rfl, rfl⟩ := seen
        exact ⟨reply, by simp only [commit, ite_eq_left within, cut]⟩
    · simp only [history, AsyncExecutorUnit.prefixHistory, ite_eq_right within,
        Option.bind_none, reduceCtorEq] at seen
  have response {offset id reply} (seen : (history offset).bind LockFreeTakt.antwort = some (id, reply)) :
      ∃ op, commit offset = some (id, op, reply) := by
    by_cases within : offset < length
    · simp only [history, AsyncExecutorUnit.prefixHistory, ite_eq_left within, AsyncExecutorUnit.sight] at seen
      cases cut : u.readCommit (ideal.zeit.spur (start + offset)) with
      | none => simp only [cut, Option.map_none, Option.bind_none, reduceCtorEq] at seen
      | some entry =>
        obtain ⟨serial, op, result⟩ := entry
        simp only [cut, Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at seen
        obtain ⟨rfl, rfl⟩ := seen
        exact ⟨op, by simp only [commit, ite_eq_left within, cut]⟩
    · simp only [history, AsyncExecutorUnit.prefixHistory, ite_eq_right within,
        Option.bind_none, reduceCtorEq] at seen
  apply LockFreeTakte.linearisiert (spur := history)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro id x y t v a b
      obtain ⟨r, first⟩ := invocation a
      obtain ⟨s, second⟩ := invocation b
      exact unique first second
    · intro id x y r s t v a b
      rw [point] at a b
      exact unique a b
    · intro id r s t v a b
      obtain ⟨x, first⟩ := response a
      obtain ⟨y, second⟩ := response b
      exact unique first second
    · intro id x r t seen
      obtain ⟨within, cut⟩ := occurs ((point t).symm.trans seen)
      refine ⟨t, Nat.le_refl _, ?_⟩
      simp only [history, AsyncExecutorUnit.prefixHistory, ite_eq_left within, AsyncExecutorUnit.sight,
        cut, Option.map_some, Option.bind_some]
    · intro id r t seen
      obtain ⟨x, cut⟩ := response seen
      exact ⟨x, t, Nat.le_refl _, (point t).trans cut⟩
  · let state (offset : Nat) := (u.localState (ideal.zeit.zustand (start + min offset length))).scheduler
    refine ⟨state, ?_, ?_⟩
    · simp only [state, Nat.zero_min, Nat.add_zero]
      rcases segment.1 with atLoad | ⟨tick, restarted, offered⟩
      · rw [atLoad, (steps ideal valid).1]
      · rw [restarted, (u.epochSteps_restart steps ideal valid tick offered).2]
    · intro offset
      rw [point]
      by_cases within : offset < length
      · have noCrash : (ideal.hw.angebot (start + offset)).crash ≠ true :=
          fun crashed => I.absturzfrei_in_epoche valid segment.2 (t := start + offset) (by omega) (by omega)
            ⟨u.sourcePersistence, crashed⟩
        have transition := (steps ideal valid).2 (start + offset)
        simp only [commit, ite_eq_left within, state, Nat.min_eq_left (Nat.le_of_lt within),
          Nat.min_eq_left within]
        cases cut : u.readCommit (ideal.zeit.spur (start + offset)) with
        | none =>
          simp only [cut, ite_eq_right noCrash] at transition
          exact congrArg AsyncExecutorLocal.scheduler transition
        | some entry =>
          obtain ⟨id, op, reply⟩ := entry
          simp only [cut] at transition
          exact transition.2.2.2
      · simp only [commit, ite_eq_right within, state,
          Nat.min_eq_right (by omega : length ≤ offset),
          Nat.min_eq_right (by omega : length ≤ offset + 1)]

theorem asyncExecutorLibrary (u : AsyncExecutorUnit capacity)
    (accepted : Annahme.Quelle.Lokal u.sourceMachine)
    (rules : AsyncExecutorCommitRulesAussage u) (steps : AsyncExecutorEpochStepsAussage u)
    (replay : AsyncExecutorConcreteReplayAussage u) : AsyncExecutorLibraryAussage u := by
  refine ⟨accepted, rules, steps, ?_, ?_⟩
  · intro ideal concrete valid matched start length segment
    have same : u.prefixHistory concrete.zeit.spur start length =
        u.prefixHistory ideal.zeit.spur start length := by
      funext offset
      by_cases within : offset < length
      · simpa only [AsyncExecutorUnit.prefixHistory, ite_eq_left within] using
          matched.effekte u.sight (start + offset)
      · simp only [AsyncExecutorUnit.prefixHistory, ite_eq_right within]
    rw [same]
    exact epochPrefixHistory u steps valid segment
  · obtain ⟨environment, concrete, valid, pattern⟩ := replay
    obtain ⟨ideal, idealValid, matched, _, env⟩ := laufabgleich rules.1.abgleich valid valid.start_erlaubt
    refine ⟨ideal, concrete, idealValid, env.symm ▸ valid, matched, ?_⟩
    have sameTrace : u.commits concrete.zeit.spur = u.commits ideal.zeit.spur := by
      funext tick
      exact congrArg (fun cut => cut.map fun (_, op, reply) => (op, reply))
        (u.returnEffectMatches matched tick)
    have sameEpoch : (fun tick => (concrete.zeit.zustand tick).map Zustand.epoche) =
        (fun tick => some (ideal.zeit.zustand tick).epoche) := by
      funext tick
      simp only [u.sourceStateMatches matched tick, Option.map_some]
    rw [sameTrace, sameEpoch] at pattern
    exact pattern

end Gabbro.Core.Ast.Semantik
