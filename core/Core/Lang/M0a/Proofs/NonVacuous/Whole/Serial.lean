module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Mask
public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Text

/-
  What a context does and what the environment does, step by step along a trace (`behaviour_map`, `env_map`), and the
  steps of S in which one thread runs alone on hardware that has faults and nothing undeclared (`One.kinds`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- A record of a behaviour. -/
abbrev Rec : Type := Option S.SOpV × Nat × List Nat × Nat × List Nat

/-- What one step of context `c` leaves in its behaviour. -/
def recordOf (img : S.SImage) (c : Nat) (q : S.SState × S.SEv) : Option Rec :=
  match S.STrace.thread [q] 0 with
  | some k => if S.STrace.ctx [q] img 0 k = some c then S.stepRecord img [q] 0 else none
  | none => none

theorem range_map {α β : Type} (g : α → Option β) : ∀ (l : List α) (f : Nat → Option β),
    (∀ i q, l[i]? = some q → f i = g q) → (List.range l.length).filterMap f = l.filterMap g
  | [], _, _ => rfl
  | q :: l, f, h => by
    have h1 := range_map g l (fun i => f (i + 1)) fun i q hi => h (i + 1) q hi
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_cons, h 0 q rfl,
      List.filterMap_map, ← h1]
    rfl

theorem behaviour_map (img : S.SImage) (c : Nat) (tr : S.STrace) :
    S.behaviour img tr c = tr.filterMap (recordOf img c) := by
  refine range_map _ tr _ fun i q h => ?_
  have h1 : tr.thread i = S.STrace.thread [q] 0 := by
    unfold S.STrace.thread
    rw [h]
    rfl
  have h2 : ∀ k, tr.ctx img i k = S.STrace.ctx [q] img 0 k := fun k => by
    unfold S.STrace.ctx S.STrace.threadAt
    rw [h]
    rfl
  have h3 : tr.op img i = S.STrace.op [q] img 0 := by
    unfold S.STrace.op
    rw [h]
    rfl
  have h4 : S.stepRecord img tr i = S.stepRecord img [q] 0 := by
    unfold S.stepRecord
    rw [h, h3]
    rfl
  unfold recordOf
  rw [h1, h4]
  cases S.STrace.thread [q] 0 with
  | none => rfl
  | some k =>
    dsimp only
    rw [h2]

/-- What an instruction shows of the memory it reads. -/
def seenBy (t : S.Thread) (m : S.Bytes) : S.SInstr → Nat × List Nat × Nat × List Nat
  | .load _ o => (t.addr o, [], S.read64 (t.view m) (t.addr o), [])
  | .locked _ o _ => (t.addr o, [], S.read64 m (t.addr o), [])
  | _ => (0, [], 0, [])

theorem record_exec {img : S.SImage} {s : S.SState} {t : S.Thread} {k r c : Nat} {i : S.SInstr}
    (ht : s.threads k = some t) (hc : img.code r = some i) (hx : img.decl.ctxOf t.entry = some c) :
    recordOf img c (s, .exec k r) = some (S.STrace.op [(s, S.SEv.exec k r)] img 0, seenBy t s.mem i) := by
  have h1 : S.STrace.ctx [(s, S.SEv.exec k r)] img 0 k = some c := by
    show (s.threads k).bind _ = _
    rw [ht]
    exact hx
  show (if _ then S.stepRecord img [(s, S.SEv.exec k r)] 0 else none) = _
  rw [if_pos h1]
  show (match s.threads k, img.code r with
    | some t, some (.load _ o) =>
      some (S.STrace.op [(s, S.SEv.exec k r)] img 0, t.addr o, [], S.read64 (t.view s.mem) (t.addr o), [])
    | some t, some (.locked _ o _) =>
      some (S.STrace.op [(s, S.SEv.exec k r)] img 0, t.addr o, [], S.read64 s.mem (t.addr o), [])
    | _, _ => some (S.STrace.op [(s, S.SEv.exec k r)] img 0, 0, [], 0, [])) = _
  rw [ht, hc]
  cases i <;> rfl

theorem record_other {img : S.SImage} {s : S.SState} {c : Nat} {e : S.SEv} {r : Rec}
    (h : recordOf img c (s, e) = some r) : (∃ k a, e = .exec k a) ∨ (∃ k n args a ps, e = .call k n args a ps ∧
      r.2.2.1 = args) ∨ r.2.2.2.2 ≠ [] := by
  have go : ∀ {k : Nat} {P : Prop} {x : Option Rec}, (if S.STrace.ctx [(s, e)] img 0 k = some c then x else none) =
      some r → (x = some r → P) → P := fun h1 h2 => by
    split at h1
    · exact h2 h1
    · cases h1
  cases e with
  | exec k a => exact .inl ⟨k, a, rfl⟩
  | call => exact .inr (.inl (go h fun h => by cases h; exact ⟨_, _, _, _, _, rfl, rfl⟩))
  | intr | miss => exact .inr (.inr (go h fun h => by cases h; exact List.cons_ne_nil _ _))
  | trap | wait | flush => exact go h nofun
  | _ => cases h

/-- A step at a call that goes on leaves a record. -/
theorem record_call {img : S.SImage} {s : S.SState} {k c n a : Nat} {args : List Nat} {ps : List S.Pending}
    (h : (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c) :
    ∃ r, recordOf img c (s, .call k n args a ps) = some r ∧ r.2.2.1 = args :=
  ⟨_, if_pos (show S.STrace.ctx [(s, S.SEv.call k n args a ps)] img 0 k = some c from h), rfl⟩

/-- So does a step at a call that a signal ends, and one at a page that is not there. -/
theorem record_woken {img : S.SImage} {s : S.SState} {k c : Nat} {e : S.SEv} (he : e = .intr k ∨ e = .miss k)
    (h : (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c) :
    ∃ r, recordOf img c (s, e) = some r := by
  rcases he with rfl | rfl
  · exact ⟨_, if_pos (show S.STrace.ctx [(s, S.SEv.intr k)] img 0 k = some c from h)⟩
  · exact ⟨_, if_pos (show S.STrace.ctx [(s, S.SEv.miss k)] img 0 k = some c from h)⟩

/-- What a step is to the sequence of the environment. -/
def envOf : S.SEv → Option S.SEv
  | .outside q a v => some (.outside q a v)
  | .crash => some .crash
  | .crashWarm => some .crashWarm
  | .fault a v => some (.fault a v)
  | .glitch k r v => some (.glitch k r v)
  | .glitchPc k r v b f => some (.glitchPc k r v b f)
  | .giveWin a b c d w => some (.giveWin a b c d w)
  | _ => none

theorem env_map (tr : S.STrace) : S.envSeq tr = tr.filterMap fun q => envOf q.2 := by
  unfold S.envSeq
  congr 1
  funext q
  obtain ⟨s, e⟩ := q
  cases e <;> rfl

theorem envOf_self {e e' : S.SEv} (h : envOf e = some e') : e = e' := by
  cases e <;> cases h <;> rfl

/-- One thread, that of the first context, and it runs. -/
structure One (s : S.SState) (t : S.Thread) : Prop where
  first : s.threads 0 = some t
  only : ∀ j, j ≠ 0 → s.threads j = none
  entry : t.entry = (0, 0)
  runs : t.done = false
  quiet : s.stopping = []

/-- The hardware of the run: faults of memory and of the processor, and nothing else. -/
abbrev faultHw : S.SHw := someHw false true true false false

section one

variable {code : Nat → Option S.SInstr} {os : S.Os} {s s' : S.SState} {t : S.Thread} {e : S.SEv}

theorem One.at (U : One s t) {k : Nat} {u : S.Thread} (h : s.threads k = some u) : k = 0 ∧ u = t := by
  by_cases h1 : k = 0
  · subst h1
    exact ⟨rfl, Option.some.inj (h.symm.trans U.first)⟩
  · rw [U.only k h1] at h
    cases h

/-- Another state of the same thread. -/
theorem One.put (U : One s t) {t' : S.Thread} (h : s'.threads = fun j => if j = 0 then some t' else s.threads j)
    (h1 : t'.entry = t.entry) (h2 : t'.done = false) (h3 : s'.stopping = s.stopping) : One s' t' := by
  refine ⟨by rw [h]; rfl, fun j hj => ?_, h1.trans U.entry, h2, h3.trans U.quiet⟩
  rw [h]
  exact (if_neg hj).trans (U.only j hj)

/-- A step is one of the thread, one the environment lists, or it changes neither the thread nor memory. -/
theorem One.kinds (U : One s t) (hb : t.buf = []) (h : S.SStep code os faultHw s e s') :
    mover e = some 0 ∨ envOf e = some e ∨
      (mover e = none ∧ envOf e = none ∧ s'.mem = s.mem ∧ One s' t) := by
  cases h with
  | exec h1 | call h1 | flush h1 | trap h1 | splitTrap h1 | udTrap h1 | memTrap h1 | wait h1 | intr h1 | miss h1 =>
    obtain ⟨rfl, -⟩ := U.at h1
    exact .inl rfl
  | drain h1 h2 =>
    obtain ⟨-, rfl⟩ := U.at h1
    rw [hb] at h2
    cases h2
  | stopNow _ _ h1 =>
    rw [U.quiet] at h1
    cases h1
  | resetDev h1 | undWrite h1 | undSet h1 | undRip h1 | undFlagsSet h1 | restore h1 => cases h1
  | crash | crashWarm | fault | glitch | glitchPc | outside | giveWin => exact .inr (.inl rfl)
  | _ => exact .inr (.inr ⟨rfl, rfl, rfl, U.first, U.only, U.entry, U.runs, U.quiet⟩)

end one

end Gabbro.Core.Lang.M0a
