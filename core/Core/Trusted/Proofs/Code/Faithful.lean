module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient

/-
  On machine A every step of code is faithful by construction: an access event belongs to the context
  that executes it, a load returns the current word and names the write it reads only while that write
  still holds the word, and an outside write names no write. The model of the language cannot break
  `Faithful`: it supplies code, not events.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The last write `lastWriteAt` names writes the address. -/
theorem lastWriteAt_spec {es : List Event} {l i : Nat} (h : lastWriteAt es l = some i) :
    ∃ e, es[i]? = some e ∧ e.kind.writes = true ∧ e.loc = l := by
  unfold lastWriteAt at h
  have hp := List.find?_some h
  cases he : es[i]? with
  | none =>
    rw [he] at hp
    cases hp
  | some e =>
    rw [he] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨e, rfl, hp.1, hp.2⟩

/-- The write a load reads from writes the address and holds the current word. -/
theorem readsFrom_spec {s : State} {l i : Nat} (h : readsFrom s l = some i) :
    ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧ w.loc = l ∧ w.value = s.word l := by
  unfold readsFrom at h
  cases hl : lastWriteAt s.events l with
  | none =>
    rw [hl] at h
    cases h
  | some j =>
    rw [hl] at h
    simp only at h
    split at h
    · rename_i hv
      cases h
      obtain ⟨e, he, hw, hloc⟩ := lastWriteAt_spec hl
      rw [he] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      exact ⟨e, he, hw, hloc, hv⟩
    · cases h

/-- A load or swap event built from `readsFrom` is faithful. -/
theorem faithfulAt_read {s : State} {c : Ctx} {cap : Cap} {kind : AccessKind} {l : Loc} {order : Order}
    {v width ty lb : Nat} {a : Option Msg} {d : Nat} (hv : kind = .read → v = s.word l) :
    faithfulAt s (.access c cap ⟨c, kind, l, order, v, readsFrom s l, width, ty, lb⟩ a d) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, hw, hwr, hloc, hval⟩ := readsFrom_spec hi
    exact ⟨w, hw, hwr, hloc, fun _ => hval, fun hk => (hv hk).trans hval.symm⟩
  · intro _ hk
    exact hv hk

/-- A store event names no write and is a write, so it is faithful. -/
theorem faithfulAt_write {s : State} {c : Ctx} {cap : Cap} {l : Loc} {order : Order} {v width ty lb : Nat}
    {a : Option Msg} {d : Nat} :
    faithfulAt s (.access c cap ⟨c, .write, l, order, v, none, width, ty, lb⟩ a d) := by
  refine ⟨rfl, fun i hi => ?_, fun _ hk => ?_⟩
  · cases hi
  · cases hk

/-- Every instruction step is faithful. -/
theorem exec_faithful {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : faithfulAt s r := by
  cases h with
  | load => exact faithfulAt_read fun _ => rfl
  | swap => exact faithfulAt_read fun hk => by cases hk
  | store => exact faithfulAt_write
  | _ => exact True.intro

/-- Every step of a code run is faithful: the instruction steps by `exec_faithful`, a tick trivially, the
    outside writes because they name no write and are writes. -/
theorem cstep_faithful {code : Code} {decl : Decl} {hw : Hw} {u t : CSys}
    {e : Option CEv} {r : Step} (h : CStep code decl hw u e t) (he : r ∈ CEv.emit e) :
    faithfulAt u.ref r := by
  cases h with
  | @act c _ ro _ _ _ _ _ _ hx =>
    rcases List.mem_append.mp he with h1 | h1
    · cases ro with
      | none => cases h1
      | some r' =>
        have h2 : r = r' := List.mem_singleton.mp h1
        subst h2
        exact exec_faithful hx
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2]
        exact True.intro
      · rw [List.mem_singleton.mp h2]
        exact True.intro
  | spec _ _ _ _ _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | noise _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | glitch _ _ _ _ _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | env ho =>
    have h2 := List.mem_singleton.mp he
    subst h2
    cases r with
    | access c cap ev a dur' =>
      obtain ⟨_, _, _, hctx, hk, _, hrf, _, _, _, _, hrv⟩ := ho
      refine ⟨hctx, fun _ hi => ?_, fun _ hr => ?_⟩
      · rw [hrf] at hi
        cases hi
      · exact hrv hr
    | devWrite c cap ev =>
      obtain ⟨_, _, _, hctx, _, _, hrf, _, _, _⟩ := ho
      exact ⟨hctx, hrf⟩
    | _ => exact True.intro

end Gabbro.Core.Ref
