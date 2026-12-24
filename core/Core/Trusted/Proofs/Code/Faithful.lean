module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Proofs.Memory.Bytes

/-
  On machine A every step of code is faithful by construction: an access event belongs to the context
  that executes it, a load returns the current word and names the write it reads only while that write
  still holds the word, and an outside write names no write. The model of the language cannot break
  `Faithful`: it supplies code, not events.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The last write `lastWriteAt` names writes the address. -/
theorem lastWriteAt_spec {es : List Event} {l i : Nat} {p : Bytes} (h : lastWriteAt es l p = some i) :
    ∃ e, es[i]? = some e ∧ e.kind.writes = true ∧ e.loc = l ∧ e.part.meets p = true := by
  unfold lastWriteAt at h
  have hp := List.find?_some h
  cases he : es[i]? with
  | none =>
    rw [he] at hp
    cases hp
  | some e =>
    rw [he] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨e, rfl, hp.1.1, hp.1.2, hp.2⟩

/-- The write a load reads from writes the address and holds the current word. -/
theorem readsFrom_spec {s : State} {l i : Nat} {p : Bytes} (h : readsFrom s l p = some i) :
    ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧ w.loc = l ∧ w.part.meets p = true ∧
      p.keep w.value = p.keep (s.word l) := by
  unfold readsFrom at h
  cases hl : lastWriteAt s.events l p with
  | none =>
    rw [hl] at h
    cases h
  | some j =>
    rw [hl] at h
    simp only at h
    split at h
    · rename_i hv
      cases h
      obtain ⟨e, he, hw, hloc, hm⟩ := lastWriteAt_spec hl
      rw [he] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      exact ⟨e, he, hw, hloc, hm, hv⟩
    · cases h

/-- The write `lastWriteAt` names is the last write of a byte of the range: no later event writes one. -/
theorem lastWriteAt_max {es : List Event} {l i : Nat} {p : Bytes} (h : lastWriteAt es l p = some i) :
    ∀ j w', i < j → es[j]? = some w' → w'.kind.writes = true → w'.part.meets p = true → w'.loc ≠ l := by
  have key : ∀ (n : Nat) (P : Nat → Bool) {u : Nat},
      (List.range n).reverse.find? P = some u → ∀ v, u < v → v < n → P v = false := by
    intro n
    induction n with
    | zero =>
      intro P u h
      rw [show (List.range 0).reverse.find? P = none from rfl] at h
      cases h
    | succ n ih =>
      intro P u h v huv hv
      have hsucc : (List.range (n + 1)).reverse.find? P =
          (if P n = true then some n else (List.range n).reverse.find? P) := by
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.find?_cons]
        cases P n <;> rfl
      rw [hsucc] at h
      split at h
      · next hp =>
        cases h
        have hcontra : False := by omega
        cases hcontra
      · next hp =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
        · exact ih P h v huv hv
        · rw [hv]
          cases hpn : P n
          · rfl
          · exact absurd hpn hp
  intro j w' hij hj hw hm hloc
  have hjn : j < es.length := (List.getElem?_eq_some_iff.mp hj).1
  have hpj : (match es[j]? with
      | some e => e.kind.writes && decide (e.loc = l) && e.part.meets p
      | none => false) = true := by
    rw [hj]
    show (w'.kind.writes && decide (w'.loc = l) && w'.part.meets p) = true
    rw [hw, hloc, hm, decide_eq_true rfl]
    rfl
  have hmax := key es.length _ h j hij hjn
  have hcontra : (true : Bool) = false := hpj.symm.trans hmax
  cases hcontra

/-- The write a load reads from is the last write of the word in the events so far. -/
theorem readsFrom_max {s : State} {l i : Nat} {p : Bytes} (h : readsFrom s l p = some i) :
    ∀ j w', i < j → s.events[j]? = some w' → w'.kind.writes = true → w'.part.meets p = true → w'.loc ≠ l := by
  unfold readsFrom at h
  cases hl : lastWriteAt s.events l p with
  | none =>
    rw [hl] at h
    cases h
  | some j =>
    rw [hl] at h
    simp only at h
    split at h
    · cases h
      exact lastWriteAt_max hl
    · cases h

/-- The event of a load or a read-modify-write built from `readsFrom` is faithful. -/
theorem faithfulAt_read {s : State} {c : Ctx} {cap : Cap} {kind : AccessKind} {l : Loc} {order : Order}
    {v width ty lb : Nat} {a : Option Msg} {d : Nat} {p : Bytes} {x : Option (Option Bool)}
    (hv : kind = .read → v = p.keep (s.word l))
    (hw : kind.writes = true → p.set v (p.get (s.word l)) = s.word l) :
    faithfulAt s (.access c cap ⟨c, kind, l, order, v, readsFrom s l p, width, ty, lb, p, none, x⟩ a d) := by
  refine ⟨rfl, ?_, ?_, hw⟩
  · intro i hi
    obtain ⟨w, hw, hwr, hloc, hm, hval⟩ := readsFrom_spec hi
    exact ⟨w, hw, hwr, hloc, hm, fun _ => hval, fun hk => (hv hk).trans hval.symm,
      fun j w' hij hj hw hm => readsFrom_max hi j w' hij hj hw hm⟩
  · intro _ hk
    exact hv hk

/-- A store event names no write and is a write, so it is faithful. -/
theorem faithfulAt_write {s : State} {c : Ctx} {cap : Cap} {l : Loc} {order : Order} {v width ty lb : Nat}
    {a : Option Msg} {d : Nat} {p : Bytes} (hw : p.set v (p.get (s.word l)) = s.word l) :
    faithfulAt s (.access c cap ⟨c, .write, l, order, v, none, width, ty, lb, p, none, none⟩ a d) := by
  refine ⟨rfl, fun i hi => ?_, fun _ hk => ?_, fun _ => hw⟩
  · cases hi
  · cases hk

/-- Every instruction step is faithful. -/
theorem exec_faithful {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : faithfulAt s r := by
  cases h with
  | load => exact faithfulAt_read (fun _ => rfl) fun hk => by cases hk
  | rmw => exact faithfulAt_read (fun hk => by cases hk) fun _ => Bytes.set_set_get _ _ _
  | rmwFail => exact faithfulAt_read (fun _ => rfl) fun hk => by cases hk
  | store => exact faithfulAt_write (Bytes.set_set_get _ _ _)
  | _ => exact True.intro

/-- Every step of a code run is faithful: the instruction steps by `exec_faithful`, a tick trivially, the
    outside writes because they name no write and are writes. -/
theorem cstep_faithful {code : Code} {decl : Decl} {hw : Hw} {u t : CSys}
    {e : Option CEv} {r : Step} (h : CStep code decl hw u e t) (he : r ∈ CEv.emit e)
    (hcoh : hw.dmaCoherent = true) :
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
  | glitchPc _ _ _ _ _ _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | clockJump _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | undSet _ _ _ _ _ _ _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | undRegRead =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | physObsCF =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | restore _ =>
    rw [List.mem_singleton.mp he]
    exact True.intro
  | env ho =>
    have h2 := List.mem_singleton.mp he
    subst h2
    cases r with
    | access c cap ev a dur' =>
      obtain ⟨_, _, _, hctx, hk, _, hrf, _, hp, _, _, _, _, hrv⟩ := ho
      refine ⟨hctx, fun _ hi => ?_, fun _ hr => ?_, fun _ => ?_⟩
      · rw [hrf] at hi
        cases hi
      · rw [hp, Bytes.keep_whole]
        exact (hrv hr).1 hcoh
      · rw [hp, Bytes.set_whole, Bytes.get_whole]
    | devWrite c cap ev =>
      obtain ⟨_, _, _, _, hctx, _, hrf, _, _⟩ := ho
      exact ⟨hctx, hrf⟩
    | _ => exact True.intro

end Gabbro.Core.Ref
