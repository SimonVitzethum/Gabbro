module

public import Core.Trusted.Proofs.AB.Read.Forward

/-
  The reading of a code run starts with the reading of each of its prefixes, and every answer of the reading
  answers a question asked before it (`AskProvenance`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

theorem readStep_access_inv {s : State} {evs : List Ev} {r : Step} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hr : readStep s evs r = .access h e a d) :
    ∃ c via ev authBy, r = .access c via ev authBy d ∧
      e = { ev with
        rf := if ev.kind = .write then none else visibleUpdate s.durRegion evs ev.loc ev.part
        base := if ev.kind = .read ∨ ev.part = {} then none else visibleUpdate s.durRegion evs ev.loc } := by
  cases r with
  | access c via ev authBy dur =>
    cases hr
    exact ⟨c, via, ev, authBy, rfl, rfl⟩
  | _ => cases hr

theorem readStep_recv_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {m : Message}
    (hr : readStep s evs r = .recv c m) : ∃ m', r = .recv c m' ∧ m = toMessage m' := by
  cases r with
  | recv c' m' =>
    cases hr
    exact ⟨m', rfl, rfl⟩
  | _ => cases hr

/-- The reading of a run starts with the reading of each of its prefixes. -/
theorem reading_prefix (s₀ : State) (run : Run) (j : Nat) :
    ∃ l, readRun s₀ [] run = readRun s₀ [] (run.take j) ++ l := by
  obtain ⟨l, hl⟩ := readRun_prefix (s₀.after (run.take j)) (readRun s₀ [] (run.take j)) (run.drop j)
  exact ⟨l, by rw [← hl, ← readRun_append, List.take_append_drop]⟩

theorem reading_get_prefix (s₀ : State) (run : Run) {i j : Nat} (hij : i < j) (hj : j ≤ run.length) :
    (readRun s₀ [] run)[i]? = (readRun s₀ [] (run.take j))[i]? := by
  obtain ⟨l, hl⟩ := reading_prefix s₀ run j
  rw [hl, List.getElem?_append_left]
  rw [readRun_take_length s₀ run hj]
  exact hij

/-- Every event of the reading happens before a later crash. -/
theorem hb_to_crash {R : List Ev} {dom : Ctx → Nat} {i k : Nat} (hik : i < k) (hi : (R[i]?).isSome = true) (hk : R[k]? = some .crash) :
    Hb (Execution.ofList R dom dR (ua0 := ua)) i k := by
  cases he : R[i]? with
  | none => rw [he] at hi; cases hi
  | some e => exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, Or.inl hk⟩))⟩))

/-- A crash of the reading happens before every later event. -/
theorem hb_from_crash {R : List Ev} {dom : Ctx → Nat} {k j : Nat} (hkj : k < j) (hk : R[k]? = some .crash) (hj : (R[j]?).isSome = true) :
    Hb (Execution.ofList R dom dR (ua0 := ua)) k j := by
  cases he : R[j]? with
  | none => rw [he] at hj; cases hj
  | some e => exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hk, e, he⟩))))))⟩))

/-- Every event of the reading happens before a later warm restart. -/
theorem hb_to_crashWarm {R : List Ev} {dom : Ctx → Nat} {i k : Nat} (hik : i < k) (hi : (R[i]?).isSome = true) (hk : R[k]? = some .crashWarm) :
    Hb (Execution.ofList R dom dR (ua0 := ua)) i k := by
  cases he : R[i]? with
  | none => rw [he] at hi; cases hi
  | some e => exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, Or.inr hk⟩))⟩))

/-- A warm restart of the reading happens before every later event. -/
theorem hb_from_crashWarm {R : List Ev} {dom : Ctx → Nat} {k j : Nat} (hkj : k < j) (hk : R[k]? = some .crashWarm) (hj : (R[j]?).isSome = true) :
    Hb (Execution.ofList R dom dR (ua0 := ua)) k j := by
  cases he : R[j]? with
  | none => rw [he] at hj; cases hj
  | some e => exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr hk, e, he⟩))))))⟩))

theorem readStep_crash_inv {s : State} {evs : List Ev} {r : Step} (h : readStep s evs r = .crash) : r = .crash := by
  cases r with
  | crash => rfl
  | _ => cases h

theorem readStep_crashWarm_inv {s : State} {evs : List Ev} {r : Step} (h : readStep s evs r = .crashWarm) : r = .crashWarm := by
  cases r with
  | crashWarm => rfl
  | _ => cases h

theorem take_succ_get {run : Run} {i : Nat} (hi : i < run.length) : run.take (i + 1) = run.take i ++ [run[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]
  rfl

theorem after_snoc (s : State) (xs : Run) (r : Step) : s.after (xs ++ [r]) = Step.apply (s.after xs) r := by
  unfold State.after
  rw [List.foldl_append]
  rfl

end Gabbro.Core.AB
