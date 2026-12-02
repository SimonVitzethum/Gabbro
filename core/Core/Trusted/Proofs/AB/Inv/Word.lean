module

public import Core.Trusted.Proofs.AB.Inv.Cells

/-
  In a crash-free run of A every word is zero or holds the value of the last write of it A recorded: words
  change only by writes, which A records, and by zeroing at allocation and erasure. So a read that names no
  write returns zero, as B's reads do, and a nonzero nonce is the value of an earlier write.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Every word is zero or the value of the last recorded write of it. -/
def WordInv (s : State) : Prop :=
  ∀ loc, s.word loc = 0 ∨ ∃ (k : Nat) (w : Event), s.events[k]? = some w ∧ w.kind.writes = true ∧ w.loc = loc ∧
    w.value = s.word loc ∧
    ∀ (k' : Nat) (w' : Event), k < k' → s.events[k']? = some w' → w'.kind.writes = true → w'.loc ≠ loc

/-- Whether a step changes words. -/
def touchesWord : Step → Bool
  | .access .. | .alloc .. | .erase .. | .crash => true
  | _ => false

theorem apply_word_other (s : State) (r : Step) (h : touchesWord r = false) : (Step.apply s r).word = s.word := by
  cases r <;> first | rfl | cases h

theorem apply_wordInv (s : State) (r : Step) (hr : r ≠ .crash) (h : WordInv s) : WordInv (Step.apply s r) := by
  intro loc
  cases ht : touchesWord r with
  | false =>
    have hacc : stepAccess r = false := by cases r <;> first | rfl | cases ht
    rw [apply_word_other s r ht, apply_events, stepEvents_of_not hacc, List.append_nil]
    exact h loc
  | true =>
    cases r with
    | access c via ev a d =>
      have hw' : (Step.apply s (.access c via ev a d)).word =
          (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) := rfl
      have he' : (Step.apply s (.access c via ev a d)).events = s.events ++ [ev] := rfl
      rw [hw', he']
      by_cases hw : ev.kind.writes = true ∧ ev.loc = loc
      · obtain ⟨hw1, hw2⟩ := hw
        right
        refine ⟨s.events.length, ev, ?_, hw1, hw2, ?_, ?_⟩
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        · rw [if_pos hw1]
          show ev.value = (if loc = ev.loc then ev.value else s.word loc)
          rw [if_pos hw2.symm]
        · intro k' w' hk' hw'k
          rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at hw'k
          cases hw'k
      · have hword : (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) loc = s.word loc := by
          split
          · next hk =>
            show (if loc = ev.loc then ev.value else s.word loc) = s.word loc
            rw [if_neg (fun he => hw ⟨hk, he.symm⟩)]
          · rfl
        rw [hword]
        rcases h loc with h0 | ⟨k, w, hk, hw1, hw2, hw3, hlast⟩
        · exact Or.inl h0
        · right
          have hkl : k < s.events.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, w, by rw [List.getElem?_append_left hkl]; exact hk, hw1, hw2, hw3, fun k' w' hk' hw'k hww => ?_⟩
          by_cases hk'l : k' < s.events.length
          · rw [List.getElem?_append_left hk'l] at hw'k
            exact hlast k' w' hk' hw'k hww
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hk'l)] at hw'k
            obtain ⟨_, hwe⟩ := singleton_get hw'k
            rw [hwe] at hww ⊢
            exact fun he => hw ⟨hww, he⟩
    | alloc c base size label kind purpose dur layout exec =>
      have hw' : (Step.apply s (.alloc c base size label kind purpose dur layout exec)).word loc =
          (if base ≤ loc ∧ loc < base + size then 0 else s.word loc) := rfl
      have he' : (Step.apply s (.alloc c base size label kind purpose dur layout exec)).events = s.events := rfl
      rw [hw', he']
      split
      · exact Or.inl rfl
      · exact h loc
    | erase c via =>
      have hw' : (Step.apply s (.erase c via)).word loc =
          (if via.loc ≤ loc ∧ loc < via.loc + (s.cells via.loc).elim 1 (fun cell => cell.size) then 0
            else s.word loc) := rfl
      have he' : (Step.apply s (.erase c via)).events = s.events := rfl
      rw [hw', he']
      split
      · exact Or.inl rfl
      · exact h loc
    | crash => exact absurd rfl hr
    | _ => cases ht

/-- In a crash-free run every word is zero or the value of its last recorded write. -/
theorem wordInv_run (dom : Ctx → Domain) (run : Run) (hnc : ∀ r ∈ run, r ≠ .crash) :
    ∀ n, n ≤ run.length → WordInv ((State.empty dom).after (run.take n)) := by
  intro n
  induction n with
  | zero => intro _ loc; exact Or.inl rfl
  | succ n ih =>
    intro hn
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl]
    exact apply_wordInv _ _ (hnc _ (List.getElem_mem hnl)) (ih (by omega))

/-- A recorded write of `l` with no later recorded write of `l` is the last write `lastWriteAt` names. -/
theorem lastWriteAt_of_last {es : List Event} {l k : Nat} {w : Event} (hk : es[k]? = some w)
    (hwr : w.kind.writes = true) (hloc : w.loc = l)
    (hlast : ∀ k' w', k < k' → es[k']? = some w' → w'.kind.writes = true → w'.loc ≠ l) :
    lastWriteAt es l = some k := by
  cases h : lastWriteAt es l with
  | none =>
    exfalso
    unfold lastWriteAt at h
    have hkl : k < es.length := (List.getElem?_eq_some_iff.mp hk).1
    have hno := List.find?_eq_none.mp h k (by rw [List.mem_reverse, List.mem_range]; exact hkl)
    apply hno
    rw [hk]
    dsimp only
    rw [hwr, hloc, decide_eq_true rfl]
    rfl
  | some k' =>
    obtain ⟨w', hw', hw'r, hw'l⟩ := lastWriteAt_spec h
    have h1 : ¬ k < k' := fun hlt => hlast k' w' hlt hw' hw'r hw'l
    have h2 : ¬ k' < k := fun hlt => lastWriteAt_max h hlt hk hwr hloc
    have : k' = k := by omega
    rw [this]

/-- A read that names no write returns zero. -/
theorem word_zero_of_readsFrom_none {s : State} (hw : WordInv s) {loc : Loc} (h : readsFrom s loc = none) :
    s.word loc = 0 := by
  rcases hw loc with h0 | ⟨k, w, hk, hwr, hloc, hval, hlast⟩
  · exact h0
  · exfalso
    have hlw := lastWriteAt_of_last hk hwr hloc hlast
    unfold readsFrom at h
    rw [hlw] at h
    dsimp only at h
    rw [if_pos (by rw [hk, ← hval]; rfl)] at h
    cases h

end Gabbro.Core.AB
