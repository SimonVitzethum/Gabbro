module

public import Core.Trusted.Machine
public import Mathlib.Data.List.Perm.Basic

/-
  States of A that differ in their time and in the order of their bookkeeping only (`Alike`), and the edit of memory a
  hidden step makes (`Edit`): applying a step keeps states alike.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- `s'` is `s` but for memory contents, the measured time and the bookkeeping lists: cells, handles, controls of
    locks, contexts, messages, devices and the memory shape are the same. -/
inductive Framed (s : State) : State → Prop
  | mk (word durable : Loc → Nat) (freshFree : List Loc) (events : List Event) (ticks : List (Ctx × Domain × Nat))
      (archElapsed : Domain → Nat) (acquiredAt : Lock → Nat) (bypass : List (Ctx × Loc × Nat × Bool))
      (dirty : List (Loc × Nat)) (secretWrites : List (Domain × Loc × Loc × Nat))
      (written : List (Ctx × Loc)) (noncesSeen : List ((Loc × Nat) × Nat)) (keysUsed keysOnce : List (Loc × Nat)) :
      Framed s { s with
        word := word, durable := durable, freshFree := freshFree, events := events, ticks := ticks,
        archElapsed := archElapsed, acquiredAt := acquiredAt, bypass := bypass, dirty := dirty,
        secretWrites := secretWrites, written := written, noncesSeen := noncesSeen, keysUsed := keysUsed,
        keysOnce := keysOnce }

/-- The bookkeeping lists hold the same entries equally often. -/
structure SameBooks (s s' : State) : Prop where
  freshFree : s.freshFree.Perm s'.freshFree
  bypass : s.bypass.Perm s'.bypass
  dirty : s.dirty.Perm s'.dirty
  secretWrites : s.secretWrites.Perm s'.secretWrites
  written : s.written.Perm s'.written
  noncesSeen : s.noncesSeen.Perm s'.noncesSeen
  keysUsed : s.keysUsed.Perm s'.keysUsed
  keysOnce : s.keysOnce.Perm s'.keysOnce

/-- The same memory, durable memory, cells, handles, locks, contexts and messages, and the same bookkeeping in some
    order. Left out are the list of events and the times: `ticks`, `archElapsed`, `acquiredAt`. -/
structure Alike (s s' : State) : Prop where
  frame : Framed s s'
  word : s.word = s'.word
  durable : s.durable = s'.durable
  books : SameBooks s s'

theorem Framed.symm {s s' : State} (h : Framed s s') : Framed s' s := by cases h; exact .mk ..
theorem Framed.trans {a b c : State} (h : Framed a b) (h' : Framed b c) : Framed a c := by
  cases h; cases h'; exact .mk ..
theorem Framed.refl (s : State) : Framed s s := .mk ..

theorem SameBooks.symm {s s' : State} (h : SameBooks s s') : SameBooks s' s :=
  ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm⟩
theorem SameBooks.trans {a b c : State} (h : SameBooks a b) (h' : SameBooks b c) : SameBooks a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4, h.5.trans h'.5, h.6.trans h'.6, h.7.trans h'.7,
    h.8.trans h'.8⟩
theorem SameBooks.refl (s : State) : SameBooks s s :=
  ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩

theorem Alike.symm {s s' : State} (h : Alike s s') : Alike s' s := ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm⟩
theorem Alike.trans {a b c : State} (h : Alike a b) (h' : Alike b c) : Alike a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3, h.4.trans h'.4⟩
theorem Alike.refl (s : State) : Alike s s := ⟨.refl s, rfl, rfl, .refl s⟩

/-- A step without its duration, but for whether a creation has one, and without the position of the write a read names
    in the list of events. -/
def Step.plain : Step → Step
  | .alloc c base size label kind purpose dur layout exec shape =>
      .alloc c base size label kind purpose (min dur 1) layout exec shape
  | .allocFresh c base size label kind purpose dur layout exec shape content =>
      .allocFresh c base size label kind purpose (min dur 1) layout exec shape content
  | .allocFail c size label kind purpose _ layout exec owner shape =>
      .allocFail c size label kind purpose 0 layout exec owner shape
  | .free c via _ shape => .free c via 0 shape
  | .access c via ev auth _ => .access c via { ev with rf := none } auth 0
  | .crypto c key nonce purpose auth _ => .crypto c key nonce purpose auth 0
  | .ctEq c a b _ told => .ctEq c a b 0 told
  | r => r

theorem Alike.plain (s : State) (r : Step) : Alike (r.apply s) (r.plain.apply s) := by
  have pool : ∀ (d a b : Nat), (if min d 1 = 0 then a else b) = if d = 0 then a else b := fun d a b => by
    cases d with
    | zero => rfl
    | succ d => rw [if_neg (Nat.succ_ne_zero d), if_neg (by omega)]
  cases r <;> first
    | exact .refl _
    | (rw [Step.plain, Step.apply, Step.apply, pool]; exact .refl _)
    | exact ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩

theorem perm_ite {α : Type _} {p : Prop} [Decidable p] {a b a' b' : List α} (ha : a.Perm a') (hb : b.Perm b') :
    (if p then a else b).Perm (if p then a' else b') := by
  by_cases h : p
  · rw [if_pos h, if_pos h]; exact ha
  · rw [if_neg h, if_neg h]; exact hb

local macro "book" h:ident : tactic => `(tactic| first
  | exact ($h).1 | exact ($h).2 | exact ($h).3 | exact ($h).4 | exact ($h).5 | exact ($h).6 | exact ($h).7
  | exact ($h).8
  | exact ($h).1.filter _ | exact ($h).3.filter _ | exact ($h).4.filter _ | exact ($h).5.filter _
  | exact ($h).2.map _ | exact .append_left _ ($h).2 | exact .append_left _ (($h).1.filter _)
  | exact .cons _ ($h).1 | exact .cons _ ($h).2 | exact .cons _ ($h).3 | exact .cons _ ($h).4 | exact .cons _ ($h).5
  | exact .cons _ ($h).6 | exact .cons _ ($h).7 | exact .cons _ ($h).8 | exact .refl _)

local macro "books" h:ident : tactic => `(tactic| first
  | book $h | (refine perm_ite ?_ ?_ <;> book $h))

/-- A step keeps states alike. -/
theorem Alike.apply {s s' : State} (h : Alike s s') (r : Step) : Alike (r.apply s) (r.apply s') := by
  obtain ⟨hf, hw, hd, hb⟩ := h
  cases hf
  cases hw
  cases hd
  cases r with
  | crypto c key nonce purpose auth dur =>
      cases nonce with
      | none => exact ⟨.mk .., rfl, rfl, ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, .cons _ hb.7, .cons _ hb.8⟩⟩
      | some n => exact ⟨.mk .., rfl, rfl, ⟨hb.1, hb.2, hb.3, hb.4, hb.5, .cons _ hb.6, .cons _ hb.7, hb.8⟩⟩
  | drainDev l =>
      refine ⟨.mk .., rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
        first
          | book hb
          | (dsimp only [Step.apply]
             generalize (List.find? _ s.devPending) = o
             cases o <;> book hb)
  | crash | crashWarm =>
      refine ⟨.mk .., rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> first
        | book hb
        | exact (hb.4.filter _).map _
  | _ => refine ⟨.mk .., rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> books hb

/-- The change of memory a hidden step of context `c` makes, without the times: the words `at_` take the contents
    `value`, the words `gone` lose their durable contents and their entries, and each bookkeeping list grows. -/
structure Edit where
  at_ : Loc → Bool
  value : Loc → Nat
  gone : Loc → Bool
  bypass : List (Ctx × Loc × Nat × Bool)
  dirty : List (Loc × Nat)
  secretWrites : List (Domain × Loc × Loc × Nat)
  written : List (Ctx × Loc)
  noncesSeen : List ((Loc × Nat) × Nat)
  keysUsed : List (Loc × Nat)
  keysOnce : List (Loc × Nat)
  stays : Loc → Bool

/-- The state after the edit. -/
def Edit.on (e : Edit) (s : State) : State :=
  { s with
    word := fun l => if e.at_ l then e.value l else s.word l
    durable := fun l => if e.gone l then 0 else s.durable l
    freshFree := s.freshFree.filter fun l => !e.at_ l || e.stays l
    bypass := e.bypass ++ s.bypass
    dirty := e.dirty ++ s.dirty.filter fun p => !e.gone p.1
    secretWrites := e.secretWrites ++ s.secretWrites.filter fun p => !e.gone p.2.1
    written := e.written ++ s.written.filter fun p => !e.gone p.2
    noncesSeen := e.noncesSeen ++ s.noncesSeen
    keysUsed := e.keysUsed ++ s.keysUsed
    keysOnce := e.keysOnce ++ s.keysOnce }

/-- The edit is one of context `c`, and every entry it adds names a word it changes. -/
structure Edit.Of (e : Edit) (c : Ctx) : Prop where
  gone : ∀ l, e.gone l = true → e.at_ l = true
  bypass : ∀ p ∈ e.bypass, p.1 = c ∧ e.at_ p.2.1 = true
  dirty : ∀ p ∈ e.dirty, e.at_ p.1 = true
  secretWrites : ∀ p ∈ e.secretWrites, e.at_ p.2.1 = true
  written : ∀ p ∈ e.written, e.at_ p.2 = true

end Gabbro.Core.Ref
