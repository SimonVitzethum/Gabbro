module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerSecureB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB2

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Determinism over machine B for a family program (assignment K3-W1c, part 2): the
  course of context `0` in a start is the send/tick cycle of the loop with answers
  interleaved anywhere. The non-answer course events (the blanks) therefore occur in
  the fixed cyclic order send, tick of the send, tick of the jump, whatever the
  answers do; an input-agreement prefix relation aligns answers and blanks alike, so
  the courses are prefix-related. The equality clause is vacuous: a complete family
  execution has no context-`0` event at all, since no context ever ends.
-/

/-- Two strictly increasing lists of indices with the same members are equal. -/
theorem eq_of_pairwise_lt_mem {l1 l2 : List Nat} (h1 : l1.Pairwise (· < ·))
    (h2 : l2.Pairwise (· < ·)) (hmem : ∀ i, i ∈ l1 ↔ i ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l2 =>
      cases (hmem b).mpr List.mem_cons_self
  | cons a l1 ih =>
    obtain ⟨ha1, ha2⟩ := List.pairwise_cons.mp h1
    cases l2 with
    | nil => cases (hmem a).mp List.mem_cons_self
    | cons b l2 =>
      obtain ⟨hb1, hb2⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        have hab1 : a ∈ b :: l2 := (hmem a).mp List.mem_cons_self
        have hba1 : b ∈ a :: l1 := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp hab1 with h | h
        · exact h
        · rcases List.mem_cons.mp hba1 with h' | h'
          · exact h'.symm
          · have hlt1 := ha1 b h'
            have hlt2 := hb1 a h
            omega
      subst hab
      congr 1
      apply ih ha2 hb2
      intro i
      constructor
      · intro hi
        have hi' : i ∈ a :: l2 := (hmem i).mp (List.mem_cons_of_mem _ hi)
        rcases List.mem_cons.mp hi' with h | h
        · subst h
          exact False.elim (Nat.lt_irrefl i (ha1 i hi))
        · exact h
      · intro hi
        have hi' : i ∈ a :: l1 := (hmem i).mpr (List.mem_cons_of_mem _ hi)
        rcases List.mem_cons.mp hi' with h | h
        · subst h
          exact False.elim (Nat.lt_irrefl i (hb1 i hi))
        · exact h

/-- The course event of an event: untimed forms of the send, tick and answer, the
    crash marker for a crash, and nothing for the remaining events that a family
    execution produces (touches and transient runs are timing events). -/
def courseEv : Ev → Option Ev
  | .crash => some .crash
  | .send c m ch r _ => some (.send c m ch r none)
  | .tick c _ rd => some (.tick c 0 rd)
  | .recv c m => some (.recv c m)
  | e => if e.ctx = 0 ∧ e.ofHw = false ∧ e.timing = false then some e.untimed else none

/-- The blank course events of the family loop in cyclic order: the send, then the
    ticks of the send and of the jump. -/
def blankSend (lbl ch : Nat) : Ev := .send 0 ⟨0, lbl, 0⟩ ch false none

/-- The tick owed by the send, untimed. -/
def blankTickS (lbl ch : Nat) : Ev := .tick 0 0 (Instr.send 0 0 lbl ch false none).readsArrival

/-- The tick owed by the jump, untimed. -/
def blankTickJ (head : Nat) : Ev := .tick 0 0 (Instr.jump head).readsArrival

/-- The `p`-th blank of the send/tick cycle. -/
def blankAt (head lbl ch p : Nat) : Ev :=
  if p % 3 = 0 then blankSend lbl ch else if p % 3 = 1 then blankTickS lbl ch else blankTickJ head

/-- The course of a start follows the blank cycle: answers anywhere, blanks in
    cyclic order, and a crash restarting the cycle. -/
inductive PatternFrom (head lbl ch : Nat) : Nat → List Ev → Prop where
  | nil (p : Nat) : PatternFrom head lbl ch p []
  | crash (p : Nat) (l : List Ev) : PatternFrom head lbl ch 0 l →
      PatternFrom head lbl ch p (.crash :: l)
  | recv (p : Nat) (c : Ctx) (m : Message) (l : List Ev) :
      PatternFrom head lbl ch p l → PatternFrom head lbl ch p (.recv c m :: l)
  | blank (p : Nat) (l : List Ev) : PatternFrom head lbl ch ((p + 1) % 3) l →
      PatternFrom head lbl ch p (blankAt head lbl ch p :: l)

/-- Reading a course with answers kept and blanks blanked. -/
def blanksMap : Ev → Option Ev
  | .recv c m => some (.recv c m)
  | e => none

/-- A blank is blanked by `blanksMap`. -/
theorem blanksMap_blankAt (head lbl ch p : Nat) : blanksMap (blankAt head lbl ch p) = none := by
  show blanksMap (if p % 3 = 0 then blankSend lbl ch
    else if p % 3 = 1 then blankTickS lbl ch else blankTickJ head) = none
  by_cases h0 : p % 3 = 0
  · rw [if_pos h0]
    rfl
  · by_cases h1 : p % 3 = 1
    · rw [if_neg h0, if_pos h1]
      rfl
    · rw [if_neg h0, if_neg h1]
      rfl

/-- Prefix-related input views of two patterned courses give prefix-related courses:
    answers align by the prefix, and blanks align because both follow the same cycle
    from the same phase. -/
theorem prefix_of_patternFrom {head lbl ch : Nat} :
    ∀ {p : Nat} {es : List Ev}, PatternFrom head lbl ch p es →
      ∀ {es' : List Ev}, PatternFrom head lbl ch p es' →
        (∀ e ∈ es, e ≠ .crash) → (∀ e ∈ es', e ≠ .crash) →
        (es.map blanksMap <+: es'.map blanksMap ∨ es'.map blanksMap <+: es.map blanksMap) →
        es <+: es' ∨ es' <+: es := by
  intro p es hes
  induction hes with
  | nil q =>
    intro es' _ _ _ _
    exact Or.inl List.nil_prefix
  | @crash q l _ ih =>
    intro es' _ hno _ _
    exact (hno .crash List.mem_cons_self rfl).elim
  | @recv q c m l _ ih =>
    intro es' hes' hno hno' hpre
    cases hes' with
    | nil => exact Or.inr List.nil_prefix
    | @crash q' l' _ =>
      exact (hno' .crash List.mem_cons_self rfl).elim
    | @recv q' c' m' l' hl' =>
      have htail : (l.map blanksMap <+: l'.map blanksMap ∨
          l'.map blanksMap <+: l.map blanksMap) ∧
          (∀ e ∈ l, e ≠ .crash) ∧ (∀ e ∈ l', e ≠ .crash) := by
        refine ⟨?_, fun e he hec => hno e (List.mem_cons_of_mem _ he) hec,
          fun e he hec => hno' e (List.mem_cons_of_mem _ he) hec⟩
        rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩
        · refine Or.inl ⟨t, ?_⟩
          simp only [List.map_cons, blanksMap, List.cons_append, List.cons.injEq] at ht
          obtain ⟨hhead, ht2⟩ := ht
          cases hhead
          exact ht2
        · refine Or.inr ⟨t, ?_⟩
          simp only [List.map_cons, blanksMap, List.cons_append, List.cons.injEq] at ht
          obtain ⟨hhead, ht2⟩ := ht
          cases hhead
          exact ht2
      obtain ⟨hhead0, htail'⟩ := htail
      have hhead : c = c' ∧ m = m' := by
        rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
          simp only [List.map_cons, blanksMap, List.cons_append, List.cons.injEq] at ht
        · obtain ⟨hhead, -⟩ := ht
          cases hhead
          exact ⟨rfl, rfl⟩
        · obtain ⟨hhead, -⟩ := ht
          cases hhead
          exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hhead
      rcases ih hl' htail'.1 htail'.2 hhead0 with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨t, by simp only [List.cons_append, ht]⟩
      · exact Or.inr ⟨t, by simp only [List.cons_append, ht]⟩
    | @blank q' l' hl' =>
      rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
        simp only [List.map_cons, blanksMap_blankAt, List.cons_append] at ht <;>
        simp only [blanksMap, List.cons.injEq, ↓reduceCtorEq, false_and] at ht
  | @blank q l hl ih =>
    intro es' hes' hno hno' hpre
    cases hes' with
    | nil => exact Or.inr List.nil_prefix
    | @crash q' l' _ =>
      exact (hno' .crash List.mem_cons_self rfl).elim
    | @recv q' c' m' l' hl' =>
      rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
        simp only [List.map_cons, blanksMap_blankAt, List.cons_append] at ht <;>
        simp only [blanksMap, List.cons.injEq, ↓reduceCtorEq, false_and] at ht
    | @blank q' l' hl' =>
      have htail : (l.map blanksMap <+: l'.map blanksMap ∨
          l'.map blanksMap <+: l.map blanksMap) ∧
          (∀ e ∈ l, e ≠ .crash) ∧ (∀ e ∈ l', e ≠ .crash) := by
        refine ⟨?_, fun e he hec => hno e (List.mem_cons_of_mem _ he) hec,
          fun e he hec => hno' e (List.mem_cons_of_mem _ he) hec⟩
        rcases hpre with ⟨t, ht⟩ | ⟨t, ht⟩
        · refine Or.inl ⟨t, ?_⟩
          simp only [List.map_cons, blanksMap, List.cons_append, List.cons.injEq] at ht
          obtain ⟨-, ht2⟩ := ht
          exact ht2
        · refine Or.inr ⟨t, ?_⟩
          simp only [List.map_cons, blanksMap, List.cons_append, List.cons.injEq] at ht
          obtain ⟨-, ht2⟩ := ht
          exact ht2
      obtain ⟨hpre', hno_t, hno_t'⟩ := htail
      rcases ih hl' hno_t hno_t' hpre' with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact Or.inl ⟨t, by simp only [List.cons_append, ht]⟩
      · exact Or.inr ⟨t, by simp only [List.cons_append, ht]⟩


end Gabbro.Core.Goal.M1.FamB2
