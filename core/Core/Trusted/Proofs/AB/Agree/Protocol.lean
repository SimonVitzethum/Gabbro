module

public import Core.Trusted.Proofs.AB.Agree.Hold

/-
  A and B agree on protocols: the events B lists for a context, in program order, are the events of the
  reading of the context's steps, in the order of the run, so the questions it sends on a channel are the
  questions A finds the context sending there.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Two increasing lists with the same members are equal. -/
theorem sorted_eq : ∀ l1 l2 : List Nat, l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x, x ∈ l1 ↔ x ∈ l2) →
    l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ h
    cases l2 with
    | nil => rfl
    | cons b t => exact absurd ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) (by intro hm; cases hm)
  | cons a t1 ih =>
    intro l2 h1 h2 h
    cases l2 with
    | nil => exact absurd ((h a).mp (List.mem_cons.mpr (Or.inl rfl))) (by intro hm; cases hm)
    | cons b t2 =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons.mpr (Or.inl rfl))) with e | ha2
        · exact e
        · rcases List.mem_cons.mp ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) with e | hb1
          · exact e.symm
          · have hlt1 : a < b := h1.1 b hb1
            have hlt2 : b < a := h2.1 a ha2
            omega
      subst hab
      congr 1
      refine ih t2 h1.2 h2.2 (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · rcases List.mem_cons.mp ((h x).mp (List.mem_cons.mpr (Or.inr hx))) with e | e
        · have hlt : a < x := h1.1 x hx
          omega
        · exact e
      · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons.mpr (Or.inr hx))) with e | e
        · have hlt : a < x := h2.1 x hx
          omega
        · exact e

theorem filterMap_of_map_some {β : Type} {F : Nat → Option Ev} {sq : Ev → Option β} :
    ∀ (is : List Nat) (es : List Ev), is.map F = es.map some → es.filterMap sq = is.filterMap fun i => (F i).bind sq := by
  intro is
  induction is with
  | nil =>
    intro es h
    cases es with
    | nil => rfl
    | cons e es' => cases h
  | cons a t ih =>
    intro es h
    cases es with
    | nil => cases h
    | cons e es' =>
      rw [List.map_cons, List.map_cons] at h
      injection h with hFa htl
      simp only [List.filterMap_cons, hFa, Option.bind_some, ih es' htl]

theorem filterMap_range {α : Type} (h : Step → Option α) (run : Run) :
    ∀ n, n ≤ run.length → (run.take n).filterMap h = (List.range n).filterMap fun i => run[i]?.bind h := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [List.take_succ, List.filterMap_append, ih (by omega), List.range_succ, List.filterMap_append]
    congr 1
    rw [filterMap_single]
    show run[n]?.toList.filterMap h = (run[n]?.bind h).toList
    cases run[n]? with
    | none => rfl
    | some r => exact filterMap_single h r

theorem filterMap_eq_range {α : Type} (h : Step → Option α) (run : Run) :
    run.filterMap h = (List.range run.length).filterMap fun i => run[i]?.bind h := by
  have := filterMap_range h run run.length (Nat.le_refl _)
  rwa [List.take_length] at this

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))]

def Ev.isCrash : Ev → Bool
  | .crash => true
  | _ => false

/-- Whether the event at `i` is one B lists for context `c`: of `c`, no crash and no timing event. -/
def threadMember (x : Execution) (c : Ctx) (i : Nat) : Bool :=
  match x.event i with
  | some e => Nat.beq e.ctx c && !e.ofHw && !e.timing
  | none => false

theorem threadMember_iff {x : Execution} {c : Ctx} {i : Nat} :
    threadMember x c i = true ↔ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false := by
  unfold threadMember
  cases h : x.event i with
  | none =>
    constructor
    · intro h'
      cases h'
    · rintro ⟨e, he, _⟩
      cases he
  | some e =>
    constructor
    · intro h'
      rw [Bool.and_eq_true, Bool.and_eq_true] at h'
      obtain ⟨⟨h1, h2⟩, h3⟩ := h'
      refine ⟨e, rfl, Nat.eq_of_beq_eq_true h1, ?_, ?_⟩
      · cases hh : e.ofHw with
        | false => rfl
        | true => rw [hh] at h2; cases h2
      · cases ht : e.timing with
        | false => rfl
        | true => rw [ht] at h3; cases h3
    · rintro ⟨e', he', hctx, hnh, ht⟩
      injection he' with he''
      subst he''
      show (Nat.beq e.ctx c && !e.ofHw && !e.timing) = true
      rw [hctx, Nat.beq_refl, ht, hnh]
      rfl

/-- Whether the event at `i` is a crash. -/
def isCrashAt (x : Execution) (i : Nat) : Bool :=
  match x.event i with
  | some e => e.isCrash
  | none => false

theorem isCrashAt_iff {x : Execution} {i : Nat} : isCrashAt x i = true ↔ x.event i = some .crash := by
  unfold isCrashAt
  cases h : x.event i with
  | none => exact ⟨fun h' => (by cases h'), fun h' => (by cases h')⟩
  | some e =>
    constructor
    · intro h'
      cases e <;> first | rfl | cases h'
    · intro h'
      injection h' with h''
      subst h''
      rfl

theorem threadMemberC_iff {x : Execution} {c : Ctx} {i : Nat} :
    (threadMember x c i || isCrashAt x i) = true ↔
      ∃ e, x.event i = some e ∧ ((e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) ∨ e = .crash) := by
  rw [Bool.or_eq_true, threadMember_iff, isCrashAt_iff]
  constructor
  · rintro (⟨e, he, h⟩ | h)
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨_, h, Or.inr rfl⟩
  · rintro ⟨e, he, h | h⟩
    · exact Or.inl ⟨e, he, h⟩
    · subst h
      exact Or.inr he

/-- The messages each context of the reading of a run of A sends on a channel with a declared protocol walk
    it in every start, when they do in A. -/
theorem agree_protocolsKept {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    {protocol : Nat → Option (List (Nat × Nat × Nat))} (hR : RunOk decl hw dom dR run)
    (h : Gabbro.Core.Axiomatic.ProtocolsKept protocol run) : (readX dom dR run).ProtocolsKept protocol := by
  intro c ch ts es hp ⟨is, hpw, hmem, hmap⟩
  have hA := h c ch ts hp
  suffices hs : sentOnEvs ch es = sentOn c ch run by
    rw [hs]
    exact hA
  have his : is = (List.range run.length).filter
      (fun i => threadMember (readX dom dR run) c i || isCrashAt (readX dom dR run) i) := by
    refine sorted_eq _ _ (hpw.imp fun hb => hR.hb _ _ hb) (List.pairwise_lt_range.filter _) (fun x => ?_)
    rw [hmem, List.mem_filter, List.mem_range]
    constructor
    · intro hx
      obtain ⟨e, he, _⟩ := id hx
      exact ⟨(reading_at (he : (readRun (State.empty dom dR) [] run)[x]? = _)).1, threadMemberC_iff.mpr hx⟩
    · intro ⟨_, hq⟩
      exact threadMemberC_iff.mp hq
  unfold sentOnEvs sentOn
  rw [filterMap_of_map_some is es hmap, his, List.filterMap_filter]
  rw [filterMap_eq_range _ run]
  refine filterMap_congr_mem _ fun i hi => ?_
  have hil : i < run.length := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hil]
  cases hr' : run[i] with
  | send c' m ch' rr a =>
    have hev := readX_at (dR := dR) (dom := dom) hil hr'
    have hnc : isCrashAt (readX dom dR run) i = false := by
      cases hq : isCrashAt (readX dom dR run) i with
      | false => rfl
      | true =>
        rw [isCrashAt_iff, hev] at hq
        cases hq
    by_cases hc : c' = c
    · have hq : (threadMember (readX dom dR run) c i || isCrashAt (readX dom dR run) i) = true :=
        threadMemberC_iff.mpr ⟨_, hev, Or.inl ⟨hc, rfl, rfl⟩⟩
      rw [if_pos hq, hev]
      show (if ch' = ch then some (some (toMessage m).qid) else none) =
        (if c' = c ∧ ch' = ch then some (some m.qid) else none)
      by_cases hch : ch' = ch
      · rw [if_pos hch, if_pos ⟨hc, hch⟩]
        rfl
      · rw [if_neg hch, if_neg fun h' => hch h'.2]
    · have hq : (threadMember (readX dom dR run) c i || isCrashAt (readX dom dR run) i) = false := by
        cases hq' : (threadMember (readX dom dR run) c i || isCrashAt (readX dom dR run) i) with
        | false => rfl
        | true =>
          obtain ⟨e, he, hor⟩ := threadMemberC_iff.mp hq'
          rw [hev] at he
          cases he
          rcases hor with ⟨hctx, _⟩ | hcr
          · exact absurd hctx hc
          · cases hcr
      rw [if_neg (by rw [hq]; exact Bool.false_ne_true)]
      show none = (if c' = c ∧ ch' = ch then some (some m.qid) else none)
      rw [if_neg fun h' => hc h'.1]
  | crash =>
    have hev := readX_at (dR := dR) (dom := dom) hil hr'
    have hq : (threadMember (readX dom dR run) c i || isCrashAt (readX dom dR run) i) = true :=
      threadMemberC_iff.mpr ⟨_, hev, Or.inr rfl⟩
    rw [if_pos hq, hev]
    rfl
  | _ =>
    have hev := readX_at (dR := dR) (dom := dom) hil hr'
    split
    · rw [hev]
      rfl
    · rfl

end Gabbro.Core.AB
