module

public import Core.Trusted.Proofs.Memory.Litmus.LastA
public import Core.Trusted.Proofs.Solo.Threads

/-
  Machine A keeps the order of the words of one place: no run of A shows a context that loads a word, then loads another
  value of it, where the threads of the other contexts write nothing but the first value (`no_other_word`).
-/

public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB Gabbro.Core.Goal

/-- What one event shows of a thread. -/
theorem threadOf_single (c : Ctx) (e : Ev) :
    threadOf c [e] = if e.inThread c = true ∧ e.quietTick = false then [e.untimed] else [] := by
  unfold threadOf
  rw [List.filter_cons]
  split
  · next h =>
    rw [List.filter_nil, List.map_singleton, List.filter_cons, Ev.quietTick_untimed]
    split
    · next hq => rw [if_pos ⟨h, by rwa [Bool.not_eq_true'] at hq⟩]; rfl
    · next hq => rw [if_neg fun g => hq (by rw [g.2]; rfl)]; rfl
  · next h => rw [if_neg fun g => h g.1]; rfl

theorem threadOf_cons (c : Ctx) (e : Ev) (L : List Ev) : threadOf c (e :: L) = threadOf c [e] ++ threadOf c L :=
  threadOf_append c [e] L

/-- The first event a thread shows, with what comes before and behind it. -/
theorem threadOf_split {c : Ctx} {a : Ev} {R : List Ev} : ∀ {L : List Ev}, threadOf c L = a :: R →
    ∃ L₁ e L₂, L = L₁ ++ e :: L₂ ∧ threadOf c L₁ = [] ∧ e.untimed = a ∧ threadOf c L₂ = R
  | [], h => by cases h
  | e :: L, h => by
    rw [threadOf_cons, threadOf_single] at h
    split at h
    · obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp h
      exact ⟨[], e, L, rfl, rfl, h1, h2⟩
    · next g =>
      obtain ⟨L₁, e', L₂, rfl, h1, h2, h3⟩ := threadOf_split (L := L) h
      exact ⟨e :: L₁, e', L₂, rfl, by rw [threadOf_cons, threadOf_single, if_neg g, h1]; rfl, h2, h3⟩

theorem threadOf_split_append {c : Ctx} {R : List Ev} : ∀ {A L : List Ev}, threadOf c L = A ++ R →
    ∃ L₁ L₂, L = L₁ ++ L₂ ∧ threadOf c L₁ = A ∧ threadOf c L₂ = R
  | [], L, h => ⟨[], L, rfl, rfl, h⟩
  | _ :: _, _, h => by
    obtain ⟨L₁, e, L₂, rfl, h1, h2, h3⟩ := threadOf_split h
    obtain ⟨L₃, L₄, rfl, h4, h5⟩ := threadOf_split_append h3
    refine ⟨L₁ ++ e :: L₃, L₄, by rw [List.append_assoc, List.cons_append], ?_, h5⟩
    have h6 : threadOf c [e] = [e.untimed] := by
      rw [threadOf_single]
      split
      · rfl
      · next g =>
        exfalso
        rw [threadOf_append, h1, List.nil_append, threadOf_cons, threadOf_single, if_neg g, List.nil_append, h3] at h
        exact (List.cons_ne_self _ _) h.symm
    rw [threadOf_append, h1, threadOf_cons, h6, h4, h2]
    rfl

/-- Two events a thread shows one right behind the other: no event between them belongs to the thread. -/
theorem threadOf_two {c : Ctx} {a b : Ev} {A B L : List Ev} (h : threadOf c L = A ++ a :: b :: B) :
    ∃ (i j : Nat) (ea eb : Ev), i < j ∧ L[i]? = some ea ∧ L[j]? = some eb ∧ ea.untimed = a ∧ eb.untimed = b ∧
      ∀ (k : Nat) e, i < k → k < j → L[k]? = some e → threadOf c [e] = [] := by
  obtain ⟨L₁, L₂, rfl, -, h2⟩ := threadOf_split_append h
  obtain ⟨L₃, e, L₄, rfl, -, h4, h5⟩ := threadOf_split h2
  obtain ⟨L₅, e', L₆, rfl, h6, h7, -⟩ := threadOf_split h5
  refine ⟨L₁.length + L₃.length, L₁.length + L₃.length + 1 + L₅.length, e, e', by omega, ?_, ?_, h4, h7, ?_⟩
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    rw [show L₁.length + L₃.length - L₁.length - L₃.length = 0 by omega]
    rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    rw [show L₁.length + L₃.length + 1 + L₅.length - L₁.length - L₃.length = L₅.length + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · intro k x h1 h3 hk
    obtain ⟨n, rfl⟩ : ∃ n, k = L₁.length + L₃.length + (n + 1) := ⟨k - (L₁.length + L₃.length + 1), by omega⟩
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show L₁.length + L₃.length + (n + 1) - L₁.length - L₃.length = n + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega)] at hk
    obtain ⟨M, M', hM⟩ := List.append_of_mem (List.mem_of_getElem? hk)
    rw [hM, threadOf_append, threadOf_cons] at h6
    exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h6).2).1

/-- The event leaves the word `l` as it is or writes `v` there. -/
@[expose] def Ev.spares (l v : Nat) : Ev → Bool
  | .access _ e _ _ => !e.kind.writes || !(e.loc == l) || e.value == v
  | .alloc .. => false
  | .allocFresh .. => false
  | .erase .. => false
  | _ => true

/-- Hardware on which nothing but the contexts and the outside parties changes memory. -/
structure Still (hw : Hw) : Prop where
  restore : hw.noRestore = true
  stable : hw.stableHw = true
  faults : hw.faults = false
  crashes : hw.crashes = false
  reset : hw.noPartialReset = true
  coherent : hw.dmaCoherent = true
  declared : hw.noUndeclaredAccess = true
  quiet : hw.deviceReadsQuiet = true

theorem no_other_word {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) (hinv : ForcedEnded u₀.ref) (C : Still hw) {c : Ctx}
    (hc : decl.outside c = false) {A B : List Ev} {k k' : Handle} {e e' : Event}
    (ht : threadOf c (readRun u₀.ref [] (emitted CEv.emit es)) = A ++ .access k e none 0 :: .access k' e' none 0 :: B)
    (h1 : e.kind = .read) (h1' : e'.kind = .read) (h2 : e.part = {}) (h2' : e'.part = {}) (h3 : e'.loc = e.loc)
    (hx : e.ctx = c) (hx' : e'.ctx = c) (hne : e'.value ≠ e.value)
    (others : ∀ c', c' ≠ c → decl.outside c' = false → ∀ x ∈ threadOf c' (readRun u₀.ref [] (emitted CEv.emit es)),
      x.spares e.loc e.value = true)
    (hout : ∀ (n : Nat) (r : Step), (emitted CEv.emit es)[n]? = some r → decl.outside r.ctx = true →
      (∃ (i : Nat) (x : Ev), i < n ∧ (readRun u₀.ref [] (emitted CEv.emit es))[i]? = some x ∧
        x.untimed = .access k e none 0) → ¬ r.sets e.loc) : False := by
  obtain ⟨i, j, ea, eb, hij, hi, hj, ha, hb, hbt⟩ := threadOf_two ht
  have back : ∀ {n : Nat} {x : Ev} {q : Handle} {w : Event}, (readRun u₀.ref [] (emitted CEv.emit es))[n]? = some x →
      x.untimed = .access q w none 0 → w.ctx = c → ∃ v ev a d, (emitted CEv.emit es)[n]? = some (.access c v ev a d) ∧
        ev.kind = w.kind ∧ ev.part = w.part ∧ ev.loc = w.loc ∧ ev.value = w.value := by
    intro n x q w g g1 g3
    obtain ⟨hn, rfl⟩ := reading_at g
    have hr := List.getElem?_eq_getElem hn
    cases hs : (emitted CEv.emit es)[n] with
    | access c₁ v ev a d =>
      rw [hs] at g1 hr
      injection g1 with _ g1
      subst g1
      have := access_ctx h (List.mem_of_getElem? hr)
      exact ⟨v, ev, a, d, by rw [hr, ← this, show ev.ctx = c from g3], rfl, rfl, rfl, rfl⟩
    | _ => rw [hs] at g1; cases g1
  obtain ⟨v, ev, a, d, r1, r2, r3, r4, r5⟩ := back hi ha hx
  obtain ⟨v', ev', a', d', r1', r2', r3', r4', r5'⟩ := back hj hb hx'
  obtain ⟨n, r, hn, hn', hr, hs, hw⟩ := written_between h hinv (no_restore h C.restore) hij r1 r1' (r2.trans h1)
    (r2'.trans h1') (r3.trans h2) (r3'.trans h2') (r4'.trans (h3.trans r4.symm)) hc hc (by rw [r5, r5']; exact hne)
  rw [r4] at hs hw
  rw [r5] at hw
  have hlt := (List.getElem?_eq_some_iff.mp hr).1
  have hg := readRun_get u₀.ref (emitted CEv.emit es) n hlt
  rw [(List.getElem?_eq_some_iff.mp hr).2] at hg
  by_cases ho : decl.outside r.ctx = true
  · exact hout n r hr ho ⟨i, ea, hn, hi, ha⟩ hs
  have ho := Bool.eq_false_iff.mpr ho
  -- an event of a context of the program that belongs to its thread
  have mine : ∀ x : Ev, (readRun u₀.ref [] (emitted CEv.emit es))[n]? = some x → x.inThread r.ctx = true →
      x.quietTick = false → x.untimed.spares e.loc e.value = true := by
    intro x g1 g2 g3
    have g4 : x.untimed ∈ threadOf r.ctx (readRun u₀.ref [] (emitted CEv.emit es)) := by
      obtain ⟨M, M', hM⟩ := List.append_of_mem (List.mem_of_getElem? g1)
      rw [hM, threadOf_append, threadOf_cons, threadOf_single, if_pos ⟨g2, g3⟩]
      exact List.mem_append_right _ (.head _)
    by_cases g5 : r.ctx = c
    · have := hbt n x hn hn' g1
      rw [threadOf_single, ← g5, if_pos ⟨g2, g3⟩] at this
      cases this
    · exact others _ g5 ho _ g4
  have shown : ∀ x : Ev, (readRun u₀.ref [] (emitted CEv.emit es))[n]? = some x → x.inThread c = true →
      x.quietTick = false → False := by
    intro x g1 g2 g3
    have := hbt n x hn hn' g1
    rw [threadOf_single, if_pos ⟨g2, g3⟩] at this
    cases this
  have env := emitted_from h (List.mem_of_getElem? hr)
  cases r with
  | access c₁ w x b t =>
    have := access_ctx h (List.mem_of_getElem? hr)
    have hm := mine _ hg (by
      show (!false && (decide (x.ctx = c₁) && !false)) = true
      rw [this, decide_eq_true rfl]; rfl) rfl
    have h5 : (!x.kind.writes || !(x.loc == e.loc) || x.value == e.value) = true := hm
    rw [hs.1, hs.2, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.false_or, beq_iff_eq] at h5
    refine hw ?_
    simp only [Step.apply, hs.1, if_true, hs.2, upd]
    exact h5
  | alloc c₁ => exact nomatch mine _ hg (by
      show (!false && (decide (c₁ = c₁) && !false)) = true
      rw [decide_eq_true rfl]; rfl) rfl
  | allocFresh c₁ => exact nomatch mine _ hg (by
      show (!false && (decide (c₁ = c₁) && !false)) = true
      rw [decide_eq_true rfl]; rfl) rfl
  | erase c₁ => exact nomatch mine _ hg (by
      show (!false && (decide (c₁ = c₁) && !false)) = true
      rw [decide_eq_true rfl]; rfl) rfl
  | crash => exact shown _ hg rfl rfl
  | crashWarm => exact shown _ hg rfl rfl
  | restore snap => exact no_restore h C.restore snap (List.mem_of_getElem? hr)
  | fault =>
    rcases env with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · rcases g.1 with g | g
      · exact nomatch C.faults.symm.trans g
      · exact nomatch C.stable.symm.trans g
    · cases g
    · exact g.1 _ hs
  | undWrite =>
    rcases env with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · rcases g.1 with g | g
      · exact nomatch C.declared.symm.trans g
      · exact nomatch C.quiet.symm.trans g.1
    · cases g
    · exact g.1 _ hs
  | drainDev =>
    rcases env with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · exact nomatch C.coherent.symm.trans g.1
    · cases g
    · exact g.1 _ hs
  | drainDevTo =>
    rcases env with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · exact nomatch C.coherent.symm.trans g.1
    · cases g
    · exact g.1 _ hs
  | resetDev =>
    rcases env with ⟨_, _, _, _, _, _, _, hx, _⟩ | ⟨_, g⟩ | ⟨_, _, g⟩ | g
    · cases hx
    · exact nomatch C.reset.symm.trans g.1
    · cases g
    · exact g.1 _ hs
  | _ => exact hs

end Gabbro.Core.Axiomatic
