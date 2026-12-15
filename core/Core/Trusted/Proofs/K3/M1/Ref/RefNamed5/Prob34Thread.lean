module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34B2

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread of context `0` for the shared privacy/guessing body over B
  (NV:290/292 kinds `3` and `4`): the ask, the answer, the take and the payload
  read, then sends of the payload separated by jumps, each instruction with
  its tick and touch under hardware with duration `1`, touch `0` and timing
  cell `0`. The send/jump cycle is proved by induction with the register and
  label invariant of the sending state.
-/

/-- The fold of labels over a filtered control list is zero when the unfiltered
    fold is. -/
theorem foldl_or_filter_zero (l : List (Nat × Nat)) (p : Nat × Nat → Bool) :
    (l.foldl (fun a e => a ||| e.1) 0) = 0 →
    ((l.filter p).foldl (fun a e => a ||| e.1) 0) = 0 := by
  have key : ∀ (l : List (Nat × Nat)) (acc : Nat),
      l.foldl (fun a e => a ||| e.1) acc = acc ||| (l.foldl (fun a e => a ||| e.1) 0) := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp only [List.foldl_nil, Nat.or_zero]
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (acc ||| a.1), ih (0 ||| a.1)]
      simp only [Nat.zero_or, Nat.or_assoc]
  intro h
  have hall : ∀ e ∈ l, e.1 = 0 := by
    induction l with
    | nil =>
      intro e he
      cases he
    | cons a l ih =>
      intro e he
      have h2 : List.foldl (fun a e => a ||| e.1) (0 ||| a.1) l = 0 := by
        have h3 : List.foldl (fun a e => a ||| e.1) 0 (a :: l) = 0 := h
        simpa only [List.foldl_cons] using h3
      rw [key] at h2
      simp only [Nat.zero_or, Nat.or_eq_zero_iff] at h2
      rcases List.mem_cons.mp he with rfl | he
      · exact h2.1
      · exact ih h2.2 e he
  have key2 : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, e.1 = 0) →
      ((l.filter p).foldl (fun a e => a ||| e.1) 0) = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hall
      simp only [List.filter_cons]
      split
      · simp only [List.foldl_cons]
        rw [key, hall a List.mem_cons_self, ih (fun e he => hall e (List.mem_cons_of_mem a he))]
        simp only [Nat.zero_or]
      · exact ih (fun e he => hall e (List.mem_cons_of_mem a he))
  exact key2 l hall

/-- The control label of a joined control is zero when the control's is. -/
theorem ctlLab_atJoin_zero {t : TCtl} (h : t.ctlLab = 0) (j : Nat → Option Nat) :
    (t.atJoin j).ctlLab = 0 := by
  simp only [TCtl.atJoin, TCtl.ctlLab] at *
  exact foldl_or_filter_zero t.ctl _ h

/-- The event at an index at least `8` depends only on the remainder. -/
theorem ev34val_ge8 {v s : Nat} (hs : 8 ≤ s) :
    ev34val v s = (match (s - 8) % 5 with
      | 0 => sendEv34 v
      | 1 => tickEv34
      | 2 => touchEv34
      | 3 => tickEv34
      | _ => touchEv34) := by
  unfold ev34val
  rw [if_neg (show ¬ s = 0 by omega), if_neg (show ¬ s = 1 by omega),
    if_neg (show ¬ s = 2 by omega), if_neg (show ¬ s = 3 by omega),
    if_neg (show ¬ s = 4 by omega), if_neg (show ¬ s = 5 by omega),
    if_neg (show ¬ s = 6 by omega), if_neg (show ¬ s = 7 by omega)]
  rfl

theorem ev34val_send {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v s = sendEv34 v := by
  simp only [ev34val_ge8 hs, hm]

theorem ev34val_tick1 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 1) = tickEv34 := by
  have h1 : ((s + 1) - 8) % 5 = 1 := by
    have e : (s + 1) - 8 = 1 + (s - 8) := by
      rw [Nat.add_comm s 1]
      exact Nat.add_sub_assoc hs 1
    rw [e, Nat.add_mod, hm]
  simp only [ev34val_ge8 (Nat.le_trans hs (Nat.le_add_right s 1)), h1]

theorem ev34val_touch2 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 2) = touchEv34 := by
  have h1 : ((s + 2) - 8) % 5 = 2 := by
    have e : (s + 2) - 8 = 2 + (s - 8) := by
      rw [Nat.add_comm s 2]
      exact Nat.add_sub_assoc hs 2
    rw [e, Nat.add_mod, hm]
  simp only [ev34val_ge8 (Nat.le_trans hs (Nat.le_add_right s 2)), h1]

theorem ev34val_tick3 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 3) = tickEv34 := by
  have h1 : ((s + 3) - 8) % 5 = 3 := by
    have e : (s + 3) - 8 = 3 + (s - 8) := by
      rw [Nat.add_comm s 3]
      exact Nat.add_sub_assoc hs 3
    rw [e, Nat.add_mod, hm]
  simp only [ev34val_ge8 (Nat.le_trans hs (Nat.le_add_right s 3)), h1]

theorem ev34val_touch4 {v s : Nat} (hs : 8 ≤ s) (hm : (s - 8) % 5 = 0) :
    ev34val v (s + 4) = touchEv34 := by
  have h1 : ((s + 4) - 8) % 5 = 4 := by
    have e : (s + 4) - 8 = 4 + (s - 8) := by
      rw [Nat.add_comm s 4]
      exact Nat.add_sub_assoc hs 4
    rw [e, Nat.add_mod, hm]
  simp only [ev34val_ge8 (Nat.le_trans hs (Nat.le_add_right s 4)), h1]

/-- The only receive of a prefix execution is the answer at index `3`. -/
theorem recv34_cases {v n j : Nat} {m : Message}
    (hj : (x34 v n).event j = some (.recv 0 m)) :
    j = 3 ∧ m = ⟨0, 1, v⟩ := by
  obtain ⟨-, he⟩ := x34_event_cases hj
  have h3 : ev34val v j = Ev.recv 0 m := he.symm
  by_cases hj0 : j = 0
  · subst hj0
    simp only [ev34val, ↓reduceIte, askEv34, recvEv34, reduceCtorEq] at h3
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [ev34val, ↓reduceIte, tickEv34, recvEv34, reduceCtorEq,
        show ¬ ((1 : Nat) = 0) by omega] at h3
    · by_cases hj2 : j = 2
      · subst hj2
        simp only [ev34val, ↓reduceIte, touchEv34, recvEv34, reduceCtorEq,
          show ¬ ((2 : Nat) = 0) by omega, show ¬ ((2 : Nat) = 1) by omega] at h3
      · by_cases hj3 : j = 3
        · subst hj3
          refine ⟨rfl, ?_⟩
          simp only [ev34val, ↓reduceIte, recvEv34, Ev.recv.injEq,
            show ¬ ((3 : Nat) = 0) by omega, show ¬ ((3 : Nat) = 1) by omega,
            show ¬ ((3 : Nat) = 2) by omega] at h3
          exact h3.2.symm
        · by_cases hj4 : j = 4
          · subst hj4
            simp only [ev34val, ↓reduceIte, tickTEv34, recvEv34, reduceCtorEq,
              show ¬ ((4 : Nat) = 0) by omega, show ¬ ((4 : Nat) = 1) by omega,
              show ¬ ((4 : Nat) = 2) by omega, show ¬ ((4 : Nat) = 3) by omega] at h3
          · by_cases hj5 : j = 5
            · subst hj5
              simp only [ev34val, ↓reduceIte, touchEv34, recvEv34, reduceCtorEq,
                show ¬ ((5 : Nat) = 0) by omega, show ¬ ((5 : Nat) = 1) by omega,
                show ¬ ((5 : Nat) = 2) by omega, show ¬ ((5 : Nat) = 3) by omega,
                show ¬ ((5 : Nat) = 4) by omega] at h3
            · by_cases hj6 : j = 6
              · subst hj6
                simp only [ev34val, ↓reduceIte, tickEv34, recvEv34, reduceCtorEq,
                  show ¬ ((6 : Nat) = 0) by omega, show ¬ ((6 : Nat) = 1) by omega,
                  show ¬ ((6 : Nat) = 2) by omega, show ¬ ((6 : Nat) = 3) by omega,
                  show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega] at h3
              · by_cases hj7 : j = 7
                · subst hj7
                  simp only [ev34val, ↓reduceIte, touchEv34, recvEv34, reduceCtorEq,
                    show ¬ ((7 : Nat) = 0) by omega, show ¬ ((7 : Nat) = 1) by omega,
                    show ¬ ((7 : Nat) = 2) by omega, show ¬ ((7 : Nat) = 3) by omega,
                    show ¬ ((7 : Nat) = 4) by omega, show ¬ ((7 : Nat) = 5) by omega,
                    show ¬ ((7 : Nat) = 6) by omega] at h3
                · have h8 : 8 ≤ j := by omega
                  rw [ev34val_ge8 h8] at h3
                  by_cases hm0 : (j - 8) % 5 = 0
                  · simp only [hm0, sendEv34, recvEv34, reduceCtorEq] at h3
                  · by_cases hm1 : (j - 8) % 5 = 1
                    · simp only [hm1, tickEv34, recvEv34, reduceCtorEq] at h3
                    · by_cases hm2 : (j - 8) % 5 = 2
                      · simp only [hm2, touchEv34, recvEv34, reduceCtorEq] at h3
                      · by_cases hm3 : (j - 8) % 5 = 3
                        · simp only [hm3, tickEv34, recvEv34, reduceCtorEq] at h3
                        · have hm4 : (j - 8) % 5 = 4 := by
                            have hlt : (j - 8) % 5 < 5 :=
                              Nat.mod_lt _ (Nat.zero_lt_succ 4)
                            cases h : (j - 8) % 5 with
                            | zero => exact absurd h hm0
                            | succ n =>
                              cases n with
                              | zero => exact absurd h hm1
                              | succ n =>
                                cases n with
                                | zero => exact absurd h hm2
                                | succ n =>
                                  cases n with
                                  | zero => exact absurd h hm3
                                  | succ n =>
                                    cases n with
                                    | zero => rfl
                                    | succ n =>
                                      rw [h] at hlt
                                      exact absurd hlt
                                        (Nat.not_lt_of_le (Nat.le_add_left 5 n))
                          simp only [hm4, touchEv34, recvEv34, reduceCtorEq] at h3

/-- The event pairs of a suffix of a prefix execution. -/
def suffix34 (v s m : Nat) : List (Nat × Ev) :=
  (List.range' s m).map (fun i => (i, ev34val v i))

/-- Prefix pairs are the suffix from `0`. -/
theorem pairs34_eq_suffix (v n : Nat) : pairs34 v n = suffix34 v 0 n := by
  simp only [pairs34, suffix34, List.range_eq_range']

/-- A suffix splits at an offset. -/
theorem suffix34_append (v s m k : Nat) :
    suffix34 v s (m + k) = suffix34 v s m ++ suffix34 v (s + m) k := by
  simp only [suffix34, ← List.range'_append_1, List.map_append]

/-- A suffix of length five more splits off its first five events. -/
theorem suffix34_append5 (v s m : Nat) :
    suffix34 v s (5 + m) = suffix34 v s 5 ++ suffix34 v (s + 5) m := by
  simp only [suffix34, ← List.range'_append_1, List.map_append]

/-- Five events of a send/jump cycle, then the rest. -/
theorem suffix34_five (v s k : Nat) :
    suffix34 v s (5 * k + 5) =
      (s, ev34val v s) :: (s + 1, ev34val v (s + 1)) :: (s + 2, ev34val v (s + 2)) ::
        (s + 3, ev34val v (s + 3)) :: (s + 4, ev34val v (s + 4)) ::
        suffix34 v (s + 5) (5 * k) := rfl

/-- Clearing the owed field of a state that owes nothing changes nothing. -/
theorem withOwedNone_eq {x : TCtl} (hx : x.owed = none) :
    ({x with owed := none} : TCtl) = x := by
  cases x
  simp only [] at hx
  rw [hx]

/-- An emitting instruction with its tick and touch, then a concrete
    continuation. -/
theorem threadEmitTriple {x : Execution} {code : Code} {hw : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hdur : hw.dur = fun _ _ _ => 1) (htouch : hw.touch = fun _ _ _ => 0)
    (htc : hw.timingCell = fun _ => 0)
    (hinstr : code.instr t.pc = some ins) (hreads : ins.readsArrival = false)
    (hemit : Emits x hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 b
      (t.atJoin code.joinAt) ins e t')
    (hdom : x.DomainAt 0 b 0)
    (huarch : x.uarchAt (b + 1) (hw.timingCell 0) = 0)
    (htowed : t.owed = none) (ht'owed : t'.owed = none)
    (hcont : Thread x code hw 0 t' evs) :
    Thread x code hw 0 t ((b, e) :: (b + 1, .tick 0 1 false) ::
      (b + 2, .touch 0 0 0) :: evs) := by
  refine Thread.emit 0 0 htowed hinstr hemit hdom ?_
  have hteq : Ev.tick 0 (hw.dur ins 0 (t.view ins)) ins.readsArrival =
      .tick 0 1 false := by
    rw [hdur, hreads]
  have hteq2 : Ev.touch 0 (hw.timingCell 0)
      (hw.touch (x.uarchAt (b + 2) (hw.timingCell 0)) ins (t.touchOf t' ins)) =
      .touch 0 0 0 := by
    rw [htc, htouch]
  rw [← hteq]
  refine @Thread.tick x code hw 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ (b + 1)
    ((b + 2, .touch 0 0 0) :: evs) rfl rfl huarch ?_
  rw [← hteq2]
  refine @Thread.touch x code hw 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, true⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, true⟩ (b + 2) evs rfl rfl ?_
  show Thread x code hw 0 { t' with owed := none } evs
  rw [withOwedNone_eq ht'owed]
  exact hcont

/-- A silent instruction with its tick and touch, then a concrete
    continuation. -/
theorem threadSilentPair {x : Execution} {code : Code} {hw : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat} {evs : List (Nat × Ev)}
    (hdur : hw.dur = fun _ _ _ => 1) (htouch : hw.touch = fun _ _ _ => 0)
    (htc : hw.timingCell = fun _ => 0)
    (hinstr : code.instr t.pc = some ins) (hreads : ins.readsArrival = false)
    (hsil : Silent x hw.hash 0 b (t.atJoin code.joinAt) ins t')
    (hdom : x.DomainAt 0 b 0)
    (huarch : x.uarchAt b (hw.timingCell 0) = 0)
    (huarch1 : x.uarchAt (b + 1) (hw.timingCell 0) = 0)
    (htowed : t.owed = none) (ht'owed : t'.owed = none)
    (hcont : Thread x code hw 0 t' evs) :
    Thread x code hw 0 t ((b, .tick 0 1 false) :: (b + 1, .touch 0 0 0) :: evs) := by
  refine Thread.silent 0 0 htowed hinstr hsil hdom ?_
  have hteq : Ev.tick 0 (hw.dur ins 0 (t.view ins)) ins.readsArrival =
      .tick 0 1 false := by
    rw [hdur, hreads]
  have hteq2 : Ev.touch 0 (hw.timingCell 0)
      (hw.touch (x.uarchAt (b + 1) (hw.timingCell 0)) ins (t.touchOf t' ins)) =
      .touch 0 0 0 := by
    rw [htc, htouch]
  rw [← hteq]
  refine @Thread.tick x code hw 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ b
    ((b + 1, .touch 0 0 0) :: evs) rfl rfl huarch ?_
  rw [← hteq2]
  refine @Thread.touch x code hw 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, true⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, true⟩ (b + 1) evs rfl rfl ?_
  show Thread x code hw 0 { t' with owed := none } evs
  rw [withOwedNone_eq ht'owed]
  exact hcont

/-- An emitting instruction and its tick only, stopping there. -/
theorem threadEmitTick {x : Execution} {code : Code} {hw : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat} {e : Ev}
    (hdur : hw.dur = fun _ _ _ => 1)
    (hinstr : code.instr t.pc = some ins) (hreads : ins.readsArrival = false)
    (hemit : Emits x hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 b
      (t.atJoin code.joinAt) ins e t')
    (hdom : x.DomainAt 0 b 0)
    (huarch : x.uarchAt (b + 1) (hw.timingCell 0) = 0)
    (htowed : t.owed = none) :
    Thread x code hw 0 t [(b, e), (b + 1, .tick 0 1 false)] := by
  refine Thread.emit 0 0 htowed hinstr hemit hdom ?_
  have hteq : Ev.tick 0 (hw.dur ins 0 (t.view ins)) ins.readsArrival =
      .tick 0 1 false := by
    rw [hdur, hreads]
  rw [← hteq]
  exact @Thread.tick x code hw 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ (b + 1) [] rfl rfl
    huarch (Thread.done _)

/-- A silent instruction and its tick only, stopping there. -/
theorem threadSilentTick {x : Execution} {code : Code} {hw : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat}
    (hdur : hw.dur = fun _ _ _ => 1)
    (hinstr : code.instr t.pc = some ins) (hreads : ins.readsArrival = false)
    (hsil : Silent x hw.hash 0 b (t.atJoin code.joinAt) ins t')
    (hdom : x.DomainAt 0 b 0)
    (huarch : x.uarchAt b (hw.timingCell 0) = 0)
    (htowed : t.owed = none) :
    Thread x code hw 0 t [(b, .tick 0 1 false)] := by
  refine Thread.silent 0 0 htowed hinstr hsil hdom ?_
  have hteq : Ev.tick 0 (hw.dur ins 0 (t.view ins)) ins.readsArrival =
      .tick 0 1 false := by
    rw [hdur, hreads]
  rw [← hteq]
  exact @Thread.tick x code hw 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, hw.timingCell 0, 0, false⟩ b [] rfl rfl
    huarch (Thread.done _)

/-- An emitting instruction only, stopping there. -/
theorem threadEmitOnly {x : Execution} {code : Code} {hw : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat} {e : Ev}
    (hinstr : code.instr t.pc = some ins)
    (hemit : Emits x hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 b
      (t.atJoin code.joinAt) ins e t')
    (hdom : x.DomainAt 0 b 0)
    (htowed : t.owed = none) :
    Thread x code hw 0 t [(b, e)] :=
  Thread.emit 0 0 htowed hinstr hemit hdom (Thread.done _)

/-- The emission of the send of the shared body from a sending state. -/
theorem thread34_sendEmit {code : Code} {hw : Hw} {v s : Nat} {t : TCtl}
    {N : Nat}
    (hreg0 : t.reg 0 = 0) (hreg2 : t.reg 2 = v) (hlab0 : t.lab 0 = 0)
    (hlab2 : t.lab 2 = 1) (hctl : t.ctlLab = 0) :
    Emits (x34 v N) hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 s
      (t.atJoin code.joinAt) (.send 0 2 0 0 false none) (sendEv34 v)
      ((t.atJoin code.joinAt).next) := by
  have h0 := Emits.send (x := x34 v N) (hw := hw)
    (dur := fun ins' => hw.dur ins' 0 (t.view ins'))
    (c := 0) (i := s) (q := 0) (p := 2) (label := 0) (channel := 0)
    (released := false) (auth := none) (ai := none)
    (t := t.atJoin code.joinAt) rfl
  have hl0 : (t.atJoin code.joinAt).lab 0 = 0 := hlab0
  have hl2 : (t.atJoin code.joinAt).lab 2 = 1 := hlab2
  have hr0 : (t.atJoin code.joinAt).reg 0 = 0 := hreg0
  have hr2 : (t.atJoin code.joinAt).reg 2 = v := hreg2
  have hctl' : (t.atJoin code.joinAt).ctlLab = 0 := ctlLab_atJoin_zero hctl _
  simp only [hr0, hr2, hl0, hl2, hctl', Bool.false_and, joinLabel, Nat.zero_or,
    Nat.or_zero, sendEv34] at h0
  exact h0

/-- The send/jump cycle from a sending state. -/
theorem thread34_cycle {code : Code} {hw : Hw} {b v : Nat}
    (hdur : hw.dur = fun _ _ _ => 1) (htouch : hw.touch = fun _ _ _ => 0)
    (htc : hw.timingCell = fun _ => 0)
    (hsend : code.instr (b + 3) = some (.send 0 2 0 0 false none))
    (hjump : code.instr (b + 4) = some (.jump (b + 3))) :
    ∀ (N s k r : Nat) (t : TCtl), 8 ≤ s → (s - 8) % 5 = 0 → r ≤ 4 →
      s + 5 * k + r ≤ N →
      t.pc = b + 3 → t.owed = none → t.reg 0 = 0 → t.reg 2 = v → t.lab 0 = 0 →
      t.lab 2 = 1 → t.ctlLab = 0 →
      Thread (x34 v N) code hw 0 t (suffix34 v s (5 * k + r)) := by
  intro N s k r
  induction k generalizing s with
  | zero =>
    intro t hs8 hm hr hsN htpc htowed hreg0 hreg2 hlab0 hlab2 hctl
    have hcell : hw.timingCell 0 = 0 := by rw [htc]
    have hemits : Emits (x34 v N) hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 s
        (t.atJoin code.joinAt) (.send 0 2 0 0 false none) (sendEv34 v)
        ((t.atJoin code.joinAt).next) :=
      thread34_sendEmit hreg0 hreg2 hlab0 hlab2 hctl
    have ht1pc : ((t.atJoin code.joinAt).next).pc = b + 4 := by
      show (t.atJoin code.joinAt).pc + 1 = b + 4
      rw [show (t.atJoin code.joinAt).pc = t.pc from rfl, htpc]
    have ht1owed : ((t.atJoin code.joinAt).next).owed = none := htowed
    have hinstr : code.instr t.pc = some (.send 0 2 0 0 false none) := by
      rw [htpc]; exact hsend
    cases r with
    | zero => exact Thread.done t
    | succ r =>
      cases r with
      | zero =>
        show Thread (x34 v N) code hw 0 t [(s, ev34val v s)]
        rw [ev34val_send hs8 hm]
        exact threadEmitOnly hinstr hemits (domainAt34 v N s) htowed
      | succ r =>
        cases r with
        | zero =>
          show Thread (x34 v N) code hw 0 t [(s, ev34val v s), (s + 1, ev34val v (s + 1))]
          rw [ev34val_send hs8 hm, ev34val_tick1 hs8 hm]
          refine threadEmitTick hdur hinstr rfl hemits (domainAt34 v N s) ?_ htowed
          rw [hcell]
          exact x34_uarch0 v N (s + 1) (Nat.le_trans (Nat.le_succ (s + 1)) hsN)
        | succ r =>
          cases r with
          | zero =>
            show Thread (x34 v N) code hw 0 t
              [(s, ev34val v s), (s + 1, ev34val v (s + 1)), (s + 2, ev34val v (s + 2))]
            rw [ev34val_send hs8 hm, ev34val_tick1 hs8 hm, ev34val_touch2 hs8 hm]
            refine threadEmitTriple hdur htouch htc hinstr rfl hemits
              (domainAt34 v N s) ?_ htowed ht1owed (Thread.done _)
            rw [hcell]
            exact x34_uarch0 v N (s + 1)
              (Nat.le_trans (Nat.le_trans (Nat.le_succ (s + 1)) (Nat.le_succ (s + 2))) hsN)
          | succ r =>
            cases r with
            | zero =>
              show Thread (x34 v N) code hw 0 t
                [(s, ev34val v s), (s + 1, ev34val v (s + 1)), (s + 2, ev34val v (s + 2)),
                  (s + 3, ev34val v (s + 3))]
              rw [ev34val_send hs8 hm, ev34val_tick1 hs8 hm, ev34val_touch2 hs8 hm,
                ev34val_tick3 hs8 hm]
              refine threadEmitTriple hdur htouch htc hinstr rfl hemits
                (domainAt34 v N s) ?_ htowed ht1owed ?_
              · rw [hcell]
                exact x34_uarch0 v N (s + 1)
                  (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ (s + 1))
                    (Nat.le_succ (s + 2))) (Nat.le_succ (s + 3))) hsN)
              · refine threadSilentTick (t := ((t.atJoin code.joinAt).next))
                  (ins := .jump (b + 3))
                  (t' := ({ ((t.atJoin code.joinAt).next).atJoin code.joinAt with pc := b + 3 }))
                  hdur ?_ rfl ?_ (domainAt34 v N (s + 3)) ?_ ht1owed
                · rw [ht1pc]; exact hjump
                · exact Silent.jump (b + 3)
                · rw [hcell]
                  exact x34_uarch0 v N (s + 3) (Nat.le_trans (Nat.le_succ (s + 3)) hsN)
            | succ r =>
              exact absurd
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
                  (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr))))
                (Nat.not_succ_le_zero r)
  | succ k ih =>
    intro t hs8 hm hr hsN htpc htowed hreg0 hreg2 hlab0 hlab2 hctl
    have hsN' : (s + 5) + 5 * k + r ≤ N := by
      rw [Nat.mul_succ, Nat.add_comm (5 * k) 5, ← Nat.add_assoc] at hsN
      exact hsN
    have hm5 : ((s + 5) - 8) % 5 = 0 := by
      have h1 : (s + 5) - 8 = 5 + (s - 8) := by
        rw [Nat.add_comm s 5]
        exact Nat.add_sub_assoc hs8 5
      rw [h1, Nat.add_mod, hm]
    rw [show 5 * (k + 1) + r = 5 + (5 * k + r) by
      rw [Nat.mul_succ, Nat.add_right_comm (5 * k) 5 r, Nat.add_comm 5 (5 * k + r)],
      suffix34_append5,
      show suffix34 v s 5 =
        [(s, ev34val v s), (s + 1, ev34val v (s + 1)), (s + 2, ev34val v (s + 2)),
          (s + 3, ev34val v (s + 3)), (s + 4, ev34val v (s + 4))] from rfl,
      ev34val_send hs8 hm, ev34val_tick1 hs8 hm, ev34val_touch2 hs8 hm,
      ev34val_tick3 hs8 hm, ev34val_touch4 hs8 hm]
    have hcell : hw.timingCell 0 = 0 := by rw [htc]
    have hemits : Emits (x34 v N) hw (fun ins' => hw.dur ins' 0 (t.view ins')) 0 s
        (t.atJoin code.joinAt) (.send 0 2 0 0 false none) (sendEv34 v)
        ((t.atJoin code.joinAt).next) :=
      thread34_sendEmit hreg0 hreg2 hlab0 hlab2 hctl
    have ht1pc : ((t.atJoin code.joinAt).next).pc = b + 4 := by
      show (t.atJoin code.joinAt).pc + 1 = b + 4
      rw [show (t.atJoin code.joinAt).pc = t.pc from rfl, htpc]
    have ht1owed : ((t.atJoin code.joinAt).next).owed = none := htowed
    rw [Nat.add_assoc] at hsN
    have hle1 : s + 1 ≤ N :=
      Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_add_left 1 (5 * k + 4))
          (Nat.le_add_right (5 * (k + 1)) r)) s) hsN
    have hle3 : s + 3 ≤ N :=
      Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right 3 2) (Nat.le_add_left 5 (5 * k)))
          (Nat.le_add_right (5 * (k + 1)) r)) s) hsN
    have hle4 : s + 4 ≤ N :=
      Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right 4 1) (Nat.le_add_left 5 (5 * k)))
          (Nat.le_add_right (5 * (k + 1)) r)) s) hsN
    refine threadEmitTriple hdur htouch htc ?_ rfl hemits (domainAt34 v N s) ?_ htowed
      ht1owed ?_
    · rw [htpc]; exact hsend
    · rw [hcell]; exact x34_uarch0 v N (s + 1) hle1
    · refine threadSilentPair (t := ((t.atJoin code.joinAt).next)) (ins := .jump (b + 3))
        (t' := ({ ((t.atJoin code.joinAt).next).atJoin code.joinAt with pc := b + 3 }))
        hdur htouch htc ?_ rfl ?_ (domainAt34 v N (s + 3)) ?_ ?_ ht1owed ht1owed ?_
      · rw [ht1pc]; exact hjump
      · exact Silent.jump (b + 3)
      · rw [hcell]; exact x34_uarch0 v N (s + 3) hle3
      · rw [hcell]; exact x34_uarch0 v N (s + 4) hle4
      · show Thread (x34 v N) code hw 0
          ({ ((t.atJoin code.joinAt).next).atJoin code.joinAt with pc := b + 3 })
          (suffix34 v (s + 5) (5 * k + r))
        refine ih (s + 5)
          ({ ((t.atJoin code.joinAt).next).atJoin code.joinAt with pc := b + 3 })
          (Nat.le_trans hs8 (Nat.le_add_right s 5)) hm5 hr hsN' rfl ht1owed ?_ ?_ ?_ ?_ ?_
        · exact hreg0
        · exact hreg2
        · exact hlab0
        · exact hlab2
        · have h2 : ((t.atJoin code.joinAt).next).ctlLab = 0 :=
            ctlLab_atJoin_zero hctl code.joinAt
          exact ctlLab_atJoin_zero h2 code.joinAt

end Gabbro.Core.Goal.M1.RefNamed
