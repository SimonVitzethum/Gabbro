module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34Thread

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The send emission and the send/jump cycle of the shared privacy/guessing
  body over B (NV:290/292 kinds `3` and `4`), continued from `Prob34Thread`:
  the cycle is proved for a trailing partial cycle of length at most four.
-/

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

/-- The control at the entry of the shared body. -/
noncomputable def s34_0 {code : Code} : TCtl := TCtl.init code 0

/-- The control after the ask. -/
noncomputable def s34_1 {code : Code} : TCtl :=
  ((s34_0 (code := code)).atJoin code.joinAt).next

/-- The control after the take of the answer with payload `v`. -/
noncomputable def s34_2 {code : Code} (v : Nat) : TCtl :=
  { (s34_1 (code := code)).atJoin code.joinAt with
    msg := fun r => if r = 1 then some (3, ⟨0, 1, v⟩)
      else ((s34_1 (code := code)).atJoin code.joinAt).msg r,
    msgLab := fun r => if r = 1 then
        joinLabel (((s34_1 (code := code)).atJoin code.joinAt).lab 0)
          ((s34_1 (code := code)).atJoin code.joinAt).ctlLab
      else ((s34_1 (code := code)).atJoin code.joinAt).msgLab r,
    pc := ((s34_1 (code := code)).atJoin code.joinAt).pc + 1 }

/-- The control after the payload read. -/
noncomputable def s34_3 {code : Code} (v : Nat) : TCtl :=
  (((s34_2 (code := code) v).atJoin code.joinAt).put 2
    ((((s34_2 (code := code) v).atJoin code.joinAt).msg 1).elim 0 fun p => p.2.payload)
    (joinLabel (joinLabel
      ((((s34_2 (code := code) v).atJoin code.joinAt).msg 1).elim 0 fun p => p.2.label)
      (((s34_2 (code := code) v).atJoin code.joinAt).msgLab 1))
      ((s34_2 (code := code) v).atJoin code.joinAt).ctlLab)).next

theorem s34_0_pc {code : Code} {b : Nat} (hentry : code.entry 0 = b) :
    (s34_0 (code := code)).pc = b := hentry

theorem s34_1_pc {code : Code} {b : Nat} (hentry : code.entry 0 = b) :
    (s34_1 (code := code)).pc = b + 1 := by
  show (s34_0 (code := code)).pc + 1 = b + 1
  rw [s34_0_pc hentry]

theorem s34_2_pc {code : Code} {b : Nat} (hentry : code.entry 0 = b) (v : Nat) :
    (s34_2 (code := code) v).pc = b + 2 := by
  show (s34_1 (code := code)).pc + 1 = b + 2
  rw [s34_1_pc hentry]

theorem s34_3_pc {code : Code} {b : Nat} (hentry : code.entry 0 = b) (v : Nat) :
    (s34_3 (code := code) v).pc = b + 3 := by
  show (s34_2 (code := code) v).pc + 1 = b + 3
  rw [s34_2_pc hentry]

theorem s34_3_reg2 {code : Code} (v : Nat) :
    (s34_3 (code := code) v).reg 2 = v % 2 ^ 64 := by
  simp only [s34_3, s34_2, s34_1, s34_0, TCtl.put, TCtl.next, TCtl.atJoin, TCtl.init,
    TCtl.ctlLab, joinLabel, List.filter_nil, List.foldl_nil, Nat.or_zero, Nat.zero_or,
    ↓reduceIte, Option.elim_some]

theorem s34_3_reg0 {code : Code} (v : Nat) :
    (s34_3 (code := code) v).reg 0 = 0 := by
  simp only [s34_3, s34_2, s34_1, s34_0, TCtl.put, TCtl.next, TCtl.atJoin, TCtl.init,
    TCtl.ctlLab, joinLabel, List.filter_nil, List.foldl_nil, Nat.or_zero, Nat.zero_or,
    ↓reduceIte, show ¬ ((0 : Nat) = 2) by omega]

theorem s34_3_lab0 {code : Code} (v : Nat) :
    (s34_3 (code := code) v).lab 0 = 0 := by
  simp only [s34_3, s34_2, s34_1, s34_0, TCtl.put, TCtl.next, TCtl.atJoin, TCtl.init,
    TCtl.ctlLab, joinLabel, List.filter_nil, List.foldl_nil, Nat.or_zero, Nat.zero_or,
    ↓reduceIte, show ¬ ((0 : Nat) = 2) by omega]

theorem s34_3_lab2 {code : Code} (v : Nat) :
    (s34_3 (code := code) v).lab 2 = 1 := by
  simp only [s34_3, s34_2, s34_1, s34_0, TCtl.put, TCtl.next, TCtl.atJoin, TCtl.init,
    TCtl.ctlLab, joinLabel, List.filter_nil, List.foldl_nil, Nat.or_zero, Nat.zero_or,
    ↓reduceIte, Option.elim_some]

theorem s34_3_ctlLab {code : Code} (v : Nat) :
    (s34_3 (code := code) v).ctlLab = 0 := by
  simp only [s34_3, s34_2, s34_1, s34_0, TCtl.put, TCtl.next, TCtl.atJoin, TCtl.init,
    TCtl.ctlLab, joinLabel, List.filter_nil, List.foldl_nil, Nat.or_zero, Nat.zero_or,
    ↓reduceIte]

theorem s34_0_owed {code : Code} : (s34_0 (code := code)).owed = none := rfl

theorem s34_1_owed {code : Code} : (s34_1 (code := code)).owed = none := rfl

theorem s34_2_owed {code : Code} (v : Nat) : (s34_2 (code := code) v).owed = none := rfl

theorem s34_3_owed {code : Code} (v : Nat) : (s34_3 (code := code) v).owed = none := rfl

/-- The thread of context `0` for every prefix of the shared body. -/
theorem thread34 {code : Code} {hw : Hw} {b v N : Nat}
    (hdur : hw.dur = fun _ _ _ => 1) (htouch : hw.touch = fun _ _ _ => 0)
    (htc : hw.timingCell = fun _ => 0)
    (hask : code.instr b = some (.ask 0)) (htake : code.instr (b + 1) = some (.take 1 0))
    (hmp : code.instr (b + 2) = some (.msgPayload 2 1))
    (hsend : code.instr (b + 3) = some (.send 0 2 0 0 false none))
    (hjump : code.instr (b + 4) = some (.jump (b + 3)))
    (hentry : code.entry 0 = b) (hv : v < 2 ^ 64) :
    Thread (x34 v N) code hw 0 (TCtl.init code 0) (pairs34 v N) := by
  have hcell : hw.timingCell 0 = 0 := by rw [htc]
  have hemitsAsk : Emits (x34 v N) hw
      (fun ins' => hw.dur ins' 0 ((TCtl.init code 0).view ins')) 0 0
      ((TCtl.init code 0).atJoin code.joinAt) (.ask 0) (askEv34)
      ((TCtl.init code 0).atJoin code.joinAt).next := by
    have h0 := Emits.ask (x := x34 v N) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0 ((TCtl.init code 0).view ins'))
      (c := 0) (i := 0) (q := 0) (t := (TCtl.init code 0).atJoin code.joinAt)
    rw [show ((TCtl.init code 0).atJoin code.joinAt).reg 0 = 0 from rfl] at h0
    exact h0
  have hsilTake : ∀ {M : Nat}, 5 ≤ M →
      Silent (x34 v M) hw.hash 0 4 ((s34_1 (code := code)).atJoin code.joinAt)
        (.take 1 0) (s34_2 (code := code) v) := by
    intro M hM
    refine Silent.take 1 0 3 ⟨0, 1, v⟩
      (x34_event_lt (Nat.lt_of_lt_of_le (by decide) hM)) ?_ ?_ ?_ ?_
    · rw [show ((s34_1 (code := code)).atJoin code.joinAt).reg 0 = 0 from rfl]
    · refine Hb.po ⟨by decide, recvEv34 v, tickTEv34, ?_, ?_, ?_, ?_, ?_⟩
      · exact x34_event_lt (Nat.lt_of_lt_of_le (by decide) hM)
      · exact x34_event_lt (Nat.lt_of_lt_of_le (by decide) hM)
      · simp only [recvEv34, tickTEv34]
      · simp only [recvEv34]
      · simp only [tickTEv34]
    · rintro ⟨k, hk, -, -⟩
      exact (no34_crash hk).elim
    · intro j' msg' hev _ hhb _
      rcases recv34_cases hev with ⟨rfl, -⟩
      exact Or.inl rfl
  by_cases hN : 8 ≤ N
  · rw [pairs34_eq_suffix, ← Nat.add_sub_cancel' hN, suffix34_append]
    have hemitsAsk8 : Emits (x34 v (8 + (N - 8))) hw
        (fun ins' => hw.dur ins' 0 ((TCtl.init code 0).view ins')) 0 0
        ((TCtl.init code 0).atJoin code.joinAt) (.ask 0) (askEv34)
        ((TCtl.init code 0).atJoin code.joinAt).next := by
      have h0 := Emits.ask (x := x34 v (8 + (N - 8))) (hw := hw)
        (dur := fun ins' => hw.dur ins' 0 ((TCtl.init code 0).view ins'))
        (c := 0) (i := 0) (q := 0) (t := (TCtl.init code 0).atJoin code.joinAt)
      rw [show ((TCtl.init code 0).atJoin code.joinAt).reg 0 = 0 from rfl] at h0
      exact h0
    have hcycle : Thread (x34 v (8 + (N - 8))) code hw 0 (s34_3 (code := code) v)
        (suffix34 v 8 (N - 8)) := by
      have e : N - 8 = 5 * ((N - 8) / 5) + (N - 8) % 5 :=
        (Nat.div_add_mod (N - 8) 5).symm
      have hcycle0 : Thread (x34 v (8 + (N - 8))) code hw 0 (s34_3 (code := code) v)
          (suffix34 v 8 (5 * ((N - 8) / 5) + (N - 8) % 5)) := by
        refine thread34_cycle hdur htouch htc hsend hjump (8 + (N - 8)) 8
          ((N - 8) / 5) ((N - 8) % 5) (s34_3 (code := code) v) (Nat.le_refl 8) rfl
          (Nat.le_of_lt_add_one (Nat.mod_lt _ (Nat.zero_lt_succ 4))) ?_
          (s34_3_pc hentry v) (s34_3_owed v)
          (s34_3_reg0 v) ?_ (s34_3_lab0 v) (s34_3_lab2 v) (s34_3_ctlLab v)
        · rw [Nat.add_assoc, ← e]
          exact Nat.le_refl _
        · rw [s34_3_reg2, Nat.mod_eq_of_lt hv]
      rwa [← e] at hcycle0
    have hmpPair : Thread (x34 v (8 + (N - 8))) code hw 0 (s34_2 (code := code) v)
        ((6, .tick 0 1 false) :: (7, .touch 0 0 0) :: suffix34 v 8 (N - 8)) := by
      refine threadSilentPair (t := s34_2 (code := code) v) (ins := .msgPayload 2 1)
        (t' := s34_3 (code := code) v) hdur htouch htc ?_ rfl ?_
        (domainAt34 v (8 + (N - 8)) 6) ?_ ?_ (s34_2_owed v) (s34_3_owed v) hcycle
      · rw [s34_2_pc hentry]; exact hmp
      · exact Silent.msgPayload 2 1
      · rw [hcell]
        exact x34_uarch0 v (8 + (N - 8)) 6
          (Nat.le_trans (Nat.le_add_right 6 2) (Nat.le_add_right 8 (N - 8)))
      · rw [hcell]
        exact x34_uarch0 v (8 + (N - 8)) 7
          (Nat.le_trans (Nat.le_add_right 7 1) (Nat.le_add_right 8 (N - 8)))
    have htakePair : Thread (x34 v (8 + (N - 8))) code hw 0 (s34_1 (code := code))
        ((3, recvEv34 v) :: (4, .tick 0 1 true) :: (5, .touch 0 0 0) ::
          (6, .tick 0 1 false) :: (7, .touch 0 0 0) :: suffix34 v 8 (N - 8)) := by
      refine Thread.answer (threadSilentPair (t := s34_1 (code := code))
        (ins := .take 1 0) (t' := s34_2 (code := code) v) hdur htouch htc ?_ rfl ?_
        (domainAt34 v (8 + (N - 8)) 4) ?_ ?_ (s34_1_owed) (s34_2_owed v) hmpPair)
      · rw [s34_1_pc hentry]; exact htake
      · exact hsilTake (Nat.le_trans (Nat.le_add_right 5 3) (Nat.le_add_right 8 (N - 8)))
      · rw [hcell]
        exact x34_uarch0 v (8 + (N - 8)) 4
          (Nat.le_trans (Nat.le_add_right 4 4) (Nat.le_add_right 8 (N - 8)))
      · rw [hcell]
        exact x34_uarch0 v (8 + (N - 8)) 5
          (Nat.le_trans (Nat.le_add_right 5 3) (Nat.le_add_right 8 (N - 8)))
    refine threadEmitTriple (t := TCtl.init code 0) (t' := s34_1 (code := code))
      (ins := .ask 0) hdur htouch htc ?_ rfl hemitsAsk8 (domainAt34 v (8 + (N - 8)) 0) ?_
      s34_0_owed s34_1_owed htakePair
    · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
    · rw [hcell]
      exact x34_uarch0 v (8 + (N - 8)) 1
        (Nat.le_trans (Nat.le_add_right 1 7) (Nat.le_add_right 8 (N - 8)))
  · push_neg at hN
    by_cases hN0 : N = 0
    · subst hN0
      exact Thread.done _
    · by_cases hN1 : N = 1
      · subst hN1
        show Thread (x34 v 1) code hw 0 (TCtl.init code 0) [(0, askEv34)]
        refine threadEmitOnly ?_ hemitsAsk (domainAt34 v 1 0) s34_0_owed
        show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
      · by_cases hN2 : N = 2
        · subst hN2
          show Thread (x34 v 2) code hw 0 (TCtl.init code 0)
            [(0, askEv34), (1, .tick 0 1 false)]
          refine threadEmitTick hdur ?_ rfl hemitsAsk (domainAt34 v 2 0) ?_ s34_0_owed
          · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
          · rw [hcell]; exact x34_uarch0 v 2 1 (by decide)
        · by_cases hN3 : N = 3
          · subst hN3
            show Thread (x34 v 3) code hw 0 (TCtl.init code 0)
              [(0, askEv34), (1, .tick 0 1 false), (2, .touch 0 0 0)]
            refine threadEmitTriple hdur htouch htc ?_ rfl hemitsAsk
              (domainAt34 v 3 0) ?_ s34_0_owed s34_1_owed (Thread.done _)
            · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
            · rw [hcell]; exact x34_uarch0 v 3 1 (by decide)
          · by_cases hN4 : N = 4
            · subst hN4
              show Thread (x34 v 4) code hw 0 (TCtl.init code 0)
                [(0, askEv34), (1, .tick 0 1 false), (2, .touch 0 0 0), (3, recvEv34 v)]
              refine threadEmitTriple hdur htouch htc ?_ rfl hemitsAsk
                (domainAt34 v 4 0) ?_ s34_0_owed s34_1_owed ?_
              · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
              · rw [hcell]; exact x34_uarch0 v 4 1 (by decide)
              · exact Thread.answer (Thread.done _)
            · by_cases hN5 : N = 5
              · subst hN5
                show Thread (x34 v 5) code hw 0 (TCtl.init code 0)
                  [(0, askEv34), (1, .tick 0 1 false), (2, .touch 0 0 0),
                    (3, recvEv34 v), (4, .tick 0 1 true)]
                refine threadEmitTriple hdur htouch htc ?_ rfl hemitsAsk
                  (domainAt34 v 5 0) ?_ s34_0_owed s34_1_owed ?_
                · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
                · rw [hcell]; exact x34_uarch0 v 5 1 (by decide)
                · refine Thread.answer (threadSilentTick
                    (t := s34_1 (code := code)) (ins := .take 1 0)
                    (t' := s34_2 (code := code) v) hdur ?_ rfl ?_
                    (domainAt34 v 5 4) ?_ s34_1_owed)
                  · rw [s34_1_pc hentry]; exact htake
                  · exact hsilTake (by decide)
                  · rw [hcell]; exact x34_uarch0 v 5 4 (by decide)
              · by_cases hN6 : N = 6
                · subst hN6
                  show Thread (x34 v 6) code hw 0 (TCtl.init code 0)
                    [(0, askEv34), (1, .tick 0 1 false), (2, .touch 0 0 0),
                      (3, recvEv34 v), (4, .tick 0 1 true), (5, .touch 0 0 0)]
                  refine threadEmitTriple hdur htouch htc ?_ rfl hemitsAsk
                    (domainAt34 v 6 0) ?_ s34_0_owed s34_1_owed ?_
                  · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
                  · rw [hcell]; exact x34_uarch0 v 6 1 (by decide)
                  · refine Thread.answer (threadSilentPair
                      (t := s34_1 (code := code)) (ins := .take 1 0)
                      (t' := s34_2 (code := code) v) hdur htouch htc ?_ rfl ?_
                      (domainAt34 v 6 4) ?_ ?_ s34_1_owed (s34_2_owed v) (Thread.done _))
                    · rw [s34_1_pc hentry]; exact htake
                    · exact hsilTake (by decide)
                    · rw [hcell]; exact x34_uarch0 v 6 4 (by decide)
                    · rw [hcell]; exact x34_uarch0 v 6 5 (by decide)
                · by_cases hN7 : N = 7
                  · subst hN7
                    show Thread (x34 v 7) code hw 0 (TCtl.init code 0)
                      [(0, askEv34), (1, .tick 0 1 false), (2, .touch 0 0 0),
                        (3, recvEv34 v), (4, .tick 0 1 true), (5, .touch 0 0 0),
                        (6, .tick 0 1 false)]
                    refine threadEmitTriple hdur htouch htc ?_ rfl hemitsAsk
                      (domainAt34 v 7 0) ?_ s34_0_owed s34_1_owed ?_
                    · show code.instr (code.entry 0) = some (.ask 0); rw [hentry]; exact hask
                    · rw [hcell]; exact x34_uarch0 v 7 1 (by decide)
                    · refine Thread.answer (threadSilentPair
                        (t := s34_1 (code := code)) (ins := .take 1 0)
                        (t' := s34_2 (code := code) v) hdur htouch htc ?_ rfl ?_
                        (domainAt34 v 7 4) ?_ ?_ s34_1_owed (s34_2_owed v) ?_)
                      · rw [s34_1_pc hentry]; exact htake
                      · exact hsilTake (by decide)
                      · rw [hcell]; exact x34_uarch0 v 7 4 (by decide)
                      · rw [hcell]; exact x34_uarch0 v 7 5 (by decide)
                      · refine threadSilentTick (t := s34_2 (code := code) v)
                          (ins := .msgPayload 2 1) (t' := s34_3 (code := code) v)
                          hdur ?_ rfl ?_ (domainAt34 v 7 6) ?_ (s34_2_owed v)
                        · rw [s34_2_pc hentry]; exact hmp
                        · exact Silent.msgPayload 2 1
                        · rw [hcell]; exact x34_uarch0 v 7 6 (by decide)
                  · exfalso
                    omega

end Gabbro.Core.Goal.M1.RefNamed
