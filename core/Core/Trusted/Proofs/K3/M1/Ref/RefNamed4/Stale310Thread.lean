module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale310B
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Text
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The thread of context `0` for the stale execution over B (NV:310): the
  constant, the ask, the first take, the payload read, the second take and the
  store, each with its tick and touch, and the two answers arriving between
  the instructions.
-/

/-- The only receives of the stale execution are its two answers. -/
theorem recv310_cases {j : Nat} {m : Message}
    (hj : x310.event j = some (.recv 0 m)) :
    (j = 5 ∧ m = ⟨7, 0, 1⟩) ∨ (j = 10 ∧ m = ⟨7, 0, 2⟩) := by
  have hj16 : j < 16 := (List.getElem_of_getElem? hj).1
  interval_cases j
  · rw [show x310.event 0 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 1 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 2 = some askEv310 from rfl] at hj; cases hj
  · rw [show x310.event 3 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 4 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 5 = some recvAEv310 from rfl] at hj
    simp only [recvAEv310, Ev.recv.injEq, Option.some.injEq, Prod.mk.injEq] at hj
    exact Or.inl ⟨rfl, hj.2.symm⟩
  · rw [show x310.event 6 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 7 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 8 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 9 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 10 = some recvBEv310 from rfl] at hj
    simp only [recvBEv310, Ev.recv.injEq, Option.some.injEq, Prod.mk.injEq] at hj
    exact Or.inr ⟨rfl, hj.2.symm⟩
  · rw [show x310.event 11 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 12 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 13 = some accessEv310 from rfl] at hj; cases hj
  · rw [show x310.event 14 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 15 = some touchEv310 from rfl] at hj; cases hj

/-- The timing cell `0` is in state `0` before every event of the stale execution. -/
theorem x310_uarch0 : ∀ i, i ≤ 15 → x310.uarchAt i 0 = 0 := by
  intro i hi
  interval_cases i <;> rfl

/-- The thread control at the start. -/
noncomputable def tB0 {M : CodeModel} : TCtl := TCtl.init (M.code r309stale) 0

/-- After the constant. -/
noncomputable def tB1 {M : CodeModel} : TCtl :=
  (((tB0 (M := M)).atJoin (M.code r309stale).joinAt).put 3 7
    (((tB0 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab)).next

/-- After the ask. -/
noncomputable def tB2 {M : CodeModel} : TCtl :=
  ((tB1 (M := M)).atJoin (M.code r309stale).joinAt).next

/-- After the first take. -/
noncomputable def tB3 {M : CodeModel} : TCtl :=
  { (tB2 (M := M)).atJoin (M.code r309stale).joinAt with
    msg := fun r => if r = 9 then some (5, ⟨7, 0, 1⟩)
      else ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).msg r,
    msgLab := fun r => if r = 9 then
        joinLabel (joinLabel (((tB2 (M := M)).atJoin (M.code r309stale).joinAt).lab 3) 0)
          ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab
      else ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).msgLab r,
    pc := ((tB2 (M := M)).atJoin (M.code r309stale).joinAt).pc + 1 }

/-- After the payload read. -/
noncomputable def tB4 {M : CodeModel} : TCtl :=
  (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).put 4
    (Option.elim (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msg 9)
      0 (fun p => p.2.payload))
    (joinLabel (joinLabel
      (Option.elim (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msg 9)
        0 (fun p => p.2.label))
      (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msgLab 9))
      (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab))).next

/-- After the second take. -/
noncomputable def tB5 {M : CodeModel} : TCtl :=
  { (tB4 (M := M)).atJoin (M.code r309stale).joinAt with
    msg := fun r => if r = 9 then some (10, ⟨7, 0, 2⟩)
      else ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).msg r,
    msgLab := fun r => if r = 9 then
        joinLabel (joinLabel (((tB4 (M := M)).atJoin (M.code r309stale).joinAt).lab 3) 0)
          ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab
      else ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).msgLab r,
    pc := ((tB4 (M := M)).atJoin (M.code r309stale).joinAt).pc + 1 }

/-- After the store. -/
noncomputable def tB6 {M : CodeModel} : TCtl :=
  ((tB5 (M := M)).atJoin (M.code r309stale).joinAt).next

theorem tB0_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (tB0 (M := M)).pc = 1 := by
  simp only [tB0, TCtl.init, r309stale_entry_all hE]

theorem tB1_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (tB1 (M := M)).pc = 2 := by
  simp only [tB1, TCtl.next, TCtl.put, TCtl.atJoin, tB0_pc hE]

theorem tB2_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (tB2 (M := M)).pc = 3 := by
  simp only [tB2, TCtl.next, TCtl.atJoin, tB1_pc hE]

theorem tB3_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (tB3 (M := M)).pc = 4 := by
  simp only [tB3, TCtl.atJoin, tB2_pc hE]

theorem tB4_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (tB4 (M := M)).pc = 5 := by
  simp only [tB4, TCtl.next, TCtl.put, TCtl.atJoin, tB3_pc hE]

theorem tB5_pc {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (tB5 (M := M)).pc = 6 := by
  simp only [tB5, TCtl.atJoin, tB4_pc hE]

theorem tB5_reg3 {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).reg 3) = 7 := by rfl

theorem tB2_reg3 {M : CodeModel} :
    (((tB2 (M := M)).atJoin (M.code r309stale).joinAt).reg 3) = 7 := by rfl

theorem tB3_msg9 {M : CodeModel} :
    (((tB3 (M := M)).atJoin (M.code r309stale).joinAt).msg 9) = some (5, ⟨7, 0, 1⟩) := by rfl

theorem tB5_reg4 {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).reg 4) = 1 := by rfl

theorem tB5_cap0 {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).cap 0) = ⟨0, 0, false⟩ := by rfl

theorem tB5_addr {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).addr 0 5) = 0 := by rfl

theorem tB5_lab4 {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 4) = 0 := by
  simp only [tB5, tB4, tB3, tB2, tB1, tB0, TCtl.atJoin, TCtl.put, TCtl.next, TCtl.init,
    TCtl.ctlLab, joinLabel, List.foldl_nil, List.filter_nil, Nat.or_zero, Nat.zero_or,
    Option.elim_some, ↓reduceIte]

theorem tB5_lab5 {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 5) = 0 := by rfl

theorem tB5_capLab0 {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).capLab 0) = 0 := by rfl

theorem tB5_ctlLab {M : CodeModel} :
    (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab) = 0 := by rfl

theorem tB0_owed {M : CodeModel} : (tB0 (M := M)).owed = none := by rfl

theorem tB1_owed {M : CodeModel} : (tB1 (M := M)).owed = none := by rfl

theorem tB2_owed {M : CodeModel} : (tB2 (M := M)).owed = none := by rfl

theorem tB3_owed {M : CodeModel} : (tB3 (M := M)).owed = none := by rfl

theorem tB4_owed {M : CodeModel} : (tB4 (M := M)).owed = none := by rfl

theorem tB5_owed {M : CodeModel} : (tB5 (M := M)).owed = none := by rfl

/-- The thread of context `0` for the stale execution. -/
theorem thread310 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread x310 (M.code r309stale) hw 0 (tB0 (M := M)) pairs310 := by
  have hinstr0 : (M.code r309stale).instr (tB0 (M := M)).pc = some (.const 3 7) := by
    rw [tB0_pc hE]
    simp only [r309stale_code hE, ↓reduceIte]
  have hinstr1 : (M.code r309stale).instr (tB1 (M := M)).pc = some (.ask 3) := by
    rw [tB1_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((2 : Nat) = 1) by omega]
  have hinstr2 : (M.code r309stale).instr (tB2 (M := M)).pc = some (.take 9 3) := by
    rw [tB2_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((3 : Nat) = 1) by omega,
      show ¬ ((3 : Nat) = 2) by omega]
  have hinstr3 : (M.code r309stale).instr (tB3 (M := M)).pc = some (.msgPayload 4 9) := by
    rw [tB3_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((4 : Nat) = 1) by omega,
      show ¬ ((4 : Nat) = 2) by omega, show ¬ ((4 : Nat) = 3) by omega]
  have hinstr4 : (M.code r309stale).instr (tB4 (M := M)).pc = some (.take 9 3) := by
    rw [tB4_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((5 : Nat) = 1) by omega,
      show ¬ ((5 : Nat) = 2) by omega, show ¬ ((5 : Nat) = 3) by omega,
      show ¬ ((5 : Nat) = 4) by omega]
  have hinstr5 : (M.code r309stale).instr (tB5 (M := M)).pc =
      some (.store 0 5 4 .rlx 0 8 none) := by
    rw [tB5_pc hE]
    simp only [r309stale_code hE, ↓reduceIte, show ¬ ((6 : Nat) = 1) by omega,
      show ¬ ((6 : Nat) = 2) by omega, show ¬ ((6 : Nat) = 3) by omega,
      show ¬ ((6 : Nat) = 4) by omega, show ¬ ((6 : Nat) = 5) by omega]
  have hdom : ∀ i, x310.DomainAt 0 i 0 := domainAt310
  have hemitsAsk : Emits x310 hw (fun ins' => hw.dur ins' 0
        (((tB1 (M := M)).atJoin (M.code r309stale).joinAt).view ins')) 0 2
      ((tB1 (M := M)).atJoin (M.code r309stale).joinAt)
      (.ask 3) askEv310 ((tB1 (M := M)).atJoin (M.code r309stale).joinAt).next := by
    have h0 := Emits.ask (x := x310) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0
        (((tB1 (M := M)).atJoin (M.code r309stale).joinAt).view ins'))
      (c := 0) (i := 2) (q := 3)
      (t := (tB1 (M := M)).atJoin (M.code r309stale).joinAt)
    rw [show (((tB1 (M := M)).atJoin (M.code r309stale).joinAt).reg 3) = 7 from rfl] at h0
    exact h0
  have hemitsStore : Emits x310 hw (fun ins' => hw.dur ins' 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view ins')) 0 13
      ((tB5 (M := M)).atJoin (M.code r309stale).joinAt)
      (.store 0 5 4 .rlx 0 8 none) accessEv310 (tB6 (M := M)) := by
    have h0 := Emits.store (x := x310) (hw := hw)
      (dur := fun ins' => hw.dur ins' 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view ins'))
      (c := 0) (i := 13)
      (k := 0) (off := 5) (v := 4) (order := .rlx) (ty := 0) (width := 8)
      (auth := none) (ai := none) (t := (tB5 (M := M)).atJoin (M.code r309stale).joinAt) rfl
    rw [show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).cap 0) = ⟨0, 0, false⟩ from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).addr 0 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).reg 4) = 1 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 4) = 0 from tB5_lab4,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).lab 5) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).capLab 0) = 0 from rfl,
      show (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).ctlLab) = 0 from rfl,
      show (hw.dur (.store 0 5 4 .rlx 0 8 none) 0
        (((tB5 (M := M)).atJoin (M.code r309stale).joinAt).view (.store 0 5 4 .rlx 0 8 none))) = 1
        from hdur _ _ _] at h0
    simp only [joinLabel, Nat.or_zero] at h0
    exact h0
  have hsilentTake1 : Silent x310 hw.hash 0 6 ((tB2 (M := M)).atJoin (M.code r309stale).joinAt)
      (.take 9 3) (tB3 (M := M)) := by
    refine Silent.take (t := ((tB2 (M := M)).atJoin (M.code r309stale).joinAt))
      9 3 5 ⟨7, 0, 1⟩ rfl rfl ?_ ?_ ?_
    · exact Hb.po ⟨by omega, recvAEv310, tickTEv310, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, -, -⟩
      exact (no310_crash hk).elim
    · intro j' msg' hev _ hhb _
      rcases recv310_cases hev with ⟨rfl, rfl⟩ | ⟨hj10, -⟩
      · exact Or.inl rfl
      · rw [hj10] at hhb
        have hlt := x310_hb_lt hhb
        omega
  have hsilentTake2 : Silent x310 hw.hash 0 11 ((tB4 (M := M)).atJoin (M.code r309stale).joinAt)
      (.take 9 3) (tB5 (M := M)) := by
    refine Silent.take (t := ((tB4 (M := M)).atJoin (M.code r309stale).joinAt))
      9 3 10 ⟨7, 0, 2⟩ rfl rfl ?_ ?_ ?_
    · exact Hb.po ⟨by omega, recvBEv310, tickTEv310, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, -, -⟩
      exact (no310_crash hk).elim
    · intro j' msg' hev _ hhb _
      rcases recv310_cases hev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Hb.po ⟨by omega, recvAEv310, recvBEv310, rfl, rfl, rfl, rfl, rfl⟩)
      · exact Or.inl rfl
  have h15 : Thread x310 (M.code r309stale) hw 0
      { tB6 (M := M) with owed := some ⟨.store 0 5 4 .rlx 0 8 none,
          (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none),
          (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none),
          hw.timingCell 0, 0, true⟩ } [(15, touchEv310)] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 15 (hw.timingCell 0)) (.store 0 5 4 .rlx 0 8 none)
          ((tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @Thread.touch x310 (M.code r309stale) hw 0 _ ⟨.store 0 5 4 .rlx 0 8 none, (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none), (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none), hw.timingCell 0, 0, true⟩ 15 [] rfl rfl (Thread.done _)
  have h14 : Thread x310 (M.code r309stale) hw 0
      { tB6 (M := M) with owed := some ⟨.store 0 5 4 .rlx 0 8 none,
          (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none),
          (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none),
          hw.timingCell 0, 0, false⟩ } [(14, tickEv310), (15, touchEv310)] := by
    have htickEq : tickEv310 = .tick 0 (hw.dur (.store 0 5 4 .rlx 0 8 none) 0
        ((tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none))) false := by
      simp only [tickEv310, hdur]
    rw [htickEq]
    exact @Thread.tick x310 (M.code r309stale) hw 0 _ ⟨.store 0 5 4 .rlx 0 8 none, (tB5 (M := M)).view (.store 0 5 4 .rlx 0 8 none), (tB5 (M := M)).touchOf (tB6 (M := M)) (.store 0 5 4 .rlx 0 8 none), hw.timingCell 0, 0, false⟩ 14 [(15, touchEv310)] rfl rfl (by rw [tcell 0]; exact x310_uarch0 14 (by omega)) h15
  have h13 : Thread x310 (M.code r309stale) hw 0 (tB5 (M := M))
      [(13, accessEv310), (14, tickEv310), (15, touchEv310)] :=
    Thread.emit 0 0 tB5_owed hinstr5 hemitsStore (hdom 13) h14
  have h12 : Thread x310 (M.code r309stale) hw 0
      { tB5 (M := M) with owed := some ⟨.take 9 3,
          (tB4 (M := M)).view (.take 9 3),
          (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, true⟩ }
      [(12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 12 (hw.timingCell 0)) (.take 9 3)
          ((tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @Thread.touch x310 (M.code r309stale) hw 0 { tB5 (M := M) with owed := some ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ } ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ 12 [(13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl h13
  have h11 : Thread x310 (M.code r309stale) hw 0
      { tB5 (M := M) with owed := some ⟨.take 9 3,
          (tB4 (M := M)).view (.take 9 3),
          (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, false⟩ }
      [(11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310),
        (15, touchEv310)] := by
    nth_rewrite 1 [show tickTEv310 = .tick 0
        (hw.dur (.take 9 3) 0 ((tB4 (M := M)).view (.take 9 3))) true from by
      simp only [tickTEv310, hdur]]
    exact @Thread.tick x310 (M.code r309stale) hw 0 { tB5 (M := M) with owed := some ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ } ⟨.take 9 3, (tB4 (M := M)).view (.take 9 3), (tB4 (M := M)).touchOf (tB5 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ 11 [(12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl (by rw [tcell 0]; exact x310_uarch0 11 (by omega)) h12
  have h10 : Thread x310 (M.code r309stale) hw 0 (tB4 (M := M))
      [(10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] :=
    Thread.answer (Thread.silent 0 0 tB4_owed hinstr4 hsilentTake2 (hdom 11) h11)
  have h8 : Thread x310 (M.code r309stale) hw 0
      { tB4 (M := M) with owed := some ⟨.msgPayload 4 9,
          (tB3 (M := M)).view (.msgPayload 4 9),
          (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9),
          hw.timingCell 0, 0, true⟩ }
      [(9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 9 (hw.timingCell 0)) (.msgPayload 4 9)
          ((tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @Thread.touch x310 (M.code r309stale) hw 0 { tB4 (M := M) with owed := some ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, true⟩ } ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, true⟩ 9 [(10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl h10
  have h8' : Thread x310 (M.code r309stale) hw 0
      { tB4 (M := M) with owed := some ⟨.msgPayload 4 9,
          (tB3 (M := M)).view (.msgPayload 4 9),
          (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9),
          hw.timingCell 0, 0, false⟩ }
      [(8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show tickEv310 = .tick 0
        (hw.dur (.msgPayload 4 9) 0 ((tB3 (M := M)).view (.msgPayload 4 9))) false from by
      simp only [tickEv310, hdur]]
    exact @Thread.tick x310 (M.code r309stale) hw 0 { tB4 (M := M) with owed := some ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, false⟩ } ⟨.msgPayload 4 9, (tB3 (M := M)).view (.msgPayload 4 9), (tB3 (M := M)).touchOf (tB4 (M := M)) (.msgPayload 4 9), hw.timingCell 0, 0, false⟩ 8 [(9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl (by rw [tcell 0]; exact x310_uarch0 8 (by omega)) h8
  have h7 : Thread x310 (M.code r309stale) hw 0 (tB3 (M := M))
      [(8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] :=
    Thread.silent 0 0 tB3_owed hinstr3 (Silent.msgPayload 4 9) (hdom 8) h8'
  have h6 : Thread x310 (M.code r309stale) hw 0
      { tB3 (M := M) with owed := some ⟨.take 9 3,
          (tB2 (M := M)).view (.take 9 3),
          (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, true⟩ }
      [(7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 7 (hw.timingCell 0)) (.take 9 3)
          ((tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @Thread.touch x310 (M.code r309stale) hw 0 { tB3 (M := M) with owed := some ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ } ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, true⟩ 7 [(8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl h7
  have h6' : Thread x310 (M.code r309stale) hw 0
      { tB3 (M := M) with owed := some ⟨.take 9 3,
          (tB2 (M := M)).view (.take 9 3),
          (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3),
          hw.timingCell 0, 0, false⟩ }
      [(6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show tickTEv310 = .tick 0
        (hw.dur (.take 9 3) 0 ((tB2 (M := M)).view (.take 9 3))) true from by
      simp only [tickTEv310, hdur]]
    exact @Thread.tick x310 (M.code r309stale) hw 0 { tB3 (M := M) with owed := some ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ } ⟨.take 9 3, (tB2 (M := M)).view (.take 9 3), (tB2 (M := M)).touchOf (tB3 (M := M)) (.take 9 3), hw.timingCell 0, 0, false⟩ 6 [(7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl (by rw [tcell 0]; exact x310_uarch0 6 (by omega)) h6
  have h5 : Thread x310 (M.code r309stale) hw 0 (tB2 (M := M))
      [(5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310),
        (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310),
        (13, accessEv310), (14, tickEv310), (15, touchEv310)] :=
    Thread.answer (Thread.silent 0 0 tB2_owed hinstr2 hsilentTake1 (hdom 6) h6')
  have h4 : Thread x310 (M.code r309stale) hw 0
      { tB2 (M := M) with owed := some ⟨.ask 3,
          (tB1 (M := M)).view (.ask 3),
          (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3),
          hw.timingCell 0, 0, true⟩ }
      [(4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310),
        (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 4 (hw.timingCell 0)) (.ask 3)
          ((tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @Thread.touch x310 (M.code r309stale) hw 0 { tB2 (M := M) with owed := some ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, true⟩ } ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, true⟩ 4 [(5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl h5
  have h3 : Thread x310 (M.code r309stale) hw 0
      { tB2 (M := M) with owed := some ⟨.ask 3,
          (tB1 (M := M)).view (.ask 3),
          (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3),
          hw.timingCell 0, 0, false⟩ }
      [(3, tickEv310), (4, touchEv310), (5, recvAEv310), (6, tickTEv310),
        (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310),
        (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310),
        (15, touchEv310)] := by
    nth_rewrite 1 [show tickEv310 = .tick 0
        (hw.dur (.ask 3) 0 ((tB1 (M := M)).view (.ask 3))) false from by
      simp only [tickEv310, hdur]]
    exact @Thread.tick x310 (M.code r309stale) hw 0 { tB2 (M := M) with owed := some ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, false⟩ } ⟨.ask 3, (tB1 (M := M)).view (.ask 3), (tB1 (M := M)).touchOf (tB2 (M := M)) (.ask 3), hw.timingCell 0, 0, false⟩ 3 [(4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl (by rw [tcell 0]; exact x310_uarch0 3 (by omega)) h4
  have h2 : Thread x310 (M.code r309stale) hw 0 (tB1 (M := M))
      [(2, askEv310), (3, tickEv310), (4, touchEv310), (5, recvAEv310),
        (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
        (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
        (14, tickEv310), (15, touchEv310)] :=
    Thread.emit 0 0 tB1_owed hinstr1 hemitsAsk (hdom 2) h3
  have h1 : Thread x310 (M.code r309stale) hw 0
      { tB1 (M := M) with owed := some ⟨.const 3 7,
          (tB0 (M := M)).view (.const 3 7),
          (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7),
          hw.timingCell 0, 0, true⟩ }
      [(1, touchEv310), (2, askEv310), (3, tickEv310), (4, touchEv310),
        (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310),
        (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310),
        (13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show touchEv310 = .touch 0 (hw.timingCell 0)
        (hw.touch (x310.uarchAt 1 (hw.timingCell 0)) (.const 3 7)
          ((tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7))) from by
      simp only [touchEv310, tcell 0, htouch]]
    exact @Thread.touch x310 (M.code r309stale) hw 0 { tB1 (M := M) with owed := some ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, true⟩ } ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, true⟩ 1 [(2, askEv310), (3, tickEv310), (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl h2
  have h0 : Thread x310 (M.code r309stale) hw 0
      { tB1 (M := M) with owed := some ⟨.const 3 7,
          (tB0 (M := M)).view (.const 3 7),
          (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7),
          hw.timingCell 0, 0, false⟩ }
      [(0, tickEv310), (1, touchEv310), (2, askEv310), (3, tickEv310),
        (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310),
        (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310),
        (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] := by
    nth_rewrite 1 [show tickEv310 = .tick 0
        (hw.dur (.const 3 7) 0 ((tB0 (M := M)).view (.const 3 7))) false from by
      simp only [tickEv310, hdur]]
    exact @Thread.tick x310 (M.code r309stale) hw 0 { tB1 (M := M) with owed := some ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, false⟩ } ⟨.const 3 7, (tB0 (M := M)).view (.const 3 7), (tB0 (M := M)).touchOf (tB1 (M := M)) (.const 3 7), hw.timingCell 0, 0, false⟩ 0 [(1, touchEv310), (2, askEv310), (3, tickEv310), (4, touchEv310), (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310), (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310), (14, tickEv310), (15, touchEv310)] rfl rfl (by rw [tcell 0]; exact x310_uarch0 0 (by omega)) h1
  exact Thread.silent 0 0 tB0_owed hinstr0 (Silent.const 3 7) (hdom 0) h0

end Gabbro.Core.Goal.M1.RefNamed
