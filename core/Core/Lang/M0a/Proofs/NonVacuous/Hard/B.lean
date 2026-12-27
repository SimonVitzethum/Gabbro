module

public import Core.Lang.M0a.Proofs.NonVacuous.Hard.Base

/-
  Hardware without a row breaks the leg of machine B the row protects: for each row an execution of a refused text with
  the step of the row.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- Every header line of these texts is an idle one. -/
abbrev idleHead : List DeclLine := [.budget 0 0]

/-- One step of the hardware is an execution. -/
theorem lone (hw : Hw) (e : Ev) (hm : own 0 0 [e] = [])
    (he : Eased (listX idleHead [e]) hw (stage.decl (refText idleHead storeText)) 0 e) (ho : once [e] = true) :
    stage.execsB (refText idleHead storeText) hw (listX idleHead [e]) :=
  played (unrowed_of rfl).solo ⟨he, trivial⟩ ho (hm ▸ .done _)

theorem hardB_24 : ∃ p h x, ¬ stage.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ h.noUndeclaredAccess = false ∧
    stage.execsB p h x ∧ ¬ Typed x :=
  have P : Unrowed idleHead storeText := unrowed_of rfl
  ⟨_, { offHw with noUndeclaredAccess := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    lone _ (.undRead 0 0) rfl ⟨rfl, nought_word, nought_word⟩ rfl, fun h => h.2.2.2.2.2.1 0 _ _ rfl⟩

theorem hardB_25 : ∃ p h x, ¬ stage.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ h.residentPrivate = false ∧
    stage.execsB p h x ∧ ¬ Typed x :=
  have P : Unrowed idleHead storeText := unrowed_of rfl
  ⟨_, { offHw with residentPrivate := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    lone _ (.copyOut 0 0) rfl ⟨rfl, nought_word, nought_word⟩ rfl,
    fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 _ _ rfl⟩

theorem hardB_26 : ∃ p h x, ¬ stage.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧
    h.noPhysicalObservation = false ∧ stage.execsB p h x ∧ ¬ Typed x :=
  have P : Unrowed idleHead storeText := unrowed_of rfl
  ⟨_, { offHw with noPhysicalObservation := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    lone _ (.physObs 0 0) rfl ⟨rfl, nought_word, nought_word⟩ rfl,
    fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 _ _ rfl⟩

theorem hardB_27 : ∃ p h x, ¬ stage.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ h.noRestore = false ∧
    stage.execsB p h x ∧ ¬ CryptoHygiene x :=
  have P : Unrowed idleHead storeText := unrowed_of rfl
  ⟨_, { offHw with noRestore := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    lone _ .restore rfl rfl rfl, fun h => h.2.2.2.2.2.2.1.2 0 rfl⟩

theorem hardB_fork : ∃ p h x i, h.noRestore = false ∧ stage.execsB p h x ∧ x.event i = some .fork ∧ ¬ CryptoHygiene x :=
  ⟨_, { offHw with noRestore := false }, _, 0, rfl, lone _ .fork rfl rfl rfl, rfl,
    fun h => h.2.2.2.2.2.2.2 0 rfl⟩

theorem hardB_flip : ∃ p h x i k v, h.stableHw = false ∧ stage.execsB p h x ∧ x.event i = some (.hwFlip k v) ∧
    ¬ Typed x :=
  ⟨_, offHw, _, 0, 0, 0, rfl, lone _ (.hwFlip 0 0) rfl rfl rfl, rfl,
    fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 _ _ rfl⟩

/-- Hardware whose clock shows less once time has passed. -/
def backHw : Hw := { offHw with clock := fun _ tl => if tl.isEmpty then 1 else 0 }

theorem hardB_28 : ∃ p h x i c d, ¬ (catalogue 28).holds h ∧ stage.execsB p h x ∧
    x.event i = some (.clockJump c d) :=
  ⟨_, backHw, _, 0, 0, 0, fun ⟨_, _, h⟩ => Nat.not_succ_le_zero 0 (Nat.le_trans
      (Nat.le_min.mpr ⟨Nat.le_add_right 1 _, Nat.le_of_ble_eq_true rfl⟩) ((h 0).2.2 [] [(0, 0)])),
    lone _ (.clockJump 0 0) rfl ⟨0, [], Nat.one_pos⟩ rfl, rfl⟩

/-- The store of `storeText` through the handle of the word `0`, with its label. -/
def storeEv (w : Bool) (lb : Nat) : Ev := .access ⟨0, 0, w⟩
  { ctx := 0, kind := .write, loc := 0, order := .na, value := Bytes.set {} 0 0, rf := none, width := 1, ty := 0,
    label := joinLabel (joinLabel lb lb) (joinLabel 0 0) } none 1

/-- Context `0` stores from a control that holds the handle and the number `0` of that label. -/
theorem stores {ds : List DeclLine} {es : List Ev} {hw : Hw} (P : Unrowed ds storeText)
    (hi : refInstr ds.length storeText ds.length = some (.store 0 0 0 .na 0 1 none))
    (hx : Fits ds storeText hw es) (hd : hw.dur = fun _ _ _ => 1) {t : TCtl} {i lb : Nat} {w : Bool} (h1 : t.owed =
    none) (h2 : t.pc = (TCtl.init (stage.code (refText ds storeText)) 0).pc)
    (h3 : t.cap 0 = ⟨0, 0, w⟩) (h4 : t.reg 0 = 0) (h5 : t.lab 0 = lb) (h6 : t.ctl = []) (h7 : t.ctlLab = 0)
    (h8 : t.capLab 0 = 0) :
    Thread (listX ds es) (stage.code (refText ds storeText)) hw 0 t [(i, storeEv w lb)] := by
  have hj : t.atJoin (stage.code (refText ds storeText)).joinAt = t := by
    unfold TCtl.atJoin
    rw [h6]
    exact congrArg (fun k => { t with ctl := k }) h6.symm
  have h9 : (stage.code (refText ds storeText)).instr t.pc = some (.store 0 0 0 .na 0 1 none) :=
    (congrArg _ h2).trans (P.first hi)
  refine .emit (t' := t.next) 0 _ h1 h9 ?_ (Eased.domain hx 0 i) rfl (.done _)
  have h10 := Emits.store (x := listX ds es) (hw := hw) (dur := fun ins' => hw.dur ins' ((listX ds es).uarchAt i
    (hw.timingCell 0)) (t.view (listX ds es) i ins')) (c := 0) (i := i) (t := t) 0 0 0 .na 0 1 none none none 0 rfl rfl
  rw [hj]
  have h11 : t.addr 0 0 = 0 := by unfold TCtl.addr; rw [h3, h4]; rfl
  rw [h11, h3, h4, show Width.label 1 t.lab 0 = t.lab 0 from rfl, h5, h7, h8, hd] at h10
  rw [hd]
  exact h10

theorem hardB_29 : ∃ p h x i c pc r v hh, h.stableHw = false ∧ h.cpuFaults = false ∧ stage.execsB p h x ∧
    x.event i = some (.glitch c pc r v hh) ∧ (∃ j h e a d, i < j ∧ x.event j = some (.access h e a d)) ∧ ¬ Typed x := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  have hx : Fits idleHead storeText offHw [.glitch 0 (TCtl.init (stage.code (refText idleHead storeText)) 0).pc 0 0
      ⟨0, 0, true⟩, storeEv true 0] :=
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  exact ⟨_, offHw, _, 0, _, _, _, _, _, rfl, rfl, played P.solo hx rfl
    (.glitch (.inr rfl) rfl (stores P rfl hx rfl rfl rfl rfl rfl rfl rfl rfl rfl)), rfl, ⟨1, _, _, _, _, Nat.one_pos,
    rfl⟩,
    untyped rfl (i := 1) rfl⟩

theorem hardB_skip : ∃ p h x i c pc r v hh npc, h.stableHw = false ∧ h.cpuFaults = false ∧ stage.execsB p h x ∧
    x.event i = some (.glitchPc c pc r v hh npc) ∧ (∃ j h e a d, i < j ∧ x.event j = some (.access h e a d)) ∧
    ¬ Typed x := by
  have P : Unrowed idleHead storeText := unrowed_of rfl
  have hx : Fits idleHead storeText offHw [.glitchPc 0 (TCtl.init (stage.code (refText idleHead storeText)) 0).pc 0 0
      ⟨0, 0, true⟩ (TCtl.init (stage.code (refText idleHead storeText)) 0).pc, storeEv true 0] := ⟨rfl, ⟨rfl, rfl,
      rfl, rfl, rfl, rfl⟩, trivial⟩
  have hp : (TCtl.init (stage.code (refText idleHead storeText)) 0).pc < 2 ^ 64 := by
    rw [show (TCtl.init (stage.code (refText idleHead storeText)) 0).pc = 1 from
      congrArg (fun u => (u.ctl 0).pc) P.solo.init]
    exact Nat.one_lt_two_pow (Nat.succ_ne_zero 63)
  exact ⟨_, offHw, _, 0, _, _, _, _, _, _, rfl, rfl, played P.solo hx rfl
    (.glitchPc (.inr rfl) rfl hp (stores P rfl hx rfl rfl rfl rfl rfl rfl rfl rfl rfl)), rfl,
    ⟨1, _, _, _, _, Nat.one_pos, rfl⟩, untyped rfl (i := 1) rfl⟩

end Gabbro.Core.Lang.M0a
