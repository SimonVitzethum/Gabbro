module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286EvsStep
public import Core.Trusted.Proofs.AB.Inv.Visible
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The load readings of trace B (NV:286), continued from `Race286EvsStep`:
  each load reads its explicit prefix and the visible update there.

  The proofs are stepwise, one small lemma per list step and per state step:
  the visible update of a prefix is moved one appended event at a time
  (`AB.snoc_visible_keep` off the write, `AB.snoc_update_visible` at the
  write), the word at `0` is moved one successor at a time, and one generic
  load lemma combines the cap, address, word and visible-update facts of a
  single state. No proof unfolds a whole trace or the visible update of a
  whole prefix in one kernel evaluation.
-/

/-- An index below `n` reads the same entry of `l.take n` as of `l`. -/
theorem getElem?_take_of_lt {α : Type} {l : List α} {n i : Nat} (h : i < n) :
    (l.take n)[i]? = l[i]? := by
  induction l generalizing n i with
  | nil => cases n <;> cases i <;> rfl
  | cons a l ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero i h).elim
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by omega)

/-- Every prefix of trace B names no cell by an erasure or a persist, so the
    coverage invariant the snoc lemmas for the visible update need holds for
    every prefix: trace B contains no erasure and no persist at all. -/
theorem covInv_takeB {M : CodeModel} (n : Nat) : AB.CovInv ((r286raceRunEvsB (M := M)).take n) := by
  intro u c h hh
  have hlt : u < 38 := by
    have h1 : u < ((r286raceRunEvsB (M := M)).take n).length := by
      rcases hh with hh | hh <;> exact (List.getElem?_eq_some_iff.mp hh).1
    rw [List.length_take, (r286raceRunEvsB (M := M))_length] at h1
    omega
  have hh' : (r286raceRunEvsB (M := M))[u]? = some (.erase c h) ∨
      (r286raceRunEvsB (M := M))[u]? = some (.persist c h) := by
    have hlt' : u < n := by
      have h1 : u < ((r286raceRunEvsB (M := M)).take n).length := by
        rcases hh with hh | hh <;> exact (List.getElem?_eq_some_iff.mp hh).1
      rw [List.length_take] at h1
      omega
    rcases hh with hh | hh
    · exact Or.inl (by rw [← getElem?_take_of_lt hlt']; exact hh)
    · exact Or.inr (by rw [← getElem?_take_of_lt hlt']; exact hh)
  interval_cases u <;> rcases hh' with hh' | hh' <;> cases hh'

/-- An appended event that does not update word `0` and is no crash leaves
    the update word `0` shows under no durable region. -/
theorem r286raceVisKeep {evs : List Ev} {e : Ev} (hcov : AB.CovInv evs)
    (hu : updatesIn (evs ++ [e]) 0 (some e) = false)
    (hd : drainedAt (evs ++ [e]) 0 evs.length = false)
    (hc : isCrash (some e) = false) :
    visibleUpdate none (evs ++ [e]) 0 = visibleUpdate none evs 0 :=
  AB.snoc_visible_keep hcov (Or.inl hu) hd hc

/-- An appended write of word `0` becomes the update word `0` shows under no
    durable region. -/
theorem r286raceVisWrite {evs : List Ev} {e : Ev}
    (hu : updatesIn (evs ++ [e]) 0 (some e) = true)
    (hk : keepsIn none (evs ++ [e]) evs.length = false) :
    visibleUpdate none (evs ++ [e]) 0 = some evs.length :=
  AB.snoc_update_visible (by rw [hu]; exact Bool.true_or _) hk

/-- Before the first load of trace B there is no visible update of word `0`:
    the tick and the touch at the head update nothing. -/
theorem r286raceVuB2 : {M : CodeModel} :
    visibleUpdate none ((r286raceRunEvsB (M := M)).take 2) 0 = none := by
  rw [show (r286raceRunEvsB (M := M)).take 2 = (r286raceRunEvsB (M := M)).take 1 ++ [.touch 0 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 1) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 1 = (r286raceRunEvsB (M := M)).take 0 ++ [.tick 0 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 0) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl]
  rfl

/-- At the second load of trace B the visible update of word `0` is the store
    at index `10`: the tick and touch after it update nothing. -/
theorem r286raceVuB13 : {M : CodeModel} :
    visibleUpdate none ((r286raceRunEvsB (M := M)).take 13) 0 = some 10 := by
  rw [show (r286raceRunEvsB (M := M)).take 13 = (r286raceRunEvsB (M := M)).take 12 ++ [.touch 0 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 12) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 12 = (r286raceRunEvsB (M := M)).take 11 ++ [.tick 0 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 11) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 11 = (r286raceRunEvsB (M := M)).take 10 ++
      [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] from rfl,
    r286raceVisWrite rfl rfl]
  rfl

/-- At the first load of context `1` in trace B the visible update of word
    `0` is still the store at index `10`: the read, send and stop of context
    `0` after it update word `0` no further. -/
theorem r286raceVuB24 : {M : CodeModel} :
    visibleUpdate none ((r286raceRunEvsB (M := M)).take 24) 0 = some 10 := by
  rw [show (r286raceRunEvsB (M := M)).take 24 = (r286raceRunEvsB (M := M)).take 23 ++ [.touch 1 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 23) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 23 = (r286raceRunEvsB (M := M)).take 22 ++ [.tick 1 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 22) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 22 = (r286raceRunEvsB (M := M)).take 21 ++ [.touch 0 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 21) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 21 = (r286raceRunEvsB (M := M)).take 20 ++ [.tick 0 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 20) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 20 = (r286raceRunEvsB (M := M)).take 19 ++ [.endCtx 0 (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab] from rfl,
    r286raceVisKeep (covInv_takeB 19) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 19 = (r286raceRunEvsB (M := M)).take 18 ++ [.touch 0 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 18) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 18 = (r286raceRunEvsB (M := M)).take 17 ++ [.tick 0 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 17) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 17 = (r286raceRunEvsB (M := M)).take 16 ++
      [.send 0 ⟨0, 1 <<< 64, 1⟩ 0 false none] from rfl,
    r286raceVisKeep (covInv_takeB 16) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 16 = (r286raceRunEvsB (M := M)).take 15 ++ [.touch 0 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 15) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 15 = (r286raceRunEvsB (M := M)).take 14 ++ [.tick 0 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 14) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 14 = (r286raceRunEvsB (M := M)).take 13 ++
      [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] from rfl,
    r286raceVisKeep (covInv_takeB 13) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl, r286raceVuB13]

/-- At the second load of context `1` in trace B the visible update of word
    `0` is still the store at index `10`: the first load of context `1` and
    the ticks and touches after it update word `0` no further. -/
theorem r286raceVuB29 : {M : CodeModel} :
    visibleUpdate none ((r286raceRunEvsB (M := M)).take 29) 0 = some 10 := by
  rw [show (r286raceRunEvsB (M := M)).take 29 = (r286raceRunEvsB (M := M)).take 28 ++ [.touch 1 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 28) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 28 = (r286raceRunEvsB (M := M)).take 27 ++ [.tick 1 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 27) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 27 = (r286raceRunEvsB (M := M)).take 26 ++ [.touch 1 0 0] from rfl,
    r286raceVisKeep (covInv_takeB 26) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 26 = (r286raceRunEvsB (M := M)).take 25 ++ [.tick 1 1 false] from rfl,
    r286raceVisKeep (covInv_takeB 25) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl,
    show (r286raceRunEvsB (M := M)).take 25 = (r286raceRunEvsB (M := M)).take 24 ++
      [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] from rfl,
    r286raceVisKeep (covInv_takeB 24) rfl (by unfold drainedAt; rw [AB.get_snoc_eq]) rfl, r286raceVuB24]

/-- One load of `r286race`: through the empty handle at address `0` it reads
    the word there and names the visible update of its prefix. -/
theorem r286raceReadLoad (s : State) (hs : s.durRegion = none)
    {u : CSys} {M : CodeModel} {c v : Nat} {rf : Option Nat} {evs : List Ev}
    (hcap : ((u.ctl c).atJoin (M.code r286race)).cap 0 = ⟨0, 0, false⟩)
    (haddr : ((u.ctl c).atJoin (M.code r286race)).addr 0 2 = 0)
    (hword : u.ref.word 0 = v)
    (hv : visibleUpdate none evs 0 = rf) :
    AB.readStep s evs (r286raceLoadStep M u c) =
      .access ⟨0, 0, false⟩ ⟨c, .read, 0, .rlx, v, rf, 8, 0, 0⟩ none 1 := by
  simp only [AB.readStep, r286raceLoadStep, AB.toHandle, hs, hv, hcap, haddr, hword,
    Option.bind_none, reduceCtorEq, ↓reduceIte]

/-- Handle register `0` of trace B at its first load is the empty handle. -/
theorem r286raceB1_cap0 {M : CodeModel} :
    (((r286raceB1 (M := M)).ctl 0).atJoin (M.code r286race)).cap 0 = ⟨0, 0, false⟩ := by rfl

/-- The address of the first load of trace B is `0`. -/
theorem r286raceB1_addr0 {M : CodeModel} :
    (((r286raceB1 (M := M)).ctl 0).atJoin (M.code r286race)).addr 0 2 = 0 := by rfl

/-- Handle register `0` of trace B at its second load is the empty handle. -/
theorem r286raceB5_cap0 {M : CodeModel} :
    (((r286raceB5 (M := M)).ctl 0).atJoin (M.code r286race)).cap 0 = ⟨0, 0, false⟩ := by rfl

/-- The address of the second load of trace B is `0`. -/
theorem r286raceB5_addr0 {M : CodeModel} :
    (((r286raceB5 (M := M)).ctl 0).atJoin (M.code r286race)).addr 0 2 = 0 := by rfl

/-- The address of the store of trace B is `0`. -/
theorem r286raceB4_addr0 {M : CodeModel} :
    (((r286raceB4 (M := M)).ctl 0).atJoin (M.code r286race)).addr 0 2 = 0 := by rfl

/-- Register `0` at the store of trace B holds `1`. -/
theorem r286raceB4_reg0 {M : CodeModel} :
    (((r286raceB4 (M := M)).ctl 0).atJoin (M.code r286race)).reg 0 = 1 := by rfl

/-- Handle register `0` of trace B at the first load of context `1` is empty. -/
theorem r286raceB9_cap0 {M : CodeModel} :
    (((r286raceB9 (M := M)).ctl 1).atJoin (M.code r286race)).cap 0 = ⟨0, 0, false⟩ := by rfl

/-- The address of the first load of context `1` in trace B is `0`. -/
theorem r286raceB9_addr0 {M : CodeModel} :
    (((r286raceB9 (M := M)).ctl 1).atJoin (M.code r286race)).addr 0 2 = 0 := by rfl

/-- Handle register `0` of trace B at the second load of context `1` is empty. -/
theorem r286raceB11_cap0 {M : CodeModel} :
    (((r286raceB11 (M := M)).ctl 1).atJoin (M.code r286race)).cap 0 = ⟨0, 0, false⟩ := by rfl

/-- The address of the second load of context `1` in trace B is `0`. -/
theorem r286raceB11_addr0 {M : CodeModel} :
    (((r286raceB11 (M := M)).ctl 1).atJoin (M.code r286race)).addr 0 2 = 0 := by rfl

/-- Word `0` before the first load of trace B is `0`. -/
theorem r286raceB1_word0 {M : CodeModel} :
    (r286raceB1 (M := M)).ref.word 0 = 0 := by rfl

/-- The read of trace B leaves word `0` at `0`. -/
theorem r286raceB2_word0 {M : CodeModel} :
    (r286raceB2 (M := M)).ref.word 0 = 0 := by
  simp only [r286raceB2, r286raceSucc, applyOpt, Step.apply, State.charge,
    r286raceLoadStep, AccessKind.writes, Bool.false_eq_true, ↓reduceIte, r286raceB1_word0]

/-- The branch of trace B leaves word `0` at `0`. -/
theorem r286raceB3_word0 {M : CodeModel} :
    (r286raceB3 (M := M)).ref.word 0 = 0 := by
  simp only [r286raceB3, r286raceSucc, applyOpt, Step.apply, State.charge, r286raceB2_word0]

/-- The spawn of trace B leaves word `0` at `0`. -/
theorem r286raceB4_word0 {M : CodeModel} :
    (r286raceB4 (M := M)).ref.word 0 = 0 := by
  simp only [r286raceB4, r286raceSucc, applyOpt, Step.apply, State.charge,
    r286raceSpawnStep, r286raceB3_word0]

/-- The store of trace B puts `1` at word `0`. -/
theorem r286raceB5_word0 {M : CodeModel} :
    (r286raceB5 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB5, r286raceSucc, applyOpt, Step.apply, State.charge,
    r286raceStoreStep, AccessKind.writes, ↓reduceIte, r286raceB4_addr0, r286raceB4_reg0, upd]

/-- The second read of trace B leaves word `0` at `1`. -/
theorem r286raceB6_word0 {M : CodeModel} :
    (r286raceB6 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB6, r286raceSucc, applyOpt, Step.apply, State.charge,
    r286raceLoadStep, AccessKind.writes, Bool.false_eq_true, ↓reduceIte, r286raceB5_word0]

/-- The send of trace B leaves word `0` at `1`. -/
theorem r286raceB7_word0 {M : CodeModel} :
    (r286raceB7 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB7, r286raceSucc, applyOpt, Step.apply, State.charge,
    r286raceSendStep, r286raceB6_word0]

/-- The stop of context `0` in trace B leaves word `0` at `1`. -/
theorem r286raceB8_word0 {M : CodeModel} :
    (r286raceB8 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB8, r286raceSucc, applyOpt, Step.apply, State.charge, r286raceB7_word0]

/-- The constant of context `1` in trace B leaves word `0` at `1`. -/
theorem r286raceB9_word0 {M : CodeModel} :
    (r286raceB9 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB9, r286raceSucc, applyOpt, Step.apply, State.charge, r286raceB8_word0]

/-- The first read of context `1` in trace B leaves word `0` at `1`. -/
theorem r286raceB10_word0 {M : CodeModel} :
    (r286raceB10 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB10, r286raceSucc, applyOpt, Step.apply, State.charge,
    r286raceLoadStep, AccessKind.writes, Bool.false_eq_true, ↓reduceIte, r286raceB9_word0]

/-- The taken branch of trace B leaves word `0` at `1`. -/
theorem r286raceB11_word0 {M : CodeModel} :
    (r286raceB11 (M := M)).ref.word 0 = 1 := by
  simp only [r286raceB11, r286raceSucc, applyOpt, Step.apply, State.charge, r286raceB10_word0]

/-- The first load of trace B reads word `0` from no visible update. -/
theorem readStep_loadB1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0])
      (r286raceLoadStep M (r286raceB1 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1 := by
  show AB.readStep s ((r286raceRunEvsB (M := M)).take 2) (r286raceLoadStep M (r286raceB1 (M := M)) 0) = _
  exact r286raceReadLoad s hs r286raceB1_cap0 r286raceB1_addr0 r286raceB1_word0 r286raceVuB2

/-- The second load of context `0` in trace B reads `1` from the store at index `10`. -/
theorem readStep_loadB5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0])
      (r286raceLoadStep M (r286raceB5 (M := M)) 0) =
      .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1 := by
  show AB.readStep s ((r286raceRunEvsB (M := M)).take 13) (r286raceLoadStep M (r286raceB5 (M := M)) 0) = _
  exact r286raceReadLoad s hs r286raceB5_cap0 r286raceB5_addr0 r286raceB5_word0 r286raceVuB13

/-- The load of context `1` in trace B reads `1` from the store at index `10`. -/
theorem readStep_loadB9 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.send 0 ⟨0, 1 <<< 64, 1⟩ 0 false none] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.endCtx 0 (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab] ++ [.tick 0 1 false] ++
        [.touch 0 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0])
      (r286raceLoadStep M (r286raceB9 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1 := by
  show AB.readStep s ((r286raceRunEvsB (M := M)).take 24) (r286raceLoadStep M (r286raceB9 (M := M)) 1) = _
  exact r286raceReadLoad s hs r286raceB9_cap0 r286raceB9_addr0 r286raceB9_word0 r286raceVuB24

/-- The second load of context `1` in trace B reads `1` from the store at index `10`. -/
theorem readStep_loadB11 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (s : State) (hs : s.durRegion = none) :
    AB.readStep s ([] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.spawn 0 1 0] ++ [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 1 <<< 64⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.send 0 ⟨0, 1 <<< 64, 1⟩ 0 false none] ++
        [.tick 0 1 false] ++ [.touch 0 0 0] ++ [.endCtx 0 (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab] ++ [.tick 0 1 false] ++
        [.touch 0 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0] ++
        [.access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1] ++
        [.tick 1 1 false] ++ [.touch 1 0 0] ++ [.tick 1 1 false] ++ [.touch 1 0 0])
      (r286raceLoadStep M (r286raceB11 (M := M)) 1) =
      .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1 := by
  show AB.readStep s ((r286raceRunEvsB (M := M)).take 29) (r286raceLoadStep M (r286raceB11 (M := M)) 1) = _
  exact r286raceReadLoad s hs r286raceB11_cap0 r286raceB11_addr0 r286raceB11_word0 r286raceVuB29

/-- Trace A as an execution. -/
noncomputable def r286raceRunXA {M : CodeModel} : Execution :=
  Execution.ofList r286raceRunEvsA (M.initDom r286race) (durableOfText r286race)

/-- Trace B as an execution. -/
noncomputable def r286raceRunXB {M : CodeModel} : Execution :=
  Execution.ofList (r286raceRunEvsB (M := M)) (M.initDom r286race) (durableOfText r286race)

end Gabbro.Core.Goal.M1.RefNamed
