module

public import Core.Lang.M0a.Proofs.NonVacuous.Hard.Base
public import Core.Lang.M0a.Proofs.Image.Program
public import Core.Lang.M0a.Proofs.Decls.Accepted
public import Core.Trusted.Proofs.Platform.S.Contract
import Core.Trusted.Proofs.Platform.S.Whole.Buffered

/-
  Runs of machine S on hardware or a host without a row: each shows the event the row excludes. The first ones hold for
  the image of every text, since the event is no step of a thread; those that need an access or a call take the image of
  a program whose addresses are known.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {tr : S.STrace} {e : S.SEv} {s : S.SState}

/-- The event is no access of a party outside the image. -/
def innerEv : S.SEv → Bool
  | .outside .. | .outsideRead .. => false
  | _ => true

/-- A run in which no party outside accesses memory. -/
theorem runs_inner (h : S.SRun img os hw (S.SState.start os) tr s) (hi : (tr.all fun q => innerEv q.2) = true) :
    S.Runs img os hw tr := by
  have hn : ∀ {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → innerEv e = true := fun hj =>
    List.all_eq_true.mp hi _ (List.mem_of_getElem? hj)
  exact ⟨⟨_, h⟩, fun _ _ _ _ _ hj => Bool.noConfusion (hn hj), fun _ _ _ _ hj => Bool.noConfusion (hn hj)⟩

/-- A run of one step. -/
theorem runs_one (h : S.SStep img.code os hw (S.SState.start os) e s) (hi : innerEv e = true) :
    S.Runs img os hw [(S.SState.start os, e)] :=
  runs_inner (.cons h (.nil _)) (by rw [List.all_cons, hi]; rfl)

theorem hardS_24 : ∃ p os hw tr, ¬ stage.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧
    hw.noUndeclaredAccess = false ∧ S.Runs (stage.simage p) os hw tr ∧ ¬ S.MemSafe tr (stage.simage p) := by
  have P : Unrowed [.budget 0 0] storeText := unrowed_of rfl
  exact ⟨_, S.genericOs, { S.shwZero with noUndeclaredAccess := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    runs_one (.undRead (party := 0) (a := 0) rfl) rfl, fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.1 0 _ _ _ rfl⟩

theorem hardS_25 : ∃ p os hw tr, ¬ stage.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧
    hw.residentPrivate = false ∧ S.Runs (stage.simage p) os hw tr ∧ ¬ S.MemSafe tr (stage.simage p) := by
  have P : Unrowed [.budget 0 0] storeText := unrowed_of rfl
  exact ⟨_, S.genericOs, { S.shwZero with residentPrivate := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    runs_one (.copyOut (a := 0) rfl rfl) rfl, fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 _ _ _ rfl⟩

theorem hardS_26 : ∃ p os hw tr, ¬ stage.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧
    hw.noPhysicalObservation = false ∧ S.Runs (stage.simage p) os hw tr ∧ ¬ S.MemSafe tr (stage.simage p) := by
  have P : Unrowed [.budget 0 0] storeText := unrowed_of rfl
  exact ⟨_, S.genericOs, { S.shwZero with noPhysicalObservation := false }, _, P.no, P.well, P.hasNot rfl, rfl,
    runs_one (.physObs (a := 0) rfl rfl) rfl, fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 _ _ _ rfl⟩

/-- What a physical observer reads of the control flow without row 26 is an observation. -/
theorem hardS_flow : ∃ p os hw tr k rip nxt t, ¬ stage.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧
    hw.noPhysicalObservation = false ∧ S.Runs (stage.simage p) os hw tr ∧
    S.SObs.physCF k rip nxt t ∈ S.observe (stage.simage p) hw 0 tr := by
  have P : Unrowed [.budget 0 0] storeText := unrowed_of rfl
  refine ⟨_, S.genericOs, { S.shwZero with noPhysicalObservation := false }, _, 0, _, 0, _, P.no, P.well, P.hasNot rfl,
    rfl, runs_one (.physObsCF (k := 0) (nxt := 0) rfl rfl rfl) rfl, List.mem_filter.mpr ⟨List.mem_flatMap.mpr
      ⟨0, .head _, List.mem_append_left _ (List.mem_append_right _ (.head _))⟩, ?_⟩⟩
  rw [Bool.and_false]
  rfl

/-- A run in which the host forks the state. -/
theorem forked (p : String) : S.Runs (stage.simage p) S.genericOs { S.shwZero with noRestore := false }
      [(S.SState.start S.genericOs, .fork)] ∧
    ¬ S.CryptoHygiene [(S.SState.start S.genericOs, .fork)] (stage.simage p) :=
  ⟨runs_one (.fork rfl) rfl, fun h => h.2.2.2.2.2.2.2.2.2.2.2.2 0 _ rfl⟩

theorem hardS_27 : ∃ p os hw tr, ¬ stage.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ hw.noRestore = false ∧
    S.Runs (stage.simage p) os hw tr ∧ ¬ S.CryptoHygiene tr (stage.simage p) := by
  have P : Unrowed [.budget 0 0] storeText := unrowed_of rfl
  exact ⟨_, _, _, _, P.no, P.well, P.hasNot rfl, rfl, forked _⟩

theorem hardS_fork : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState),
    hw.noRestore = false ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.fork) ∧
      ¬ S.CryptoHygiene tr (stage.simage p) :=
  ⟨"", _, _, _, 0, _, rfl, (forked _).1, rfl, (forked _).2⟩

theorem hardS_28 : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (v : Nat),
    hw.monotonicClock = false ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.clockJump v) :=
  ⟨"", S.genericOs, S.shwZero, _, 0, _, 0, rfl, runs_one (.clockJump rfl) rfl, rfl⟩

/-- A run in which the firmware changes a field of the hardware. -/
theorem flipped (p : String) (os : S.Os) :
    S.Runs (stage.simage p) os S.shwZero [(S.SState.start os, .hwFlip 0 0)] ∧
      ¬ S.MemSafe [(S.SState.start os, .hwFlip 0 0)] (stage.simage p) :=
  ⟨runs_one (.hwFlip (.inl rfl)) rfl,
    fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 _ _ _ rfl⟩

theorem hardS_flip : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k v : Nat),
    hw.stableHw = false ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.hwFlip k v) ∧
      ¬ S.MemSafe tr (stage.simage p) :=
  ⟨"", S.genericOs, S.shwZero, _, 0, _, 0, 0, rfl, (flipped _ _).1, rfl, (flipped _ _).2⟩

theorem hardS_31 : ∃ p os hw tr, os.zeroesMaps = false ∧ S.Runs (stage.simage p) os hw tr ∧
    ¬ S.MemSafe tr (stage.simage p) :=
  ⟨"", { S.genericOs with zeroesMaps := false }, S.shwZero, _, rfl, flipped _ _⟩

theorem hardS_warm : ∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState),
    hw.noPartialReset = false ∧ (hw.crashes = true ∨ hw.stableHw = false) ∧ S.Runs (stage.simage p) os hw tr ∧
      tr[i]? = some (st, S.SEv.crashWarm) ∧ ¬ S.Portable (stage.simage p) os hw := by
  have hr : S.Runs (stage.simage "") S.genericOs S.shwZero [(S.SState.start S.genericOs, .crashWarm)] :=
    runs_one (.crashWarm ⟨.inr rfl, rfl⟩) rfl
  refine ⟨"", S.genericOs, S.shwZero, _, 0, _, rfl, .inr rfl, hr, rfl, fun h => ?_⟩
  obtain ⟨tr', ⟨⟨_, h1⟩, -⟩, h2, -⟩ := h { S.shwZero with noPartialReset := true } _ rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨hr, fun _ _ _ => Nat.zero_le _⟩
  have h3 : S.SEv.crashWarm ∈ S.envSeq tr' := h2 ▸ List.mem_singleton.mpr rfl
  obtain ⟨⟨u, e⟩, h4, h5⟩ := List.mem_filterMap.mp h3
  have h6 : e = .crashWarm := by
    cases e <;> first | exact Option.some.inj h5 | cases h5
  subst h6
  obtain ⟨i, h7⟩ := List.getElem?_of_mem h4
  obtain ⟨_, h8, -⟩ := h1.at_ h7
  cases h8 with
  | crashWarm h => cases h.2

end Gabbro.Core.Lang.M0a
