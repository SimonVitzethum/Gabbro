module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Base

/-
  The legs of the code of an image on S that compare runs or follow runs without end. A leg that fails for the image of
  a text on hardware that has its rows shows that the text is refused (`WRefuted.of_not`). A small text without a store
  is enough for most of them (`Still`): its memory stays zero in every run in which no fault and no party outside
  writes something else (`zeroed_run`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Leg `j` of the list of an image on S fails for a text the checker refuses. -/
def WRefuted (j : Nat) : Prop := ∃ p os hw, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.hwOkS p hw ∧
  S.OsOk (stage.scontract p) os ∧ ¬ (sImageList (stage.simage p) os hw).getD j True

theorem whole_list {img : S.SImage} {c : S.OsContract} {os : S.Os} {hw : S.SHw} {hwOk : S.SHw → Prop}
    (K : S.ImageKept img c hwOk hw) (hh : hwOk hw) (ho : S.OsOk c os) (j : Nat) (hf : j < 3 → hw.faults = false) :
        (sImageList img os hw).getD j True := by
  obtain ⟨-, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := K.2 os ho
  match j with
  | 0 => exact fun ℓ => (h1 (hf (by omega)) ℓ).1
  | 1 => exact fun ℓ => (h1 (hf (by omega)) ℓ).2.1
  | 2 => exact fun ℓ => (h1 (hf (by omega)) ℓ).2.2
  | 3 => exact h3
  | 4 => exact h4 os hw ho hh
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13
  | _ + 14 => trivial

/-- A leg that fails for the image shows that its text is refused. -/
theorem WRefuted.of_not {p : String} (hw : S.SHw) {j : Nat} (h1 : WellFormedText p) (h2 : stage.hwOkS p hw)
    (hf : j < 3 → hw.faults = false) (hn : ¬ (sImageList (stage.simage p) (textHost p) hw).getD j True) :
    WRefuted j := by
  refine ⟨p, textHost p, hw, fun ha => hn ?_, h1, h2, host_ok stage p, hn⟩
  have M := goal_machineS stage (fun _ => rfl) stage_srules stage_ownMemory stage_lockMemory
    (goal_system stage (fun _ => rfl) stage_srules stage_ownMemory)
  exact whole_list ((M.1 p ha).2 hw h2) h2 (host_ok stage p) j hf

/-- The instruction changes memory, or will. -/
def storing : S.SInstr → Bool
  | .store .. | .locked .. => true
  | _ => false

/-- Memory is zero, and no store waits. -/
structure Zeroed (s : S.SState) : Prop where
  mem : ∀ x, s.mem x = 0
  buf : ∀ j t, s.threads j = some t → t.buf = []

/-- What the step writes into memory by itself is zero. -/
def zeroEv : S.SEv → Prop
  | .fault _ v | .outside _ _ v | .undWrite _ _ v => v = 0
  | .restore => False
  | _ => True

section zeroed

variable {code : Nat → Option S.SInstr} {c : S.OsContract} {hw : S.SHw} {s s' : S.SState} {e : S.SEv}

theorem Zeroed.byte (B : Zeroed s) {a v : Nat} (hv : v = 0) (x : Nat) : S.setByte s.mem a v x = 0 := by
  unfold S.setByte
  split
  · rw [hv]
  · exact B.mem x

theorem Zeroed.one (B : Zeroed s) {k : Nat} {t' : S.Thread} (hb : t'.buf = []) (j : Nat) (t : S.Thread)
    (h : (if j = k then some t' else s.threads j) = some t) : t.buf = [] := by
  split at h
  · cases h
    exact hb
  · exact B.buf j t h

theorem Zeroed.trapped (B : Zeroed s) {k : Nat} (j : Nat) (t : S.Thread)
    (h : ((s.threads j).map fun u => { u with
      done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := S.cmpFlags 0 0 }) = some t) :
    t.buf = [] := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  show (if j = k then [] else u.buf) = []
  split
  · rfl
  · exact B.buf j u hu

theorem Zeroed.drained (B : Zeroed s) {k : Nat} {t : S.Thread} (h : s.threads k = some t) (x : Nat) :
    (S.drainAll k t.buf s.mem s.stale).1 x = 0 := by
  rw [B.buf k t h]
  exact B.mem x

theorem Zeroed.exec (B : Zeroed s) {k : Nat} {t t' : S.Thread} {i : S.SInstr} {m : S.Bytes} (h : s.threads k = some t)
    (hi : storing i = false) (hx : S.Exec hw s.starts s.mem t i t' m) : t'.buf = [] ∧ m = s.mem := by
  have hb := B.buf k t h
  cases hx <;> first | exact ⟨hb, rfl⟩ | cases hi

theorem Zeroed.called (B : Zeroed s) {k r : Nat} {t : S.Thread} (h : s.threads k = some t) :
    Zeroed (S.callState (hostFor c) hw s k t r []) := by
  have hb := B.buf k t h
  have hd : ∀ b : Bool, (if b = true then (let d1 := S.drainAll k t.buf s.mem s.stale
      S.drainAll k [] d1.1 d1.2) else (s.mem, s.stale)) = (s.mem, s.stale) := fun b => by
    rw [hb]
    cases b <;> rfl
  constructor
  · intro x
    unfold S.callState
    dsimp only
    rw [hd]
    cases (hostFor c).maps (t.reg .rax) t.args r with
    | none => exact B.mem x
    | some q =>
      dsimp only
      split
      · rfl
      · exact B.mem x
  · intro j u hu
    unfold S.callState at hu
    dsimp only at hu
    split at hu
    · cases hu
      show (if _ then [] else t.buf ++ S.wordPendings []) = []
      rw [hb]
      split <;> rfl
    · split at hu
      · split at hu
        · cases hu
          rfl
        · exact B.buf j u hu
      · exact B.buf j u hu

/-- Where the code stores nothing and the host keeps nothing over a crash, memory stays zero. -/
theorem zeroed_step (B : Zeroed s) (hc : ∀ a i, code a = some i → storing i = false) (hp : ∀ x, c.persistent x = false)
    (h : S.SStep code (hostFor c) hw s e s') (he : zeroEv e) : Zeroed s' := by
  have kept : ∀ d : S.Bytes, ∀ x, (if (hostFor c).persistent x = true then d x else 0) = 0 := fun d x => by
    rw [show (hostFor c).persistent x = false from hp x, if_neg Bool.false_ne_true]
  have new : ∀ (u : S.Thread), u.buf = [] → ∀ j t, (if j = 0 then some u else none) = some t → t.buf = [] :=
    fun u hu j t h => by
      split at h
      · cases h
        exact hu
      · cases h
  cases h with
  | exec h1 _ _ h2 _ h3 =>
    obtain ⟨hb, rfl⟩ := B.exec h1 (hc _ _ h2) h3
    exact ⟨B.mem, B.one hb⟩
  | drain h1 h2 => rw [B.buf _ _ h1] at h2; cases h2
  | call h1 _ _ _ _ _ _ _ _ h2 =>
    obtain rfl := h2.1
    exact B.called h1
  | crash | crashWarm => exact ⟨kept _, new _ rfl⟩
  | fault | outside | undWrite => exact ⟨B.byte he, B.buf⟩
  | flush h1 | glitch _ _ h1 | undSet _ _ h1 | undRip _ h1 | undFlagsSet _ _ h1 | glitchPc _ _ _ h1 | wait h1 | intr h1
    | miss h1 =>
    have hb := B.buf _ _ h1
    exact ⟨B.mem, B.one hb⟩
  | trap h1 | splitTrap h1 | udTrap h1 | memTrap h1 => exact ⟨B.drained h1, B.trapped⟩
  | stopNow h1 _ _ _ h2 => exact ⟨B.mem, B.one h2⟩
  | resetDev => exact ⟨B.mem, B.one rfl⟩
  | restore => cases he
  | _ => exact ⟨B.mem, B.buf⟩

theorem zeroed_run {img : S.SImage} {tr : S.STrace} (hc : ∀ a i, img.code a = some i → storing i = false)
    (hp : ∀ x, c.persistent x = false) (h : S.SRun img (hostFor c) hw s tr s') (B : Zeroed s)
    (he : ∀ q ∈ tr, zeroEv q.2) : ∀ q ∈ tr, Zeroed q.1 := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons h _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact B
    · exact ih (zeroed_step B hc hp h (he _ (.head _))) (fun q hq => he q (.tail _ hq)) q hq

end zeroed

end Gabbro.Core.Lang.M0a
