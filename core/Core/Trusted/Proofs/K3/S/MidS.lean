module

public import Core.Trusted.Proofs.Platform.S.Satisfiable
public import Core.Trusted.Platform.S.IdealS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.S
open Gabbro.Core.IdealRun

/-!
  Satisfiability of the middle-step forms on S (`midSCan`): the drain of a buffered store and
  samples of the last quotient and remainder standing inside a unit path behind a silent `cmp`
  of thread `0`, on the witnessed image read at a constant `cmp` code.
-/

/-- The image whose every instruction is the silent `cmp rax rax`. -/
def cmpImg : SImage := { witImg with code := fun _ => some (.cmp .rax .rax) }

/-- The hardware with sampling on, so a quotient or remainder sample stands. -/
def sampHw : SHw := { shwZero with sampling := true }

/-- Thread `0` of the buffered start state: the started thread with one buffered store. -/
def bufThread : Thread :=
  { Thread.start genericOs.startRegs genericOs.startFlags with buf := [⟨0, [1]⟩] }

/-- The start state with thread `0` carrying one buffered store of one byte at address `0`. -/
def bufState : SState :=
  { SState.start genericOs with
    threads := fun j => if j = 0 then some bufThread else none }

/-- Thread `0` after its `cmp`: advanced, flags from the comparison, buffer kept. -/
def cmpThread : Thread :=
  { bufThread.next with
    flags := cmpFlags (word (genericOs.startRegs .rax)) (word (genericOs.startRegs .rax)) }

/-- The successor of the buffered start state under the silent `cmp` of thread `0`. -/
def cmpSucc : SState :=
  ⟨fun j => if j = 0 then some cmpThread else bufState.threads j, fun _ => 0, fun _ => 0,
    [], 0, (0, 0), [], [], []⟩

/-- The predicate of the steps of a unit of `k` in machine S. -/
def unitPredS (img : SImage) (os : Os) (hw : SHw) (k : Nat) :
    SState → Option (SEv × List (Nat × Nat × Nat)) → Prop :=
  fun s l => (implS img os hw).actor s l = some k ∧ (implS img os hw).error l = false ∨
    (implS img os hw).actor s l = none ∧ ((implS img os hw).error l = true ∨
      (implS img os hw).probe l = some k ∨ (implS img os hw).peek l = true ∨
      (implS img os hw).midCan s l k = true)

/-- The silent `cmp` of thread `0` runs from the buffered start state to its successor. -/
theorem bufState_exec_cmp :
    SStep cmpImg.code genericOs sampHw bufState (.exec 0 0) cmpSucc :=
  @SStep.exec cmpImg.code genericOs sampHw bufState 0 bufThread cmpThread (.cmp .rax .rax)
    (fun _ => 0) rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
    (fun n h => by change (none : Option Nat) = some n at h; cases h)
    (by intro h; cases h)
    (by intro o r h; rcases h with h | h <;> cases h)

/-- Thread `0` has an open unit in the buffered start state: its `cmp` there is silent. -/
theorem openUnitS_bufState :
    openUnitS cmpImg genericOs sampHw bufState 0 :=
  ⟨0, cmpSucc, bufState_exec_cmp, rfl⟩

/-- Thread `0` still has an open unit in the successor state: the next `cmp` is silent. -/
theorem openUnitS_cmpSucc :
    openUnitS cmpImg genericOs sampHw cmpSucc 0 :=
  ⟨1, _, @SStep.exec cmpImg.code genericOs sampHw cmpSucc 0 cmpThread _ (.cmp .rax .rax)
    _ rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
    (fun n h => by change (none : Option Nat) = some n at h; cases h)
    (by intro h; cases h)
    (by intro o r h; rcases h with h | h <;> cases h), rfl⟩

/-- Satisfiable: a unit path on S whose silent `cmp` of thread `0` is followed by the drain of
    its buffered store standing inside the path (shown, counting not). -/
theorem implS_mid_drain_erfuellbar :
    ∃ (img : SImage) (os : Os) (hw : SHw) (s t : SState),
      UnitPath (implS img os hw) 0 (unitPredS img os hw 0) s
        [some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0)),
         some (.drain 0 ⟨0, [1]⟩,
           touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))] t 0 := by
  have hstepDrain : ∃ w, SStep cmpImg.code genericOs sampHw cmpSucc
      (.drain 0 ⟨0, [1]⟩) w := ⟨_, SStep.drain rfl rfl⟩
  obtain ⟨w, hstepDrain⟩ := hstepDrain
  refine ⟨cmpImg, genericOs, sampHw, bufState, w, ?_⟩
  have hstepExecImpl : (implS cmpImg genericOs sampHw).step bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) cmpSucc :=
    ⟨.exec 0 0, rfl, bufState_exec_cmp⟩
  have hpExec : unitPredS cmpImg genericOs sampHw 0 bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) :=
    Or.inl ⟨rfl, rfl⟩
  have hstepDrainImpl : (implS cmpImg genericOs sampHw).step cmpSucc
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))) w :=
    ⟨.drain 0 ⟨0, [1]⟩, rfl, hstepDrain⟩
  have hmid : (implS cmpImg genericOs sampHw).midCan cmpSucc
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩)))
      0 = true := by
    classical
    exact decide_eq_true ⟨rfl, openUnitS_cmpSucc⟩
  have hpDrain : unitPredS cmpImg genericOs sampHw 0 cmpSucc
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))) :=
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩
  have hcontribDrain : (if (implS cmpImg genericOs sampHw).visible
      (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))) &&
      !(implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩)))
        0 then 1 else 0) = 0 := by
    rw [hmid]
    rfl
  have hcontribExec : (if (implS cmpImg genericOs sampHw).visible
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) &&
      !(implS cmpImg genericOs sampHw).midCan bufState
        (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) 0
      then 1 else 0) = 0 := rfl
  have hupDrain : UnitPath (implS cmpImg genericOs sampHw) 0
      (unitPredS cmpImg genericOs sampHw 0) cmpSucc
      [some (.drain 0 ⟨0, [1]⟩, touchedWords cmpImg genericOs cmpSucc (.drain 0 ⟨0, [1]⟩))]
      w 0 := by
    have hnil : UnitPath (implS cmpImg genericOs sampHw) 0
        (unitPredS cmpImg genericOs sampHw 0) w [] w 0 :=
      UnitPath.nil (M := implS cmpImg genericOs sampHw) (c := 0)
        (P := unitPredS cmpImg genericOs sampHw 0) w
    have h := UnitPath.cons hstepDrainImpl hpDrain hnil
    rw [hcontribDrain] at h
    exact h
  exact hcontribExec ▸ UnitPath.cons hstepExecImpl hpExec hupDrain

/-- Satisfiable: a unit path on S whose silent `cmp` of thread `0` is followed by a sample of
    the last quotient standing inside the path (shown, counting not). -/
theorem implS_mid_quot_erfuellbar :
    ∃ (img : SImage) (os : Os) (hw : SHw) (s t : SState),
      UnitPath (implS img os hw) 0 (unitPredS img os hw 0) s
        [some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0)),
         some (.sampled Src.quot 0,
           touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))] t 0 := by
  have hstepQuot : SStep cmpImg.code genericOs sampHw cmpSucc (.sampled Src.quot 0) cmpSucc := by
    refine @SStep.sampled cmpImg.code genericOs sampHw cmpSucc Src.quot 0 (Or.inl rfl) ?_
      (by omega) rfl
    constructor
    · intro j r h
      cases h
    · intro j h
      cases h
  refine ⟨cmpImg, genericOs, sampHw, bufState, cmpSucc, ?_⟩
  have hstepExecImpl : (implS cmpImg genericOs sampHw).step bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) cmpSucc :=
    ⟨.exec 0 0, rfl, bufState_exec_cmp⟩
  have hpExec : unitPredS cmpImg genericOs sampHw 0 bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) :=
    Or.inl ⟨rfl, rfl⟩
  have hstepQuotImpl : (implS cmpImg genericOs sampHw).step cmpSucc
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0)))
      cmpSucc :=
    ⟨.sampled Src.quot 0, rfl, hstepQuot⟩
  have hmid : (implS cmpImg genericOs sampHw).midCan cmpSucc
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0)))
      0 = true := by
    classical
    exact decide_eq_true openUnitS_cmpSucc
  have hpQuot : unitPredS cmpImg genericOs sampHw 0 cmpSucc
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))) :=
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩
  have hcontribQuot : (if (implS cmpImg genericOs sampHw).visible
      (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))) &&
      !(implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0)))
        0 then 1 else 0) = 0 := by
    rw [hmid]
    rfl
  have hcontribExec : (if (implS cmpImg genericOs sampHw).visible
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) &&
      !(implS cmpImg genericOs sampHw).midCan bufState
        (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) 0
      then 1 else 0) = 0 := rfl
  have hupQuot : UnitPath (implS cmpImg genericOs sampHw) 0
      (unitPredS cmpImg genericOs sampHw 0) cmpSucc
      [some (.sampled Src.quot 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.quot 0))]
      cmpSucc 0 := by
    have hnil : UnitPath (implS cmpImg genericOs sampHw) 0
        (unitPredS cmpImg genericOs sampHw 0) cmpSucc [] cmpSucc 0 :=
      UnitPath.nil (M := implS cmpImg genericOs sampHw) (c := 0)
        (P := unitPredS cmpImg genericOs sampHw 0) cmpSucc
    have h := UnitPath.cons hstepQuotImpl hpQuot hnil
    rw [hcontribQuot] at h
    exact h
  exact hcontribExec ▸ UnitPath.cons hstepExecImpl hpExec hupQuot

/-- Satisfiable: a unit path on S whose silent `cmp` of thread `0` is followed by a sample of
    the last remainder standing inside the path (shown, counting not). -/
theorem implS_mid_rem_erfuellbar :
    ∃ (img : SImage) (os : Os) (hw : SHw) (s t : SState),
      UnitPath (implS img os hw) 0 (unitPredS img os hw 0) s
        [some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0)),
         some (.sampled Src.rem 0,
           touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))] t 0 := by
  have hstepRem : SStep cmpImg.code genericOs sampHw cmpSucc (.sampled Src.rem 0) cmpSucc := by
    refine @SStep.sampled cmpImg.code genericOs sampHw cmpSucc Src.rem 0 (Or.inl rfl) ?_
      (by omega) rfl
    constructor
    · intro j r h
      cases h
    · intro j h
      cases h
  refine ⟨cmpImg, genericOs, sampHw, bufState, cmpSucc, ?_⟩
  have hstepExecImpl : (implS cmpImg genericOs sampHw).step bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) cmpSucc :=
    ⟨.exec 0 0, rfl, bufState_exec_cmp⟩
  have hpExec : unitPredS cmpImg genericOs sampHw 0 bufState
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) :=
    Or.inl ⟨rfl, rfl⟩
  have hstepRemImpl : (implS cmpImg genericOs sampHw).step cmpSucc
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0)))
      cmpSucc :=
    ⟨.sampled Src.rem 0, rfl, hstepRem⟩
  have hmid : (implS cmpImg genericOs sampHw).midCan cmpSucc
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0)))
      0 = true := by
    classical
    exact decide_eq_true openUnitS_cmpSucc
  have hpRem : unitPredS cmpImg genericOs sampHw 0 cmpSucc
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))) :=
    Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr hmid))⟩
  have hcontribRem : (if (implS cmpImg genericOs sampHw).visible
      (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))) &&
      !(implS cmpImg genericOs sampHw).midCan cmpSucc
        (some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0)))
        0 then 1 else 0) = 0 := by
    rw [hmid]
    rfl
  have hcontribExec : (if (implS cmpImg genericOs sampHw).visible
      (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) &&
      !(implS cmpImg genericOs sampHw).midCan bufState
        (some (.exec 0 0, touchedWords cmpImg genericOs bufState (.exec 0 0))) 0
      then 1 else 0) = 0 := rfl
  have hupRem : UnitPath (implS cmpImg genericOs sampHw) 0
      (unitPredS cmpImg genericOs sampHw 0) cmpSucc
      [some (.sampled Src.rem 0, touchedWords cmpImg genericOs cmpSucc (.sampled Src.rem 0))]
      cmpSucc 0 := by
    have hnil : UnitPath (implS cmpImg genericOs sampHw) 0
        (unitPredS cmpImg genericOs sampHw 0) cmpSucc [] cmpSucc 0 :=
      UnitPath.nil (M := implS cmpImg genericOs sampHw) (c := 0)
        (P := unitPredS cmpImg genericOs sampHw 0) cmpSucc
    have h := UnitPath.cons hstepRemImpl hpRem hnil
    rw [hcontribRem] at h
    exact h
  exact hcontribExec ▸ UnitPath.cons hstepExecImpl hpExec hupRem

/-- A path followed by a path is a path. -/
theorem Path.append_true {M : IdealRun.Impl} {s u t : M.State}
    {ls₁ ls₂ : List (Option M.Label)} (h1 : IdealRun.Path M (fun _ _ => True) s ls₁ u)
    (h2 : IdealRun.Path M (fun _ _ => True) u ls₂ t) :
    IdealRun.Path M (fun _ _ => True) s (ls₁ ++ ls₂) t := by
  revert h2
  induction h1 with
  | nil s => intro h2; exact h2
  | cons hs _ _ ih =>
      intro h2
      exact IdealRun.Path.cons hs True.intro (ih h2)

/-- A unit path is a path. -/
theorem UnitPath.path_true {M : IdealRun.Impl} {c : Nat}
    {P : M.State → Option M.Label → Prop} {s t : M.State} {ls : List (Option M.Label)}
    {n : Nat} (h : IdealRun.UnitPath M c P s ls t n) :
    IdealRun.Path M (fun _ _ => True) s ls t := by
  induction h with
  | nil s => exact IdealRun.Path.nil s
  | cons hs _ _ ih => exact IdealRun.Path.cons hs True.intro ih

/-- Every ideal run is a path showing exactly its observations. -/
theorem irun_path {M : IdealRun.Impl} {E : Nat → Prop} {susp : List Nat}
    {s t : M.State} {obs : List (Option M.Label)} (h : IdealRun.IRun M E susp s obs t) :
    ∃ ls, IdealRun.Path M (fun _ _ => True) s ls t ∧ obs = ls.filter M.shown := by
  induction h with
  | nil s _ => exact ⟨[], IdealRun.Path.nil s, rfl⟩
  | cons hstep _ _ ih =>
      obtain ⟨ls₂, hpath₂, hobs₂⟩ := ih
      cases hstep with
      | unit hunit =>
          obtain ⟨n, hup, -⟩ := hunit.2.1
          refine ⟨_ ++ ls₂, Path.append_true (UnitPath.path_true hup) hpath₂, ?_⟩
          rw [hobs₂, List.filter_append]
      | env hstep' _ =>
          refine ⟨_ :: ls₂, IdealRun.Path.cons hstep' True.intro hpath₂, ?_⟩
          rw [hobs₂]
          exact (List.filter_append _ _).symm
  | part hex _ _ _ ih =>
      obtain ⟨ls₂, hpath₂, hobs₂⟩ := ih
      obtain ⟨n, hup, -⟩ := hex
      refine ⟨_ ++ ls₂, Path.append_true (UnitPath.path_true hup) hpath₂, ?_⟩
      rw [hobs₂, List.filter_append]
  | split hup1 _ _ hmid _ hup2 _ _ _ _ htail ih1 ih2 =>
      obtain ⟨ms, hpathm, hobsm⟩ := ih1
      obtain ⟨ts, hpatht, hobst⟩ := ih2
      refine ⟨_, Path.append_true (Path.append_true (Path.append_true
        (UnitPath.path_true hup1) hpathm) (UnitPath.path_true hup2)) hpatht, ?_⟩
      rw [hobsm, hobst, List.filter_append, List.filter_append, List.filter_append]
      simp only [List.append_assoc]

/-- Hoisting preserves the length of the shown list. -/
theorem hoist_length {M : IdealRun.Impl} {a b : List (Option M.Label)}
    (h : IdealRun.Hoist M a b) : a.length = b.length := by
  induction h with
  | refl l => rfl
  | swap _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_cons]
  | late _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_cons]
  | probe _ _ _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_cons]
  | probe' _ _ _ _ _ _ _ _ =>
      simp only [List.length_append, List.length_cons]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- A list filtered to its own length is itself. -/
theorem filter_eq_self_of_length {α : Type} {p : α → Bool} {l : List α}
    (h : (l.filter p).length = l.length) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases hp : p a with
      | false =>
          exfalso
          have hlen : (l.filter p).length ≤ l.length := List.length_filter_le _ _
          have hneg : ¬ p a := by
            rw [hp]
            decide
          rw [List.filter_cons_of_neg hneg] at h
          simp only [List.length_cons] at h
          omega
      | true =>
          have h' : (l.filter p).length = l.length := by
            have hh := h
            rw [List.filter_cons_of_pos hp] at hh
            simp only [List.length_cons] at hh
            omega
          rw [List.filter_cons_of_pos hp, ih h']

/-- Filtering commutes with swapping adjacent entries unless both pass the filter and differ. -/
theorem filter_cons_swap {α : Type} {p : α → Bool} {a b : List α} {e x : α}
    (h : p e = true → p x = true → e = x) :
    (a ++ e :: x :: b).filter p = (a ++ x :: e :: b).filter p := by
  rw [List.filter_append, List.filter_append]
  cases hpe : p e with
  | false =>
      have hn1 : ¬ p e := by
        rw [hpe]
        decide
      cases hpx : p x with
      | false =>
          have hn2 : ¬ p x := by
            rw [hpx]
            decide
          rw [List.filter_cons_of_neg hn1, List.filter_cons_of_neg hn2, List.filter_cons_of_neg hn2,
            List.filter_cons_of_neg hn1]
      | true => rw [List.filter_cons_of_neg hn1, List.filter_cons_of_pos hpx,
          List.filter_cons_of_pos hpx, List.filter_cons_of_neg hn1]
  | true =>
      cases hpx : p x with
      | false =>
          have hn2 : ¬ p x := by
            rw [hpx]
            decide
          have hp1 : p e := hpe
          rw [List.filter_cons_of_pos hp1, List.filter_cons_of_neg hn2,
            List.filter_cons_of_neg hn2, List.filter_cons_of_pos hp1]
      | true =>
          have hEq : e = x := h hpe hpx
          subst hEq
          rfl

/-- Hoisting preserves the subsequence of three labels `lx ly lz` when the error steps are none of
    them, `ly lz` are no probes, and the probe `lx` touches both `ly` and `lz` (it cannot cross
    them). -/
theorem hoist_filter3 {M : IdealRun.Impl} [DecidableEq M.Label] {lx ly lz : Option M.Label}
    (hxE : M.error lx = false) (hyE : M.error ly = false) (hzE : M.error lz = false)
    (hyP : M.probe ly = none) (hzP : M.probe lz = none)
    (htxy : M.probeTouches lx ly = true) (htxz : M.probeTouches lx lz = true)
    {a b : List (Option M.Label)} (h : IdealRun.Hoist M a b) :
    a.filter (fun l => decide (l = lx ∨ l = ly ∨ l = lz)) =
      b.filter (fun l => decide (l = lx ∨ l = ly ∨ l = lz)) := by
  have hne : ∀ w : Option M.Label, w = lx ∨ w = ly ∨ w = lz → M.error w = false := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact hxE
    · exact hyE
    · exact hzE
  have hmem : ∀ w : Option M.Label,
      (fun l : Option M.Label => decide (l = lx ∨ l = ly ∨ l = lz)) w = true →
        w = lx ∨ w = ly ∨ w = lz := by
    intro w hw
    simp only [decide_eq_true_eq] at hw
    exact hw
  induction h with
  | refl l => rfl
  | swap he hv hend hs ht hp =>
      rename_i aa bb ee xx
      apply filter_cons_swap
      intro hpe _
      exfalso
      rw [hne ee (hmem ee hpe)] at he
      cases he
  | late he hv hend hs ht hp =>
      rename_i aa bb ee xx
      apply filter_cons_swap (a := aa) (b := bb) (e := xx) (x := ee)
      intro _ hpe
      exfalso
      rw [hne ee (hmem ee hpe)] at he
      cases he
  | probe he hv hx hpk ht ha hf hend =>
      rename_i aa bb ee xx cc
      apply filter_cons_swap
      intro hpe hpx
      have hee : ee = lx := by
        rcases hmem ee hpe with h1 | h1 | h1
        · exact h1
        · rw [h1, hyP] at he
          cases he
        · rw [h1, hzP] at he
          cases he
      rcases hmem xx hpx with h2 | h2 | h2
      · rw [hee, h2]
      · rw [hee, h2, htxy] at ht
        cases ht
      · rw [hee, h2, htxz] at ht
        cases ht
  | probe' he hv hx hpk ht ha hf hend =>
      rename_i aa bb ee xx cc
      apply filter_cons_swap (a := aa) (b := bb) (e := xx) (x := ee)
      intro hpx hpe
      have hee : ee = lx := by
        rcases hmem ee hpe with h1 | h1 | h1
        · exact h1
        · rw [h1, hyP] at he
          cases he
        · rw [h1, hzP] at he
          cases he
      rcases hmem xx hpx with h2 | h2 | h2
      · rw [hee, h2]
      · rw [hee, h2, htxy] at ht
        cases ht
      · rw [hee, h2, htxz] at ht
        cases ht
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

end Gabbro.Core.Goal
