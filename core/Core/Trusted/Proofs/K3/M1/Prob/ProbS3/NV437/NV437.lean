module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.ExpPos
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.SchedValid
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsReached
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The nonvacuous witness NV:437 for `p_ends` on S (assignment K3-W9): the schedule
  adversary reaches, with positive probability, a history that has not ended within
  `100` steps (the fair draw `1` sends the thread into its long sending loop), and
  the ending bound of `k3m1_ends_probGuaranteesS` keeps that probability below `1`.
-/

/-- One S hardware choice admitted by the rows `[7, 3, 18]` of `p_ends`, with a
    one-store buffer bound and no faults, crashes or cpu faults. -/
theorem ends_hwOkS_exists {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate) :
    ∃ hw, M.hwOkS p_ends hw ∧ hw.cpuFaults = false ∧ hw.faults = false ∧
      (∃ n, hw.bufLimit = some n) := by
  obtain ⟨h, hplat, -, -, -, -, hpage, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefNamed.refHwExists
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false, imageIntact := true } with hwdef
  have hrows : M.rowsOfS p_ends = [7, 3, 18, 17] := by
    simp only [CodeModel.rowsOfS, ends_rowsOf hE]
  have hcode17 : ∀ a, 17 ≤ a → (M.simage p_ends).code a = none := by
    intro a ha
    rw [ends_image_code hf ht]
    have hnone : endsTemplate[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [endsTemplate_length]; exact ha)
    rw [hnone]
    rfl
  set h' : Hw := { h with freshRandom := true } with hh'def
  refine ⟨hw, ⟨h', fun i hi => ?_, hplat, rfl, rfl, rfl, ?_, rfl, (fun hc => by cases hc),
    (fun hc => by cases hc), (fun hc => by cases hc),
    fun i => Nat.mod_lt i (by omega), fun i j hi hj hij => ?_,
    fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, (fun _ => rfl), (fun _ => rfl),
    fun hcon => ?_, ⟨0, rfl⟩,
    fun c => ?_, rfl⟩, rfl, rfl, ⟨0, rfl⟩⟩
  · rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hholds 7 (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self))
    · exact hholds 3 List.mem_cons_self
    · exact hholds 18 (List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5
        (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 12
          (List.mem_cons_of_mem 15 List.mem_cons_self))))))
    · exact rfl
  · show (4096 : Nat) = 8 * h.pageWords
    rw [hpage]
  · have hi17 : i < 17 := by
      by_contra hcon
      rw [hcode17 i (by omega)] at hi
      cases hi
    have hj17 : j < 17 := by
      by_contra hcon
      rw [hcode17 j (by omega)] at hj
      cases hj
    show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)]
    omega
  · obtain ⟨i, hi, hi5⟩ := hcon
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hi10⟩ := hcon
    have hi' : i ∈ ([7, 3, 18, 17] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hi15⟩ := hcon
    have hi' : i ∈ ([7, 3, 18, 17] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hi12⟩ := hcon
    have hi' : i ∈ ([7, 3, 18, 17] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hm⟩ := hcon
    have hi' : i ∈ ([7, 3, 18, 17] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> omega
  · constructor
    · intro hc
      cases hc
    · intro hcon
      obtain ⟨i, hi, hi0, -⟩ := hcon
      rw [hrows] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> omega

/-- The schedule's pick at an executed `movRI`. -/
theorem schedPick_exec_movRI {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    {d : S.GReg} {n : Nat} (hcode : img.code t.rip = some (.movRI d n)) (hcode_ne : ¬ img.code t.rip = some .syscall) :
    schedPick img os hw hos privQ privA h =
      (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set d n).next)) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hcode_ne, hcode]

/-- The schedule's pick at an executed `movRR`. -/
theorem schedPick_exec_movRR {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    {d q : S.GReg} (hcode : img.code t.rip = some (.movRR d q)) (hcode_ne : ¬ img.code t.rip = some .syscall) :
    schedPick img os hw hos privQ privA h =
      (some (.exec 0 t.rip), execState (S.lastS os h) ((t.set d (t.reg q)).next)) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hcode_ne, hcode]

/-- The schedule's pick at an executed `cmp`. -/
theorem schedPick_exec_cmp {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    {a b : S.GReg} (hcode : img.code t.rip = some (.cmp a b)) (hcode_ne : ¬ img.code t.rip = some .syscall) :
    schedPick img os hw hos privQ privA h =
      (some (.exec 0 t.rip),
        execState (S.lastS os h) ({ t.next with flags := S.cmpFlags (t.reg a) (t.reg b) })) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hcode_ne, hcode]

/-- The schedule's pick at an executed `jmp`. -/
theorem schedPick_exec_jmp {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    {k : Nat} (hcode : img.code t.rip = some (.jmp k)) (hcode_ne : ¬ img.code t.rip = some .syscall) :
    schedPick img os hw hos privQ privA h =
      (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hcode_ne, hcode]

/-- The schedule's pick at a taken `jcc`. -/
theorem schedPick_exec_jcc_taken {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    {cc : S.Cond} {k : Nat} (hcode : img.code t.rip = some (.jcc cc k))
    (hcc : cc.holds t.flags = true) (hcode_ne : ¬ img.code t.rip = some .syscall) :
    schedPick img os hw hos privQ privA h =
      (some (.exec 0 t.rip), execState (S.lastS os h) ({ t with rip := k })) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, ↓reduceIte]
  rw [if_neg hcode_ne, hcode]
  simp only [hcc, ↓reduceIte]

/-- The schedule's pick at a waiting input call. -/
theorem schedPick_wait {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    (hcode : img.code t.rip = some .syscall) (hrax0 : t.reg .rax = 0)
    (hblockedf : t.blocked = false) :
    schedPick img os hw hos privQ privA h =
      (some (.wait 0), ⟨fun j => if j = 0 then some { t with blocked := true }
        else (S.lastS os h).threads j, (S.lastS os h).mem, (S.lastS os h).durable,
        (S.lastS os h).stale, (S.lastS os h).starts, (S.lastS os h).quot,
        (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer, (S.lastS os h).hist, (S.lastS os h).stopping⟩) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, hcode, hrax0, hblockedf,
    ↓reduceIte]

/-- The schedule's pick at a blocked input call without an offer. -/
theorem schedPick_offer {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    (hcode : img.code t.rip = some .syscall) (hrax0 : t.reg .rax = 0)
    (hblockedf : ¬ t.blocked = false) (hoffer : (0, t.reg .rax) ∉ (S.lastS os h).offer) :
    schedPick img os hw hos privQ privA h =
      (some (.offer 0 (t.reg .rax)),
        { S.lastS os h with offer := (0, t.reg .rax) :: (S.lastS os h).offer }) := by
  have hoffer0 : (0, 0) ∉ (S.lastS os h).offer := by
    rw [hrax0] at hoffer
    exact hoffer
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, hcode, hrax0, hblockedf,
    Bool.true_eq_false, ↓reduceIte]
  rw [if_neg hoffer0]

/-- The schedule's pick at a blocked input call with an offer. -/
theorem schedPick_call_input {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    (hcode : img.code t.rip = some .syscall) (hrax0 : t.reg .rax = 0)
    (hblockedf : ¬ t.blocked = false) (hoffer : (0, t.reg .rax) ∈ (S.lastS os h).offer) :
    schedPick img os hw hos privQ privA h =
      (some (.call 0 0 t.args (answerOf hos (S.lastS os h).hist privQ privA 0 t.args (t.view (S.lastS os h).mem)
        (S.lastS os h).mapped) []), S.callState os hw (S.lastS os h) 0 t
        (answerOf hos (S.lastS os h).hist privQ privA 0 t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped) []) := by
  have hoffer0 : (0, 0) ∈ (S.lastS os h).offer := by
    rw [hrax0] at hoffer
    exact hoffer
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, hcode, hrax0, hblockedf,
    Bool.true_eq_false, ↓reduceIte]
  rw [if_pos hoffer0]

/-- The schedule's pick at a syscall whose number is not `0`. -/
theorem schedPick_call_other {img : S.SImage} {os : S.Os} {hw : S.SHw}
    (hos : S.OsOk S.genericContract os) {privQ privA : Nat} {h : List S.SChoice}
    {t : S.Thread} (ht0 : (S.lastS os h).threads 0 = some t) (hdonef : t.done = false)
    (hcode : img.code t.rip = some .syscall) (hrax0 : ¬ t.reg .rax = 0) :
    schedPick img os hw hos privQ privA h =
      (some (.call 0 (t.reg .rax) t.args (answerOf hos (S.lastS os h).hist privQ privA (t.reg .rax) t.args
        (t.view (S.lastS os h).mem) (S.lastS os h).mapped) []),
        S.callState os hw (S.lastS os h) 0 t
        (answerOf hos (S.lastS os h).hist privQ privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped) []) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, hcode, hrax0, ↓reduceIte]

/-- The `rip` of the schedule thread after `k` filled picks of `p_ends` on the draw
    path that draws `1` at the fourth pick. -/
def stageRip : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 6
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 14
  | 15 => 15
  | 16 => 16
  | k + 17 => 9 + k % 8

/-- The filled history of the schedule adversary for `p_ends` along the draws that
    answer `1` at the input call (the fourth pick) and `0` elsewhere. -/
noncomputable def endsSchedPath (M : CodeModel) (os : S.Os) (hw : S.SHw)
    (hos : S.OsOk S.genericContract os) (k : Nat) : List S.SChoice :=
  fillPath (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw)
    (schedPick (M.simage p_ends) os hw hos 999 0) (fun j => if j = 4 then 1 else 0) k

/-- One undrawn filled pick of the schedule for `p_ends` preserves reachability and the
    invariant, counts one step of context `0`, does not change the first answer, and
    leaves the offer unchanged. -/
theorem endsSchedPath_exec {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} {t t'' : S.Thread} {ev : S.SEv} {st' : S.SState}
    (hreached : S.ReachedSF (M.simage p_ends) os hw
      (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k))
    (hinv : endsInv (S.lastS os (endsSchedPath M os hw hos k)))
    (ht0 : (S.lastS os (endsSchedPath M os hw hos k)).threads 0 = some t) (hentryt : t.entry = 0)
    (hnotbadk : ∀ ch ∈ endsSchedPath M os hw hos k, ch.1 ≠ some .crash ∧
      ∀ a v, ch.1 ≠ some (.fault a v))
    (hpick : schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k) = (some ev, st'))
    (hdraw : S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) = none)
    {inc : Nat}
    (hsteps_inc : S.stepsOfS (M.simage p_ends) os 0
      (endsSchedPath M os hw hos k ++ [(some ev, st')]) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + inc)
    (hfa_match : (match some ev with
      | some (.call _ n args r _) =>
        if (M.simage p_ends).io.input n args = some 0 then some r else none
      | _ => none) = none)
    (hevnotbad : ev ≠ .crash ∧ ∀ a v, ev ≠ .fault a v)
    (htnext : st'.threads 0 = some t'') :
    S.ReachedSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 0)
        (endsSchedPath M os hw hos (k + 1)) ∧
      endsInv (S.lastS os (endsSchedPath M os hw hos (k + 1))) ∧
      S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos (k + 1)) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + inc ∧
      S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos (k + 1)) =
        S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) ∧
      (∀ ch ∈ endsSchedPath M os hw hos (k + 1), ch.1 ≠ some .crash ∧
        ∀ a v, ch.1 ≠ some (.fault a v)) ∧
      (S.lastS os (endsSchedPath M os hw hos (k + 1))).offer = st'.offer ∧
      (∀ t', (S.lastS os (endsSchedPath M os hw hos (k + 1))).threads 0 = some t' → t' = t'') := by
  have hosf : os.freshRandom = true := (hos0.freshRandom (by
    show decide (17 ∈ rowsOfText p_ends) = true
    rw [pEnds_text.2.1]
    simp only [decide_eq_true_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
  have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
    rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
    simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
  have hpriv0 : (0 : Nat) < 2 ^ 64 := by
    have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22
    omega
  have hdrawable : Ref.Drawable (S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)))
      ((fun j => if j = 4 then 1 else 0) k) := by
    rw [hdraw]
    intro ws hws
    cases hws
  have hpick_eq : S.pickSF (M.simage p_ends) os hw
        (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k)
        ((fun j => if j = 4 then 1 else 0) k) = (some ev, st') := by
    unfold S.pickSF
    rw [show S.drawSF (M.simage p_ends) os
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) = none from by
      simp only [S.drawSF, hosf, hdraw], hpick]
  have hpath_pick : endsSchedPath M os hw hos (k + 1) = endsSchedPath M os hw hos k ++
      [S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 0)
        (endsSchedPath M os hw hos k) ((fun j => if j = 4 then 1 else 0) k)] := by
    cases hdrawcase : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0
          (fillPath (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw)
            (schedPick (M.simage p_ends) os hw hos 999 0) (fun j => if j = 4 then 1 else 0) k)) with
    | none => simp only [endsSchedPath, fillPath_succ, S.pickSF, S.drawSF, hosf, hdrawcase, S.fillSF]
    | some ws => simp only [endsSchedPath, fillPath_succ, S.pickSF, S.drawSF, hosf, hdrawcase, S.fillSF]
  have hlaststate : S.lastS os (endsSchedPath M os hw hos (k + 1)) = st' := by
    rw [hpath_pick, hpick_eq]
    simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
      Option.getD_some]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpath_pick, hpick_eq]
    have hs := ReachedG.step ((fun j => if j = 4 then 1 else 0) k) (by simpa only [S.drawSF, hosf] using hdrawable) hreached
    simp only [show S.drawSF (M.simage p_ends) os
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) = none from by
      simp only [S.drawSF, hosf, hdraw]] at hs
    rw [hpick] at hs
    exact hs
  · rw [hlaststate]
    rcases sched_pick_step hE hf ht hos hhw 0 hpriv0 hinv
        ((fun j => if j = 4 then 1 else 0) k) (by simpa only [S.drawSF, hosf] using hdrawable) with ⟨h1none, -⟩ | ⟨e, -, hstepk, -⟩
    · rw [hpick_eq] at h1none
      cases h1none
    · rw [hpick_eq] at hstepk
      exact endsInv_step hE hf ht hos0 hhw hinv hstepk
  · rw [hpath_pick, hpick_eq]
    exact hsteps_inc
  · have hchoice1 : (S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k)
          ((fun j => if j = 4 then 1 else 0) k)).1 = some ev := by
      rw [hpick_eq]
    have hmatch : (match some ev with
        | some (.call _ n args r _) =>
          if (M.simage p_ends).io.input n args = some 0 then some r else none
        | _ => none) = none := hfa_match
    have hfa_or : (S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k)).or
          (match some ev with
          | some (.call _ n args r _) =>
            if (M.simage p_ends).io.input n args = some 0 then some r else none
          | _ => none) =
        S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) := by
      rw [hmatch]
      cases hfa0 : S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) with
      | none => rfl
      | some a => rfl
    rw [hpath_pick, firstAnswerS_append, hchoice1]
    exact hfa_or
  · intro ch hch
    rw [hpath_pick, hpick_eq] at hch
    rw [List.mem_append] at hch
    rcases hch with hch | hch
    · exact hnotbadk ch hch
    · simp only [List.mem_singleton] at hch
      subst hch
      exact ⟨fun hh => hevnotbad.1 (Option.some.inj hh),
        fun a v hh => hevnotbad.2 a v (Option.some.inj hh)⟩
  · rw [hlaststate]
  · intro t' ht'
    rw [hlaststate, htnext] at ht'
    exact (Option.some.inj ht').symm

/-- The drawn input call of the schedule for `p_ends` (the fourth filled pick, drawn `1`)
    preserves reachability and the invariant, counts one step, makes the first answer
    `some 1`, and clears the offer. -/
theorem endsSchedPath_call_input {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {k : Nat} {t t'' : S.Thread} {r0 : Nat}
    (hreached : S.ReachedSF (M.simage p_ends) os hw
      (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k))
    (hinv : endsInv (S.lastS os (endsSchedPath M os hw hos k)))
    (ht0 : (S.lastS os (endsSchedPath M os hw hos k)).threads 0 = some t) (hentryt : t.entry = 0)
    (hnotbadk : ∀ ch ∈ endsSchedPath M os hw hos k, ch.1 ≠ some .crash ∧
      ∀ a v, ch.1 ≠ some (.fault a v))
    (hpick : schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k) =
      (some (.call 0 0 t.args r0 []), S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t r0 []))
    (hdraw : S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) = some [1, 1])
    (hds : (fun j => if j = 4 then 1 else 0) k = 1)
    (hinput0 : (M.simage p_ends).io.input 0 t.args = some 0)
    (hfa_none : S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) = none)
    (hofferk : (S.lastS os (endsSchedPath M os hw hos k)).offer = [(0, 0)])
    (hrax0t : t.reg .rax = 0)
    (htnext : (S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t 1 []).threads 0 =
      some t'') :
    S.ReachedSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 0)
        (endsSchedPath M os hw hos (k + 1)) ∧
      endsInv (S.lastS os (endsSchedPath M os hw hos (k + 1))) ∧
      S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos (k + 1)) =
        S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) + 1 ∧
      S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos (k + 1)) = some 1 ∧
      (∀ ch ∈ endsSchedPath M os hw hos (k + 1), ch.1 ≠ some .crash ∧
        ∀ a v, ch.1 ≠ some (.fault a v)) ∧
      (S.lastS os (endsSchedPath M os hw hos (k + 1))).offer = [] ∧
      (∀ t', (S.lastS os (endsSchedPath M os hw hos (k + 1))).threads 0 = some t' → t' = t'') := by
  have hosf : os.freshRandom = true := (hos0.freshRandom (by
    show decide (17 ∈ rowsOfText p_ends) = true
    rw [pEnds_text.2.1]
    simp only [decide_eq_true_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
  have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
    rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
    simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
  have hpriv0 : (0 : Nat) < 2 ^ 64 := by
    have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22
    omega
  have hdrawable : Ref.Drawable (S.drawS (M.simage p_ends)
      (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)))
      ((fun j => if j = 4 then 1 else 0) k) := by
    rw [hdraw, hds]
    intro ws hws
    injection hws with hws'
    subst hws'
    exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  have hpick_eq : S.pickSF (M.simage p_ends) os hw
        (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k)
        ((fun j => if j = 4 then 1 else 0) k) =
      (some (.call 0 0 t.args 1 []),
        S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t 1 []) := by
    simp only [S.pickSF, S.drawSF, hosf, hdraw, hds, S.fillSF]
    simp only [S.fillS, hpick, ht0]
  have hpath_pick : endsSchedPath M os hw hos (k + 1) = endsSchedPath M os hw hos k ++
      [S.pickSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 0)
        (endsSchedPath M os hw hos k) ((fun j => if j = 4 then 1 else 0) k)] := by
    cases hdrawcase : S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0
          (fillPath (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS os hw)
            (schedPick (M.simage p_ends) os hw hos 999 0) (fun j => if j = 4 then 1 else 0) k)) with
    | none => simp only [endsSchedPath, fillPath_succ, S.pickSF, S.drawSF, hosf, hdrawcase, S.fillSF]
    | some ws => simp only [endsSchedPath, fillPath_succ, S.pickSF, S.drawSF, hosf, hdrawcase, S.fillSF]
  have hlaststate : S.lastS os (endsSchedPath M os hw hos (k + 1)) =
      S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t 1 [] := by
    rw [hpath_pick, hpick_eq]
    simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
      Option.getD_some]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpath_pick, hpick_eq]
    have hs := ReachedG.step ((fun j => if j = 4 then 1 else 0) k) (by simpa only [S.drawSF, hosf] using hdrawable) hreached
    simp only [show S.drawSF (M.simage p_ends) os
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) = some [1, 1] from by
      simp only [S.drawSF, hosf, hdraw], hds] at hs
    simp only [S.fillSF, hosf, hpick, S.fillS, ht0] at hs
    exact hs
  · rw [hlaststate]
    rcases sched_pick_step hE hf ht hos hhw 0 hpriv0 hinv
        ((fun j => if j = 4 then 1 else 0) k) (by simpa only [S.drawSF, hosf] using hdrawable) with ⟨h1none, -⟩ | ⟨e, -, hstepk, -⟩
    · rw [hpick_eq] at h1none
      cases h1none
    · rw [hpick_eq] at hstepk
      exact endsInv_step hE hf ht hos0 hhw hinv hstepk
  · rw [hpath_pick, hpick_eq, stepsOfS_append]
    simp only [S.SEv.thread, ht0, hentryt, hctx0, Option.bind_some, beq_self_eq_true,
      ↓reduceIte]
  · have hchoice1 : (S.pickSF (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 0) (endsSchedPath M os hw hos k)
          ((fun j => if j = 4 then 1 else 0) k)).1 = some (.call 0 0 t.args 1 []) := by
      rw [hpick_eq]
    rw [hpath_pick, firstAnswerS_append, hchoice1]
    simp only [hinput0, hfa_none, ↓reduceIte]
    rfl
  · intro ch hch
    rw [hpath_pick, hpick_eq] at hch
    rw [List.mem_append] at hch
    rcases hch with hch | hch
    · exact hnotbadk ch hch
    · simp only [List.mem_singleton] at hch
      subst hch
      refine ⟨fun hh => ?_, fun a v hh => ?_⟩
      · have hh' : (S.SEv.call 0 0 t.args 1 []) = .crash := Option.some.inj hh
        cases hh'
      · have hh' : (S.SEv.call 0 0 t.args 1 []) = .fault a v := Option.some.inj hh
        cases hh'
  · rw [hlaststate]
    have hoff : (S.callState os hw (S.lastS os (endsSchedPath M os hw hos k)) 0 t 1 []).offer =
        (S.lastS os (endsSchedPath M os hw hos k)).offer.erase (0, t.reg .rax) := rfl
    simp only [hoff, hofferk, hrax0t, List.erase_cons_head, List.erase_nil]
  · intro t' ht'
    rw [hlaststate, htnext] at ht'
    exact (Option.some.inj ht').symm

/-- The invariant of the schedule path of `p_ends` after `k` filled picks: reached, the
    state invariant, the step count (the offer step does not count), the first answer,
    no crash or fault choice, the stage `rip` and blocking state, and the offer. -/
def endsSchedPathInv (M : CodeModel) (os : S.Os) (hw : S.SHw)
    (hos : S.OsOk S.genericContract os) (k : Nat) : Prop :=
  S.ReachedSF (M.simage p_ends) os hw (schedPick (M.simage p_ends) os hw hos 999 0)
      (endsSchedPath M os hw hos k) ∧
    endsInv (S.lastS os (endsSchedPath M os hw hos k)) ∧
    S.stepsOfS (M.simage p_ends) os 0 (endsSchedPath M os hw hos k) =
      k - (if 4 ≤ k then 1 else 0) ∧
    (k ≤ 4 → S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) = none) ∧
    (4 < k → S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos k) = some 1) ∧
    (∀ ch ∈ endsSchedPath M os hw hos k, ch.1 ≠ some .crash ∧
      ∀ a v, ch.1 ≠ some (.fault a v)) ∧
    (∀ t, (S.lastS os (endsSchedPath M os hw hos k)).threads 0 = some t →
      t.done = false ∧ t.rip = stageRip k ∧ (k = 2 → t.blocked = false) ∧
      ((k = 3 ∨ k = 4) → t.blocked = true)) ∧
    (S.lastS os (endsSchedPath M os hw hos k)).offer = if k = 4 then [(0, 0)] else []

/-- The offer after a call is the caller's offer with the call's own entry erased. -/
theorem callState_offer {os : S.Os} {hw : S.SHw} {s : S.SState} {k : Nat} {t : S.Thread}
    {r : Nat} {ps : List S.Pending} :
    (S.callState os hw s k t r ps).offer = s.offer.erase (k, t.reg .rax) := rfl

end Gabbro.Core.Goal.M1
