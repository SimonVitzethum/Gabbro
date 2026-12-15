module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.ExpPos
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.SchedValid
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.EndsReached
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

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

/-- One S hardware choice admitted by the rows `[7, 7, 3]` of `p_ends`, with a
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
    pageBytes := 4096, confined := fun _ => false } with hwdef
  have hrows : M.rowsOfS p_ends = [7, 7, 3] := by
    simp only [CodeModel.rowsOfS, ends_rowsOf hE]
  have hcode17 : ∀ a, 17 ≤ a → (M.simage p_ends).code a = none := by
    intro a ha
    rw [ends_image_code hf ht]
    have hnone : endsTemplate[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [endsTemplate_length]; exact ha)
    rw [hnone]
    rfl
  refine ⟨hw, ⟨h, fun i hi => ?_, hplat, rfl, rfl, rfl, ?_, rfl, (fun hc => by cases hc),
    (fun hc => by cases hc), (fun hc => by cases hc),
    fun i => Nat.mod_lt i (by omega), fun i j hi hj hij => ?_,
    fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, rfl, ⟨0, rfl⟩,
    fun c => ?_, rfl⟩, rfl, rfl, ⟨0, rfl⟩⟩
  · rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 3 List.mem_cons_self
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
    rcases hi with rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hi10⟩ := hcon
    have hi' : i ∈ ([7, 7, 3] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hi15⟩ := hcon
    have hi' : i ∈ ([7, 7, 3] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl <;> omega
  · obtain ⟨i, hi, hi12⟩ := hcon
    have hi' : i ∈ ([7, 7, 3] : List Nat) := hrows ▸ hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl <;> omega
  · constructor
    · intro hc
      cases hc
    · intro hcon
      obtain ⟨i, hi, hi0, -⟩ := hcon
      rw [hrows] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega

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
        (S.lastS os h).flushing, (S.lastS os h).mapped, (S.lastS os h).offer⟩) := by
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
      (some (.call 0 0 t.args (answerOf hos privQ privA 0 t.args (t.view (S.lastS os h).mem)
        (S.lastS os h).mapped) []), S.callState os hw (S.lastS os h) 0 t
        (answerOf hos privQ privA 0 t.args (t.view (S.lastS os h).mem)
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
      (some (.call 0 (t.reg .rax) t.args (answerOf hos privQ privA (t.reg .rax) t.args
        (t.view (S.lastS os h).mem) (S.lastS os h).mapped) []),
        S.callState os hw (S.lastS os h) 0 t
        (answerOf hos privQ privA (t.reg .rax) t.args (t.view (S.lastS os h).mem)
          (S.lastS os h).mapped) []) := by
  simp only [schedPick, ht0, hdonef, Bool.false_eq_true, hcode, hrax0, ↓reduceIte]

end Gabbro.Core.Goal.M1
