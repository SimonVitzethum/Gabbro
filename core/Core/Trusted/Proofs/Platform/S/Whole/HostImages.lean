module

public import Core.Trusted.Proofs.Platform.S.Whole.HostMemory
import Core.Trusted.Proofs.Platform.S.Contract
import Mathlib.Tactic.IntervalCases

/-
  The three images and their runs. Every one is loaded with a limit of 512 words, one page.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A thread with the call number `n` and the first argument `a` loaded. -/
def Thread.asks (t : Thread) (n a : Nat) : Thread := ((t.set .rax n).next.set .rdi a).next

/-- The first thread of a run. -/
def firstThread : Thread := Thread.start genericOs.startRegs genericOs.startFlags

/-! ## Memory that is mapped and never marked -/

/-- Asks for `2 ^ 40` bytes. Behind the call stands the arm for an answer the image takes as memory, which marks the
    region, and the arm for a refusal, which clears the register. -/
def grabCode (next : SInstr) : List SInstr :=
  [.movRI .rax 2, .movRI .rdi (2 ^ 40), .syscall, next, .movRR .rbx .rax, .movRI .rax 0]

/-- The states of the run up to the call. -/
def grab1 : SState := (SState.start genericOs).moved (firstThread.set .rax 2).next
def grab2 : SState := grab1.moved (firstThread.asks 2 (2 ^ 40))
def grab3 : SState := callState genericOs shwZero grab2 0 (firstThread.asks 2 (2 ^ 40)) (2 ^ 32) []

/-- The run up to the call, which the host answers with `2 ^ 40` bytes at `2 ^ 32`. -/
def grabTrace : STrace :=
  [(SState.start genericOs, .exec 0 0), (grab1, .exec 0 1),
    (grab2, .call 0 2 (firstThread.asks 2 (2 ^ 40)).args (2 ^ 32) [])]

theorem grab_ready2 : grab2.Ready (firstThread.asks 2 (2 ^ 40)) 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem grab_run (next : SInstr) (ann : Nat → Option SOp) :
    SRun (pageImage (grabCode next) ann) genericOs shwZero (SState.start genericOs) grabTrace grab3 := by
  refine .cons (move_step (t' := (firstThread.set .rax 2).next) Ready.start rfl
    (.inl ⟨.rax, 2, by omega, rfl, rfl⟩)).1 (.cons (move_step (t := (firstThread.set .rax 2).next) (rip := 1)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (.inl ⟨.rdi, 2 ^ 40, by omega, rfl, rfl⟩)).1 (.cons ?_ (.nil _)))
  exact map_step (len := 2 ^ 40) grab_ready2 rfl rfl rfl (Nat.le_refl _) rfl (by omega) (fun _ _ h => nomatch h)

/-- The mapping the call made is held at every later step of a run that goes on without another call or a crash. -/
theorem grab_held {next : SInstr} {ann : Nat → Option SOp} {rest : STrace}
    (hr : ∀ p ∈ rest, ∃ k r, p.2 = SEv.exec k r) (i : Nat) (hi : 2 < i) :
    HeldMap (grabTrace ++ rest) (pageImage (grabCode next) ann) 2 i (2 ^ 32) (2 ^ 40) := by
  have later : ∀ {u : Nat} {p : SState × SEv}, 2 < u → (grabTrace ++ rest)[u]? = some p → ∃ k r,
      p.2 = SEv.exec k r := by
    intro u p hu hp
    rw [List.getElem?_append_right (show grabTrace.length ≤ u from hu)] at hp
    exact hr p (List.mem_of_getElem? hp)
  refine ⟨⟨grab2, 0, 2, _, 2 ^ 32, [], rfl, maps_given rfl (Nat.le_refl _) rfl (by omega)⟩, hi, ?_, ?_⟩
  · rintro ⟨u, s, h1, _, h3⟩
    obtain ⟨_, _, h⟩ := later h1 h3
    cases h
  · intro u s k n args r ps h1 _ h3
    obtain ⟨_, _, h⟩ := later h1 h3
    cases h

/-- Whatever follows the call, the page image that asked for `2 ^ 40` bytes is above its limit from the next step on. -/
theorem grab_breaks {next : SInstr} {ann : Nat → Option SOp} {rest : STrace}
    (hr : ∀ p ∈ rest, ∃ k r, p.2 = SEv.exec k r)
    (ho : ∀ i d, (grabTrace ++ rest).op (pageImage (grabCode next) ann) i ≠ some (.switchDomain d)) :
    ¬ MemoryWithin (grabTrace ++ rest) (pageImage (grabCode next) ann) := by
  refine not_memoryWithin (i := 3) (d := 0) (lim := 512) rfl (ms := [(2, 2 ^ 32, 2 ^ 40)])
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_
  · intro m hm
    rw [List.mem_singleton] at hm
    subst hm
    exact ⟨grab_held hr 3 (by omega), 0, rfl, domainAt_first ho (t := firstThread.asks 2 (2 ^ 40)) rfl⟩
  · have h : (pageImage (grabCode next) ann).io.mappedWords (2 ^ 40) = 2 ^ 37 := by
      rw [SysIO.mappedWords, show (pageImage (grabCode next) ann).io.pageBytes = 4096 from rfl]
      rfl
    rw [List.map_singleton, List.sum_singleton, h]
    omega

/-- The image that maps and marks nothing. -/
def silentImage : SImage := pageImage (grabCode (.jmp 3)) fun _ => none

/-- An image that takes `2 ^ 40` bytes from the host and marks nothing keeps the count of its marked regions, and
    breaks the memory limit. -/
theorem silent_breaks : OsOk genericContract genericOs ∧
    SRun silentImage genericOs shwZero (SState.start genericOs) grabTrace grab3 ∧
    RegionsWithin grabTrace silentImage ∧ ¬ MemoryWithin grabTrace silentImage := by
  have ho : ∀ i, grabTrace.op silentImage i = none := op_unmarked fun _ => rfl
  refine ⟨osOk_genericOs.1, grab_run _ _, regionsWithin_none fun i b s l k p ly => ?_, ?_⟩
  · rw [ho]; exact nofun
  · have h := grab_breaks (next := .jmp 3) (ann := fun _ => none) (rest := []) (fun _ h => nomatch h) fun i d => by
      rw [op_unmarked fun _ => rfl]; exact nofun
    rwa [List.append_nil] at h

/-! ## Memory that is taken and reported as refused -/

/-- The image that jumps to the arm of the refusal, whatever the host answered; the other arm marks the region. -/
def refusingImage : SImage :=
  pageImage (grabCode (.jmp 5)) fun a => if a = 4 then some (.alloc .rax .rdi 0 0 0) else none

def refuse4 : SState := grab3.moved { firstThread.asks 2 (2 ^ 40) |>.given (2 ^ 32) with rip := 5 }

/-- The run: the call succeeds, and the image goes on in the arm of the refusal. -/
def refusingTrace : STrace := grabTrace ++ [(grab3, .exec 0 3), (refuse4, .exec 0 5)]

/-- The answer the program goes on with: register `rax` holds `0`, as after a refusal. -/
def refusingEnd : Thread := (({ firstThread.asks 2 (2 ^ 40) |>.given (2 ^ 32) with rip := 5 } : Thread).set .rax 0).next

theorem refusing_op (i : Nat) : refusingTrace.op refusingImage i = none := by
  by_cases h : i < 5
  · interval_cases i <;> rfl
  · have hn : refusingTrace[i]? = none := List.getElem?_eq_none (Nat.not_lt.mp h)
    rw [STrace.op, hn]

theorem run_append {img : SImage} {os : Os} {hw : SHw} {s s' s'' : SState} {tr tr' : STrace}
    (h : SRun img os hw s tr s') (h' : SRun img os hw s' tr' s'') : SRun img os hw s (tr ++ tr') s'' := by
  induction h with
  | nil => exact h'
  | cons st _ ih => exact .cons st (ih h')

/-- An image that takes `2 ^ 40` bytes and goes on as if the host had refused them keeps the count of its marked
    regions, and breaks the memory limit. -/
theorem refusing_breaks : OsOk genericContract genericOs ∧
    SRun refusingImage genericOs shwZero (SState.start genericOs) refusingTrace (refuse4.moved refusingEnd) ∧
    refusingEnd.reg .rax = 0 ∧ RegionsWithin refusingTrace refusingImage ∧
    ¬ MemoryWithin refusingTrace refusingImage := by
  have h3 := (map_ready (len := 2 ^ 40) grab_ready2 rfl rfl (Nat.le_refl _) rfl (by omega)).1
  have h4 : refuse4.Ready { firstThread.asks 2 (2 ^ 40) |>.given (2 ^ 32) with rip := 5 } 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, h3.calm⟩
  refine ⟨osOk_genericOs.1, run_append (grab_run _ _) (.cons (move_step h3 rfl (.inr (.inr ⟨5, rfl, rfl⟩))).1
      (.cons (move_step h4
    rfl (.inl ⟨.rax, 0, by omega, rfl, rfl⟩)).1 (.nil _))), rfl,
    regionsWithin_none fun i b s l k p ly => ?_, grab_breaks ?_ fun i d => ?_⟩
  · rw [refusing_op]; exact nofun
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl | rfl := hp <;> exact ⟨_, _, rfl⟩
  · have h := refusing_op i
    exact fun h' => nomatch h.symm.trans h'

end Gabbro.Core.S
