module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesI

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `ProbSecure` refuter (NV:235, index `2`): the input-to-output gadget of
  `ImagesG` driven by two adversaries that differ only in the answer to the
  input call (labelled `1`): blind at level `0` (that answer is masked), yet
  the output payload they produce differs, so their observation probabilities
  at depth `7` differ. This file defines the concrete thread states of the
  gadget run, the two adversaries (`inOutAdv`) and their choice/view facts.
-/

/-- The start thread of the gadget run. -/
def inOutAdvT0 : S.Thread :=
  S.Thread.start S.genericOs.startRegs S.genericOs.startFlags

/-- After `movRI rax, 0` at `rip` `0`. -/
def inOutAdvT1 : S.Thread := (inOutAdvT0.set .rax 0).next

/-- The state after the first instruction. -/
def inOutAdvS1 : S.SState :=
  execSucc (S.SState.start S.genericOs) 0 inOutAdvT1 (S.SState.start S.genericOs).mem

/-- The thread blocked at the input call. -/
def inOutAdvT2 : S.Thread := { inOutAdvT1 with blocked := true }

/-- The state after the wait step. -/
def inOutAdvS2 : S.SState :=
  ⟨fun j => if j = 0 then some inOutAdvT2 else inOutAdvS1.threads j, inOutAdvS1.mem,
    inOutAdvS1.durable, inOutAdvS1.stale, inOutAdvS1.starts, inOutAdvS1.quot,
    inOutAdvS1.flushing, inOutAdvS1.mapped, inOutAdvS1.offer, inOutAdvS1.hist, inOutAdvS1.stopping⟩

/-- The state after the outside offer of the input call. -/
def inOutAdvS3 : S.SState :=
  { inOutAdvS2 with offer := (0, inOutAdvT2.reg .rax) :: inOutAdvS2.offer }

/-- The calling thread after the input call answered `v`. -/
def inOutAdvT3 (hw : S.SHw) (v : Nat) : S.Thread :=
  { ((({ inOutAdvT2 with
        reg := fun q => S.word (S.genericOs.callRegs (inOutAdvT2.reg .rax) inOutAdvT2.args
          inOutAdvT2.reg inOutAdvT2.flags q),
        flags := S.genericOs.callFlags (inOutAdvT2.reg .rax) inOutAdvT2.args inOutAdvT2.reg
          inOutAdvT2.flags }.set .rax v).set .rcx
      (hw.retAddr (inOutAdvT2.rip + 1))).set .r11 (hw.rflags inOutAdvT2.flags)).next with
    buf := inOutAdvT2.buf ++ [], done := S.genericOs.exits (inOutAdvT2.reg .rax),
    blocked := false }

/-- The state after the input call answered `v`. -/
def inOutAdvS4 (hw : S.SHw) (v : Nat) : S.SState :=
  S.callState S.genericOs hw inOutAdvS3 0 inOutAdvT2 v []

/-- After `movRR rdx, rax` at `rip` `2`. -/
def inOutAdvT4 (hw : S.SHw) (v : Nat) : S.Thread :=
  ((inOutAdvT3 hw v).set .rdx ((inOutAdvT3 hw v).reg .rax)).next

/-- The state after the copy instruction. -/
def inOutAdvS5 (hw : S.SHw) (v : Nat) : S.SState :=
  execSucc (inOutAdvS4 hw v) 0 (inOutAdvT4 hw v) (inOutAdvS4 hw v).mem

/-- After `movRI rax, 1` at `rip` `3`: the payload register holds `word v`. -/
def inOutAdvT5 (hw : S.SHw) (v : Nat) : S.Thread :=
  ((inOutAdvT4 hw v).set .rax 1).next

/-- The state before the output call. -/
def inOutAdvS6 (hw : S.SHw) (v : Nat) : S.SState :=
  execSucc (inOutAdvS5 hw v) 0 (inOutAdvT5 hw v) (inOutAdvS5 hw v).mem

/-- The state after the output call. -/
def inOutAdvS7 (hw : S.SHw) (v : Nat) : S.SState :=
  S.callState S.genericOs hw (inOutAdvS6 hw v) 0 (inOutAdvT5 hw v) 0 []

/-- The `i`-th choice of the adversary answering the input call with `v`: the
    seven gadget steps, then waiting in the final state. -/
def inOutChoice (hw : S.SHw) (v : Nat) (i : Nat) : S.SChoice :=
  if i = 0 then (some (S.SEv.exec 0 0), inOutAdvS1)
  else if i = 1 then (some (S.SEv.wait 0), inOutAdvS2)
  else if i = 2 then (some (S.SEv.offer 0 (inOutAdvT2.reg .rax)), inOutAdvS3)
  else if i = 3 then (some (S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v []),
    inOutAdvS4 hw v)
  else if i = 4 then (some (S.SEv.exec 0 2), inOutAdvS5 hw v)
  else if i = 5 then (some (S.SEv.exec 0 3), inOutAdvS6 hw v)
  else if i = 6 then (some (S.SEv.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args
      0 []), inOutAdvS7 hw v)
  else (none, inOutAdvS7 hw v)

/-- The adversary that drives the gadget run answering the input call with `v`,
    by the length of the history. -/
def inOutAdv (hw : S.SHw) (v : Nat) (h : List S.SChoice) : S.SChoice :=
  inOutChoice hw v h.length

/-- The state after `n` choices of the gadget adversary. -/
def inOutStateAt (hw : S.SHw) (v : Nat) (n : Nat) : S.SState :=
  if n = 0 then S.SState.start S.genericOs else (inOutChoice hw v (n - 1)).2

/-- From choice `7` on, the adversary waits in the final state. -/
theorem inOutChoice_ge7 {hw : S.SHw} {v : Nat} (i : Nat) (hi : 7 ≤ i) :
    inOutChoice hw v i = (none, inOutAdvS7 hw v) := by
  simp only [inOutChoice]
  rw [if_neg (by omega : ¬ i = 0), if_neg (by omega : ¬ i = 1),
    if_neg (by omega : ¬ i = 2), if_neg (by omega : ¬ i = 3),
    if_neg (by omega : ¬ i = 4), if_neg (by omega : ¬ i = 5),
    if_neg (by omega : ¬ i = 6)]

/-- The state after `n + 1` choices is the second component of choice `n`. -/
theorem inOutStateAt_succ {hw : S.SHw} {v : Nat} (n : Nat) :
    inOutStateAt hw v (n + 1) = (inOutChoice hw v n).2 := by
  simp only [inOutStateAt]
  rw [if_neg (by omega : ¬ n + 1 = 0), Nat.add_sub_cancel]

/-- The seven concrete steps of the gadget run answering the input call `v`. -/
theorem inOutAdv_steps {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    {v : Nat} (hv : v < 2 ^ 64) :
    S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0) inOutAdvS1 ∧
    S.SStep img.code S.genericOs hw inOutAdvS1 (.wait 0) inOutAdvS2 ∧
    S.SStep img.code S.genericOs hw inOutAdvS2 (.offer 0 (inOutAdvT2.reg .rax)) inOutAdvS3 ∧
    S.SStep img.code S.genericOs hw inOutAdvS3
      (.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v []) (inOutAdvS4 hw v) ∧
    S.SStep img.code S.genericOs hw (inOutAdvS4 hw v) (.exec 0 2) (inOutAdvS5 hw v) ∧
    S.SStep img.code S.genericOs hw (inOutAdvS5 hw v) (.exec 0 3) (inOutAdvS6 hw v) ∧
    S.SStep img.code S.genericOs hw (inOutAdvS6 hw v)
      (.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args 0 []) (inOutAdvS7 hw v) := by
  have ht0 : (S.SState.start S.genericOs).threads 0 = some inOutAdvT0 := rfl
  have ht1 : inOutAdvS1.threads 0 = some inOutAdvT1 := by
    show (execSucc (S.SState.start S.genericOs) 0 inOutAdvT1
      (S.SState.start S.genericOs).mem).threads 0 = some inOutAdvT1
    rw [execSucc_threads]
    simp only [↓reduceIte]
  have ht2 : inOutAdvS2.threads 0 = some inOutAdvT2 := by
    show (⟨fun j => if j = 0 then some inOutAdvT2 else inOutAdvS1.threads j, inOutAdvS1.mem,
      inOutAdvS1.durable, inOutAdvS1.stale, inOutAdvS1.starts, inOutAdvS1.quot,
      inOutAdvS1.flushing, inOutAdvS1.mapped, inOutAdvS1.offer, inOutAdvS1.hist, inOutAdvS1.stopping⟩ : S.SState).threads 0 =
      some inOutAdvT2
    simp only [↓reduceIte]
  have ht3s : (inOutAdvS4 hw v).threads 0 = some (inOutAdvT3 hw v) := rfl
  have hstep0 : S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0)
      inOutAdvS1 :=
    step_movRI ht0 thread_start_facts.2.1 thread_start_facts.2.2.1 (by
      show img.code inOutAdvT0.rip = some (.movRI .rax 0)
      rw [show inOutAdvT0.rip = 0 from rfl]
      exact hcode0) (by omega)
      (fun m hm => by
        have hb : ((inOutAdvT0.set .rax 0).next).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  have ht1rip : inOutAdvT1.rip = 1 := rfl
  have ht1done : inOutAdvT1.done = false := thread_start_facts.2.1
  have ht1blocked : inOutAdvT1.blocked = false := thread_start_facts.2.2.1
  have hblocks1 : S.genericOs.blocks (inOutAdvT1.reg .rax) inOutAdvT1.args = true := by
    show S.genericOs.blocks 0 inOutAdvT1.args = true
    rfl
  have hstep1 : S.SStep img.code S.genericOs hw inOutAdvS1 (.wait 0) inOutAdvS2 :=
    S.SStep.wait ht1 ht1done (by rw [ht1rip]; exact hcode1) hblocks1 ht1blocked (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  have ht2rip : inOutAdvT2.rip = 1 := rfl
  have ht2rax : inOutAdvT2.reg .rax = 0 := rfl
  have ht2done : inOutAdvT2.done = false := ht1done
  have ht2blocked : inOutAdvT2.blocked = true := rfl
  have ht2buf : inOutAdvT2.buf = [] := rfl
  have hblocks2 : S.genericOs.blocks (inOutAdvT2.reg .rax) inOutAdvT2.args = true := by
    rw [ht2rax]
    rfl
  have hstep2 : S.SStep img.code S.genericOs hw inOutAdvS2
      (.offer 0 (inOutAdvT2.reg .rax)) inOutAdvS3 :=
    S.SStep.outsideOffer ht2 ht2done (by rw [ht2rip]; exact hcode1) hblocks2 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  have ht3 : inOutAdvS3.threads 0 = some inOutAdvT2 := ht2
  have hstop2 : S.genericOs.stops (inOutAdvT2.reg .rax) inOutAdvT2.args ≠ some 0 := by
    intro hh
    rw [ht2rax] at hh
    change (none : Option Nat) = some 0 at hh
    cases hh
  have hspawn2 : (S.genericOs.spawn (inOutAdvT2.reg .rax) inOutAdvT2.args).isSome →
      inOutAdvT2.buf = [] ∧ ∀ j, (inOutAdvS3.threads j).isNone →
        (∀ j', j' < j → (inOutAdvS3.threads j').isSome) →
        v = j ∧ j < 2 ^ 64 - 1 := by
    intro hh
    rw [ht2rax] at hh
    change false = true at hh
    cases hh
  have hstep3 : S.SStep img.code S.genericOs hw inOutAdvS3
      (.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v []) (inOutAdvS4 hw v) :=
    step_call ht3 ht2done (by rw [ht2rip]; exact hcode1) hstop2 hspawn2
      (fun m hm => by
        rw [ht2buf]
        simp only [List.append_nil, List.length_nil]
        omega)
      (fun _ => ⟨ht2blocked, List.mem_cons_self⟩)
      hv (fun p hp => absurd hp List.not_mem_nil) (by
        rw [ht2rax]
        exact generic_answer_input hv) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  have ht3rip : (inOutAdvT3 hw v).rip = 2 := rfl
  have ht3done : (inOutAdvT3 hw v).done = false := rfl
  have ht3blocked : (inOutAdvT3 hw v).blocked = false := rfl
  have hstep4 : S.SStep img.code S.genericOs hw (inOutAdvS4 hw v) (.exec 0 2)
      (inOutAdvS5 hw v) :=
    step_movRR ht3s ht3done ht3blocked (by rw [ht3rip]; exact hcode2)
      (fun m hm => by
        have hb : (((inOutAdvT3 hw v).set .rdx ((inOutAdvT3 hw v).reg .rax)).next).buf = [] :=
          rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  have ht4 : (inOutAdvS5 hw v).threads 0 = some (inOutAdvT4 hw v) := by
    show (execSucc (inOutAdvS4 hw v) 0 (inOutAdvT4 hw v) (inOutAdvS4 hw v).mem).threads 0 =
      some (inOutAdvT4 hw v)
    rw [execSucc_threads]
    simp only [↓reduceIte]
  have ht4rip : (inOutAdvT4 hw v).rip = 3 := rfl
  have ht4done : (inOutAdvT4 hw v).done = false := ht3done
  have ht4blocked : (inOutAdvT4 hw v).blocked = false := ht3blocked
  have hstep5 : S.SStep img.code S.genericOs hw (inOutAdvS5 hw v) (.exec 0 3)
      (inOutAdvS6 hw v) :=
    step_movRI ht4 ht4done ht4blocked (by rw [ht4rip]; exact hcode3) pow64_pair.2
      (fun m hm => by
        have hb : (((inOutAdvT4 hw v).set .rax 1).next).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  have ht5 : (inOutAdvS6 hw v).threads 0 = some (inOutAdvT5 hw v) := by
    show (execSucc (inOutAdvS5 hw v) 0 (inOutAdvT5 hw v) (inOutAdvS5 hw v).mem).threads 0 =
      some (inOutAdvT5 hw v)
    rw [execSucc_threads]
    simp only [↓reduceIte]
  have ht5rip : (inOutAdvT5 hw v).rip = 4 := rfl
  have ht5rax : (inOutAdvT5 hw v).reg .rax = 1 := rfl
  have ht5done : (inOutAdvT5 hw v).done = false := ht4done
  have ht5blocked : (inOutAdvT5 hw v).blocked = false := ht4blocked
  have ht5buf : (inOutAdvT5 hw v).buf = [] := rfl
  have ht5rdx : (inOutAdvT5 hw v).reg .rdx = S.word v := by
    have h1 : (inOutAdvT5 hw v).reg .rdx = S.word (S.word v) := rfl
    rw [h1]
    simp only [S.word, Nat.mod_mod]
  have hargs0 : (inOutAdvT5 hw v).args.getD 0 0 = 0 := rfl
  have hargs1 : (inOutAdvT5 hw v).args.getD 1 0 = 0 := rfl
  have hargs2 : (inOutAdvT5 hw v).args.getD 2 0 = S.word v := ht5rdx
  have hargs4 : (inOutAdvT5 hw v).args.getD 4 0 = 0 := rfl
  have hstop5 : S.genericOs.stops ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args ≠
      some 0 := by
    intro hh
    rw [ht5rax] at hh
    change (none : Option Nat) = some 0 at hh
    cases hh
  have hspawn5 : (S.genericOs.spawn ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args).isSome →
      (inOutAdvT5 hw v).buf = [] ∧ ∀ j, ((inOutAdvS6 hw v).threads j).isNone →
        (∀ j', j' < j → ((inOutAdvS6 hw v).threads j').isSome) →
        0 = j ∧ j < 2 ^ 64 - 1 := by
    intro hh
    rw [ht5rax] at hh
    change false = true at hh
    cases hh
  have hstep6 : S.SStep img.code S.genericOs hw (inOutAdvS6 hw v)
      (.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args 0 []) (inOutAdvS7 hw v) :=
    step_call ht5 ht5done (by rw [ht5rip]; exact hcode4) hstop5 hspawn5
      (fun m hm => by
        rw [ht5buf]
        simp only [List.append_nil, List.length_nil]
        omega)
      (fun hh => by rw [ht5rax] at hh; cases hh)
      pow64_pair.1 (fun p hp => absurd hp List.not_mem_nil) (by
        rw [ht5rax]
        exact generic_answer_output_zero hargs0 hargs1 hargs4) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  exact ⟨hstep0, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6⟩

/-- Each gadget choice below `7` is a step from the state after the previous
    choices to its own second component. -/
theorem inOutChoice_valid_step {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    {v : Nat} (hv : v < 2 ^ 64) (n : Nat) (hn : n < 7) :
    ∃ e, (inOutChoice hw v n).1 = some e ∧
      S.SStep img.code S.genericOs hw (inOutStateAt hw v n) e (inOutChoice hw v n).2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ :=
    inOutAdv_steps hcode0 hcode1 hcode2 hcode3 hcode4 hv
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · exact ⟨S.SEv.exec 0 0, rfl, h0⟩
  · exact ⟨S.SEv.wait 0, rfl, h1⟩
  · exact ⟨S.SEv.offer 0 (inOutAdvT2.reg .rax), rfl, h2⟩
  · exact ⟨S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v [], rfl, h3⟩
  · exact ⟨S.SEv.exec 0 2, rfl, h4⟩
  · exact ⟨S.SEv.exec 0 3, rfl, h5⟩
  · exact ⟨S.SEv.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args 0 [], rfl, h6⟩
  · omega

/-- The blocked thread of the gadget asks question `0` to the generic host. -/
theorem inOutAdv_input0 {img : S.SImage} (hio : img.io = S.genericContract.io) :
    img.io.input (inOutAdvT2.reg .rax) inOutAdvT2.args = some 0 := by
  have ht2rax : inOutAdvT2.reg .rax = 0 := rfl
  rw [hio, ht2rax]
  rfl

/-- The output call of the gadget run is no input to the generic host. -/
theorem inOutAdv_input1 {img : S.SImage} {hw : S.SHw} {v : Nat}
    (hio : img.io = S.genericContract.io) :
    img.io.input ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args = none := by
  have ht5rax : (inOutAdvT5 hw v).reg .rax = 1 := rfl
  rw [hio, ht5rax]
  rfl

/-- No gadget choice draws: the only input call asks a question with no random
    weights. -/
theorem inOutChoice_draw_none {img : S.SImage} {hw : S.SHw} {v : Nat}
    (hio : img.io = S.genericContract.io)
    (hrandom : ∀ q, img.decl.random q = []) (i : Nat) :
    S.drawS img (inOutChoice hw v i) = none := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ 7 ≤ i by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · rfl
  · rfl
  · rfl
  · have hinput : img.io.input (inOutAdvT2.reg .rax) inOutAdvT2.args = some 0 :=
      inOutAdv_input0 hio
    have hchoice3 : (inOutChoice hw v 3).1 =
        some (S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args v []) := rfl
    simp only [S.drawS, hchoice3, hinput, hrandom 0, ↓reduceIte]
  · rfl
  · rfl
  · have hinput : img.io.input ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args = none :=
      inOutAdv_input1 hio
    have hchoice6 : (inOutChoice hw v 6).1 =
        some (S.SEv.call 0 ((inOutAdvT5 hw v).reg .rax) (inOutAdvT5 hw v).args 0 []) := rfl
    simp only [S.drawS, hchoice6, hinput]
  · rw [inOutChoice_ge7 i hge]
    rfl

/-- The view at level `0` of the `i`-th gadget choice is the same for answers
    `u` and `v`: the input answer is masked (question `0` is labelled `1`) and
    the output call shows neither its arguments nor a differing answer. -/
theorem inOutChoice_view {img : S.SImage} {hw : S.SHw}
    (hio : img.io = S.genericContract.io) (hql : img.decl.qlabel 0 = 1) (i u v : Nat) :
    S.viewS img 0 (inOutChoice hw u i).1 = S.viewS img 0 (inOutChoice hw v i).1 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ 7 ≤ i by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
  · rfl
  · rfl
  · rfl
  · have hmask : ∀ w : Nat,
        S.viewS img 0 (some (S.SEv.call 0 (inOutAdvT2.reg .rax) inOutAdvT2.args w [])) =
          some (S.SEv.call 0 0 [0] 0 []) := by
      intro w
      have hinput : img.io.input (inOutAdvT2.reg .rax) inOutAdvT2.args = some 0 :=
        inOutAdv_input0 hio
      have hcond : ¬ (decide ((1 : Nat) &&& 0 = 1) = true) := by
        simp only [decide_eq_true_eq]
        show ¬ ((0 : Nat) = 1)
        omega
      simp only [S.viewS, hinput, hql, Option.isNone_some, Bool.false_eq_true,
        Option.toList_some, ↓reduceIte, hcond, List.map_nil]
    exact (hmask u).trans (hmask v).symm
  · rfl
  · rfl
  · have hout : ∀ w : Nat,
        S.viewS img 0 (some (S.SEv.call 0 ((inOutAdvT5 hw w).reg .rax) (inOutAdvT5 hw w).args
          0 [])) = some (S.SEv.call 0 0 [] 0 []) := by
      intro w
      have hinput : img.io.input ((inOutAdvT5 hw w).reg .rax) (inOutAdvT5 hw w).args = none :=
        inOutAdv_input1 hio
      simp only [S.viewS, hinput, Option.isNone_none, ↓reduceIte]
    exact (hout u).trans (hout v).symm
  · rw [inOutChoice_ge7 i hge, inOutChoice_ge7 i hge]

end Gabbro.Core.Goal.M1.RefS
