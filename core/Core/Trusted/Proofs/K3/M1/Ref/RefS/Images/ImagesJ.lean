module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesH

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The concrete run of the input-to-output gadget: it receives the answer `1`
  at the input call and outputs it at the output call, so the output
  observation with payload `word 1` is seen at level `0`.
-/

/-- The concrete run of the gadget over any image with its code facts. -/
theorem inOut_concrete {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hann : ∀ a, img.ann a = none) (hio : img.io = S.genericContract.io) :
    ∃ tr, S.Runs img S.genericOs hw tr ∧
      ∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈ S.observations img hw 0 tr := by
  -- The concrete run receiving `1` and outputting it.
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have ht0all : ∀ j, (S.SState.start S.genericOs).threads j =
      if j = 0 then some t0 else none := fun j => start_thread j
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0
    thread_start_facts.2.1 thread_start_facts.2.2.1 (by
      rw [thread_start_facts.1]; exact hcode0) (by omega)
    (fun m hm => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]; simp only [List.length_nil]; omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t1 : S.Thread := (t0.set .rax 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]; simp only [↓reduceIte]
  have ht1rip : t1.rip = 1 := rfl
  have ht1rax : t1.reg .rax = 0 := rfl
  have ht1done : t1.done = false := thread_start_facts.2.1
  have ht1blocked : t1.blocked = false := thread_start_facts.2.2.1
  have ht1buf : t1.buf = [] := rfl
  have hblocks1 : S.genericOs.blocks (t1.reg .rax) t1.args = true := by
    rw [ht1rax]; rfl
  have hstep1 : S.SStep img.code S.genericOs hw s1
      (.wait 0)
      ⟨fun j => if j = 0 then some { t1 with blocked := true } else s1.threads j, s1.mem,
        s1.durable, s1.stale, s1.starts, s1.quot, s1.flushing, s1.mapped, s1.offer, s1.hist, s1.stopping⟩ :=
    S.SStep.wait ht1 ht1done (by rw [ht1rip]; exact hcode1) hblocks1 ht1blocked (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t2 : S.Thread := { t1 with blocked := true } with ht2def
  set s2 : S.SState := ⟨fun j => if j = 0 then some t2 else s1.threads j, s1.mem, s1.durable,
    s1.stale, s1.starts, s1.quot, s1.flushing, s1.mapped, s1.offer, s1.hist, s1.stopping⟩ with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def]; simp only [↓reduceIte]
  have ht2rip : t2.rip = 1 := rfl
  have ht2rax : t2.reg .rax = 0 := rfl
  have ht2done : t2.done = false := ht1done
  have ht2blocked : t2.blocked = true := rfl
  have ht2buf : t2.buf = [] := rfl
  have hblocks2 : S.genericOs.blocks (t2.reg .rax) t2.args = true := by
    rw [ht2rax]; rfl
  have hstep2 : S.SStep img.code S.genericOs hw s2
      (.offer 0 (t2.reg .rax)) { s2 with offer := (0, t2.reg .rax) :: s2.offer } :=
    S.SStep.outsideOffer ht2 ht2done (by rw [ht2rip]; exact hcode1) hblocks2 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s3 : S.SState := { s2 with offer := (0, t2.reg .rax) :: s2.offer } with hs3def
  have ht3 : s3.threads 0 = some t2 := ht2
  have hstop2 : S.genericOs.stops (t2.reg .rax) t2.args ≠ some 0 := by
    intro hh
    rw [ht2rax] at hh
    change (none : Option Nat) = some 0 at hh
    cases hh
  have hspawn2 : (S.genericOs.spawn (t2.reg .rax) t2.args).isSome →
      t2.buf = [] ∧ ∀ j, (s3.threads j).isNone → (∀ j', j' < j → (s3.threads j').isSome) →
        1 = j ∧ j < 2 ^ 64 - 1 := by
    intro hh
    rw [ht2rax] at hh
    change false = true at hh
    cases hh
  have hstep3 := step_call (os := S.genericOs) (hw := hw) ht3 ht2done (by
    rw [ht2rip]; exact hcode1) hstop2 hspawn2
    (fun m hm => by
      rw [ht2buf]; simp only [List.append_nil, List.length_nil]; omega)
    (fun _ => ⟨ht2blocked, List.mem_cons_self⟩)
    pow64_pair.2 (fun p hp => absurd hp List.not_mem_nil) (by
      rw [ht2rax]; exact generic_answer_input pow64_pair.2) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set tc : S.Thread := { t2 with
    reg := fun q => S.word (S.genericOs.callRegs (t2.reg .rax) t2.args t2.reg t2.flags q),
    flags := S.genericOs.callFlags (t2.reg .rax) t2.args t2.reg t2.flags } with htcdef
  set t3 : S.Thread := { (((tc.set .rax 1).set .rcx (hw.retAddr (t2.rip + 1))).set .r11
      (hw.rflags t2.flags)).next with
    buf := t2.buf ++ [], done := S.genericOs.exits (t2.reg .rax), blocked := false } with ht3def
  set s4 := S.callState S.genericOs hw s3 0 t2 1 [] with hs4def
  have ht3s : s4.threads 0 = some t3 := rfl
  have ht3rip : t3.rip = 2 := rfl
  have ht3rax : t3.reg .rax = 1 := rfl
  have ht3rdx : t3.reg .rdx = 0 := rfl
  have ht3rdi : t3.reg .rdi = 0 := rfl
  have ht3done : t3.done = false := rfl
  have ht3blocked : t3.blocked = false := rfl
  have ht3buf : t3.buf = [] := rfl
  have hstep4 := step_movRR (os := S.genericOs) (hw := hw) ht3s ht3done ht3blocked (by
    rw [ht3rip]; exact hcode2)
    (fun m hm => by
      have hb : ((t3.set .rdx (t3.reg .rax)).next).buf = [] := rfl
      rw [hb]; simp only [List.length_nil]; omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t4 : S.Thread := (t3.set .rdx (t3.reg .rax)).next with ht4def
  set s5 := execSucc s4 0 t4 s4.mem with hs5def
  have ht4 : s5.threads 0 = some t4 := by
    rw [hs5def, execSucc_threads]; simp only [↓reduceIte]
  have ht4rip : t4.rip = 3 := rfl
  have ht4rdx : t4.reg .rdx = 1 := rfl
  have ht4rdi : t4.reg .rdi = 0 := rfl
  have ht4done : t4.done = false := ht3done
  have ht4blocked : t4.blocked = false := ht3blocked
  have ht4buf : t4.buf = [] := rfl
  have hstep5 := step_movRI (os := S.genericOs) (hw := hw) ht4 ht4done ht4blocked (by
    rw [ht4rip]; exact hcode3) pow64_pair.2
    (fun m hm => by
      have hb : ((t4.set .rax 1).next).buf = [] := rfl
      rw [hb]; simp only [List.length_nil]; omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set t5 : S.Thread := (t4.set .rax 1).next with ht5def
  set s6 := execSucc s5 0 t5 s5.mem with hs6def
  have ht5 : s6.threads 0 = some t5 := by
    rw [hs6def, execSucc_threads]; simp only [↓reduceIte]
  have ht5rip : t5.rip = 4 := rfl
  have ht5rax : t5.reg .rax = 1 := rfl
  have ht5rdx : t5.reg .rdx = 1 := rfl
  have ht5rdi : t5.reg .rdi = 0 := rfl
  have ht5r8 : t5.reg .r8 = 0 := rfl
  have ht5done : t5.done = false := ht4done
  have ht5blocked : t5.blocked = false := ht4blocked
  have ht5buf : t5.buf = [] := rfl
  have hargs0 : t5.args.getD 0 0 = 0 := ht5rdi
  have ht5rsi : t5.reg .rsi = 0 := rfl
  have hargs1 : t5.args.getD 1 0 = 0 := ht5rsi
  have hargs2 : t5.args.getD 2 0 = S.word 1 := ht5rdx
  have hargs4 : t5.args.getD 4 0 = 0 := ht5r8
  have hstop5 : S.genericOs.stops (t5.reg .rax) t5.args ≠ some 0 := by
    intro hh
    rw [ht5rax] at hh
    change (none : Option Nat) = some 0 at hh
    cases hh
  have hspawn5 : (S.genericOs.spawn (t5.reg .rax) t5.args).isSome →
      t5.buf = [] ∧ ∀ j, (s6.threads j).isNone → (∀ j', j' < j → (s6.threads j').isSome) →
        0 = j ∧ j < 2 ^ 64 - 1 := by
    intro hh
    rw [ht5rax] at hh
    change false = true at hh
    cases hh
  have hstep6 := step_call (os := S.genericOs) (hw := hw) ht5 ht5done (by
    rw [ht5rip]; exact hcode4) hstop5 hspawn5
    (fun m hm => by
      rw [ht5buf]; simp only [List.append_nil, List.length_nil]; omega)
    (fun hh => by rw [ht5rax] at hh; cases hh)
    pow64_pair.1 (fun p hp => absurd hp List.not_mem_nil) (by
      rw [ht5rax]; exact generic_answer_output_zero hargs0 hargs1 hargs4) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s7 := S.callState S.genericOs hw s6 0 t5 0 [] with hs7def
  set tr : S.STrace := [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.wait 0),
    (s2, S.SEv.offer 0 (t2.reg .rax)), (s3, S.SEv.call 0 (t2.reg .rax) t2.args 1 []),
    (s4, S.SEv.exec 0 2), (s5, S.SEv.exec 0 3),
    (s6, S.SEv.call 0 (t5.reg .rax) t5.args 0 [])] with htrdef
  have hrun : S.SRun img S.genericOs hw
      (S.SState.start S.genericOs) tr s7 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.cons hstep3
      (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.cons hstep6 (S.SRun.nil _)))))))
  have hruns : S.Runs img S.genericOs hw tr :=
    ⟨⟨s7, hrun⟩, outsideKeeps_none (fun p hp => by
      rw [htrdef] at hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)⟩
  -- The output observation of the concrete run.
  set outObs : S.SObs := S.SObs.out 0 0 (S.word 1)
    (S.sentBytes img s6 0 1 t5.args)
    (((List.range 6).filter fun m => (tr.thread m).isSome).length) with houtdef
  have htr6 : tr[6]? = some (s6, S.SEv.call 0 (t5.reg .rax) t5.args 0 []) := rfl
  have hop6 : tr.op img 6 = none := by
    have hann4 : img.ann 4 = none := hann 4
    simp only [S.STrace.op, htr6, ht5, ht5rip, hann4, Option.bind_some, Option.map_none]
  have houtObs : outObs ∈ S.observations img hw 0 tr := by
    apply List.mem_flatMap.mpr
    refine ⟨6, List.mem_range.mpr (by rw [htrdef]; simp only [List.length_cons, List.length_nil]; omega), ?_⟩
    have hout1 : S.genericContract.io.output 1 t5.args =
        some (t5.args.getD 0 0, t5.args.getD 1 0, t5.args.getD 2 0) := rfl
    have hin1 : S.genericContract.io.input 1 t5.args = none := rfl
    have hch : t5.args.getD 0 0 &&& 0 = t5.args.getD 0 0 := by
      rw [hargs0]; rfl
    have hopneg : ¬ (tr.op img 6 =
          some S.SOpV.released ∧
        ∃ c, tr.ctx img 6 0 = some c ∧
          img.decl.release c
            (t5.args.getD 0 0) = true) :=
      fun hh => by rw [hop6] at hh; cases hh.1
    show outObs ∈ _
    simp only [htr6, ht5rax, hio, hout1, hin1, if_pos hch, if_neg hopneg, List.mem_append,
      List.mem_singleton]
    rw [hargs0, hargs1, hargs2]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
  exact ⟨tr, hruns, ⟨_, _, houtObs⟩⟩

end Gabbro.Core.Goal.M1.RefS
