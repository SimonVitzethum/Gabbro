module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesH
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuters (NV:235, indices `0` and `1`): `Secure` at level `0`,
  timed and untimed, against the input-to-output gadget of `ImagesG`/`ImagesH`
  over the header that labels question `0` with `1`. The concrete run receives
  the answer `1` and outputs it; every run standing for it must zero that
  answer, so its output payload differs from the observed one.
-/

/-- An image whose every instruction is unmarked marks no step of any trace. -/
theorem op_ne_released_of_ann_none {img : S.SImage} (hann : ∀ a, img.ann a = none)
    {tr : S.STrace} {i : Nat} : tr.op img i ≠ some S.SOpV.released := by
  intro hi
  cases htr : tr[i]? with
  | none =>
      simp only [S.STrace.op, htr] at hi
      cases hi
  | some x =>
      obtain ⟨st, e⟩ := x
      cases e with
      | exec k rip =>
          simp only [S.STrace.op, htr, hann] at hi
          cases hi
      | call k n args r ps =>
          cases hth : st.threads k <;>
            simp only [S.STrace.op, htr, hth, hann, Option.bind_none, Option.map_none,
              Option.bind_some, Option.map_some] at hi <;>
            cases hi
      | drain k p => simp only [S.STrace.op, htr] at hi; cases hi
      | flush k a => simp only [S.STrace.op, htr] at hi; cases hi
      | evict w => simp only [S.STrace.op, htr] at hi; cases hi
      | crash => simp only [S.STrace.op, htr] at hi; cases hi
      | fault a v => simp only [S.STrace.op, htr] at hi; cases hi
      | glitch k r v => simp only [S.STrace.op, htr] at hi; cases hi
      | spec k sc obs => simp only [S.STrace.op, htr] at hi; cases hi
      | outside party a v => simp only [S.STrace.op, htr] at hi; cases hi
      | outsideRead party a => simp only [S.STrace.op, htr] at hi; cases hi
      | sampled src v => simp only [S.STrace.op, htr] at hi; cases hi
      | trap k => simp only [S.STrace.op, htr] at hi; cases hi
      | flushDone k a => simp only [S.STrace.op, htr] at hi; cases hi
      | wait k => simp only [S.STrace.op, htr] at hi; cases hi
      | offer k n => simp only [S.STrace.op, htr] at hi; cases hi

/-- The declarations of the labelled header are printable, and the tagged text
    adds no device, operating-system or durable line. -/
theorem label_tag_facts {n : Nat} :
    (∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), DeclPrintable d) ∧
    (∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps) ∧
    (∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), ∀ m, d ≠ DeclLine.os m) ∧
    (∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), ∀ b m,
      d ≠ DeclLine.durable b m) ∧
    (∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  · intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  · intro d hd m h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  · intro d hd b m h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  · intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h

/-- The gadget template of the `Secure` refuters. -/
def inOutTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rax 0, none), (S.SInstr.syscall, none),
    (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rax 1, none),
    (S.SInstr.syscall, none)]

/-- The concrete run of the labelled gadget: it receives `1` and outputs it,
    and the output observation with payload `word 1` is seen at level `0`. -/
theorem ref235_secure_run {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {n : Nat} (hn : n < 2 ^ 64)
    (hforms : M.srules.forms (rText [.label 0 1, .switch n n]) =
      [rText [.label 0 1, .switch n n]])
    (hT : M.srules.template (rText [.label 0 1, .switch n n]) = inOutTemplate) :
    ∃ hw tr, M.hwOkS (rText [.label 0 1, .switch n n]) hw ∧ hw.crashes = false ∧
      hw.faults = false ∧ hw.cpuFaults = false ∧ hw.sampling = false ∧
      hw.specFollowsCode = true ∧ hw.bufLimit = some 0 ∧ hw.doit = true ∧
      hw.fixedFreq = true ∧ hw.valPrefetch = false ∧
      S.Runs (M.simage (rText [.label 0 1, .switch n n])) S.genericOs hw tr ∧
      (∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈
        S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr) ∧
      (M.simage (rText [.label 0 1, .switch n n])).io = S.genericContract.io ∧
      (M.simage (rText [.label 0 1, .switch n n])).decl.qlabel 0 = 1 ∧
      (∀ a, (M.simage (rText [.label 0 1, .switch n n])).ann a = none) ∧
      (M.simage (rText [.label 0 1, .switch n n])).code 0 = some (.movRI .rax 0) ∧
      (M.simage (rText [.label 0 1, .switch n n])).code 1 = some .syscall ∧
      (M.simage (rText [.label 0 1, .switch n n])).code 2 = some (.movRR .rdx .rax) ∧
      (M.simage (rText [.label 0 1, .switch n n])).code 3 = some (.movRI .rax 1) ∧
      (M.simage (rText [.label 0 1, .switch n n])).code 4 = some .syscall ∧
      ∀ a, 5 ≤ a → (M.simage (rText [.label 0 1, .switch n n])).code a = none := by
  obtain ⟨hprint, hdev, hos, hdur, hentry⟩ := label_tag_facts (n := n)
  have hprintLabel : ∀ d ∈ ([.label 0 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact hprint _ List.mem_cons_self
  have hrowsText : rowsOfText (rText [.label 0 1, .switch n n]) = [] := by
    show rowsOfText (printTextOf [.label 0 1, .switch n n] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaultsNone : (Decl.ofText (rText [.label 0 1, .switch n n])).faults = none := by
    show (Decl.ofText (printTextOf [.label 0 1, .switch n n] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.label 0 1, .switch n n]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaultsNone, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, hcrashes, hfaults, hbufLim, hcpu, hsamp, -, hspec, hdoit, hfixed, hvalpref, -,
    -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) hrows
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [inOutTemplate, List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  have hcodeOf : ∀ a, (M.simage (rText [.label 0 1, .switch n n])).code a =
      (inOutTemplate[a]?).map Prod.fst := fun a => (image_code_of hforms hT a).1
  have hcode0 : (M.simage (rText [.label 0 1, .switch n n])).code 0 =
      some (.movRI .rax 0) := by
    rw [hcodeOf]
    simp only [inOutTemplate, List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.label 0 1, .switch n n])).code 1 = some .syscall := by
    rw [hcodeOf]
    simp only [inOutTemplate, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode2 : (M.simage (rText [.label 0 1, .switch n n])).code 2 =
      some (.movRR .rdx .rax) := by
    rw [hcodeOf]
    simp only [inOutTemplate, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode3 : (M.simage (rText [.label 0 1, .switch n n])).code 3 =
      some (.movRI .rax 1) := by
    rw [hcodeOf]
    simp only [inOutTemplate, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode4 : (M.simage (rText [.label 0 1, .switch n n])).code 4 = some .syscall := by
    rw [hcodeOf]
    simp only [inOutTemplate, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode5 : ∀ a, 5 ≤ a → (M.simage (rText [.label 0 1, .switch n n])).code a = none := by
    intro a ha
    rw [hcodeOf, List.getElem?_eq_none_iff.mpr (by
      simp only [inOutTemplate, List.length_cons, List.length_nil]; omega)]
    simp only [Option.map_none]
  have hann : ∀ a, (M.simage (rText [.label 0 1, .switch n n])).ann a = none := by
    have hmem2 : ∀ q ∈ inOutTemplate, q.2 = none := by
      intro q hq
      simp only [inOutTemplate, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
    intro a
    rw [(image_code_of hforms hT a).2]
    cases h : inOutTemplate[a]? with
    | none => simp only [h, Option.bind_none]
    | some q =>
        have hq : q ∈ inOutTemplate := List.mem_of_getElem? h
        simp only [h, Option.bind_some, hmem2 q hq]
  have hio : (M.simage (rText [.label 0 1, .switch n n])).io = S.genericContract.io := by
    show (M.scontract (rText [.label 0 1, .switch n n])).io = S.genericContract.io
    rw [rText_scontract hprint hos hdur]
  have hql : (M.simage (rText [.label 0 1, .switch n n])).decl.qlabel 0 = 1 := by
    show labelOfText (rText ([.label 0 1] ++ [.switch n n])) 0 = 1
    rw [labelOfText_append_switch hprintLabel n]
    show labelOfText (printTextOf [.label 0 1] [p0Send]) 0 = 1
    rw [labelOfText_printTextOf hprintLabel rText_textOk (rText_ne _) 0]
    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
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
      rw [hb]; simp only [List.length_nil]; omega)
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
  have hstep1 : S.SStep (M.simage (rText [.label 0 1, .switch n n])).code S.genericOs hw s1
      (.wait 0)
      ⟨fun j => if j = 0 then some { t1 with blocked := true } else s1.threads j, s1.mem,
        s1.durable, s1.stale, s1.starts, s1.quot, s1.flushing, s1.mapped, s1.offer⟩ :=
    S.SStep.wait ht1 ht1done (by rw [ht1rip]; exact hcode1) hblocks1 ht1blocked
  set t2 : S.Thread := { t1 with blocked := true } with ht2def
  set s2 : S.SState := ⟨fun j => if j = 0 then some t2 else s1.threads j, s1.mem, s1.durable,
    s1.stale, s1.starts, s1.quot, s1.flushing, s1.mapped, s1.offer⟩ with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def]; simp only [↓reduceIte]
  have ht2rip : t2.rip = 1 := rfl
  have ht2rax : t2.reg .rax = 0 := rfl
  have ht2done : t2.done = false := ht1done
  have ht2blocked : t2.blocked = true := rfl
  have ht2buf : t2.buf = [] := rfl
  have hblocks2 : S.genericOs.blocks (t2.reg .rax) t2.args = true := by
    rw [ht2rax]; rfl
  have hstep2 : S.SStep (M.simage (rText [.label 0 1, .switch n n])).code S.genericOs hw s2
      (.offer 0 (t2.reg .rax)) { s2 with offer := (0, t2.reg .rax) :: s2.offer } :=
    S.SStep.outsideOffer ht2 ht2done (by rw [ht2rip]; exact hcode1) hblocks2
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
      rw [ht2rax]; exact generic_answer_input pow64_pair.2)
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
      rw [hb]; simp only [List.length_nil]; omega)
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
      rw [hb]; simp only [List.length_nil]; omega)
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
      rw [ht5rax]; exact generic_answer_output_zero hargs0 hargs1 hargs4)
  set s7 := S.callState S.genericOs hw s6 0 t5 0 [] with hs7def
  set tr : S.STrace := [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.wait 0),
    (s2, S.SEv.offer 0 (t2.reg .rax)), (s3, S.SEv.call 0 (t2.reg .rax) t2.args 1 []),
    (s4, S.SEv.exec 0 2), (s5, S.SEv.exec 0 3),
    (s6, S.SEv.call 0 (t5.reg .rax) t5.args 0 [])] with htrdef
  have hrun : S.SRun (M.simage (rText [.label 0 1, .switch n n])) S.genericOs hw
      (S.SState.start S.genericOs) tr s7 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.cons hstep3
      (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.cons hstep6 (S.SRun.nil _)))))))
  have hruns : S.Runs (M.simage (rText [.label 0 1, .switch n n])) S.genericOs hw tr :=
    ⟨⟨s7, hrun⟩, outsideKeeps_none (fun p hp => by
      rw [htrdef] at hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)⟩
  -- The output observation of the concrete run.
  set outObs : S.SObs := S.SObs.out 0 0 (S.word 1)
    (S.sentBytes (M.simage (rText [.label 0 1, .switch n n])) s6 0 1 t5.args)
    (((List.range 6).filter fun m => (tr.thread m).isSome).length) with houtdef
  have htr6 : tr[6]? = some (s6, S.SEv.call 0 (t5.reg .rax) t5.args 0 []) := rfl
  have hop6 : tr.op (M.simage (rText [.label 0 1, .switch n n])) 6 = none := by
    have hann4 : (M.simage (rText [.label 0 1, .switch n n])).ann 4 = none := hann 4
    simp only [S.STrace.op, htr6, ht5, ht5rip, hann4]
  have houtObs : outObs ∈ S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr := by
    apply List.mem_flatMap.mpr
    refine ⟨6, List.mem_range.mpr (by rw [htrdef]; simp only [List.length_cons,
      List.length_nil]), ?_⟩
    have hout1 : S.genericContract.io.output 1 t5.args =
        some (t5.args.getD 0 0, t5.args.getD 1 0, t5.args.getD 2 0) := rfl
    have hin1 : S.genericContract.io.input 1 t5.args = none := rfl
    have hch : t5.args.getD 0 0 &&& 0 = t5.args.getD 0 0 := by
      rw [hargs0]
    have hopneg : ¬ (tr.op (M.simage (rText [.label 0 1, .switch n n])) 6 =
          some S.SOpV.released ∧
        ∃ c, tr.ctx (M.simage (rText [.label 0 1, .switch n n])) 6 0 = some c ∧
          (M.simage (rText [.label 0 1, .switch n n])).decl.release c
            (t5.args.getD 0 0) = true) :=
      fun hh => by rw [hop6] at hh; cases hh.1
    show outObs ∈ _
    simp only [htr6, hio, hout1, hin1, if_pos hch, if_neg hopneg, List.mem_append,
      List.mem_singleton]
    rw [hargs0, hargs1, hargs2, ht5rax]
    exact Or.inl rfl
  exact ⟨hw, tr, hhw, hcrashes, hfaults, hcpu, hsamp, hspec, hbufLim, hdoit, hfixed,
    hvalpref, hruns, ⟨_, _, houtObs⟩, hio, hql, hann, hcode0, hcode1, hcode2, hcode3, hcode4,
    hcode5⟩

/-- NV:235 indices `0`/`1` auxiliary (`Secure` at level `0`): the concrete run
    of the gadget receives `1` and outputs it, so no run standing for it at
    level `0` (whose answer to the question labelled `1` is zero) can show the
    same observation, timed or untimed. -/
theorem ref235_secure_aux {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {n : Nat} (hn : n < 2 ^ 64)
    (hforms : M.srules.forms (rText [.label 0 1, .switch n n]) =
      [rText [.label 0 1, .switch n n]])
    (hT : M.srules.template (rText [.label 0 1, .switch n n]) = inOutTemplate)
    {timed : Bool} :
    ∃ hw, M.hwOkS (rText [.label 0 1, .switch n n]) hw ∧
      ¬ S.Secure (M.simage (rText [.label 0 1, .switch n n])) S.genericOs hw 0 timed := by
  obtain ⟨hw, tr, hhw, hcrashes, hfaults, hcpu, hsamp, hspec, -, hdoit, hfixed, hvalpref,
    hruns, ⟨b, t, houtObs⟩, hio, hql, hann, hcode0, hcode1, hcode2, hcode3, hcode4,
    hcode5⟩ := ref235_secure_run hE hn hforms hT
  refine ⟨hw, hhw, ?_⟩
  intro hsec
  obtain ⟨tr', hrun', -, hzeros, -, -, -, -, hobs⟩ := hsec tr hruns
  obtain ⟨s', hrun's⟩ := hrun'.1
  have hrel' : ∀ i, tr'.op (M.simage (rText [.label 0 1, .switch n n])) i ≠
      some S.SOpV.released :=
    fun i => op_ne_released_of_ann_none hann
  have hinOut0 : InOutState (S.SState.start S.genericOs) none :=
    ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags,
      fun j => start_thread j, Or.inl ⟨thread_start_facts.1, start_reg .rax, start_reg .rdx,
        start_reg .rdi, thread_start_facts.2.2.1, thread_start_facts.2.2.2.1, rfl⟩⟩
  have hfinish : ∀ {b' t' : Nat},
      S.SObs.out 0 0 (S.word 1) b' t' ∈
        S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr' → False := by
    intro b' t' ho'
    obtain ⟨i, st, k, args, r, ps, htr'i, hpay⟩ := observations_out hio hrel' ho'
    obtain ⟨-, -, hfactout, -⟩ := inOut_inv hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
      hcrashes hfaults hcpu hsamp hspec hrun's hinOut0
    obtain ⟨-, r', hgetD, hdisj⟩ := hfactout i st k args r ps htr'i
    rcases hdisj with hseen | ⟨i', st', args', -, hi'eq, hget0⟩
    · cases hseen
    · have hmem0 := inputs_mem_of_call hio hql hi'eq hget0
      have hz : r' = 0 := (hzeros _ hmem0).1
      rw [hz, hpay] at hgetD
      have hw0 : S.word 0 = 0 := rfl
      have hw1 : S.word 1 = 1 := rfl
      rw [hw0, hw1] at hgetD
      omega
  cases timed with
  | false =>
      change ((S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr').filter
          (! ·.micro)).map S.SObs.untimed =
        ((S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr).filter
          (! ·.micro)).map S.SObs.untimed at hobs
      have hmem : (S.SObs.out 0 0 (S.word 1) b t).untimed ∈
          ((S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr).filter
            (! ·.micro)).map S.SObs.untimed :=
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨houtObs, rfl⟩, rfl⟩
      rw [← hobs] at hmem
      obtain ⟨o', hmem', ho'⟩ := List.mem_map.mp hmem
      obtain ⟨ho'obs, -⟩ := List.mem_filter.mp hmem'
      cases o' with
      | out ch q v b' t' =>
          simp only [S.SObs.untimed, S.SObs.out.injEq] at ho'
          obtain ⟨rfl, rfl, rfl, -, -⟩ := ho'
          exact hfinish ho'obs
      | load k a v t => simp only [S.SObs.untimed] at ho'; cases ho'
      | ask q t => simp only [S.SObs.untimed] at ho'; cases ho'
      | give party b' n t => simp only [S.SObs.untimed] at ho'; cases ho'
      | store a v t => simp only [S.SObs.untimed] at ho'; cases ho'
      | touch l t => simp only [S.SObs.untimed] at ho'; cases ho'
      | aluOp a b' t => simp only [S.SObs.untimed] at ho'; cases ho'
      | valOp a b' t => simp only [S.SObs.untimed] at ho'; cases ho'
      | branch r b' t => simp only [S.SObs.untimed] at ho'; cases ho'
      | divOp a b' t => simp only [S.SObs.untimed] at ho'; cases ho'
      | call n a t => simp only [S.SObs.untimed] at ho'; cases ho'
      | hostRead a v t => simp only [S.SObs.untimed] at ho'; cases ho'
      | sampledVal v t => simp only [S.SObs.untimed] at ho'; cases ho'
      | trap t => simp only [S.SObs.untimed] at ho'; cases ho'
      | hashOp a b' t => simp only [S.SObs.untimed] at ho'; cases ho'
      | partyLoad p a v t => simp only [S.SObs.untimed] at ho'; cases ho'
  | true =>
      change S.observe (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr' =
        S.observe (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr at hobs
      have hmem : S.SObs.out 0 0 (S.word 1) b t ∈
          S.observe (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr :=
        List.mem_filter.mpr ⟨houtObs, by
          simp only [hdoit, hsamp, hfixed, hvalpref]⟩
      rw [← hobs] at hmem
      exact hfinish (List.mem_filter.mp hmem).1

/-- NV:235 index `0` (`Secure` untimed): the labelled gadget at level `0`. -/
theorem ref235_0 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.label 0 1, .switch 20000 20000]) = false)
    (hforms : M.srules.forms (rText [.label 0 1, .switch 20000 20000]) =
      [rText [.label 0 1, .switch 20000 20000]])
    (hT : M.srules.template (rText [.label 0 1, .switch 20000 20000]) = inOutTemplate) :
    ∃ os hw, ¬ M.accepts (rText [.label 0 1, .switch 20000 20000]) ∧
      WellFormedText (rText [.label 0 1, .switch 20000 20000]) ∧
      M.hwOkS (rText [.label 0 1, .switch 20000 20000]) hw ∧
      S.OsOk (M.scontract (rText [.label 0 1, .switch 20000 20000])) os ∧
      ¬ (sImageList (M.simage (rText [.label 0 1, .switch 20000 20000])) os hw).getD 0 True := by
  obtain ⟨hprint, -, hos, hdur, hentry⟩ := label_tag_facts (n := 20000)
  obtain ⟨hw, hhw, hnot⟩ := ref235_secure_aux hE (by omega) hforms hT (timed := false)
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, rText_wellFormed hprint
    (declsWF_switch_append (ds := [.label 0 1]) (n := 20000) hprint hentry (by omega) declsWF_label)
    (rText_entries hprint hentry), hhw, rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  exact hnot (hget 0)

/-- NV:235 index `1` (`Secure` timed): the labelled gadget at level `0`. -/
theorem ref235_1 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.label 0 1, .switch 20001 20001]) = false)
    (hforms : M.srules.forms (rText [.label 0 1, .switch 20001 20001]) =
      [rText [.label 0 1, .switch 20001 20001]])
    (hT : M.srules.template (rText [.label 0 1, .switch 20001 20001]) = inOutTemplate) :
    ∃ os hw, ¬ M.accepts (rText [.label 0 1, .switch 20001 20001]) ∧
      WellFormedText (rText [.label 0 1, .switch 20001 20001]) ∧
      M.hwOkS (rText [.label 0 1, .switch 20001 20001]) hw ∧
      S.OsOk (M.scontract (rText [.label 0 1, .switch 20001 20001])) os ∧
      ¬ (sImageList (M.simage (rText [.label 0 1, .switch 20001 20001])) os hw).getD 1 True := by
  obtain ⟨hprint, -, hos, hdur, hentry⟩ := label_tag_facts (n := 20001)
  obtain ⟨hw, hhw, hnot⟩ := ref235_secure_aux hE (by omega) hforms hT (timed := true)
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, rText_wellFormed hprint
    (declsWF_switch_append (ds := [.label 0 1]) (n := 20001) hprint hentry (by omega) declsWF_label)
    (rText_entries hprint hentry), hhw, rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  exact hnot (hget 0)

end Gabbro.Core.Goal.M1.RefS
