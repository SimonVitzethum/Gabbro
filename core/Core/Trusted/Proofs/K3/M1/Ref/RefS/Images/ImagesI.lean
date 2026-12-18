module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesH
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesJ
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
      | stopNow j k => simp only [S.STrace.op, htr] at hi; cases hi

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

/-- The io classification of an image is that of its contract. -/
theorem simage_io_of_scontract {M : CodeModel} {p : String}
    (h : M.scontract p = S.genericContract) :
    (M.simage p).io = S.genericContract.io := by
  simp only [CodeModel.simage, S.Rules.image, h]

/-- The question label of the tagged labelled text is the declared one. -/
theorem label_simage_qlabel {M : CodeModel} {n : Nat}
    (hprint : ∀ d ∈ ([.label 0 1] : List DeclLine), DeclPrintable d) :
    (M.simage (rText ([.label 0 1] ++ [.switch n n]))).decl.qlabel 0 = 1 := by
  simp only [CodeModel.simage, S.Rules.image, CodeModel.sdeclOf, Decl.ofText,
    labelOfText_append_switch hprint n]
  show labelOfText (printTextOf [.label 0 1] [p0Send]) 0 = 1
  rw [labelOfText_printTextOf hprint rText_textOk (rText_ne _) 0]
  simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]

/-- The hardware and image facts of the labelled gadget text. -/
theorem ref235_secure_setup {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {n : Nat} (hn : n < 2 ^ 64)
    (hforms : M.srules.forms (rText [.label 0 1, .switch n n]) =
      [rText [.label 0 1, .switch n n]])
    (hT : M.srules.template (rText [.label 0 1, .switch n n]) = inOutTemplate) :
    ∃ hw, M.hwOkS (rText [.label 0 1, .switch n n]) hw ∧ hw.crashes = false ∧
      hw.faults = false ∧ hw.cpuFaults = false ∧ hw.sampling = false ∧
      hw.specFollowsCode = true ∧ hw.bufLimit = some 0 ∧ hw.doit = true ∧
      hw.fixedFreq = true ∧ hw.valPrefetch = false ∧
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
  have hio : (M.simage (rText [.label 0 1, .switch n n])).io = S.genericContract.io :=
    simage_io_of_scontract (rText_scontract hprint hos hdur)
  have hql : (M.simage (rText [.label 0 1, .switch n n])).decl.qlabel 0 = 1 :=
    label_simage_qlabel hprintLabel
  exact ⟨hw, hhw, hcrashes, hfaults, hcpu, hsamp, hspec, hbufLim, hdoit, hfixed,
    hvalpref, hio, hql, hann, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5⟩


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
  obtain ⟨hw, hhw, hcrashes, hfaults, hcpu, hsamp, hspec, -, hdoit, hfixed, hvalpref,
    hio, hql, hann, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5⟩ :=
    ref235_secure_setup hE hn hforms hT
  obtain ⟨tr, hruns, ⟨b, t, houtObs⟩⟩ := inOut_concrete hcode0 hcode1 hcode2 hcode3 hcode4
    hann hio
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
  have hfinish : ∀ {b' : List Nat} {t' : Nat},
      S.SObs.out 0 0 (S.word 1) b' t' ∈
        S.observations (M.simage (rText [.label 0 1, .switch n n])) hw 0 tr' → False := by
    intro b' t' ho'
    obtain ⟨i, st, k, args, r, ps, htr'i, hpay⟩ := observations_out hio hrel' ho'
    obtain ⟨-, -, hfactout, -⟩ := inOut_inv hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
      hcrashes hfaults hcpu hsamp hspec hrun's hinOut0 rfl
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
          rw [hdoit, hsamp, hfixed, hvalpref]; rfl⟩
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

/-- The gadget template of the `Portable` refuter: set the address, set the
    value `7`, exchange it into memory at `60`, load it back, loop. -/
def port6Template : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rbx 60, none), (S.SInstr.movRI .rax 7, none),
    (S.SInstr.xchg ⟨.rbx, 0⟩ .rax, none), (S.SInstr.load .rdx ⟨.rbx, 0⟩, none),
    (S.SInstr.jmp 4, none)]
/-- The phase of the single thread of the exchange gadget on detecting
    hardware: before the exchange (at `rip` `0`, `1` or `2`), or trapped at
    the exchange (`done` at `rip` `2`). -/
def Port6Phase (t : S.Thread) : Prop :=
  (t.rip = 0 ∧ t.reg .rbx = 0 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.buf = [] ∧
    t.done = false) ∨
  (t.rip = 1 ∧ t.reg .rbx = 60 ∧ t.reg .rax = 0 ∧ t.reg .rdx = 0 ∧ t.buf = [] ∧
    t.done = false) ∨
  (t.rip = 2 ∧ t.reg .rbx = 60 ∧ t.reg .rax = 7 ∧ t.reg .rdx = 0 ∧ t.buf = [] ∧
    t.done = false) ∨
  (t.done = true ∧ t.rip = 2 ∧ t.buf = [])
/-- The single-thread state of the exchange gadget: still before (or trapped
    at) the exchange, and the word at `60` still reads `0`. -/
def Port6State (s : S.SState) : Prop :=
  ∃ t, (∀ j, s.threads j = if j = 0 then some t else none) ∧ Port6Phase t ∧
    S.read64 s.mem 60 = 0

end Gabbro.Core.Goal.M1.RefS
