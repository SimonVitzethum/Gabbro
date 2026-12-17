module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesN

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `Portable` refuter (NV:235, index `6`), continued: the hardware witness for
  the exchange gadget (`ImagesN`), the extraction of the load record from a
  behaviour list, and the assembly: on detecting hardware the exchange cannot
  execute, so no run there reads the exchanged word the concrete run reads.
-/

/-- The hardware and image facts of the exchange gadget text. -/
theorem port6_setup {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    {n : Nat} (hn : n < 2 ^ 64)
    (hforms : M.srules.forms (rText [.switch n n]) = [rText [.switch n n]])
    (hT : M.srules.template (rText [.switch n n]) = port6Template) :
    ∃ hw, M.hwOkS (rText [.switch n n]) hw ∧ hw.splitDetect = false ∧
      (M.simage (rText [.switch n n])).code 0 = some (.movRI .rbx 60) ∧
      (M.simage (rText [.switch n n])).code 1 = some (.movRI .rax 7) ∧
      (M.simage (rText [.switch n n])).code 2 = some (.xchg ⟨.rbx, 0⟩ .rax) ∧
      (M.simage (rText [.switch n n])).code 3 = some (.load .rdx ⟨.rbx, 0⟩) ∧
      (M.simage (rText [.switch n n])).code 4 = some (.jmp 4) ∧
      (∀ a, 5 ≤ a → (M.simage (rText [.switch n n])).code a = none) ∧
      (∀ a, (M.simage (rText [.switch n n])).ann a = none) ∧
      (M.simage (rText [.switch n n])).decl.ctxOf 0 = some 0 := by
  obtain ⟨hw, hhw, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) (rowsOfS_rText_switch hE)
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT)
      (by simp only [port6Template, List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  have hhwF : M.hwOkS (rText [.switch n n]) { hw with splitDetect := false } := by
    obtain ⟨h, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
      c18, c19, c20⟩ := hhw
    exact ⟨h, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
      c18, c19, c20⟩
  have hcodeOf : ∀ a, (M.simage (rText [.switch n n])).code a =
      (port6Template[a]?).map Prod.fst := fun a => (image_code_of hforms hT a).1
  have hcode0 : (M.simage (rText [.switch n n])).code 0 = some (.movRI .rbx 60) := by
    rw [hcodeOf]
    simp only [port6Template, List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch n n])).code 1 = some (.movRI .rax 7) := by
    rw [hcodeOf]
    simp only [port6Template, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode2 : (M.simage (rText [.switch n n])).code 2 = some (.xchg ⟨.rbx, 0⟩ .rax) := by
    rw [hcodeOf]
    simp only [port6Template, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode3 : (M.simage (rText [.switch n n])).code 3 = some (.load .rdx ⟨.rbx, 0⟩) := by
    rw [hcodeOf]
    simp only [port6Template, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode4 : (M.simage (rText [.switch n n])).code 4 = some (.jmp 4) := by
    rw [hcodeOf]
    simp only [port6Template, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode5 : ∀ a, 5 ≤ a → (M.simage (rText [.switch n n])).code a = none := by
    intro a ha
    rw [hcodeOf, List.getElem?_eq_none_iff.mpr (by
      simp only [port6Template, List.length_cons, List.length_nil]; omega)]
    simp only [Option.map_none]
  have hann : ∀ a, (M.simage (rText [.switch n n])).ann a = none := by
    have hmem2 : ∀ q ∈ port6Template, q.2 = none := by
      intro q hq
      simp only [port6Template, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
    intro a
    rw [(image_code_of hforms hT a).2]
    cases h : port6Template[a]? with
    | none => simp only [h, Option.bind_none]
    | some q =>
        have hq : q ∈ port6Template := List.mem_of_getElem? h
        simp only [h, Option.bind_some, hmem2 q hq]
  have hentries : entriesOfText (rText [.switch n n]) = [] :=
    rText_entries (printable_append_switch print_nil n) (no_entry_append_switch no_entry_nil n)
  have hctx0 : (M.simage (rText [.switch n n])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of hentries 0]
    exact if_pos rfl
  exact ⟨{ hw with splitDetect := false }, hhwF, rfl, hcode0, hcode1, hcode2, hcode3, hcode4,
    hcode5, hann, hctx0⟩

/-- Along a run, the state before the `i`-th step is reached by the prefix run. -/
theorem port6_srun_take {img : S.SImage} {os : S.Os} {hw : S.SHw} :
    ∀ {s0 : S.SState} {tr : S.STrace} {t : S.SState},
      S.SRun img os hw s0 tr t → ∀ i, i < tr.length →
        ∃ s e, tr[i]? = some (s, e) ∧ S.SRun img os hw s0 (tr.take i) s := by
  intro s0 tr t hrun
  induction hrun with
  | nil s =>
      intro i hi
      simp only [List.length_nil] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro i hi
      cases i with
      | zero =>
          refine ⟨s, e, rfl, ?_⟩
          simp only [List.take_zero]
          exact S.SRun.nil s
      | succ i =>
          have hi' : i < rest.length := by
            simp only [List.length_cons] at hi
            omega
          obtain ⟨s1, e1, hget, hrun1⟩ := ih i hi'
          refine ⟨s1, e1, ?_, ?_⟩
          · simp only [List.getElem?_cons_succ]
            exact hget
          · simp only [List.take_succ_cons]
            exact S.SRun.cons hstep hrun1

/-- The step at index `i` of a run is a step of S from the state there. -/
theorem port6_srun_step {img : S.SImage} {os : S.Os} {hw : S.SHw}
    {s0 : S.SState} {tr : S.STrace} {t : S.SState}
    (hrun : S.SRun img os hw s0 tr t) {i : Nat} {s : S.SState} {e : S.SEv}
    (hi : tr[i]? = some (s, e)) :
    ∃ s2, S.SStep img.code os hw s e s2 := by
  induction hrun generalizing i with
  | nil s =>
      simp only [List.getElem?_nil] at hi
      cases hi
  | cons hstep hrest ih =>
      rename_i s0 s' s'' e0 rest
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨s', hstep⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          exact ih hi

/-- The environment steps of a prefix of a trace with none are none. -/
theorem port6_envSeq_take {tr : S.STrace} (h : S.envSeq tr = []) (i : Nat) :
    S.envSeq (tr.take i) = [] := by
  have hsub : List.Sublist (S.envSeq (tr.take i)) (S.envSeq tr) :=
    List.Sublist.filterMap _ (List.take_sublist i tr)
  rw [h] at hsub
  exact List.sublist_nil.mp hsub

/-- The load record `(none, 60, [], 7, [])` in a behaviour list comes from a
    load step at `rip` `3`, an exchange step at `rip` `2` reading `7`, or a
    call step. -/
theorem port6_record_step {img : S.SImage}
    (hcode0 : img.code 0 = some (.movRI .rbx 60))
    (hcode1 : img.code 1 = some (.movRI .rax 7))
    (hcode2 : img.code 2 = some (.xchg ⟨.rbx, 0⟩ .rax))
    (hcode3 : img.code 3 = some (.load .rdx ⟨.rbx, 0⟩))
    (hcode4 : img.code 4 = some (.jmp 4))
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    {os : S.Os} {hw : S.SHw} {s0 : S.SState} {tr : S.STrace} {t : S.SState}
    (hrun : S.SRun img os hw s0 tr t)
    (h : (none, 60, [], 7, []) ∈ S.behaviour img tr 0) :
    (∃ (i : Nat) (s : S.SState) (k : Nat) (t : S.Thread),
      tr[i]? = some (s, S.SEv.exec k 3) ∧ s.threads k = some t ∧ t.rip = 3) ∨
    (∃ (i : Nat) (s : S.SState) (k : Nat) (t : S.Thread),
      tr[i]? = some (s, S.SEv.exec k 2) ∧ s.threads k = some t ∧ t.rip = 2 ∧
      S.read64 s.mem 60 = 7) ∨
    (∃ (i : Nat) (s : S.SState) (k : Nat) (t : S.Thread) (n : Nat) (args : List Nat)
      (r : Nat) (ps : List S.Pending), tr[i]? = some (s, S.SEv.call k n args r ps) ∧
      s.threads k = some t) := by
  simp only [S.behaviour, List.mem_filterMap, List.mem_range] at h
  obtain ⟨i, -, hi⟩ := h
  cases hthr : tr.thread i with
  | none =>
      simp only [hthr] at hi
      cases hi
  | some k =>
    by_cases hctxk : tr.ctx img i k = some 0
    · simp only [hthr, hctxk, ↓reduceIte] at hi
      cases htr : tr[i]? with
      | none =>
          simp only [S.stepRecord, htr] at hi
          cases hi
      | some x =>
        obtain ⟨s, e⟩ := x
        cases e with
        | exec k' rip =>
            have hk' : k' = k := by
              have hh := hthr
              simp only [S.STrace.thread, htr] at hh
              exact Option.some.inj hh
            obtain ⟨s2, hstep⟩ := port6_srun_step hrun htr
            cases hstep with
            | exec hk hdone hblocked hcodestep henc hexec hbuf _ _ _ =>
                have hload3 : ∀ (r : Nat) (d : S.GReg) (o : S.Mem),
                    img.code r = some (.load d o) → r = 3 ∧ o = ⟨S.GReg.rbx, 0⟩ ∧
                      d = S.GReg.rdx := by
                  intro r d o hr
                  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with
                    rfl | rfl | rfl | rfl | rfl | h5ge
                  · rw [hcode0] at hr; cases hr
                  · rw [hcode1] at hr; cases hr
                  · rw [hcode2] at hr; cases hr
                  · simp only [hcode3, Option.some.injEq, S.SInstr.load.injEq] at hr
                    exact ⟨rfl, hr.2.symm, hr.1.symm⟩
                  · rw [hcode4] at hr; cases hr
                  · rw [hcode5 r h5ge] at hr; cases hr
                have hxchg2 : ∀ (r : Nat) (o : S.Mem) (g : S.GReg),
                    img.code r = some (.xchg o g) → r = 2 ∧ o = ⟨S.GReg.rbx, 0⟩ ∧
                      g = S.GReg.rax := by
                  intro r o g hr
                  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with
                    rfl | rfl | rfl | rfl | rfl | h5ge
                  · rw [hcode0] at hr; cases hr
                  · rw [hcode1] at hr; cases hr
                  · simp only [hcode2, Option.some.injEq, S.SInstr.xchg.injEq] at hr
                    exact ⟨rfl, hr.1.symm, hr.2.symm⟩
                  · rw [hcode3] at hr; cases hr
                  · rw [hcode4] at hr; cases hr
                  · rw [hcode5 r h5ge] at hr; cases hr
                have hcmpx : ∀ (r : Nat) (o : S.Mem) (g : S.GReg),
                    img.code r = some (.cmpxchg o g) → False := by
                  intro r o g hr
                  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r by omega) with
                    rfl | rfl | rfl | rfl | rfl | h5ge
                  · rw [hcode0] at hr; cases hr
                  · rw [hcode1] at hr; cases hr
                  · rw [hcode2] at hr; cases hr
                  · rw [hcode3] at hr; cases hr
                  · rw [hcode4] at hr; cases hr
                  · rw [hcode5 r h5ge] at hr; cases hr
                obtain ⟨ins, hcodeins⟩ : ∃ ins, img.code _ = some ins := ⟨_, hcodestep⟩
                cases ins with
                | load d o =>
                    have hrip3 := (hload3 _ _ _ hcodeins).1
                    rw [hrip3] at htr
                    exact Or.inl ⟨i, s, k', _, htr, hk, hrip3⟩
                | xchg o r =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, haddr, -, hval, -⟩ := hi
                    have hrip2 := (hxchg2 _ _ _ hcodeins).1
                    rw [hrip2] at htr
                    refine Or.inr (Or.inl ⟨i, s, k', _, htr, hk, hrip2, ?_⟩)
                    rw [haddr] at hval
                    exact hval
                | cmpxchg o r =>
                    exact (hcmpx _ _ _ hcodeins).elim
                | movRI d imm =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | movRR d src =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | store o r =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | alu o d r =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | div r =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | cmp a b =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | jmp kk =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | jcc cc kk =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | hash d a b =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | setcc d cc =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | mac d kk a =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | lfence =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | mfence =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | clflush o =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
                | syscall =>
                    simp only [S.stepRecord, htr, hk, hcodeins, Option.some.injEq,
                      Prod.mk.injEq] at hi
                    obtain ⟨-, h60, -, -, -⟩ := hi; cases h60
        | call k' n args r ps =>
            have hk' : k' = k := by
              have hh := hthr
              simp only [S.STrace.thread, htr] at hh
              exact Option.some.inj hh
            obtain ⟨s2, hstep⟩ := port6_srun_step hrun htr
            cases hstep with
            | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans _ =>
                exact Or.inr (Or.inr ⟨i, s, k', _, _, _, _, _, htr, hk⟩)
        | drain k' p =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | flush k' a =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | evict w =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | crash =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | fault a v =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | glitch k' r' v =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | spec k' sc obs =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | outside party a v =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | outsideRead party a =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | sampled src v =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | trap k' =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | flushDone k' a =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | wait k' =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | offer k' n =>
            simp only [S.stepRecord, htr] at hi; cases hi
        | stopNow j k =>
            simp only [S.stepRecord, htr] at hi; cases hi
    · simp only [hthr, hctxk, ↓reduceIte] at hi
      cases hi

/-- NV:235 index `6` (`Portable`): the exchange gadget on undetecting hardware
    against detecting hardware. -/
theorem ref235_6 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 20006 20006]) = false)
    (hforms : M.srules.forms (rText [.switch 20006 20006]) = [rText [.switch 20006 20006]])
    (hT : M.srules.template (rText [.switch 20006 20006]) = port6Template) :
    ∃ os hw, ¬ M.accepts (rText [.switch 20006 20006]) ∧
      WellFormedText (rText [.switch 20006 20006]) ∧
      M.hwOkS (rText [.switch 20006 20006]) hw ∧
      S.OsOk (M.scontract (rText [.switch 20006 20006])) os ∧
      ¬ (sImageList (M.simage (rText [.switch 20006 20006])) os hw).getD 6 True := by
  obtain ⟨hw, hhw, hspdF, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5, hann, hctx0⟩ :=
    port6_setup hE (by omega) hforms hT
  obtain ⟨tr_u, hruns_u, henv_u, hrec_u⟩ :=
    port6_concrete hcode0 hcode1 hcode2 hcode3 hann hctx0 hspdF
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true,
    wellFormed_rText_switch (n := 20006) (by omega), hhw, osOk_switch, ?_⟩
  intro hget
  have hle := hget { hw with splitDetect := true } tr_u rfl rfl rfl rfl rfl rfl rfl rfl hruns_u
  obtain ⟨tr', hruns', henv_eq, hbeh⟩ := hle
  obtain ⟨⟨sfin, hrun'⟩, -⟩ := hruns'
  have henv' : S.envSeq tr' = [] := by rw [henv_eq, henv_u]
  have hrec' : (none, 60, [], 7, []) ∈ S.behaviour (M.simage (rText [.switch 20006 20006]))
      tr' 0 := by
    rw [hbeh 0]
    exact hrec_u
  have hkey : ∀ {i : Nat} {s : S.SState} {e : S.SEv},
      tr'[i]? = some (s, e) → Port6State s := by
    intro i s e hi
    have hilt : i < tr'.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨s_i, e_i, hi', hpre⟩ := port6_srun_take hrun' i hilt
    have heq : (s_i, e_i) = (s, e) := Option.some.inj (hi'.symm.trans hi)
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact port6_inv hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 rfl hpre
      (port6_envSeq_take henv' i)
  rcases port6_record_step hcode0 hcode1 hcode2 hcode3 hcode4 hcode5 hrun' hrec' with
    ⟨i, s, k, t, htri, htk, hrip⟩ | ⟨i, s, k, t, htri, htk, hrip, hmem7⟩ |
    ⟨i, s, k, t, n, args, r, ps, htri, htk⟩
  · obtain ⟨t0, hthreads, hphase, -⟩ := hkey htri
    obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads htk
    rcases hphase with ⟨h0, -, -, -, -, -⟩ | ⟨h0, -, -, -, -, -⟩ | ⟨h0, -, -, -, -, -⟩ |
      ⟨-, h0, -⟩ <;> omega
  · obtain ⟨t0, hthreads, hphase, hmem60⟩ := hkey htri
    rw [hmem60] at hmem7
    cases hmem7
  · obtain ⟨t0, hthreads, hphase, -⟩ := hkey htri
    obtain ⟨s2, hstepc⟩ := port6_srun_step hrun' htri
    cases hstepc with
    | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans _ =>
        obtain ⟨rfl, rfl⟩ := inOut_thread_eq hthreads hk
        rcases hphase with ⟨hrip, -, -, -, -, -⟩ | ⟨hrip, -, -, -, -, -⟩ |
          ⟨hrip, -, -, -, -, -⟩ | ⟨-, hrip, -⟩
        · rw [hrip, hcode0] at hcode; cases hcode
        · rw [hrip, hcode1] at hcode; cases hcode
        · rw [hrip, hcode2] at hcode; cases hcode
        · rw [hrip, hcode2] at hcode; cases hcode

end Gabbro.Core.Goal.M1.RefS
