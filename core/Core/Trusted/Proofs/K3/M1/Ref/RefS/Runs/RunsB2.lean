module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuters with one-line headers (NV:232, indices `17`, `15`): hold limit
  and constant-time duration.
-/

/-- NV:232 index `17` (`HoldWithin`): a lock held through two steps under a limit of one. -/
theorem ref232_17 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.holdLimit 0 1, .switch 10017 10017]) = false)
    (hforms : M.srules.forms (rText [.holdLimit 0 1, .switch 10017 10017]) =
      [rText [.holdLimit 0 1, .switch 10017 10017]])
    (hT : M.srules.template (rText [.holdLimit 0 1, .switch 10017 10017]) =
      [(S.SInstr.movRI .rax 0, some (.acquire 0 0)), (S.SInstr.movRI .rax 0, none),
        (S.SInstr.movRI .rax 0, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.holdLimit 0 1, .switch 10017 10017]) ∧
      WellFormedText (rText [.holdLimit 0 1, .switch 10017 10017]) ∧
      M.hwOkS (rText [.holdLimit 0 1, .switch 10017 10017]) hw ∧
      S.OsOk (M.scontract (rText [.holdLimit 0 1, .switch 10017 10017])) os ∧
      S.Runs (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) os hw tr ∧
      S.SRun (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) hw s).getD 17 True := by
  have hprint : ∀ d ∈ ([.holdLimit 0 1, .switch 10017 10017] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.holdLimit 0 1, .switch 10017 10017] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.holdLimit 0 1, .switch 10017 10017] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.holdLimit 0 1, .switch 10017 10017] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.holdLimit 0 1, .switch 10017 10017] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.holdLimit 0 1, .switch 10017 10017]) = [] := by
    show rowsOfText (printTextOf [.holdLimit 0 1, .switch 10017 10017] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.holdLimit 0 1, .switch 10017 10017])).faults = none := by
    show (Decl.ofText (printTextOf [.holdLimit 0 1, .switch 10017 10017] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.holdLimit 0 1, .switch 10017 10017]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_of_rows hrows
    (fun i hi => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
    (fun c hc => by
      obtain ⟨i, hi, hm, -⟩ := hc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega)
    hforms hT (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).code 1 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).code 2 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).ann 0 = some (.acquire 0 0) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).ann 1 = none := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rax 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧
      t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl,
      thread_start_facts.2.2.2.2⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1
    ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t1.set .rax 0).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 2 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧
      t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hstep2 := step_movRI (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1
    ht2facts.2.2.1 (by
    rw [ht2facts.1]
    exact hcode2) (by omega)
    (fun n hn => by
      have hb : ((t2.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s3 := execSucc s2 0 ((t2.set .rax 0).next) s2.mem with hs3def
  have hrun : S.SRun (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)] s3 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.nil _)))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)]
      (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)], s3,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.holdLimit 0 1]) (n := 10017) hprint hentry (by omega) declsWF_holdLimit)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s3, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.HoldWithin [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)]
    (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) at hget
  obtain ⟨hhold, -⟩ := hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)][0]? = some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)][1]? = some (s1, .exec 0 1) := rfl
  have htr2 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)][2]? = some (s2, .exec 0 2) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hthread1 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 1 = some 0 := by
    simp only [S.STrace.thread, htr1, Option.bind_some]
  have hthread2 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 2 = some 0 := by
    simp only [S.STrace.thread, htr2, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) 0 = some (.acquire 0 0) := by
    rw [op_exec htr0 ht0 hann0]
    rfl
  have hholdLim : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).decl.holdLimit 0 = some 1 := by
    have h1 : (Decl.ofText (rText [.holdLimit 0 1, .switch 10017 10017])).holdLimit 0 = some 1 := by
      show (Decl.ofText (printTextOf [.holdLimit 0 1, .switch 10017 10017] [p0Send])).holdLimit 0 = some 1
      rw [decl_holdLimit_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
    exact h1
  have hctxOf0 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of (rText_entries hprint hentry)]
    simp only [↓reduceIte]
  have hdom0 : (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])).decl.domain0 0 = 0 := by
    have h1 : domainsOfText (rText [.holdLimit 0 1, .switch 10017 10017]) 0 = 0 := by
      show domainsOfText (printTextOf [.holdLimit 0 1, .switch 10017 10017] [p0Send]) 0 = 0
      rw [domainsOfText_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil]
    exact h1
  have hctx : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 →
      S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
        (s2, .exec 0 2)] (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) i 0 = some 0 := by
    intro i hi
    rcases hi with rfl | rfl | rfl
    · have hentry0 : t0.entry = 0 := thread_start_facts.2.2.2.2
      simp only [S.STrace.ctx, S.STrace.threadAt, htr0, ht0, Option.bind_some, hentry0, hctxOf0]
    · simp only [S.STrace.ctx, S.STrace.threadAt, htr1, ht1, Option.bind_some,
        ht1facts.2.2.2.2, hctxOf0]
    · simp only [S.STrace.ctx, S.STrace.threadAt, htr2, ht2, Option.bind_some,
        ht2facts.2.2.2.2, hctxOf0]
  have hdomAt : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 →
      S.DomainAt [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)]
        (M.simage (rText [.holdLimit 0 1, .switch 10017 10017])) 0 i 0 := by
    intro i hi
    refine Or.inr ⟨?_, 0, hctx i hi, hdom0⟩
    intro s d' hs _ hop
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · rw [hop0] at hop
      cases hop
    · rw [op_eq_none_of_ann_none htr1 hann1] at hop
      cases hop
  have hNoCrash2 : ¬ S.CrashBetween [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 0 2 := by
    rintro ⟨k, _, hk1, hk2, hk⟩
    have hk1' : k = 1 := by omega
    subst hk1'
    rw [htr1] at hk
    cases hk
  have hNoCrash3 : ¬ S.CrashBetween [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 0 3 := by
    rintro ⟨k, _, hk1, hk2, hk⟩
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · rw [htr1] at hk
      cases hk
    · rw [htr2] at hk
      cases hk
  have hle := hhold 0 0 0 0 1 hthread0 hop0 hholdLim [1, 2]
    (by simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
      show ¬ ((1 : Nat) = 2) by omega, not_false_eq_true, and_true])
    (fun m hm => by
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨by omega, hNoCrash2, ⟨0, 0, hdomAt 0 (Or.inl rfl), hthread1,
          hdomAt 1 (Or.inr (Or.inl rfl))⟩, fun j hj1 hj2 => by omega⟩
      · exact ⟨by omega, hNoCrash3, ⟨0, 0, hdomAt 0 (Or.inl rfl), hthread2,
          hdomAt 2 (Or.inr (Or.inr rfl))⟩, fun j hj1 hj2 _ hop => by
          have hj : j = 1 := by omega
          subst hj
          rw [op_eq_none_of_ann_none htr1 hann1] at hop
          cases hop⟩)
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-- NV:232 index `15` (`ConstTime`): a comparison of zero measured steps under duration `1`. -/
theorem ref232_15 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.constTime 1, .switch 10015 10015]) = false)
    (hforms : M.srules.forms (rText [.constTime 1, .switch 10015 10015]) = [rText [.constTime 1, .switch 10015 10015]])
    (hT : M.srules.template (rText [.constTime 1, .switch 10015 10015]) =
      [(S.SInstr.movRI .rax 0, some .ctBegin), (S.SInstr.movRI .rax 0, some .ctEnd)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.constTime 1, .switch 10015 10015]) ∧
      WellFormedText (rText [.constTime 1, .switch 10015 10015]) ∧
      M.hwOkS (rText [.constTime 1, .switch 10015 10015]) hw ∧
      S.OsOk (M.scontract (rText [.constTime 1, .switch 10015 10015])) os ∧
      S.Runs (M.simage (rText [.constTime 1, .switch 10015 10015])) os hw tr ∧
      S.SRun (M.simage (rText [.constTime 1, .switch 10015 10015])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.constTime 1, .switch 10015 10015])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.constTime 1, .switch 10015 10015])) hw s).getD 15 True := by
  have hprint : ∀ d ∈ ([.constTime 1, .switch 10015 10015] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.constTime 1, .switch 10015 10015] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.constTime 1, .switch 10015 10015] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.constTime 1, .switch 10015 10015] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.constTime 1, .switch 10015 10015] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.constTime 1, .switch 10015 10015]) = [38] := by
    show rowsOfText (printTextOf [.constTime 1, .switch 10015 10015] [p0Send]) = [38]
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    rfl
  have hfaults : (Decl.ofText (rText [.constTime 1, .switch 10015 10015])).faults = none := by
    show (Decl.ofText (printTextOf [.constTime 1, .switch 10015 10015] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.constTime 1, .switch 10015 10015]) = [7, 38, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_of_rows hrows
    (fun i hi => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    (fun c hc => by
      obtain ⟨i, hi, hm, -⟩ := hc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> omega)
    hforms hT (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.constTime 1, .switch 10015 10015])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.constTime 1, .switch 10015 10015])).code 1 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.constTime 1, .switch 10015 10015])).ann 0 = some .ctBegin := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.constTime 1, .switch 10015 10015])).ann 1 = some .ctEnd := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rax 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1
    ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s2 := execSucc s1 0 ((t1.set .rax 0).next) s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.constTime 1, .switch 10015 10015])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.constTime 1, .switch 10015 10015])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)], s2,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.constTime 1]) (n := 10015) hprint hentry (by omega) declsWF_constTime)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.ConstTime [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
    (M.simage (rText [.constTime 1, .switch 10015 10015])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)][1]? =
      some (s1, .exec 0 1) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hthread1 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      1 = some 0 := by
    simp only [S.STrace.thread, htr1, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.constTime 1, .switch 10015 10015])) 0 = some .ctBegin := by
    rw [op_exec htr0 ht0 hann0]
    rfl
  have hop1 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.constTime 1, .switch 10015 10015])) 1 = some .ctEnd := by
    rw [op_exec htr1 ht1 (show (M.simage (rText [.constTime 1, .switch 10015 10015])).ann t1.rip = some .ctEnd from
      by rw [ht1facts.1]; exact hann1)]
    rfl
  have hctDur : (M.simage (rText [.constTime 1, .switch 10015 10015])).decl.ctDuration = some 1 := by
    have h1 : (Decl.ofText (rText [.constTime 1, .switch 10015 10015])).constDuration = some 1 := by
      show (Decl.ofText (printTextOf [.constTime 1, .switch 10015 10015] [p0Send])).constDuration = some 1
      rw [decl_constDuration_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil]
    exact h1
  have hsteps : S.stepsOf [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      0 0 1 = 0 := rfl
  have hct := hget 1 hctDur 0 1 0 hthread0 hop0 (by omega) hthread1 hop1
    not_crashBetween_succ (fun m hm1 hm2 => by omega)
  rw [hsteps] at hct
  omega

end Gabbro.Core.Goal.M1.RefS
