module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuters with one-line headers (NV:232, indices `8` and `16`):
  memory limit and budget.
-/

/-- NV:232 index `8` (`MemoryWithin`): a live region of two words under a one-word limit. -/
theorem ref232_8 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.memLimit 0 1, .switch 10008 10008]) = false)
    (hforms : M.srules.forms (rText [.memLimit 0 1, .switch 10008 10008]) =
      [rText [.memLimit 0 1, .switch 10008 10008]])
    (hT : M.srules.template (rText [.memLimit 0 1, .switch 10008 10008]) =
      [(S.SInstr.movRI .rcx 16, none), (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.movRI .rax 0, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.memLimit 0 1, .switch 10008 10008]) ∧
      WellFormedText (rText [.memLimit 0 1, .switch 10008 10008]) ∧
      M.hwOkS (rText [.memLimit 0 1, .switch 10008 10008]) hw ∧
      S.OsOk (M.scontract (rText [.memLimit 0 1, .switch 10008 10008])) os ∧
      S.Runs (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) os hw tr ∧
      S.SRun (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) hw s).getD 8 True := by
  have hprint : ∀ d ∈ ([.memLimit 0 1, .switch 10008 10008] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.memLimit 0 1, .switch 10008 10008] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.memLimit 0 1, .switch 10008 10008] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.memLimit 0 1, .switch 10008 10008] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.memLimit 0 1, .switch 10008 10008] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.memLimit 0 1, .switch 10008 10008]) = [] := by
    show rowsOfText (printTextOf [.memLimit 0 1, .switch 10008 10008] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.memLimit 0 1, .switch 10008 10008])).faults = none := by
    show (Decl.ofText (printTextOf [.memLimit 0 1, .switch 10008 10008] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.memLimit 0 1, .switch 10008 10008]) = [7, 7, 3] := by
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
  have hcode0 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).code 0 = some (.movRI .rcx 16) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).code 1 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).code 2 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).ann 1 = some (.alloc .rbx .rcx 0 0 0) := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  have hann2 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).ann 2 = none := by
    rw [(image_code_of hforms hT 2).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hword16 : S.word 16 = 16 :=
    Nat.mod_eq_of_lt (show (16 : Nat) < 2 ^ 64 by omega)
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rcx 16).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rcx 16).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧
      t1.reg .rcx = 16 ∧ t1.reg .rbx = 0 ∧ t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, by
      show S.word 16 = 16
      exact hword16, by
      show t0.reg .rbx = 0
      exact hreg0 _, thread_start_facts.2.2.2.2⟩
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
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2.2.2⟩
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
  have hrun : S.SRun (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)] s3 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.nil _)))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)]
      (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)], s3,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.memLimit 0 1]) (n := 10008) hprint hentry (by omega) declsWF_memLimit)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s3, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.MemoryWithin [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)]
    (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)][0]? = some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)][1]? = some (s1, .exec 0 1) := rfl
  have htr2 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)][2]? = some (s2, .exec 0 2) := rfl
  have hmemLim : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).decl.memLimit 0 = some 1 := by
    have h1 : (Decl.ofText (rText [.memLimit 0 1, .switch 10008 10008])).memLimit 0 = some 1 := by
      show (Decl.ofText (printTextOf [.memLimit 0 1, .switch 10008 10008] [p0Send])).memLimit 0 = some 1
      rw [decl_memLimit_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
    exact h1
  have hop1 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) 1 =
      some (.alloc 0 16 0 0 0 (S.layoutBytes 16)) := by
    rw [op_exec htr1 ht1 hann1]
    simp only [S.SOp.read, ht1facts.2.2.2.2.1, ht1facts.2.2.2.2.2.1]
  have haloc : S.Allocates [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) 1 0 16 0 :=
    ⟨0, 0, S.layoutBytes 16, hop1⟩
  have hthread1 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 1 = some 0 := by
    simp only [S.STrace.thread, htr1, Option.bind_some]
  have hthread2 : S.STrace.thread [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] 2 = some 0 := by
    simp only [S.STrace.thread, htr2, Option.bind_some]
  have hctxOf0 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of (rText_entries hprint hentry)]
    simp only [↓reduceIte]
  have hdom0 : (M.simage (rText [.memLimit 0 1, .switch 10008 10008])).decl.domain0 0 = 0 := by
    have h1 : domainsOfText (rText [.memLimit 0 1, .switch 10008 10008]) 0 = 0 := by
      show domainsOfText (printTextOf [.memLimit 0 1, .switch 10008 10008] [p0Send]) 0 = 0
      rw [domainsOfText_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil]
    exact h1
  have hdom1 : S.DomainAt [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) 0 1 0 := by
    refine Or.inr ⟨?_, 0, ?_, hdom0⟩
    · intro s d' hs _ hop
      have hs0 : s = 0 := by omega
      subst hs0
      rw [op_eq_none_of_ann_none htr0 hann0] at hop
      cases hop
    · simp only [S.STrace.ctx, S.STrace.threadAt, htr1, ht1, Option.bind_some,
        ht1facts.2.2.2.2.2.2, hctxOf0]
  have hopnone : ∀ f, f ≠ 1 →
      S.STrace.op [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2)]
        (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) f = none := by
    intro f hf
    by_cases hf0 : f = 0
    · subst hf0
      exact op_eq_none_of_ann_none htr0 hann0
    · by_cases hf2 : f = 2
      · subst hf2
        exact op_eq_none_of_ann_none htr2 hann2
      · have hnone : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
            (s2, .exec 0 2)][f]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            simp only [List.length_cons, List.length_nil]
            omega)
        simp only [S.STrace.op, hnone]
  have hEndsFalse : ∀ f, ¬ S.EndsRegion [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) f 0 := by
    intro f hf
    rcases hf with ⟨r, hr⟩ | hr
    · by_cases hf1 : f = 1
      · subst hf1
        rw [hop1] at hr
        cases hr
      · rw [hopnone f hf1] at hr
        cases hr
    · by_cases hf1 : f = 1
      · subst hf1
        rw [hop1] at hr
        cases hr
      · rw [hopnone f hf1] at hr
        cases hr
  have hlive : S.LiveAt [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2)] (M.simage (rText [.memLimit 0 1, .switch 10008 10008])) 1 2 :=
    ⟨0, 16, 0, haloc, S.SHb.po (by omega) hthread1 hthread2 not_crashBetween_succ,
      not_crashBetween_succ, fun f _ hf _ => absurd hf (hEndsFalse f)⟩
  have hle := hget 2 0 1 hmemLim [1]
    (by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
    (fun c hc => by
      simp only [List.mem_singleton] at hc
      subst hc
      exact ⟨0, 16, 0, 0, haloc, hthread1, hdom1, hlive⟩)
  simp only [List.map_cons, List.map_nil, hop1, List.sum_cons, List.sum_nil] at hle
  change (2 : Nat) ≤ 1 at hle
  omega

/-- NV:232 index `16` (`BudgetsMet`): two steps of domain `0` under a budget of one. -/
theorem ref232_16 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.budget 0 1, .switch 10016 10016]) = false)
    (hforms : M.srules.forms (rText [.budget 0 1, .switch 10016 10016]) = [rText [.budget 0 1, .switch 10016 10016]])
    (hT : M.srules.template (rText [.budget 0 1, .switch 10016 10016]) =
      [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rax 0, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.budget 0 1, .switch 10016 10016]) ∧
      WellFormedText (rText [.budget 0 1, .switch 10016 10016]) ∧
      M.hwOkS (rText [.budget 0 1, .switch 10016 10016]) hw ∧
      S.OsOk (M.scontract (rText [.budget 0 1, .switch 10016 10016])) os ∧
      S.Runs (M.simage (rText [.budget 0 1, .switch 10016 10016])) os hw tr ∧
      S.SRun (M.simage (rText [.budget 0 1, .switch 10016 10016])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.budget 0 1, .switch 10016 10016])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.budget 0 1, .switch 10016 10016])) hw s).getD 16 True := by
  have hprint : ∀ d ∈ ([.budget 0 1, .switch 10016 10016] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.budget 0 1, .switch 10016 10016] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.budget 0 1, .switch 10016 10016] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.budget 0 1, .switch 10016 10016] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.budget 0 1, .switch 10016 10016] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.budget 0 1, .switch 10016 10016]) = [] := by
    show rowsOfText (printTextOf [.budget 0 1, .switch 10016 10016] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.budget 0 1, .switch 10016 10016])).faults = none := by
    show (Decl.ofText (printTextOf [.budget 0 1, .switch 10016 10016] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.budget 0 1, .switch 10016 10016]) = [7, 7, 3] := by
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
  have hcode0 : (M.simage (rText [.budget 0 1, .switch 10016 10016])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.budget 0 1, .switch 10016 10016])).code 1 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.budget 0 1, .switch 10016 10016])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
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
  set s2 := execSucc s1 0 ((t1.set .rax 0).next) s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.budget 0 1, .switch 10016 10016])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.budget 0 1, .switch 10016 10016])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)], s2,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.budget 0 1]) (n := 10016) hprint hentry (by omega) declsWF_budget)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.BudgetsMet [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
    (M.simage (rText [.budget 0 1, .switch 10016 10016])) at hget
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
  have hbudget : (M.simage (rText [.budget 0 1, .switch 10016 10016])).decl.budget 0 = some 1 := by
    have h1 : (Decl.ofText (rText [.budget 0 1, .switch 10016 10016])).budget 0 = some 1 := by
      show (Decl.ofText (printTextOf [.budget 0 1, .switch 10016 10016] [p0Send])).budget 0 = some 1
      rw [decl_budget_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
    exact h1
  have hctxOf0 : (M.simage (rText [.budget 0 1, .switch 10016 10016])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of (rText_entries hprint hentry)]
    simp only [↓reduceIte]
  have hdom0 : (M.simage (rText [.budget 0 1, .switch 10016 10016])).decl.domain0 0 = 0 := by
    have h1 : domainsOfText (rText [.budget 0 1, .switch 10016 10016]) 0 = 0 := by
      show domainsOfText (printTextOf [.budget 0 1, .switch 10016 10016] [p0Send]) 0 = 0
      rw [domainsOfText_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil]
    exact h1
  have hctx0 : S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.budget 0 1, .switch 10016 10016])) 0 0 = some 0 := by
    have hentry0 : t0.entry = 0 := thread_start_facts.2.2.2.2
    simp only [S.STrace.ctx, S.STrace.threadAt, htr0, ht0, Option.bind_some, hentry0, hctxOf0]
  have hctx1 : S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.budget 0 1, .switch 10016 10016])) 1 0 = some 0 := by
    simp only [S.STrace.ctx, S.STrace.threadAt, htr1, ht1, Option.bind_some,
      ht1facts.2.2.2.2, hctxOf0]
  have hdomAt0 : S.DomainAt [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.budget 0 1, .switch 10016 10016])) 0 0 0 :=
    Or.inr ⟨fun s d' hs => absurd hs (Nat.not_succ_le_zero s), 0, hctx0, hdom0⟩
  have hdomAt1 : S.DomainAt [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.budget 0 1, .switch 10016 10016])) 0 1 0 := by
    refine Or.inr ⟨?_, 0, hctx1, hdom0⟩
    intro s d' hs _ hop
    have hs0 : s = 0 := by omega
    subst hs0
    rw [op_eq_none_of_ann_none htr0 hann0] at hop
    cases hop
  have hle := hget 0 1 hbudget [0, 1]
    (by simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, List.not_mem_nil,
      show ¬ ((0 : Nat) = 1) by omega, not_false_eq_true, and_true])
    (fun i j hi hj => by
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        exact not_crashBetween_of_event (by omega))
    (fun i hi => by
      simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨0, hthread0, hdomAt0⟩
      · exact ⟨0, hthread1, hdomAt1⟩)
  simp only [List.length_cons, List.length_nil] at hle
  omega

end Gabbro.Core.Goal.M1.RefS
