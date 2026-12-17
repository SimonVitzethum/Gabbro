module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over a stale fault answer (NV:232, index `26`): a fault
  plants the answer pair `(0, 0)` in memory; a load there depends on it, but
  no input was ever taken, so `taken 0 0 = none`, not `some 0`.
-/

/-- NV:232 index `26` (`AnswersCurrent`): a load depending on a fault answer
that no input answers for. -/
theorem ref232_26 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.faults 1 none, .switch 10026 10026]) = false)
    (hforms : M.srules.forms (rText [.faults 1 none, .switch 10026 10026]) =
      [rText [.faults 1 none, .switch 10026 10026]])
    (hT : M.srules.template (rText [.faults 1 none, .switch 10026 10026]) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.faults 1 none, .switch 10026 10026]) ∧
      WellFormedText (rText [.faults 1 none, .switch 10026 10026]) ∧
      M.hwOkS (rText [.faults 1 none, .switch 10026 10026]) hw ∧
      S.OsOk (M.scontract (rText [.faults 1 none, .switch 10026 10026])) os ∧
      S.Runs (M.simage (rText [.faults 1 none, .switch 10026 10026])) os hw tr ∧
      S.SRun (M.simage (rText [.faults 1 none, .switch 10026 10026])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.faults 1 none, .switch 10026 10026])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.faults 1 none, .switch 10026 10026])) hw s).getD 26 True := by
  have hprint : ∀ d ∈ ([.faults 1 none, .switch 10026 10026] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.faults 1 none, .switch 10026 10026] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.faults 1 none, .switch 10026 10026] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.faults 1 none, .switch 10026 10026] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.faults 1 none, .switch 10026 10026] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.faults 1 none, .switch 10026 10026]) = [] := by
    show rowsOfText (printTextOf [.faults 1 none, .switch 10026 10026] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.faults 1 none, .switch 10026 10026])).faults = some (1, none) := by
    show (Decl.ofText (printTextOf [.faults 1 none, .switch 10026 10026] [p0Send])).faults = some (1, none)
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hne : ¬ ((some (1, none) : Option (Nat × Option Nat)) = none) := by
    intro hh
    cases hh
  have hrows : M.rowsOfS (rText [.faults 1 none, .switch 10026 10026]) = [7, 7] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, hne, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, -, hfaultT, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := true) hrows
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact Or.inl rfl)
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [List.length_cons, List.length_nil]; omega)
      (fun hmem => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        omega)
  have hcode0 : (M.simage (rText [.faults 1 none, .switch 10026 10026])).code 0 = some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.faults 1 none, .switch 10026 10026])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  set s1 : S.SState := ⟨(S.SState.start S.genericOs).threads,
    S.setByte (S.SState.start S.genericOs).mem 0 1, (S.SState.start S.genericOs).durable,
    (none, 0, S.read64 (S.SState.start S.genericOs).mem 0, []) ::
      (S.SState.start S.genericOs).stale,
    (S.SState.start S.genericOs).starts, (S.SState.start S.genericOs).quot,
    (S.SState.start S.genericOs).flushing, (S.SState.start S.genericOs).mapped,
    (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩ with hs1def
  have hstep0 : S.SStep (M.simage (rText [.faults 1 none, .switch 10026 10026])).code S.genericOs hw
      (S.SState.start S.genericOs) (.fault 0 1) s1 :=
    S.SStep.fault hfaultT (by omega)
  have ht1 : s1.threads 0 = some t0 := rfl
  have ht1facts : t0.rip = 0 ∧ t0.done = false ∧ t0.blocked = false ∧ t0.buf = [] ∧ t0.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hstep1 := step_load (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega)) (by decide)
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next).buf = [] :=
        rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t0.set .rax (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next
    with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.faults 1 none, .switch 10026 10026])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0)]
      (M.simage (rText [.faults 1 none, .switch 10026 10026])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0)], s2,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.faults 1 none]) (n := 10026) hprint hentry (by omega) declsWF_faults)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.AnswersCurrent [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0)]
    (M.simage (rText [.faults 1 none, .switch 10026 10026])) at hget
  have htr1 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0)][1]? =
      some (s1, .exec 0 0) := rfl
  have hthread1 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0)] 1 = some 0 := by
    simp only [S.STrace.thread, htr1, Option.bind_some]
  have haddr0 : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  have hmemAns : (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0)] (M.simage (rText [.faults 1 none, .switch 10026 10026])) 1).memAns 0 = [(0, 0)] := by
    simp only [S.STrace.taint, List.take_succ_cons, List.take_zero, List.foldl_cons,
      List.foldl_nil, S.Taint.step, S.Taint.step0, S.Taint.zero, ↓reduceIte]
  have htaken : (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0)] (M.simage (rText [.faults 1 none, .switch 10026 10026])) 1).taken 0 0 = none := by
    simp only [S.STrace.taint, List.take_succ_cons, List.take_zero, List.foldl_cons,
      List.foldl_nil, S.Taint.step, S.Taint.step0, S.Taint.zero]
  have hbyte : (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0)] (M.simage (rText [.faults 1 none, .switch 10026 10026])) 1).byteAns t0 0 0 = [(0, 0)] := by
    simp only [S.Taint.byteAns, ht1facts.2.2.2.1, List.zip_nil_left, List.filter_nil,
      List.foldl_nil, hmemAns]
  have hword : (0, 0) ∈ (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0)] (M.simage (rText [.faults 1 none, .switch 10026 10026])) 1).wordAns t0 0
      (t0.addr ⟨.rbx, 0⟩) := by
    rw [haddr0]
    simp only [S.Taint.wordAns, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
      List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_singleton, hbyte,
      Nat.zero_add]
    exact Or.inl True.intro
  have hcon := hget 1 0 hthread1 0 0 (by
    simp only [htr1, hcode0, hann0, ht1, Option.bind_some, List.mem_append]
    exact Or.inl (Or.inr hword))
  rw [htaken] at hcon
  cases hcon

end Gabbro.Core.Goal.M1.RefS
