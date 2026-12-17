module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over a fault-loaded value sent out (NV:232, index `9`): the
  phantom label of a fault word flows to channel `0`.
-/

/-- NV:232 index `9` (`NoDownFlow`): a fault-loaded payload on channel `0`. -/
theorem ref232_9 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.faults 1 none, .switch 10009 10009]) = false)
    (hforms : M.srules.forms (rText [.faults 1 none, .switch 10009 10009]) =
      [rText [.faults 1 none, .switch 10009 10009]])
    (hT : M.srules.template (rText [.faults 1 none, .switch 10009 10009]) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none), (S.SInstr.movRR .rdx .rax, none),
        (S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none),
        (S.SInstr.syscall, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.faults 1 none, .switch 10009 10009]) ∧
      WellFormedText (rText [.faults 1 none, .switch 10009 10009]) ∧
      M.hwOkS (rText [.faults 1 none, .switch 10009 10009]) hw ∧
      S.OsOk (M.scontract (rText [.faults 1 none, .switch 10009 10009])) os ∧
      S.Runs (M.simage (rText [.faults 1 none, .switch 10009 10009])) os hw tr ∧
      S.SRun (M.simage (rText [.faults 1 none, .switch 10009 10009])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.faults 1 none, .switch 10009 10009])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.faults 1 none, .switch 10009 10009])) hw s).getD 9 True := by
  have hprint : ∀ d ∈ ([.faults 1 none, .switch 10009 10009] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.faults 1 none, .switch 10009 10009] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.faults 1 none, .switch 10009 10009] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.faults 1 none, .switch 10009 10009] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.faults 1 none, .switch 10009 10009] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.faults 1 none, .switch 10009 10009]) = [] := by
    show rowsOfText (printTextOf [.faults 1 none, .switch 10009 10009] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.faults 1 none, .switch 10009 10009])).faults = some (1, none) := by
    show (Decl.ofText (printTextOf [.faults 1 none, .switch 10009 10009] [p0Send])).faults = some (1, none)
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hne : ¬ ((some (1, none) : Option (Nat × Option Nat)) = none) := by
    intro hh
    cases hh
  have hrows : M.rowsOfS (rText [.faults 1 none, .switch 10009 10009]) = [7, 7] := by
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
  have hcode0 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 0 = some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 1 = some (.movRR .rdx .rax) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 2 = some (.movRI .rdi 0) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 3 = some (.movRI .rsi 0) := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode4 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 4 = some (.movRI .r8 0) := by
    rw [(image_code_of hforms hT 4).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode5 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 5 = some (.movRI .rax 1) := by
    rw [(image_code_of hforms hT 5).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode6 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).code 6 = some .syscall := by
    rw [(image_code_of hforms hT 6).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann6 : (M.simage (rText [.faults 1 none, .switch 10009 10009])).ann 6 = none := by
    rw [(image_code_of hforms hT 6).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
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
  have hstep0 : S.SStep (M.simage (rText [.faults 1 none, .switch 10009 10009])).code S.genericOs hw
      (S.SState.start S.genericOs) (.fault 0 1) s1 :=
    S.SStep.fault hfaultT (by omega)
  have ht1 : s1.threads 0 = some t0 := rfl
  have ht1facts : t0.rip = 0 ∧ t0.done = false ∧ t0.blocked = false ∧ t0.buf = [] ∧ t0.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hstep1 := step_load (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next).buf = [] :=
        rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t0.set .rax (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next
    with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 1 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧ t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hstep2 := step_movRR (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1 ht2facts.2.2.1 (by
    rw [ht2facts.1]
    exact hcode1) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    (fun n hn => by
      have hb : ((t2.set .rdx (t2.reg .rax)).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread := (t2.set .rdx (t2.reg .rax)).next with ht3def
  set s3 := execSucc s2 0 t3 s2.mem with hs3def
  have ht3 : s3.threads 0 = some t3 := by
    rw [hs3def, execSucc_threads]
    simp only [↓reduceIte]
  have ht3facts : t3.rip = 2 ∧ t3.done = false ∧ t3.blocked = false ∧ t3.buf = [] ∧ t3.entry = 0 :=
    ⟨rfl, ht2facts.2.1, ht2facts.2.2.1, rfl, ht2facts.2.2.2.2⟩
  have hstep3 := step_movRI (os := S.genericOs) (hw := hw) ht3 ht3facts.2.1 ht3facts.2.2.1 (by
    rw [ht3facts.1]
    exact hcode2) (by omega)
    (fun n hn => by
      have hb : ((t3.set .rdi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t4 : S.Thread := (t3.set .rdi 0).next with ht4def
  set s4 := execSucc s3 0 t4 s3.mem with hs4def
  have ht4 : s4.threads 0 = some t4 := by
    rw [hs4def, execSucc_threads]
    simp only [↓reduceIte]
  have ht4facts : t4.rip = 3 ∧ t4.done = false ∧ t4.blocked = false ∧ t4.buf = [] ∧ t4.entry = 0 :=
    ⟨rfl, ht3facts.2.1, ht3facts.2.2.1, rfl, ht3facts.2.2.2.2⟩
  have hstep4 := step_movRI (os := S.genericOs) (hw := hw) ht4 ht4facts.2.1 ht4facts.2.2.1 (by
    rw [ht4facts.1]
    exact hcode3) (by omega)
    (fun n hn => by
      have hb : ((t4.set .rsi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t5 : S.Thread := (t4.set .rsi 0).next with ht5def
  set s5 := execSucc s4 0 t5 s4.mem with hs5def
  have ht5 : s5.threads 0 = some t5 := by
    rw [hs5def, execSucc_threads]
    simp only [↓reduceIte]
  have ht5facts : t5.rip = 4 ∧ t5.done = false ∧ t5.blocked = false ∧ t5.buf = [] ∧ t5.entry = 0 :=
    ⟨rfl, ht4facts.2.1, ht4facts.2.2.1, rfl, ht4facts.2.2.2.2⟩
  have hstep5 := step_movRI (os := S.genericOs) (hw := hw) ht5 ht5facts.2.1 ht5facts.2.2.1 (by
    rw [ht5facts.1]
    exact hcode4) (by omega)
    (fun n hn => by
      have hb : ((t5.set .r8 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t6 : S.Thread := (t5.set .r8 0).next with ht6def
  set s6 := execSucc s5 0 t6 s5.mem with hs6def
  have ht6 : s6.threads 0 = some t6 := by
    rw [hs6def, execSucc_threads]
    simp only [↓reduceIte]
  have ht6facts : t6.rip = 5 ∧ t6.done = false ∧ t6.blocked = false ∧ t6.buf = [] ∧ t6.entry = 0 :=
    ⟨rfl, ht5facts.2.1, ht5facts.2.2.1, rfl, ht5facts.2.2.2.2⟩
  have hread : S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩) = 1 := by
    have haddr0 : t0.addr ⟨.rbx, 0⟩ = 0 := by
      simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
    rw [haddr0]
    show S.read64 (S.setByte (S.SState.start S.genericOs).mem 0 1) 0 = 1
    simp only [S.read64]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [S.setByte, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.zero_add, S.SState.start, show ¬ ((1 : Nat) = 0) by omega,
        show ¬ ((2 : Nat) = 0) by omega, show ¬ ((3 : Nat) = 0) by omega,
        show ¬ ((4 : Nat) = 0) by omega, show ¬ ((5 : Nat) = 0) by omega,
        show ¬ ((6 : Nat) = 0) by omega, show ¬ ((7 : Nat) = 0) by omega, ↓reduceIte,
        Nat.mod_eq_of_lt (show (1 : Nat) < 256 by omega),
      Nat.zero_mod, zero_mul, pow_zero, mul_one, Nat.add_zero]
  have ht6regs : t6.reg .rdi = 0 ∧ t6.reg .rsi = 0 ∧ t6.reg .rdx = 1 ∧ t6.reg .r8 = 0 ∧
      t6.reg .r10 = 0 ∧ t6.reg .r9 = 0 := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
    have hne8 : ¬ ((GReg.rdx : S.GReg) = GReg.r8) := by
      intro hh
      cases hh
    have hnesi : ¬ ((GReg.rdx : S.GReg) = GReg.rsi) := by
      intro hh
      cases hh
    have hnedi : ¬ ((GReg.rdx : S.GReg) = GReg.rdi) := by
      intro hh
      cases hh
    simp only [ht6def, ht5def, ht4def, ht3def, ht2def, S.Thread.next, set_reg, ↓reduceIte, hread,
      hne8, hnesi, hnedi,
      show S.word 1 = 1 from Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega),
      show S.word (S.word 1) = 1 from Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)]
  have hstep6 := step_movRI (os := S.genericOs) (hw := hw) ht6 ht6facts.2.1 ht6facts.2.2.1 (by
    rw [ht6facts.1]
    exact hcode5) (by omega)
    (fun n hn => by
      have hb : ((t6.set .rax 1).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t7 : S.Thread := (t6.set .rax 1).next with ht7def
  set s7 := execSucc s6 0 t7 s6.mem with hs7def
  have ht7 : s7.threads 0 = some t7 := by
    rw [hs7def, execSucc_threads]
    simp only [↓reduceIte]
  have ht7facts : t7.rip = 6 ∧ t7.done = false ∧ t7.blocked = false ∧ t7.buf = [] ∧
      t7.entry = 0 :=
    ⟨rfl, ht6facts.2.1, ht6facts.2.2.1, rfl, ht6facts.2.2.2.2⟩
  have hrax7 : t7.reg .rax = 1 := rfl
  have hargs7 : t7.args = [0, 0, 1, 0, 0, 0] := by
    have hndi : ¬ ((GReg.rdi : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    have hnsi : ¬ ((GReg.rsi : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    have hndx : ¬ ((GReg.rdx : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    have hn10 : ¬ ((GReg.r10 : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    have hn8 : ¬ ((GReg.r8 : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    have hn9 : ¬ ((GReg.r9 : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    simp only [S.Thread.args, ht7def, S.Thread.next, set_reg, ↓reduceIte, ht6regs.1, ht6regs.2.1,
      ht6regs.2.2.1, ht6regs.2.2.2.1, ht6regs.2.2.2.2.1, ht6regs.2.2.2.2.2,
      hndi, hnsi, hndx, hn10, hn8, hn9]
  have ht7rdi : t7.reg .rdi = 0 := ht6regs.1
  have ht7rsi : t7.reg .rsi = 0 := ht6regs.2.1
  have ht7r8 : t7.reg .r8 = 0 := ht6regs.2.2.2.1
  have hstep7 := step_call (os := S.genericOs) (hw := hw) ht7 ht7facts.2.1 (by
    rw [ht7facts.1]
    exact hcode6) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    (by
      intro h
      rw [hrax7] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (by
      intro h
      rw [hrax7] at h
      change false = true at h
      cases h)
    (fun n hn => by
      have hb : t7.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (fun h => by cases h)
    pow64_pair.1
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax7]
      exact generic_answer_output_zero (args := t7.args) ht7rdi ht7rsi ht7r8) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s8 := S.callState S.genericOs hw s7 0 t7 0 [] with hs8def
  have hrun : S.SRun (M.simage (rText [.faults 1 none, .switch 10009 10009])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
        (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])] s8 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.cons hstep3
      (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.cons hstep6
        (S.SRun.cons hstep7 (S.SRun.nil _))))))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
        (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
      (M.simage (rText [.faults 1 none, .switch 10009 10009])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
      (s7, .call 0 (t7.reg .rax) t7.args 0 [])], s8,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.faults 1 none]) (n := 10009) hprint hentry (by omega) declsWF_faults)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s8, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.NoDownFlow [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
      (s7, .call 0 (t7.reg .rax) t7.args 0 [])] (M.simage (rText [.faults 1 none, .switch 10009 10009])) at hget
  have htr7 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
      (s7, .call 0 (t7.reg .rax) t7.args 0 [])][7]? =
      some (s7, .call 0 (t7.reg .rax) t7.args 0 []) := rfl
  have hio : (M.simage (rText [.faults 1 none, .switch 10009 10009])).io = S.genericContract.io := by
    show (M.scontract (rText [.faults 1 none, .switch 10009 10009])).io = S.genericContract.io
    simp only [CodeModel.scontract, rText_osOfText hprint hos, S.osCatalogue, Option.getD_some]
  have houtput : S.STrace.output [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
      (s7, .call 0 (t7.reg .rax) t7.args 0 [])] (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7 0 0 0 1 :=
    ⟨s7, 1, t7.args, 0, [], htr7, by rw [hio, hargs7]; rfl⟩
  have hop7none : S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
      (s7, .call 0 (t7.reg .rax) t7.args 0 [])] (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7 = none := by
    simp only [S.STrace.op, htr7, ht7, show (M.simage (rText [.faults 1 none, .switch 10009 10009])).ann t7.rip = none
      from by
      rw [ht7facts.1]
      exact hann6, Option.bind_some, Option.map_none]
  have haddr0 : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  have htaint : (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .rdx =
        (1 <<< 64) ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .rax = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .rdi = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .rsi = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .r8 = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .r10 = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).reg 0 .r9 = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).pc 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [S.STrace.taint, List.take_succ_cons, List.foldl_cons,
      List.foldl_nil, S.Taint.step,
      S.Taint.step0, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht1facts.1, ht2facts.1, ht3facts.1,
      ht4facts.1, ht5facts.1, ht6facts.1, haddr0, ht1facts.2.2.2.1, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5,
      S.Taint.zero, S.Taint.word, S.Taint.byte, S.Taint.pc, List.zip_nil_left, List.filter_nil,
      List.foldl_nil, ↓reduceIte, and_true,
      show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] <;> rfl
  have hargsLab : (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])] (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).args 0 =
      (1 <<< 64) := by
    simp only [S.Taint.args, htaint.1, htaint.2.1, htaint.2.2.1, htaint.2.2.2.1,
      htaint.2.2.2.2.1, htaint.2.2.2.2.2.1, htaint.2.2.2.2.2.2.1, htaint.2.2.2.2.2.2.2,
      List.foldl_cons, List.foldl_nil,
]
    rfl
  have hreads : (M.simage (rText [.faults 1 none, .switch 10009 10009])).io.reads 1 t7.args = some (0, 0) := by
    rw [hio, hargs7]
    rfl
  have houtLabel : S.STrace.outLabel [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0), (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4),
      (s6, .exec 0 5), (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
      (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7 0 =
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4), (s6, .exec 0 5),
        (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7).args 0 := by
    simp only [S.STrace.outLabel, htr7, ht7]
    rw [hrax7, hreads]
    simp only [S.Taint.range, List.range_zero, List.foldl_nil, Nat.or_zero]
  obtain ⟨hnd1, -⟩ := hget
  have hnotrel : ¬ S.DeclaredRelease [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0), (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4),
      (s6, .exec 0 5), (s7, .call 0 (t7.reg .rax) t7.args 0 [])]
      (M.simage (rText [.faults 1 none, .switch 10009 10009])) 7 0 0 := by
    intro hd
    have hrel := hd.1
    rw [hop7none] at hrel
    cases hrel
  obtain ⟨h1, -⟩ := hnd1 7 0 0 0 1 houtput
  have hflows := h1 hnotrel
  rw [houtLabel, hargsLab] at hflows
  have hpos : (0 : Nat) < 1 <<< 64 := by
    simp only [Nat.shiftLeft_eq, one_mul]
    exact pow64_pair.1
  simp only [S.LFlows, Nat.and_zero] at hflows
  omega

end Gabbro.Core.Goal.M1.RefS
