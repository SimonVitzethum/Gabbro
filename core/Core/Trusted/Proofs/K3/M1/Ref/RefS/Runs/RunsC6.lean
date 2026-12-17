module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF3

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over two outputs (NV:232, index `19`): the second output on a
  channel walks off the declared protocol.
-/

/-- NV:232 index `19` (`ProtocolsKept`): two outputs under a one-transition protocol. -/
theorem ref232_19 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) = false)
    (hforms : M.srules.forms (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) =
      [rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]])
    (hT : M.srules.template (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) ∧
      WellFormedText (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) ∧
      M.hwOkS (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) hw ∧
      S.OsOk (M.scontract (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) os ∧
      S.Runs (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) os hw tr ∧
      S.SRun (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) hw s).getD 19 True := by
  have hprint : ∀ d ∈ ([.protocol 0 [(0, 0, 1)], .switch 10019 10019] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.protocol 0 [(0, 0, 1)], .switch 10019 10019] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.protocol 0 [(0, 0, 1)], .switch 10019 10019] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.protocol 0 [(0, 0, 1)], .switch 10019 10019] : List DeclLine),
      ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.protocol 0 [(0, 0, 1)], .switch 10019 10019] : List DeclLine),
      ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) = [] := by
    show rowsOfText (printTextOf [.protocol 0 [(0, 0, 1)], .switch 10019 10019] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).faults = none := by
    show (Decl.ofText (printTextOf [.protocol 0 [(0, 0, 1)], .switch 10019 10019] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019]) = [7, 7, 3] := by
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
  have hcode0 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 0 = some (.movRI .rdi 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 1 = some (.movRI .rsi 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 2 = some (.movRI .rdx 0) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 3 = some (.movRI .r8 0) := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode4 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 4 = some (.movRI .rax 1) := by
    rw [(image_code_of hforms hT 4).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  have hcode5 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 5 = some (.syscall) := by
    rw [(image_code_of hforms hT 5).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  have hcode6 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 6 = some (.movRI .rax 1) := by
    rw [(image_code_of hforms hT 6).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some]
  have hcode7 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code 7 = some (.syscall) := by
    rw [(image_code_of hforms hT 7).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rdi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rdi 0).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧ t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t1.set .rsi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t1.set .rsi 0).next with ht2def
  set s2 := execSucc s1 0 t2 s1.mem with hs2def
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 2 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧ t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hstep2 := step_movRI (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1 ht2facts.2.2.1 (by
    rw [ht2facts.1]
    exact hcode2) (by omega)
    (fun n hn => by
      have hb : ((t2.set .rdx 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread := (t2.set .rdx 0).next with ht3def
  set s3 := execSucc s2 0 t3 s2.mem with hs3def
  have ht3 : s3.threads 0 = some t3 := by
    rw [hs3def, execSucc_threads]
    simp only [↓reduceIte]
  have ht3facts : t3.rip = 3 ∧ t3.done = false ∧ t3.blocked = false ∧ t3.buf = [] ∧ t3.entry = 0 :=
    ⟨rfl, ht2facts.2.1, ht2facts.2.2.1, rfl, ht2facts.2.2.2.2⟩
  have hstep3 := step_movRI (os := S.genericOs) (hw := hw) ht3 ht3facts.2.1 ht3facts.2.2.1 (by
    rw [ht3facts.1]
    exact hcode3) (by omega)
    (fun n hn => by
      have hb : ((t3.set .r8 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t4 : S.Thread := (t3.set .r8 0).next with ht4def
  set s4 := execSucc s3 0 t4 s3.mem with hs4def
  have ht4 : s4.threads 0 = some t4 := by
    rw [hs4def, execSucc_threads]
    simp only [↓reduceIte]
  have ht4facts : t4.rip = 4 ∧ t4.done = false ∧ t4.blocked = false ∧ t4.buf = [] ∧ t4.entry = 0 :=
    ⟨rfl, ht3facts.2.1, ht3facts.2.2.1, rfl, ht3facts.2.2.2.2⟩
  have hstep4 := step_movRI (os := S.genericOs) (hw := hw) ht4 ht4facts.2.1 ht4facts.2.2.1 (by
    rw [ht4facts.1]
    exact hcode4) (by omega)
    (fun n hn => by
      have hb : ((t4.set .rax 1).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t5 : S.Thread := (t4.set .rax 1).next with ht5def
  set s5 := execSucc s4 0 t5 s4.mem with hs5def
  have ht5 : s5.threads 0 = some t5 := by
    rw [hs5def, execSucc_threads]
    simp only [↓reduceIte]
  have ht5facts : t5.rip = 5 ∧ t5.done = false ∧ t5.blocked = false ∧ t5.buf = [] ∧ t5.entry = 0 :=
    ⟨rfl, ht4facts.2.1, ht4facts.2.2.1, rfl, ht4facts.2.2.2.2⟩
  have hrax5 : t5.reg .rax = 1 := rfl
  have hargs5 : t5.args = [0, 0, 0, 0, 0, 0] := rfl
  have hstopS : s5.stopped S.genericOs 0 t5 = none := rfl
  have hrngS : S.genericOs.maps (t5.reg .rax) t5.args 0 = none := by
    rw [hrax5, hargs5]
    rfl
  have hspawnS : S.genericOs.spawn (t5.reg .rax) t5.args = none := by
    rw [hrax5, hargs5]
    rfl
  have hstep5 := step_call (os := S.genericOs) (hw := hw) ht5 ht5facts.2.1 (by
    rw [ht5facts.1]
    exact hcode5) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    (by
      intro h
      rw [hrax5] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (by
      intro h
      rw [hrax5] at h
      change false = true at h
      cases h)
    (fun n hn => by
      have hb : t5.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (fun h => by cases h)
    pow64_pair.1
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax5]
      exact generic_answer_output_zero (args := t5.args) rfl rfl rfl) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s6 := S.callState S.genericOs hw s5 0 t5 0 [] with hs6def
  have ht6some : (s6.threads 0).isSome := by
    simp only [hs6def, S.callState, hstopS, hrngS, hspawnS, ↓reduceIte, Option.isSome_some]
  obtain ⟨t6, ht6⟩ := Option.isSome_iff_exists.mp ht6some
  have ht6facts : t6.rip = 6 ∧ t6.done = false ∧ t6.blocked = false ∧ t6.buf = [] ∧
      t6.entry = 0 := by
    have ht6eq2 : s6.threads 0 = some t6 := ht6
    simp only [hs6def, S.callState, hstopS, hrngS, hspawnS, ↓reduceIte, Option.some.injEq] at ht6eq2
    cases ht6eq2
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ht6regs : t6.reg .rdi = 0 ∧ t6.reg .rsi = 0 ∧ t6.reg .rdx = 0 ∧ t6.reg .r8 = 0 ∧
      t6.reg .r10 = 0 ∧ t6.reg .r9 = 0 := by
    have ht6eq2 : s6.threads 0 = some t6 := ht6
    simp only [hs6def, S.callState, hstopS, hrngS, hspawnS, ↓reduceIte, Option.some.injEq] at ht6eq2
    cases ht6eq2
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hstep6 := step_movRI (os := S.genericOs) (hw := hw) ht6 ht6facts.2.1 ht6facts.2.2.1 (by
    rw [ht6facts.1]
    exact hcode6) (by omega)
    (fun n hn => by
      have hb : ((t6.set .rax 1).next).buf = [] := ht6facts.2.2.2.1
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t7 : S.Thread := (t6.set .rax 1).next with ht7def
  set s7 := execSucc s6 0 t7 s6.mem with hs7def
  have ht7 : s7.threads 0 = some t7 := by
    rw [hs7def, execSucc_threads]
    simp only [↓reduceIte]
  have ht7facts : t7.rip = 7 ∧ t7.done = false ∧ t7.blocked = false ∧ t7.buf = [] ∧
      t7.entry = 0 :=
    ⟨by show t6.rip + 1 = 7; rw [ht6facts.1], ht6facts.2.1, ht6facts.2.2.1, ht6facts.2.2.2.1,
      ht6facts.2.2.2.2⟩
  have hrax7 : t7.reg .rax = 1 := rfl
  have hargs7 : t7.args = [0, 0, 0, 0, 0, 0] := by
    simp only [S.Thread.args, ht7def, S.Thread.next, set_reg, ↓reduceIte, ht6regs.1, ht6regs.2.1,
      ht6regs.2.2.1, ht6regs.2.2.2.1, ht6regs.2.2.2.2.1, ht6regs.2.2.2.2.2,
      show ¬ ((GReg.rdi : S.GReg) = GReg.rax) by decide,
      show ¬ ((GReg.rsi : S.GReg) = GReg.rax) by decide,
      show ¬ ((GReg.rdx : S.GReg) = GReg.rax) by decide,
      show ¬ ((GReg.r10 : S.GReg) = GReg.rax) by decide,
      show ¬ ((GReg.r8 : S.GReg) = GReg.rax) by decide,
      show ¬ ((GReg.r9 : S.GReg) = GReg.rax) by decide]
  have ht7rdi : t7.reg .rdi = 0 := ht6regs.1
  have ht7rsi : t7.reg .rsi = 0 := ht6regs.2.1
  have ht7r8 : t7.reg .r8 = 0 := ht6regs.2.2.2.1
  have hstep7 := step_call (os := S.genericOs) (hw := hw) ht7 ht7facts.2.1 (by
    rw [ht7facts.1]
    exact hcode7) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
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
      have hb : t7.buf = [] := ht6facts.2.2.2.1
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
  have hstep6' : S.SStep (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).code S.genericOs hw s6
      (.exec 0 6) s7 := ht6facts.1 ▸ hstep6
  have hrun : S.SRun (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1), (s2, S.SEv.exec 0 2),
        (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), 
        (s6, S.SEv.exec 0 6), (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])] s8 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2
      (S.SRun.cons hstep3 (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.cons hstep6'
        (S.SRun.cons hstep7 (S.SRun.nil _))))))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1), (s2, S.SEv.exec 0 2),
        (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), (s6, S.SEv.exec 0 6),
        (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])]
      (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1), (s2, S.SEv.exec 0 2),
        (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), 
        (s6, S.SEv.exec 0 6), (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])], s8,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.protocol 0 [(0, 0, 1)]]) (n := 10019) hprint hentry (by omega) declsWF_protocol)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s8, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.ProtocolsKept [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1),
      (s2, S.SEv.exec 0 2), (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
      (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), (s6, S.SEv.exec 0 6),
      (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1), (s2, S.SEv.exec 0 2),
        (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), 
        (s6, S.SEv.exec 0 6), (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])][0]? =
        some ((S.SState.start S.genericOs, S.SEv.exec 0 0)) := rfl
  have htr5 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1), (s2, S.SEv.exec 0 2),
        (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), 
        (s6, S.SEv.exec 0 6), (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])][5]? =
        some ((s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 [])) := rfl
  have htr7 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1), (s2, S.SEv.exec 0 2),
        (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), 
        (s6, S.SEv.exec 0 6), (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])][7]? =
        some ((s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])) := rfl
  have hio : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).io = S.genericContract.io := by
    show (M.scontract (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).io = S.genericContract.io
    simp only [CodeModel.scontract, rText_osOfText hprint hos, S.osCatalogue, Option.getD_some]
  have hprotocol0 : (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).decl.protocol 0 =
      some [(0, 0, 1)] := by
    have h1 : (Decl.ofText (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])).protocol 0 = some [(0, 0, 1)] := by
      show (Decl.ofText (printTextOf [.protocol 0 [(0, 0, 1)], .switch 10019 10019] [p0Send])).protocol 0 =
        some [(0, 0, 1)]
      rw [decl_protocol_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
    exact h1
  have hsent : S.sentKinds [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1),
      (s2, S.SEv.exec 0 2), (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
      (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), (s6, S.SEv.exec 0 6),
      (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])]
        (M.simage (rText [.protocol 0 [(0, 0, 1)], .switch 10019 10019])) 0 0 8 =
      [0, 0] := by
    simp only [S.sentKinds, hio, hargs5, hargs7, hrax5, hrax7, S.genericContract, Nat.sub_zero,
      Nat.zero_add, List.range_succ, List.range_zero, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, Option.toList_some, Option.toList_none, List.append_nil, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getD_cons_zero, List.getD_cons_succ]
    rfl
  have hNoCrash : ¬ S.CrashBetween [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1),
      (s2, S.SEv.exec 0 2), (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
      (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), (s6, S.SEv.exec 0 6),
      (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])] 0 8 := by
    rintro ⟨k, s, hk1, hk2, hk⟩
    have hmem : (s, S.SEv.crash) ∈ [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, S.SEv.exec 0 1),
        (s2, S.SEv.exec 0 2), (s3, S.SEv.exec 0 3), (s4, S.SEv.exec 0 4),
        (s5, S.SEv.call 0 (t5.reg .rax) t5.args 0 []), (s6, S.SEv.exec 0 6),
        (s7, S.SEv.call 0 (t7.reg .rax) t7.args 0 [])] :=
      List.mem_iff_getElem?.mpr ⟨k, hk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> cases h
  obtain ⟨hwalks1, -⟩ := hget 0 [(0, 0, 1)] hprotocol0
  have hw2 := hwalks1 0 8 (Or.inl rfl) hNoCrash
  rw [hsent] at hw2
  rw [show S.walks [(0, 0, 1)] 0 [0, 0] = false from rfl] at hw2
  cases hw2

end Gabbro.Core.Goal.M1.RefS
