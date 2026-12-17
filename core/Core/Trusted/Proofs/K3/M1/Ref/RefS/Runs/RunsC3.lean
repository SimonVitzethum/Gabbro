module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF3
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over an output call (NV:232, index `20`): an output on a channel
  outside the declared reach.
-/

/-- NV:232 index `20` (`ReachKept`): an output with empty declared reach. -/
theorem ref232_20 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) = false)
    (hforms : M.srules.forms (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) =
      [rText [.sends 0 [], .asks 0 [], .switch 10020 10020]])
    (hT : M.srules.template (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) ∧
      WellFormedText (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) ∧
      M.hwOkS (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) hw ∧
      S.OsOk (M.scontract (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) os ∧
      S.Runs (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) os hw tr ∧
      S.SRun (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) hw s).getD 20 True := by
  have hprint : ∀ d ∈ ([.sends 0 [], .asks 0 [], .switch 10020 10020] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.sends 0 [], .asks 0 [], .switch 10020 10020] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.sends 0 [], .asks 0 [], .switch 10020 10020] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.sends 0 [], .asks 0 [], .switch 10020 10020] : List DeclLine),
      ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.sends 0 [], .asks 0 [], .switch 10020 10020] : List DeclLine),
      ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) = [] := by
    show rowsOfText (printTextOf [.sends 0 [], .asks 0 [], .switch 10020 10020] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).faults = none := by
    show (Decl.ofText (printTextOf [.sends 0 [], .asks 0 [], .switch 10020 10020] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.sends 0 [], .asks 0 [], .switch 10020 10020]) = [7, 7, 3] := by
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
  have hcode0 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).code 0 = some (.movRI .rdi 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).code 1 = some (.movRI .rsi 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).code 2 = some (.movRI .rdx 0) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).code 3 = some (.movRI .r8 0) := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode4 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).code 4 = some (.movRI .rax 1) := by
    rw [(image_code_of hforms hT 4).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode5 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).code 5 = some .syscall := by
    rw [(image_code_of hforms hT 5).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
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
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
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
  have ht5facts : t5.rip = 5 ∧ t5.done = false ∧ t5.blocked = false ∧ t5.buf = [] ∧
      t5.entry = 0 :=
    ⟨rfl, ht4facts.2.1, ht4facts.2.2.1, rfl, ht4facts.2.2.2.2⟩
  have hrax5 : t5.reg .rax = 1 := rfl
  have hargs5 : t5.args = [0, 0, 0, 0, 0, 0] := rfl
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
  have hrun : S.SRun (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .exec 0 3), (s4, .exec 0 4),
        (s5, .call 0 (t5.reg .rax) t5.args 0 [])] s6 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2
      (S.SRun.cons hstep3 (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.nil _))))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .exec 0 3), (s4, .exec 0 4),
        (s5, .call 0 (t5.reg .rax) t5.args 0 [])]
      (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])], s6,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.sends 0 [], .asks 0 []]) (n := 10020) hprint hentry (by omega) declsWF_reach)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s6, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.ReachKept [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])]
        (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) at hget
  have htr5 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .exec 0 3), (s4, .exec 0 4), (s5, .call 0 (t5.reg .rax) t5.args 0 [])][5]? =
      some (s5, .call 0 (t5.reg .rax) t5.args 0 []) := rfl
  have hio : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).io = S.genericContract.io := by
    show (M.scontract (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).io = S.genericContract.io
    simp only [CodeModel.scontract, rText_osOfText hprint hos, S.osCatalogue, Option.getD_some]
  have houtput : S.STrace.output [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])]
      (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) 5 0 0 0 0 :=
    ⟨s5, 1, t5.args, 0, [], htr5, by rw [hio, hargs5]; rfl⟩
  have hthread5 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])] 5 = some 0 := by
    simp only [S.STrace.thread, htr5, Option.bind_some]
  have hctxOf0 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of (rText_entries hprint hentry)]
    simp only [↓reduceIte]
  have hctx5 : S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])]
      (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])) 5 0 = some 0 := by
    simp only [S.STrace.ctx, S.STrace.threadAt, htr5, ht5, Option.bind_some,
      ht5facts.2.2.2.2, hctxOf0]
  have hreach0 : (M.simage (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).decl.reach 0 = some ([], []) := by
    have h1 : (Decl.ofText (rText [.sends 0 [], .asks 0 [], .switch 10020 10020])).reach 0 = some ([], []) := by
      show (Decl.ofText (printTextOf [.sends 0 [], .asks 0 [], .switch 10020 10020] [p0Send])).reach 0 = some ([], [])
      rw [decl_reach_printTextOf hprint rText_textOk (rText_ne _)]
      rfl
    exact h1
  obtain ⟨hout, -, -, -⟩ := hget 5 0 0 [] [] hthread5 hctx5 hreach0
  exact absurd (hout 0 0 0 houtput) List.not_mem_nil

end Gabbro.Core.Goal.M1.RefS
