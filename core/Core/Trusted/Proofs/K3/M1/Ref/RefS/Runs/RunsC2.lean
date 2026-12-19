module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF3
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over an output call (NV:232, index `21`): a released
  output nobody may release.
-/

/-- NV:232 index `21` (`ReleasesDeclared`): a released output with no release declared. -/
theorem ref232_21 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10021 10021]) = false)
    (hforms : M.srules.forms (rText [.switch 10021 10021]) = [rText [.switch 10021 10021]])
    (hT : M.srules.template (rText [.switch 10021 10021]) =
      [(S.SInstr.movRI .rdi 0, none), (S.SInstr.movRI .rsi 0, none),
        (S.SInstr.movRI .rdx 0, none), (S.SInstr.movRI .r8 0, none),
        (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, some .released)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10021 10021]) ∧
      WellFormedText (rText [.switch 10021 10021]) ∧
      M.hwOkS (rText [.switch 10021 10021]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10021 10021])) os ∧ S.Runs (M.simage (rText [.switch 10021 10021])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10021 10021])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10021 10021])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10021 10021])) hw s).getD 21 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10021 10021])).code 0 = some (.movRI .rdi 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.switch 10021 10021])).code 1 = some (.movRI .rsi 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.switch 10021 10021])).code 2 = some (.movRI .rdx 0) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.switch 10021 10021])).code 3 = some (.movRI .r8 0) := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode4 : (M.simage (rText [.switch 10021 10021])).code 4 = some (.movRI .rax 1) := by
    rw [(image_code_of hforms hT 4).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode5 : (M.simage (rText [.switch 10021 10021])).code 5 = some .syscall := by
    rw [(image_code_of hforms hT 5).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann5 : (M.simage (rText [.switch 10021 10021])).ann 5 = some .released := by
    rw [(image_code_of hforms hT 5).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rdi 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) List.not_mem_nil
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
      omega) List.not_mem_nil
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
      omega) List.not_mem_nil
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
      omega) List.not_mem_nil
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
      omega) List.not_mem_nil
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
    exact hcode5)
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
      exact generic_answer_output_zero (args := t5.args) rfl rfl rfl) List.not_mem_nil
  set s6 := S.callState S.genericOs hw s5 0 t5 0 [] with hs6def
  have hrun : S.SRun (M.simage (rText [.switch 10021 10021])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .exec 0 3), (s4, .exec 0 4),
        (s5, .call 0 (t5.reg .rax) t5.args 0 [])] s6 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2
      (S.SRun.cons hstep3 (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.nil _))))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
        (s3, .exec 0 3), (s4, .exec 0 4),
        (s5, .call 0 (t5.reg .rax) t5.args 0 [])]
      (M.simage (rText [.switch 10021 10021])) hw hw.confined :=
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
    (wellFormed_rText_switch (n := 10021) (Nat.le_of_ble_eq_true rfl)),
    hhw, osOk_switch, ⟨⟨s6, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.ReleasesDeclared [(S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])] (M.simage (rText [.switch 10021 10021])) at hget
  have htr5 : [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1), (s2, .exec 0 2),
      (s3, .exec 0 3), (s4, .exec 0 4), (s5, .call 0 (t5.reg .rax) t5.args 0 [])][5]? =
      some (s5, .call 0 (t5.reg .rax) t5.args 0 []) := rfl
  have hprint1 : ∀ d ∈ ([DeclLine.switch 10021 10021] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch 10021
  have hos1 : ∀ d ∈ ([DeclLine.switch 10021 10021] : List DeclLine), ∀ m,
      d ≠ DeclLine.os m := by
    intro d hd m h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hentry1 : ∀ d ∈ ([DeclLine.switch 10021 10021] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hdur1 : ∀ d ∈ ([DeclLine.switch 10021 10021] : List DeclLine), ∀ b m,
      d ≠ DeclLine.durable b m := by
    intro d hd b m h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hrowsText1 : rowsOfText (rText [.switch 10021 10021]) = [] := by
    show rowsOfText (printTextOf [.switch 10021 10021] [p0Send, .stop]) = []
    rw [rowsOfText_printTextOf hprint1 rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hio : (M.simage (rText [.switch 10021 10021])).io = S.genericContract.io := by
    show (M.scontract (rText [.switch 10021 10021])).io = S.genericContract.io
    rw [rText_scontract hprint1 hos1 hdur1 (by rw [hrowsText1]; exact List.not_mem_nil)
      (by rw [hrowsText1]; exact List.not_mem_nil)]
  have houtput : S.STrace.output [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])] (M.simage (rText [.switch 10021 10021])) 5 0 0 0 0 :=
    ⟨s5, 1, t5.args, 0, [], htr5, by rw [hio, hargs5]; rfl⟩
  have hop5 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])] (M.simage (rText [.switch 10021 10021])) 5 = some .released := by
    rw [op_call htr5 ht5 (show (M.simage (rText [.switch 10021 10021])).ann t5.rip = some .released from by
      rw [ht5facts.1]
      exact hann5)]
    rfl
  have hctxOf0 : (M.simage (rText [.switch 10021 10021])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of (rText_entries hprint1 hentry1)]
    simp only [↓reduceIte]
  have hctx5 : S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0), (s1, .exec 0 1),
      (s2, .exec 0 2), (s3, .exec 0 3), (s4, .exec 0 4),
      (s5, .call 0 (t5.reg .rax) t5.args 0 [])] (M.simage (rText [.switch 10021 10021])) 5 0 = some 0 := by
    simp only [S.STrace.ctx, S.STrace.threadAt, htr5, ht5, Option.bind_some,
      ht5facts.2.2.2.2, hctxOf0]
  obtain ⟨c, hctx, hrelc⟩ := hget.1 5 0 0 0 0 houtput hop5
  rw [hctx5] at hctx
  cases hctx
  have hrelfalse : (M.simage (rText [.switch 10021 10021])).decl.release 0 0 = false := by
    have h1 : (Decl.ofText (rText [.switch 10021 10021])).release 0 0 = false := by
      show (Decl.ofText (printTextOf [DeclLine.switch 10021 10021] [p0Send, .stop])).release 0 0 =
        false
      rw [decl_release_printTextOf hprint1 rText_textOk (rText_ne _)]
      simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact h1
  rw [hrelfalse] at hrelc
  cases hrelc

end Gabbro.Core.Goal.M1.RefS
