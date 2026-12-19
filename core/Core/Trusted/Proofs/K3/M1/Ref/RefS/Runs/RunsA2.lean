module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Further one-step `sRunList` refuters (NV:232, indices `10`–`13`): a false clause, an
  unmarked requirement, and a use of an answer never given.
-/

/-- NV:232 index `10` (`ClausesKept`): a clause mark on register `rax = 0`. -/
theorem ref232_10 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10010 10010]) = false)
    (hforms : M.srules.forms (rText [.switch 10010 10010]) = [rText [.switch 10010 10010]])
    (hT : M.srules.template (rText [.switch 10010 10010]) =
      [(S.SInstr.movRI .rax 0, some (.clause .rax))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10010 10010]) ∧
      WellFormedText (rText [.switch 10010 10010]) ∧
      M.hwOkS (rText [.switch 10010 10010]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10010 10010])) os ∧ S.Runs (M.simage (rText [.switch 10010 10010])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10010 10010])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10010 10010])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10010 10010])) hw s).getD 10 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10010 10010])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10010 10010])).ann 0 = some (.clause .rax) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hstep := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; exact List.not_mem_nil 0)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10010 10010])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10010 10010])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10010) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.ClausesKept [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10010 10010])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10010 10010])) 0 =
      some (.clause false) := by
    rw [op_exec htr0 ht0 hann0]
    simp only [S.SOp.read, hreg0]
    rfl
  exact absurd (hget 0 false hop0) Bool.false_ne_true

/-- NV:232 index `11` (`Required`): a requirement never marked. -/
theorem ref232_11 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10011 10011]) = false)
    (hforms : M.srules.forms (rText [.switch 10011 10011]) = [rText [.switch 10011 10011]])
    (hT : M.srules.template (rText [.switch 10011 10011]) =
      [(S.SInstr.movRI .rax 0, some (.require 7))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10011 10011]) ∧
      WellFormedText (rText [.switch 10011 10011]) ∧
      M.hwOkS (rText [.switch 10011 10011]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10011 10011])) os ∧ S.Runs (M.simage (rText [.switch 10011 10011])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10011 10011])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10011 10011])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10011 10011])) hw s).getD 11 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10011 10011])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10011 10011])).ann 0 = some (.require 7) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; exact List.not_mem_nil 0)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10011 10011])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10011 10011])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10011) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.Required [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10011 10011])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10011 10011])) 0 =
      some (.require 7) := by
    rw [op_exec htr0 ht0 hann0]
    rfl
  obtain ⟨j, -, hj, -⟩ := hget 0 7 hop0
  have hlt := shb_lt hj
  omega

/-- NV:232 index `12` (`AskProvenance`): a use of an answer never asked. -/
theorem ref232_12 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10012 10012]) = false)
    (hforms : M.srules.forms (rText [.switch 10012 10012]) = [rText [.switch 10012 10012]])
    (hT : M.srules.template (rText [.switch 10012 10012]) =
      [(S.SInstr.movRI .rax 0, some (.use 0 .rax))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10012 10012]) ∧
      WellFormedText (rText [.switch 10012 10012]) ∧
      M.hwOkS (rText [.switch 10012 10012]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10012 10012])) os ∧ S.Runs (M.simage (rText [.switch 10012 10012])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10012 10012])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10012 10012])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10012 10012])) hw s).getD 12 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10012 10012])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10012 10012])).ann 0 = some (.use 0 .rax) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hstep := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; exact List.not_mem_nil 0)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10012 10012])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10012 10012])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10012) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.AskProvenance [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10012 10012])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0)] 0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10012 10012])) 0 =
      some (.use 0 0) := by
    rw [op_exec htr0 ht0 hann0]
    simp only [S.SOp.read, hreg0]
  obtain ⟨j, -, hj, -, -⟩ := hget 0 0 0 0 hthread0 hop0
  omega

/-- NV:232 index `13` (`Current`): a use of an answer never given. -/
theorem ref232_13 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10013 10013]) = false)
    (hforms : M.srules.forms (rText [.switch 10013 10013]) = [rText [.switch 10013 10013]])
    (hT : M.srules.template (rText [.switch 10013 10013]) =
      [(S.SInstr.movRI .rax 0, some (.use 0 .rax))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10013 10013]) ∧
      WellFormedText (rText [.switch 10013 10013]) ∧
      M.hwOkS (rText [.switch 10013 10013]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10013 10013])) os ∧ S.Runs (M.simage (rText [.switch 10013 10013])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10013 10013])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10013 10013])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10013 10013])) hw s).getD 13 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10013 10013])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10013 10013])).ann 0 = some (.use 0 .rax) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hstep := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; exact List.not_mem_nil 0)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10013 10013])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10013 10013])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10013) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.Current [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10013 10013])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0)] 0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10013 10013])) 0 =
      some (.use 0 0) := by
    rw [op_exec htr0 ht0 hann0]
    simp only [S.SOp.read, hreg0]
  obtain ⟨j, -, hj, -, -, -⟩ := hget 0 0 0 0 hthread0 hop0
  omega

end Gabbro.Core.Goal.M1.RefS
