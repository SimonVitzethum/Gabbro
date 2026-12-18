module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  More one-step `sRunList` refuters (NV:232, indices `14`, `24`, `27`): a cryptographic
  operation without a key region, an undeclared domain switch, and a misaligned load.
-/

/-- NV:232 index `14` (`CryptoHygiene`): a crypto operation on key `0` with no key region. -/
theorem ref232_14 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10014 10014]) = false)
    (hforms : M.srules.forms (rText [.switch 10014 10014]) = [rText [.switch 10014 10014]])
    (hT : M.srules.template (rText [.switch 10014 10014]) =
      [(S.SInstr.movRI .rax 0, some (.crypto .rax none 0))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10014 10014]) ∧
      WellFormedText (rText [.switch 10014 10014]) ∧
      M.hwOkS (rText [.switch 10014 10014]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10014 10014])) os ∧ S.Runs (M.simage (rText [.switch 10014 10014])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10014 10014])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10014 10014])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10014 10014])) hw s).getD 14 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10014 10014])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10014 10014])).ann 0 = some (.crypto .rax none 0) := by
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
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10014 10014])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10014 10014])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10014) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.CryptoHygiene [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10014 10014])) at hget
  obtain ⟨_, _, _, hcrypto, _, _, _, _, _, _, _⟩ := hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10014 10014])) 0 =
      some (.crypto 0 none 0) := by
    rw [op_exec htr0 ht0 hann0]
    simp only [S.SOp.read, hreg0, Option.map_none]
  obtain ⟨halloc, -, -, -, -⟩ := hcrypto 0 0 none 0 hop0
  obtain ⟨c, size, label, ly, hopc, -⟩ := halloc
  have hopall : ∀ c, S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10014 10014])) c ≠ some (.alloc 0 size label 1 0 ly) := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      rw [hop0] at hc
      cases hc
    · have hnone : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][c]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [List.length_cons, List.length_nil]
          omega)
      have hopn : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)]
          (M.simage (rText [.switch 10014 10014])) c = none := by
        simp only [S.STrace.op, hnone]
      rw [hopn] at hc
      cases hc
  exact absurd hopc (hopall c)

/-- NV:232 index `24` (`SwitchesDeclared`): a switch to domain `1` from domain `0`. -/
theorem ref232_24 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10024 10024]) = false)
    (hforms : M.srules.forms (rText [.switch 10024 10024]) = [rText [.switch 10024 10024]])
    (hT : M.srules.template (rText [.switch 10024 10024]) =
      [(S.SInstr.movRI .rax 0, some (.switchDomain 1))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10024 10024]) ∧
      WellFormedText (rText [.switch 10024 10024]) ∧
      M.hwOkS (rText [.switch 10024 10024]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10024 10024])) os ∧ S.Runs (M.simage (rText [.switch 10024 10024])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10024 10024])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10024 10024])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10024 10024])) hw s).getD 24 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10024 10024])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10024 10024])).ann 0 = some (.switchDomain 1) := by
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
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10024 10024])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10024 10024])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10024) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.SwitchesDeclared [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10024 10024])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0)] 0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10024 10024])) 0 =
      some (.switchDomain 1) := by
    rw [op_exec htr0 ht0 hann0]
    rfl
  have hprint1 : ∀ d ∈ ([DeclLine.switch 10024 10024] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact declPrintable_switch 10024
  have hentry1 : ∀ d ∈ ([DeclLine.switch 10024 10024] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hctx : S.STrace.ctx [(S.SState.start S.genericOs, S.SEv.exec 0 0)]
      (M.simage (rText [.switch 10024 10024])) 0 0 = some 0 := by
    have hctxof : (M.simage (rText [.switch 10024 10024])).decl.ctxOf 0 = some 0 := by
      rw [image_ctxOf_of (rText_entries hprint1 hentry1)]
      simp only [↓reduceIte]
    have hentry0 : t0.entry = 0 := thread_start_facts.2.2.2.2
    simp only [S.STrace.ctx, S.STrace.threadAt, htr0, ht0, Option.bind_some, hentry0, hctxof]
  have hdom0 : (M.simage (rText [.switch 10024 10024])).decl.domain0 0 = 0 := by
    have h1 : domainsOfText (rText [.switch 10024 10024]) 0 = 0 := by
      show domainsOfText (printTextOf [DeclLine.switch 10024 10024] [p0Send]) 0 = 0
      rw [domainsOfText_printTextOf hprint1 rText_textOk (rText_ne _)]
      simp only [List.foldl_cons, List.foldl_nil]
    exact h1
  have hdom : S.DomainAt [(S.SState.start S.genericOs, S.SEv.exec 0 0)]
      (M.simage (rText [.switch 10024 10024])) 0 0 0 :=
    Or.inr ⟨fun s d' hs => absurd hs (Nat.not_succ_le_zero s), 0, hctx, hdom0⟩
  have hswf : (M.simage (rText [.switch 10024 10024])).decl.switches 0 1 = false := by
    have h1 : (Decl.ofText (rText [.switch 10024 10024])).switches 0 1 = false := by
      show (Decl.ofText (printTextOf [DeclLine.switch 10024 10024] [p0Send])).switches 0 1 =
        false
      rw [decl_switches_printTextOf hprint1 rText_textOk (rText_ne _)]
      rfl
    exact h1
  have hsw := hget 0 0 1 hthread0 hop0 0 hdom
  rw [hswf] at hsw
  cases hsw

/-- NV:232 index `27` (`Typed`): a load at address `1`. -/
theorem ref232_27 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 10027 10027]) = false)
    (hforms : M.srules.forms (rText [.switch 10027 10027]) = [rText [.switch 10027 10027]])
    (hT : M.srules.template (rText [.switch 10027 10027]) = [(S.SInstr.load .rax ⟨.rbx, 1⟩, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.switch 10027 10027]) ∧
      WellFormedText (rText [.switch 10027 10027]) ∧
      M.hwOkS (rText [.switch 10027 10027]) hw ∧
      S.OsOk (M.scontract (rText [.switch 10027 10027])) os ∧ S.Runs (M.simage (rText [.switch 10027 10027])) os hw tr ∧
      S.SRun (M.simage (rText [.switch 10027 10027])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.switch 10027 10027])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.switch 10027 10027])) hw s).getD 27 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_switch hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.switch 10027 10027])).code 0 = some (.load .rax ⟨.rbx, 1⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 10027 10027])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have hword1 : S.word 1 = 1 := Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)
  have haddr : t0.addr ⟨.rbx, 1⟩ = 1 := by
    simp only [S.Thread.addr, hreg0, Nat.zero_add, hword1]
  have hstep := step_load (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view (S.SState.start S.genericOs).mem)
          (t0.addr ⟨.rbx, 1⟩))).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0
    ((t0.set .rax (S.read64 (t0.view (S.SState.start S.genericOs).mem)
      (t0.addr ⟨.rbx, 1⟩))).next) (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.switch 10027 10027])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.switch 10027 10027])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    (wellFormed_rText_switch (n := 10027) (by omega)), hhw, osOk_switch, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.Typed [(S.SState.start S.genericOs, .exec 0 0)] (M.simage (rText [.switch 10027 10027])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have haccess : S.STrace.access [(S.SState.start S.genericOs, S.SEv.exec 0 0)]
      (M.simage (rText [.switch 10027 10027])) 0 = some ⟨0, 1, false, 0, false, false⟩ := by
    simp only [S.STrace.access, htr0, ht0, hcode0, hann0, haddr, S.isAtomicMark, Bool.false_and,
      Option.bind_some]
  obtain ⟨c, base, size, label, kind, purpose, ly, -, -, -, -, -, hmod⟩ :=
    hget 0 ⟨0, 1, false, 0, false, false⟩ haccess
  have hmod' : (1 : Nat) % 8 = 0 := hmod
  omega

end Gabbro.Core.Goal.M1.RefS
