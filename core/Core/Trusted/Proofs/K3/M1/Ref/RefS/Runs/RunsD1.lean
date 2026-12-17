module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over a fault and a domain switch (NV:232, index `7`): the loaded
  fault word survives into the new domain in a register.
-/

/-- NV:232 index `7` (`Erasure`): a fault-loaded register not cleared at a domain switch. -/
theorem ref232_7 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.faults 1 none, .switch 10007 10007]) = false)
    (hforms : M.srules.forms (rText [.faults 1 none, .switch 10007 10007]) =
      [rText [.faults 1 none, .switch 10007 10007]])
    (hT : M.srules.template (rText [.faults 1 none, .switch 10007 10007]) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none),
        (S.SInstr.movRI .rbx 0, some (.switchDomain 1))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.faults 1 none, .switch 10007 10007]) ∧
      WellFormedText (rText [.faults 1 none, .switch 10007 10007]) ∧
      M.hwOkS (rText [.faults 1 none, .switch 10007 10007]) hw ∧
      S.OsOk (M.scontract (rText [.faults 1 none, .switch 10007 10007])) os ∧
      S.Runs (M.simage (rText [.faults 1 none, .switch 10007 10007])) os hw tr ∧
      S.SRun (M.simage (rText [.faults 1 none, .switch 10007 10007])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.faults 1 none, .switch 10007 10007])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.faults 1 none, .switch 10007 10007])) hw s).getD 7 True := by
  have hprint : ∀ d ∈ ([.faults 1 none, .switch 10007 10007] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.faults 1 none, .switch 10007 10007] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.faults 1 none, .switch 10007 10007] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.faults 1 none, .switch 10007 10007] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.faults 1 none, .switch 10007 10007] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.faults 1 none, .switch 10007 10007]) = [] := by
    show rowsOfText (printTextOf [.faults 1 none, .switch 10007 10007] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.faults 1 none, .switch 10007 10007])).faults = some (1, none) := by
    show (Decl.ofText (printTextOf [.faults 1 none, .switch 10007 10007] [p0Send])).faults = some (1, none)
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.faults 1 none, .switch 10007 10007]) = [7, 7] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
    rfl
  obtain ⟨hw, hhw, -, hfaultT, -, -, -, -, -, -, -, -, -, -, -⟩ :=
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
  have hcode0 : (M.simage (rText [.faults 1 none, .switch 10007 10007])).code 0 = some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.faults 1 none, .switch 10007 10007])).code 1 = some (.movRI .rbx 0) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann1 : (M.simage (rText [.faults 1 none, .switch 10007 10007])).ann 1 = some (.switchDomain 1) := by
    rw [(image_code_of hforms hT 1).2]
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
  have hstep0 : S.SStep (M.simage (rText [.faults 1 none, .switch 10007 10007])).code S.genericOs hw
      (S.SState.start S.genericOs) (.fault 0 1) s1 :=
    S.SStep.fault hfaultT (by omega)
  have ht1 : s1.threads 0 = some t0 := rfl
  have ht1facts : t0.rip = 0 ∧ t0.done = false ∧ t0.blocked = false ∧ t0.buf = [] ∧ t0.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have haddr0 : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  have hread : S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩) = 1 := by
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
  have ht2 : s2.threads 0 = some t2 := by
    rw [hs2def, execSucc_threads]
    simp only [↓reduceIte]
  have ht2facts : t2.rip = 1 ∧ t2.done = false ∧ t2.blocked = false ∧ t2.buf = [] ∧ t2.entry = 0 :=
    ⟨rfl, ht1facts.2.1, ht1facts.2.2.1, rfl, ht1facts.2.2.2.2⟩
  have hstep2 := step_movRI (os := S.genericOs) (hw := hw) ht2 ht2facts.2.1 ht2facts.2.2.1 (by
    rw [ht2facts.1]
    exact hcode1) (by omega)
    (fun n hn => by
      have hb : ((t2.set .rbx 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread := (t2.set .rbx 0).next with ht3def
  set s3 := execSucc s2 0 t3 s2.mem with hs3def
  have ht3 : s3.threads 0 = some t3 := by
    rw [hs3def, execSucc_threads]
    simp only [↓reduceIte]
  have hrun : S.SRun (M.simage (rText [.faults 1 none, .switch 10007 10007])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1)] s3 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.nil _)))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1)]
      (M.simage (rText [.faults 1 none, .switch 10007 10007])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1)], s3,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.faults 1 none]) (n := 10007) hprint hentry (by omega) declsWF_faults)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s3, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.Erasure [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1)]
    (M.simage (rText [.faults 1 none, .switch 10007 10007])) s3 at hget
  obtain ⟨-, hswitch⟩ := hget
  have htr2 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1)][2]? = some (s2, .exec 0 1) := rfl
  have hthread2 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1)] 2 = some 0 := by
    simp only [S.STrace.thread, htr2, Option.bind_some]
  have hop2 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1)] (M.simage (rText [.faults 1 none, .switch 10007 10007])) 2 = some (.switchDomain 1) := by
    rw [op_exec htr2 ht2 (show (M.simage (rText [.faults 1 none, .switch 10007 10007])).ann t2.rip =
      some (.switchDomain 1) from by
      rw [ht2facts.1]
      exact hann1)]
    rfl
  have hword1 : S.word 1 = 1 := Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)
  have hrax3 : t3.reg .rax = 1 := by
    show S.word (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩)) = 1
    rw [hread]
    exact hword1
  obtain ⟨-, -, hregs, -, -, -⟩ := hswitch 2 0 1 hthread2 hop2
  have hrax0 := (hregs t3 rfl ht3).1 .rax (by decide)
  rw [hrax3] at hrax0
  omega

end Gabbro.Core.Goal.M1.RefS
