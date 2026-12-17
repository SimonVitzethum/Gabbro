module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuter over a fault-loaded store (NV:232, index `25`): phantom-labelled
  data stored into a label-`0` region.
-/

/-- NV:232 index `25` (`StoresWithinLabel`): a fault word stored into a label-0 region. -/
theorem ref232_25 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.faults 1 none, .switch 10025 10025]) = false)
    (hforms : M.srules.forms (rText [.faults 1 none, .switch 10025 10025]) =
      [rText [.faults 1 none, .switch 10025 10025]])
    (hT : M.srules.template (rText [.faults 1 none, .switch 10025 10025]) =
      [(S.SInstr.load .rsi ⟨.rbx, 0⟩, none), (S.SInstr.movRI .rbx 4096, none),
        (S.SInstr.movRI .rcx 8, none),
        (S.SInstr.movRI .rax 0, some (.alloc .rbx .rcx 0 0 0)),
        (S.SInstr.store ⟨.rbx, 0⟩ .rsi, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.faults 1 none, .switch 10025 10025]) ∧
      WellFormedText (rText [.faults 1 none, .switch 10025 10025]) ∧
      M.hwOkS (rText [.faults 1 none, .switch 10025 10025]) hw ∧
      S.OsOk (M.scontract (rText [.faults 1 none, .switch 10025 10025])) os ∧
      S.Runs (M.simage (rText [.faults 1 none, .switch 10025 10025])) os hw tr ∧
      S.SRun (M.simage (rText [.faults 1 none, .switch 10025 10025])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.faults 1 none, .switch 10025 10025])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.faults 1 none, .switch 10025 10025])) hw s).getD 25 True := by
  have hprint : ∀ d ∈ ([.faults 1 none, .switch 10025 10025] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.faults 1 none, .switch 10025 10025] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.faults 1 none, .switch 10025 10025] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.faults 1 none, .switch 10025 10025] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.faults 1 none, .switch 10025 10025] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.faults 1 none, .switch 10025 10025]) = [] := by
    show rowsOfText (printTextOf [.faults 1 none, .switch 10025 10025] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.faults 1 none, .switch 10025 10025])).faults = some (1, none) := by
    show (Decl.ofText (printTextOf [.faults 1 none, .switch 10025 10025] [p0Send])).faults = some (1, none)
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hne : ¬ ((some (1, none) : Option (Nat × Option Nat)) = none) := by
    intro hh
    cases hh
  have hrows : M.rowsOfS (rText [.faults 1 none, .switch 10025 10025]) = [7, 7] := by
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
  have hcode0 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).code 0 = some (.load .rsi ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).code 1 = some (.movRI .rbx 4096) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode2 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).code 2 = some (.movRI .rcx 8) := by
    rw [(image_code_of hforms hT 2).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode3 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).code 3 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 3).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hcode4 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).code 4 = some (.store ⟨.rbx, 0⟩ .rsi) := by
    rw [(image_code_of hforms hT 4).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).ann 1 = none := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  have hann2 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).ann 2 = none := by
    rw [(image_code_of hforms hT 2).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  have hann3 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).ann 3 = some (.alloc .rbx .rcx 0 0 0) := by
    rw [(image_code_of hforms hT 3).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  have hann4 : (M.simage (rText [.faults 1 none, .switch 10025 10025])).ann 4 = none := by
    rw [(image_code_of hforms hT 4).2]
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
  have hstep0 : S.SStep (M.simage (rText [.faults 1 none, .switch 10025 10025])).code S.genericOs hw
      (S.SState.start S.genericOs) (.fault 0 1) s1 :=
    S.SStep.fault hfaultT (by omega)
  have ht1 : s1.threads 0 = some t0 := rfl
  have ht1facts : t0.rip = 0 ∧ t0.done = false ∧ t0.blocked = false ∧ t0.buf = [] ∧ t0.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hstep1 := step_load (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rsi (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next).buf = [] :=
        rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t2 : S.Thread := (t0.set .rsi (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next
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
      have hb : ((t2.set .rbx 4096).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t3 : S.Thread := (t2.set .rbx 4096).next with ht3def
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
      have hb : ((t3.set .rcx 8).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t4 : S.Thread := (t3.set .rcx 8).next with ht4def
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
      have hb : ((t4.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t5 : S.Thread := (t4.set .rax 0).next with ht5def
  set s5 := execSucc s4 0 t5 s4.mem with hs5def
  have ht5 : s5.threads 0 = some t5 := by
    rw [hs5def, execSucc_threads]
    simp only [↓reduceIte]
  have ht5facts : t5.rip = 4 ∧ t5.done = false ∧ t5.blocked = false ∧ t5.buf = [] ∧ t5.entry = 0 :=
    ⟨rfl, ht4facts.2.1, ht4facts.2.2.1, rfl, ht4facts.2.2.2.2⟩
  have hstep5 := step_store (os := S.genericOs) (hw := hw) ht5 ht5facts.2.1 ht5facts.2.2.1 (by
    rw [ht5facts.1]
    exact hcode4) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : t5.buf = [] := ht5facts.2.2.2.1
      rw [hb]
      show ([⟨t5.addr ⟨.rbx, 0⟩, S.bytesOf (t5.reg .rsi)⟩] : List S.Pending).length ≤ n + 1
      simp only [List.length_cons, List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s6 := execSucc s5 0
    { t5.next with buf := t5.buf ++ [⟨t5.addr ⟨.rbx, 0⟩, S.bytesOf (t5.reg .rsi)⟩] } s5.mem
    with hs6def
  have hrun : S.SRun (M.simage (rText [.faults 1 none, .switch 10025 10025])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
        (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)] s6 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.cons hstep3
      (S.SRun.cons hstep4 (S.SRun.cons hstep5 (S.SRun.nil _))))))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
        (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)], s6,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.faults 1 none]) (n := 10025) hprint hentry (by omega) declsWF_faults)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s6, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.StoresWithinLabel [(S.SState.start S.genericOs, .fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
    (M.simage (rText [.faults 1 none, .switch 10025 10025])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][0]? =
      some (S.SState.start S.genericOs, .fault 0 1) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][1]? =
      some (s1, .exec 0 0) := rfl
  have htr2 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][2]? =
      some (s2, .exec 0 1) := rfl
  have htr3 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][3]? =
      some (s3, .exec 0 2) := rfl
  have htr4 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][4]? =
      some (s4, .exec 0 3) := rfl
  have htr5 : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0), (s2, .exec 0 1),
      (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][5]? =
      some (s5, .exec 0 4) := rfl
  have hthread4 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)] 4 = some 0 := by
    simp only [S.STrace.thread, htr4, Option.bind_some]
  have hthread5 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)] 5 = some 0 := by
    simp only [S.STrace.thread, htr5, Option.bind_some]
  have hop4 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) 4 =
      some (.alloc 4096 8 0 0 0 (S.layoutBytes 8)) := by
    rw [op_exec htr4 ht4 (show (M.simage (rText [.faults 1 none, .switch 10025 10025])).ann t4.rip =
      some (.alloc .rbx .rcx 0 0 0) from by
      rw [ht4facts.1]
      exact hann3)]
    simp only [S.SOp.read, show t4.reg .rbx = 4096 from rfl, show t4.reg .rcx = 8 from rfl]
  have haloc4 : S.Allocates [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) 4 4096 8 0 :=
    ⟨0, 0, S.layoutBytes 8, hop4⟩
  have haddr0 : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  have hread1 : S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩) = 1 := by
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
  have hword4096 : S.word 4096 = 4096 :=
    Nat.mod_eq_of_lt (show (4096 : Nat) < 2 ^ 64 by omega)
  have haddr5 : t5.addr ⟨.rbx, 0⟩ = 4096 := by
    simp only [S.Thread.addr, show t5.reg .rbx = 4096 from rfl, Nat.add_zero, hword4096]
  have hvalrsi : t5.reg .rsi = 1 := by
    have hnrax : ¬ ((GReg.rsi : S.GReg) = GReg.rax) := by
      intro hh
      cases hh
    have hnrcx : ¬ ((GReg.rsi : S.GReg) = GReg.rcx) := by
      intro hh
      cases hh
    have hnrbx : ¬ ((GReg.rsi : S.GReg) = GReg.rbx) := by
      intro hh
      cases hh
    simp only [ht5def, ht4def, ht3def, ht2def, S.Thread.next, set_reg, ↓reduceIte, hread1,
      hnrax, hnrcx, hnrbx,
      show S.word 1 = 1 from Nat.mod_eq_of_lt (show (1 : Nat) < 2 ^ 64 by omega)]
  have haccess5 : S.STrace.access [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) 5 = some ⟨0, 4096, true, 1, false, false⟩ := by
    simp only [S.STrace.access, htr5, ht5, hcode4, hann4, haddr5, hvalrsi, S.isAtomicMark,
      Bool.false_and, Option.bind_some]
  have hopnone : ∀ f b, S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) f ≠
      some (.finishRegion 4096 b) ∧
      S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) f ≠ some (.revoke 4096) := by
    intro f b
    have hopall : ∀ x, S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
        (M.simage (rText [.faults 1 none, .switch 10025 10025])) f = some x →
        x = .alloc 4096 8 0 0 0 (S.layoutBytes 8) := by
      intro x hx
      by_cases hf4 : f = 4
      · subst hf4
        rw [hop4] at hx
        cases hx
        rfl
      · have hopn : S.STrace.op [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
            (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
            (M.simage (rText [.faults 1 none, .switch 10025 10025])) f = none := by
          by_cases hf5 : f = 5
          · subst hf5
            exact op_eq_none_of_ann_none htr5 hann4
          · by_cases hf0 : f = 0
            · subst hf0
              simp only [S.STrace.op, htr0]
            · by_cases hf1 : f = 1
              · subst hf1
                exact op_eq_none_of_ann_none htr1 hann0
              · by_cases hf2 : f = 2
                · subst hf2
                  exact op_eq_none_of_ann_none htr2 hann1
                · by_cases hf3 : f = 3
                  · subst hf3
                    exact op_eq_none_of_ann_none htr3 hann2
                  · have hnone : [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
                        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)][f]? =
                        none :=
                      List.getElem?_eq_none_iff.mpr (by
                        simp only [List.length_cons, List.length_nil]
                        omega)
                    simp only [S.STrace.op, hnone]
        rw [hopn] at hx
        cases hx
    constructor
    · intro hx
      have hbad := hopall _ hx
      cases hbad
    · intro hx
      have hbad := hopall _ hx
      cases hbad
  have hEndsFalse : ∀ f, ¬ S.EndsRegion [(S.SState.start S.genericOs, S.SEv.fault 0 1),
      (s1, .exec 0 0), (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) f 4096 := by
    intro f hf
    rcases hf with ⟨r, hr⟩ | hr
    · exact (hopnone f r).1 hr
    · exact (hopnone f true).2 hr
  have hlive4 : S.LiveAt [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) 4 5 :=
    ⟨4096, 8, 0, haloc4, S.SHb.po (by omega) hthread4 hthread5 not_crashBetween_succ,
      not_crashBetween_succ, fun f _ hf _ => absurd hf (hEndsFalse f)⟩
  have htaint5 : (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
        (M.simage (rText [.faults 1 none, .switch 10025 10025])) 5).reg 0 .rsi = (1 <<< 64) ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
        (M.simage (rText [.faults 1 none, .switch 10025 10025])) 5).reg 0 .rbx = 0 ∧
      (S.STrace.taint [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
        (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
        (M.simage (rText [.faults 1 none, .switch 10025 10025])) 5).pc 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [S.STrace.taint, List.take_succ_cons, List.foldl_cons,
      List.foldl_nil, S.Taint.step,
      S.Taint.step0, ht1, ht2, ht3, ht4, ht5, ht1facts.1, ht2facts.1, ht3facts.1, ht4facts.1,
      ht5facts.1, haddr0, ht1facts.2.2.2.1, hcode0, hcode1, hcode2, hcode3, S.Taint.zero, S.Taint.word, S.Taint.byte,
      S.Taint.pc, List.zip_nil_left, List.filter_nil, ↓reduceIte,
      and_true, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] <;> rfl
  have hwrite : S.STrace.writeLabel [(S.SState.start S.genericOs, S.SEv.fault 0 1), (s1, .exec 0 0),
      (s2, .exec 0 1), (s3, .exec 0 2), (s4, .exec 0 3), (s5, .exec 0 4)]
      (M.simage (rText [.faults 1 none, .switch 10025 10025])) 5 = (1 <<< 64) := by
    simp only [S.STrace.writeLabel, htr5, ht5, hcode4, ht5facts.1, htaint5.1, htaint5.2.1,
      htaint5.2.2]
    rfl
  obtain ⟨hstores1, -⟩ := hget
  have hflows := hstores1 5 ⟨0, 4096, true, 1, false, false⟩ haccess5 rfl 4 4096 8 0 haloc4
    (by show (4096 : Nat) ≤ 4096; omega) (by show (4096 : Nat) + 8 ≤ 4096 + 8; omega) hlive4
  rw [hwrite] at hflows
  have hpos : (0 : Nat) < 1 <<< 64 := by
    simp only [Nat.shiftLeft_eq, one_mul]
    exact pow64_pair.1
  simp only [S.LFlows, Nat.and_zero] at hflows
  omega

end Gabbro.Core.Goal.M1.RefS
