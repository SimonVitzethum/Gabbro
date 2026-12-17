module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sRunList` refuters over outside accesses (NV:232, indices `28`, `2`): a shared
  access without its mark, and an outside write racing a plain load.
-/

/-- NV:232 index `28` (`SharedMarked`): a plain load of a word an outside party reads. -/
theorem ref232_28 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.outside 1 0, .switch 10028 10028]) = false)
    (hforms : M.srules.forms (rText [.outside 1 0, .switch 10028 10028]) = [rText [.outside 1 0, .switch 10028 10028]])
    (hT : M.srules.template (rText [.outside 1 0, .switch 10028 10028]) =
      [(S.SInstr.movRI .rbx 4096, none), (S.SInstr.load .rax ⟨.rbx, 0⟩, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.outside 1 0, .switch 10028 10028]) ∧
      WellFormedText (rText [.outside 1 0, .switch 10028 10028]) ∧
      M.hwOkS (rText [.outside 1 0, .switch 10028 10028]) hw ∧
      S.OsOk (M.scontract (rText [.outside 1 0, .switch 10028 10028])) os ∧
      S.Runs (M.simage (rText [.outside 1 0, .switch 10028 10028])) os hw tr ∧
      S.SRun (M.simage (rText [.outside 1 0, .switch 10028 10028])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.outside 1 0, .switch 10028 10028])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.outside 1 0, .switch 10028 10028])) hw s).getD 28 True := by
  have hprint : ∀ d ∈ ([.outside 1 0, .switch 10028 10028] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.outside 1 0, .switch 10028 10028] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.outside 1 0, .switch 10028 10028] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.outside 1 0, .switch 10028 10028] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.outside 1 0, .switch 10028 10028] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.outside 1 0, .switch 10028 10028]) = [] := by
    show rowsOfText (printTextOf [.outside 1 0, .switch 10028 10028] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.outside 1 0, .switch 10028 10028])).faults = none := by
    show (Decl.ofText (printTextOf [.outside 1 0, .switch 10028 10028] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.outside 1 0, .switch 10028 10028]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, -, -, -, -, -, hhwconf⟩ := hw_of_rows hrows
    (fun i hi => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
    (fun c hc => by
      obtain ⟨i, hi, hm, -⟩ := hc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega)
    hforms hT (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.outside 1 0, .switch 10028 10028])).code 0 = some (.movRI .rbx 4096) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [.outside 1 0, .switch 10028 10028])).code 1 = some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.outside 1 0, .switch 10028 10028])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  have hann1 : (M.simage (rText [.outside 1 0, .switch 10028 10028])).ann 1 = none := by
    rw [(image_code_of hforms hT 1).2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 : S.SStep (M.simage (rText [.outside 1 0, .switch 10028 10028])).code S.genericOs hw
      (S.SState.start S.genericOs) (.outsideRead 1 4096) (S.SState.start S.genericOs) :=
    S.SStep.outsideRead
  have hstep1 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rbx 4096).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set t1 : S.Thread := (t0.set .rbx 4096).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧
      t1.reg .rbx = 4096 ∧ t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, rfl,
      thread_start_facts.2.2.2.2⟩
  have hstep2 := step_load (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 ht1facts.2.2.1 (by
    rw [ht1facts.1]
    exact hcode1)
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t1.set .rax (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).next).buf = [] :=
        rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s2 := execSucc s1 0
    ((t1.set .rax (S.read64 (t1.view s1.mem) (t1.addr ⟨.rbx, 0⟩))).next) s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.outside 1 0, .switch 10028 10028])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .outsideRead 1 4096), (S.SState.start S.genericOs, .exec 0 0),
        (s1, .exec 0 1)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.cons hstep2 (S.SRun.nil _)))
  have houtside1 : (M.simage (rText [.outside 1 0, .switch 10028 10028])).decl.outside 1 = true := by
    have h1 : (Decl.ofText (rText [.outside 1 0, .switch 10028 10028])).outside 1 = true := by
      show (Decl.ofText (printTextOf [.outside 1 0, .switch 10028 10028] [p0Send])).outside 1 = true
      rw [decl_outside_printTextOf hprint rText_textOk (rText_ne _)]
      rfl
    exact h1
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .outsideRead 1 4096), (S.SState.start S.genericOs, .exec 0 0),
        (s1, .exec 0 1)]
      (M.simage (rText [.outside 1 0, .switch 10028 10028])) hw hw.confined := by
    have htr0 : [(S.SState.start S.genericOs, S.SEv.outsideRead 1 4096),
        (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)][0]? =
        some (S.SState.start S.genericOs, .outsideRead 1 4096) := rfl
    have htr1 : [(S.SState.start S.genericOs, S.SEv.outsideRead 1 4096),
        (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)][1]? =
        some (S.SState.start S.genericOs, .exec 0 0) := rfl
    have htr2 : [(S.SState.start S.genericOs, S.SEv.outsideRead 1 4096),
        (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)][2]? =
        some (s1, .exec 0 1) := rfl
    constructor
    · intro i s party a v hi
      have hi2 : i < 3 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi012 with rfl | rfl | rfl
      · rw [htr0] at hi
        cases hi
      · rw [htr1] at hi
        cases hi
      · rw [htr2] at hi
        cases hi
    · intro i s party a hi
      have hi2 : i < 3 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi012 with rfl | rfl | rfl
      · rw [htr0] at hi
        cases hi
        exact ⟨Or.inl houtside1, fun hconf => by rw [hhwconf] at hconf; cases hconf⟩
      · rw [htr1] at hi
        cases hi
      · rw [htr2] at hi
        cases hi
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .outsideRead 1 4096), (S.SState.start S.genericOs, .exec 0 0),
      (s1, .exec 0 1)], s2,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.outside 1 0]) (n := 10028) hprint hentry (by omega) declsWF_outside)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.SharedMarked [(S.SState.start S.genericOs, .outsideRead 1 4096),
      (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
    (M.simage (rText [.outside 1 0, .switch 10028 10028])) hw at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.outsideRead 1 4096),
      (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)][0]? =
      some (S.SState.start S.genericOs, .outsideRead 1 4096) := rfl
  have htr2 : [(S.SState.start S.genericOs, S.SEv.outsideRead 1 4096),
      (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)][2]? =
      some (s1, .exec 0 1) := rfl
  have hword4096 : S.word 4096 = 4096 :=
    Nat.mod_eq_of_lt (show (4096 : Nat) < 2 ^ 64 by omega)
  have haddr : t1.addr ⟨.rbx, 0⟩ = 4096 := by
    simp only [S.Thread.addr, ht1facts.2.2.2.2.1, Nat.add_zero, hword4096]
  have haccess : S.STrace.access [(S.SState.start S.genericOs, S.SEv.outsideRead 1 4096),
      (S.SState.start S.genericOs, .exec 0 0), (s1, .exec 0 1)]
      (M.simage (rText [.outside 1 0, .switch 10028 10028])) 2 = some ⟨0, 4096, false, 0, false, false⟩ := by
    simp only [S.STrace.access, htr2, ht1, hcode1, hann1, haddr, S.isAtomicMark, Bool.false_and,
      Option.bind_some]
  have hres := hget 2 ⟨0, 4096, false, 0, false, false⟩ s1 0 1 haccess htr2 rfl
    (Or.inr (Or.inr (Or.inl ⟨0, S.SState.start S.genericOs, 1, 4096, htr0, by
      show (4096 : Nat) ≤ 4096
      omega, by
      show (4096 : Nat) < 4096 + 8
      omega⟩)))
  rw [hann1] at hres
  rcases hres with h | h
  · cases h
  · exact absurd h (show ¬ (S.isAtomicMark none = true) from Bool.false_ne_true)

/-- NV:232 index `2` (`RaceFree`): an outside write and a plain load of the same byte,
    ordered by nothing. -/
theorem ref232_2 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.outside 1 0, .switch 10002 10002]) = false)
    (hforms : M.srules.forms (rText [.outside 1 0, .switch 10002 10002]) = [rText [.outside 1 0, .switch 10002 10002]])
    (hT : M.srules.template (rText [.outside 1 0, .switch 10002 10002]) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.outside 1 0, .switch 10002 10002]) ∧
      WellFormedText (rText [.outside 1 0, .switch 10002 10002]) ∧
      M.hwOkS (rText [.outside 1 0, .switch 10002 10002]) hw ∧
      S.OsOk (M.scontract (rText [.outside 1 0, .switch 10002 10002])) os ∧
      S.Runs (M.simage (rText [.outside 1 0, .switch 10002 10002])) os hw tr ∧
      S.SRun (M.simage (rText [.outside 1 0, .switch 10002 10002])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.outside 1 0, .switch 10002 10002])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.outside 1 0, .switch 10002 10002])) hw s).getD 2 True := by
  have hprint : ∀ d ∈ ([.outside 1 0, .switch 10002 10002] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.outside 1 0, .switch 10002 10002] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.outside 1 0, .switch 10002 10002] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.outside 1 0, .switch 10002 10002] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.outside 1 0, .switch 10002 10002] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.outside 1 0, .switch 10002 10002]) = [] := by
    show rowsOfText (printTextOf [.outside 1 0, .switch 10002 10002] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.outside 1 0, .switch 10002 10002])).faults = none := by
    show (Decl.ofText (printTextOf [.outside 1 0, .switch 10002 10002] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.outside 1 0, .switch 10002 10002]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, -, -, -, -, -, hhwconf⟩ := hw_of_rows hrows
    (fun i hi => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
    (fun c hc => by
      obtain ⟨i, hi, hm, -⟩ := hc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega)
    hforms hT (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.outside 1 0, .switch 10002 10002])).code 0 = some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.outside 1 0, .switch 10002 10002])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have haddr : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  set s1 : S.SState := ⟨(S.SState.start S.genericOs).threads,
    S.setByte (S.SState.start S.genericOs).mem 0 7, (S.SState.start S.genericOs).durable,
    (none, 0 / 8 * 8, S.read64 (S.SState.start S.genericOs).mem (0 / 8 * 8), []) ::
      (S.SState.start S.genericOs).stale,
    (S.SState.start S.genericOs).starts, (S.SState.start S.genericOs).quot,
    (S.SState.start S.genericOs).flushing, (S.SState.start S.genericOs).mapped,
    (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩ with hs1def
  have hstep0 : S.SStep (M.simage (rText [.outside 1 0, .switch 10002 10002])).code S.genericOs hw
      (S.SState.start S.genericOs) (.outside 1 0 7) s1 :=
    S.SStep.outside (by omega)
  have ht1 : s1.threads 0 = some t0 := rfl
  have hstep1 := step_load (os := S.genericOs) (hw := hw) ht1 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next).buf = [] :=
        rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s2 := execSucc s1 0
    ((t0.set .rax (S.read64 (t0.view s1.mem) (t0.addr ⟨.rbx, 0⟩))).next) s1.mem with hs2def
  have hrun : S.SRun (M.simage (rText [.outside 1 0, .switch 10002 10002])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .outside 1 0 7), (s1, .exec 0 0)] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have houtside1 : (M.simage (rText [.outside 1 0, .switch 10002 10002])).decl.outside 1 = true := by
    have h1 : (Decl.ofText (rText [.outside 1 0, .switch 10002 10002])).outside 1 = true := by
      show (Decl.ofText (printTextOf [.outside 1 0, .switch 10002 10002] [p0Send])).outside 1 = true
      rw [decl_outside_printTextOf hprint rText_textOk (rText_ne _)]
      rfl
    exact h1
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, .outside 1 0 7), (s1, .exec 0 0)]
      (M.simage (rText [.outside 1 0, .switch 10002 10002])) hw hw.confined := by
    have htr0 : [(S.SState.start S.genericOs, S.SEv.outside 1 0 7), (s1, .exec 0 0)][0]? =
        some (S.SState.start S.genericOs, .outside 1 0 7) := rfl
    have htr1 : [(S.SState.start S.genericOs, S.SEv.outside 1 0 7), (s1, .exec 0 0)][1]? =
        some (s1, .exec 0 0) := rfl
    constructor
    · intro i s party a v hi
      have hi2 : i < 2 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · rw [htr0] at hi
        cases hi
        exact ⟨Or.inl houtside1, fun hconf => by
          rw [hhwconf] at hconf
          cases hconf⟩
      · rw [htr1] at hi
        cases hi
    · intro i s party a hi
      have hi2 : i < 2 := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · rw [htr0] at hi
        cases hi
      · rw [htr1] at hi
        cases hi
  refine ⟨S.genericOs, hw,
    [(S.SState.start S.genericOs, .outside 1 0 7), (s1, .exec 0 0)], s2,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.outside 1 0]) (n := 10002) hprint hentry (by omega) declsWF_outside)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s2, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.RaceFree [(S.SState.start S.genericOs, .outside 1 0 7), (s1, .exec 0 0)]
    (M.simage (rText [.outside 1 0, .switch 10002 10002])) at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.outside 1 0 7), (s1, .exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .outside 1 0 7) := rfl
  have htr1 : [(S.SState.start S.genericOs, S.SEv.outside 1 0 7), (s1, .exec 0 0)][1]? =
      some (s1, .exec 0 0) := rfl
  have htouches0 : (⟨1, true, 0, 1, true, true⟩ : S.STouch) ∈
      S.STrace.touches [(S.SState.start S.genericOs, S.SEv.outside 1 0 7), (s1, .exec 0 0)]
        (M.simage (rText [.outside 1 0, .switch 10002 10002])) 0 := by
    simp only [S.STrace.touches, htr0, List.mem_singleton]
  have haccess1 : S.STrace.access [(S.SState.start S.genericOs, S.SEv.outside 1 0 7),
      (s1, .exec 0 0)] (M.simage (rText [.outside 1 0, .switch 10002 10002])) 1 =
      some ⟨0, 0, false, 0, false, false⟩ := by
    simp only [S.STrace.access, htr1, ht1, hcode0, hann0, haddr, S.isAtomicMark, Bool.false_and,
      Option.bind_some]
  have htouches1 : (⟨0, false, 0, 8, false, false⟩ : S.STouch) ∈
      S.STrace.touches [(S.SState.start S.genericOs, S.SEv.outside 1 0 7), (s1, .exec 0 0)]
        (M.simage (rText [.outside 1 0, .switch 10002 10002])) 1 := by
    simp only [S.STrace.touches, htr1, haccess1, Option.toList_some, List.map_cons, List.map_nil,
      List.mem_singleton]
  have hres := hget 0 1 ⟨1, true, 0, 1, true, true⟩ ⟨0, false, 0, 8, false, false⟩
    htouches0 htouches1
    (by intro hne; simp only [Prod.mk.injEq] at hne; exact absurd hne.1 (by omega))
    (by show (0 : Nat) < 0 + 8; omega) (by show (0 : Nat) < 0 + 1; omega) (Or.inl rfl)
    (fun h => by cases h.2.1)
  rcases hres with h01 | h10
  · cases h01 with
    | po hlt hth0 hth1 _ =>
      simp only [S.STrace.thread, htr0, Option.bind_some] at hth0
      cases hth0
    | sync hsync =>
      obtain ⟨hlt, hdisj⟩ := hsync
      rcases hdisj with h | h | h | h | h | h | h | h
      · obtain ⟨k, rip, o, r, st, t, a, ha, -, -, -, -, -, -, -⟩ := h
        rw [htr0] at ha
        cases ha
      · obtain ⟨s, -, -, hdrain, -⟩ := h
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsd, -, -, -⟩ := hdrain
        omega
      · obtain ⟨a, b, hacc0, -⟩ := h
        simp only [S.STrace.access, htr0, ↓reduceCtorEq] at hacc0
      · obtain ⟨k, t, th, -, -, -, hstarts, -, -⟩ := h
        obtain ⟨s, k2, n, args, r, ps, hi, -, -⟩ := hstarts
        rw [htr0] at hi
        cases hi
      · obtain ⟨t, th, th', c, hends, -, -, -, -, -, -⟩ := h
        rcases hends with ⟨s, k2, n, args, r, ps, hi, -, -⟩ | ⟨s, k2, hi, -, -⟩ |
          ⟨s, k2, hi, -, -⟩
        · rw [htr0] at hi
          cases hi
        · rw [htr0] at hi
          cases hi
        · rw [htr0] at hi
          cases hi
      · obtain ⟨t, hstops, -⟩ := h
        obtain ⟨s, k2, n, args, r, ps, t2, hi, -, -, -, -, -⟩ := hstops
        rw [htr1] at hi
        cases hi
      · obtain ⟨s, hi⟩ := h
        rw [htr1] at hi
        cases hi
      · obtain ⟨s, hi⟩ := h
        rw [htr0] at hi
        cases hi
    | trans h1 h2 =>
      have hlt1 := shb_lt h1
      have hlt2 := shb_lt h2
      omega
  · have hlt := shb_lt h10
    omega

end Gabbro.Core.Goal.M1.RefS
