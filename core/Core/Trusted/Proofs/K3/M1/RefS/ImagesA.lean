module

public import Core.Trusted.Proofs.K3.M1.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuters (NV:235), first group: an unclassified system call
  (index `11`), a fault-detection mark in a fault-free run (index `12`), a
  Lawful failure of the S implementation at the empty step (index `10`), and
  an expected-steps bound a looping thread violates (index `3`). Each refuter
  text carries its own gadget template.
-/

/-- NV:235 index `11` (`EffectsFaithful`): a system call of number `9`, which
the generic contract classifies in no way at all. -/
theorem ref235_11 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText []) = false)
    (hforms : M.srules.forms (rText []) = [rText []])
    (hT : M.srules.template (rText []) =
      [(S.SInstr.movRI .rax 9, none), (S.SInstr.syscall, none)]) :
    ∃ os hw, ¬ M.accepts (rText []) ∧ WellFormedText (rText []) ∧
      M.hwOkS (rText []) hw ∧ S.OsOk (M.scontract (rText [])) os ∧
      ¬ (sImageList (M.simage (rText [])) os hw).getD 11 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_nil hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [])).code 0 = some (.movRI .rax 9) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hcode1 : (M.simage (rText [])).code 1 = some .syscall := by
    rw [(image_code_of hforms hT 1).1]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 9).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega)
  set t1 : S.Thread := (t0.set .rax 9).next with ht1def
  set s1 := execSucc (S.SState.start S.genericOs) 0 t1 (S.SState.start S.genericOs).mem
    with hs1def
  have ht1 : s1.threads 0 = some t1 := by
    rw [hs1def, execSucc_threads]
    simp only [↓reduceIte]
  have ht1facts : t1.rip = 1 ∧ t1.done = false ∧ t1.blocked = false ∧ t1.buf = [] ∧
      t1.entry = 0 :=
    ⟨rfl, thread_start_facts.2.1, thread_start_facts.2.2.1, rfl, thread_start_facts.2.2.2.2⟩
  have hrax1 : t1.reg .rax = 9 := rfl
  have hstep1 := step_call (os := S.genericOs) (hw := hw) ht1 ht1facts.2.1 (by
    rw [ht1facts.1]
    exact hcode1)
    (by
      intro h
      rw [hrax1] at h
      change (none : Option Nat) = some 0 at h
      cases h)
    (by
      intro h
      rw [hrax1] at h
      change false = true at h
      cases h)
    (fun n hn => by
      have hb : t1.buf = [] := rfl
      rw [hb]
      show (0 : Nat) ≤ n + 1
      omega)
    (by
      intro h
      rw [hrax1] at h
      change false = true at h
      cases h)
    pow64_pair.1
    (fun p hp => absurd hp List.not_mem_nil)
    (by
      rw [hrax1]
      exact generic_answer_other (n := 9) (by omega) (by omega) (by omega) (by omega)
        (by omega))
  set s2 := S.callState S.genericOs hw s1 0 t1 0 [] with hs2def
  have hrun : S.SRun (M.simage (rText [])) S.genericOs hw (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0),
        (s1, .call 0 (t1.reg .rax) t1.args 0 [])] s2 :=
    S.SRun.cons hstep0 (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep : S.OutsideKeeps
      [(S.SState.start S.genericOs, S.SEv.exec 0 0),
        (s1, .call 0 (t1.reg .rax) t1.args 0 [])]
      (M.simage (rText [])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨fun party a v hv => S.SEv.noConfusion hv,
          fun party a hv => S.SEv.noConfusion hv⟩)
  have hruns : S.Runs (M.simage (rText [])) S.genericOs hw
      [(S.SState.start S.genericOs, S.SEv.exec 0 0),
        (s1, .call 0 (t1.reg .rax) t1.args 0 [])] :=
    ⟨⟨s2, hrun⟩, hkeep⟩
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, wellFormed_rText_nil,
    hhw, osOk_nil, ?_⟩
  intro hget
  change S.EffectsFaithful (M.simage (rText [])) S.genericOs hw at hget
  have htr1 : [(S.SState.start S.genericOs, S.SEv.exec 0 0),
      (s1, .call 0 (t1.reg .rax) t1.args 0 [])][1]? =
      some (s1, .call 0 (t1.reg .rax) t1.args 0 []) := rfl
  have hres := hget _ hruns 1 s1 0 (t1.reg .rax) t1.args 0 [] htr1
  have hio : (M.simage (rText [])).io = S.genericContract.io := by
    show (M.scontract (rText [])).io = S.genericContract.io
    simp only [CodeModel.scontract, rText_osOfText print_nil no_os_nil, S.osCatalogue,
      Option.getD_some]
  rw [hrax1] at hres
  rw [hio] at hres
  rcases hres with h | h | h | h | h | h | h | h
  · change ((if (9 : Nat) = 1 then
        some (t1.args.getD 0 0, t1.args.getD 1 0, t1.args.getD 2 0) else none).isSome) = true
      at h
    rw [if_neg (show ¬ ((9 : Nat) = 1) by omega)] at h
    cases h
  · change ((if (9 : Nat) = 0 then some (t1.args.getD 0 0) else none).isSome) = true at h
    rw [if_neg (show ¬ ((9 : Nat) = 0) by omega)] at h
    cases h
  · change (9 : Nat) = 2 ∨ (9 : Nat) = 5 at h
    omega
  · change ((if (9 : Nat) = 6 then
        some (t1.args.getD 0 0, t1.args.getD 1 0, t1.args.getD 2 0,
          t1.args.getD 3 0 != 0) else none).isSome) = true at h
    rw [if_neg (show ¬ ((9 : Nat) = 6) by omega)] at h
    cases h
  · change ((if (9 : Nat) = 7 then some (t1.args.getD 0 0, t1.args.getD 1 0) else
        none).isSome) = true at h
    rw [if_neg (show ¬ ((9 : Nat) = 7) by omega)] at h
    cases h
  · change decide ((9 : Nat) = 3) = true at h
    simp only [show ¬ ((9 : Nat) = 3) by omega, decide_false] at h
    cases h
  · change decide ((9 : Nat) = 4) = true at h
    simp only [show ¬ ((9 : Nat) = 4) by omega, decide_false] at h
    cases h
  · change decide ((9 : Nat) = 8) = true at h
    simp only [show ¬ ((9 : Nat) = 8) by omega, decide_false] at h
    cases h

/-- The declarations of the `faults` header with a detection point are well formed. -/
theorem declsWF_faultsSome : DeclsWellFormed (rText [.faults 1 (some 0)]) := by
  have hprint : ∀ d ∈ ([.faults 1 (some 0)] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.faults 1 (some 0)]) →
      d = .faults 1 (some 0) :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
      | (intro a h; have hd := hmem h; simp only [DeclLine.outside.injEq] at hd;
          exact absurd hd.1 (show ¬ ((0 : Nat) = 1) by omega))
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by
            have ho0 : o = 0 := Option.some.inj ho.symm
            omega⟩)
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          rw [DeclLine.recover.injEq] at hd <;> subst hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          rw [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          rw [DeclLine.recover.injEq] at hd <;> subst hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a b c d e h; cases hmem h; omega)
      | (intro a b h; cases hmem h; omega)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a h; cases hmem h; omega)
      | (intro a b c d e h1 h2; cases hmem h2; rcases h1 with h1 | ⟨g, h1⟩ <;>
          cases hmem h1 <;> contradiction)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h)
      | (intro a b c d e f h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d e f h; cases hmem h)
      | (intro a b c d e h; cases hmem h)
      | (intro a b c d h; cases hmem h)
      | (intro a b c h; cases hmem h)
      | (intro a b h; cases hmem h)
      | (intro a h; cases hmem h)

/-- NV:235 index `12` (`FaultsMasked`): the first clause forbids the detection
mark in every fault-free run, but the gadget marks step `0` unconditionally. -/
theorem ref235_12 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.faults 1 (some 0)]) = false)
    (hforms : M.srules.forms (rText [.faults 1 (some 0)]) = [rText [.faults 1 (some 0)]])
    (hT : M.srules.template (rText [.faults 1 (some 0)]) =
      [(S.SInstr.movRI .rax 0, some (.mark 0))]) :
    ∃ os hw, ¬ M.accepts (rText [.faults 1 (some 0)]) ∧
      WellFormedText (rText [.faults 1 (some 0)]) ∧
      M.hwOkS (rText [.faults 1 (some 0)]) hw ∧
      S.OsOk (M.scontract (rText [.faults 1 (some 0)])) os ∧
      ¬ (sImageList (M.simage (rText [.faults 1 (some 0)])) os hw).getD 12 True := by
  have hprint : ∀ d ∈ ([.faults 1 (some 0)] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hdev : ∀ d ∈ ([.faults 1 (some 0)] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hos : ∀ d ∈ ([.faults 1 (some 0)] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hdur : ∀ d ∈ ([.faults 1 (some 0)] : List DeclLine), ∀ b n,
      d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hentry : ∀ d ∈ ([.faults 1 (some 0)] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_singleton] at hd
    subst hd
    cases h
  have hrowsText : rowsOfText (rText [.faults 1 (some 0)]) = [] := by
    show rowsOfText (printTextOf [.faults 1 (some 0)] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaultsDecl : (Decl.ofText (rText [.faults 1 (some 0)])).faults = some (1, some 0) := by
    show (Decl.ofText (printTextOf [.faults 1 (some 0)] [p0Send])).faults = some (1, some 0)
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.faults 1 (some 0)]) = [7, 7] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaultsDecl, ↓reduceIte, List.nil_append, List.cons_append]
    rfl
  obtain ⟨hw, hhw, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) hrows
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact Or.inl rfl)
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [List.length_cons, List.length_nil]; omega)
      (by
        intro hm
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> rfl)
  have hcode0 : (M.simage (rText [.faults 1 (some 0)])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.faults 1 (some 0)])).ann 0 = some (.mark 0) := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep0 := step_movRI (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (by omega)
    (fun n hn => by
      have hb : ((t0.set .rax 0).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega)
  set s1 := execSucc (S.SState.start S.genericOs) 0 (t0.set .rax 0).next
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.faults 1 (some 0)])) S.genericOs hw
      (S.SState.start S.genericOs)
      [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep0 (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, S.SEv.exec 0 0)]
      (M.simage (rText [.faults 1 (some 0)])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv,
        fun party a hv => S.SEv.noConfusion hv⟩)
  have hruns : S.Runs (M.simage (rText [.faults 1 (some 0)])) S.genericOs hw
      [(S.SState.start S.genericOs, S.SEv.exec 0 0)] :=
    ⟨⟨s1, hrun⟩, hkeep⟩
  have hfaultsImg : (M.simage (rText [.faults 1 (some 0)])).decl.faults =
      some (1, some 0) := hfaultsDecl
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint declsWF_faultsSome (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  change S.FaultsMasked (M.simage (rText [.faults 1 (some 0)])) S.genericOs hw at hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hfaultsIn : S.faultsIn [(S.SState.start S.genericOs, S.SEv.exec 0 0)] = 0 := rfl
  have hne := hget.1 1 0 hfaultsImg _ hruns hfaultsIn 0
  exact hne (op_exec htr0 ht0 hann0)

/-- NV:235 index `10` (`RefinesIdealS`): the `midCan` clause of `Lawful`
requires a mid step to have no actor, but a drain of thread `0` inside its
open unit (the jump at `0`) has actor `0`. -/
theorem ref235_10 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText []) = false)
    (hforms : M.srules.forms (rText []) = [rText []])
    (hT : M.srules.template (rText []) =
      [(S.SInstr.jmp 0, none)]) :
    ∃ os hw, ¬ M.accepts (rText []) ∧ WellFormedText (rText []) ∧
      M.hwOkS (rText []) hw ∧ S.OsOk (M.scontract (rText [])) os ∧
      ¬ (sImageList (M.simage (rText [])) os hw).getD 10 True := by
  obtain ⟨hw, hhw, -, -, -, -, -⟩ := hw_nil hE hforms hT
    (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [])).code 0 = some (.jmp 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep := step_jmp (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0 (fun n hn => by
      have hb : ({ t0 with rip := 0 } : S.Thread).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega)
  have hopen : S.openUnitS (M.simage (rText [])) S.genericOs hw
      (S.SState.start S.genericOs) 0 := by
    refine ⟨0, _, hstep, ?_⟩
    simp only [S.SEv.visibleB, hcode0]
  have hmid : S.midSCan (M.simage (rText [])) S.genericOs hw (S.SState.start S.genericOs)
      (some (S.SEv.drain 0 ⟨0, []⟩, [])) 0 = true := by
    show decide ((0 : Nat) = 0 ∧
        S.openUnitS (M.simage (rText [])) S.genericOs hw (S.SState.start S.genericOs)
          0) = true
    simp only [decide_eq_true_eq]
    exact ⟨rfl, hopen⟩
  have hactor : (S.implS (M.simage (rText [])) S.genericOs hw).actor
      (S.SState.start S.genericOs) (some (S.SEv.drain 0 ⟨0, []⟩, [])) = some 0 := rfl
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, wellFormed_rText_nil,
    hhw, osOk_nil, ?_⟩
  intro hget
  change S.RefinesIdealS (M.simage (rText [])) S.genericOs hw at hget
  obtain ⟨-, -, -, -, -, -, -, hlaw⟩ := hget.1
  have hnone := hlaw (S.SState.start S.genericOs) (some (S.SEv.drain 0 ⟨0, []⟩, [])) 0 hmid
  rw [hactor] at hnone
  cases hnone

end Gabbro.Core.Goal.M1.RefS
