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
  `sRunList` refuters with a durable/recovery header and an outside header
  (NV:232, indices `18` and `5`): a crash against the recovery invariant and a
  give with no grant call.
-/

theorem read64_zero (a : Nat) : S.read64 (fun _ => 0) a = 0 := by
  simp only [S.read64, Nat.zero_mod, zero_mul, List.map_const]
  rfl

/-- NV:232 index `18` (`CrashConsistent`): the recovery atom demands word `0` be `1`. -/
theorem ref232_18 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) = false)
    (hforms : M.srules.forms (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) =
      [rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]])
    (hT : M.srules.template (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) =
      [(S.SInstr.movRI .rax 0, none)]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) ∧
      WellFormedText (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) ∧
      M.hwOkS (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) hw ∧
      S.OsOk (M.scontract (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) os ∧
      S.Runs (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) os hw tr ∧
      S.SRun (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) hw s).getD 18 True := by
  have hprint : ∀ d ∈ ([.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with h | h | h <;> rw [h]
    · exact True.intro
    · exact List.cons_ne_nil _ _
    · exact True.intro
  have hdev : ∀ d ∈ ([.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] : List DeclLine),
      ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] : List DeclLine),
      ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] : List DeclLine),
      ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) = [] := by
    show rowsOfText (printTextOf [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])).faults = none := by
    show (Decl.ofText (printTextOf [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaults, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, hcrash, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := true) (faults := false) hrows
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  obtain ⟨os, hosOk⟩ := rText_osOk_ex hprint hos
  have hrun : S.SRun (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) os hw
      (S.SState.start os) [(S.SState.start os, .crash)] _ :=
    S.SRun.cons (S.SStep.crash hcrash) (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start os, .crash)]
      (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨os, hw, [(S.SState.start os, .crash)], _, by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.durable 0 1, .recover [.eq 0 1]]) (n := 10018)
        hprint hentry (by omega) declsWF_recoverDurable)
      (rText_entries hprint hentry), hhw, hosOk,
    ⟨⟨_, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.CrashConsistent [(S.SState.start os, .crash)]
    (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])) at hget
  have htr0 : [(S.SState.start os, S.SEv.crash)][0]? = some (S.SState.start os, .crash) := rfl
  have hrec := hget 0 (S.SState.start os) htr0
  have hrecfalse : (M.simage (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])).decl.recover
      (S.SState.start os).durable = false := by
    have h1 : (Decl.ofText (rText [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018])).recover
        (fun l => S.read64 (fun _ => 0) (8 * l)) = false := by
      show (Decl.ofText (printTextOf [.durable 0 1, .recover [.eq 0 1], .switch 10018 10018] [p0Send])).recover
        (fun l => S.read64 (fun _ => 0) (8 * l)) = false
      rw [decl_recover_printTextOf hprint rText_textOk (rText_ne _)]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      simp only [List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, Bool.true_and,
        Bool.false_or, durableView, RecoverAtom.eval, read64_zero, ↓reduceIte]
      rfl
    exact h1
  rw [hrecfalse] at hrec
  cases hrec

/-- NV:232 index `5` (`Confined`): a give to party `1` with no grant call. -/
theorem ref232_5 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.outside 1 0, .switch 10005 10005]) = false)
    (hforms : M.srules.forms (rText [.outside 1 0, .switch 10005 10005]) = [rText [.outside 1 0, .switch 10005 10005]])
    (hT : M.srules.template (rText [.outside 1 0, .switch 10005 10005]) =
      [(S.SInstr.movRI .rax 0, some (.give 1 .rbx false false))]) :
    ∃ os hw tr s, ¬ M.accepts (rText [.outside 1 0, .switch 10005 10005]) ∧
      WellFormedText (rText [.outside 1 0, .switch 10005 10005]) ∧
      M.hwOkS (rText [.outside 1 0, .switch 10005 10005]) hw ∧
      S.OsOk (M.scontract (rText [.outside 1 0, .switch 10005 10005])) os ∧
      S.Runs (M.simage (rText [.outside 1 0, .switch 10005 10005])) os hw tr ∧
      S.SRun (M.simage (rText [.outside 1 0, .switch 10005 10005])) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage (rText [.outside 1 0, .switch 10005 10005])) hw hw.confined ∧
      ¬ (sRunList tr (M.simage (rText [.outside 1 0, .switch 10005 10005])) hw s).getD 5 True := by
  have hprint : ∀ d ∈ ([.outside 1 0, .switch 10005 10005] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.outside 1 0, .switch 10005 10005] : List DeclLine), ∀ dv c ps, d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.outside 1 0, .switch 10005 10005] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.outside 1 0, .switch 10005 10005] : List DeclLine), ∀ b n, d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.outside 1 0, .switch 10005 10005] : List DeclLine), ∀ c l, d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hrowsText : rowsOfText (rText [.outside 1 0, .switch 10005 10005]) = [] := by
    show rowsOfText (printTextOf [.outside 1 0, .switch 10005 10005] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaults : (Decl.ofText (rText [.outside 1 0, .switch 10005 10005])).faults = none := by
    show (Decl.ofText (printTextOf [.outside 1 0, .switch 10005 10005] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.outside 1 0, .switch 10005 10005]) = [7, 7, 3] := by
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
  have hcode0 : (M.simage (rText [.outside 1 0, .switch 10005 10005])).code 0 = some (.movRI .rax 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.outside 1 0, .switch 10005 10005])).ann 0 = some (.give 1 .rbx false false) := by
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
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0 ((t0.set .rax 0).next)
    (S.SState.start S.genericOs).mem with hs1def
  have hrun : S.SRun (M.simage (rText [.outside 1 0, .switch 10005 10005])) S.genericOs hw
      (S.SState.start S.genericOs) [(S.SState.start S.genericOs, .exec 0 0)] s1 :=
    S.SRun.cons hstep (S.SRun.nil _)
  have hkeep : S.OutsideKeeps [(S.SState.start S.genericOs, .exec 0 0)]
      (M.simage (rText [.outside 1 0, .switch 10005 10005])) hw hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv, fun party a hv => S.SEv.noConfusion hv⟩)
  refine ⟨S.genericOs, hw, [(S.SState.start S.genericOs, .exec 0 0)], s1,
    by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.outside 1 0]) (n := 10005) hprint hentry (by omega) declsWF_outside)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ⟨⟨s1, hrun⟩, hkeep⟩, hrun, hkeep, ?_⟩
  intro hget
  change S.Confined [(S.SState.start S.genericOs, .exec 0 0)]
    (M.simage (rText [.outside 1 0, .switch 10005 10005])) hw at hget
  obtain ⟨hconf1, -, -, -, -⟩ := hget
  have htr0 : [(S.SState.start S.genericOs, S.SEv.exec 0 0)][0]? =
      some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hthread0 : S.STrace.thread [(S.SState.start S.genericOs, S.SEv.exec 0 0)] 0 = some 0 := by
    simp only [S.STrace.thread, htr0, Option.bind_some]
  have hop0 : S.STrace.op [(S.SState.start S.genericOs, S.SEv.exec 0 0)]
      (M.simage (rText [.outside 1 0, .switch 10005 10005])) 0 = some (.give 1 0 false false) := by
    rw [op_exec htr0 ht0 hann0]
    simp only [S.SOp.read, hreg0]
  have houtside1 : (M.simage (rText [.outside 1 0, .switch 10005 10005])).decl.outside 1 = true := by
    have h1 : (Decl.ofText (rText [.outside 1 0, .switch 10005 10005])).outside 1 = true := by
      show (Decl.ofText (printTextOf [.outside 1 0, .switch 10005 10005] [p0Send])).outside 1 = true
      rw [decl_outside_printTextOf hprint rText_textOk (rText_ne _)]
      rfl
    exact h1
  obtain ⟨-, -, hout⟩ := hconf1 0 0 1 0 false false hthread0 hop0
  obtain ⟨s, n, args, r, ps, c, size, l, hcall2, -⟩ := (hout (Or.inl houtside1)).2
  rw [htr0] at hcall2
  cases hcall2

end Gabbro.Core.Goal.M1.RefS
