module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF2
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuter (NV:235, index `3`): the expected-steps clause of
  `ProbGuaranteesS` against a declared bound of `0`, violated by the constant
  adversary that steps the looping thread once.
-/

/-- The declarations of the `expected` header text are well formed. -/
theorem declsWF_expected : DeclsWellFormed (rText [.expected 0 0]) := by
  have hprint : ∀ d ∈ ([.expected 0 0] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.expected 0 0]) →
      d = .expected 0 0 :=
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
          exact ⟨by omega, by omega⟩)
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

/-- NV:235 index `3` (`ProbGuaranteesS`): the declared expected bound for
context `0` is `0`, but the constant adversary steps its thread once. -/
theorem ref235_3 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.expected 0 0, .switch 20003 20003]) = false)
    (hforms : M.srules.forms (rText [.expected 0 0, .switch 20003 20003]) =
      [rText [.expected 0 0, .switch 20003 20003]])
    (hT : M.srules.template (rText [.expected 0 0, .switch 20003 20003]) =
      [(S.SInstr.jmp 0, none)]) :
    ∃ os hw, ¬ M.accepts (rText [.expected 0 0, .switch 20003 20003]) ∧
      WellFormedText (rText [.expected 0 0, .switch 20003 20003]) ∧
      M.hwOkS (rText [.expected 0 0, .switch 20003 20003]) hw ∧
      S.OsOk (M.scontract (rText [.expected 0 0, .switch 20003 20003])) os ∧
      ¬ (sImageList (M.simage (rText [.expected 0 0, .switch 20003 20003])) os hw).getD 3 True := by
  have hprint : ∀ d ∈ ([.expected 0 0, .switch 20003 20003] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.expected 0 0, .switch 20003 20003] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.expected 0 0, .switch 20003 20003] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.expected 0 0, .switch 20003 20003] : List DeclLine), ∀ b n,
      d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.expected 0 0, .switch 20003 20003] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentries : entriesOfText (rText [.expected 0 0, .switch 20003 20003]) = [] :=
    rText_entries hprint hentry
  have hrowsText : rowsOfText (rText [.expected 0 0, .switch 20003 20003]) = [] := by
    show rowsOfText (printTextOf [.expected 0 0, .switch 20003 20003] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaultsNone : (Decl.ofText (rText [.expected 0 0, .switch 20003 20003])).faults = none := by
    show (Decl.ofText (printTextOf [.expected 0 0, .switch 20003 20003] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.expected 0 0, .switch 20003 20003]) = [] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]

  obtain ⟨hw, hhw, -, -, -, -, -, -⟩ := hw_of_rows hrows
    (fun i hi => by
      simp only [List.not_mem_nil] at hi)
    (fun c hc => by
      obtain ⟨i, hi, hm, -⟩ := hc
      simp only [List.not_mem_nil] at hi)
    hforms hT (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.expected 0 0, .switch 20003 20003])).code 0 = some (.jmp 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have hstep : S.SStep (M.simage (rText [.expected 0 0, .switch 20003 20003])).code S.genericOs hw
      (S.SState.start S.genericOs) (.exec 0 0) (S.SState.start S.genericOs) := by
    have h := step_jmp (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
      thread_start_facts.2.2.1 hcode0 (fun n hn => by
        have hb : ({ t0 with rip := 0 } : S.Thread).buf = [] := rfl
        rw [hb]
        simp only [List.length_nil]
        omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
    have ht0rip : t0.rip = 0 := rfl
    have hseq : execSucc (S.SState.start S.genericOs) 0 { t0 with rip := 0 }
        (S.SState.start S.genericOs).mem = S.SState.start S.genericOs := by
      simp only [execSucc, S.SState.start]
      congr 1
      funext j
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, ht0def]
        rfl
      · simp only [hj, ↓reduceIte]
    rw [ht0rip, hseq] at h
    exact h
  set A : S.SAdversary :=
    fun _ => (some (S.SEv.exec 0 0), S.SState.start S.genericOs) with hAdef
  have hdrawA : ∀ h, S.drawS (M.simage (rText [.expected 0 0, .switch 20003 20003])) (A h) = none :=
    fun h => rfl
  have hdfA : ∀ h, S.drawSF (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs (A h) =
      none :=
    fun h => hdrawA h
  have hmem_choice : ∀ {h : List S.SChoice},
      S.ReachedSF (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs hw A h →
      ∀ ch ∈ h, ch = (some (S.SEv.exec 0 0), S.SState.start S.genericOs) := by
    intro h hreach
    induction hreach with
    | nil =>
        intro ch hch
        cases hch
    | step d hd hreach ih =>
        rename_i h
        intro ch hch
        simp only [List.mem_append, List.mem_singleton] at hch
        rcases hch with hch | rfl
        · exact ih ch hch
        · simp only [hdfA h]
          rfl
  have hlast_start : ∀ {h : List S.SChoice},
      S.ReachedSF (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs hw A h →
      S.lastS S.genericOs h = S.SState.start S.genericOs := by
    intro h hreach
    induction hreach with
    | nil => rfl
    | step d hd hreach ih =>
        rename_i h
        simp only [hdfA h]
        have hlast : S.lastS S.genericOs (h ++ [A h]) = (A h).2 := by
          simp only [S.lastS, List.getLast?_append, List.getLast?_singleton]
          try rfl
        rw [hlast]
  have hvalid : S.ValidSF (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs hw A := by
    constructor
    · intro h hreach
      apply outsideKeeps_none
      intro p hp
      simp only [S.traceOf, List.mem_filterMap, List.mem_range] at hp
      obtain ⟨j, -, hj⟩ := hp
      cases hh : h[j]? with
      | none =>
          rw [hh] at hj
          cases hj
      | some ch =>
          have hchmem : ch ∈ h := List.mem_iff_getElem?.mpr ⟨j, hh⟩
          rw [hh, hmem_choice hreach ch hchmem] at hj
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hj
          have hp2 : p.2 = S.SEv.exec 0 0 := (congrArg Prod.snd hj).symm
          exact ⟨fun party a v hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv,
            fun party a hv => by rw [hp2] at hv; exact S.SEv.noConfusion hv⟩
    · intro h d hreach hd
      right
      have hpick : S.pickSF (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs hw A h d =
          A h := by
        simp only [S.pickSF, hdfA h]
      refine ⟨S.SEv.exec 0 0, ?_, ?_⟩
      · rw [hpick]
      · rw [hpick, hlast_start hreach]
        exact hstep
  have hexpImg : (M.simage (rText [.expected 0 0, .switch 20003 20003])).decl.expected 0 = some 0 := by
    show (Decl.ofText (printTextOf [.expected 0 0, .switch 20003 20003] [p0Send])).expected 0 = some 0
    rw [decl_expected_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.expected 0 0]) (n := 20003) hprint hentry (by omega) declsWF_expected)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  change S.ProbGuaranteesS (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs hw at hget
  obtain ⟨-, hrest⟩ := hget
  obtain ⟨-, -, hexp, -, -⟩ := hrest A hvalid (Gabbro.Core.Goal.M1.ProbFresh.onceS_of_validF hvalid)
  have hle := hexp 0 0 hexpImg 1
  rw [Gabbro.Core.Goal.M1.ProbFresh.expSF_of_fresh rfl] at hle
  have hctx : (M.simage (rText [.expected 0 0, .switch 20003 20003])).decl.ctxOf 0 = some 0 := by
    rw [image_ctxOf_of hentries]
    simp only [↓reduceIte]
  have hsteps : S.stepsOfS (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs 0
      [(some (S.SEv.exec 0 0), S.SState.start S.genericOs)] = 1 := by
    simp only [S.stepsOfS, List.length_singleton, List.length_eq_one_iff]
    refine ⟨0, ?_⟩
    rw [List.range_one, List.filter_cons_of_pos]
    · simp only [List.filter_nil]
    · simp only [List.getElem?_cons_zero, Option.bind_some, S.SEv.thread, S.lastS,
        List.take_zero, List.getLast?_nil, Option.map_none, Option.getD_none, ht0,
        ht0def, thread_start_facts.2.2.2.2, hctx,
        show ((some (0 : Nat)) == some 0) = true from rfl]
  have hbefore : S.beforeHwS [(some (S.SEv.exec 0 0), S.SState.start S.genericOs)] =
      [(some (S.SEv.exec 0 0), S.SState.start S.genericOs)] := rfl
  have hexp1 : S.expS (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs hw A
      (fun h => (S.stepsOfS (M.simage (rText [.expected 0 0, .switch 20003 20003])) S.genericOs 0
        (S.beforeHwS h) : ℚ)) 1 = 1 := by
    simp only [S.expS, Ref.expOfG, hdrawA, hAdef, List.nil_append, hbefore, hsteps,
      Nat.cast_one,
      show S.drawS (M.simage (rText [.expected 0 0, .switch 20003 20003]))
        (some (S.SEv.exec 0 0), S.SState.start S.genericOs) = none from rfl]
  rw [hexp1] at hle
  have hleNat : (1 : Nat) ≤ 0 := by exact_mod_cast hle
  omega

end Gabbro.Core.Goal.M1.RefS
