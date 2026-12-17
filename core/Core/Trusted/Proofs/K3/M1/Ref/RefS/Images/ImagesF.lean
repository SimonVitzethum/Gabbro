module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesC
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuter (NV:235, index `4`): determinism against an outside
  write through a declared window that the told prefix absorbs but the
  behaviour word shows.
-/

/-- The declarations of the outside-plus-deterministic header are well formed. -/
theorem declsWF_outDet : DeclsWellFormed (rText [.outside 1 0, .deterministic]) := by
  have hprint : ∀ d ∈ ([.outside 1 0, .deterministic] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hmem : ∀ {d : DeclLine},
      some d ∈ declsOf (rText [.outside 1 0, .deterministic]) →
      d = .outside 1 0 ∨ d = .deterministic := by
    intro d hd
    have hmem := (mem_declsOf_rText hprint).mp hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    exact hmem
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;>
          cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil,
          List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b c d e h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3;
          rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> rename_i h4 <;> cases h4 <;>
          contradiction)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;>
          cases hmem h1 <;> rename_i h4 <;> cases h4 <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;>
          cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c d e f h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d e f h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a h; cases hmem h <;> rename_i h1 <;> cases h1)

/-- NV:235 index `4` (`Deterministic`): an outside write of `5` through the
declared device window is absorbed by the told prefix, but the loaded word
in the behaviour differs. -/
theorem ref235_4 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.outside 1 0, .deterministic, .switch 20004 20004]) = false)
    (hforms : M.srules.forms (rText [.outside 1 0, .deterministic, .switch 20004 20004]) =
      [rText [.outside 1 0, .deterministic, .switch 20004 20004]])
    (hT : M.srules.template (rText [.outside 1 0, .deterministic, .switch 20004 20004]) =
      [(S.SInstr.load .rax ⟨.rbx, 0⟩, none)]) :
    ∃ os hw, ¬ M.accepts (rText [.outside 1 0, .deterministic, .switch 20004 20004]) ∧
      WellFormedText (rText [.outside 1 0, .deterministic, .switch 20004 20004]) ∧
      M.hwOkS (rText [.outside 1 0, .deterministic, .switch 20004 20004]) hw ∧
      S.OsOk (M.scontract (rText [.outside 1 0, .deterministic, .switch 20004 20004])) os ∧
      ¬ (sImageList (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) os hw).getD 4
        True := by
  have hprint : ∀ d ∈ ([.outside 1 0, .deterministic, .switch 20004 20004] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.outside 1 0, .deterministic, .switch 20004 20004] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.outside 1 0, .deterministic, .switch 20004 20004] : List DeclLine), ∀ n,
      d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.outside 1 0, .deterministic, .switch 20004 20004] : List DeclLine), ∀ b n,
      d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.outside 1 0, .deterministic, .switch 20004 20004] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> cases h
  have hentries : entriesOfText (rText [.outside 1 0, .deterministic, .switch 20004 20004]) = [] :=
    rText_entries hprint hentry
  have hrowsText : rowsOfText (rText [.outside 1 0, .deterministic, .switch 20004 20004]) = [] := by
    show rowsOfText (printTextOf [.outside 1 0, .deterministic, .switch 20004 20004] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaultsNone :
      (Decl.ofText (rText [.outside 1 0, .deterministic, .switch 20004 20004])).faults = none := by
    show (Decl.ofText (printTextOf [.outside 1 0, .deterministic, .switch 20004 20004] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.outside 1 0, .deterministic, .switch 20004 20004]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaultsNone, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, -, hcrashes, hfaults, hcpu, hsamp, hconf⟩ := hw_of_rows hrows
    (fun i hi => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
    (fun c hc => by
      obtain ⟨i, hi, hm, -⟩ := hc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega)
    hforms hT (by simp only [List.length_cons, List.length_nil]; omega)
  have hcode0 : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).code 0 =
      some (.load .rax ⟨.rbx, 0⟩) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have ht0rip : t0.rip = 0 := rfl
  have ht0entry : t0.entry = 0 := rfl
  have hreg0 : ∀ q, t0.reg q = 0 := fun q => start_reg q
  have haddr0 : t0.addr ⟨.rbx, 0⟩ = 0 := by
    simp only [S.Thread.addr, hreg0, Nat.add_zero, word_zero]
  have hctxOf0 : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.ctxOf 0 =
      some 0 := by
    rw [image_ctxOf_of hentries]
    simp only [↓reduceIte]
  have hctx0 : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.ctxOf t0.entry =
      some 0 := by
    rw [ht0entry]
    exact hctxOf0
  have hdetImg : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.deterministic =
      true := by
    show (Decl.ofText (printTextOf [.outside 1 0, .deterministic, .switch 20004 20004] [p0Send])).deterministic =
      true
    rw [decl_deterministic_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.any_cons, List.any_nil, Bool.false_or, Bool.true_or, or_true]
  have houtside1 : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.outside 1 =
      true := by
    show (Decl.ofText (printTextOf [.outside 1 0, .deterministic, .switch 20004 20004] [p0Send])).outside 1 =
      true
    rw [decl_outside_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.any_cons, List.any_nil,
      show ((1 : Nat) == 1) = true from rfl, Bool.true_or, Bool.or_true]
  set s1m : S.SState := ⟨(S.SState.start S.genericOs).threads,
    S.setByte (S.SState.start S.genericOs).mem 0 5, (S.SState.start S.genericOs).durable,
    (none, 0 / 8 * 8, S.read64 (S.SState.start S.genericOs).mem (0 / 8 * 8), []) ::
      (S.SState.start S.genericOs).stale, (S.SState.start S.genericOs).starts,
    (S.SState.start S.genericOs).quot, (S.SState.start S.genericOs).flushing,
    (S.SState.start S.genericOs).mapped, (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩ with hs1mdef
  have hs1m_threads : s1m.threads 0 = some t0 := rfl
  have hstep_out : S.SStep (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).code
      S.genericOs hw (S.SState.start S.genericOs) (.outside 1 0 5) s1m :=
    S.SStep.outside (by omega)
  have hread5 : S.read64 (t0.view s1m.mem) (t0.addr ⟨.rbx, 0⟩) = 5 := by
    rw [haddr0]
    show S.read64 (S.setByte (S.SState.start S.genericOs).mem 0 5) 0 = 5
    simp only [S.read64]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [S.setByte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.zero_add, S.SState.start, show ¬ ((1 : Nat) = 0) by omega,
      show ¬ ((2 : Nat) = 0) by omega, show ¬ ((3 : Nat) = 0) by omega,
      show ¬ ((4 : Nat) = 0) by omega, show ¬ ((5 : Nat) = 0) by omega,
      show ¬ ((6 : Nat) = 0) by omega, show ¬ ((7 : Nat) = 0) by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (show (5 : Nat) < 256 by omega), Nat.zero_mod, zero_mul, pow_zero,
      mul_one, Nat.add_zero]
  have hstep1 := step_load (os := S.genericOs) (hw := hw) hs1m_threads
    thread_start_facts.2.1 thread_start_facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view s1m.mem)
          (t0.addr ⟨.rbx, 0⟩))).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s2 := execSucc s1m 0 ((t0.set .rax (S.read64 (t0.view s1m.mem)
    (t0.addr ⟨.rbx, 0⟩))).next) s1m.mem with hs2def
  set tr1 : S.STrace := [(S.SState.start S.genericOs, .outside 1 0 5),
    (s1m, .exec 0 0)] with htr1def
  have htr10 : tr1[0]? = some (S.SState.start S.genericOs, .outside 1 0 5) := rfl
  have htr11 : tr1[1]? = some (s1m, .exec 0 0) := rfl
  have hrun1 : S.SRun (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) S.genericOs hw
      (S.SState.start S.genericOs) tr1 s2 :=
    S.SRun.cons hstep_out (S.SRun.cons hstep1 (S.SRun.nil _))
  have hkeep1 : S.OutsideKeeps tr1 (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) hw
      hw.confined := by
    constructor
    · intro i s party a v hi
      have hmem : (s, S.SEv.outside party a v) ∈ tr1 :=
        List.mem_iff_getElem?.mpr ⟨i, hi⟩
      simp only [htr1def, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        Prod.mk.injEq, SEv.outside.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, h2⟩
      · exact ⟨Or.inl houtside1, fun hc => by
          rw [hconf] at hc
          change (false : Bool) = true at hc
          cases hc⟩
      · cases h2
    · intro i s party a hi
      have hmem : (s, S.SEv.outsideRead party a) ∈ tr1 :=
        List.mem_iff_getElem?.mpr ⟨i, hi⟩
      simp only [htr1def, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨-, h2⟩ | ⟨-, h2⟩ <;> cases h2
  have hruns1 : S.Runs (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) S.genericOs hw
      tr1 :=
    ⟨⟨s2, hrun1⟩, hkeep1⟩
  have hread0 : S.read64 (t0.view (S.SState.start S.genericOs).mem)
      (t0.addr ⟨.rbx, 0⟩) = 0 := by
    rw [haddr0]
    show S.read64 (fun _ : Nat => (0 : Nat)) 0 = 0
    simp only [S.read64]
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_mod,
      zero_mul, add_zero, Nat.zero_add]
  have hstep0 := step_load (os := S.genericOs) (hw := hw) ht0 thread_start_facts.2.1
    thread_start_facts.2.2.1 hcode0
    (by simp only [S.Mem.encodable, decide_eq_true_eq]; exact Or.inl (by omega))
    (fun n hn => by
      have hb : ((t0.set .rax (S.read64 (t0.view (S.SState.start S.genericOs).mem)
          (t0.addr ⟨.rbx, 0⟩))).next).buf = [] := rfl
      rw [hb]
      simp only [List.length_nil]
      omega) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  set s1 := execSucc (S.SState.start S.genericOs) 0
    ((t0.set .rax (S.read64 (t0.view (S.SState.start S.genericOs).mem)
      (t0.addr ⟨.rbx, 0⟩))).next) (S.SState.start S.genericOs).mem with hs1def
  set tr2 : S.STrace := [(S.SState.start S.genericOs, .exec 0 0)] with htr2def
  have htr20 : tr2[0]? = some (S.SState.start S.genericOs, .exec 0 0) := rfl
  have hrun2 : S.SRun (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) S.genericOs hw
      (S.SState.start S.genericOs) tr2 s1 :=
    S.SRun.cons hstep0 (S.SRun.nil _)
  have hkeep2 : S.OutsideKeeps tr2 (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) hw
      hw.confined :=
    outsideKeeps_none (fun p hp => by
      simp only [htr2def, List.mem_singleton] at hp
      subst hp
      exact ⟨fun party a v hv => S.SEv.noConfusion hv,
        fun party a hv => S.SEv.noConfusion hv⟩)
  have hruns2 : S.Runs (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) S.genericOs hw
      tr2 :=
    ⟨⟨s1, hrun2⟩, hkeep2⟩
  have hmap1 : S.mappedRanges (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) tr1 0 =
      [] := rfl
  have hmap2 : S.mappedRanges (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) tr2 0 =
      [] := rfl
  have hstart1 : ∀ i, i < 2 → tr1.startOf i = 0 := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
        cases i with
        | zero => rfl
        | succ i => omega
  have hstart2 : ∀ i, i < 1 → tr2.startOf i = 0 := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => omega
  have hcond1 : (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.ctxOf t0.entry =
        some 0 ∧
      ∃ x, t0.addr ⟨.rbx, 0⟩ ≤ x ∧ x < t0.addr ⟨.rbx, 0⟩ + 8 ∧
        (∀ p ∈ t0.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧
        tr1.ByteFromOutside (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 1 x := by
    refine ⟨hctx0, 0, by rw [haddr0], by rw [haddr0]; omega,
      fun p hp => absurd hp List.not_mem_nil, Or.inr ⟨0, S.SState.start S.genericOs,
        S.SEv.outside 1 0 5, le_refl 0, by omega, htr10, Or.inr ⟨1, 5, rfl⟩,
        fun m' hm1 hm2 => by omega⟩⟩
  have hread5' : S.read64 (t0.view s1m.mem) 0 = 5 := by
    rw [← haddr0]
    exact hread5
  have hread0' : S.read64 (t0.view (S.SState.start S.genericOs).mem) 0 = 0 := by
    rw [← haddr0]
    exact hread0
  have htold1 : S.toldIn (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) id tr1 0 0 =
      [(0, [], 5, [])] := by
    have hlen2 : tr1.length = 2 := rfl
    have hrange2 : List.range tr1.length = [0, 1] := rfl
    simp only [S.toldIn, hrange2, List.filterMap_cons, List.filterMap_nil,
      hstart1 0 (by omega), hstart1 1 (by omega), htr10, htr11, hs1m_threads, ht0rip,
      hcode0, Option.toList_none, Option.toList_some, List.nil_append, List.append_nil]
    rw [if_pos hcond1]
    simp only [hread5', haddr0, id_eq, ↓reduceIte]
  have htold2 : S.toldIn (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004]))
      (fun a : Nat => a) tr2 0 0 =
      [] := by
    have hrange1 : List.range tr2.length = [0] := rfl
    have hcond10 : ¬ ((M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.ctxOf
          t0.entry = some 0 ∧
        ∃ x, t0.addr ⟨.rbx, 0⟩ ≤ x ∧ x < t0.addr ⟨.rbx, 0⟩ + 8 ∧
          (∀ p ∈ t0.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧
          tr2.ByteFromOutside (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 0 x) := by
      rintro ⟨-, x, -, -, -, hbyte⟩
      rcases hbyte with ⟨hst, -⟩ | ⟨m, s, e, -, hm2, -, -, -⟩
      · have hsb : tr2.startBegin 0 = 0 := rfl
        omega
      · omega
    simp only [S.toldIn, hrange1, List.filterMap_cons, List.filterMap_nil,
      hstart2 0 (by omega), htr20, ht0, ht0rip, hcode0, hcond10, ↓reduceIte,
      Option.toList_none, Option.toList_some, List.nil_append, List.append_nil]
  have hrr : S.RangeRenaming (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) tr1 tr2 0
      id := by
    refine ⟨Function.injective_id, by rw [hmap1, hmap2], ?_, ?_⟩
    · intro i b len b' len' hb _
      rw [hmap1] at hb
      cases hb
    · intro a _
      rfl
  have htoldAgree : S.ToldAgree (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) tr1 tr2
      0 id := by
    refine ⟨hrr, fun c' => ?_⟩
    by_cases hc : c' = 0
    · subst hc
      exact Or.inr (by rw [htold1, htold2]; exact List.nil_prefix)
    · have hcond1c : ¬ ((M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.ctxOf
            t0.entry = some c' ∧
          ∃ x, t0.addr ⟨.rbx, 0⟩ ≤ x ∧ x < t0.addr ⟨.rbx, 0⟩ + 8 ∧
            (∀ p ∈ t0.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧
            tr1.ByteFromOutside (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 1 x) := by
        rintro ⟨hctxeq, -⟩
        rw [hctx0] at hctxeq
        exact hc (Option.some.inj hctxeq).symm
      have hcond2c : ¬ ((M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])).decl.ctxOf
            t0.entry = some c' ∧
          ∃ x, t0.addr ⟨.rbx, 0⟩ ≤ x ∧ x < t0.addr ⟨.rbx, 0⟩ + 8 ∧
            (∀ p ∈ t0.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧
            tr2.ByteFromOutside (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 0 x) := by
        rintro ⟨hctxeq, -⟩
        rw [hctx0] at hctxeq
        exact hc (Option.some.inj hctxeq).symm
      have ht1c : S.toldIn (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) id tr1 c' 0 =
          [] := by
        have hrange2 : List.range tr1.length = [0, 1] := rfl
        simp only [S.toldIn, hrange2, List.filterMap_cons, List.filterMap_nil,
          hstart1 0 (by omega), hstart1 1 (by omega), htr10, htr11, hs1m_threads, ht0rip,
          hcode0, hcond1c, ↓reduceIte, Option.toList_none, List.nil_append,
          List.append_nil]
      have ht2c : S.toldIn (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004]))
          (fun a : Nat => a) tr2 c' 0 = [] := by
        have hrange1 : List.range tr2.length = [0] := rfl
        simp only [S.toldIn, hrange1, List.filterMap_cons, List.filterMap_nil,
          hstart2 0 (by omega), htr20, ht0, ht0rip, hcode0, hcond2c, ↓reduceIte,
          Option.toList_none, List.nil_append, List.append_nil]
      rw [ht1c, ht2c]
      exact Or.inl List.nil_prefix
  have hop1 : tr1.op (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 1 = none :=
    op_eq_none_of_ann_none htr11 hann0
  have hop2 : tr2.op (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 0 = none :=
    op_eq_none_of_ann_none htr20 hann0
  have hctx1 : tr1.ctx (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 1 0 = some 0 := by
    simp only [S.STrace.ctx, S.STrace.threadAt, htr11, hs1m_threads, Option.bind_some,
      ht0entry, hctxOf0]
  have hctx2 : tr2.ctx (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) 0 0 = some 0 := by
    simp only [S.STrace.ctx, S.STrace.threadAt, htr20, ht0, Option.bind_some, ht0entry,
      hctxOf0]
  have hthread1 : tr1.thread 1 = some 0 := rfl
  have hthread10 : tr1.thread 0 = none := rfl
  have hbeh1 : ∀ θ : Nat → Nat, (∀ a, θ a = a) →
      S.behaviourIn (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) θ tr1 0 0 =
      [(none, 0, [], 5, [])] := by
    intro θ hθ
    have hrange2 : List.range tr1.length = [0, 1] := rfl
    simp only [S.behaviourIn, hrange2, List.filterMap_cons, List.filterMap_nil,
      hstart1 0 (by omega), hstart1 1 (by omega), hthread10, hthread1, hctx1, htr10,
      htr11, hs1m_threads, ht0rip, hcode0, hop1, haddr0, hread5', hθ 0, ↓reduceIte,
      Option.toList_none, Option.toList_some, List.nil_append, List.append_nil]
  have hbeh2 : S.behaviourIn (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004]))
      (fun a : Nat => a) tr2 0 0 =
      [(none, 0, [], 0, [])] := by
    have hrange1 : List.range tr2.length = [0] := rfl
    have hthread2 : tr2.thread 0 = some 0 := rfl
    simp only [S.behaviourIn, hrange1, List.filterMap_cons, List.filterMap_nil,
      hstart2 0 (by omega), hthread2, hctx2, htr20, ht0, ht0rip, hcode0, hop2, haddr0,
      hread0', id_eq, ↓reduceIte, Option.toList_none, Option.toList_some, List.nil_append,
      List.append_nil]
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.outside 1 0, .deterministic]) (n := 20004)
        hprint hentry (by omega) declsWF_outDet)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  change S.Deterministic (M.simage (rText [.outside 1 0, .deterministic, .switch 20004 20004])) S.genericOs
    hw at hget
  obtain ⟨θ, hToldθ, hbeh, -⟩ := hget hdetImg hcpu tr1 tr2 hruns1 hruns2 0 ⟨id, htoldAgree⟩
  have hθid : ∀ a, θ a = a := fun a =>
    hToldθ.1.2.2.2 a (fun b len hb => by
      rw [hmap1] at hb
      cases hb)
  have hbeh0 := hbeh 0
  rw [hbeh1 θ hθid, hbeh2] at hbeh0
  rcases hbeh0 with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
  · have h50 : (5 : Nat) = 0 := congrArg (fun r => r.2.2.2.1) ht.1
    omega
  · have h05 : (0 : Nat) = 5 := congrArg (fun r => r.2.2.2.1) ht.1
    omega

end Gabbro.Core.Goal.M1.RefS
