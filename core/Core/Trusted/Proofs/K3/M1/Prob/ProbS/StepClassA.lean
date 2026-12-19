module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.DeclFacts
public import Core.Trusted.Proofs.Platform.S.Contract

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Generic step classification on S for register-only templates (assignment K3-W9): from a state
  with only thread `0`, of empty buffer, at an encodable register instruction of the image,
  every step is a thread step of thread `0` (execute, call or wait), a crash, or a step that
  leaves every thread unchanged. No thread is ever created, none is forced out, and no trap,
  flush, drain or processor glitch is possible.
-/

/-- The contract a program with os `0`, no durable region and neither row `17` nor row `19`
    selected is the generic contract. -/
theorem scontract_eq_generic {M : CodeModel} {p : String}
    (hos : osOfText p = 0) (hdur : durableOfText p = none)
    (h17 : 17 ∉ rowsOfText p) (h19 : 19 ∉ rowsOfText p) :
    M.scontract p = S.genericContract := by
  have hf : (rowsOfText p).contains 17 = false := by
    rcases Bool.eq_false_or_eq_true ((rowsOfText p).contains 17) with h | h
    · exact absurd (List.contains_iff_mem.1 h) h17
    · exact h
  have hs : (rowsOfText p).contains 19 = false := by
    rcases Bool.eq_false_or_eq_true ((rowsOfText p).contains 19) with h | h
    · exact absurd (List.contains_iff_mem.1 h) h19
    · exact h
  simp only [CodeModel.scontract, hos, hdur, S.osCatalogue, Option.getD_some, hf, hs]
  rfl

/-- An operating system keeping the selected contract of a program with os `0` and no durable
    region keeps the generic contract: the selected contract differs only in the persistent
    range (empty here) and in the `freshRandom` and `fairSched` fields, whose generic
    obligations are vacuous. -/
theorem osOk_generic_of_scontract {M : CodeModel} {p : String} {os : S.Os}
    (hos0 : osOfText p = 0) (hdur0 : durableOfText p = none)
    (hos : S.OsOk (M.scontract p) os) : S.OsOk S.genericContract os := by
  obtain ⟨hio, hsp, hex, hpers⟩ := scontract_generic (M := M) hos0 hdur0
  refine ⟨hos.total, hos.answerWord, ?_, ?_, ?_, ?_, ?_, ?_, hos.spawnAnswers, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hos.disjointMaps, ?_, ?_, ?_⟩
  · intro hist n args view view' mapped r r' ps ps' hinput hanswer hr' hps'
    exact hos.inputsFree hist n args view view' mapped r r' ps ps' (by rw [hio]; exact hinput)
      hanswer hr' hps'
  · intro hist n args v v' mapped r ps hinput hsame hanswer
    have hsame' : S.SameReads (M.scontract p) n args v v' := by
      intro a b len hr hab hlt
      exact hsame a b len (by rw [← hio]; exact hr) hab hlt
    exact hos.readsOnly hist n args v v' mapped r ps (by rw [hio]; exact hinput) hsame' hanswer
  · intro hist n args view mapped r ps hanswer pp hp
    obtain ⟨h1, h2, a, len, hfill, hle1, hle2⟩ :=
      hos.stores hist n args view mapped r ps hanswer pp hp
    exact ⟨h1, h2, a, len, by rw [← hio]; exact hfill, hle1, hle2⟩
  · intro n args e sp h
    have h' := hos.spawns n args e sp h
    rw [hsp] at h'
    exact h'
  · intro n
    have h' := hos.exits n
    rw [hex] at h'
    exact h'
  · intro n args k
    have h' := hos.stops n args k
    rwa [hio] at h'
  · intro hist n args view mapped r ps hsp hspawn hans
    exact hos.spawnFails hist n args view mapped r ps (by rw [hio]; exact hsp) hspawn hans
  · intro hist n args view mapped r ps h1 hanswer
    exact hos.stopAnswer hist n args view mapped r ps (by rw [hio]; exact h1) hanswer
  · intro hist n args view mapped r ps h1 hanswer hr
    have h' := hos.mapsFixed hist n args view mapped r ps (by rw [hio]; exact h1) hanswer hr
    rwa [hio] at h'
  · intro x
    rw [hos.persists x]
    exact hpers x
  · intro hist hist' n args args' view mapped r ps heq hblind houtput hlen hagree hanswer
    simp only [S.HistBlindEq] at heq
    rw [← hio] at heq
    exact hos.blindAnswers hist hist' n args args' view mapped r ps heq (by rw [hio]; exact hblind)
      (by rw [hio]; exact houtput) hlen
      (fun j hj => hagree j (fun hc => hj (by rw [hio]; exact hc))) hanswer
  · intro hist n args view mapped r ps h1 hanswer
    exact hos.revokeAnswer hist n args view mapped r ps (by rw [hio]; exact h1) hanswer
  · intro n args regs f r h
    exact hos.keepsRegs n args regs f r (by rw [hio]; exact h)
  · intro n args regs f h
    exact hos.keepsFlags n args regs f (by rw [hio]; exact h)
  · intro n args r
    rw [← hio]
    exact hos.mapsAgree n args r
  · intro n
    rw [← hio]
    exact hos.fixedAgree n
  · intro n args
    rw [← hio]
    exact hos.blocksAgree n args
  · intro hf
    cases hf
  · intro hf
    cases hf
  · intro hb
    cases hb

/-- The generic host keeps the selected contract of a program with os `0` and no durable
    region: it is fresh (`Os.freshRandom`) with history-independent input answers, and its
    scheduler is fair. -/
theorem osOk_scontract_genericOs {M : CodeModel} {p : String}
    (hos0 : osOfText p = 0) (hdur0 : durableOfText p = none) :
    S.OsOk (M.scontract p) S.genericOs := by
  obtain ⟨hio, hsp, hex, hpers⟩ := scontract_generic (M := M) hos0 hdur0
  have hg := S.osOk_genericOs.1
  refine ⟨hg.total, hg.answerWord, ?_, ?_, ?_, ?_, ?_, ?_, hg.spawnAnswers, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg.disjointMaps, ?_, ?_, ?_⟩
  · intro hist n args view view' mapped r r' ps ps' hinput hanswer hr' hps'
    rw [hio] at hinput
    exact hg.inputsFree hist n args view view' mapped r r' ps ps' hinput hanswer hr' hps'
  · intro hist n args v v' mapped r ps hinput hsame hanswer
    rw [hio] at hinput
    have hsame' : S.SameReads S.genericContract n args v v' := by
      intro a b len hr hab hlt
      exact hsame a b len (by rw [hio]; exact hr) hab hlt
    exact hg.readsOnly hist n args v v' mapped r ps hinput hsame' hanswer
  · intro hist n args view mapped r ps hanswer pp hp
    obtain ⟨h1, h2, a, len, hfill, hle1, hle2⟩ :=
      hg.stores hist n args view mapped r ps hanswer pp hp
    exact ⟨h1, h2, a, len, by rw [hio]; exact hfill, hle1, hle2⟩
  · intro n args e sp h
    have h' := hg.spawns n args e sp h
    rw [hsp]
    exact h'
  · intro n
    rw [hex]
    exact hg.exits n
  · intro n args k
    rw [hio]
    exact hg.stops n args k
  · intro hist n args view mapped r ps hsp hspawn hans
    rw [hio] at hsp
    exact hg.spawnFails hist n args view mapped r ps hsp hspawn hans
  · intro hist n args view mapped r ps h1 hanswer
    rw [hio] at h1
    exact hg.stopAnswer hist n args view mapped r ps h1 hanswer
  · intro hist n args view mapped r ps h1 hanswer hr
    rw [hio] at h1
    rw [hio]
    exact hg.mapsFixed hist n args view mapped r ps h1 hanswer hr
  · intro x
    rw [hpers x]
    rfl
  · intro hist hist' n args args' view mapped r ps heq hblind houtput hlen hagree hanswer
    rw [hio] at hblind houtput hagree
    simp only [S.HistBlindEq] at heq
    rw [hio] at heq
    exact hg.blindAnswers hist hist' n args args' view mapped r ps heq hblind houtput hlen hagree hanswer
  · intro hist n args view mapped r ps h1 hanswer
    rw [hio] at h1
    exact hg.revokeAnswer hist n args view mapped r ps h1 hanswer
  · intro n args regs f r h
    rw [hio] at h
    exact hg.keepsRegs n args regs f r h
  · intro n args regs f h
    rw [hio] at h
    exact hg.keepsFlags n args regs f h
  · intro n args r
    rw [hio]
    exact hg.mapsAgree n args r
  · intro n
    rw [hio]
    exact hg.fixedAgree n
  · intro n args
    rw [hio]
    exact hg.blocksAgree n args
  · intro hf
    refine ⟨rfl, ?_⟩
    intro hist hist' n args view view' mapped mapped' r ps hinput hanswer
    rw [hio] at hinput
    have hn0 : n = 0 := by
      by_contra hn
      change (if n = 0 then some (args.getD 0 0) else none).isSome = true at hinput
      rw [if_neg hn] at hinput; cases hinput
    subst hn0
    obtain ⟨hps, hcond⟩ := hanswer
    exact ⟨hps, by rw [if_pos rfl] at hcond ⊢; exact hcond⟩
  · intro hf
    exact ⟨rfl, Nat.zero_lt_one⟩
  · intro hb n args hout
    rw [hio] at hb
    cases hb

/-- A hardware whose selected rows include `7` and `3` has no processor fault and no memory
    fault. -/
theorem hwOkS_facts {M : CodeModel} {p : String} {hw : S.SHw}
    (h7 : 7 ∈ M.rowsOfS p) (h3mem : 3 ∈ M.rowsOfS p) (hhw : M.hwOkS p hw) :
    hw.cpuFaults = false ∧ hw.faults = false ∧ (∃ n, hw.bufLimit = some n) := by
  obtain ⟨h, hrowsH, -, -, -, -, -, -, -, hfail1, -, -, -, -, -, -, -, hcpu, -, -, hbuf, -, -⟩ := hhw
  have hcpuF : hw.cpuFaults = false := hcpu ⟨7, h7, rfl⟩
  have h3 : h.faults = false := hrowsH 3 h3mem
  have hfaults : hw.faults = false := by
    cases hf : hw.faults with
    | false => rfl
    | true =>
        have hcontra := hfail1 hf
        rw [h3] at hcontra
        change (false = true) at hcontra
        cases hcontra
  exact ⟨hcpuF, hfaults, hbuf⟩

/-- An operating system keeping the generic contract stores nothing on any call. -/
theorem os_ps_nil {os : S.Os} (hos : S.OsOk S.genericContract os) :
    ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → ps = [] := by
  intro hist n args view mapped r ps hans
  cases ps with
  | nil => rfl
  | cons p ps =>
      obtain ⟨-, -, a, len, hfills, -⟩ := hos.stores hist n args view mapped r (p :: ps) hans p
        List.mem_cons_self
      cases hfills

/-- `2 ^ 64` exceeds every immediate of the templates. -/
theorem lt_two_pow64 : ∀ n, n ≤ 10 → n < 2 ^ 64 := by
  intro n hn
  have h63 : (16 : Nat) ≤ 2 ^ 63 := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 4 ≤ 63 by omega)
    omega
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
  omega

end Gabbro.Core.Goal.M1
