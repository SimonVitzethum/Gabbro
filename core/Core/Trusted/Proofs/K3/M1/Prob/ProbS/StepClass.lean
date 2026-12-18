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
  have hf : (decide (17 ∈ rowsOfText p)) = false := by
    rw [decide_eq_false_iff_not]; exact h17
  have hs : (decide (19 ∈ rowsOfText p)) = false := by
    rw [decide_eq_false_iff_not]; exact h19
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
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hos.disjointMaps, ?_, ?_⟩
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
  · intro hist n args args' view mapped r ps hblind houtput hlen hagree hanswer
    have hagree' : ∀ j, (M.scontract p).io.payloadArg n ≠ some j →
        args[j]? = args'[j]? := by
      intro j hj
      exact hagree j (by rw [← hio]; exact hj)
    exact hos.blindAnswers hist n args args' view mapped r ps (by rw [hio]; exact hblind)
      (by rw [hio]; exact houtput) hlen hagree' hanswer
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

/-- The generic host keeps the selected contract of a program with os `0` and no durable
    region: it is fresh (`Os.freshRandom`) with history-independent input answers, and its
    scheduler is fair. -/
theorem osOk_scontract_genericOs {M : CodeModel} {p : String}
    (hos0 : osOfText p = 0) (hdur0 : durableOfText p = none) :
    S.OsOk (M.scontract p) S.genericOs := by
  obtain ⟨hio, hsp, hex, hpers⟩ := scontract_generic (M := M) hos0 hdur0
  have hg := S.osOk_genericOs.1
  refine ⟨hg.total, hg.answerWord, ?_, ?_, ?_, ?_, ?_, ?_, hg.spawnAnswers, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg.disjointMaps, ?_, ?_⟩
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
  · intro hist n args args' view mapped r ps hblind houtput hlen hagree hanswer
    rw [hio] at hblind houtput hagree
    exact hg.blindAnswers hist n args args' view mapped r ps hblind houtput hlen hagree hanswer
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
    rfl

/-- A hardware whose selected rows include `7` and `3` has no processor fault and no memory
    fault. -/
theorem hwOkS_facts {M : CodeModel} {p : String} {hw : S.SHw}
    (h7 : 7 ∈ M.rowsOfS p) (h3mem : 3 ∈ M.rowsOfS p) (hhw : M.hwOkS p hw) :
    hw.cpuFaults = false ∧ hw.faults = false ∧ (∃ n, hw.bufLimit = some n) := by
  obtain ⟨h, hrowsH, -, -, -, -, -, -, -, hfail1, -, -, -, -, -, -, -, hcpu, -, hbuf, -, -⟩ := hhw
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

/-- The instructions the templates use: register moves with small immediates, arithmetic,
    comparison, jumps and the system call. -/
def RegInstr (i : S.SInstr) : Prop :=
  (∃ d n, n < 2 ^ 64 ∧ i = .movRI d n) ∨ (∃ d s, i = .movRR d s) ∨
  (∃ o d s, i = .alu o d s) ∨ (∃ a b, i = .cmp a b) ∨ (∃ t, i = .jmp t) ∨
  (∃ cc t, i = .jcc cc t) ∨ i = .syscall

/-- Every template instruction is encodable. -/
theorem regInstr_encodable {i : S.SInstr} (hi : RegInstr i) : i.encodable = true := by
  rcases hi with ⟨d, n, hn, rfl⟩ | ⟨d, s, rfl⟩ | ⟨o, d, s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨t, rfl⟩ |
    ⟨cc, t, rfl⟩ | rfl
  · simp only [S.SInstr.encodable, decide_eq_true_eq]
    exact hn
  all_goals rfl

/-- Executing a template instruction keeps the entry, buffer, done and blocked flags, and
    writes no memory. -/
theorem exec_props {hw : S.SHw} {st : Nat} {m : S.Bytes} {t t' : S.Thread} {i : S.SInstr}
    {m' : S.Bytes} (hi : RegInstr i) (h : S.Exec hw st m t i t' m') :
    t'.entry = t.entry ∧ t'.buf = t.buf ∧ t'.done = t.done ∧ t'.blocked = t.blocked ∧
    m' = m := by
  rcases hi with ⟨d, n, -, rfl⟩ | ⟨d, s, rfl⟩ | ⟨o, d, s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨t, rfl⟩ |
    ⟨cc, t, rfl⟩ | rfl
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h with
    | jccTaken _ hcc => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | jccNext hcc => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- The thread after a call of thread `0` in a state with only thread `0`, at a call number
    `0`, `1` or `4`: the caller advances, ends exactly for the exit call, is unblocked, keeps
    every register but `rax`, `rcx`, `r11` and its flags, and no other thread appears. -/
theorem call_props {img : S.SImage} {os : S.Os} {hw : S.SHw} {s s' : S.SState}
    {t : S.Thread} {r : Nat} {ps : List S.Pending}
    (hos : S.OsOk S.genericContract os) (hio : img.io = S.genericContract.io)
    (honly : ∀ j, j ≠ 0 → s.threads j = none) (ht0 : s.threads 0 = some t)
    (hn : t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4)
    (hcall : S.SStep img.code os hw s (.call 0 (t.reg .rax) t.args r ps) s') :
    ∃ t', s'.threads 0 = some t' ∧ t'.entry = t.entry ∧ t'.rip = t.rip + 1 ∧
      t'.done = decide (t.reg .rax = 4) ∧ t'.blocked = false ∧ t'.buf = t.buf ++ ps ∧
      t'.flags = t.flags ∧ t'.reg .rax = S.word r ∧
      (∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → t'.reg q = S.word (t.reg q)) ∧
      (∀ j, j ≠ 0 → s'.threads j = none) := by
  have hexits : os.exits (t.reg .rax) = decide (t.reg .rax = 4) := by
    by_cases h4 : t.reg .rax = 4
    · rw [h4]
      exact (hos.exits 4).mpr rfl
    · have hd : decide (t.reg .rax = 4) = false := by
        simp only [decide_eq_false_iff_not]
        exact h4
      rw [hd]
      cases he : os.exits (t.reg .rax) with
      | false => rfl
      | true => exact absurd ((hos.exits _).mp he) h4
  have hspn : os.spawn (t.reg .rax) t.args = none := by
    cases hsp : os.spawn (t.reg .rax) t.args with
    | none => rfl
    | some e =>
        obtain ⟨h1, -, -⟩ := hos.spawns (t.reg .rax) t.args e.1 e.2 (by rw [hsp])
        rcases hn with h | h | h <;> rw [h] at h1 <;> cases h1
  have hstop : os.stops (t.reg .rax) t.args = none := by
    cases hst : os.stops (t.reg .rax) t.args with
    | none => rfl
    | some j =>
        obtain ⟨h1, -⟩ := (hos.stops (t.reg .rax) t.args j).mp (by rw [hst])
        change decide (t.reg .rax = 8) = true at h1
        simp only [decide_eq_true_eq] at h1
        rcases hn with h | h | h <;> rw [h] at h1 <;> cases h1
  have hmaps : os.maps (t.reg .rax) t.args r = none := by
    rw [hos.mapsAgree]
    rcases hn with h | h | h <;> rw [h] <;> rfl
  have hkeeps : ∀ q, os.callRegs (t.reg .rax) t.args t.reg t.flags q = t.reg q :=
    fun q => hos.keepsRegs (t.reg .rax) t.args t.reg t.flags q rfl
  have hkeepsF : os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags :=
    hos.keepsFlags (t.reg .rax) t.args t.reg t.flags rfl
  generalize hgen : S.SEv.call 0 (t.reg .rax) t.args r ps = e at hcall
  cases hcall with
  | exec => cases hgen
  | drain => cases hgen
  | call hthread _ _ _ _ _ _ _ _ _ _ =>
      simp only [S.SEv.call.injEq] at hgen
      obtain ⟨rfl, -, -, rfl, rfl⟩ := hgen
      rw [ht0] at hthread
      cases hthread
      refine ⟨_, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl, fun q hq1 hq2 hq3 => ?_,
        fun j hj => ?_⟩
      · simp only [S.callState, hstop, hspn, hmaps, hexits, S.SState.stopped]
      · simp only [S.callState, hstop, hspn, hmaps, S.SState.stopped]
      · simp only [S.callState, hstop, hspn, hmaps, hkeepsF, S.SState.stopped, S.Thread.next,
          S.Thread.set]
      · simp only [S.callState, hstop, hspn, hmaps, hkeeps, S.SState.stopped, S.Thread.set,
          S.Thread.next, hq1, hq2, hq3, ↓reduceIte]
      · simp only [S.callState, hstop, hspn, hmaps, hkeeps, S.SState.stopped, S.Thread.set,
          hj, honly j hj, ↓reduceIte, Option.map_none]
  | flush => cases hgen
  | evict => cases hgen
  | crash => cases hgen
  | fault => cases hgen
  | glitch => cases hgen
  | spec => cases hgen
  | outside => cases hgen
  | outsideRead => cases hgen
  | sampled => cases hgen
  | trap => cases hgen
  | flushDone => cases hgen
  | wait => cases hgen
  | splitTrap => cases hgen
  | outsideOffer => cases hgen
  | udTrap => cases hgen
  | stopNow => cases hgen

/-- A template instruction is no flush, division or locked memory instruction. -/
theorem regInstr_not_mem {i : S.SInstr} (hi : RegInstr i) :
    (∀ o, i ≠ .clflush o) ∧ (∀ r, i ≠ .div r) ∧ (∀ o r, i ≠ .xchg o r) ∧
    (∀ o r, i ≠ .cmpxchg o r) := by
  rcases hi with ⟨d, n, -, rfl⟩ | ⟨d, s, rfl⟩ | ⟨o, d, s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨t, rfl⟩ |
    ⟨cc, t, rfl⟩ | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | exact fun _ _ h => by cases h
      | exact fun _ h => by cases h

/-- The classification of one step from a state with only thread `0` at a template
    instruction: a thread step of thread `0` (execute, call or wait), a crash, or no change to
    any thread. -/
theorem step_class {img : S.SImage} {tcode : List (S.SInstr × Option S.SOp)}
    (hcode : ∀ a, img.code a = (tcode[a]?).map Prod.fst)
    (hkind : ∀ i ∈ tcode.map Prod.fst, RegInstr i)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk S.genericContract os) (hio : img.io = S.genericContract.io)
    (hcpu : hw.cpuFaults = false)
    {s s' : S.SState} {e : S.SEv} {t : S.Thread}
    (honly : ∀ j, j ≠ 0 → s.threads j = none) (ht0 : s.threads 0 = some t)
    (hstop0 : s.stopping = []) (hbuf : t.buf = []) (hcoderip : ∃ i, img.code t.rip = some i)
    (hsys : img.code t.rip = some .syscall → t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4)
    (hstep : S.SStep img.code os hw s e s') :
    ∃ t', s'.threads 0 = some t' ∧ (∀ j, j ≠ 0 → s'.threads j = none) ∧ t'.buf = [] ∧
      (t'.entry = t.entry ∨ e = .crash) ∧
      ((∃ i t'', e = .exec 0 t.rip ∧ img.code t.rip = some i ∧
          S.Exec hw s.starts s.mem t i t'' s.mem ∧ t' = t'' ∧ t.done = false ∧
          t.blocked = false) ∨
        (∃ r, e = .call 0 (t.reg .rax) t.args r [] ∧ img.code t.rip = some .syscall ∧
          t'.rip = t.rip + 1 ∧
          t'.done = decide (t.reg .rax = 4) ∧ t'.blocked = false ∧ t'.reg .rax = S.word r ∧
          (∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → t'.reg q = S.word (t.reg q)) ∧
          t'.flags = t.flags ∧ r < 2 ^ 64) ∨
        (e = .wait 0 ∧ img.code t.rip = some .syscall ∧ t.reg .rax = 0 ∧
          t'.blocked = true ∧ t'.rip = t.rip ∧ t'.reg = t.reg ∧
          t'.flags = t.flags ∧ t'.done = t.done) ∨
        (e = .crash ∧ t' = S.Thread.start (os.restartRegs (s.starts + 1))
          (os.restartFlags (s.starts + 1))) ∨
        (t' = t ∧ s'.threads = s.threads)) ∧ s'.stopping = [] := by
  have hreg : ∀ {a i}, img.code a = some i → RegInstr i := by
    intro a i hi
    rw [hcode] at hi
    cases h : tcode[a]? with
    | none =>
        simp only [h, Option.map_none] at hi
        cases hi
    | some x =>
        simp only [h, Option.map_some, Option.some.injEq] at hi
        apply hkind
        rw [← hi]
        exact List.mem_map.mpr ⟨x, List.mem_iff_getElem?.2 ⟨a, h⟩, rfl⟩
  have hk_of_thread : ∀ {k : Nat} {tt : S.Thread}, s.threads k = some tt → k = 0 ∧ tt = t := by
    intro k tt hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [ht0] at hk
      cases hk
      exact ⟨rfl, rfl⟩
    · rw [honly k hk0] at hk
      cases hk
  have hblocks0 : ∀ n args, os.blocks n args = true → n = 0 := by
    intro n args hb
    have hba := hos.blocksAgree n args
    rw [hb] at hba
    exact beq_iff_eq.mp hba.symm
  obtain ⟨icode, hicode⟩ := hcoderip
  cases hstep with
  | exec hk hdonex hblockedx hcodei _ hexec _ _ _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      have hregi := hreg hcodei
      obtain ⟨hentry', hbuf', -, -, hm'⟩ := exec_props hregi hexec
      subst hm'
      refine ⟨_, rfl, fun j hj => ?_, ?_, Or.inl hentry', Or.inl ⟨_, _, rfl, hcodei, hexec, rfl,
        hdonex, hblockedx⟩, hstop0⟩
      · simp only [hj, honly j hj, ↓reduceIte]
      · rw [hbuf', hbuf]
  | drain hk hbufk =>
      obtain ⟨-, htt⟩ := hk_of_thread hk
      subst htt
      rw [hbuf] at hbufk
      cases hbufk
  | call hk hdone hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans hstopn =>
      rename_i _ _ tth _
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      have hps := os_ps_nil hos _ _ _ _ _ _ _ hans
      subst hps
      obtain ⟨t', ht'0, hentry, hrip, hdone', hblocked, hbuf', hflags, hrax, hregq, honly'⟩ :=
        call_props hos hio honly ht0 (hsys hcodei)
          (S.SStep.call hk hdone hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans
            hstopn)
      have hstoppednone : s.stopped os 0 tth = none := by
        show (match os.stops (tth.reg .rax) tth.args with
          | some j => if j = 0 then none else (s.threads j).map fun u => (j, u)
          | none => none) = none
        cases hst : os.stops (tth.reg .rax) tth.args with
        | none => rfl
        | some j =>
            obtain ⟨h1, -⟩ := (hos.stops (tth.reg .rax) tth.args j).mp (by rw [hst])
            change decide (tth.reg .rax = 8) = true at h1
            simp only [decide_eq_true_eq] at h1
            have hn := hsys hcodei
            rcases hn with h | h | h <;> rw [h] at h1 <;> cases h1
      refine ⟨t', ht'0, honly', ?_, Or.inl hentry, Or.inr (Or.inl ⟨_, rfl, hcodei, hrip, hdone',
        hblocked, hrax, hregq, hflags, hrbound⟩), ?_⟩
      · rw [hbuf', hbuf]
        rfl
      · show (match s.stopped os 0 tth with
          | some (j, _) => j :: s.stopping | none => s.stopping) = []
        rw [hstoppednone, hstop0]
  | flush hk _ _ hcodef _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rw [hicode] at hcodef
      simp only [Option.some.injEq] at hcodef
      exact absurd hcodef ((regInstr_not_mem (hreg hicode)).1 _)
  | evict =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | crash _ =>
      refine ⟨S.Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)),
        rfl, fun j hj => ?_, rfl, Or.inr rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
      show (if j = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
        (os.restartFlags (s.starts + 1))) else none) = none
      rw [if_neg hj]
  | fault _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | glitch hgl _ _ _ _ _ =>
      rw [hcpu] at hgl
      cases hgl
  | spec _ _ _ _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | outside _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | outsideRead =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | sampled _ _ _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | trap hk _ _ hcodef _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rw [hicode] at hcodef
      simp only [Option.some.injEq] at hcodef
      exact absurd hcodef ((regInstr_not_mem (hreg hicode)).2.1 _)
  | flushDone _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | wait hk _ hcodei hblocks _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      refine ⟨_, rfl, fun j hj => ?_, ?_, Or.inl rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, hcodei, hblocks0 _ _ hblocks, rfl, rfl, rfl, rfl, rfl⟩)),
        hstop0⟩
      · simp only [hj, honly j hj, ↓reduceIte]
      · exact hbuf
  | splitTrap hk _ _ _ _ hcodef _ _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rw [hicode] at hcodef
      simp only [Option.some.injEq] at hcodef
      rcases hcodef with h | h
      · exact absurd h ((regInstr_not_mem (hreg hicode)).2.2.1 _ _)
      · exact absurd h ((regInstr_not_mem (hreg hicode)).2.2.2 _ _)
  | outsideOffer hk _ _ _ =>
      exact ⟨t, ht0, honly, hbuf, Or.inl rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hstop0⟩
  | udTrap hk _ _ hbad _ =>
      obtain ⟨hk0, htt⟩ := hk_of_thread hk
      subst hk0
      subst htt
      rcases hbad with hnone | ⟨i, hi, henc⟩
      · rw [hicode] at hnone
        cases hnone
      · rw [hicode] at hi
        simp only [Option.some.injEq] at hi
        subst hi
        rw [regInstr_encodable (hreg hicode)] at henc
        cases henc
  | stopNow _ _ hstopin _ =>
      rw [hstop0] at hstopin
      exact absurd hstopin List.not_mem_nil

end Gabbro.Core.Goal.M1
