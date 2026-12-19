module

public import Core.Trusted.Proofs.K3.S.SystemS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Portability of the image of `p0` on S (assignment A8): a run on hardware `hw` whose rows admit
  `p0` is replayed on any hardware `hw'` agreeing on hash, keyed hash, keys, crashes and faults:
  executions and the output call are steps on `hw'` as well (their conditions are buffer emptiness
  and the host's answer, both unchanged), crashes are steps since `crashes` agrees, and transient
  runs, samples, evictions and outside reads are dropped (they change neither the threads modulo
  `rcx`/`r11`, memory nor the start counter, and they contribute neither behaviour nor
  environment steps). Two states agree modulo `rcx`/`r11` when their threads agree in every field
  except possibly those two registers, which the host's return-address and flags words set
  differently on different hardware and which no template instruction reads before overwriting.
-/

/-- Two threads agree modulo `rcx` and `r11`. -/
def threadEqMod (t t' : S.Thread) : Prop :=
  t.rip = t'.rip ∧ t.entry = t'.entry ∧ t.buf = t'.buf ∧ t.done = t'.done ∧
  t.blocked = t'.blocked ∧ t.flags = t'.flags ∧
  ∀ q, q ≠ .rcx → q ≠ .r11 → t.reg q = t'.reg q

/-- Two states agree modulo `rcx` and `r11`: threads agree modulo those registers, and memory,
    the start counter and the mapped ranges agree. -/
def stateEqMod (s s' : S.SState) : Prop :=
  (∀ j (t t' : S.Thread), s.threads j = some t → s'.threads j = some t' → threadEqMod t t') ∧
  (∀ j, (s.threads j).isSome = (s'.threads j).isSome) ∧
  s.mem = s'.mem ∧ s.starts = s'.starts ∧ s.mapped = s'.mapped ∧ s.hist = s'.hist ∧
  s.stopping = s'.stopping

/-- Behaviour of a cons trace, head term first. -/
theorem behaviour_cons {img : S.SImage} {s : S.SState} {e : S.SEv} {tr : S.STrace} {c : Nat} :
    S.behaviour img ((s, e) :: tr) c =
    (match S.STrace.thread ((s, e) :: tr) 0 with
     | some k => if S.STrace.ctx ((s, e) :: tr) img 0 k = some c then
         S.stepRecord img ((s, e) :: tr) 0 else none
     | none => none).toList ++ S.behaviour img tr c := by
  show (List.range (((s, e) :: tr).length)).filterMap _ = _
  rw [List.length_cons, List.range_succ_eq_map]
  have hmap : (List.range tr.length).filterMap
        ((fun j => match S.STrace.thread ((s, e) :: tr) j with
          | some k => if S.STrace.ctx ((s, e) :: tr) img j k = some c then
              S.stepRecord img ((s, e) :: tr) j else none
          | none => none) ∘ Nat.succ) =
      S.behaviour img tr c := by
    show (List.range tr.length).filterMap _ = (List.range tr.length).filterMap _
    congr 1 <;> funext i <;>
      simp only [Function.comp_apply, STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord,
        List.getElem?_cons_succ]
  have hcons : ∀ (f : Nat → Option (Option S.SOpV × Nat × List Nat × Nat × List Nat)) (a : Nat)
      (l : List Nat), (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
    intro f a l
    rw [List.filterMap_cons]
    cases f a with
    | none => rfl
    | some b => rfl
  rw [hcons, List.filterMap_map]
  congr 1

/-- Transfer of one register-move step across hardware: the same move is a step on `hw'`, the
    successor states agree modulo `rcx`/`r11`, and the behaviour record of the step agrees. -/
theorem transfer_exec_mov {os : S.Os} {hw hw' : S.SHw} {s s' : S.SState} {t u : S.Thread}
    {d : S.GReg} {imm : Nat} {t' : S.Thread} {m' : S.Bytes}
    (heq : stateEqMod s s') (ht : s.threads 0 = some t) (htu : s'.threads 0 = some u)
    (hteq : threadEqMod t u)
    (hcode : (M0.simage p0).code t.rip = some (.movRI d imm))
    (hdone : t.done = false) (hblocked : t.blocked = false) (hbuf : t.buf = [])
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst)
    (hexec : S.Exec hw s.starts s.mem t (.movRI d imm) t' m') :
    ∃ s'_next, S.SStep (M0.simage p0).code os hw' s' (.exec 0 u.rip) s'_next ∧
      stateEqMod ⟨fun j => if j = 0 then some (t.set d imm).next else s.threads j, s.mem,
        s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ s'_next ∧
      ∀ (rest tr' : S.STrace) (c : Nat),
        (match S.STrace.thread ((s', .exec 0 u.rip) :: tr') 0 with
         | some k => if S.STrace.ctx ((s', .exec 0 u.rip) :: tr') (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s', .exec 0 u.rip) :: tr') 0 else none
         | none => none) =
        (match S.STrace.thread ((s, .exec 0 t.rip) :: rest) 0 with
         | some k => if S.STrace.ctx ((s, .exec 0 t.rip) :: rest) (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s, .exec 0 t.rip) :: rest) 0 else none
         | none => none) := by
  cases hexec
  have hcode' : (M0.simage p0).code u.rip = some (.movRI d imm) := by
    rw [← hteq.1]
    exact hcode
  have hstep' : S.SStep (M0.simage p0).code os hw' s' (.exec 0 u.rip)
      ⟨fun j => if j = 0 then some (u.set d imm).next else s'.threads j, s'.mem, s'.durable,
        s'.stale, s'.starts, s'.quot, s'.flushing, s'.mapped, s'.offer, s'.hist, s'.stopping⟩ := by
    refine S.SStep.exec htu ?_ ?_ hcode' (p0_simage_encodable u.rip _ hcode')
      (S.Exec.movRI d imm) ?_ (fun h => by cases h)
      (fun o r h => by rcases h with h | h <;> cases h) ?_
    · rw [← hteq.2.2.2.1]
      exact hdone
    · rw [← hteq.2.2.2.2.1]
      exact hblocked
    · intro n _
      show u.buf.length ≤ n + 1
      rw [← hteq.2.2.1, hbuf]
      exact Nat.zero_le _
    · rw [← heq.2.2.2.2.2.2]
      exact hstopn
  refine ⟨_, hstep', ?_, ?_⟩
  · refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2.1, heq.2.2.2.2.2.2⟩
    · intro j u1 u2 hu1 hu2
      by_cases hj : j = 0
      · subst hj
        simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
        subst hu1
        subst hu2
        refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
          hteq.2.2.2.2.2.1, ?_⟩
        · show t.rip + 1 = u.rip + 1
          rw [hteq.1]
        · intro q hq1 hq2
          by_cases hqd : q = d
          · subst hqd
            simp only [Thread.next, Thread.set, eq_self_iff_true, ↓reduceIte]
          · simp only [Thread.next, Thread.set, hqd, ↓reduceIte]
            exact hteq.2.2.2.2.2.2 q hq1 hq2
      · simp only [hj, ↓reduceIte] at hu1 hu2
        exact heq.1 j u1 u2 hu1 hu2
    · intro j
      by_cases hj : j = 0
      · subst hj
        simp only [eq_self_iff_true, ↓reduceIte, Option.isSome_some]
      · simp only [hj, ↓reduceIte]
        exact heq.2.1 j
  · intro rest tr' c
    simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, htu, ht,
      hcode, hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
      List.getElem?_cons_zero, Option.bind_some]

/-- Transfer of the jump-back step across hardware. -/
theorem transfer_exec_jmp {os : S.Os} {hw hw' : S.SHw} {s s' : S.SState} {t u : S.Thread}
    {t' : S.Thread} {m' : S.Bytes}
    (heq : stateEqMod s s') (ht : s.threads 0 = some t) (htu : s'.threads 0 = some u)
    (hteq : threadEqMod t u)
    (hcode : (M0.simage p0).code t.rip = some (.jmp 0))
    (hdone : t.done = false) (hblocked : t.blocked = false) (hbuf : t.buf = [])
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst)
    (hexec : S.Exec hw s.starts s.mem t (.jmp 0) t' m') :
    ∃ s'_next, S.SStep (M0.simage p0).code os hw' s' (.exec 0 u.rip) s'_next ∧
      stateEqMod ⟨fun j => if j = 0 then some ({ t with rip := 0 } : S.Thread) else s.threads j,
        s.mem, s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ s'_next ∧
      ∀ (rest tr' : S.STrace) (c : Nat),
        (match S.STrace.thread ((s', .exec 0 u.rip) :: tr') 0 with
         | some k => if S.STrace.ctx ((s', .exec 0 u.rip) :: tr') (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s', .exec 0 u.rip) :: tr') 0 else none
         | none => none) =
        (match S.STrace.thread ((s, .exec 0 t.rip) :: rest) 0 with
         | some k => if S.STrace.ctx ((s, .exec 0 t.rip) :: rest) (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s, .exec 0 t.rip) :: rest) 0 else none
         | none => none) := by
  cases hexec
  have hcode' : (M0.simage p0).code u.rip = some (.jmp 0) := by
    rw [← hteq.1]
    exact hcode
  have hstep' : S.SStep (M0.simage p0).code os hw' s' (.exec 0 u.rip)
      ⟨fun j => if j = 0 then some ({ u with rip := 0 } : S.Thread) else s'.threads j, s'.mem,
        s'.durable, s'.stale, s'.starts, s'.quot, s'.flushing, s'.mapped, s'.offer, s'.hist, s'.stopping⟩ := by
    refine S.SStep.exec htu ?_ ?_ hcode' (p0_simage_encodable u.rip _ hcode') (S.Exec.jmp 0) ?_
      (fun h => by cases h) (fun o r h => by rcases h with h | h <;> cases h) ?_
    · rw [← hteq.2.2.2.1]
      exact hdone
    · rw [← hteq.2.2.2.2.1]
      exact hblocked
    · intro n _
      show u.buf.length ≤ n + 1
      rw [← hteq.2.2.1, hbuf]
      exact Nat.zero_le _
    · rw [← heq.2.2.2.2.2.2]
      exact hstopn
  refine ⟨_, hstep', ?_, ?_⟩
  · refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2.1, heq.2.2.2.2.2.2⟩
    · intro j u1 u2 hu1 hu2
      by_cases hj : j = 0
      · subst hj
        simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
        subst hu1
        subst hu2
        exact ⟨rfl, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
          hteq.2.2.2.2.2.1, hteq.2.2.2.2.2.2⟩
      · simp only [hj, ↓reduceIte] at hu1 hu2
        exact heq.1 j u1 u2 hu1 hu2
    · intro j
      by_cases hj : j = 0
      · subst hj
        simp only [eq_self_iff_true, ↓reduceIte, Option.isSome_some]
      · simp only [hj, ↓reduceIte]
        exact heq.2.1 j
  · intro rest tr' c
    simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, htu, ht,
      hcode, hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
      List.getElem?_cons_zero, Option.bind_some]

/-- An environment step that is no outside write, crash, fault or glitch contributes no
    environment step. -/
theorem envSeq_cons_none {s : S.SState} {e : S.SEv} {tr : S.STrace}
    (h1 : e ≠ .crash) (h2 : ∀ a v, e ≠ .fault a v) (h3 : ∀ k r v, e ≠ .glitch k r v)
    (h4 : ∀ party a v, e ≠ .outside party a v) :
    S.envSeq ((s, e) :: tr) = S.envSeq tr := by
  cases e with
  | exec k rip => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | drain k p => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | call k n args r ps =>
      simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | flush k a => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | evict w => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | crash => exact (h1 rfl).elim
  | fault a v => exact (h2 a v rfl).elim
  | glitch k r v => exact (h3 k r v rfl).elim
  | spec k sc obs =>
      simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | outside party a v => exact (h4 party a v rfl).elim
  | outsideRead party a =>
      simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | sampled src v =>
      simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | trap k => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | flushDone k a =>
      simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | wait k => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | offer k n => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
  | stopNow j k => simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]

/-- Transfer of the output call across hardware. -/
theorem transfer_call {os : S.Os} {hw hw' : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    {s s' : S.SState} {t u : S.Thread} {r : Nat}
    (heq : stateEqMod s s') (ht : s.threads 0 = some t) (htu : s'.threads 0 = some u)
    (hteq : threadEqMod t u)
    (hdone : t.done = false) (hbuf : t.buf = [])
    (hcode : (M0.simage p0).code t.rip = some .syscall)
    (hrax1 : t.reg .rax = 1) (hg4 : t.args.getD 4 0 = 0)
    (hstops : os.stops (t.reg .rax) t.args ≠ some 0)
    (hspawncond : (os.spawn (t.reg .rax) t.args).isSome → t.buf = [] ∧
      ∀ j, (s.threads j).isNone = true → (∀ j' < j, (s.threads j').isSome = true) →
        r = j ∧ j < 2 ^ 64 - 1)
    (hrword : r < 2 ^ 64)
    (hans : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r [])
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    ∃ s'_next, S.SStep (M0.simage p0).code os hw' s' (.call 0 (u.reg .rax) u.args r []) s'_next ∧
      stateEqMod (S.callState os hw s 0 t r []) s'_next ∧
      ∀ (rest tr' : S.STrace) (c : Nat),
        (match S.STrace.thread ((s', .call 0 (u.reg .rax) u.args r []) :: tr') 0 with
         | some k => if S.STrace.ctx ((s', .call 0 (u.reg .rax) u.args r []) :: tr')
             (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s', .call 0 (u.reg .rax) u.args r []) :: tr') 0
             else none
         | none => none) =
        (match S.STrace.thread ((s, .call 0 (t.reg .rax) t.args r []) :: rest) 0 with
         | some k => if S.STrace.ctx ((s, .call 0 (t.reg .rax) t.args r []) :: rest)
             (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s, .call 0 (t.reg .rax) t.args r []) :: rest) 0
             else none
         | none => none) := by
  have hkeeps : ∀ q, (M0.scontract p0).io.keeps q = true := by
    intro q
    rw [p0_scontract.1]
    rfl
  have hargs : u.args = t.args := by
    simp only [Thread.args]
    rw [← hteq.2.2.2.2.2.2 .rdi (by decide) (by decide),
      ← hteq.2.2.2.2.2.2 .rsi (by decide) (by decide),
      ← hteq.2.2.2.2.2.2 .rdx (by decide) (by decide),
      ← hteq.2.2.2.2.2.2 .r10 (by decide) (by decide),
      ← hteq.2.2.2.2.2.2 .r8 (by decide) (by decide),
      ← hteq.2.2.2.2.2.2 .r9 (by decide) (by decide)]
  have hraax : u.reg .rax = t.reg .rax :=
    (hteq.2.2.2.2.2.2 .rax (by decide) (by decide)).symm
  have hview : u.view s'.mem = t.view s.mem := by
    simp only [Thread.view, ← hteq.2.2.1, ← heq.2.2.1]
  have hstops_none : os.stops 1 t.args = none := by
    cases hst : os.stops 1 t.args with
    | none => rfl
    | some kk => exact absurd hst ((p0_os_call1 hos).2.1 t.args kk)
  have hstop : s.stopped os 0 t = none := by
    show (match os.stops (t.reg .rax) t.args with
      | some j => if j = 0 then none else if decide (j ∈ List.map Prod.fst s.stopping) then none else (s.threads j).bind fun u => if u.done then none else some (j, u)
      | none => none) = none
    rw [hrax1, hstops_none]
  have hstop' : s'.stopped os 0 u = none := by
    show (match os.stops (u.reg .rax) u.args with
      | some j => if j = 0 then none else if decide (j ∈ List.map Prod.fst s'.stopping) then none else (s'.threads j).bind fun u => if u.done then none else some (j, u)
      | none => none) = none
    rw [hraax, hargs, hrax1, hstops_none]
  have hspawn_none : os.spawn 1 t.args = none := (p0_os_call1 hos).1 t.args
  have hspawn_eq : os.spawn (t.reg .rax) t.args = none := by
    rw [hrax1]
    exact hspawn_none
  have hspawn_eq' : os.spawn (u.reg .rax) u.args = none := by
    rw [hraax, hargs]
    exact hspawn_eq
  have hmaps_none : os.maps 1 t.args r = none := by
    rw [hos.mapsAgree, p0_scontract.1, ← p0_simage.2.2.1]
    exact p0_io_one.2.2.2.2.2.2.1 t.args r
  have hrng : os.maps (t.reg .rax) t.args r = none := by
    rw [hrax1]
    exact hmaps_none
  have hrng' : os.maps (u.reg .rax) u.args r = none := by
    rw [hraax, hargs]
    exact hrng
  have hstep' : S.SStep (M0.simage p0).code os hw' s' (.call 0 (u.reg .rax) u.args r [])
      (S.callState os hw' s' 0 u r []) := by
    refine S.SStep.call htu ?_ ?_ ?_ ?_ ?_ ?_ hrword ?_ ?_ ?_
    · rw [← hteq.2.2.2.1]
      exact hdone
    · rw [← hteq.1]
      exact hcode
    · rw [hraax, hargs]
      exact hstops
    · intro hsp
      rw [hraax, hargs] at hsp
      obtain ⟨hbuf_eq, hspawn_at⟩ := hspawncond hsp
      refine ⟨?_, ?_⟩
      · rw [← hteq.2.2.1]
        exact hbuf_eq
      · intro j hj1 hj2
        apply hspawn_at j
        · cases hsj : s.threads j with
          | none => rfl
          | some tt =>
              have hsome : (s'.threads j).isSome = true := by
                rw [← heq.2.1 j, hsj]
                rfl
              obtain ⟨tt', htt'⟩ := Option.isSome_iff_exists.1 hsome
              rw [htt'] at hj1
              cases hj1
        · intro j' hj'lt
          rw [heq.2.1 j']
          exact hj2 j' hj'lt
    · intro n _
      show (u.buf ++ []).length ≤ n + 1
      rw [← hteq.2.2.1, hbuf]
      exact Nat.zero_le _
    · intro hb
      rw [hraax, hargs, hrax1] at hb
      have hblocks1 : os.blocks 1 t.args = false := (p0_os_call1 hos).2.2.2.1 t.args
      rw [hblocks1] at hb
      cases hb
    · intro p hp
      exact (List.not_mem_nil hp).elim
    · rw [hraax, hargs, hview, ← heq.2.2.2.2.1, ← heq.2.2.2.2.2.1]
      exact hans
    · rw [← heq.2.2.2.2.2.2]
      exact hstopn
  refine ⟨_, hstep', ?_, ?_⟩
  · have hf1 : os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags :=
      hos.keepsFlags _ _ _ _ (by rw [p0_scontract.1]; rfl)
    have hf2 : os.callFlags (u.reg .rax) u.args u.reg u.flags = u.flags :=
      hos.keepsFlags _ _ _ _ (by rw [p0_scontract.1]; rfl)
    refine ⟨?_, ?_, ?_, heq.2.2.2.1, ?_, ?_, ?_⟩
    · intro j u1 u2 hu1 hu2
      by_cases hj : j = 0
      · subst hj
        simp only [S.callState, hstop, hstop', eq_self_iff_true, ↓reduceIte,
          Option.some.injEq] at hu1 hu2
        subst hu1
        subst hu2
        refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
        · show t.rip + 1 = u.rip + 1
          rw [hteq.1]
        · show t.entry = u.entry
          exact hteq.2.1
        · simp only [hrng, hrng']
          rw [hteq.2.2.1]
        · show os.exits (t.reg .rax) = os.exits (u.reg .rax)
          rw [hraax]
        · show os.callFlags (t.reg .rax) t.args t.reg t.flags =
            os.callFlags (u.reg .rax) u.args u.reg u.flags
          rw [hf1, hf2]
          exact hteq.2.2.2.2.2.1
        · intro q hq1 hq2
          by_cases hqrax : q = GReg.rax
          · subst hqrax
            simp only [Thread.next, Thread.set,
              show ¬ (GReg.rax = GReg.r11) by decide,
              show ¬ (GReg.rax = GReg.rcx) by decide, eq_self_iff_true, ↓reduceIte]
          · simp only [Thread.next, Thread.set, hqrax, hq1, hq2, ↓reduceIte]
            rw [hos.keepsRegs (t.reg .rax) t.args t.reg t.flags q (hkeeps q),
              hos.keepsRegs (u.reg .rax) u.args u.reg u.flags q (hkeeps q)]
            exact congrArg word (hteq.2.2.2.2.2.2 q hq1 hq2)
      · simp only [S.callState, hstop, hstop', hspawn_eq, hspawn_eq', hj, ↓reduceIte,
          ↓reduceCtorEq, Option.map_none] at hu1 hu2
        exact heq.1 j u1 u2 hu1 hu2
    · intro j
      by_cases hj : j = 0
      · subst hj
        simp only [S.callState, eq_self_iff_true, ↓reduceIte, Option.isSome_some]
      · simp only [S.callState, hstop, hstop', hspawn_eq, hspawn_eq', hj, ↓reduceIte,
          ↓reduceCtorEq, Option.map_none]
        exact heq.2.1 j
    · simp only [S.callState, hstop, hstop', hrng, hrng']
      exact heq.2.2.1
    · simp only [S.callState, hrng, hrng']
      exact heq.2.2.2.2.1
    · simp only [S.callState, hraax, hargs, heq.2.2.2.2.2.1]
    · simp only [S.callState, hstop, hstop']
      exact heq.2.2.2.2.2.2
  · intro rest tr' c
    have hreads1 : (M0.simage p0).io.reads 1 t.args = some (t.args.getD 3 0, 0) := by
      rw [p0_io_one.2.2.2.2.2.2.2.1 t.args, hg4]
    have hspawns1 : (M0.simage p0).io.spawns 1 = false := by
      rw [p0_simage.2.2.1]
      rfl
    simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, htu, ht,
      hraax, hargs, hrax1, hreads1, hspawns1, Bool.false_eq_true, ↓reduceIte, sentBytes,
      p0_simage_ann_none, hteq.2.1, option_bind_none_const, Option.map_none,
      List.getElem?_cons_zero, Option.bind_some, List.range_zero, List.map_nil]

/-- Transfer of a crash across hardware agreeing on crashes. -/
theorem transfer_crash {os : S.Os} {hw hw' : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hcrashes : hw'.crashes = hw.crashes) {s s' : S.SState}
    (heq : stateEqMod s s') (hcr : hw.crashes = true) :
    ∃ s'_next, S.SStep (M0.simage p0).code os hw' s' .crash s'_next ∧
      stateEqMod ⟨fun j => if j = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
          (os.restartFlags (s.starts + 1))) else none,
        fun x => if os.persistent x then s.durable x else 0, s.durable,
        s.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s.starts + 1, s.quot, [], [], [], s.hist, []⟩
        s'_next ∧
      ∀ (rest tr' : S.STrace) (c : Nat),
        (match S.STrace.thread ((s', .crash) :: tr') 0 with
         | some k => if S.STrace.ctx ((s', .crash) :: tr') (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s', .crash) :: tr') 0 else none
         | none => none) =
        (match S.STrace.thread ((s, .crash) :: rest) 0 with
         | some k => if S.STrace.ctx ((s, .crash) :: rest) (M0.simage p0) 0 k = some c then
             S.stepRecord (M0.simage p0) ((s, .crash) :: rest) 0 else none
         | none => none) := by
  have hcr' : hw'.crashes = true := by
    rw [hcrashes]
    exact hcr
  have hpers : ∀ x, os.persistent x = false := fun x => by
    rw [hos.persists x]
    exact p0_scontract.2.2.2 x
  have hstep' : S.SStep (M0.simage p0).code os hw' s' .crash
      ⟨fun j => if j = 0 then some (S.Thread.start (os.restartRegs (s'.starts + 1))
          (os.restartFlags (s'.starts + 1))) else none,
        fun x => if os.persistent x then s'.durable x else 0, s'.durable,
        s'.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s'.starts + 1, s'.quot, [], [], [], s'.hist, []⟩ :=
    S.SStep.crash hcr'
  refine ⟨_, hstep', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
    · intro j u1 u2 hu1 hu2
      by_cases hj : j = 0
      · subst hj
        simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
        subst hu1
        subst hu2
        rw [heq.2.2.2.1]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q _ _ => rfl⟩
      · simp only [hj, ↓reduceIte] at hu1
        cases hu1
    · intro j
      by_cases hj : j = 0
      · subst hj
        simp only [eq_self_iff_true, ↓reduceIte, Option.isSome_some]
      · simp only [hj, ↓reduceIte]
    · funext x
      simp only [hpers x, Bool.false_eq_true, ↓reduceIte]
    · rw [heq.2.2.2.1]
    · exact heq.2.2.2.2.2.1
  · intro rest tr' c
    simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some]

end Gabbro.Core.Goal
