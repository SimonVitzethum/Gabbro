module

public import Core.Trusted.Proofs.K3.SystemS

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
  s.mem = s'.mem ∧ s.starts = s'.starts ∧ s.mapped = s'.mapped

/-- Behaviour of a cons trace, head term first. -/
theorem behaviour_cons {img : S.SImage} {s : S.SState} {e : S.SEv} {tr : S.STrace} {c : Nat} :
    S.behaviour img ((s, e) :: tr) c =
    (match S.STrace.thread ((s, e) :: tr) 0 with
     | some k => if S.STrace.ctx ((s, e) :: tr) img 0 k = some c then
         S.stepRecord img ((s, e) :: tr) 0 else none
     | none => none).toList ++ S.behaviour img tr c := by
  show (List.range (((s, e) :: tr).length)).filterMap _ = _
  rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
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
  show (match ((fun i => match S.STrace.thread ((s, e) :: tr) i with
      | some k => if S.STrace.ctx ((s, e) :: tr) img i k = some c then
          S.stepRecord img ((s, e) :: tr) i else none
      | none => none) 0) with
    | none => (List.range tr.length).filterMap
        ((fun j => match S.STrace.thread ((s, e) :: tr) j with
          | some k => if S.STrace.ctx ((s, e) :: tr) img j k = some c then
              S.stepRecord img ((s, e) :: tr) j else none
          | none => none) ∘ Nat.succ)
    | some b => b :: (List.range tr.length).filterMap
        ((fun j => match S.STrace.thread ((s, e) :: tr) j with
          | some k => if S.STrace.ctx ((s, e) :: tr) img j k = some c then
              S.stepRecord img ((s, e) :: tr) j else none
          | none => none) ∘ Nat.succ)) =
    ((fun i => match S.STrace.thread ((s, e) :: tr) i with
      | some k => if S.STrace.ctx ((s, e) :: tr) img i k = some c then
          S.stepRecord img ((s, e) :: tr) i else none
      | none => none) 0).toList ++ S.behaviour img tr c
  cases h0 : (fun i => match S.STrace.thread ((s, e) :: tr) i with
    | some k => if S.STrace.ctx ((s, e) :: tr) img i k = some c then
        S.stepRecord img ((s, e) :: tr) i else none
    | none => none) 0 with
  | none => simp only [hmap, Option.toList_none, List.nil_append]
  | some b => simp only [hmap, Option.toList_some]

/-- Transfer of a run of the image of `p0` across hardware agreeing on crashes: executions, the
    output call and crashes are kept, transient runs, samples, evictions and outside reads are
    dropped, and behaviour and environment steps are unchanged. -/
theorem portable_transfer {os : S.Os} {hw hw' : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) (hcrashes : hw'.crashes = hw.crashes) :
    ∀ {s0 : S.SState} {tr : S.STrace} {s1 : S.SState},
      S.SRun (M0.simage p0) os hw s0 tr s1 → p0Inv s0 →
      (∀ p ∈ tr, (∀ party a v, p.2 ≠ S.SEv.outside party a v) ∧
        ∀ party a, p.2 ≠ S.SEv.outsideRead party a) →
      ∀ {s0' : S.SState}, stateEqMod s0 s0' →
      ∃ tr' s1', S.SRun (M0.simage p0) os hw' s0' tr' s1' ∧ stateEqMod s1 s1' ∧
        (∀ e ∈ tr', (∃ k rip, e.2 = .exec k rip) ∨
          (∃ k n args r ps, e.2 = .call k n args r ps) ∨ e.2 = .crash) ∧
        (∀ c, S.behaviour (M0.simage p0) tr' c = S.behaviour (M0.simage p0) tr c) ∧
        S.envSeq tr' = S.envSeq tr := by
  intro s0 tr s1 hrun
  induction hrun with
  | nil s =>
      intro hinv _ s0' heq
      exact ⟨[], s0', S.SRun.nil s0', heq, fun e he => (List.not_mem_nil he).elim, fun c => rfl, rfl⟩
  | cons hstep hrun ih =>
      rename_i s s_mid s1 e rest
      intro hinv hout s0' heq
      obtain ⟨hinv_mid, hclass⟩ := s_step_class hos hhw hinv hstep
      have hout_head := hout (s, e) (List.mem_cons_self)
      have hout_tail : ∀ p ∈ rest, (∀ party a v, p.2 ≠ S.SEv.outside party a v) ∧
          ∀ party a, p.2 ≠ S.SEv.outsideRead party a :=
        fun p hp => hout p (List.mem_cons_of_mem _ hp)
      have hk_of_thread : ∀ {k : Nat} {t : S.Thread}, s.threads k = some t → k = 0 := by
        intro k t hk
        by_cases hk0 : k = 0
        · exact hk0
        · rw [hinv.1 k hk0] at hk
          cases hk
      cases hstep with
      | exec hk hdone hblocked hcode henc hexec hbuflim hflcond hsplitcond =>
          rename_i k t t' i m'
          have hk0 : k = 0 := hk_of_thread hk
          subst hk0
          obtain ⟨t0', ht0', hteq⟩ : ∃ t0', s0'.threads 0 = some t0' ∧ threadEqMod t t0' := by
            have hsome : (s0'.threads 0).isSome = true := by
              rw [← heq.2.1 0, hk]
              rfl
            obtain ⟨t0', ht0'⟩ := Option.isSome_iff_exists.1 hsome
            exact ⟨t0', ht0', heq.1 0 t t0' hk ht0'⟩
          obtain ⟨-, -, -, hbuf0, -, -, -, -, -, -, -⟩ := hinv.2.1 t hk
          obtain (⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ |
            ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩) := p0_simage_code_cases t.rip i hcode
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.movRI .rdx 0) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some (t0'.set .rdx 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.movRI .rdx 0) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some (t.set .rdx 0).next else s.threads j, s.mem,
                  s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some (t0'.set .rdx 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
              · intro j u1 u2 hu1 hu2
                by_cases hj : j = 0
                · subst hj
                  simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
                  subst hu1
                  subst hu2
                  refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
                    hteq.2.2.2.2.2.1, ?_⟩
                  · show t.rip + 1 = t0'.rip + 1
                    rw [hteq.1]
                  · intro q hq1 hq2
                    by_cases hqd : q = GReg.rdx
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.movRI .rdi 0) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some (t0'.set .rdi 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.movRI .rdi 0) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some (t.set .rdi 0).next else s.threads j, s.mem,
                  s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some (t0'.set .rdi 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
              · intro j u1 u2 hu1 hu2
                by_cases hj : j = 0
                · subst hj
                  simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
                  subst hu1
                  subst hu2
                  refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
                    hteq.2.2.2.2.2.1, ?_⟩
                  · show t.rip + 1 = t0'.rip + 1
                    rw [hteq.1]
                  · intro q hq1 hq2
                    by_cases hqd : q = GReg.rdi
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.movRI .rsi 0) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some (t0'.set .rsi 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.movRI .rsi 0) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some (t.set .rsi 0).next else s.threads j, s.mem,
                  s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some (t0'.set .rsi 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
              · intro j u1 u2 hu1 hu2
                by_cases hj : j = 0
                · subst hj
                  simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
                  subst hu1
                  subst hu2
                  refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
                    hteq.2.2.2.2.2.1, ?_⟩
                  · show t.rip + 1 = t0'.rip + 1
                    rw [hteq.1]
                  · intro q hq1 hq2
                    by_cases hqd : q = GReg.rsi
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.movRI .rcx 0) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some (t0'.set .rcx 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.movRI .rcx 0) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some (t.set .rcx 0).next else s.threads j, s.mem,
                  s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some (t0'.set .rcx 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
              · intro j u1 u2 hu1 hu2
                by_cases hj : j = 0
                · subst hj
                  simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
                  subst hu1
                  subst hu2
                  refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
                    hteq.2.2.2.2.2.1, ?_⟩
                  · show t.rip + 1 = t0'.rip + 1
                    rw [hteq.1]
                  · intro q hq1 hq2
                    by_cases hqd : q = GReg.rcx
                    · subst hqd
                      exact absurd rfl hq1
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.movRI .r8 0) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some (t0'.set .r8 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.movRI .r8 0) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some (t.set .r8 0).next else s.threads j, s.mem,
                  s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some (t0'.set .r8 0).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
              · intro j u1 u2 hu1 hu2
                by_cases hj : j = 0
                · subst hj
                  simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
                  subst hu1
                  subst hu2
                  refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
                    hteq.2.2.2.2.2.1, ?_⟩
                  · show t.rip + 1 = t0'.rip + 1
                    rw [hteq.1]
                  · intro q hq1 hq2
                    by_cases hqd : q = GReg.r8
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.movRI .rax 1) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some (t0'.set .rax 1).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.movRI .rax 1) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some (t.set .rax 1).next else s.threads j, s.mem,
                  s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some (t0'.set .rax 1).next else s0'.threads j, s0'.mem,
                  s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
              · intro j u1 u2 hu1 hu2
                by_cases hj : j = 0
                · subst hj
                  simp only [eq_self_iff_true, ↓reduceIte, Option.some.injEq] at hu1 hu2
                  subst hu1
                  subst hu2
                  refine ⟨?_, hteq.2.1, hteq.2.2.1, hteq.2.2.2.1, hteq.2.2.2.2.1,
                    hteq.2.2.2.2.2.1, ?_⟩
                  · show t.rip + 1 = t0'.rip + 1
                    rw [hteq.1]
                  · intro q hq1 hq2
                    by_cases hqd : q = GReg.rax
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
          · cases hexec
          · cases hexec
            have hcode' : (M0.simage p0).code t0'.rip = some (.jmp 0) := by
              rw [← hteq.1]
              exact hcode
            have hstep' : S.SStep (M0.simage p0).code os hw' s0' (.exec 0 t0'.rip)
                ⟨fun j => if j = 0 then some ({ t0' with rip := 0 } : S.Thread) else s0'.threads j,
                  s0'.mem, s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing,
                  s0'.mapped, s0'.offer⟩ := by
              refine S.SStep.exec ht0' ?_ ?_ hcode' (p0_simage_encodable t0'.rip _ hcode')
                (S.Exec.jmp 0) ?_ (fun h => by cases h)
                (fun o r h => by rcases h with h | h <;> cases h)
              · rw [← hteq.2.2.2.1]
                exact hdone
              · rw [← hteq.2.2.2.2.1]
                exact hblocked
              · intro n _
                show t0'.buf.length ≤ n + 1
                rw [← hteq.2.2.1, hbuf0]
                exact Nat.zero_le _
            have heq_next : stateEqMod
                ⟨fun j => if j = 0 then some ({ t with rip := 0 } : S.Thread) else s.threads j,
                  s.mem, s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer⟩
                ⟨fun j => if j = 0 then some ({ t0' with rip := 0 } : S.Thread) else s0'.threads j,
                  s0'.mem, s0'.durable, s0'.stale, s0'.starts, s0'.quot, s0'.flushing, s0'.mapped,
                  s0'.offer⟩ := by
              refine ⟨?_, ?_, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩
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
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 t0'.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_,
              ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, t0'.rip, rfl⟩
              · exact hform e he
            · intro c
              have hc1 := behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 t0'.rip)
                (tr := tr') (c := c)
              have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
                (e := .exec 0 t.rip) (tr := rest) (c := c)
              rw [hc1, hc2, hbeh c]
              congr 1
              simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hcode,
                hcode', p0_simage_ann_none, hteq.2.1, Option.bind_none, Option.map_none,
                List.getElem?_cons_zero, Option.bind_some]
            · have h1 : S.envSeq ((s0', .exec 0 t0'.rip) :: tr') = S.envSeq tr' := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              have h2 : S.envSeq ((s, .exec 0 t.rip) :: rest) = S.envSeq rest := by
                simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
              rw [h1, h2, henv]
      | drain hk _ =>
          simp only [sClassP0] at hclass
      | call hk hdone hcode hstops hspawncond hbuflim hblockscond hrword hbytes hans =>
          rename_i k r t ps
          have hk0 : k = 0 := hk_of_thread hk
          subst hk0
          obtain ⟨-, hrax1, rfl, -, -, -, hg4⟩ := hclass
          obtain ⟨t0', ht0', hteq⟩ : ∃ t0', s0'.threads 0 = some t0' ∧ threadEqMod t t0' := by
            have hsome : (s0'.threads 0).isSome = true := by
              rw [← heq.2.1 0, hk]
              rfl
            obtain ⟨t0', ht0'⟩ := Option.isSome_iff_exists.1 hsome
            exact ⟨t0', ht0', heq.1 0 t t0' hk ht0'⟩
          obtain ⟨-, -, -, hbuf0, -, -, -, -, -, -, -⟩ := hinv.2.1 t hk
          have hkeeps : ∀ q, (M0.scontract p0).io.keeps q = true := by
            intro q
            rw [p0_scontract.1]
            rfl
          have hargs : t0'.args = t.args := by
            simp only [Thread.args]
            rw [← hteq.2.2.2.2.2.2 .rdi (by decide) (by decide),
              ← hteq.2.2.2.2.2.2 .rsi (by decide) (by decide),
              ← hteq.2.2.2.2.2.2 .rdx (by decide) (by decide),
              ← hteq.2.2.2.2.2.2 .r10 (by decide) (by decide),
              ← hteq.2.2.2.2.2.2 .r8 (by decide) (by decide),
              ← hteq.2.2.2.2.2.2 .r9 (by decide) (by decide)]
          have hraax : t0'.reg .rax = t.reg .rax :=
            (hteq.2.2.2.2.2.2 .rax (by decide) (by decide)).symm
          have hview : t0'.view s0'.mem = t.view s.mem := by
            simp only [Thread.view, ← hteq.2.2.1, ← heq.2.2.1]
          have hstops_none : os.stops 1 t.args = none := by
            cases hst : os.stops 1 t.args with
            | none => rfl
            | some kk => exact absurd hst ((p0_os_call1 hos).2.1 t.args kk)
          have hstop : s.stopped os 0 t = none := by
            show (match os.stops (t.reg .rax) t.args with
              | some j => if j = 0 then none else (s.threads j).map (fun u => (j, u))
              | none => none) = none
            rw [hrax1, hstops_none]
          have hstop' : s0'.stopped os 0 t0' = none := by
            show (match os.stops (t0'.reg .rax) t0'.args with
              | some j => if j = 0 then none else (s0'.threads j).map (fun u => (j, u))
              | none => none) = none
            rw [hraax, hargs, hrax1, hstops_none]
          have hspawn_none : os.spawn 1 t.args = none := (p0_os_call1 hos).1 t.args
          have hspawn_eq : os.spawn (t.reg .rax) t.args = none := by
            rw [hrax1]
            exact hspawn_none
          have hspawn_eq' : os.spawn (t0'.reg .rax) t0'.args = none := by
            rw [hraax, hargs]
            exact hspawn_eq
          have hmaps_none : os.maps 1 t.args r = none := by
            rw [hos.mapsAgree, p0_scontract.1, ← p0_simage.2.2.1]
            exact p0_io_one.2.2.2.2.2.2.1 t.args r
          have hrng : os.maps (t.reg .rax) t.args r = none := by
            rw [hrax1]
            exact hmaps_none
          have hrng' : os.maps (t0'.reg .rax) t0'.args r = none := by
            rw [hraax, hargs]
            exact hrng
          have hstep' : S.SStep (M0.simage p0).code os hw' s0'
              (.call 0 (t0'.reg .rax) t0'.args r []) (S.callState os hw' s0' 0 t0' r []) := by
            refine S.SStep.call ht0' ?_ ?_ ?_ ?_ ?_ ?_ hrword ?_ ?_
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
                      have hsome : (s0'.threads j).isSome = true := by
                        rw [← heq.2.1 j, hsj]
                        rfl
                      obtain ⟨tt', htt'⟩ := Option.isSome_iff_exists.1 hsome
                      rw [htt'] at hj1
                      cases hj1
                · intro j' hj'lt
                  rw [heq.2.1 j']
                  exact hj2 j' hj'lt
            · intro n _
              show (t0'.buf ++ []).length ≤ n + 1
              rw [← hteq.2.2.1, hbuf0]
              exact Nat.zero_le _
            · intro hb
              rw [hraax, hargs, hrax1] at hb
              have hblocks1 : os.blocks 1 t.args = false := (p0_os_call1 hos).2.2.2.1 t.args
              rw [hblocks1] at hb
              cases hb
            · intro p hp
              exact (List.not_mem_nil hp).elim
            · rw [hraax, hargs, hview, ← heq.2.2.2.2]
              exact hans
          have heq_next : stateEqMod (S.callState os hw s 0 t r []) (S.callState os hw' s0' 0 t0' r []) := by
            have hf1 : os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags :=
              hos.keepsFlags _ _ _ _ (by rw [p0_scontract.1]; rfl)
            have hf2 : os.callFlags (t0'.reg .rax) t0'.args t0'.reg t0'.flags = t0'.flags :=
              hos.keepsFlags _ _ _ _ (by rw [p0_scontract.1]; rfl)
            refine ⟨?_, ?_, ?_, heq.2.2.2.1, ?_⟩
            · intro j u1 u2 hu1 hu2
              by_cases hj : j = 0
              · subst hj
                simp only [S.callState, hstop, hstop', eq_self_iff_true, ↓reduceIte,
                  Option.some.injEq] at hu1 hu2
                subst hu1
                subst hu2
                refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
                · show t.rip + 1 = t0'.rip + 1
                  rw [hteq.1]
                · show t.entry = t0'.entry
                  exact hteq.2.1
                · simp only [hrng, hrng']
                  rw [hteq.2.2.1]
                · show os.exits (t.reg .rax) = os.exits (t0'.reg .rax)
                  rw [hraax]
                · show os.callFlags (t.reg .rax) t.args t.reg t.flags =
                    os.callFlags (t0'.reg .rax) t0'.args t0'.reg t0'.flags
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
                      hos.keepsRegs (t0'.reg .rax) t0'.args t0'.reg t0'.flags q (hkeeps q)]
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
              exact heq.2.2.2.2
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq_next
          refine ⟨(s0', .call 0 (t0'.reg .rax) t0'.args r []) :: tr', s1',
            S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inr (Or.inl ⟨0, t0'.reg .rax, t0'.args, r, [], rfl⟩)
            · exact hform e he
          · intro c
            have hc1 := behaviour_cons (img := M0.simage p0) (s := s0')
              (e := .call 0 (t0'.reg .rax) t0'.args r []) (tr := tr') (c := c)
            have hc2 := behaviour_cons (img := M0.simage p0) (s := s)
              (e := .call 0 (t.reg .rax) t.args r []) (tr := rest) (c := c)
            have hreads1 : (M0.simage p0).io.reads 1 t.args =
                some (t.args.getD 3 0, 0) := by
              rw [p0_io_one.2.2.2.2.2.2.2.1 t.args, hg4]
            have hspawns1 : (M0.simage p0).io.spawns 1 = false := by
              rw [p0_simage.2.2.1]
              rfl
            rw [hc1, hc2, hbeh c]
            congr 1
            simp only [STrace.thread, STrace.ctx, STrace.threadAt, S.stepRecord, STrace.op, ht0', hk, hraax,
              hargs, hrax1, hreads1, hspawns1, Bool.false_eq_true, ↓reduceIte, sentBytes,
              p0_simage_ann_none, hteq.2.1, option_bind_none_const, Option.map_none,
              List.getElem?_cons_zero, Option.bind_some, List.range_zero, List.map_nil]
          · have h1 : S.envSeq ((s0', .call 0 (t0'.reg .rax) t0'.args r []) :: tr') =
                S.envSeq tr' := by
              simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
            have h2 : S.envSeq ((s, .call 0 (t.reg .rax) t.args r []) :: rest) =
                S.envSeq rest := by
              simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
            rw [h1, h2, henv]
      | flush _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | evict =>
          rename_i w
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq
          refine ⟨tr', s1', hrun', heq1, hform, ?_, ?_⟩
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s) (e := .evict w) (tr := rest) (c := c)]
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some, Option.toList_none,
              List.nil_append]
            exact hbeh c
          · simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
            exact henv
      | crash hcr =>
          have hcr' : hw'.crashes = true := by
            rw [hcrashes]
            exact hcr
          have hpers : ∀ x, os.persistent x = false := fun x => by
            rw [hos.persists x]
            exact p0_scontract.2.2.2 x
          have heq_next : stateEqMod
              ⟨fun j => if j = 0 then some (S.Thread.start (os.restartRegs (s.starts + 1))
                  (os.restartFlags (s.starts + 1))) else none,
                fun x => if os.persistent x then s.durable x else 0, s.durable,
                s.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s.starts + 1, s.quot, [], [], []⟩
              ⟨fun j => if j = 0 then some (S.Thread.start (os.restartRegs (s0'.starts + 1))
                  (os.restartFlags (s0'.starts + 1))) else none,
                fun x => if os.persistent x then s0'.durable x else 0, s0'.durable,
                s0'.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s0'.starts + 1, s0'.quot,
                [], [], []⟩ := by
            refine ⟨?_, ?_, ?_, ?_, rfl⟩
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
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq_next
          have hstep' : S.SStep (M0.simage p0).code os hw' s0' .crash
              ⟨fun j => if j = 0 then some (S.Thread.start (os.restartRegs (s0'.starts + 1))
                  (os.restartFlags (s0'.starts + 1))) else none,
                fun x => if os.persistent x then s0'.durable x else 0, s0'.durable,
                s0'.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s0'.starts + 1, s0'.quot,
                [], [], []⟩ :=
            S.SStep.crash hcr'
          refine ⟨(s0', .crash) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inr (Or.inr rfl)
            · exact hform e he
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .crash) (tr := tr') (c := c),
              behaviour_cons (img := M0.simage p0) (s := s) (e := .crash) (tr := rest) (c := c),
              hbeh c]
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some, Option.toList_none,
              List.nil_append]
          · have h1 : S.envSeq ((s0', .crash) :: tr') = .crash :: S.envSeq tr' := by
              simp only [S.envSeq, List.filterMap_cons, Option.toList_some]
            have h2 : S.envSeq ((s, .crash) :: rest) = .crash :: S.envSeq rest := by
              simp only [S.envSeq, List.filterMap_cons, Option.toList_some]
            rw [h1, h2, henv]
      | fault _ _ =>
          simp only [sClassP0] at hclass
      | glitch _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | spec hk hdone hblocked htrans =>
          rename_i k t sc obs
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq
          refine ⟨tr', s1', hrun', heq1, hform, ?_, ?_⟩
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s) (e := .spec k sc obs) (tr := rest)
              (c := c)]
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some, Option.toList_none,
              List.nil_append]
            exact hbeh c
          · simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
            exact henv
      | outside _ =>
          exact (hout_head.1 _ _ _ rfl).elim
      | outsideRead =>
          exact (hout_head.2 _ _ rfl).elim
      | sampled h1 h2 h3 h4 =>
          rename_i src v
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq
          refine ⟨tr', s1', hrun', heq1, hform, ?_, ?_⟩
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s) (e := .sampled src v) (tr := rest)
              (c := c)]
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some, Option.toList_none,
              List.nil_append]
            exact hbeh c
          · simp only [S.envSeq, List.filterMap_cons, Option.toList_none, List.nil_append]
            exact henv
      | trap _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | flushDone _ =>
          simp only [sClassP0] at hclass
      | wait _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | splitTrap _ _ _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | outsideOffer _ _ _ _ =>
          simp only [sClassP0] at hclass
      | udTrap _ _ _ _ =>
          simp only [sClassP0] at hclass

/-- Portability of the image of `p0` on S. -/
theorem k3_s_portable {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.Portable (M0.simage p0) os hw := by
  intro hw' tr _ _ _ hcrashes _ _ _ _ hRuns
  obtain ⟨⟨s1, hrun⟩, hkeep⟩ := hRuns
  have hout : ∀ p ∈ tr, (∀ party a v, p.2 ≠ S.SEv.outside party a v) ∧
      ∀ party a, p.2 ≠ S.SEv.outsideRead party a := by
    intro p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨st, ev⟩ := p
    constructor
    · intro party a v hev
      change ev = SEv.outside party a v at hev
      rw [hev] at hi
      exact (s_no_outside (os := os) hkeep).1 i st party a v hi
    · intro party a hev
      change ev = SEv.outsideRead party a at hev
      rw [hev] at hi
      exact (s_no_outside (os := os) hkeep).2 i st party a hi
  have hrefl : stateEqMod (S.SState.start os) (S.SState.start os) := by
    refine ⟨?_, fun j => rfl, rfl, rfl, rfl⟩
    intro j t t' h1 h2
    rw [h1] at h2
    cases h2
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q _ _ => rfl⟩
  obtain ⟨tr', s1', hrun', -, hform, hbeh, henv⟩ :=
    portable_transfer hos hhw hcrashes hrun (p0_inv_start os) hout hrefl
  refine ⟨tr', ⟨⟨s1', hrun'⟩, ?_⟩, henv, hbeh⟩
  refine ⟨?_, ?_⟩
  · intro i s party a v hi
    have hmem : (s, S.SEv.outside party a v) ∈ tr' := List.mem_iff_getElem?.2 ⟨i, hi⟩
    rcases hform _ hmem with ⟨k, rip, he⟩ | ⟨k, n, args, r, ps, he⟩ | he <;> cases he
  · intro i s party a hi
    have hmem : (s, S.SEv.outsideRead party a) ∈ tr' := List.mem_iff_getElem?.2 ⟨i, hi⟩
    rcases hform _ hmem with ⟨k, rip, he⟩ | ⟨k, n, args, r, ps, he⟩ | he <;> cases he

end Gabbro.Core.Goal
