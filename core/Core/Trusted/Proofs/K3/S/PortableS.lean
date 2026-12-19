module

public import Core.Trusted.Proofs.K3.S.PortableStepS

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Portability of the image of `p0` on S (assignment A8): replaying a run on hardware agreeing
  with the original on crashes, keeping executions, the output call and crashes and dropping
  transient runs, samples, evictions and outside reads (see `PortableStepS` for the step
  transfers). Behaviour and environment steps are unchanged.
-/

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
      have hout_head := hout (s, e) List.mem_cons_self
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
      | exec hk hdone hblocked hcode henc hexec hbuflim hflcond hsplitcond hstopn =>
          rename_i k t t' i m'
          have hk0 : k = 0 := hk_of_thread hk
          subst hk0
          obtain ⟨u, htu, hteq⟩ : ∃ u, s0'.threads 0 = some u ∧ threadEqMod t u := by
            have hsome : (s0'.threads 0).isSome = true := by
              rw [← heq.2.1 0, hk]
              rfl
            obtain ⟨u, htu⟩ := Option.isSome_iff_exists.1 hsome
            exact ⟨u, htu, heq.1 0 t u hk htu⟩
          obtain ⟨-, -, -, hbuf0, -, -, -, -, -, -, -⟩ := hinv.2.1 t hk
          obtain (⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ |
            ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩ | ⟨hrip, rfl⟩) := p0_simage_code_cases t.rip i hcode
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_mov (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.movRI _ _)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_mov (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.movRI _ _)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_mov (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.movRI _ _)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_mov (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.movRI _ _)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_mov (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.movRI _ _)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_mov (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.movRI _ _)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
          · cases hexec
          · cases hexec
            obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
              transfer_exec_jmp (hw := hw) heq hk htu hteq hcode hdone hblocked hbuf0 (by rw [hinv.2.2.2.2]; exact List.not_mem_nil) (S.Exec.jmp 0)
            obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
              ih hinv_mid hout_tail heq_next
            refine ⟨(s0', .exec 0 u.rip) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
            · intro e he
              rcases List.mem_cons.1 he with rfl | he
              · exact Or.inl ⟨0, u.rip, rfl⟩
              · exact hform e he
            · intro c
              rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .exec 0 u.rip)
                  (tr := tr') (c := c),
                behaviour_cons (img := M0.simage p0) (s := s) (e := .exec 0 t.rip)
                  (tr := rest) (c := c), hbeh c]
              congr 1
              exact congrArg Option.toList (hterm rest tr' c)
            · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h),
                envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                  (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
      | drain hk _ =>
          simp only [sClassP0] at hclass
      | call hk hdone hcode hstops hspawncond hbuflim hblockscond hrword hbytes hans hstopn =>
          rename_i k r t ps
          have hk0 : k = 0 := hk_of_thread hk
          subst hk0
          obtain ⟨-, hrax1, rfl, -, -, -, hg4⟩ := hclass
          obtain ⟨u, htu, hteq⟩ : ∃ u, s0'.threads 0 = some u ∧ threadEqMod t u := by
            have hsome : (s0'.threads 0).isSome = true := by
              rw [← heq.2.1 0, hk]
              rfl
            obtain ⟨u, htu⟩ := Option.isSome_iff_exists.1 hsome
            exact ⟨u, htu, heq.1 0 t u hk htu⟩
          obtain ⟨-, -, -, hbuf0, -, -, -, -, -, -, -⟩ := hinv.2.1 t hk
          obtain ⟨s'_next, hstep', heq_next, hterm⟩ :=
            transfer_call hos heq hk htu hteq hdone hbuf0 hcode hrax1 hg4 hstops hspawncond
              hrword hans hstopn
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq_next
          refine ⟨(s0', .call 0 (u.reg .rax) u.args r []) :: tr', s1',
            S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inr (Or.inl ⟨0, u.reg .rax, u.args, r, [], rfl⟩)
            · exact hform e he
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s0')
                (e := .call 0 (u.reg .rax) u.args r []) (tr := tr') (c := c),
              behaviour_cons (img := M0.simage p0) (s := s)
                (e := .call 0 (t.reg .rax) t.args r []) (tr := rest) (c := c), hbeh c]
            congr 1
            exact congrArg Option.toList (hterm rest tr' c)
          · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                (fun k r v h => by cases h) (fun party a v h => by cases h),
              envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
                (fun k r v h => by cases h) (fun party a v h => by cases h), henv]
      | flush _ _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | evict =>
          rename_i w
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq
          refine ⟨tr', s1', hrun', heq1, hform, ?_, ?_⟩
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s) (e := .evict w) (tr := rest) (c := c)]
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some,
              Option.toList_none, List.nil_append]
            exact hbeh c
          · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
              (fun k r v h => by cases h) (fun party a v h => by cases h)]
            exact henv
      | crash hcr =>
          obtain ⟨s'_next, hstep', heq_next, hterm⟩ := transfer_crash hos hcrashes heq hcr
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq_next
          refine ⟨(s0', .crash) :: tr', s1', S.SRun.cons hstep' hrun', heq1, ?_, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact Or.inr (Or.inr rfl)
            · exact hform e he
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s0') (e := .crash) (tr := tr') (c := c),
              behaviour_cons (img := M0.simage p0) (s := s) (e := .crash) (tr := rest) (c := c),
              hbeh c]
            congr 1
          · have h1 : S.envSeq ((s0', .crash) :: tr') = .crash :: S.envSeq tr' := by
              simp only [S.envSeq, List.filterMap_cons, Option.toList_some]
            have h2 : S.envSeq ((s, .crash) :: rest) = .crash :: S.envSeq rest := by
              simp only [S.envSeq, List.filterMap_cons, Option.toList_some]
            rw [h1, h2, henv]
      | fault _ _ =>
          simp only [sClassP0] at hclass
      | glitch _ _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | spec hk hdone hblocked htrans hstopn =>
          rename_i k t sc obs
          obtain ⟨tr', s1', hrun', heq1, hform, hbeh, henv⟩ :=
            ih hinv_mid hout_tail heq
          refine ⟨tr', s1', hrun', heq1, hform, ?_, ?_⟩
          · intro c
            rw [behaviour_cons (img := M0.simage p0) (s := s) (e := .spec k sc obs) (tr := rest)
              (c := c)]
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some,
              Option.toList_none, List.nil_append]
            exact hbeh c
          · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
              (fun k r v h => by cases h) (fun party a v h => by cases h)]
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
            simp only [STrace.thread, List.getElem?_cons_zero, Option.bind_some,
              Option.toList_none, List.nil_append]
            exact hbeh c
          · rw [envSeq_cons_none (fun h => by cases h) (fun a v h => by cases h)
              (fun k r v h => by cases h) (fun party a v h => by cases h)]
            exact henv
      | trap _ _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | stopNow _ _ _ _ =>
          simp only [sClassP0] at hclass
      | flushDone _ =>
          simp only [sClassP0] at hclass
      | wait _ _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | splitTrap _ _ _ _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | outsideOffer _ _ _ _ _ =>
          simp only [sClassP0] at hclass
      | udTrap _ _ _ _ _ =>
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
    refine ⟨?_, fun j => rfl, rfl, rfl, rfl, rfl, rfl⟩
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
