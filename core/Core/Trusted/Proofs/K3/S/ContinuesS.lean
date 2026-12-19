module

public import Core.Trusted.Proofs.K3.S.LegsS2

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Continuation on S for the image of `p0` (assignment A8): from every reachable state the register
  moves (and the jump back, from address `7`) and then the output call `1` are steps, so a thread
  of the image always advances by output within the template. Runs append, and an extension with no
  outside step keeps `OutsideKeeps` over the appended trace.
-/

/-- Runs append. -/
theorem srun_append {img : S.SImage} {os : S.Os} {hw : S.SHw} :
    ∀ {s0 : S.SState} {tr1 : S.STrace} {s1 : S.SState}, S.SRun img os hw s0 tr1 s1 →
      ∀ {tr2 : S.STrace} {s2 : S.SState}, S.SRun img os hw s1 tr2 s2 →
        S.SRun img os hw s0 (tr1 ++ tr2) s2 := by
  intro s0 tr1 s1 h1
  induction h1 with
  | nil s =>
      intro tr2 s2 h2
      exact h2
  | cons hstep _ ih =>
      intro tr2 s2 h2
      exact S.SRun.cons hstep (ih h2)

/-- A window of the first trace before its end is a window of the appended trace. -/
theorem windowOpen_append_of_left {tr tr' : S.STrace} {img : S.SImage} {hw : S.SHw} {party a i : Nat}
    {w : Bool} (hi : i < tr.length)
    (h : S.WindowOpen tr img hw party a i w) :
    S.WindowOpen (tr ++ tr') img hw party a i w := by
  obtain ⟨g, s, k, n, args, r, ps, base, size, w', hg, hstep, hgrants, h1, h2, h3, hnc, hrev⟩ := h
  have hlt : ∀ j, j ≤ i → j < tr.length := fun j hj => by omega
  refine ⟨g, s, k, n, args, r, ps, base, size, w', hg, ?_, hgrants, h1, h2, h3, ?_, ?_⟩
  · rwa [List.getElem?_append_left (hlt g (Nat.le_of_lt hg))]
  · intro hc
    obtain ⟨k0, s0, hk1, hk2, hk3⟩ := hc
    rw [List.getElem?_append_left (hlt k0 (Nat.le_of_lt hk2))] at hk3
    exact hnc ⟨k0, s0, hk1, hk2, hk3⟩
  · intro j s' k' n' args' r' ps' hj1 hj2 hjstep
    rw [List.getElem?_append_left (hlt j hj2)] at hjstep
    exact hrev j s' k' n' args' r' ps' hj1 hj2 hjstep

/-- `OutsideKeeps` over an appended trace whose second part makes no outside step. -/
theorem outsideKeeps_append {tr tr' : S.STrace} {img : S.SImage} {hw : S.SHw}
    (hkeep : S.OutsideKeeps tr img hw hw.confined)
    (hout : ∀ p ∈ tr', (∀ party a v, p.2 ≠ S.SEv.outside party a v) ∧
      ∀ party a, p.2 ≠ S.SEv.outsideRead party a) :
    S.OutsideKeeps (tr ++ tr') img hw hw.confined := by
  obtain ⟨hkeep1, hkeep2⟩ := hkeep
  constructor
  · intro i s party a v hi
    by_cases hlt : i < tr.length
    · rw [List.getElem?_append_left hlt] at hi
      obtain ⟨h1, h2⟩ := hkeep1 i s party a v hi
      refine ⟨h1, fun hc => ?_⟩
      exact windowOpen_append_of_left hlt (h2 hc)
    · have hi' : tr'[i - tr.length]? = some (s, S.SEv.outside party a v) := by
        have h : (tr ++ tr')[i]? = tr'[i - tr.length]? :=
          List.getElem?_append_right (Nat.le_of_not_lt hlt)
        rw [h] at hi
        exact hi
      have hmem : (s, S.SEv.outside party a v) ∈ tr' := List.mem_iff_getElem?.2 ⟨i - tr.length, hi'⟩
      exact ((hout _ hmem).1 party a v rfl).elim
  · intro i s party a hi
    by_cases hlt : i < tr.length
    · rw [List.getElem?_append_left hlt] at hi
      obtain ⟨h1, h2⟩ := hkeep2 i s party a hi
      refine ⟨h1, fun hc => ?_⟩
      exact windowOpen_append_of_left hlt (h2 hc)
    · have hi' : tr'[i - tr.length]? = some (s, S.SEv.outsideRead party a) := by
        have h : (tr ++ tr')[i]? = tr'[i - tr.length]? :=
          List.getElem?_append_right (Nat.le_of_not_lt hlt)
        rw [h] at hi
        exact hi
      have hmem : (s, S.SEv.outsideRead party a) ∈ tr' := List.mem_iff_getElem?.2 ⟨i - tr.length, hi'⟩
      exact ((hout _ hmem).2 party a rfl).elim

/-- One register-move step of the image of `p0` from an invariant state reaches the next address. -/
theorem step_exec_mov {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {t : S.Thread} {d : S.GReg} {imm : Nat}
    (hinv : p0Inv s) (ht0 : s.threads 0 = some t)
    (hcode : (M0.simage p0).code t.rip = some (.movRI d imm)) :
    ∃ s', S.SStep (M0.simage p0).code os hw s (.exec 0 t.rip) s' ∧ p0Inv s' ∧
      s'.threads 0 = some (t.set d imm).next := by
  have hinv_copy := hinv
  obtain ⟨-, hinv0, -, -, hinvstop⟩ := hinv
  obtain ⟨-, hdone, hblocked, hbuf, -, -, -, -, -, -, -⟩ := hinv0 t ht0
  have hbuflim : ∀ n, hw.bufLimit = some n → ((t.set d imm).next).buf.length ≤ n + 1 := by
    intro n _
    show t.buf.length ≤ n + 1
    rw [hbuf]
    exact Nat.zero_le _
  have hstep : S.SStep (M0.simage p0).code os hw s (.exec 0 t.rip)
      ⟨fun j => if j = 0 then some (t.set d imm).next else s.threads j, s.mem, s.durable, s.stale,
        s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ :=
    S.SStep.exec ht0 hdone hblocked hcode (p0_simage_encodable t.rip _ hcode) (S.Exec.movRI d imm)
      hbuflim (fun h => by cases h) (fun o r h => by rcases h with h | h <;> cases h)
      (by rw [hinvstop]; exact List.not_mem_nil)
  exact ⟨_, hstep, (s_step_class hos hhw hinv_copy hstep).1, rfl⟩

/-- The jump-back step of the image of `p0` from address `7` reaches address `0`. -/
theorem step_exec_jmp {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {t : S.Thread}
    (hinv : p0Inv s) (ht0 : s.threads 0 = some t) (hrip : t.rip = 7) :
    ∃ s', S.SStep (M0.simage p0).code os hw s (.exec 0 t.rip) s' ∧ p0Inv s' ∧
      ∃ t', s'.threads 0 = some t' ∧ t'.rip = 0 := by
  have hinv_copy := hinv
  obtain ⟨-, hinv0, -, -, hinvstop⟩ := hinv
  obtain ⟨-, hdone, hblocked, hbuf, -, -, -, -, -, -, -⟩ := hinv0 t ht0
  have hcode : (M0.simage p0).code t.rip = some (.jmp 0) := by
    rw [hrip]
    exact p0_simage_code_table 7
  have hbuflim : ∀ n, hw.bufLimit = some n → ({ t with rip := 0 } : S.Thread).buf.length ≤ n + 1 := by
    intro n _
    show t.buf.length ≤ n + 1
    rw [hbuf]
    exact Nat.zero_le _
  have hstep : S.SStep (M0.simage p0).code os hw s (.exec 0 t.rip)
      ⟨fun j => if j = 0 then some ({ t with rip := 0 } : S.Thread) else s.threads j, s.mem,
        s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ :=
    S.SStep.exec ht0 hdone hblocked hcode (p0_simage_encodable t.rip _ hcode) (S.Exec.jmp 0)
      hbuflim (fun h => by cases h) (fun o r h => by rcases h with h | h <;> cases h)
      (by rw [hinvstop]; exact List.not_mem_nil)
  exact ⟨_, hstep, (s_step_class hos hhw hinv_copy hstep).1, ⟨{ t with rip := 0 }, rfl, rfl⟩⟩

/-- The output call of the image of `p0` at address `6` is a step with no stores. -/
theorem step_call_one {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {s : S.SState} {t : S.Thread}
    (hinv : p0Inv s) (ht0 : s.threads 0 = some t) (hrip : t.rip = 6) :
    ∃ s' r, S.SStep (M0.simage p0).code os hw s (.call 0 1 t.args r []) s' ∧ p0Inv s' := by
  have hinv_copy := hinv
  obtain ⟨-, hinv0, -, -, hinvstop⟩ := hinv
  obtain ⟨-, hdone, -, hbuf, -, -, -, -, -, -, hrax⟩ := hinv0 t ht0
  have hcode : (M0.simage p0).code t.rip = some .syscall := by
    rw [hrip]
    exact p0_simage_code_table 6
  have hrax1 : t.reg .rax = 1 := hrax hrip
  obtain ⟨hspawn1, hstops1, -, hblocks1, hmaps1⟩ := p0_os_call1 hos
  obtain ⟨r, ps, hans⟩ := hos.total s.hist 1 t.args (t.view s.mem) s.mapped
  have hps : ps = [] := p0_os_call1_ps_nil hos s.hist t.args (t.view s.mem) s.mapped r ps hans
  subst hps
  have hrword : r < 2 ^ 64 := hos.answerWord s.hist 1 t.args (t.view s.mem) s.mapped r [] hans
  have hstep : S.SStep (M0.simage p0).code os hw s (.call 0 (t.reg .rax) t.args r [])
      (S.callState os hw s 0 t r []) := by
    refine S.SStep.call ht0 hdone hcode ?_ ?_ ?_ ?_ hrword ?_ ?_ ?_
    · rw [hrax1]
      exact hstops1 t.args 0
    · intro hsp
      rw [hrax1, hspawn1 t.args] at hsp
      cases hsp
    · intro n _
      rw [hbuf]
      exact Nat.zero_le _
    · intro hb
      rw [hrax1, hblocks1 t.args] at hb
      cases hb
    · intro p hp
      exact (List.not_mem_nil hp).elim
    · rw [hrax1]
      exact hans
    · rw [hinvstop]
      exact List.not_mem_nil
  rw [hrax1] at hstep
  exact ⟨_, r, hstep, (s_step_class hos hhw hinv_copy hstep).1⟩

/-- The events of an extension built by moves and the output call are no crash, fault, glitch or
    outside step. -/
theorem ext_event_ok {e : S.SEv} (h : (∃ k rip, e = .exec k rip) ∨
    ∃ k n args r ps, e = .call k n args r ps) :
    e ≠ .crash ∧ (∀ a v, e ≠ .fault a v) ∧ (∀ k r v, e ≠ .glitch k r v) ∧
      (∀ party a v, e ≠ .outside party a v) ∧ ∀ party a, e ≠ .outsideRead party a := by
  rcases h with ⟨k, rip, rfl⟩ | ⟨k, n, args, r, ps, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h1
      cases h1
    · intro a v h1
      cases h1
    · intro k r v h1
      cases h1
    · intro party a v h1
      cases h1
    · intro party a h1
      cases h1
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h1
      cases h1
    · intro a v h1
      cases h1
    · intro k r v h1
      cases h1
    · intro party a v h1
      cases h1
    · intro party a h1
      cases h1

/-- From an invariant state at address at most `6`, execution of the remaining moves and the output
    call is a run with no crash, fault, glitch or outside step, whose last-but-call steps are moves
    and which makes the output call. -/
theorem extend_to_call {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) :
    ∀ (fuel : Nat) {s : S.SState} {t : S.Thread}, p0Inv s → s.threads 0 = some t →
      t.rip ≤ 6 → 6 - t.rip ≤ fuel →
      ∃ tr' s', S.SRun (M0.simage p0) os hw s tr' s' ∧
        (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ (∀ k r v, e.2 ≠ .glitch k r v) ∧
          (∀ party a v, e.2 ≠ .outside party a v) ∧ ∀ party a, e.2 ≠ .outsideRead party a) ∧
        ∃ j st args r, tr'[j]? = some (st, .call 0 1 args r []) ∧ j < tr'.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro s t hinv ht0 hrip6 hfuel
      have hrip : t.rip = 6 := by omega
      obtain ⟨s', r, hstep, -⟩ := step_call_one hos hhw hinv ht0 hrip
      refine ⟨[(s, .call 0 1 t.args r [])], s', S.SRun.cons hstep (S.SRun.nil s'), ?_,
        ⟨0, s, t.args, r, rfl, Nat.zero_lt_one⟩⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ext_event_ok (Or.inr ⟨0, 1, t.args, r, [], rfl⟩)
  | succ fuel ih =>
      intro s t hinv ht0 hrip6 hfuel
      by_cases h6 : t.rip = 6
      · obtain ⟨s', r, hstep, -⟩ := step_call_one hos hhw hinv ht0 h6
        refine ⟨[(s, .call 0 1 t.args r [])], s', S.SRun.cons hstep (S.SRun.nil s'), ?_,
          ⟨0, s, t.args, r, rfl, Nat.zero_lt_one⟩⟩
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact ext_event_ok (Or.inr ⟨0, 1, t.args, r, [], rfl⟩)
      · have hrip : t.rip < 6 := by omega
        obtain ⟨i, hcodei⟩ := p0_simage_code_some (show t.rip ≤ 7 by omega)
        obtain (⟨hrip0, rfl⟩ | ⟨hrip1, rfl⟩ | ⟨hrip2, rfl⟩ | ⟨hrip3, rfl⟩ | ⟨hrip4, rfl⟩ |
          ⟨hrip5, rfl⟩ | ⟨hrip6v, rfl⟩ | ⟨hrip7, rfl⟩) :=
          p0_simage_code_cases t.rip i hcodei
        · obtain ⟨s1, hstep, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht0 hcodei
          have hrip1' : (t.set GReg.rdx 0).next.rip = t.rip + 1 := rfl
          obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ :=
            ih hinv1 ht1 (by rw [hrip1']; omega) (by rw [hrip1']; omega)
          refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep hrun', ?_,
            ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
            · exact hok' e he
          · simp only [List.getElem?_cons_succ]
            rw [hj]
        · obtain ⟨s1, hstep, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht0 hcodei
          have hrip1' : (t.set GReg.rdi 0).next.rip = t.rip + 1 := rfl
          obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ :=
            ih hinv1 ht1 (by rw [hrip1']; omega) (by rw [hrip1']; omega)
          refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep hrun', ?_,
            ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
            · exact hok' e he
          · simp only [List.getElem?_cons_succ]
            rw [hj]
        · obtain ⟨s1, hstep, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht0 hcodei
          have hrip1' : (t.set GReg.rsi 0).next.rip = t.rip + 1 := rfl
          obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ :=
            ih hinv1 ht1 (by rw [hrip1']; omega) (by rw [hrip1']; omega)
          refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep hrun', ?_,
            ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
            · exact hok' e he
          · simp only [List.getElem?_cons_succ]
            rw [hj]
        · obtain ⟨s1, hstep, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht0 hcodei
          have hrip1' : (t.set GReg.rcx 0).next.rip = t.rip + 1 := rfl
          obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ :=
            ih hinv1 ht1 (by rw [hrip1']; omega) (by rw [hrip1']; omega)
          refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep hrun', ?_,
            ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
            · exact hok' e he
          · simp only [List.getElem?_cons_succ]
            rw [hj]
        · obtain ⟨s1, hstep, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht0 hcodei
          have hrip1' : (t.set GReg.r8 0).next.rip = t.rip + 1 := rfl
          obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ :=
            ih hinv1 ht1 (by rw [hrip1']; omega) (by rw [hrip1']; omega)
          refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep hrun', ?_,
            ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
            · exact hok' e he
          · simp only [List.getElem?_cons_succ]
            rw [hj]
        · obtain ⟨s1, hstep, hinv1, ht1⟩ := step_exec_mov hos hhw hinv ht0 hcodei
          have hrip1' : (t.set GReg.rax 1).next.rip = t.rip + 1 := rfl
          obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ :=
            ih hinv1 ht1 (by rw [hrip1']; omega) (by rw [hrip1']; omega)
          refine ⟨(s, .exec 0 t.rip) :: tr', s', S.SRun.cons hstep hrun', ?_,
            ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
          · intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
            · exact hok' e he
          · simp only [List.getElem?_cons_succ]
            rw [hj]
        · omega
        · omega

/-- A thread of the image of `p0` that has not exited never waits for the outside. -/
theorem not_waitsOutside_p0 {s : S.SState} (hinv : p0Inv s) {k : Nat} {t : S.Thread}
    (ht0 : s.threads k = some t) : ¬ S.WaitsOutside (M0.simage p0) s k := by
  intro h
  obtain ⟨t', ht', -, hcode, hblocked⟩ := h
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv.1 k hk0] at ht0
      cases ht0
  subst hk0
  obtain ⟨-, -, hblocked0, -, -, -, -, -, -, -, hrax⟩ := hinv.2.1 t' ht'
  have hrip6 : t'.rip = 6 := by
    have htab := p0_simage_code_table t'.rip
    rw [hcode] at htab
    by_cases h0 : t'.rip = 0
    · rw [h0] at htab
      simp only [↓reduceIte, Option.some.injEq] at htab
      cases htab
    · by_cases h1 : t'.rip = 1
      · rw [h1] at htab
        simp only [h0, ↓reduceIte, Option.some.injEq] at htab
        cases htab
      · by_cases h2 : t'.rip = 2
        · rw [h2] at htab
          simp only [h0, h1, ↓reduceIte, Option.some.injEq] at htab
          cases htab
        · by_cases h3 : t'.rip = 3
          · rw [h3] at htab
            simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at htab
            cases htab
          · by_cases h4 : t'.rip = 4
            · rw [h4] at htab
              simp only [h0, h1, h2, h3, ↓reduceIte, Option.some.injEq] at htab
              cases htab
            · by_cases h5 : t'.rip = 5
              · rw [h5] at htab
                simp only [h0, h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at htab
                cases htab
              · by_cases h6 : t'.rip = 6
                · exact h6
                · by_cases h7 : t'.rip = 7
                  · rw [h7] at htab
                    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at htab
                    cases htab
                  · have hle : t'.rip ≤ 7 := (hinv.2.1 t' ht').2.2.2.2.1
                    omega
  have hrax1 : t'.reg .rax = 1 := hrax hrip6
  rcases hblocked with hb | hb
  · rw [hblocked0] at hb
    cases hb
  · have hblocks1 : (M0.simage p0).io.blocks 1 t'.args = false := p0_io_one.2.2.2.1 t'.args
    rw [hrax1, hblocks1] at hb
    cases hb

/-- Continuation on S for the image of `p0`: every thread that has not exited can go on to the
    output call within the template. -/
theorem k3_s_continues {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) : S.Continues (M0.simage p0) os hw := by
  intro tr s k t hrun hruns hth hdone _hstop
  obtain ⟨hinv_s, -⟩ := s_trace_class hos hhw hrun
  obtain ⟨_, hkeep⟩ := hruns
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv_s.1 k hk0] at hth
      cases hth
  subst hk0
  obtain ⟨tr', s', hrun', hok', j, stj, args, r, hj, hjlen⟩ : ∃ tr' s',
      S.SRun (M0.simage p0) os hw s tr' s' ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ (∀ k r v, e.2 ≠ .glitch k r v) ∧
        (∀ party a v, e.2 ≠ .outside party a v) ∧ ∀ party a, e.2 ≠ .outsideRead party a) ∧
      ∃ j st args r, tr'[j]? = some (st, .call 0 1 args r []) ∧ j < tr'.length := by
    by_cases h7 : t.rip = 7
    · obtain ⟨s1, hstep, hinv1, t1, ht1, hrip0⟩ := step_exec_jmp hos hhw hinv_s hth h7
      obtain ⟨tr'', s', hrun'', hok'', j, stj, args, r, hj, hjlen⟩ :=
        extend_to_call hos hhw 6 hinv1 ht1 (by omega) (by omega)
      refine ⟨(s, .exec 0 t.rip) :: tr'', s', S.SRun.cons hstep hrun'', ?_,
        ⟨j + 1, stj, args, r, ?_, by simp only [List.length_cons]; omega⟩⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ext_event_ok (Or.inl ⟨0, t.rip, rfl⟩)
        · exact hok'' e he
      · simp only [List.getElem?_cons_succ]
        rw [hj]
    · have hrip6 : t.rip ≤ 6 := by
        have hle : t.rip ≤ 7 := (hinv_s.2.1 t hth).2.2.2.2.1
        omega
      exact extend_to_call hos hhw 6 hinv_s hth hrip6 (by omega)
  refine Or.inr ⟨tr', s', tr.length + j, hrun', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨s', srun_append hrun hrun'⟩, ?_⟩
    exact outsideKeeps_append hkeep (fun p hp => ⟨(hok' p hp).2.2.2.1, (hok' p hp).2.2.2.2⟩)
  · intro e he
    exact ⟨(hok' e he).1, (hok' e he).2.1, (hok' e he).2.2.1⟩
  · intro jj s0 party a v hjj
    have hmem : (s0, S.SEv.outside party a v) ∈ tr' := List.mem_iff_getElem?.2 ⟨jj, hjj⟩
    exact ((hok' _ hmem).2.2.2.1 party a v rfl).elim
  · exact Nat.le_add_right tr.length j
  · omega
  · have hget : (tr ++ tr')[tr.length + j]? = some (stj, .call 0 1 args r []) := by
      have h : (tr ++ tr')[tr.length + j]? = tr'[(tr.length + j) - tr.length]? :=
        List.getElem?_append_right (Nat.le_add_right tr.length j)
      rw [Nat.add_sub_cancel_left] at h
      rw [h]
      exact hj
    have hlb : ((tr ++ tr')[tr.length + j]?).elim .crash Prod.snd = .call 0 1 args r [] := by
      rw [hget]
      rfl
    refine Or.inl ⟨1, args, r, [], hlb, Or.inl ?_⟩
    have hout : (M0.simage p0).io.output 1 args =
        some (args.getD 0 0, args.getD 1 0, args.getD 2 0) := congrFun p0_io_one.1 args
    rw [hout]
    rfl

end Gabbro.Core.Goal
