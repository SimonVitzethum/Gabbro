module

public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowRun
public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowB

/-
  Runs of a text that writes every register before it reads it (`Code.WritesFirst`), on A and on B: what an instruction
  reads was written by an instruction of the same context since its last start, so what a loader or a crash left
  reaches none. The programs the flow leg is shown for write first, and so does the address translation of a device.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {u₀ : CSys} {tr : List (Option CEv × CSys)}

/-- Before place `k` of a run, context `c` executed an instruction of the kind `P`, and no crash came since. -/
def WroteBefore (code : Code) (u₀ : CSys) (tr : List (Option CEv × CSys)) (c : Ctx) (k : Nat) (P : Instr → Prop) :
    Prop :=
  ∃ j r v d cell w rd i, j < k ∧ (tr[j]?).map Prod.fst = some (some (.act c r v d cell w rd)) ∧
    code.instr ((preState u₀ tr j).ctl c).pc = some i ∧ P i ∧
    ∀ m, j < m → m < k → (tr[m]?).map Prod.fst ≠ some (some (.env .crash)) ∧
      (tr[m]?).map Prod.fst ≠ some (some (.env .crashWarm))

theorem WroteBefore.succ {c : Ctx} {k : Nat} {P : Instr → Prop} (h : WroteBefore code u₀ tr c k P)
    (h1 : (tr[k]?).map Prod.fst ≠ some (some (.env .crash)))
    (h2 : (tr[k]?).map Prod.fst ≠ some (some (.env .crashWarm))) : WroteBefore code u₀ tr c (k + 1) P := by
  obtain ⟨j, r, v, d, cell, w, rd, i, hj, he, hi, hp, hm⟩ := h
  refine ⟨j, r, v, d, cell, w, rd, i, Nat.lt_succ_of_lt hj, he, hi, hp, fun m hjm hmk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with h | rfl
  · exact hm m hjm h
  · exact ⟨h1, h2⟩

/-- A context's step executes the instruction at its address, goes on from it and moves no other context. -/
theorem CStep.act_goes_on {u u' : CSys} {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool}
    (hs : CStep code decl hw u (some (.act c r v d cell w rd)) u') :
    ∃ i, code.instr (u.ctl c).pc = some i ∧
      (((u'.ctl c).pc ∈ i.succs (u.ctl c).pc ∨ (u'.ctl c).pc = (u.ctl c).pc + 1) ∨ (u'.ctl c).pc = (u.ctl c).pc) ∧
      ∀ c', c' ≠ c → u'.ctl c' = u.ctl c' := by
  cases hs with
  | act _ _ _ _ hi he =>
    refine ⟨_, hi, ?_, fun c' hc' => if_neg hc'⟩
    change (((upd u.ctl c _ c).pc ∈ _ ∨ (upd u.ctl c _ c).pc = _) ∨ (upd u.ctl c _ c).pc = _)
    rw [show ∀ l, upd u.ctl c l c = l from fun l => if_pos rfl]
    exact he.goes_on

/-- Wherever a context stands in a run, its address is reached with some registers not written, and each other one was
    written since the last crash. -/
theorem unwritten_run (hr : SoundRegs hw) (h0 : ∀ c, (u₀.ctl c).pc = code.entry c)
    (htr : Trace (CStep code decl hw) u₀ tr) (c : Ctx) : ∀ k, k ≤ tr.length →
    ∃ D K, code.Unwritten D K ((preState u₀ tr k).ctl c).pc ∧
      (∀ r, ¬ D r → WroteBefore code u₀ tr c k fun i => r ∈ i.flow.1) ∧
      ∀ q, ¬ K q → WroteBefore code u₀ tr c k fun i => q ∈ i.flow.2.2.1
  | 0, _ => ⟨_, _, (h0 c).symm ▸ .entry c, fun _ h => (h trivial).elim, fun _ h => (h trivial).elim⟩
  | k + 1, hk => by
    obtain ⟨D, K, hu, hD, hK⟩ := unwritten_run hr h0 htr c k (Nat.le_of_succ_le hk)
    obtain ⟨e, he⟩ : ∃ e, (tr[k]?).map Prod.fst = some e := by
      rw [List.getElem?_eq_getElem hk]
      exact ⟨_, rfl⟩
    have hs := htr.step_at he
    have fresh : ((preState u₀ tr (k + 1)).ctl c).pc = code.entry c →
        ∃ D K, code.Unwritten D K ((preState u₀ tr (k + 1)).ctl c).pc ∧
          (∀ r, ¬ D r → WroteBefore code u₀ tr c (k + 1) fun i => r ∈ i.flow.1) ∧
          ∀ q, ¬ K q → WroteBefore code u₀ tr c (k + 1) fun i => q ∈ i.flow.2.2.1 := fun h =>
      ⟨_, _, h.symm ▸ .entry c, fun _ h => (h trivial).elim, fun _ h => (h trivial).elim⟩
    have same : ((preState u₀ tr (k + 1)).ctl c).pc = ((preState u₀ tr k).ctl c).pc →
        e ≠ some (.env .crash) → e ≠ some (.env .crashWarm) →
        ∃ D K, code.Unwritten D K ((preState u₀ tr (k + 1)).ctl c).pc ∧
          (∀ r, ¬ D r → WroteBefore code u₀ tr c (k + 1) fun i => r ∈ i.flow.1) ∧
          ∀ q, ¬ K q → WroteBefore code u₀ tr c (k + 1) fun i => q ∈ i.flow.2.2.1 := by
      intro h h1 h2
      have h1' : (tr[k]?).map Prod.fst ≠ some (some (.env .crash)) := fun h => h1 (Option.some.inj (he.symm.trans h))
      have h2' : (tr[k]?).map Prod.fst ≠ some (some (.env .crashWarm)) :=
        fun h => h2 (Option.some.inj (he.symm.trans h))
      exact ⟨D, K, h.symm ▸ hu, fun r h => (hD r h).succ h1' h2', fun q h => (hK q h).succ h1' h2'⟩
    by_cases hact : ∃ c r v d cell w rd, e = some (.act c r v d cell w rd)
    · obtain ⟨c', r, v, d, cell, w, rd, rfl⟩ := hact
      obtain ⟨i, hi, hgo, hoth⟩ := hs.act_goes_on
      by_cases hc : c = c'
      · subst hc
        rcases hgo with hgo | hgo
        · have h1' : (tr[k]?).map Prod.fst ≠ some (some (.env .crash)) := fun h => by rw [he] at h; cases h
          have h2' : (tr[k]?).map Prod.fst ≠ some (some (.env .crashWarm)) := fun h => by rw [he] at h; cases h
          have now : ∀ {P : Instr → Prop}, P i → WroteBefore code u₀ tr c (k + 1) P := fun hp =>
            ⟨k, r, v, d, cell, w, rd, i, Nat.lt_succ_self k, he, hi, hp,
              fun m hkm hmk => absurd (Nat.lt_succ_iff.mp hmk) (Nat.not_le_of_lt hkm)⟩
          refine ⟨_, _, .next hu hi hgo, fun q hq => ?_, fun q hq => ?_⟩
          · by_cases h : q ∈ i.flow.1
            · exact now h
            · exact (hD q fun hd => hq ⟨hd, h⟩).succ h1' h2'
          · by_cases h : q ∈ i.flow.2.2.1
            · exact now h
            · exact (hK q fun hd => hq ⟨hd, h⟩).succ h1' h2'
        · exact same hgo (fun h => nomatch h) fun h => nomatch h
      · exact same (congrArg Ctl.pc (hoth c hc)) (fun h => nomatch h) fun h => nomatch h
    · have hmv := hs.others_pc hr (fun c r v d cell w rd hh => hact ⟨c, r, v, d, cell, w, rd, hh⟩) c
      by_cases hcr : e = some (.env .crash) ∨ e = some (.env .crashWarm)
      · exact fresh (hmv.2 hcr)
      · rcases hmv.1 with h | h
        · exact same (congrArg Ctl.pc h) (fun h => hcr (Or.inl h)) fun h => hcr (Or.inr h)
        · exact fresh h

/-- What a context's instruction reads, it wrote itself since the last crash: no register of a loader or of the time
    before a crash reaches an address, a branch, a timed operand or anything else. -/
theorem Code.WritesFirst.read_written (h : code.WritesFirst) (hr : SoundRegs hw)
    (h0 : ∀ c, (u₀.ctl c).pc = code.entry c) (htr : Trace (CStep code decl hw) u₀ tr) {k : Nat} {c : Ctx}
    {r : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool} {i : Instr}
    (he : (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)))
    (hi : code.instr ((preState u₀ tr k).ctl c).pc = some i) :
    (∀ q ∈ i.flow.2.1, WroteBefore code u₀ tr c k fun i => q ∈ i.flow.1) ∧
      ∀ q ∈ i.flow.2.2.2, WroteBefore code u₀ tr c k fun i => q ∈ i.flow.2.2.1 := by
  have hk : k ≤ tr.length := by
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp he
    exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨D, K, hu, hD, hK⟩ := unwritten_run hr h0 htr c k hk
  obtain ⟨h1, h2⟩ := h _ _ _ _ hu hi
  exact ⟨fun q hq => hD q (h1 q hq), fun q hq => hK q (h2 q hq)⟩

/-- Right after a crash a context reads no register: neither an address, a branch or a question, nor arithmetic that
    would mask what the crash left. -/
theorem FlowsKept.reads_none_after_crash {level chan : Nat → Nat}
    (h : FlowsKept (CStep code decl hw) code hw level chan u₀)
    (hr : SoundRegs hw) (htr : Trace (CStep code decl hw) u₀ tr) {k : Nat}
    (hk : (tr[k]?).map Prod.fst = some (some (.env .crash)) ∨ (tr[k]?).map Prod.fst = some (some (.env .crashWarm)))
    {c : Ctx} {i : Instr} (hi : code.instr ((preState u₀ tr (k + 1)).ctl c).pc = some i) :
    i.flow.2.1 = [] ∧ i.flow.2.2.2 = [] := by
  have hpc : ((preState u₀ tr (k + 1)).ctl c).pc = code.entry c := by
    rcases hk with hk | hk
    · exact ((htr.step_at hk).others_pc hr (fun _ _ _ _ _ _ _ h => nomatch h) c).2 (Or.inl rfl)
    · exact ((htr.step_at hk).others_pc hr (fun _ _ _ _ _ _ _ h => nomatch h) c).2 (Or.inr rfl)
  rw [hpc] at hi
  exact h.1.at_entry hi

/-- The timer device writes first. -/
theorem timer_writesFirst (bit : Nat) : (LibAB.Code.ofList (LibAB.timerProgram bit) fun _ => 0).WritesFirst :=
  writesFirst_of_ranges (W := [(0, 1, 18), (1, 2, 18), (7, 3, 18), (2, 6, 18), (6, 7, 18), (3, 13, 18), (4, 14, 18)])
    (K := [(0, 4, 18), (1, 5, 18)]) rfl rfl

/-- The question with a timeout writes first. -/
theorem retry_writesFirst (question wait : Nat) :
    (LibAB.Code.ofList (retryProgram question wait) fun _ => 0).WritesFirst :=
  writesFirst_of_ranges (W := [(0, 1, 15), (1, 2, 15), (5, 3, 15), (2, 5, 15), (3, 8, 9), (4, 10, 12)]) (K := []) rfl rfl

/-- Where the address translation of a device writes its number registers, with the address after the write. -/
def translationWritten : List (Reg × Nat × Nat) :=
  [(0, 1, 59), (1, 2, 59), (2, 3, 59), (3, 4, 59), (4, 5, 59), (6, 10, 59), (10, 13, 59), (7, 14, 59), (16, 15, 59),
    (17, 16, 59), (13, 19, 25), (12, 27, 31), (11, 35, 37), (11, 38, 41), (18, 46, 59), (19, 47, 59), (20, 50, 59),
    (22, 52, 59), (23, 53, 59), (24, 54, 59)]

/-- And its handle registers. -/
def translationPicked : List (Reg × Nat × Nat) := [(0, 6, 59), (1, 7, 59), (2, 8, 59), (4, 9, 59), (3, 32, 41)]

theorem translation_fits₁ (ts ps : Nat) :
    rangesFit (LibAB.translationProgram ts ps) translationWritten translationPicked 0 15 = true := rfl

theorem translation_fits₂ (ts ps : Nat) :
    rangesFit (LibAB.translationProgram ts ps) translationWritten translationPicked 15 15 = true := rfl

theorem translation_fits₃ (ts ps : Nat) :
    rangesFit (LibAB.translationProgram ts ps) translationWritten translationPicked 30 15 = true := rfl

theorem translation_fits₄ (ts ps : Nat) :
    rangesFit (LibAB.translationProgram ts ps) translationWritten translationPicked 45 14 = true := rfl

/-- The address translation of a device writes first, also straight on past the jumps of its loop. -/
theorem translation_writesFirst (tableSize pageSize : Nat) :
    (LibAB.Code.ofList (LibAB.translationProgram tableSize pageSize) fun _ => 0).WritesFirst := by
  have h1 := rangesFit.append (lo := 0) (translation_fits₁ tableSize pageSize) (translation_fits₂ tableSize pageSize)
  have h2 := rangesFit.append (lo := 0) (a := 30) h1 (translation_fits₃ tableSize pageSize)
  have h3 := rangesFit.append (lo := 0) (a := 45) h2 (translation_fits₄ tableSize pageSize)
  have hl : (LibAB.translationProgram tableSize pageSize).length = 59 := rfl
  refine writesFirst_of_ranges (W := translationWritten) (K := translationPicked) rfl ?_
  rw [hl]
  exact h3

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {E : Execution → Prop} {code : Code} {hw : Hw} {outside : Ctx → Bool} {level chan : Nat → Nat} {x : Execution}
  {c : Ctx}

theorem Silent.goes_on {f : Nat → Nat → Nat} {n : Nat} {t t' : TCtl} {i : Instr} (h : Silent x f c n t i t') :
    t'.pc ∈ i.succs t.pc ∨ t'.pc = t.pc + 1 := by
  cases h <;> first
    | exact Or.inr rfl
    | exact Or.inl List.mem_cons_self

theorem Emits.goes_on {dur : Instr → Nat} {n : Nat} {t t' : TCtl} {i : Instr} {e : Ev}
    (h : Emits x hw dur c n t i e t') : (t'.pc ∈ i.succs t.pc ∨ t'.pc = t.pc + 1) ∨ t'.pc = t.pc := by
  cases h <;> first
    | exact Or.inl (Or.inr rfl)
    | exact Or.inl (Or.inr (congrArg (· + 1) TCtl.found_pc))
    | exact Or.inr rfl

/-- No crash among these events. -/
def NoCrash (evs : List (Nat × Ev)) : Prop := ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm

/-- On the way of a context to the control `u` before the events `rest`, it executed an instruction of the kind `P`, and
    no crash came since. -/
def WroteOnWay (x : Execution) (code : Code) (hw : Hw) (outside : Ctx → Bool) (c : Ctx) (u : TCtl) (sh' : Shadow Nat)
    (rest : List (Nat × Ev)) (P : Instr → Prop) : Prop :=
  ∃ t sh pre i, ShadowVisits x code hw outside c t sh (pre ++ rest) u sh' rest ∧ code.instr t.pc = some i ∧ P i ∧
    NoCrash pre

theorem NoCrash.cons {p : Nat × Ev} {evs : List (Nat × Ev)} (h : NoCrash evs) (h1 : p.2 ≠ .crash)
    (h2 : p.2 ≠ .crashWarm) : NoCrash (p :: evs) := fun q hq =>
  (List.mem_cons.mp hq).elim (fun h => h ▸ ⟨h1, h2⟩) (h q)

/-- Wherever a context stands on B, its address is reached with some registers not written, and each other one was
    written on the way since the last crash, or before the visits began. -/
theorem unwritten_visits (hf : hw.cpuFaults = false) {t u : TCtl} {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)}
    (h : ShadowVisits x code hw outside c t sh evs u sh' rest) : ∀ {D K : Reg → Prop}, code.Unwritten D K t.pc →
    ∃ D' K', code.Unwritten D' K' u.pc ∧
      (∀ r, ¬ D' r → (¬ D r ∧ ∃ pre, evs = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ i.flow.1) ∧
      ∀ q, ¬ K' q → (¬ K q ∧ ∃ pre, evs = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => q ∈ i.flow.2.2.1 := by
  have habs : hw.cpuFaults = true → False := fun h => by rw [hf] at h; cases h
  have pass : ∀ {evs evs' rest : List (Nat × Ev)} {u : TCtl} {sh' : Shadow Nat} {D D' : Reg → Prop}
      {f : Instr → List Reg} (p : Nat × Ev), evs' = p :: evs → p.2 ≠ .crash → p.2 ≠ .crashWarm →
      (∀ r, ¬ D' r → (¬ D r ∧ ∃ pre, evs = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ f i) →
      ∀ r, ¬ D' r → (¬ D r ∧ ∃ pre, evs' = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ f i := by
    rintro evs evs' rest u sh' D D' f p rfl h1 h2 h r hr
    rcases h r hr with ⟨hd, pre, rfl, hn⟩ | h
    · exact Or.inl ⟨hd, p :: pre, rfl, hn.cons h1 h2⟩
    · exact Or.inr h
  have wrote : ∀ {t u : TCtl} {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)} {D D' : Reg → Prop} {i : Instr}
      {f : Instr → List Reg}, ShadowVisits x code hw outside c t sh evs u sh' rest → code.instr t.pc = some i →
      (∀ r, ¬ D' r → (¬ (D r ∧ r ∉ f i) ∧ ∃ pre, evs = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ f i) →
      ∀ r, ¬ D' r → (¬ D r ∧ ∃ pre, evs = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ f i := by
    intro t u sh sh' evs rest D D' i f hv hi h r hr
    rcases h r hr with ⟨hd, pre, rfl, hn⟩ | h
    · by_cases hw : r ∈ f i
      · exact Or.inr ⟨t, sh, pre, i, hv, hi, hw, hn⟩
      · exact Or.inl ⟨fun h => hd ⟨h, hw⟩, pre, rfl, hn⟩
    · exact Or.inr h
  have start : ∀ {evs evs' rest : List (Nat × Ev)} {u : TCtl} {sh' : Shadow Nat} {D D' : Reg → Prop}
      {f : Instr → List Reg},
      (∀ r, ¬ D' r → (¬ True ∧ ∃ pre, evs = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ f i) →
      ∀ r, ¬ D' r → (¬ D r ∧ ∃ pre, evs' = pre ++ rest ∧ NoCrash pre) ∨
        WroteOnWay x code hw outside c u sh' rest fun i => r ∈ f i :=
    fun h r hr => Or.inr ((h r hr).resolve_left fun h => h.1 trivial)
  have entry : ∀ {t0 : TCtl}, RestartTCtlOk code c t0 → t0.pc = code.entry c := fun h =>
    h.elim (fun h => h.1) fun h => h ▸ rfl
  induction h with
  | here =>
    exact fun hu => ⟨_, _, hu, fun r h => Or.inl ⟨h, [], rfl, fun _ h => by cases h⟩,
      fun r h => Or.inl ⟨h, [], rfl, fun _ h => by cases h⟩⟩
  | silent dm w hn hi hs hd hx hv ih =>
    intro D K hu
    obtain ⟨D', K', h1, h2, h3⟩ := ih (.next hu hi hs.goes_on)
    exact ⟨D', K', h1, wrote (.silent dm w hn hi hs hd hx hv) hi h2, wrote (.silent dm w hn hi hs hd hx hv) hi h3⟩
  | emit dm w hn hi hs hd hx hv ih =>
    intro D K hu
    have hne : ∀ {ins : Instr} {e : Ev} {dur : Instr → Nat} {i : Nat} {t t' : TCtl}, Emits x hw dur c i t ins e t' →
        e ≠ .crash ∧ e ≠ .crashWarm := fun h => by
      cases h <;> exact ⟨fun h => (by cases h), fun h => by cases h⟩
    rcases hs.goes_on with hg | hg
    · obtain ⟨D', K', h1, h2, h3⟩ := ih (.next hu hi hg)
      exact ⟨D', K', h1, wrote (.emit dm w hn hi hs hd hx hv) hi (pass _ rfl (hne hs).1 (hne hs).2 h2),
        wrote (.emit dm w hn hi hs hd hx hv) hi (pass _ rfl (hne hs).1 (hne hs).2 h3)⟩
    · obtain ⟨D', K', h1, h2, h3⟩ := ih (D := D) (K := K) (by rw [show _ = _ from hg]; exact hu)
      exact ⟨D', K', h1, pass _ rfl (hne hs).1 (hne hs).2 h2, pass _ rfl (hne hs).1 (hne hs).2 h3⟩
  | tick _ _ _ ih | touch _ _ _ ih | spec _ _ _ _ _ _ ih | answer _ ih =>
    intro D K hu
    obtain ⟨D', K', h1, h2, h3⟩ := ih hu
    exact ⟨D', K', h1, pass _ rfl (fun h => nomatch h) (fun h => nomatch h) h2,
      pass _ rfl (fun h => nomatch h) (fun h => nomatch h) h3⟩
  | crash _ h0 _ ih | stopCrash _ _ _ _ _ _ h0 _ ih =>
    intro D K hu
    obtain ⟨D', K', h1, h2, h3⟩ := ih (D := fun _ => True) (K := fun _ => True) (by rw [entry h0]; exact .entry c)
    exact ⟨D', K', h1, start h2, start h3⟩
  | glitch h => exact (habs h).elim
  | glitchPc h => exact (habs h).elim

/-- On B too, what an instruction reads its context wrote itself since the last crash. -/
theorem _root_.Gabbro.Core.Ref.Code.WritesFirst.read_writtenB (h : code.WritesFirst) (hf : hw.cpuFaults = false)
    {t0 u : TCtl} {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)} (h0 : RestartTCtlOk code c t0)
    (hv : ShadowVisits x code hw outside c t0 sh evs u sh' rest) {i : Instr} (hi : code.instr u.pc = some i) :
    (∀ r ∈ i.flow.2.1, WroteOnWay x code hw outside c u sh' rest fun i => r ∈ i.flow.1) ∧
      ∀ q ∈ i.flow.2.2.2, WroteOnWay x code hw outside c u sh' rest fun i => q ∈ i.flow.2.2.1 := by
  have he : t0.pc = code.entry c := h0.elim (fun h => h.1) fun h => h ▸ rfl
  obtain ⟨D, K, hu, hD, hK⟩ := unwritten_visits hf hv (D := fun _ => True) (K := fun _ => True)
    (by rw [he]; exact .entry c)
  obtain ⟨h1, h2⟩ := h _ _ _ _ hu hi
  exact ⟨fun r hr => (hD r (h1 r hr)).resolve_left fun h => h.1 trivial,
    fun q hq => (hK q (h2 q hq)).resolve_left fun h => h.1 trivial⟩

/-- The first instruction of a context, at its start and after a crash, reads no register: the flow leg of B refuses
    the text otherwise, whether the instruction emits an event or runs silently. -/
theorem FlowsKeptB.reads_none_at_start (h : FlowsKeptB E code hw outside level chan) {t0 : TCtl}
    (h0 : RestartTCtlOk code c t0) {i : Instr} (hi : code.instr t0.pc = some i) :
    i.flow.2.1 = [] ∧ i.flow.2.2.2 = [] :=
  h.1.at_entry ((h0.elim (fun h => h.1) fun h => h ▸ rfl : t0.pc = code.entry c) ▸ hi)

end Gabbro.Core.Axiomatic
