module

public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlow

/-
  The flow leg over whole runs for clean polling code (`ClockFlow`), and the two programs it is for: the timer device,
  which branches on the clock and then raises its line, and a question asked again after a timeout.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step a trace takes at place `k`, from the state before it to the state after it. -/
theorem Trace.step_at {step : CSys → Option CEv → CSys → Prop} {u₀ : CSys} {tr : List (Option CEv × CSys)}
    (h : Trace step u₀ tr) : ∀ {k : Nat} {e : Option CEv}, (tr[k]?).map Prod.fst = some e →
      step (preState u₀ tr k) e (preState u₀ tr (k + 1)) := by
  induction h with
  | nil u => intro k e hk; cases hk
  | @cons u v e₀ tr hs ht ih =>
    intro k e hk
    cases k with
    | zero =>
      obtain rfl : e₀ = e := Option.some.inj hk
      exact hs
    | succ k =>
      have hk' : (tr[k]?).map Prod.fst = some e := hk
      obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp hk'
      have h1 : preState u ((e₀, v) :: tr) (k + 1) = preState v tr k := by
        cases k with
        | zero => rfl
        | succ j =>
          have hj : j < tr.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hp).1
          change ((tr[j]?).map Prod.snd).getD _ = ((tr[j]?).map Prod.snd).getD _
          rw [List.getElem?_eq_getElem hj]
          rfl
      have h2 : preState u ((e₀, v) :: tr) (k + 1 + 1) = preState v tr (k + 1) := by
        change ((tr[k]?).map Prod.snd).getD _ = ((tr[k]?).map Prod.snd).getD _
        rw [hp]
        rfl
      rw [h1, h2]
      exact ih hk'

/-- The rows without which a fault, an undeclared party or a restore sets a register to anything. -/
structure SoundRegs (hw : Hw) : Prop where
  cpu : hw.cpuFaults = false
  stable : hw.stableHw = true
  undeclared : hw.noUndeclaredAccess = true
  restore : hw.noRestore = true

/-- What no context does leaves its controls as they were, or at an entry. -/
theorem CStep.others {code : Code} {decl : Decl} {hw : Hw} {U : Prop} {W K : Nat → List Reg}
    (hcl : Clean code W K)
    (hr : SoundRegs hw) {u u' : CSys} {e : Option CEv} (hs : CStep code decl hw u e u')
    (hne : ∀ c r v d cell w rd, e ≠ some (.act c r v d cell w rd)) (hl : ∀ c, PublicCtl U W K (u.ctl c)) :
    ∀ c, PublicCtl U W K (u'.ctl c) := by
  have habs : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases hs with
  | act => exact absurd rfl (hne _ _ _ _ _ _ _)
  | @env r ctl' _ hc =>
    intro c
    by_cases h : r = .crash ∨ r = .crashWarm
    · exact hcl.entry_public (hc.1 h c)
    · have h2 := hc.2 ⟨fun he => h (Or.inl he), fun he => h (Or.inr he)⟩
      change PublicCtl U W K (ctl' c)
      rw [h2]
      cases r with
      | crash => exact absurd (Or.inl rfl) h
      | crashWarm => exact absurd (Or.inr rfl) h
      | resetDev d =>
        change PublicCtl U W K (if c = d then Ctl.init code d else u.ctl c)
        split
        · exact hcl.entry_public (Or.inr rfl)
        · exact hl c
      | _ => exact hl c
  | glitch _ h => exact (h.elim (fun h => habs h hr.cpu) (habs hr.stable)).elim
  | glitchPc _ h => exact (h.elim (fun h => habs h hr.cpu) (habs hr.stable)).elim
  | undSet _ h => exact (habs hr.undeclared h).elim
  | restore h => exact (habs hr.restore h).elim
  | _ => exact hl

/-- What no context does leaves a control where it was, or at the entry, and a crash leaves it at the entry. -/
theorem CStep.others_pc {code : Code} {decl : Decl} {hw : Hw} (hr : SoundRegs hw) {u u' : CSys} {e : Option CEv}
    (hs : CStep code decl hw u e u') (hne : ∀ c r v d cell w rd, e ≠ some (.act c r v d cell w rd)) (c : Ctx) :
    (u'.ctl c = u.ctl c ∨ (u'.ctl c).pc = code.entry c) ∧
      (e = some (.env .crash) ∨ e = some (.env .crashWarm) → (u'.ctl c).pc = code.entry c) := by
  have habs : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases hs with
  | act => exact absurd rfl (hne _ _ _ _ _ _ _)
  | @env r ctl' _ hc =>
    have hx : r = .crash ∨ r = .crashWarm → (ctl' c).pc = code.entry c := fun h => by
      rcases hc.1 h c with h | h
      · exact h.1
      · rw [h]; rfl
    refine ⟨?_, fun h => hx (h.imp (fun h => by injection h with h; injection h)
      fun h => by injection h with h; injection h)⟩
    by_cases h : r = .crash ∨ r = .crashWarm
    · exact Or.inr (hx h)
    · have h2 := hc.2 ⟨fun he => h (Or.inl he), fun he => h (Or.inr he)⟩
      change ctl' c = u.ctl c ∨ (ctl' c).pc = code.entry c
      rw [h2]
      cases r with
      | resetDev d =>
        change (if c = d then Ctl.init code d else u.ctl c) = _ ∨
          (if c = d then Ctl.init code d else u.ctl c).pc = _
        split
        · next hd => subst hd; exact Or.inr rfl
        · exact Or.inl rfl
      | crash => exact absurd (Or.inl rfl) h
      | crashWarm => exact absurd (Or.inr rfl) h
      | _ => exact Or.inl rfl
  | glitch _ h => exact (h.elim (fun h => habs h hr.cpu) (habs hr.stable)).elim
  | glitchPc _ h => exact (h.elim (fun h => habs h hr.cpu) (habs hr.stable)).elim
  | undSet _ h => exact (habs hr.undeclared h).elim
  | restore h => exact (habs hr.restore h).elim
  | _ => exact ⟨Or.inl rfl, fun h => by rcases h with h | h <;> cases h⟩

/-- No register fault happens on hardware that has none. -/
theorem CStep.no_glitch {code : Code} {decl : Decl} {hw : Hw} (hr : SoundRegs hw) {u u' : CSys} {e : Option CEv}
    (hs : CStep code decl hw u e u') :
    (∀ c pc r v h, e ≠ some (.glitch c pc r v h)) ∧ ∀ c pc r v h npc, e ≠ some (.glitchPc c pc r v h npc) := by
  have habs : ¬ (hw.cpuFaults = true ∨ hw.stableHw = false) := by
    rw [hr.cpu, hr.stable]
    rintro (h | h) <;> cases h
  constructor
  · rintro c pc r v h rfl
    cases hs with
    | glitch _ h => exact habs h
  · rintro c pc r v h npc rfl
    cases hs with
    | glitchPc _ h => exact habs h

/-- On a run of clean polling code that meets only public data, every control and every shadow stays public. -/
theorem Clean.public_run {code : Code} {decl : Decl} {hw : Hw} {U : Prop} {W K : Nat → List Reg}
    (hcl : Clean code W K)
    (hU : U → code.Unread) (hr : SoundRegs hw) {u₀ : CSys} (h0 : ∀ c, PublicCtl U W K (u₀.ctl c)) (he0 : ∀ c, (u₀.ctl c).pc = code.entry c)
    {tr : List (Option CEv × CSys)}
    (htr : Trace (CStep code decl hw) u₀ tr)
    (hpub : ∀ k c r v d cell w rd i, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
      code.instr ((preState u₀ tr k).ctl c).pc = some i → PublicAt U hw (preState u₀ tr k) c i) :
    ∀ k, k ≤ tr.length → ∀ c, PublicCtl U W K ((preState u₀ tr k).ctl c) ∧
      PublicShadow (W ((preState u₀ tr k).ctl c).pc) (K ((preState u₀ tr k).ctl c).pc) (shadowOf code u₀ tr k c)
  | 0, _, c => ⟨h0 c, by
      change PublicShadow (W (u₀.ctl c).pc) (K (u₀.ctl c).pc) (Shadow.start _ _)
      rw [he0 c, (hcl.entry c).1, (hcl.entry c).2]
      exact .start _ _⟩
  | k + 1, hk, c => by
    have ih := hcl.public_run hU hr h0 he0 htr hpub k (Nat.le_of_succ_le hk)
    obtain ⟨e, he⟩ : ∃ e, (tr[k]?).map Prod.fst = some e := by
      rw [List.getElem?_eq_getElem hk]
      exact ⟨_, rfl⟩
    have hs := htr.step_at he
    have hcong : ∀ {sh : Shadow Ans}, sh.ctl = (shadowOf code u₀ tr k c).ctl → sh.lab = (shadowOf code u₀ tr k c).lab →
        sh.capLab = (shadowOf code u₀ tr k c).capLab → sh.msgLab = (shadowOf code u₀ tr k c).msgLab →
        sh.course = (shadowOf code u₀ tr k c).course →
        PublicShadow (W ((preState u₀ tr k).ctl c).pc) (K ((preState u₀ tr k).ctl c).pc) sh := (ih c).2.congr
    by_cases hact : ∃ c r v d cell w rd, e = some (.act c r v d cell w rd)
    · obtain ⟨c', r, v, d, cell, w, rd, rfl⟩ := hact
      have hp := hpub k c' r v d cell w rd
      obtain ⟨i, hi, hle, hoth⟩ := hs.leaves hcl hU (ih c').1 fun i hi => hp i he hi
      by_cases hc : c' = c
      · subst hc
        refine ⟨hle.public hcl hi (ih c').1, ?_⟩
        have hpi := hcl.polls _ _ hi
        have hrd := hcl.reads _ _ hi
        have hwr := hcl.writes _ _ hi _ hle.pc
        rw [shadowOf, he]
        simp only [if_pos, hi]
        cases i with
        | send =>
          exact (ih c').2.step hpi hrd hwr (fun q hq => (hle.lab q).1 hq) (fun q hq => (hle.capLab q).1 hq)
        | const | arith | jump | branch | pick | load | store | swap | clock | fence | ask | take | msgPresent
        | msgPayload | stop =>
          exact (ih c').2.step rfl hrd hwr (fun q hq => (hle.lab q).1 hq) (fun q hq => (hle.capLab q).1 hq)
        | _ => cases hpi
      · rw [hoth c (Ne.symm hc)]
        refine ⟨(ih c).1, ?_⟩
        rw [shadowOf, he]
        simp only [if_neg hc, hi]
        cases r with
        | none => exact (ih c).2
        | some st => exact hcong rfl rfl rfl rfl rfl
    · refine ⟨hs.others hcl hr (fun c r v d cell w rd hh => hact ⟨c, r, v, d, cell, w, rd, hh⟩) (fun c => (ih c).1) c, ?_⟩
      have hmv := hs.others_pc hr (fun c r v d cell w rd hh => hact ⟨c, r, v, d, cell, w, rd, hh⟩) c
      have out : ∀ {sh : Shadow Ans}, sh.ctl = (shadowOf code u₀ tr k c).ctl →
          sh.lab = (shadowOf code u₀ tr k c).lab → sh.capLab = (shadowOf code u₀ tr k c).capLab →
          sh.msgLab = (shadowOf code u₀ tr k c).msgLab → sh.course = (shadowOf code u₀ tr k c).course →
          PublicShadow (W ((preState u₀ tr (k + 1)).ctl c).pc) (K ((preState u₀ tr (k + 1)).ctl c).pc) sh := by
        intro sh h1 h2 h3 h4 h5
        rcases hmv.1 with h | h
        · rw [h]; exact (ih c).2.congr h1 h2 h3 h4 h5
        · rw [h, (hcl.entry c).1, (hcl.entry c).2]; exact (ih c).2.unread.congr h1 h2 h3 h4 h5
      have hent : ∀ {l : Ctl} {sh : Shadow Ans}, l.pc = code.entry c → PublicShadow [] [] sh →
          PublicShadow (W l.pc) (K l.pc) sh := fun h hsh => by
        rw [h, (hcl.entry c).1, (hcl.entry c).2]
        exact hsh
      have hg := hs.no_glitch hr
      rw [shadowOf, he]
      cases e with
      | none => exact out rfl rfl rfl rfl rfl
      | some e =>
        cases e with
        | act => exact absurd ⟨_, _, _, _, _, _, _, rfl⟩ hact
        | glitch => exact absurd rfl (hg.1 _ _ _ _ _)
        | glitchPc => exact absurd rfl (hg.2 _ _ _ _ _ _)
        | env r =>
          cases r with
          | crash => exact hent (hmv.2 (Or.inl rfl)) ((PublicShadow.start _ _).congr rfl rfl rfl rfl rfl)
          | crashWarm => exact hent (hmv.2 (Or.inr rfl)) ((PublicShadow.start _ _).congr rfl rfl rfl rfl rfl)
          | _ => exact out rfl rfl rfl rfl rfl
        | _ => exact out rfl rfl rfl rfl rfl

/-- The flow leg of A holds of clean polling code that writes every register before it reads it and meets only public
    data, whatever it branches on: the clock is public to a reader without secrets, and whether an answer came is public
    whatever the answer's label, so the answers may be secret where the code does not read them. -/
theorem Clean.flowsKept {code : Code} {decl : Decl} {hw : Hw} {U : Prop} {W K : Nat → List Reg}
    (hcl : Clean code W K)
    (hU : U → code.Unread) (hf : code.WritesFirst) (hr : SoundRegs hw) {u₀ : CSys} (h0 : AdmissibleCtl code u₀.ctl) (level chan : Nat → Nat)
    (hpub : ∀ tr, Trace (CStep code decl hw) u₀ tr → ∀ k c r v d cell w rd i,
      (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
      code.instr ((preState u₀ tr k).ctl c).pc = some i → PublicAt U hw (preState u₀ tr k) c i) :
    FlowsKept (CStep code decl hw) code level chan u₀ := by
  refine ⟨hf, fun tr htr k c r v d cell w rd i he hi => ?_⟩
  have hk : k ≤ tr.length := by
    obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp he
    exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hp).1
  have hsh := ((hcl.public_run hU hr (fun c => hcl.entry_public (Or.inl (h0 c))) (fun c => (h0 c).1) htr (hpub tr htr) k hk c).2).at
    ((preState u₀ tr k).ctl c).pc
  have hin := hsh.inLab i (hcl.reads _ _ hi)
  have hctl : ((shadowOf code u₀ tr k c).at ((preState u₀ tr k).ctl c).pc).ctlLab = 0 :=
    foldl_or_zero Prod.fst _ hsh.ctl
  have hfl : ∀ {a b : Nat}, a = 0 → Flows a b := fun {a b} ha => by
    change a &&& b = a
    rw [ha]
    exact Nat.zero_and b
  have hpi := hcl.polls _ _ hi
  cases i with
  | send qid payload label ch released auth =>
    refine hfl (or_zero (or_zero (or_zero (beq_iff_eq.mp hpi) (hsh.lab qid ((hcl.reads _ _ hi).1 qid List.mem_cons_self))) ?_) hctl)
    split
    · rfl
    · exact hsh.lab payload ((hcl.reads _ _ hi).1 payload (List.mem_cons_of_mem qid List.mem_cons_self))
  | store => exact ⟨hfl hin, Or.inl hctl⟩
  | swap => exact ⟨hfl hin, Or.inl hctl⟩
  | ask | stop => exact or_zero hsh.course hin
  | const | arith | jump | branch | pick | load | clock | fence | take | msgPresent | msgPayload => trivial
  | _ => cases hpi

/-- What such code stores, it stores as public data, so the store legs hold of it at every cell. -/
theorem Clean.stores_public {code : Code} {decl : Decl} {hw : Hw} {U : Prop} {W K : Nat → List Reg}
    (hcl : Clean code W K)
    {u u' : CSys} {c c' : Ctx} {via : Cap} {ev : Event} {a : Option Msg} {dur : Nat} {v : Bool} {d cell w : Nat}
    {rd : Bool} (hs : CStep code decl hw u (some (.act c (some (.access c' via ev a dur)) v d cell w rd)) u')
    (hl : PublicCtl U W K (u.ctl c)) : Flows ev.label (cellLabel u.ref via) := by
  have hz : ev.label = 0 := by
    cases hs with
    | act _ _ _ _ hi he =>
      have hr := hcl.reads _ _ hi
      have hctl : ((u.ctl c).atJoin code).ctlLab = 0 :=
        foldl_or_zero Prod.fst _ fun e h => hl.ctl e (List.mem_filter.mp h).1
      cases he with
      | load => rfl
      | store k off x =>
        exact joinLabel_zero (joinLabel_zero
          (hl.lab x (hr.1 x (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))
          (Width.label_zero fun r h => hl.lab r (hr.1 r (List.mem_append_left _ (List.mem_append_left _ h)))))
          (joinLabel_zero (hl.capLab k (hr.2 k List.mem_cons_self)) hctl)
      | swap r k off x =>
        exact joinLabel_zero (joinLabel_zero (hl.lab x (hr.1 x (List.mem_append_right _ List.mem_cons_self)))
          (Width.label_zero fun r h => hl.lab r (hr.1 r (List.mem_append_left _ h))))
          (joinLabel_zero (hl.capLab k (hr.2 k List.mem_cons_self)) hctl)
  change ev.label &&& _ = ev.label
  rw [hz]
  exact Nat.zero_and _

/-- A table of written registers that fits a listed program, checked entry by entry. -/
def cleanTable (is : List Instr) (W K : List (List Reg)) : Bool :=
  W.headD [] == [] && K.headD [] == [] && (List.range is.length).all fun pc => match is[pc]? with
    | none => true
    | some i => i.polls && i.flow.2.1.all (fun r => (W.getD pc []).contains r) &&
        i.flow.2.2.2.all (fun k => (K.getD pc []).contains k) && (i.goes pc).all fun t =>
          (W.getD t []).all (fun r => i.flow.1.contains r || (W.getD pc []).contains r) &&
          (K.getD t []).all (fun k => i.flow.2.2.1.contains k || (K.getD pc []).contains k)

theorem clean_of_table {is : List Instr} {W K : List (List Reg)} (h : cleanTable is W K = true) :
    Clean (LibAB.Code.ofList is fun _ => 0) (fun pc => W.getD pc []) fun pc => K.getD pc [] := by
  unfold cleanTable at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hW, hK⟩, h⟩ := h
  have hat : ∀ pc i, is[pc]? = some i → i.polls = true ∧ (∀ r ∈ i.flow.2.1, r ∈ W.getD pc []) ∧
      (∀ k ∈ i.flow.2.2.2, k ∈ K.getD pc []) ∧ ∀ t ∈ i.goes pc,
        (∀ r ∈ W.getD t [], r ∈ i.flow.1 ∨ r ∈ W.getD pc []) ∧ ∀ k ∈ K.getD t [], k ∈ i.flow.2.2.1 ∨ k ∈ K.getD pc [] := by
    intro pc i hi
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have h1 := List.all_eq_true.mp h pc (List.mem_range.mpr hlt)
    rw [hi] at h1
    simpa only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, and_assoc] using h1
  refine ⟨fun c => ⟨?_, ?_⟩, fun pc i hi => (hat pc i hi).1, fun pc i hi => ⟨(hat pc i hi).2.1, (hat pc i hi).2.2.1⟩,
    fun pc i hi => (hat pc i hi).2.2.2⟩
  · cases W with
    | nil => rfl
    | cons a as => exact beq_iff_eq.mp hW
  · cases K with
    | nil => rfl
    | cons a as => exact beq_iff_eq.mp hK

/-- The timer device reads the clock, branches on it and raises its line, and is clean. -/
theorem timer_clean (bit : Nat) : ∃ W K, Clean (LibAB.Code.ofList (LibAB.timerProgram bit) fun _ => 0) W K :=
  ⟨_, _, clean_of_table (W := [[], [0], [0, 1], [0, 1, 7], [0, 1, 7], [0, 1, 7], [0, 1, 2, 7], [0, 1, 2, 6, 7],
      [0, 1, 2, 7], [0, 1, 6, 7], [0, 1, 2, 7], [0, 1, 2, 7], [0, 1, 2, 7], [0, 1, 2, 3, 7], [0, 1, 2, 4, 7], [0, 1, 7],
      [0, 1, 2, 7], [0, 1, 2, 7]])
    (K := [[], [], [], [], [0], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1], [0, 1],
      [0, 1], [0, 1], [0, 1]]) rfl⟩

/-- A question with a timeout: it is asked, its answer awaited until the clock passes the deadline `wait` after the
    asking, and then the next question is asked. -/
def retryProgram (question wait : Nat) : List Instr :=
  [ .const 0 question, .const 1 wait, .const 5 1,
    .ask 0, .clock 2, .arith .add 2 2 1,
    .take 0 0, .msgPresent 3 0, .branch 3 14,
    .clock 4, .arith .lt 4 4 2, .branch 4 6,
    .arith .add 0 0 5, .jump 3,
    .jump 14 ]

/-- It is clean too, so a retry after a timeout passes the flow leg. -/
theorem retry_clean (question wait : Nat) : ∃ W K, Clean (LibAB.Code.ofList (retryProgram question wait) fun _ => 0) W K :=
  ⟨_, _, clean_of_table (W := [[], [0], [0, 1], [0, 1, 5], [0, 1, 5], [0, 1, 2, 5], [0, 1, 2, 5], [0, 1, 2, 5],
      [0, 1, 2, 3, 5], [0, 1, 2, 5], [0, 1, 2, 4, 5], [0, 1, 2, 4, 5], [0, 1, 5], [0, 1, 5], []]) (K := []) rfl⟩

end Gabbro.Core.Ref
