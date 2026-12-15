module

public import Core.Trusted.Proofs.AB.Sim.Values

/-
  A step of a context of A that records a step, other than a stop, is a step of B that emits the reading of
  that step, with agreeing controls after it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Removing repeated elements commutes with an injective map. -/
theorem distinct_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, distinct (l.map f) = (distinct l).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hm : (f a ∈ l.map f) ↔ a ∈ l := by
      constructor
      · intro h
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp h
        rw [← hf b a hab]
        exact hb
      · intro h
        exact List.mem_map.mpr ⟨a, h, rfl⟩
    show (if f a ∈ l.map f then _ else _) = List.map f (if a ∈ l then _ else _)
    by_cases ha : a ∈ l
    · rw [if_pos (hm.mpr ha), if_pos ha, ih]
    · rw [if_neg (fun h => ha (hm.mp h)), if_neg ha, ih]
      rfl

/-- Removing repeated handles commutes with reading caps as handles. -/
theorem distinct_map_toHandle (l : List Cap) : distinct (l.map toHandle) = (distinct l).map toHandle :=
  distinct_map_inj toHandle (fun a b h => by
    cases a
    cases b
    simp only [toHandle, Handle.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    rfl) l


theorem sim_emit {code : Code} {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    {evs pre : List Ev} {domB : Ctx → Nat} {τ w : Nat} {t : TCtl}
    (hx : Exec hw s c (l.atJoin code) d tl i (some r) l') (hd : d = hw.dur i w (ctlView l i)) (hstop : i ≠ .stop)
    (hrel : CtlRel evs c τ (l.atJoin code) (t.atJoin code.joinAt)) (E : EmitCtx s c evs pre domB dR τ)
    (hτ : evs[τ]? = some (readStep s pre r)) (hms : memorySafeAt s r) (hto : toctouFreeAt s r) (hch : cryptoHygienicAt s r)
    (htl : (Execution.ofList evs domB dR).timelineBefore τ = tl)
    {F : Nat → Nat}
    (hF : ∀ k c' d _rd, k < τ → (Execution.ofList evs domB dR).event k = some (.tick c' d _rd) →
      (Execution.ofList evs domB dR).DomainAt c' k (F k))
    (hel : (Execution.ofList evs domB dR).elapsedWith F (s.dom c) τ = s.elapsed (s.dom c)) :
    ∃ t', Emits (Execution.ofList evs domB dR) hw (fun ins => hw.dur ins w (ctlView l ins)) c τ (t.atJoin code.joinAt) i (readStep s pre r) t' ∧
      CtlRel evs c (τ + 1) l' t' := by
  subst hd
  have hctl : (l.atJoin code).ctlLab = (t.atJoin code.joinAt).ctlLab := hrel.ctlLab
  have hnc1 : ∀ k, τ ≤ k → k < τ + 1 → evs[k]? ≠ some .crash := by
    intro k h1 h2 he
    have hk : k = τ := by omega
    subst hk
    rw [hτ] at he
    have hr := readStep_crash_inv (Option.some.inj he)
    subst hr
    exact (exec_progStep hx : False)
  have hnext := hrel.next.mono (Nat.le_succ τ) hnc1
  cases hx with
  | alloc k size label kind purpose layout exec base hpos halign _ _ hbnd hdur =>
    refine ⟨_, ?_, (hrel.withCapLab k _ (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.alloc (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab]
    exact hE
  | allocFail k size label kind purpose layout exec hfail =>
    refine ⟨{ (t.atJoin code.joinAt) with cap := fun r => if r = k then noHandle else (t.atJoin code.joinAt).cap r, capLab := fun r => if r = k then joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab else (t.atJoin code.joinAt).capLab r, pc := (t.atJoin code.joinAt).pc + 1 }, ?_,
      (hrel.withCapLab k noCap (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocFail (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k size label kind purpose layout exec ?_
    · rw [← toCellKind_kindOf] at hE
      rw [hrel.reg, hrel.lab, hrel.ctlLab]
      exact hE
    · rcases hfail with h0 | hfail
      · exact Or.inl (by rw [← hrel.reg]; exact h0)
      · refine Or.inr ?_
        rintro ⟨base, halign, hle, hdisj, hfree, hdurB⟩
        apply hfail
        refine ⟨base, ?_, ?_, ?_, ?_, ?_⟩
        · intro h1 h2
          rw [hrel.reg] at h1 h2
          exact halign h1 h2
        · intro b cell hcell hne
          rw [hrel.reg]
          exact hdisj b cell.size cell.gen cell.state (by simp only [E.cells b, hcell, Option.map_some]) hne
        · intro cell hcell
          by_contra hne
          exact hfree cell.gen ⟨cell.size, cell.state, by simp only [E.cells base, hcell, Option.map_some], hne⟩
        · rw [hrel.reg]
          exact hle
        · intro b n hd
          rw [hrel.reg]
          exact hdurB b n (E.durEq.symm.trans hd)
  | allocS k st size label kind purpose layout exec base hpos halign _ _ hbnd hdur =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)).set st 1 (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocS (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg, hrel.lab, hrel.ctlLab]
    exact hE
  | allocSFail k st size label kind purpose layout exec hfail =>
    refine ⟨_, ?_, ((hrel.withCapLab k noCap (joinLabel ((l.atJoin code).lab size) (l.atJoin code).ctlLab)).set st 0 (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocSFail (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st size label kind purpose layout exec ?_
    · rw [← toCellKind_kindOf] at hE
      rw [hrel.reg, hrel.lab, hrel.ctlLab]
      exact hE
    · rcases hfail with h0 | hfail
      · exact Or.inl (by rw [← hrel.reg]; exact h0)
      · refine Or.inr ?_
        rintro ⟨base, halign, hle, hdisj, hfree, hdurB⟩
        apply hfail
        refine ⟨base, ?_, ?_, ?_, ?_, ?_⟩
        · intro h1 h2
          rw [hrel.reg] at h1 h2
          exact halign h1 h2
        · intro b cell hcell hne
          rw [hrel.reg]
          exact hdisj b cell.size cell.gen cell.state (by simp only [E.cells b, hcell, Option.map_some]) hne
        · intro cell hcell
          by_contra hne
          exact hfree cell.gen ⟨cell.size, cell.state, by simp only [E.cells base, hcell, Option.map_some], hne⟩
        · rw [hrel.reg]
          exact hle
        · intro b n hd
          rw [hrel.reg]
          exact hdurB b n (E.durEq.symm.trans hd)
  | allocP k st pages label purpose base hpos halign _ _ hbnd hdur =>
    refine ⟨_, ?_, ((hrel.withCapLab k _ (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab)).set st 1
      (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocP (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) halign (by rw [← hrel.reg]; exact hbnd)
      (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
      (by rw [E.cells base]; cases hc : s.cells base <;> rfl)
    rw [hrel.reg, hrel.lab, hrel.ctlLab]
    exact hE
  | allocPFail k st pages label purpose hfail =>
    refine ⟨_, ?_, ((hrel.withCapLab k noCap (joinLabel ((l.atJoin code).lab pages) (l.atJoin code).ctlLab)).set st 0
      (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocPFail (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k st pages label purpose ?_
    · rw [hrel.reg, hrel.lab, hrel.ctlLab]
      exact hE
    · rcases hfail with h0 | hfail
      · exact Or.inl (by rw [← hrel.reg]; exact h0)
      · refine Or.inr ?_
        rintro ⟨base, halign, hle, hdisj, hfree, hdurB⟩
        apply hfail
        refine ⟨base, halign, ?_, ?_, ?_, ?_⟩
        · intro b cell hcell hne
          rw [hrel.reg]
          exact hdisj b cell.size cell.gen cell.state (by simp only [E.cells b, hcell, Option.map_some]) hne
        · intro cell hcell
          by_contra hne
          exact hfree cell.gen ⟨cell.size, cell.state, by simp only [E.cells base, hcell, Option.map_some], hne⟩
        · rw [hrel.reg]
          exact hle
        · intro b n hd
          rw [hrel.reg]
          exact hdurB b n (E.durEq.symm.trans hd)
  | free k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.free (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | load r k off order ty width =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen
    refine ⟨((t.atJoin code.joinAt).put r (s.word (l.addr k off)) (joinLabel (joinLabel (cellLabel s (l.cap k)) ((l.atJoin code).lab off)) (joinLabel ((l.atJoin code).capLab k) (l.atJoin code).ctlLab))).next, ?_,
      (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.load (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r k off order ty width (visibleUpdate s.durRegion pre (l.addr k off)) (s.word (l.addr k off))
      (cellLabel s (l.cap k)) (readValue_of E _)
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | store k off v order ty width auth =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.store (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k off v order ty width auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | swap r k off v order ty width =>
    have hloc : (t.atJoin code.joinAt).addr k off = ((l.atJoin code).addr k off) := by
      show wrapLoc (((t.atJoin code.joinAt).cap k).base + (t.atJoin code.joinAt).reg off) =
        wrapLoc (((l.atJoin code).cap k).loc + (l.atJoin code).reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen
    refine ⟨((t.atJoin code.joinAt).put r (s.word (l.addr k off)) (joinLabel (joinLabel (cellLabel s (l.cap k)) ((l.atJoin code).lab off)) (joinLabel ((l.atJoin code).capLab k) (l.atJoin code).ctlLab))).next, ?_,
      (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.swap (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r k off v order ty width (visibleUpdate s.durRegion pre (l.addr k off))
      (s.word (l.addr k off)) (cellLabel s (l.cap k)) (readValue_of E _)
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | fence order => exact ⟨_, Emits.fence order, hnext⟩
  | send qid payload label channel released auth =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.send (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) qid payload label channel released auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.lab, ← hrel.rel, ← hctl] at hE
    exact hE
  | ask qid =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.ask qid
  | grant k dst auth =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.grant (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k dst auth ((authMsg s c l auth).bind (answerIndex pre c)) (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.cap k] at hE
    exact hE
  | quarantine k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.quarantine (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | revoke k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.revoke (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | erase k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.erase (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | persist k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.persist (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | protect k =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.protect (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t.atJoin code.joinAt) k
    rw [← hrel.cap k] at hE
    exact hE
  | spawn r dom =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.spawn r dom
  | join r _ =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.join r
  | preempt r hne =>
    refine ⟨_, ?_, (hrel.set r (distinct (s.held (l.reg r))).length (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.preempt (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ) (t := t.atJoin code.joinAt) r (by rw [← hrel.reg]; exact hne.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.startedB (l.reg r) hne.2.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.endedB (l.reg r) hne.2.2.1)
      ⟨fun ll rk hl => hne.2.2.2.1 ll rk (by
        have hf : ((Execution.ofList evs domB dR).locksAt τ) ll = s.locks ll :=
          congrFun E.locksAt ll
        rw [← hf, hl, hrel.reg]),
       fun ll => by
        have hf := congrArg (fun p => p.1 ((t.atJoin code.joinAt).reg r) ll) E.ticketsAt
        rw [hf, ← hrel.reg]
        exact hne.2.2.2.2 ll⟩
    rw [← hrel.reg, ← hctl, E.held, distinct_map_toHandle, List.length_map] at hE
    exact hE
  | stop => exact absurd rfl hstop
  | switchDomain dom => exact ⟨_, Emits.switchDomain dom, hrel.cleared.mono (Nat.le_succ τ) hnc1⟩
  | clock r v hiv =>
    refine ⟨_, Emits.clock r v ⟨s.dom c, E.dom, fun hiso => by rw [htl]; exact hiv.2 hiso,
        fun hiso => ⟨F, hF, by rw [hel]; exact hiv.1 hiso⟩⟩, ?_⟩
    rw [← hctl]
    exact (hrel.set r v (joinLabel (1 <<< 64) (l.atJoin code).ctlLab)).next.mono (Nat.le_succ τ) hnc1
  | crypto key nonce purpose algo =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have halgo : authMsg s c l algo = none := hch.2.1
    have hreal : ∀ q, algo = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exfalso
      have hne : authMsg s c l (some q) ≠ none := by
        intro hcon
        cases hn : newestReceived s c (l.reg q) <;> simp only [authMsg, hn, Option.getD, reduceCtorEq] at hcon
      exact hne halgo
    cases nonce with
    | none =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
        (i := τ) (t := t.atJoin code.joinAt) key none purpose algo none ((authMsg s c l algo).bind (answerIndex pre c)) none
        (authIdx_take hrel E hτ rfl rfl algo hreal) rfl
      rw [← hrel.cap key] at hE
      exact hE
    | some nr =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
        (i := τ) (t := t.atJoin code.joinAt) key (some nr) purpose algo (some ((l.cap nr).loc, s.word (l.cap nr).loc))
        ((authMsg s c l algo).bind (answerIndex pre c))
        (visibleUpdate s.durRegion pre (l.cap nr).loc) (authIdx_take hrel E hτ rfl rfl algo hreal)
        ⟨congrArg Handle.base (hrel.cap nr), readsAt_of E _⟩
      rw [← hrel.cap key] at hE
      exact hE
  | mac r key data purpose =>
    refine ⟨_, ?_, (hrel.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (joinLabel (joinLabel ((l.atJoin code).lab data) ((l.atJoin code).capLab key)) (l.atJoin code).ctlLab)).next.mono
      (Nat.le_succ τ) hnc1⟩
    have hE := Emits.mac (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins))
      (c := c) (i := τ) (t := t.atJoin code.joinAt) r key data purpose
    rw [← hrel.cap key, ← hrel.reg, ← hrel.lab, ← hrel.capLab, ← hctl] at hE
    exact hE
  | wrap key dest =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.wrap (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) key dest
    rw [← hrel.cap key, ← hrel.cap dest] at hE
    exact hE
  | lock lk rank _ _ => exact ⟨_, Emits.lock lk rank, hnext⟩
  | lockWait lk rank _ => exact ⟨_, Emits.lockWait lk rank, hrel.mono (Nat.le_succ τ) hnc1⟩
  | unlock lk => exact ⟨_, Emits.unlock lk, hnext⟩
  | ctEq r a b =>
    obtain ⟨⟨_, ca, hca, _, hga⟩, ⟨_, cb, hcb, _, hgb⟩, _⟩ := hms
    have hla := hrel.cap a ▸ E.cl (l.cap a) ca hca hga
    have hlb := hrel.cap b ▸ E.cl (l.cap b) cb hcb hgb
    refine ⟨((t.atJoin code.joinAt).putRel r (if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0)
      (joinLabel (joinLabel (joinLabel (cellLabel s (l.cap a)) (cellLabel s (l.cap b)))
        (joinLabel ((l.atJoin code).capLab a) ((l.atJoin code).capLab b))) (l.atJoin code).ctlLab)).next, ?_,
      (hrel.setRel _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.ctEq (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r a b (s.word (l.cap a).loc) (s.word (l.cap b).loc) (cellLabel s (l.cap a))
      (cellLabel s (l.cap b)) _ _ hla hlb (by rw [← hrel.cap a]; exact readsAt_of E _) (by rw [← hrel.cap b]; exact readsAt_of E _)
    simp only [← hrel.cap a, ← hrel.cap b, ← hrel.capLab, ← hctl] at hE
    exact hE
  | mark p => exact ⟨_, Emits.mark p, hnext⟩
  | require p => exact ⟨_, Emits.require p, hnext⟩
  | assert r =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.assert (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) r
    rw [← hrel.reg] at hE
    exact hE
  | share k dst =>
    refine ⟨(t.atJoin code.joinAt).next, ?_, hnext⟩
    have hE := Emits.share (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t.atJoin code.joinAt) k dst
    rw [← hrel.cap k, ← hrel.reg] at hE
    exact hE

end Gabbro.Core.AB
