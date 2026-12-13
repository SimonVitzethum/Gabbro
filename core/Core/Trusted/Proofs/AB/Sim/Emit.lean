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


theorem sim_emit {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    {evs pre : List Ev} {domB : Ctx → Nat} {τ w : Nat} {t : TCtl}
    (hx : Exec hw s c l d tl i (some r) l') (hd : d = hw.dur i w (ctlView l i)) (hstop : i ≠ .stop)
    (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR τ)
    (hτ : evs[τ]? = some (readStep s pre r)) (hms : memorySafeAt s r) (hto : toctouFreeAt s r) (hch : cryptoHygienicAt s r)
    (htl : (Execution.ofList evs domB dR).timelineBefore τ = tl)
    {F : Nat → Nat}
    (hF : ∀ k c' d, k < τ → (Execution.ofList evs domB dR).event k = some (.tick c' d) →
      (Execution.ofList evs domB dR).DomainAt c' k (F k))
    (hel : (Execution.ofList evs domB dR).elapsedWith F (s.dom c) τ = s.elapsed (s.dom c)) :
    ∃ t', Emits (Execution.ofList evs domB dR) hw (fun ins => hw.dur ins w (ctlView l ins)) c τ t i (readStep s pre r) t' ∧
      CtlRel evs c (τ + 1) l' t' := by
  subst hd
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
    refine ⟨_, ?_, (hrel.withCap k _).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.alloc (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg]
    exact hE
  | allocFail k size label kind purpose layout exec hfail =>
    refine ⟨{ t with cap := fun r => if r = k then noHandle else t.cap r, pc := t.pc + 1 }, ?_,
      (hrel.withCap k noCap).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocFail (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k size label kind purpose layout exec ?_
    · rw [← toCellKind_kindOf] at hE
      rw [hrel.reg]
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
    refine ⟨_, ?_, ((hrel.withCap k _).set st 1 (1 <<< 64)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocS (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k st size label kind purpose layout exec base ((s.cells base).elim 0 fun cell => cell.gen + 1) (s.dom c)
      E.dom (by rw [← hrel.reg]; exact hpos) (by rw [← hrel.reg]; exact halign) (by rw [← hrel.reg]; exact hbnd) (fun b n h => by rw [← hrel.reg]; exact hdur b n (E.durEq.trans h))
    rw [← toCellKind_kindOf] at hE
    rw [hrel.reg]
    exact hE
  | allocSFail k st size label kind purpose layout exec hfail =>
    refine ⟨_, ?_, ((hrel.withCap k noCap).set st 0 (1 <<< 64)).mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.allocSFail (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k st size label kind purpose layout exec ?_
    · rw [← toCellKind_kindOf] at hE
      rw [hrel.reg]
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
  | free k =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.free (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | load r k off order ty width =>
    have hloc : t.addr k off = l.addr k off := by
      show wrapLoc ((t.cap k).base + t.reg off) = wrapLoc ((l.cap k).loc + l.reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen
    refine ⟨(t.put r (s.word (l.addr k off)) (joinLabel (cellLabel s (l.cap k)) (l.lab off))).next, ?_,
      (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.load (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) r k off order ty width (visibleUpdate s.durRegion pre (l.addr k off)) (s.word (l.addr k off))
      (cellLabel s (l.cap k)) (readValue_of E _)
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.lab] at hE
    exact hE
  | store k off v order ty width auth =>
    have hloc : t.addr k off = l.addr k off := by
      show wrapLoc ((t.cap k).base + t.reg off) = wrapLoc ((l.cap k).loc + l.reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    refine ⟨t.next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.store (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k off v order ty width auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab] at hE
    exact hE
  | swap r k off v order ty width =>
    have hloc : t.addr k off = l.addr k off := by
      show wrapLoc ((t.cap k).base + t.reg off) = wrapLoc ((l.cap k).loc + l.reg off)
      rw [← hrel.cap k, ← hrel.reg]
      rfl
    obtain ⟨⟨_, cell, hcell, _, hgen⟩, _⟩ := hms
    have hcl := hrel.cap k ▸ E.cl (l.cap k) cell hcell hgen
    refine ⟨(t.put r (s.word (l.addr k off)) (joinLabel (cellLabel s (l.cap k)) (l.lab off))).next, ?_,
      (hrel.set _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.swap (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) r k off v order ty width (visibleUpdate s.durRegion pre (l.addr k off))
      (s.word (l.addr k off)) (cellLabel s (l.cap k)) (readValue_of E _)
      (fun w hw => by have h := readsAt_of E (l.addr k off); rw [hw] at h; exact h.2.2.1) hcl
    rw [hloc, ← hrel.cap k, ← hrel.reg, ← hrel.lab] at hE
    exact hE
  | fence order => exact ⟨_, Emits.fence order, hnext⟩
  | send qid payload label channel released auth =>
    refine ⟨t.next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.send (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) qid payload label channel released auth ((authMsg s c l auth).bind (answerIndex pre c))
      (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.lab, ← hrel.rel] at hE
    exact hE
  | ask qid =>
    refine ⟨t.next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.ask qid
  | grant k dst auth =>
    refine ⟨t.next, ?_, hnext⟩
    have hreal : ∀ q, auth = some q → ∃ m, newestReceived s c (l.reg q) = some m := by
      intro q hq
      subst hq
      exact newestReceived_some_of rfl hto.1
    have hE := Emits.grant (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k dst auth ((authMsg s c l auth).bind (answerIndex pre c)) (authIdx_take hrel E hτ rfl rfl auth hreal)
    rw [← hrel.reg, ← hrel.cap k] at hE
    exact hE
  | quarantine k =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.quarantine (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | revoke k =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.revoke (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | erase k =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.erase (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | persist k =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.persist (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | protect k =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.protect (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
      (i := τ) (t := t) k
    rw [← hrel.cap k] at hE
    exact hE
  | spawn r dom =>
    refine ⟨t.next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.spawn r dom
  | join r _ =>
    refine ⟨t.next, ?_, hnext⟩
    rw [hrel.reg]
    exact Emits.join r
  | preempt r hne =>
    refine ⟨_, ?_, (hrel.set r (distinct (s.held (l.reg r))).length (1 <<< 64)).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.preempt (x := Execution.ofList evs domB dR) (hw := hw)
      (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ) (t := t) r (by rw [← hrel.reg]; exact hne.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.startedB (l.reg r) hne.2.1)
      (by rw [← hrel.reg]; simp only [Execution.ofList]; exact E.endedB (l.reg r) hne.2.2.1)
      ⟨fun ll rk hl => hne.2.2.2.1 ll rk (by
        have hf : ((Execution.ofList evs domB dR).locksAt τ) ll = s.locks ll :=
          congrFun E.locksAt ll
        rw [← hf, hl, hrel.reg]),
       fun ll => by
        have hf := congrArg (fun p => p.1 (t.reg r) ll) E.ticketsAt
        rw [hf, ← hrel.reg]
        exact hne.2.2.2.2 ll⟩
    rw [← hrel.reg, E.held, distinct_map_toHandle, List.length_map] at hE
    exact hE
  | stop => exact absurd rfl hstop
  | switchDomain dom => exact ⟨_, Emits.switchDomain dom, hrel.cleared.mono (Nat.le_succ τ) hnc1⟩
  | clock r v hiv =>
    exact ⟨_, Emits.clock r v ⟨s.dom c, E.dom, fun hiso => by rw [htl]; exact hiv.2 hiso,
        fun hiso => ⟨F, hF, by rw [hel]; exact hiv.1 hiso⟩⟩,
      (hrel.set r v 0).next.mono (Nat.le_succ τ) hnc1⟩
  | crypto key nonce purpose algo =>
    refine ⟨t.next, ?_, hnext⟩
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
        (i := τ) (t := t) key none purpose algo none ((authMsg s c l algo).bind (answerIndex pre c)) none
        (authIdx_take hrel E hτ rfl rfl algo hreal) rfl
      rw [← hrel.cap key] at hE
      exact hE
    | some nr =>
      have hE := Emits.crypto (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c)
        (i := τ) (t := t) key (some nr) purpose algo (some (l.reg nr, s.word (l.reg nr)))
        ((authMsg s c l algo).bind (answerIndex pre c))
        (visibleUpdate s.durRegion pre (l.reg nr)) (authIdx_take hrel E hτ rfl rfl algo hreal)
        ⟨by rw [hrel.reg], readsAt_of E _⟩
      rw [← hrel.cap key] at hE
      exact hE
  | mac r key data purpose =>
    refine ⟨_, ?_, (hrel.setRel r (hw.mac (hw.keyOf (l.cap key).loc (l.cap key).gen) (l.reg data)) (l.lab data)).next.mono
      (Nat.le_succ τ) hnc1⟩
    have hE := Emits.mac (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins))
      (c := c) (i := τ) (t := t) r key data purpose
    rw [← hrel.cap key, ← hrel.reg, ← hrel.lab] at hE
    exact hE
  | wrap key dest =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.wrap (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) key dest
    rw [← hrel.cap key, ← hrel.reg] at hE
    exact hE
  | lock lk rank _ _ => exact ⟨_, Emits.lock lk rank, hnext⟩
  | lockWait lk rank _ => exact ⟨_, Emits.lockWait lk rank, hrel.mono (Nat.le_succ τ) hnc1⟩
  | unlock lk => exact ⟨_, Emits.unlock lk, hnext⟩
  | ctEq r a b =>
    obtain ⟨⟨_, ca, hca, _, hga⟩, ⟨_, cb, hcb, _, hgb⟩, _⟩ := hms
    have hla := hrel.cap a ▸ E.cl (l.cap a) ca hca hga
    have hlb := hrel.cap b ▸ E.cl (l.cap b) cb hcb hgb
    refine ⟨(t.putRel r (if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0)
      (joinLabel (cellLabel s (l.cap a)) (cellLabel s (l.cap b)))).next, ?_,
      (hrel.setRel _ _ _).next.mono (Nat.le_succ τ) hnc1⟩
    have hE := Emits.ctEq (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) r a b (s.word (l.cap a).loc) (s.word (l.cap b).loc) (cellLabel s (l.cap a))
      (cellLabel s (l.cap b)) _ _ hla hlb (by rw [← hrel.cap a]; exact readsAt_of E _) (by rw [← hrel.cap b]; exact readsAt_of E _)
    simp only [← hrel.cap a, ← hrel.cap b] at hE
    exact hE
  | mark p => exact ⟨_, Emits.mark p, hnext⟩
  | require p => exact ⟨_, Emits.require p, hnext⟩
  | assert r =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.assert (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) r
    rw [← hrel.reg] at hE
    exact hE
  | share k dst =>
    refine ⟨t.next, ?_, hnext⟩
    have hE := Emits.share (x := Execution.ofList evs domB dR) (hw := hw) (dur := fun ins => hw.dur ins w (ctlView l ins)) (c := c) (i := τ)
      (t := t) k dst
    rw [← hrel.cap k, ← hrel.reg] at hE
    exact hE

end Gabbro.Core.AB
