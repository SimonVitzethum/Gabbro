module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.Prefix
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB

/-!
  Reconstruction of thread steps in an appended execution (assignment K3-W6 r5):
  a silent `const`/`jump`, an emitting `send` (without authority), `spawn`, `join` or
  `preempt`, a transient run at such instructions, and a stop tail, of an execution
  `y` are steps of the execution built by appending a tail to `y`'s event list, at
  the same index and from the same control, because every premise of those steps
  reads only the prefix, which agrees (`Prefix.lean`). Hence a whole thread of `y`
  is a thread of the appended execution. The instruction forms are the ones of the
  two spawn programs, collected in `InstrFormSpawn`.
-/

/-- The instruction forms of the two spawn programs, as a hypothesis on an instruction. -/
def InstrFormSpawn (ins : Instr) : Prop :=
  (∃ r v, ins = .const r v) ∨
  (∃ q p lb ch rel, ins = .send q p lb ch rel none) ∨
  (∃ r d, ins = .spawn r d) ∨ (∃ r, ins = .join r) ∨ (∃ r, ins = .preempt r) ∨
  (∃ k, ins = .jump k) ∨ ins = .stop

/-- A silent `const` or `jump` step of `y` is one of the appended execution. -/
theorem silent_append_gen {y : Execution} {hashf : Nat → Nat → Nat} {c n n' : Nat}
    {t t' : TCtl} {ins : Instr}
    (hins : (∃ r v, ins = .const r v) ∨ (∃ k, ins = .jump k))
    (hs : Silent y hashf c n t ins t')
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) :
    Silent (Execution.ofList (evList y ++ tail) dom0 dur) hashf c n' t ins t' := by
  rcases hins with ⟨r, v, rfl⟩ | ⟨k, rfl⟩
  · cases hs with
    | const r v => exact Silent.const r v
  · cases hs with
    | jump k => exact Silent.jump k

/-- An emitting `send`/`spawn`/`join`/`preempt` step of `y` at a prefix index is one
    of the appended execution. -/
theorem emits_append_gen {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {hw : Hw} {durF : Instr → Nat} {c i : Nat} {t t' : TCtl} {ins : Instr} {e : Ev}
    (hins : (∃ q p lb ch rel, ins = .send q p lb ch rel none) ∨
      (∃ r d, ins = .spawn r d) ∨ (∃ r, ins = .join r) ∨ (∃ r, ins = .preempt r))
    (hs : Emits y hw durF c i t ins e t') (hi : i < y.size)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {durF' : Instr → Nat} (tail : List Ev) :
    Emits (Execution.ofList (evList y ++ tail) dom0 dur) hw durF' c i t ins e t' := by
  have hevZ : ∀ k, k < y.size →
      (Execution.ofList (evList y ++ tail) dom0 dur).event k = y.event k :=
    fun k hk => ofList_append_event_term hWF tail hk
  have hfold := fold_append_eq (dom0 := dom0) (dur := dur) hWF tail hi.le
  rcases hins with ⟨q, p, lb, ch, rel, rfl⟩ | ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · cases hs with
    | send q0 p0 lb0 ch0 rel0 auth ai hA =>
      have hai : ai = none := hA
      subst hai
      exact Emits.send q p lb ch rel none none rfl
  · cases hs with
    | spawn r d => exact Emits.spawn r d
  · cases hs with
    | join r => exact Emits.join r
  · cases hs with
    | preempt r hne hspawn hend hlocks =>
      obtain ⟨hlocks1, htickets1⟩ := hlocks
      have hheld : (Execution.ofList (evList y ++ tail) dom0 dur).heldList (t.reg r) i =
          y.heldList (t.reg r) i := (hfold (t.reg r)).1
      rw [← hheld]
      have hcreated : ∀ h : Handle,
          (Execution.ofList (evList y ++ tail) dom0 dur).createdLabelAt h i =
            y.createdLabelAt h i := by
        intro h
        have hyoung : ∀ n, n ≤ y.size →
            (Execution.ofList (evList y ++ tail) dom0 dur).youngestAllocLabel h.base n =
              y.youngestAllocLabel h.base n := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n ih =>
            intro hn
            have hxZ := hevZ n (by omega)
            cases hx : (Execution.ofList (evList y ++ tail) dom0 dur).event n with
            | none =>
              rw [hxZ] at hx
              simp only [Execution.youngestAllocLabel, hxZ, hx, ih (by omega)]
            | some e =>
              rw [hxZ] at hx
              cases e with
              | alloc c' b _ _ _ label _ _ _ _ _ =>
                by_cases hb : b = h.base <;>
                  simp only [Execution.youngestAllocLabel, hxZ, hx, hb, ih (by omega)]
              | _ => simp only [Execution.youngestAllocLabel, hxZ, hx, ih (by omega)]
        unfold Execution.createdLabelAt
        rw [(hfold h.base).2.2.2, hyoung i hi.le]
      simp only [← hcreated]
      refine Emits.preempt r hne ?_ ?_ ⟨?_, ?_⟩
      · rcases hspawn with h0 | ⟨s, c0, d, hs1, hs2, hs3⟩
        · exact Or.inl h0
        · refine Or.inr ⟨s, c0, d, ?_, hs2, ?_⟩
          · rw [hevZ s (by omega)]; exact hs1
          · intro k hk1 hk2
            rw [hevZ k (by omega)]
            exact hs3 k hk1 hk2
      · intro a ha hcase
        have ha2 : a < y.size := by omega
        have hcaseY : (∃ shp, y.event a = some (.endCtx (t.reg r) shp)) ∨
            ∃ c0 hs shp, y.event a = some (.preempt c0 (t.reg r) hs shp) := by
          rw [hevZ a ha2] at hcase
          exact hcase
        obtain ⟨k, hk1, hk2, hk3⟩ := hend a ha hcaseY
        refine ⟨k, hk1, hk2, ?_⟩
        rw [hevZ k (by omega)]
        exact hk3
      · intro l rk hcontra
        have hlk : (Execution.ofList (evList y ++ tail) dom0 dur).locksAt i l =
            y.locksAt i l := by
          have h2 := (hfold (t.reg r)).2.1
          rw [h2]
        rw [hlk] at hcontra
        exact hlocks1 l rk hcontra
      · intro l
        have htk : (Execution.ofList (evList y ++ tail) dom0 dur).ticketsAt i =
            y.ticketsAt i := (hfold (t.reg r)).2.2.1
        rw [htk]
        exact htickets1 l

/-- A stop tail of `y` at prefix indices is one of the appended execution. -/
theorem stopTail_append_gen {y : Execution} (hWF : y.WellFormed) {hw : Hw} {c dm : Nat}
    {t : TCtl} {evs : List (Nat × Ev)}
    (htail : StopTail y hw c dm t evs) (hlt : ∀ p ∈ evs, p.1 < y.size)
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} (tail : List Ev) :
    StopTail (Execution.ofList (evList y ++ tail) dom0 dur) hw c dm t evs := by
  obtain ⟨hforms, htick1, htouch1⟩ := htail
  refine ⟨?_, htick1, htouch1⟩
  intro p hp
  have hp1 : p.1 < y.size := hlt p hp
  have hu : (Execution.ofList (evList y ++ tail) dom0 dur).uarchAt p.1 (hw.timingCell dm) =
      y.uarchAt p.1 (hw.timingCell dm) :=
    uarchAt_append_eq hWF tail hp1.le _
  rw [hu]
  exact hforms p hp

/-- The instruction at a control of a transient run of a spawn program is not a
    load, allocation or clock instruction. -/
theorem transientB_append_gen {C : Code}
    (hTable : ∀ pc i, C.instr pc = some i → InstrFormSpawn i)
    {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} (hdom : y.domain0 = dom0) {dur : Option (Nat × Nat)}
    (tail : List Ev) {hw : Hw} {c i : Nat} (hi : i < y.size)
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} :
    ∀ {n : Nat} {t : TCtl} {w w1 ds : Nat} {sc : List TChoice},
      TransientB y C hw c i done fw n t w w1 ds sc →
      TransientB (Execution.ofList (evList y ++ tail) dom0 dur) C hw c i done fw n t w w1 ds sc := by
  intro n t w w1 ds sc htr
  induction htr with
  | @done done fw t w =>
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
    rcases hTable t.pc ins hinstr with ⟨r, v, rfl⟩ | ⟨q, p, lb, ch, rel, rfl⟩ |
      ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨k, rfl⟩ | rfl
    · exact TransientB.silent lab hinstr htrans hpass
        (silent_append_gen (Or.inl ⟨r, v, rfl⟩) hsil tail) ih
    · cases hsil
    · cases hsil
    · cases hsil
    · cases hsil
    · exact TransientB.silent lab hinstr htrans hpass
        (silent_append_gen (Or.inr ⟨k, rfl⟩) hsil tail) ih
    · cases hsil
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass hne hem hrf hrfv htail ih =>
    rcases hTable t.pc ins hinstr with ⟨r, v, rfl⟩ | ⟨q, p, lb, ch, rel, rfl⟩ |
      ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨k, rfl⟩ | rfl
    · cases hem
    · cases hem with
      | send q0 p0 lb0 ch0 rel0 auth ai hA =>
        have hai : ai = none := hA
        subst hai
        refine TransientB.emit lab hinstr htrans hpass hne
          (Emits.send q p lb ch rel none none rfl) ?_ ?_ ih
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
    · cases hem with
      | spawn r d =>
        refine TransientB.emit lab hinstr htrans hpass hne (Emits.spawn r d) ?_ ?_ ih
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
    · cases hem with
      | join r =>
        refine TransientB.emit lab hinstr htrans hpass hne (Emits.join r) ?_ ?_ ih
        · intro w' hw'
          exact False.elim hw'
        · exact True.intro
    · exact absurd htrans (fun hh => Bool.false_ne_true hh)
    · cases hem
    · cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr htrans hpass hclock htail =>
    rcases hTable t.pc (.clock cr) hinstr with ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ |
      ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k, hh⟩ | hh <;> cases hh
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr
      hcond hbypass hread htail =>
    rcases hTable t.pc (.load r k off order ty width) hinstr with ⟨r0, v0, hh⟩ |
      ⟨q, p, lb, ch, rel, hh⟩ | ⟨r0, d, hh⟩ | ⟨r0, hh⟩ | ⟨r0, hh⟩ | ⟨k0, hh⟩ | hh <;>
      simp only [reduceCtorEq] at hh
  | @halt done fw n t w w' ds sc hinstr htail ih =>
    exact TransientB.halt hinstr ih
  | @redirect done fw n t w w' ds sc pc' hredir htail ih =>
    exact TransientB.redirect pc' hredir ih
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr hfw haddr
      htail =>
    rcases hTable t.pc (.load r k off order ty width) hinstr with ⟨r0, v0, hh⟩ |
      ⟨q, p, lb, ch, rel, hh⟩ | ⟨r0, d, hh⟩ | ⟨r0, hh⟩ | ⟨r0, hh⟩ | ⟨k0, hh⟩ | hh <;>
      simp only [reduceCtorEq] at hh
  | @pass done fw n t w w' ds ins sc hinstr hpassins htail ih =>
    exact TransientB.pass hinstr hpassins ih
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr
      htail =>
    rcases hTable t.pc (.alloc k size label kind purpose layout exec) hinstr with
      ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ | ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k0, hh⟩ |
      hh <;> cases hh
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr
      htail =>
    rcases hTable t.pc (.allocS k st size label kind purpose layout exec) hinstr with
      ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ | ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k0, hh⟩ |
      hh <;> cases hh
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr htail =>
    rcases hTable t.pc (.allocP k st pages label purpose) hinstr with
      ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ | ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k0, hh⟩ |
      hh <;> cases hh
  | @squash done fw t w ch sc hfit =>
    refine TransientB.squash ?_
    intro hFz
    apply hfit
    cases ch with
    | step =>
      obtain ⟨ins, hins, htr, hps⟩ := hFz
      exact ⟨ins, hins, htr, hps⟩
    | stale idx =>
      obtain ⟨r, k, off, order, ty, width, c', l', j, f, hins, -, -⟩ := hFz
      rcases hTable t.pc (.load r k off order ty width) hins with ⟨r0, v0, hh⟩ |
        ⟨q, p, lb, ch, rel, hh⟩ | ⟨r0, d, hh⟩ | ⟨r0, hh⟩ | ⟨r0, hh⟩ | ⟨k0, hh⟩ | hh <;>
        simp only [reduceCtorEq] at hh
    | redirect pc' =>
      intro hf
      rcases hFz hf with ⟨r, tg, hins, hpc'⟩ | ⟨tg, hins, hpc'⟩
      · exact Or.inl ⟨r, tg, hins, hpc'⟩
      · exact Or.inr ⟨tg, hins, hpc'⟩
    | forward idx =>
      obtain ⟨r, k, off, order, ty, width, a', v, hins, -, -⟩ := hFz
      rcases hTable t.pc (.load r k off order ty width) hins with ⟨r0, v0, hh⟩ |
        ⟨q, p, lb, ch, rel, hh⟩ | ⟨r0, d, hh⟩ | ⟨r0, hh⟩ | ⟨r0, hh⟩ | ⟨k0, hh⟩ | hh <;>
        simp only [reduceCtorEq] at hh
    | pass =>
      obtain ⟨ins, hins, hps⟩ := hFz
      exact ⟨ins, hins, hps⟩
    | alloc base =>
      rcases hFz with ⟨k, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, size, label, kind, purpose, layout, exec, hins⟩ |
        ⟨k, st, pages, label, purpose, hins⟩
      · rcases hTable t.pc (.alloc k size label kind purpose layout exec) hins with
          ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ | ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k0, hh⟩ |
          hh <;> cases hh
      · rcases hTable t.pc (.allocS k st size label kind purpose layout exec) hins with
          ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ | ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k0, hh⟩ |
          hh <;> cases hh
      · rcases hTable t.pc (.allocP k st pages label purpose) hins with
          ⟨r, v, hh⟩ | ⟨q, p, lb, ch, rel, hh⟩ | ⟨r, d, hh⟩ | ⟨r, hh⟩ | ⟨r, hh⟩ | ⟨k0, hh⟩ |
          hh <;> cases hh
    | current a =>
      obtain ⟨r, k, off, order, ty, width, hins⟩ := hFz.1
      rcases hTable t.pc (.load r k off order ty width) hins with ⟨r0, v0, hh⟩ |
        ⟨q, p, lb, ch, rel, hh⟩ | ⟨r0, d, hh⟩ | ⟨r0, hh⟩ | ⟨r0, hh⟩ | ⟨k0, hh⟩ | hh <;>
        simp only [reduceCtorEq] at hh
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr hcond hread
      htail =>
    rcases hTable t.pc (.load r k off order ty width) hinstr with ⟨r0, v0, hh⟩ |
      ⟨q, p, lb, ch, rel, hh⟩ | ⟨r0, d, hh⟩ | ⟨r0, hh⟩ | ⟨r0, hh⟩ | ⟨k0, hh⟩ | hh <;>
      simp only [reduceCtorEq] at hh

/-- The domain at the end of `y` transfers to the appended execution at the same
    index, when every spawn of the context names domain `0`, no domain switch of
    the context stands in either execution, and the context starts in domain `0`. -/
theorem domainAt_append_at_size {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} (hdom : y.domain0 = dom0) {dur : Option (Nat × Nat)}
    (tail : List Ev) {c d : Nat} (hdomc0 : dom0 c = 0)
    (hspawnY0 : ∀ s c0 d', y.event s = some (.spawn c0 c d') → d' = 0)
    (hspawnZ0 : ∀ s c0 d',
      (Execution.ofList (evList y ++ tail) dom0 dur).event s =
        some (.spawn c0 c d') → d' = 0)
    (hswitchY : ∀ s d' shp, y.event s = some (.switchDomain c d' shp) → False)
    (hswitchZ : ∀ s d' shp,
      (Execution.ofList (evList y ++ tail) dom0 dur).event s =
        some (.switchDomain c d' shp) → False)
    (hd : y.DomainAt c y.size d) {j : Nat} (hj : y.size ≤ j) :
    (Execution.ofList (evList y ++ tail) dom0 dur).DomainAt c j d := by
  have hWFZ : (Execution.ofList (evList y ++ tail) dom0 dur).WellFormed :=
    ofList_wellFormed_any
  have hd0 : d = 0 := by
    rcases hd with ⟨s, shp, -, hsw, -, -⟩ | ⟨-, hst⟩
    · exact (hswitchY s d shp hsw).elim
    · rcases hst with ⟨s, c0, hs, -, -⟩ | ⟨-, hdomc⟩
      · exact hspawnY0 s c0 d hs
      · rw [← hdomc, hdom]
        exact hdomc0
  subst hd0
  refine Or.inr ⟨?_, ?_⟩
  · intro s d' shp _ hsw
    exact (hswitchZ s d' shp hsw).elim
  · by_cases hex : ∃ s c0,
        (Execution.ofList (evList y ++ tail) dom0 dur).event s =
          some (.spawn c0 c 0) ∧
        Hb (Execution.ofList (evList y ++ tail) dom0 dur) s j
    · classical
      obtain ⟨s0, c00, hs0, hHb0⟩ := hex
      have hs0le : s0 ≤ j := by
        have hlt := hWFZ.hbForward s0 j hHb0
        omega
      set sstar := Nat.findGreatest (fun s =>
        ∃ c0, (Execution.ofList (evList y ++ tail) dom0 dur).event s =
          some (.spawn c0 c 0) ∧
        Hb (Execution.ofList (evList y ++ tail) dom0 dur) s j) j with hsdef
      obtain ⟨c0s, hss, hHbs⟩ := Nat.findGreatest_spec (P := fun s => ∃ c0,
          (Execution.ofList (evList y ++ tail) dom0 dur).event s = some (.spawn c0 c 0) ∧
          Hb (Execution.ofList (evList y ++ tail) dom0 dur) s j) hs0le ⟨c00, hs0, hHb0⟩
      refine Or.inl ⟨sstar, c0s, hss, hHbs, ?_⟩
      intro t c1 d' ht h1 h2'
      have hd' : d' = 0 := hspawnZ0 t c1 d' ht
      subst hd'
      have ht_le : t ≤ j := by
        have hlt := hWFZ.hbForward t j h2'
        omega
      have hle : t ≤ sstar := Nat.le_findGreatest (P := fun s => ∃ c0,
          (Execution.ofList (evList y ++ tail) dom0 dur).event s = some (.spawn c0 c 0) ∧
          Hb (Execution.ofList (evList y ++ tail) dom0 dur) s j) ht_le ⟨c1, ht, h2'⟩
      have hlt := hWFZ.hbForward sstar t h1
      omega
    · refine Or.inr ⟨?_, ?_⟩
      · intro s c0 d' hs h1
        have hd' : d' = 0 := hspawnZ0 s c0 d' hs
        subst hd'
        exact hex ⟨s, c0, hs, h1⟩
      · show dom0 c = 0
        exact hdomc0

/-- A thread of `y` at prefix indices is a thread of the appended execution. -/
theorem thread_append_gen {C : Code}
    (hTable : ∀ pc i, C.instr pc = some i → InstrFormSpawn i)
    {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} (hdom : y.domain0 = dom0) {dur : Option (Nat × Nat)}
    (tail : List Ev) {hw : Hw} {c : Ctx} (hdomc0 : dom0 c = 0)
    (hspawnY0 : ∀ s c0 d', y.event s = some (.spawn c0 c d') → d' = 0)
    (hspawnZ0 : ∀ s c0 d',
      (Execution.ofList (evList y ++ tail) dom0 dur).event s =
        some (.spawn c0 c d') → d' = 0)
    (hswitchY : ∀ s d' shp, y.event s = some (.switchDomain c d' shp) → False)
    (hswitchZ : ∀ s d' shp,
      (Execution.ofList (evList y ++ tail) dom0 dur).event s =
        some (.switchDomain c d' shp) → False) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y C hw c t evs →
      (∀ p ∈ evs, p.1 < y.size) →
      Thread (Execution.ofList (evList y ++ tail) dom0 dur) C hw c t evs := by
  have hdomAt : ∀ {i : Nat} {dm : Nat}, i ≤ y.size → y.DomainAt c i dm →
      (Execution.ofList (evList y ++ tail) dom0 dur).DomainAt c i dm := by
    intro i dm hi hd
    by_cases hlt : i < y.size
    · exact (domainAt_append_iff_gen hWF hHoffY hdom tail hlt).mp hd
    · have hieq : i = y.size := by omega
      subst hieq
      exact domainAt_append_at_size hWF hHoffY hdom tail hdomc0 hspawnY0 hspawnZ0
        hswitchY hswitchZ hd (Nat.le_refl _)
  have hdomEq : y.domain0 = dom0 := hdom
  intro t evs hth
  induction hth with
  | @done t =>
    intro _
    exact Thread.done t
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := hlt
    have hdmZ : (Execution.ofList (evList y ++ tail) dom0 dur).DomainAt c
        (nextIndex (Execution.ofList (evList y ++ tail) dom0 dur) evs) dm := by
      cases evs with
      | nil =>
        have hsizeZ : (Execution.ofList (evList y ++ tail) dom0 dur).size =
            y.size + tail.length := by
          rw [ofList_size, List.length_append, length_evList hWF]
        have hj : y.size ≤ (Execution.ofList (evList y ++ tail) dom0 dur).size := by
          rw [hsizeZ]
          exact Nat.le_add_right _ _
        exact domainAt_append_at_size hWF hHoffY hdomEq tail hdomc0 hspawnY0 hspawnZ0
          hswitchY hswitchZ hdm hj
      | cons p es =>
        have hp1 : p.1 < y.size := hlt' p List.mem_cons_self
        exact (domainAt_append_iff_gen hWF hHoffY hdomEq tail hp1).mp hdm
    rcases hTable t.pc ins hins with ⟨r, v, rfl⟩ | ⟨q, p, lb, ch, rel, rfl⟩ |
      ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨k, rfl⟩ | rfl
    · exact Thread.silent dm w hown hins
        (silent_append_gen (Or.inl ⟨r, v, rfl⟩) hs tail) hdmZ (ih hlt')
    · cases hs
    · cases hs
    · cases hs
    · cases hs
    · exact Thread.silent dm w hown hins
        (silent_append_gen (Or.inr ⟨k, rfl⟩) hs tail) hdmZ (ih hlt')
    · cases hs
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hi : i < y.size := hlt (i, e) List.mem_cons_self
    rcases hTable t.pc ins hins with ⟨r, v, rfl⟩ | ⟨q, p, lb, ch, rel, rfl⟩ |
      ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨k, rfl⟩ | rfl
    · cases hem
    · exact Thread.emit dm w hown hins
        (emits_append_gen hWF hHoffY (Or.inl ⟨q, p, lb, ch, rel, rfl⟩) hem hi tail)
        ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdm) (ih hlt')
    · exact Thread.emit dm w hown hins
        (emits_append_gen hWF hHoffY (Or.inr (Or.inl ⟨r, d, rfl⟩)) hem hi tail)
        ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdm) (ih hlt')
    · exact Thread.emit dm w hown hins
        (emits_append_gen hWF hHoffY (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) hem hi tail)
        ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdm) (ih hlt')
    · exact Thread.emit dm w hown hins
        (emits_append_gen hWF hHoffY (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))) hem hi tail)
        ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdm) (ih hlt')
    · cases hem
    · cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hi : i < y.size := hlt _ List.mem_cons_self
    have huZ : (Execution.ofList (evList y ++ tail) dom0 dur).uarchAt i pd.cell = pd.w := by
      rw [uarchAt_append_eq hWF tail hi.le pd.cell]
      exact hu
    exact Thread.tick hown htk huZ (ih hlt')
  | @touch t pd i evs hown htk hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hi : i < y.size := hlt _ List.mem_cons_self
    rw [← uarchAt_append_eq hWF tail hi.le pd.cell]
    exact Thread.touch hown htk (ih hlt')
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    have hi : i < y.size := hlt _ List.mem_cons_self
    have htrZ := transientB_append_gen (dur := dur) hTable hWF hHoffY hdomEq tail hi htr
    rw [← uarchAt_append_eq hWF tail hi.le (hw.timingCell dm)] at htrZ
    exact Thread.spec dm hown
      ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdom) hpcEq hn htrZ (ih hlt')
  | @stop t i evs dm hown hins hdom htail =>
    intro hlt
    have hi : i < y.size := hlt _ List.mem_cons_self
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    exact Thread.stop dm hown hins
      ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdom)
      (stopTail_append_gen hWF htail hlt' tail)
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro hlt
    have hi : i < y.size := hlt _ List.mem_cons_self
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp =>
      hlt p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have hlt'' : ∀ p ∈ rest, p.1 < y.size := fun p hp =>
      hlt p (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ hp)))
    exact Thread.stopCrash dm hown hins
      ((domainAt_append_iff_gen hWF hHoffY hdomEq tail hi).mp hdom)
      (stopTail_append_gen hWF htail hlt' tail) (ih hlt'')
  | @answer t i m evs hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    exact Thread.answer (ih hlt')
  | @crash t i evs hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    exact Thread.crash (ih hlt')
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro hlt
    have hlt' : ∀ p ∈ evs, p.1 < y.size := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
    exact Thread.glitch hg hown (ih hlt')

end Gabbro.Core.Goal.M1.Spawn5
