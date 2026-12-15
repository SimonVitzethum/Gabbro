module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.Rebuild
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Spawn5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB
open Gabbro.Core.Goal

/-!
  Transfer of a thread under appending (assignment K3-W6 r5), generic over the
  control invariant and the finished-thread appendage: by induction on the thread,
  every constructor is rebuilt in the appended execution (`Rebuild.lean`), the
  invariant steps along, and at a finished thread the appendage hypothesis supplies
  the tail (to the next synchronising event, or to the next single event). Ends in
  the remaining events are followed by a crash there, which excludes the stop case.
  The `p0`/`f1` originals are `PG/TransferB.lean` and `FamB5/TransferF1B.lean`.
-/

/-- Context `c` is in domain `0` at every index of a list execution whose events
    contain no domain switch of `c` and whose spawns of `c` name domain `0`. -/
theorem domainAt_ofList_spawn0 {L : List Ev} {dom0 : Ctx → Nat}
    {dur : Option (Nat × Nat)} {c : Nat} (hdomc0 : dom0 c = 0)
    (hno : ∀ e ∈ L, (∀ d', e ≠ .switchDomain c d') ∧
      (∀ c0 d', e = .spawn c0 c d' → d' = 0)) (i : Nat) :
    (Execution.ofList L dom0 dur).DomainAt c i 0 := by
  have hWFZ : (Execution.ofList L dom0 dur).WellFormed := ofList_wellFormed_any
  have hmem : ∀ {s : Nat} {e : Ev},
      (Execution.ofList L dom0 dur).event s = some e → e ∈ L := by
    intro s e h
    rw [ofList_event] at h
    exact List.mem_of_getElem? h
  refine Or.inr ⟨?_, ?_⟩
  · intro s d' _ hsw
    exact ((hno _ (hmem hsw)).1 d' rfl).elim
  · by_cases hex : ∃ s c0, (Execution.ofList L dom0 dur).event s =
        some (.spawn c0 c 0) ∧ Hb (Execution.ofList L dom0 dur) s i
    · classical
      obtain ⟨s0, c00, hs0, hHb0⟩ := hex
      have hs0le : s0 ≤ i := by
        have hlt := hWFZ.hbForward s0 i hHb0
        omega
      set sstar := Nat.findGreatest (fun s =>
        ∃ c0, (Execution.ofList L dom0 dur).event s = some (.spawn c0 c 0) ∧
        Hb (Execution.ofList L dom0 dur) s i) i with hsdef
      obtain ⟨c0s, hss, hHbs⟩ := Nat.findGreatest_spec (P := fun s =>
        ∃ c0, (Execution.ofList L dom0 dur).event s = some (.spawn c0 c 0) ∧
        Hb (Execution.ofList L dom0 dur) s i) hs0le ⟨c00, hs0, hHb0⟩
      refine Or.inl ⟨sstar, c0s, hss, hHbs, ?_⟩
      intro t c1 d' ht h1 h2'
      have hd' : d' = 0 := (hno _ (hmem ht)).2 c1 d' rfl
      subst hd'
      have ht_le : t ≤ i := by
        have hlt := hWFZ.hbForward t i h2'
        omega
      have hle : t ≤ sstar := Nat.le_findGreatest (P := fun s =>
        ∃ c0, (Execution.ofList L dom0 dur).event s = some (.spawn c0 c 0) ∧
        Hb (Execution.ofList L dom0 dur) s i) ht_le ⟨c1, ht, h2'⟩
      have hlt := hWFZ.hbForward sstar t h1
      omega
    · refine Or.inr ⟨?_, ?_⟩
      · intro s c0 d' hs h1
        have hd' : d' = 0 := (hno _ (hmem hs)).2 c0 d' rfl
        subst hd'
        exact hex ⟨s, c0, hs, h1⟩
      · show dom0 c = 0
        exact hdomc0

/-- An emitting step produces no crash event. -/
theorem emits_ne_crash {x : Execution} {hw : Hw} {durF : Instr → Nat} {c i : Nat}
    {t : TCtl} {ins : Instr} {e : Ev} {t' : TCtl}
    (hs : Emits x hw durF c i t ins e t') : e ≠ .crash := by
  cases hs <;> intro h <;> cases h

/-- The transfer of a thread under appending, generic over the invariant
    `Inv`, the built-event form `BForm`, the tail form `TailForm` and the
    synchronising-event predicate `SyncEv`. -/
theorem thread_transfer_gen {C : Code} {hw : Hw} {y : Execution} (hWF : y.WellFormed)
    (hHoffY : y.handoff = canonicalHandoff y.event)
    {dom0 : Ctx → Nat} (hdom : y.domain0 = dom0) {dur : Option (Nat × Nat)}
    {c : Ctx} (hdomc0 : dom0 c = 0) (hc : hw.cpuFaults = false)
    (hTable : ∀ pc i, C.instr pc = some i → InstrFormSpawn i)
    {Inv : TCtl → Prop} {BForm TailForm SyncEv : Ev → Prop}
    (hBFormProps : ∀ e, BForm e → (∀ d', e ≠ .switchDomain c d') ∧
      (∀ c0 d', e = .spawn c0 c d' → d' = 0))
    (hTailProps : ∀ e, TailForm e → (∀ d', e ≠ .switchDomain c d') ∧
      (∀ c0 d', e = .spawn c0 c d' → d' = 0))
    (hInvSilent : ∀ {t t' : TCtl} {ins : Instr} {n dm w : Nat},
      t.owed = none → C.instr t.pc = some ins →
      Silent y hw.hash c n (t.atJoin C.joinAt) ins t' → Inv t →
      Inv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ })
    (hInvEmit : ∀ {t t' : TCtl} {ins : Instr} {e : Ev} {i dm w : Nat},
      t.owed = none → C.instr t.pc = some ins →
      Emits y hw (fun ins' => hw.dur ins' w (t.view ins')) c i (t.atJoin C.joinAt)
        ins e t' → Inv t →
      Inv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ })
    (hInvTick : ∀ {t : TCtl} {p : Pending}, t.owed = some p → p.ticked = false →
      Inv t → Inv { t with owed := some { p with ticked := true } })
    (hInvTouch : ∀ {t : TCtl} {p : Pending}, t.owed = some p → p.ticked = true →
      Inv t → Inv { t with owed := none })
    (hInvInit : Inv (TCtl.init C c))
    (mode : Bool)
    (hDone : ∀ {t : TCtl}, Inv t → (∀ e ∈ evList y, BForm e) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧ (∀ e ∈ tail, TailForm e) ∧
        (mode = true → ∃ (k : Nat) (e : Ev), tail[k]? = some e ∧ SyncEv e) ∧
        (mode = false → ∃ e0, tail = [e0] ∧ e0.ctx = c ∧
          (e0.acts = true ∨ ∃ cell w, e0 = .touch c cell w)) ∧
        (∀ e ∈ tail, e ≠ .crash) ∧
        Thread (Execution.ofList (evList y ++ tail) dom0 dur) C hw c tu
          (idxList (evList y).length tail)) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread y C hw c t evs → Inv t →
      (∀ p ∈ evs, y.event p.1 = some p.2) → (∀ p ∈ evs, p.1 < y.size) →
      evs.Pairwise (fun p q => Hb y p.1 q.1) →
      (∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash) →
      (∀ e ∈ evList y, BForm e) →
      ∃ (tu : TCtl) (tail : List Ev),
        CtrlRel t tu ∧
        Thread (Execution.ofList (evList y ++ tail) dom0 dur) C hw c tu
          (evs ++ idxList (evList y).length tail) ∧
        (∀ e ∈ tail, TailForm e) ∧
        (mode = true → ∃ (k : Nat) (e : Ev), tail[k]? = some e ∧ SyncEv e) ∧
        (mode = false → ∃ e0, tail = [e0] ∧ e0.ctx = c ∧
          (e0.acts = true ∨ ∃ cell w, e0 = .touch c cell w)) ∧
        (∀ e ∈ tail, e ≠ .crash) := by
  have huarchEq : ∀ (tail' : List Ev) (j : Nat), j ≤ y.size → ∀ cell,
      (Execution.ofList (evList y ++ tail') dom0 dur).uarchAt j cell =
        y.uarchAt j cell :=
    fun tail' j hj cell => uarchAt_append_eq hWF tail' hj cell
  have hlt_of_event : ∀ {i : Nat} {e : Ev}, y.event i = some e → i < y.size :=
    fun {i} {e} hi => (hWF.domain i).mp (by rw [hi]; exact Option.isSome_some)
  have hspawnZ0 : ∀ (tail' : List Ev), (∀ e ∈ tail', TailForm e) →
      (∀ e ∈ evList y, BForm e) → ∀ s c0 d',
        (Execution.ofList (evList y ++ tail') dom0 dur).event s =
          some (.spawn c0 c d') → d' = 0 := by
    intro tail' htail' hB' s c0 d' hs
    have hmem : Ev.spawn c0 c d' ∈ evList y ++ tail' := by
      rw [ofList_event] at hs
      exact List.mem_of_getElem? hs
    rcases List.mem_append.mp hmem with h | h
    · exact (hBFormProps _ (hB' _ h)).2 c0 d' rfl
    · exact (hTailProps _ (htail' _ h)).2 c0 d' rfl
  have hswitchZ : ∀ (tail' : List Ev), (∀ e ∈ tail', TailForm e) →
      (∀ e ∈ evList y, BForm e) → ∀ s d',
        (Execution.ofList (evList y ++ tail') dom0 dur).event s =
          some (.switchDomain c d') → False := by
    intro tail' htail' hB' s d' hs
    have hmem : Ev.switchDomain c d' ∈ evList y ++ tail' := by
      rw [ofList_event] at hs
      exact List.mem_of_getElem? hs
    rcases List.mem_append.mp hmem with h | h
    · exact (hBFormProps _ (hB' _ h)).1 d' rfl
    · exact (hTailProps _ (htail' _ h)).1 d' rfl
  have hspawnY0 : (∀ e ∈ evList y, BForm e) → ∀ s c0 d',
      y.event s = some (.spawn c0 c d') → d' = 0 := by
    intro hB' s c0 d' hs
    have hslt : s < y.size := (hWF.domain s).mp (by rw [hs]; exact Option.isSome_some)
    obtain ⟨e, hev, hget⟩ := getElem_evList hWF hslt
    have heq : e = Ev.spawn c0 c d' := Option.some.inj (hev.symm.trans hs)
    have hmem : Ev.spawn c0 c d' ∈ evList y := by
      rw [← heq]
      exact List.mem_of_getElem? hget
    exact (hBFormProps _ (hB' _ hmem)).2 c0 d' rfl
  have hswitchY0 : (∀ e ∈ evList y, BForm e) → ∀ s d',
      y.event s = some (.switchDomain c d') → False := by
    intro hB' s d' hs
    have hslt : s < y.size := (hWF.domain s).mp (by rw [hs]; exact Option.isSome_some)
    obtain ⟨e, hev, hget⟩ := getElem_evList hWF hslt
    have heq : e = Ev.switchDomain c d' := Option.some.inj (hev.symm.trans hs)
    have hmem : Ev.switchDomain c d' ∈ evList y := by
      rw [← heq]
      exact List.mem_of_getElem? hget
    exact (hBFormProps _ (hB' _ hmem)).1 d' rfl
  have hdomEq : y.domain0 = dom0 := hdom
  intro t evs hth
  induction hth with
  | @done t =>
    intro ht _ _ _ _ hB'
    obtain ⟨tu, tail, hrel, hforms, hmodeT, hmodeF, hnoc, hth'⟩ := hDone ht hB'
    exact ⟨tu, tail, hrel, hth', hforms, hmodeT, hmodeF, hnoc⟩
  | @silent t t' ins evs dm w hown hins hs hdm hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hsucc : Inv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := hInvSilent hown hins hs ht
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih hsucc hev hlt hpair hend hB'
    have hdmZ : ∀ (tail' : List Ev), (∀ e ∈ tail', TailForm e) →
        (Execution.ofList (evList y ++ tail') dom0 dur).DomainAt c
          (nextIndex (Execution.ofList (evList y ++ tail') dom0 dur)
            (evs ++ idxList (evList y).length tail')) dm := by
      intro tail' hforms'
      cases evs with
      | nil =>
        have hj : y.size ≤ nextIndex (Execution.ofList (evList y ++ tail') dom0 dur)
            ([] ++ idxList (evList y).length tail') := by
          cases tail' with
          | nil =>
            show y.size ≤ (Execution.ofList (evList y ++ []) dom0 dur).size
            rw [List.append_nil, ofList_size, length_evList hWF]
          | cons e es =>
            show y.size ≤ (evList y).length
            rw [length_evList hWF]
        exact domainAt_append_at_size hWF hHoffY hdomEq tail' hdomc0
          (hspawnY0 hB') (hspawnZ0 tail' hforms' hB') (hswitchY0 hB')
          (hswitchZ tail' hforms' hB') hdm hj
      | cons p es =>
        have hp1 : p.1 < y.size := hlt p List.mem_cons_self
        exact (domainAt_append_iff_gen hWF hHoffY hdomEq tail' hp1).mp hdm
    rcases hTable t.pc ins hins with ⟨r, v, rfl⟩ | ⟨q, p, lb, ch, rel, rfl⟩ |
      ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨k, rfl⟩ | rfl
    · rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl, Thread.silent dm w hown hins
          (silent_append_gen (Or.inl ⟨r, v, rfl⟩) hs tail') (hdmZ tail' hforms') hth',
          hforms', hmodeT', hmodeF', hnoc'⟩
      · have hp1 : p1 = ⟨.const r v, t.view (.const r v),
            t.touchOf t' (.const r v), hw.timingCell dm, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨.const r v, t.view (.const r v),
            t.touchOf t' (.const r v), hw.timingCell dm, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl, Thread.silent dm p2.w hown hins
          (silent_append_gen (Or.inl ⟨r, v, rfl⟩) hs tail') (hdmZ tail' hforms') hth',
          hforms', hmodeT', hmodeF', hnoc'⟩
    · cases hs
    · cases hs
    · cases hs
    · cases hs
    · rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl, Thread.silent dm w hown hins
          (silent_append_gen (Or.inr ⟨k, rfl⟩) hs tail') (hdmZ tail' hforms') hth',
          hforms', hmodeT', hmodeF', hnoc'⟩
      · have hp1 : p1 = ⟨.jump k, t.view (.jump k),
            t.touchOf t' (.jump k), hw.timingCell dm, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨.jump k, t.view (.jump k),
            t.touchOf t' (.jump k), hw.timingCell dm, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl, Thread.silent dm p2.w hown hins
          (silent_append_gen (Or.inr ⟨k, rfl⟩) hs tail') (hdmZ tail' hforms') hth',
          hforms', hmodeT', hmodeF', hnoc'⟩
    · cases hs
  | @emit t t' ins i e evs dm w hown hins hem hdm hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hsucc : Inv { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } := hInvEmit hown hins hem ht
    have hend' : ∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      obtain ⟨q, hq, hlt2, hqc⟩ := hend p (List.mem_cons_of_mem _ hp) hpe
      rcases List.mem_cons.mp hq with rfl | hq2
      · exact (emits_ne_crash hem hqc).elim
      · exact ⟨q, hq2, hlt2, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hpair).2 hend' hB'
    have hi : i < y.size := hlt (i, e) List.mem_cons_self
    have hdmZ : (Execution.ofList (evList y ++ tail') dom0 dur).DomainAt c i dm :=
      (domainAt_append_iff_gen hWF hHoffY hdomEq tail' hi).mp hdm
    rcases hTable t.pc ins hins with ⟨r, v, rfl⟩ | ⟨q, p, lb, ch, rel, rfl⟩ |
      ⟨r, d, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨k, rfl⟩ | rfl
    · cases hem
    · rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl, Thread.emit dm w hown hins
          (emits_append_gen hWF hHoffY (Or.inl ⟨q, p, lb, ch, rel, rfl⟩) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
      · have hp1 : p1 = ⟨.send q p lb ch rel none, t.view (.send q p lb ch rel none),
            t.touchOf t' (.send q p lb ch rel none), hw.timingCell dm, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨.send q p lb ch rel none, t.view (.send q p lb ch rel none),
            t.touchOf t' (.send q p lb ch rel none), hw.timingCell dm, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl, Thread.emit dm p2.w hown hins
          (emits_append_gen hWF hHoffY (Or.inl ⟨q, p, lb, ch, rel, rfl⟩) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
    · rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl, Thread.emit dm w hown hins
          (emits_append_gen hWF hHoffY (Or.inr (Or.inl ⟨r, d, rfl⟩)) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
      · have hp1 : p1 = ⟨.spawn r d, t.view (.spawn r d),
            t.touchOf t' (.spawn r d), hw.timingCell dm, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨.spawn r d, t.view (.spawn r d),
            t.touchOf t' (.spawn r d), hw.timingCell dm, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl, Thread.emit dm p2.w hown hins
          (emits_append_gen hWF hHoffY (Or.inr (Or.inl ⟨r, d, rfl⟩)) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
    · rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl, Thread.emit dm w hown hins
          (emits_append_gen hWF hHoffY (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
      · have hp1 : p1 = ⟨.join r, t.view (.join r),
            t.touchOf t' (.join r), hw.timingCell dm, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨.join r, t.view (.join r),
            t.touchOf t' (.join r), hw.timingCell dm, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl, Thread.emit dm p2.w hown hins
          (emits_append_gen hWF hHoffY (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
    · rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
        htuEq, -⟩
      · exact ⟨t, tail', Or.inl rfl, Thread.emit dm w hown hins
          (emits_append_gen hWF hHoffY (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
      · have hp1 : p1 = ⟨.preempt r, t.view (.preempt r),
            t.touchOf t' (.preempt r), hw.timingCell dm, w, false⟩ :=
          (Option.some.inj hs1).symm
        subst hp1
        have hp2 : p2 = ⟨.preempt r, t.view (.preempt r),
            t.touchOf t' (.preempt r), hw.timingCell dm, p2.w, false⟩ := by
          cases p2 with
          | mk pi pv pt pcell pw ptk =>
            simp only [Pending.mk.injEq]
            exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, True.intro,
              htkEq.symm⟩
        rw [htuEq, hp2] at hth'
        exact ⟨t, tail', Or.inl rfl, Thread.emit dm p2.w hown hins
          (emits_append_gen hWF hHoffY (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))) hem hi tail')
          hdmZ hth', hforms', hmodeT', hmodeF', hnoc'⟩
    · cases hem
    · cases hem
  | @tick t pd i evs hown htk hu hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hsucc := hInvTick hown htk ht
    have hend' : ∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      obtain ⟨q, hq, hlt2, hqc⟩ := hend p (List.mem_cons_of_mem _ hp) hpe
      rcases List.mem_cons.mp hq with rfl | hq2
      · cases hqc
      · exact ⟨q, hq2, hlt2, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hpair).2 hend' hB'
    have hi : i < y.size := hlt _ List.mem_cons_self
    have huZ : (Execution.ofList (evList y ++ tail') dom0 dur).uarchAt i pd.cell =
        pd.w := by
      rw [huarchEq tail' i hi.le pd.cell]
      exact hu
    rcases hrel' with rfl | ⟨p1, p2, hs1, -, hinsEq, htkEq, hviewEq, htouchEq, hcellEq,
      htuEq, hwEq⟩
    · exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hmodeT',
        hmodeF', hnoc'⟩
    · have hp1 : p1 = { pd with ticked := true } := (Option.some.inj hs1).symm
      subst hp1
      have hp2 : p2 = { pd with ticked := true } := by
        cases p2 with
        | mk pi pv pt pcell pw ptk =>
          simp only [Pending.mk.injEq]
          exact ⟨hinsEq.symm, hviewEq.symm, htouchEq.symm, hcellEq.symm, hwEq rfl,
            htkEq.symm⟩
      rw [htuEq, hp2] at hth'
      exact ⟨t, tail', Or.inl rfl, Thread.tick hown htk huZ hth', hforms', hmodeT',
        hmodeF', hnoc'⟩
  | @touch t pd i evs hown htk hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hsucc := hInvTouch hown htk ht
    have hend' : ∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      obtain ⟨q, hq, hlt2, hqc⟩ := hend p (List.mem_cons_of_mem _ hp) hpe
      rcases List.mem_cons.mp hq with rfl | hq2
      · cases hqc
      · exact ⟨q, hq2, hlt2, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih hsucc (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hpair).2 hend' hB'
    have htu : tu' = { t with owed := none } := ctrlRel_of_owed_none rfl hrel'
    rw [htu] at hth'
    have hi : i < y.size := hlt _ List.mem_cons_self
    refine ⟨t, tail', Or.inl rfl, ?_, hforms', hmodeT', hmodeF', hnoc'⟩
    rw [← huarchEq tail' i hi.le pd.cell]
    exact Thread.touch hown htk hth'
  | @spec t i pc n w ds sc evs dm hown hdomAt hpcEq hn htrans hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hend' : ∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      obtain ⟨q, hq, hlt2, hqc⟩ := hend p (List.mem_cons_of_mem _ hp) hpe
      rcases List.mem_cons.mp hq with rfl | hq2
      · cases hqc
      · exact ⟨q, hq2, hlt2, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hpair).2 hend' hB'
    have htu : tu' = t := ctrlRel_of_owed_none hown hrel'
    rw [htu] at hth'
    have hi : i < y.size := hlt _ List.mem_cons_self
    have htrZ := transientB_append_gen (dur := dur) hTable hWF hHoffY hdomEq tail' hi htrans
    rw [← uarchAt_append_eq hWF tail' hi.le (hw.timingCell dm)] at htrZ
    exact ⟨t, tail', Or.inl rfl, Thread.spec dm hown
      ((domainAt_append_iff_gen hWF hHoffY hdomEq tail' hi).mp hdomAt) hpcEq hn htrZ hth',
      hforms', hmodeT', hmodeF', hnoc'⟩
  | @stop t i evs dm hown hins hdomAt htail =>
    intro _ _ _ _ hend _
    obtain ⟨q, hq, hltq, hqc⟩ := hend (i, .endCtx c) List.mem_cons_self rfl
    rcases List.mem_cons.mp hq with rfl | hq2
    · exact (Nat.lt_irrefl _ hltq).elim
    · rcases htail.1 q hq2 with ⟨m, hm⟩ | hm | hm <;> rw [hm] at hqc <;> cases hqc
  | @stopCrash t i k evs rest dm hown hins hdomAt htail hsub ih =>
    intro _ hev hlt hpair hend hB'
    have hpairApp := (List.pairwise_cons.mp hpair).2
    have hpairRest : rest.Pairwise (fun p q => Hb y p.1 q.1) :=
      (List.pairwise_cons.mp (List.pairwise_append.mp hpairApp).2.1).2
    have hend'' : ∀ p ∈ rest, p.2 = .endCtx c → ∃ q ∈ rest, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      have hpmem : p ∈ (i, .endCtx c) :: (evs ++ (k, .crash) :: rest) :=
        List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ hp))
      obtain ⟨q, hq, hltq, hqc⟩ := hend p hpmem hpe
      rcases List.mem_cons.mp hq with rfl | hq1
      · have hHb := (List.pairwise_cons.mp hpair).1 p
          (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
        have hlt := hWF.hbForward _ _ hHb
        exact absurd hltq (by omega)
      rcases List.mem_append.mp hq1 with hqev | hq2
      · have hHb := (List.pairwise_append.mp hpairApp).2.2 q hqev p
          (List.mem_cons_of_mem _ hp)
        have hlt := hWF.hbForward _ _ hHb
        exact absurd hltq (by omega)
      rcases List.mem_cons.mp hq2 with rfl | hq3
      · have hHb := (List.pairwise_cons.mp (List.pairwise_append.mp hpairApp).2.1).1 p hp
        have hlt := hWF.hbForward _ _ hHb
        exact absurd hltq (by omega)
      · exact ⟨q, hq3, hltq, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih hInvInit
        (fun pp hp => hev pp (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ hp))))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ hp))))
        hpairRest hend'' hB'
    have htu : tu' = TCtl.init C c := ctrlRel_init hrel'
    rw [htu] at hth'
    have hi : i < y.size := hlt _ List.mem_cons_self
    have htailZ := stopTail_append_gen (dom0 := dom0) (dur := dur) hWF htail (fun pp hp =>
      hlt pp (List.mem_cons_of_mem _ (List.mem_append_left _ hp))) tail'
    refine ⟨t, tail', Or.inl rfl, ?_, hforms', hmodeT', hmodeF', hnoc'⟩
    rw [List.cons_append, List.append_assoc]
    exact Thread.stopCrash dm hown hins
      ((domainAt_append_iff_gen hWF hHoffY hdomEq tail' hi).mp hdomAt) htailZ hth'
  | @answer t i m evs hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hend' : ∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      obtain ⟨q, hq, hlt2, hqc⟩ := hend p (List.mem_cons_of_mem _ hp) hpe
      rcases List.mem_cons.mp hq with rfl | hq2
      · cases hqc
      · exact ⟨q, hq2, hlt2, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih ht (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hpair).2 hend' hB'
    exact ⟨tu', tail', hrel', Thread.answer hth', hforms', hmodeT', hmodeF', hnoc'⟩
  | @crash t i evs hsub ih =>
    intro ht hev hlt hpair hend hB'
    have hend' : ∀ p ∈ evs, p.2 = .endCtx c → ∃ q ∈ evs, p.1 < q.1 ∧ q.2 = .crash := by
      intro p hp hpe
      have hpmem : p ∈ (i, .crash) :: evs := List.mem_cons_of_mem _ hp
      obtain ⟨q, hq, hltq, hqc⟩ := hend p hpmem hpe
      rcases List.mem_cons.mp hq with rfl | hq2
      · have hHb := (List.pairwise_cons.mp hpair).1 p hp
        have hlt := hWF.hbForward _ _ hHb
        exact absurd hltq (by omega)
      · exact ⟨q, hq2, hltq, hqc⟩
    obtain ⟨tu', tail', hrel', hth', hforms', hmodeT', hmodeF', hnoc'⟩ :=
      ih hInvInit (fun pp hp => hev pp (List.mem_cons_of_mem _ hp))
        (fun pp hp => hlt pp (List.mem_cons_of_mem _ hp))
        (List.pairwise_cons.mp hpair).2 hend' hB'
    have htu : tu' = TCtl.init C c := ctrlRel_init hrel'
    rw [htu] at hth'
    exact ⟨t, tail', Or.inl rfl, Thread.crash hth', hforms', hmodeT', hmodeF', hnoc'⟩
  | @glitch t i r v hh evs hg hown hsub ih =>
    intro _ _ _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.Spawn5
