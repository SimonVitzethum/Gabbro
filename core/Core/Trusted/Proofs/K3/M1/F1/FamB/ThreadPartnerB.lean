module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerHandB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Thread derivations of a partner execution (assignment K3-W1c, part 4): a thread of a
  family program under a `recvOnly` partner map stays a thread, with mapped events.
  The send and the jump are the only instructions, answers change only their payload,
  and timing cells, domains and bypasses agree, so every thread rule transfers; the
  transient-run transfer is by induction on the transient derivation, where the only
  instructions met are again the send and the jump and every register stays zero.
-/

/-- The bypass list of a family execution is empty at every index: no access, allocation,
    erasure or fence occurs, so every bypass step is the wildcard step. -/
theorem bypassAt_eq_nil {head lbl ch : Nat} {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e) :
    ∀ i, x.bypassAt i = [] := by
  have hstep : ∀ i, x.bypassStep i [] = [] := by
    intro i
    cases hxi : x.event i with
    | none => simp only [Execution.bypassStep, hxi]
    | some e =>
      rcases hform i e hxi with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ |
        ⟨l, rfl⟩ <;>
        simp only [Execution.bypassStep, hxi]
      have hnone : (List.range i).reverse.find? (fun u => match x.event u with
          | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
              ((List.range i).all fun k => !(decide (u < k) &&
                (match x.event k with
                 | some (.drainDev l') => decide (l' = l)
                 | some .crash => true
                 | _ => false)))
          | _ => false) =
          none := by
        rw [List.find?_eq_none]
        intro u hu
        rw [List.mem_reverse, List.mem_range] at hu
        cases heu : x.event u with
        | none => exact fun h => Bool.noConfusion h
        | some ev =>
          rcases hform u ev heu with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
            ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l', v, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ |
            ⟨l', rfl⟩ <;> exact fun h => Bool.noConfusion h
      exact (congrArg (fun o : Option Nat => o.elim []
        (fun u => match x.event u with
          | some (.devWrite _ e) => [(e.ctx, l, i, false)] | _ => [])) hnone).trans
        (Option.elim_none [] _)
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Execution.bypassAt, ih]
    exact hstep i

/-- The bypass list of a partner execution is the same empty list. -/
theorem bypassAt_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {head lbl ch : Nat}
    {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e) (i : Nat) :
    (recvMap φ x).bypassAt i = x.bypassAt i := by
  have hformz : ∀ j e, (recvMap φ x).event j = some e → f1BEventForm head lbl ch qlab e := by
    intro j e hj
    obtain ⟨e0, hj0, rfl⟩ := recvMap_event_preimage hj
    have hf := hform j e0 hj0
    rcases hf with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
      ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inl rfl
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inl ⟨d, rd, rfl⟩)
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
    · rcases hφ j (.recv 0 m) with h1 | ⟨c0, m0, m', he, h2, hqid, hlab, hpay⟩
      · rw [h1]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
      · cases he
        rw [h2]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m', rfl, by rw [hlab, hqid]; exact hl, hpay⟩)))
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩)))))
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl⟩))))))
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))
    · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))))))))
  rw [bypassAt_eq_nil hformz i, bypassAt_eq_nil hform i]

/-- Whether a transient choice fits is the same for a partner execution of a family
    program: the bypass lists are both empty and the other choices read only the code. -/
theorem fitsB_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {head lbl ch : Nat}
    {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {code : Code} {hw : Hw} {c i : Nat} {fw : List (Nat × Nat)} {t : TCtl} {ch2 : TChoice} :
    ch2.FitsB (recvMap φ x) code hw c i fw t ↔ ch2.FitsB x code hw c i fw t := by
  have hbyp : (recvMap φ x).bypassAt i = x.bypassAt i := bypassAt_recvMap hφ hform i
  cases ch2 with
  | step => exact Iff.rfl
  | stale idx =>
    simp only [TChoice.FitsB, hbyp]
  | redirect pc' => exact Iff.rfl
  | forward idx => exact Iff.rfl
  | pass => exact Iff.rfl
  | alloc base => exact Iff.rfl
  | current a => exact Iff.rfl

/-- A transient run at a family program transfers to a partner execution: from an
    all-zero register control the only instructions met are the send and the jump, a
    redirect may land anywhere but then only `done` and `squash` can follow, and the
    fitting of a choice does not depend on answer payloads. -/
theorem transientB_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {head lbl ch : Nat}
    {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {C : Code} (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    {hw : Hw} {c i : Nat} {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} :
    ∀ {n : Nat} {t : TCtl} {w w' ds : Nat} {sc : List TChoice},
      TransientB x C hw c i done fw n t w w' ds sc → (∀ r, t.reg r = 0) →
        TransientB (recvMap φ x) C hw c i done fw n t w w' ds sc := by
  intro n t w w' ds sc h1
  induction h1 with
  | @done done fw t w =>
    intro _
    exact TransientB.done
  | @silent done fw n t t' ins w w' ds sc lab hinstr htrans hpass hsil htail ih =>
    intro hreg
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hinstr
    · subst rins
      cases hsil
    · subst rins
      cases hsil with
      | jump k =>
        refine TransientB.silent lab hinstr htrans hpass (Silent.jump _) (ih ?_)
        intro r
        exact hreg r
  | @emit done fw n t t' ins e w w' ds sc lab hinstr htrans hpass hnc hem hrf hrfvis htail ih =>
    intro hreg
    obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hinstr
    · subst rins
      cases hem with
      | send q0 p0 lb ch0 rel auth ai hA =>
        have hai : ai = none := hA
        refine TransientB.emit lab hinstr htrans hpass hnc (Emits.send 0 0 lbl ch false none none rfl)
          hrf hrfvis (ih ?_)
        intro r
        show t.next.reg r = 0
        exact hreg r
    · subst rins
      cases hem
  | @clock done fw n t w w' ds cr v sc lab hinstr htrans hpass hdom htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc (.clock cr) hinstr <;> cases heq
  | @stale done fw n t w w' ds r k off order ty width v lb j f c' l' sc idx hinstr hcond
      hbyp hread htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc (.load r k off order ty width) hinstr <;> cases heq
  | @halt done fw n t w w' ds sc hinstr htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hinstr <;> cases heq
  | @redirect done fw n t w w' ds sc pc' hred htail ih =>
    intro hreg
    exact TransientB.redirect pc' hred (ih hreg)
  | @forward done fw n t w w' ds r k off order ty width v lb a' sc idx hinstr hfw hcond htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc (.load r k off order ty width) hinstr <;> cases heq
  | @pass done fw n t w w' ds ins sc hinstr hpass htail ih =>
    intro hreg
    exact TransientB.pass hinstr hpass (ih hreg)
  | @alloc done fw n t w w' ds k size label kind purpose layout exec sc base hinstr htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) :=
      hInstr t.pc (.alloc k size label kind purpose layout exec) hinstr <;> cases heq
  | @allocS done fw n t w w' ds k st size label kind purpose layout exec sc base hinstr htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) :=
      hInstr t.pc (.allocS k st size label kind purpose layout exec) hinstr <;> cases heq
  | @allocP done fw n t w w' ds k st pages label purpose sc base hinstr htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) :=
      hInstr t.pc (.allocP k st pages label purpose) hinstr <;> cases heq
  | @squash done fw t w ch sc hnsq =>
    intro _
    exact TransientB.squash (fun hf => hnsq ((fitsB_recvMap hφ hform).mp hf))
  | @current done fw n t w w' ds r k off order ty width v lb sc a hinstr hcond hread htail ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc (.load r k off order ty width) hinstr <;> cases heq

/-- A thread of a family program transfers to a partner execution, with mapped events:
    by induction on the thread derivation under the family invariant, as in the
    classification (`thread_f1_class`), where every rule's execution facts (domain,
    timing cell) agree between the two executions. -/
theorem thread_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {head lbl ch : Nat}
    {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {C : Code} (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {hw : Hw} (hc : hw.cpuFaults = false) {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs → f1BInv head lbl ch t →
      Thread (recvMap φ x) C hw c t (evs.map fun p => (p.1, φ p.1 p.2)) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _
    exact Thread.done t
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | jump k =>
          have hni : nextIndex (recvMap φ x) (evs.map fun p => (p.1, φ p.1 p.2)) =
              nextIndex x evs := by
            cases evs with
            | nil => rfl
            | cons a evs => rfl
          have hdm' : (recvMap φ x).DomainAt c (nextIndex (recvMap φ x)
              (evs.map fun p => (p.1, φ p.1 p.2))) dm := by
            rw [hni]
            exact (domainAt_recvMap hφ x).mpr hdm
          refine Thread.silent dm w hown hins (Silent.jump _)
            hdm' (ih ?_)
          refine ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩) := hInstr t.pc ins hins
      · subst rins
        have hctl' : (t.atJoin C.joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        have hpc1 : (t.atJoin C.joinAt).pc + 1 = head + 1 := by
          show t.pc + 1 = head + 1
          rw [hpc]
        cases hem with
        | send q0 p0 lb ch0 rel auth ai hA =>
          have hai : ai = none := hA
          have hfix : φ i (.send c ⟨(t.atJoin C.joinAt).reg 0,
              joinLabel (joinLabel (joinLabel lbl (((t.atJoin C.joinAt).lab 0)))
                (if false && (((t.atJoin C.joinAt).rel 0)) then 0 else (((t.atJoin C.joinAt).lab 0))))
                (t.atJoin C.joinAt).ctlLab, (t.atJoin C.joinAt).reg 0⟩ ch
              (false && (((t.atJoin C.joinAt).rel 0))) none) =
              .send c ⟨(t.atJoin C.joinAt).reg 0, joinLabel (joinLabel (joinLabel lbl
                ((t.atJoin C.joinAt).lab 0)) (if false && ((t.atJoin C.joinAt).rel 0) then 0 else
                ((t.atJoin C.joinAt).lab 0))) (t.atJoin C.joinAt).ctlLab,
                (t.atJoin C.joinAt).reg 0⟩ ch (false && (((t.atJoin C.joinAt).rel 0))) none :=
            recvOnly_of_ne_recv hφ (fun c0 m hc => by
              have h2 := congrArg Ev.ctorIdx hc
              simp only [Ev.ctorIdx] at h2
              omega)
          rw [hai]
          simp only [List.map_cons, hfix]
          refine Thread.emit dm w hown hins (Emits.send 0 0 lbl ch false none none rfl)
            ((domainAt_recvMap hφ x).mpr hdm) (ih ?_)
          refine ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
            Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc1⟩)⟩
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
      ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩
      have hu' : (recvMap φ x).uarchAt i qd.cell = qd.w := by
        rw [uarchAt_recvMap hφ x i qd.cell]
        exact hu
      have hfix : φ i (.tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) =
          .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival :=
        recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
      simp only [List.map_cons, hfix]
      refine Thread.tick hown htk hu' (ih hsucc)
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := some { qd with ticked := true } } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))⟩
      have hu' : (recvMap φ x).uarchAt i qd.cell = qd.w := by
        rw [uarchAt_recvMap hφ x i qd.cell]
        exact hu
      have hfix : φ i (.tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival) =
          .tick c (hw.dur qd.ins qd.w qd.view) qd.ins.readsArrival :=
        recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
      simp only [List.map_cons, hfix]
      refine Thread.tick hown htk hu' (ih hsucc)
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t pd i evs hown htk _ ih =>
    intro ht
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
      ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inr hpc⟩⟩
      have hfix : φ i (.touch c qd.cell (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch)) =
          .touch c qd.cell (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch) :=
        recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
      have hu' : (recvMap φ x).uarchAt i qd.cell = x.uarchAt i qd.cell :=
        uarchAt_recvMap hφ x i qd.cell
      simp only [List.map_cons, hfix]
      rw [← hu']
      refine Thread.touch hown htk (ih hsucc)
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : qd = pd := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : f1BInv head lbl ch { t with owed := none } :=
        ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
          Or.inl ⟨rfl, Or.inl hpc⟩⟩
      have hfix : φ i (.touch c qd.cell (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch)) =
          .touch c qd.cell (hw.touch (x.uarchAt i qd.cell) qd.ins qd.touch) :=
        recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
      have hu' : (recvMap φ x).uarchAt i qd.cell = x.uarchAt i qd.cell :=
        uarchAt_recvMap hφ x i qd.cell
      simp only [List.map_cons, hfix]
      rw [← hu']
      refine Thread.touch hown htk (ih hsucc)
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht
    have ht' := ht
    obtain ⟨hreg, -, -, -, -, -, -, -, howed⟩ := ht
    rcases howed with ⟨-, hpc⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ | ⟨qd, h0, -, -, -⟩ |
      ⟨qd, h0, -, -, -⟩
    · have htr' : TransientB (recvMap φ x) C hw c i [] [] n { t with pc := pc }
        ((recvMap φ x).uarchAt i (hw.timingCell dm)) w ds sc := by
        rw [uarchAt_recvMap hφ x i (hw.timingCell dm)]
        exact transientB_recvMap hφ hform hInstr htr hreg
      have hfix : φ i (.spec c pc n (hw.timingCell dm) w sc ds) =
          .spec c pc n (hw.timingCell dm) w sc ds :=
        recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
      simp only [List.map_cons, hfix]
      exact Thread.spec dm hown ((domainAt_recvMap hφ x).mpr hdom) hpcEq hn htr' (ih ht')
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht
    rcases hφ i (.recv c m) with h1 | ⟨c0, m0, m', he, h2, -, -, -⟩
    · simp only [List.map_cons, h1]
      exact Thread.answer (ih ht)
    · cases he
      simp only [List.map_cons, h2]
      exact Thread.answer (ih ht)
  | @crash t i evs _ ih =>
    intro _
    have hfix : φ i Ev.crash = Ev.crash :=
      recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
    simp only [List.map_cons, hfix]
    exact Thread.crash (ih (f1BInv_init hentry c))
  | @glitch t i r v h evs hg hown _ ih =>
    intro _
    rw [hc] at hg
    cases hg

/-- The event list of a context transfers to a partner execution, with mapped events. -/
theorem eventsOf_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {x : Execution} {c : Ctx}
    {evs : List (Nat × Ev)} (hev : x.EventsOf c evs) :
    (recvMap φ x).EventsOf c (evs.map fun p => (p.1, φ p.1 p.2)) := by
  obtain ⟨h1, h2, h3⟩ := hev
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hctx
    obtain ⟨e0, hi0, rfl⟩ := recvMap_event_preimage hi
    have hmem : (i, e0) ∈ evs := h1 i e0 hi0 (by
      rcases hctx with ⟨hctx1, hof⟩ | hcr
      · refine Or.inl ⟨?_, ?_⟩
        · rwa [recvOnly_ctx hφ] at hctx1
        · rwa [recvOnly_ofHw hφ] at hof
      · refine Or.inr ?_
        have hfix : φ i e0 = e0 :=
          recvOnly_of_ne_recv hφ (fun c0 m hc => by
            rw [hc] at hcr
            rcases hφ i (.recv c0 m) with h1 | ⟨c1, m1, m2, -, h2, -, -, -⟩
            · rw [h1] at hcr; cases hcr
            · rw [h2] at hcr; cases hcr)
        rw [hfix] at hcr
        exact hcr)
    exact List.mem_map.mpr ⟨(i, e0), hmem, rfl⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hq1, hq2⟩ := h2 q hq
    refine ⟨?_, ?_⟩
    · show (x.event q.1).map (φ q.1) = some (φ q.1 q.2)
      rw [hq1]
      rfl
    · rcases hq2 with ⟨hctx, hof⟩ | hcr
      · refine Or.inl ⟨?_, ?_⟩
        · rwa [recvOnly_ctx hφ]
        · rwa [recvOnly_ofHw hφ]
      · refine Or.inr ?_
        rw [hcr]
        exact recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
  · exact List.Pairwise.map _ (fun a b hab => (hb_recvMap hφ x).mpr hab) h3

end Gabbro.Core.Goal.M1.FamB
