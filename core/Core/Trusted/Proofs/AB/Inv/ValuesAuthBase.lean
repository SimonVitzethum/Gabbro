module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen

/-
  The shown-update characterisation of the visible invariant, split out of `ValuesAuth`
  for size.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}


/-- The facts at point `τ` of an A run, in state `s` with the reading `pre` so far and the whole reading `evs`. -/
structure EmitCtx (s : State) (c : Ctx) (evs pre : List Ev) (domB : Ctx → Nat) (dR : Option (Nat × Nat)) (τ : Nat) :
    Prop where
  durEq : s.durRegion = dR
  hpre : ∀ k, k < τ → pre[k]? = evs[k]?
  hlen : pre.length = τ
  vis : VisInv s pre
  cl : ∀ cap cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
    cell.state ≠ CellState.freed →
    (Execution.ofList evs domB dR).CellLabel τ (toHandle cap) (cellLabel s cap)
  dom : (Execution.ofList evs domB dR).DomainAt c τ (s.dom c)
  hb : ∀ i j, Hb (Execution.ofList evs domB dR) i j → i < j
  fresh : FreshGen (Execution.ofList evs domB dR)
  cov : CovInv pre
  here : (evs[τ]?).isSome = true
  take : TakeFacts evs domB dR c τ τ (newestReceived s c)
  held : ∀ c', (Execution.ofList evs domB dR).heldList c' τ = (s.held c').map toHandle
  locksAt : (Execution.ofList evs domB dR).locksAt τ = s.locks
  ticketsAt : (Execution.ofList evs domB dR).ticketsAt τ = (s.ticket, s.nextTicket)
  cells : ∀ b, (Execution.ofList evs domB dR).cellsAt τ b =
    (s.cells b).map fun c => (c.size, c.gen, c.state)
  startedB : ∀ c', s.started c' = true → c' = 0 ∨ ∃ k c0 d, evs[k]? = some (.spawn c0 c' d) ∧ k < τ ∧
      ∀ m, k < m → m < τ → evs[m]? ≠ some .crash ∧ evs[m]? ≠ some .crashWarm
  endedB : ∀ c', s.ended c' = false → ∀ e shp, e < τ →
      (evs[e]? = some (.endCtx c' shp) ∨ ∃ c0 hs shp, evs[e]? = some (.preempt c0 c' hs shp)) →
        ∃ k, e ≤ k ∧ k < τ ∧ (evs[k]? = some .crash ∨ evs[k]? = some .crashWarm)
  shapeEq : s.shapeLab = (Execution.ofList evs domB dR).shapeAt τ
  createdLab : ∀ cap, (Execution.ofList evs domB dR).createdLabelAt (toHandle cap) τ =
      cellLabel s cap
  noUnd : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)
  /-- Fresh words of A at the point are exactly the words fresh in the reading at `τ`. -/
  freshIn : ∀ l, l ∈ s.freshFree ↔ (Execution.ofList evs domB dR).FreshIn τ l

/-- The update a word shows after the events `pre` (the first `τ` of `evs`) is an update among them, and A's word
    holds its value. -/
theorem shownUpdate_vis {s : State} {evs pre : List Ev} {τ : Nat} (hvis : VisInv s pre)
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) {addr : Loc} {i : Nat}
    (hv : visibleUpdate s.durRegion pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly shp,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      (∃ l' w h e, evs[i]? = some (.drainDev l') ∧ l' = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ e.value = s.word addr ∧ w < i ∧
        (∀ w' h' e', w < w' → w' < i → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ addr) ∧
        (∀ k, w < k → k < i → evs[k]? ≠ some (.drainDev addr)) ∧
        (∀ k, w < k → k < i → evs[k]? ≠ some .crash) ∧
        (∀ k, w < k → k < i → ∀ d, evs[k]? ≠ some (.resetDev d)) ∧
        (∀ k, w < k → k < i → ∀ h' e' v, evs[k]? ≠ some (.drainDevTo h' e' v) ∨ e'.loc ≠ addr)) ∨
      (∃ h' e' v w, evs[i]? = some (.drainDevTo h' e' v) ∧ e'.loc = addr ∧
        evs[w]? = some (.devWrite h' e') ∧ e'.kind.writes = true ∧ e'.loc = addr ∧
        v = s.word addr ∧ w < i ∧
        (∀ k, w < k → k < i → evs[k]? ≠ some (.drainDev addr) ∧ evs[k]? ≠ some .crash ∧
          (∀ d, evs[k]? ≠ some (.resetDev d)) ∧
          ∀ h'' e'' v'', evs[k]? = some (.drainDevTo h'' e'' v'') → e''.loc ≠ addr)) ∨
      (∃ c base size gen owner label kind purpose dur ly shp content l,
          evs[i]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
            base ≤ l ∧ l < base + size ∧ content l = s.word addr) ∨
      (∃ l, (Execution.ofList evs domB dR).ResetsAt i l ∧ s.word addr = 0) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  have hword := hvis.word addr
  rw [hv] at hword
  rw [visibleUpdate_eq] at hv
  obtain ⟨hil, hP, _⟩ := lastWhere_some hv
  rw [Bool.and_eq_true] at hP
  have hP : effIn s.durRegion pre addr i = true ∧ survivesIn pre addr i = true := by
    have h1 := hP.1
    have h2 := hP.2
    exact ⟨h1, h2⟩
  have hiτ : i < τ := by rw [← hlen]; exact hil
  refine ⟨hiτ, ?_⟩
  have hx := hpre i hiτ
  cases hev : pre[i]? with
  | none =>
    have h1 : effIn s.durRegion pre addr i = false := by
      unfold effIn drainedAt updatesIn
      simp only [hev, zeroesIn, faultsIn, undWritesIn, setsIn, Bool.false_or, Bool.false_and]
    rw [h1] at hP
    cases hP.1
  | some x =>
    unfold effIn at hP
    unfold updatesIn drainedAt at hP
    rw [hev] at hP hx
    rw [hword]
    have hE := hP.1
    unfold effIn at hE
    rw [Bool.and_eq_true] at hE
    have h1 := hE.1
    rw [Bool.or_eq_true] at h1
    rcases h1 with hup | hdrain
    · cases x with
      | access h e a d =>
        have hU : (e.kind.writes && decide (e.loc = addr)) = true := hup
        rw [Bool.and_eq_true, decide_eq_true_eq] at hU
        exact Or.inl ⟨h, e, a, d, hx.symm, hU.1, hU.2, by simp only [valueIn, hev]⟩
      | alloc c base size gen owner label kind purpose dur ly shp =>
        exact Or.inr (Or.inl ⟨Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, hx.symm⟩,
          by simp only [valueIn, hev]⟩)
      | erase c h => exact Or.inr (Or.inl ⟨Or.inr ⟨c, h, hx.symm⟩, by simp only [valueIn, hev]⟩)
      | fault l v =>
        have hl : l = addr := by
          have h1 := hup
          simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, undWritesIn, Bool.false_or, Bool.or_false,
            decide_eq_true_eq] at h1
          exact h1
        subst hl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
        simp only [valueIn, hev]
        exact hx.symm
      | allocFresh c base size gen owner label kind purpose dur ly shp content =>
        have h1 := hup
        simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.or_false, Bool.and_eq_true,
          decide_eq_true_eq] at h1
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
          content, addr, hx.symm, h1.1, h1.2, by simp only [hword, valueIn, hev]⟩))))
      | resetDev d =>
        have hz : zeroesIn pre addr i = true := by
          have h1 := hup
          simp only [updatesIn, hev, setsIn, faultsIn, undWritesIn, Bool.or_false] at h1
          exact h1
        unfold zeroesIn at hz
        rw [hev] at hz
        obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp hz
        have hb1 : b ≤ addr := by
          have hmem := List.mem_range.mp hbmem
          omega
        cases hlast : lastCreationAt pre b i with
        | none =>
          rw [hlast] at hb
          cases hb
        | some p =>
          obtain ⟨c', sz'⟩ := p
          have hb' : decide (c' = d) && decide (addr < b + sz') = true := by
            rw [hlast] at hb
            exact hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
          obtain ⟨a, hau, _, hcreation, hno⟩ := lastCreationAt_spec hlast
          rcases hcreation with ⟨g', o', l', k', p', d', y', q', hea⟩ |
            ⟨g', o', l', k', p', d', y', q', cv', hea⟩ <;>
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨addr, ⟨d, a, c', b, sz', g', o', l', k', p', hx.symm,
              hb'.1, hb1, hb'.2, ?_, hau, ?_⟩, by simp only [hword, valueIn, hev]⟩)))))
          · exact Or.inl ⟨d', y', q', (hpre a (by omega)).symm.trans hea⟩
          · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
            exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                ((hpre a' (by omega)).trans hev'),
              fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                content' ((hpre a' (by omega)).trans hev')⟩
          · exact Or.inr ⟨d', y', q', cv', (hpre a (by omega)).symm.trans hea⟩
          · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
            exact ⟨fun hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').1
                ((hpre a' (by omega)).trans hev'),
              fun content' hev' => (hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q'').2
                content' ((hpre a' (by omega)).trans hev')⟩
      | undWrite l v => exact (huw l v i hev).elim
      | _ =>
        have h1 := hup
        simp only [updatesIn, hev, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.false_eq_true] at h1
    · cases x with
      | drainDev l' =>
        change (decide (l' = addr) && (List.range i).any (fun w => match pre[w]? with
          | some (.devWrite h eo) =>
            eo.kind.writes && decide (eo.loc = addr) &&
              ((List.range i).all fun w' =>
                match pre[w']? with
                | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = addr))
                | _ => true) &&
              ((List.range i).all fun k =>
                !(decide (w < k) && consumesAt pre addr k))
          | _ => false)) = true at hdrain
        rw [Bool.and_eq_true, decide_eq_true_eq] at hdrain
        obtain ⟨hl'eq, hdiag⟩ := hdrain
        have hex : ∃ w, lastWhere i (fun k => match pre[k]? with
            | some (.devWrite h eo) =>
              eo.kind.writes && decide (eo.loc = addr) &&
                ((List.range i).all fun w' =>
                  match pre[w']? with
                  | some (.devWrite h e') => !(decide (k < w') && e'.kind.writes && decide (e'.loc = addr))
                  | _ => true) &&
                ((List.range i).all fun k2 =>
                  !(decide (k < k2) && consumesAt pre addr k2))
            | _ => false) =
            some w := by
          cases hlw : lastWhere i (fun k => match pre[k]? with
              | some (.devWrite h eo) =>
                eo.kind.writes && decide (eo.loc = addr) &&
                  ((List.range i).all fun w' =>
                    match pre[w']? with
                    | some (.devWrite h e') => !(decide (k < w') && e'.kind.writes && decide (e'.loc = addr))
                    | _ => true) &&
                  ((List.range i).all fun k2 =>
                    !(decide (k < k2) && consumesAt pre addr k2))
              | _ => false) with
          | none =>
            exfalso
            obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdiag
            have hlt : w < i := List.mem_range.mp hwmem
            have h2 := lastWhere_none hlw w hlt
            rw [h2] at hpred
            cases hpred
          | some w => exact ⟨w, rfl⟩
        obtain ⟨w, hlw⟩ := hex
        have hlt : w < i := (lastWhere_some hlw).1
        have hpred := (lastWhere_some hlw).2.1
        cases hw2 : pre[w]? with
        | none => rw [hw2] at hpred; cases hpred
        | some e2 =>
          rw [hw2] at hpred
          cases e2 with
          | devWrite hh ee =>
            change (ee.kind.writes && decide (ee.loc = addr) &&
              ((List.range i).all fun w' =>
                match pre[w']? with
                | some (.devWrite h e') => !(decide (w < w') && e'.kind.writes && decide (e'.loc = addr))
                | _ => true) &&
              ((List.range i).all fun k =>
                !(decide (w < k) && consumesAt pre addr k))) = true at hpred
            simp only [Bool.and_eq_true] at hpred
            obtain ⟨⟨⟨hwrites, hlocl'⟩, hall1⟩, hall2⟩ := hpred
            have hlw2 : lastWhere i (fun k => match pre[k]? with
                | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l') | _ => false) = some w := by
              apply lastWhere_of hlt
              · rw [hw2]
                change (ee.kind.writes && decide (ee.loc = l')) = true
                rw [hwrites, decide_eq_true ((decide_eq_true_eq.mp hlocl').trans hl'eq.symm), Bool.and_true]
              · intro v hwv hvi
                have h1v := List.all_eq_true.mp hall1 v (List.mem_range.mpr hvi)
                cases hv2 : pre[v]? with
                | none => rfl
                | some e2 =>
                  cases e2 with
                  | devWrite hh' ee' =>
                    have h1v' : !(decide (w < v) && ee'.kind.writes && decide (ee'.loc = addr)) = true := by
                      rw [hv2] at h1v; exact h1v
                    rw [decide_eq_true hwv, Bool.true_and, Bool.not_eq_true'] at h1v'
                    change (ee'.kind.writes && decide (ee'.loc = l')) = false
                    rw [hl'eq]
                    exact h1v'
                  | _ => rfl
            refine Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, hx.symm, hl'eq,
              by rw [← hpre w (hlt.trans hiτ), hw2], hwrites, decide_eq_true_eq.mp hlocl',
              (by simp only [valueIn, hev]
                  show ee.value = ((lastWhere i fun k => match pre[k]? with
                    | some (.devWrite hh ee) => ee.kind.writes && decide (ee.loc = l') | _ => false).bind
                      fun k => match pre[k]? with
                      | some (.devWrite _ e) => some e.value | _ => none).getD 0
                  rw [hlw2]; simp only [hw2, Option.bind_some, Option.getD_some]), hlt,
              fun w' h' e' hw' hwi hev' hw'w => by
                intro heq
                have h1 := List.all_eq_true.mp hall1 w' (List.mem_range.mpr hwi)
                have hpre' : pre[w']? = some (.devWrite h' e') := by
                  rw [hpre w' (hwi.trans hiτ)]; exact hev'
                have h1' : !(decide (w < w') && e'.kind.writes && decide (e'.loc = addr)) = true := by
                  rw [hpre'] at h1; exact h1
                rw [decide_eq_true hw', hw'w, decide_eq_true heq] at h1'
                exact absurd h1' (by decide),
              fun k hk1 hk2 hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : pre[k]? = some (Ev.drainDev addr) := by
                  rw [hpre k (hk2.trans hiτ)]; exact hkEv
                have h2' : !(decide (w < k) && decide (addr = addr)) = true := by
                  rw [hev2] at h2; exact h2
                rw [decide_eq_true hk1, decide_eq_true rfl] at h2'
                exact absurd h2' (by decide),
              fun k hk1 hk2 hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : pre[k]? = some Ev.crash := by
                  rw [hpre k (hk2.trans hiτ)]; exact hkEv
                have h2' : !(decide (w < k) && true) = true := by
                  rw [hev2] at h2; exact h2
                rw [decide_eq_true hk1] at h2'
                exact absurd h2' (by decide),
              fun k hk1 hk2 d hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : pre[k]? = some (Ev.resetDev d) := by
                  rw [hpre k (hk2.trans hiτ)]; exact hkEv
                have h2' : !(decide (w < k) && true) = true := by
                  rw [hev2] at h2; exact h2
                rw [decide_eq_true hk1] at h2'
                exact absurd h2' (by decide),
              fun k hk1 hk2 h' e' v' => by
                by_cases hl : e'.loc = addr
                · exact Or.inl (fun hkEv => by
                    have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                    unfold consumesAt at h2
                    have hev2 : pre[k]? = some (Ev.drainDevTo h' e' v') := by
                      rw [hpre k (hk2.trans hiτ)]; exact hkEv
                    have h2' : !(decide (w < k) && decide (e'.loc = addr)) = true := by
                      rw [hev2] at h2; exact h2
                    rw [decide_eq_true hk1, decide_eq_true hl] at h2'
                    exact absurd h2' (by decide))
                · exact Or.inr hl⟩))
          | _ => cases hpred
      | drainDevTo h e v =>
        change (e.kind.writes && decide (e.loc = addr) && (List.range i).any (fun w => match pre[w]? with
          | some (.devWrite h' e') => decide (h' = h) && e'.same e && e'.kind.writes && decide (e'.loc = addr) &&
              ((List.range i).all fun k => !(decide (w < k) && consumesAt pre addr k))
          | _ => false)) = true at hdrain
        rw [Bool.and_eq_true, Bool.and_eq_true] at hdrain
        obtain ⟨⟨hwrites, hloc⟩, hdiag⟩ := hdrain
        obtain ⟨w, hwmem, hpred⟩ := List.any_eq_true.mp hdiag
        have hlt : w < i := List.mem_range.mp hwmem
        cases hw2 : pre[w]? with
        | none => rw [hw2] at hpred; cases hpred
        | some e2 =>
          rw [hw2] at hpred
          cases e2 with
          | devWrite hh' ee' =>
            change (decide (hh' = h) && ee'.same e && ee'.kind.writes && decide (ee'.loc = addr) &&
              ((List.range i).all fun k => !(decide (w < k) && consumesAt pre addr k))) = true at hpred
            simp only [Bool.and_eq_true] at hpred
            obtain ⟨⟨⟨⟨hh1, hsame⟩, hw2w⟩, hloc2⟩, hall2⟩ := hpred
            have hheq : hh' = h := decide_eq_true_iff.mp hh1
            have heeq : ee' = e := Event.same_eq hsame
            rw [hheq] at hw2
            rw [heeq] at hw2 hw2w hloc2
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, e, v, w, hx.symm, decide_eq_true_eq.mp hloc,
              (hpre w (hlt.trans hiτ)).symm.trans hw2, hwrites, decide_eq_true_eq.mp hloc2,
              by simp only [valueIn, hev], hlt, ?_⟩)))
            intro k hk1 hk2
            refine ⟨fun hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : pre[k]? = some (Ev.drainDev addr) := by
                  rw [hpre k (hk2.trans hiτ)]; exact hkEv
                have h2' : !(decide (w < k) && decide (addr = addr)) = true := by
                  rw [hev2] at h2; exact h2
                rw [decide_eq_true hk1, decide_eq_true rfl] at h2'
                exact absurd h2' (by decide),
              fun hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : pre[k]? = some Ev.crash := by
                  rw [hpre k (hk2.trans hiτ)]; exact hkEv
                have h2' : !(decide (w < k) && true) = true := by
                  rw [hev2] at h2; exact h2
                rw [decide_eq_true hk1] at h2'
                exact absurd h2' (by decide),
              fun d hkEv => by
                have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                unfold consumesAt at h2
                have hev2 : pre[k]? = some (Ev.resetDev d) := by
                  rw [hpre k (hk2.trans hiτ)]; exact hkEv
                have h2' : !(decide (w < k) && true) = true := by
                  rw [hev2] at h2; exact h2
                rw [decide_eq_true hk1] at h2'
                exact absurd h2' (by decide),
              fun h'' e'' v'' hkEv => by
                by_cases hl : e''.loc = addr
                · have h2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hk2)
                  unfold consumesAt at h2
                  have hev2 : pre[k]? = some (Ev.drainDevTo h'' e'' v'') := by
                    rw [hpre k (hk2.trans hiτ)]; exact hkEv
                  have h2' : !(decide (w < k) && decide (e''.loc = addr)) = true := by
                    rw [hev2] at h2; exact h2
                  rw [decide_eq_true hk1, decide_eq_true hl] at h2'
                  exact absurd h2' (by decide)
                · exact hl⟩
          | _ => cases hpred
      | _ => cases hdrain

end Gabbro.Core.AB
