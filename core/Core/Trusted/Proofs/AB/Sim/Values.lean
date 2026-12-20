module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen

/-
  The facts at a point of an A run that the simulation of an event-producing step uses (`EmitCtx`), and the
  two value facts B demands: the value A reads is the value of the update the reading names, or zero
  (`ReadValue`), and a word A reads
  besides an access shows the update the reading names, the latest surviving one, or zero, as B's coherence
  demands (`ReadsAt`).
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
      ∀ m, k < m → m < τ → evs[m]? ≠ some .crash
  endedB : ∀ c', s.ended c' = false → ∀ e, e < τ →
      (evs[e]? = some (.endCtx c') ∨ ∃ c0 hs, evs[e]? = some (.preempt c0 c' hs)) →
        ∃ k, e ≤ k ∧ k < τ ∧ evs[k]? = some .crash
  shapeEq : s.shapeLab = (Execution.ofList evs domB dR).shapeAt τ
  createdLab : ∀ cap, (Execution.ofList evs domB dR).createdLabelAt (toHandle cap) τ =
      cellLabel s cap
  noUnd : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)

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
        ∀ k, w < k → k < i → evs[k]? ≠ some .crash) ∨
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
      unfold effIn drainedAt
      rw [hev]
      rfl
    rw [h1] at hP
    cases hP.1
  | some x =>
    unfold effIn at hP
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
          change setsIn pre addr (some (Ev.fault l v)) = true at h1
          simp only [setsIn, faultsIn, undWritesIn, zeroesIn, Bool.false_or, Bool.or_false] at h1
          rw [decide_eq_true_eq] at h1
          exact h1
        subst hl
        refine Or.inr (Or.inr (Or.inr ?_))
        simp only [valueIn, hev]
        exact hx.symm
      | undWrite l v => exact (huw l v i hev).elim
      | _ =>
        have h1 := hup
        cases h1
    · unfold drainedAt at hdrain
      rw [hev] at hdrain
      cases x with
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
                exact absurd h2' (by decide)⟩))
          | _ => cases hpred
      | _ => cases hdrain

/-- The value A holds in a word is the value of the update the events `pre` name, or zero when they name none. -/
theorem readValue_vis {s : State} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} (hvis : VisInv s pre)
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR) addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  cases hv : visibleUpdate s.durRegion pre addr with
  | none =>
    have hword := hvis.word addr
    rw [hv] at hword
    have hs0 : (Execution.ofList evs domB dR).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    show s.word addr = (Execution.ofList evs domB dR).seedVal addr
    rw [hs0]
    exact hword
  | some i =>
    have hshown := shownUpdate_vis hvis hpre hlen huw hv
    rcases hshown.2 with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ |
      ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt, hlast, hnodrain, hnocrash⟩ | hf
    · exact Or.inl ⟨h, e, a, d, he, hval⟩
    · exact Or.inr (Or.inl ⟨hz, h0⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hval, he2, hw2, hl2.trans hl'eq.symm,
        hlt, fun w' h' e' hw' hwi hev' hw'w hloc =>
          hlast w' h' e' hw' hwi hev' hw'w (hloc.trans hl'eq),
        fun k hk1 hk2 hkEv => hnodrain k hk1 hk2 (by
          rw [← hl'eq]; exact hkEv),
        fun k hk1 hk2 hkEv => hnocrash k hk1 hk2 hkEv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨addr, hf⟩)))

/-- The update a word shows is an update among the events read so far, and A's word holds its value. -/
theorem shown_update {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) {addr : Loc} {i : Nat} (hv : visibleUpdate s.durRegion pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly shp,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      (∃ l' w h e, evs[i]? = some (.drainDev l') ∧ l' = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ e.value = s.word addr ∧ w < i ∧
        (∀ w' h' e', w < w' → w' < i → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ addr)) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  obtain ⟨hlt, hdisj⟩ := shownUpdate_vis E.vis E.hpre E.hlen E.noUnd hv
  refine ⟨hlt, ?_⟩
  rcases hdisj with h | h | ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast, -, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- The value A reads is the value of the update the reading names, or zero when it names none. -/
theorem readValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR) addr (visibleUpdate s.durRegion pre addr) (s.word addr) :=
  readValue_vis E.vis E.hpre E.hlen E.noUnd addr

/-- The value of a word A shows at `τ` is the value B's coherence allows there, read from the update the reading
    names: the latest update of the word that survives, or zero when none does. -/
theorem readsAt_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) (addr : Loc) :
    ReadsAt (Execution.ofList evs domB dR) τ addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  have hpre' : ∀ i, i < pre.length → evs[i]? = pre[i]? := fun i hi => (E.hpre i (E.hlen ▸ hi)).symm
  have hjR : (evs[pre.length]?).isSome = true := by rw [E.hlen]; exact E.here
  cases hv : visibleUpdate s.durRegion pre addr with
  | none =>
    have hword := E.vis.word addr
    rw [hv] at hword
    have hs0 : (Execution.ofList evs domB dR).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    refine ⟨?_, fun u hu huτ hsure => ?_⟩
    · show s.word addr = (Execution.ofList evs domB dR).seedVal addr
      rw [hs0]
      exact hword
    rw [E.durEq, visibleUpdate_eq] at hv
    have hnone := lastWhere_none hv
    have hul : u < pre.length := by rw [E.hlen]; exact E.hb u τ huτ
    rw [← E.hlen] at hsure
    have hsv := survivesIn_of_surely hpre' E.hb E.fresh E.cov hul hjR hsure
    have hup := updates_to_in hpre' E.fresh E.cov hul hu
    have := hnone u hul
    rw [hup, hsv] at this
    cases this
  | some w =>
    obtain ⟨hwτ, hcase⟩ := shownUpdate_vis E.vis E.hpre E.hlen E.noUnd hv
    have hv' := hv
    rw [E.durEq, visibleUpdate_eq] at hv'
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hv'
    rw [Bool.and_eq_true] at hP
    have hkw : keepsIn dR pre w = false := by
      have h1 := hP.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hval : (Execution.ofList evs domB dR).UpdateValue w (s.word addr) := by
      rcases hcase with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ |
        ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt, hlast, hnodrain, hnocrash⟩ | hf
      · exact Or.inl ⟨h, e, a, d, he, hval⟩
      · exact Or.inr (Or.inl ⟨hz, h0⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hval, he2, hw2, hl2.trans hl'eq.symm,
          hlt, fun w' h' e' hw' hwi hev' hw'w hloc =>
            hlast w' h' e' hw' hwi hev' hw'w (hloc.trans hl'eq),
          fun k hk1 hk2 hkEv => hnodrain k hk1 hk2 (by
            rw [← hl'eq]; exact hkEv),
          fun k hk1 hk2 hkEv => hnocrash k hk1 hk2 hkEv⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨addr, hf⟩)))
    refine ⟨updates_of_in hpre' hwl hP.1, hval, (by rw [← E.hlen]; exact hwl), fun hb => ?_,
      survives_of_in hpre' E.hb E.hlen.symm hP.2 hkw, fun u hu hwu huτ hsure => ?_⟩
    · have := E.hb _ _ hb
      omega
    · have hwu' := E.hb w u hwu
      have hul : u < pre.length := by rw [E.hlen]; exact E.hb u τ huτ
      rw [← E.hlen] at hsure
      have hsv := survivesIn_of_surely hpre' E.hb E.fresh E.cov hul hjR hsure
      have hup := updates_to_in hpre' E.fresh E.cov hul hu
      have := hmax u hwu' hul
      rw [hup, hsv] at this
      cases this

/-- An effect keeping TOCTOU freedom cites a real newest answer when it names a question: a missing
    answer would be cited as the phantom (payload `2 ^ 64`), which is not the newest received answer. -/
theorem newestReceived_some_of {s : State} {c : Ctx} {l : Ctl} {q : Reg} {a : Msg}
    (h : authMsg s c l (some q) = some a) (ht : NewestAnswer s c a) :
    ∃ m, newestReceived s c (l.reg q) = some m := by
  cases hn : newestReceived s c (l.reg q) with
  | some m => exact ⟨m, rfl⟩
  | none =>
    exfalso
    have h2 : authMsg s c l (some q) = some ⟨l.reg q, 0, 2 ^ 64⟩ := by
      simp only [authMsg, hn, Option.getD]
    rw [h2] at h
    obtain rfl : a = ⟨l.reg q, 0, 2 ^ 64⟩ := Option.some.inj h.symm
    unfold NewestAnswer at ht
    rw [show ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = (⟨l.reg q, 0, 2 ^ 64⟩ : Msg).qid)).getLast?).map Prod.snd =
        ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = l.reg q)).getLast?).map Prod.snd from rfl,
      show ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = l.reg q)).getLast?).map Prod.snd = none from hn] at ht
    cases ht

/-- The answer index the reading gives the authority an effect of A takes at `τ` is the one B's effect takes,
    when the effect cites a real newest answer. -/
theorem authIdx_take {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} {l : Ctl} {t : TCtl}
    {e : Ev} (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR τ) (hτ : evs[τ]? = some e)
    (hctx : e.ctx = c) (hhw : e.ofHw = false) (a : Option Reg)
    (hreal : ∀ q, a = some q → ∃ m, newestReceived s c (l.reg q) = some m) :
    AuthIdx (Execution.ofList evs domB dR) c τ t a
      ((authMsg s c l a).bind (answerIndex pre c)) := by
  cases a with
  | none => rfl
  | some q =>
    obtain ⟨m0, hn⟩ := hreal q rfl
    obtain ⟨hsome, _⟩ := E.take (l.reg q)
    have ham : authMsg s c l (some q) = some m0 := by
      simp only [authMsg, hn, Option.getD_some]
    unfold AuthIdx
    dsimp only
    rw [ham, Option.bind_some]
    obtain ⟨j, hj, hev, hq, hnc, hb, hncb, hmax⟩ := hsome m0 hn
    have hjp : pre[j]? = some (.recv c (toMessage m0)) := by rw [E.hpre j hj]; exact hev
    obtain ⟨k, hk, hkp, hjk⟩ := answerIndex_some hjp
    have hkl : k < τ := by
      have := (List.getElem?_eq_some_iff.mp hkp).1
      rw [E.hlen] at this
      exact this
    have hke : evs[k]? = some (.recv c (toMessage m0)) := by rw [← E.hpre k hkl]; exact hkp
    have hkj : k = j := by
      rcases Nat.eq_or_lt_of_le hjk with h | h
      · exact h.symm
      · exfalso
        have hbk : Hb (Execution.ofList evs domB dR) k τ := Hb.po ⟨hkl, _, _, hke, hτ, hctx.symm, rfl, hhw⟩
        have hnck : ¬ (Execution.ofList evs domB dR).CrashBetween k τ := by
          rintro ⟨m, hm, h1, h2⟩
          exact hnc m (by have := E.hb k m h1; omega) (E.hb m τ h2) hm
        rcases hmax k (toMessage m0) hke hq hbk hnck with h' | h'
        · omega
        · have := E.hb k j h'
          omega
    subst hkj
    refine Or.inl ⟨k, toMessage m0, hk, hev, by rw [← hrel.reg]; exact hq, hb, hncb,
      fun k' msg' he' hq' hb' hnc' => hmax k' msg' he' (by rw [hrel.reg]; exact hq') hb' hnc'⟩

/-- The answer index B's effect takes for an authority `a` at a point of A: the reading's index of the
    newest answer, or the phantom index past the end of the execution when there is none. -/
def authIdxB (x : Execution) (s : State) (c : Ctx) (l : Ctl) (pre : List Ev) : Option Reg → Option Nat
  | none => none
  | some q => match newestReceived s c (l.reg q) with
    | some m => answerIndex pre c m
    | none => some (x.size + 1)

/-- The event `e` with its cited answer index replaced by `j`. -/
def withAi (j : Option Nat) : Ev → Ev
  | .access h e _ d => .access h e j d
  | .send c m ch r _ => .send c m ch r j
  | .grant c d h _ shp => .grant c d h j shp
  | .crypto c k n p _ du nf => .crypto c k n p j du nf
  | e => e

theorem withAi_stores (j : Option Nat) (e : Ev) : (withAi j e).stores = e.stores := by
  cases e <;> rfl

theorem withAi_readsFrom (j : Option Nat) (e : Ev) (w : Nat) :
    (withAi j e).ReadsFrom w = e.ReadsFrom w := by
  cases e <;> rfl

theorem withAi_rfVisible (j : Option Nat) (e : Ev) (du : Option (Nat × Nat)) (pre' : List Ev) :
    (withAi j e).RfVisible du pre' = e.RfVisible du pre' := by
  cases e <;> rfl

/-- The answer index B's effect takes at `τ` for an authority of A, transient or not. -/
theorem authIdx_take_transient {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    {l : Ctl} {t : TCtl} {e : Ev} (hrel : CtlRel evs c τ l t) (E : EmitCtx s c evs pre domB dR τ)
    (hτ : evs[τ]? = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false) (a : Option Reg) :
    AuthIdx (Execution.ofList evs domB dR) c τ t a
      (authIdxB (Execution.ofList evs domB dR) s c l pre a) := by
  cases a with
  | none => rfl
  | some q =>
    obtain ⟨hsome, hnone⟩ := E.take (l.reg q)
    unfold AuthIdx
    cases hn : newestReceived s c (l.reg q) with
    | none =>
      refine Or.inr ⟨(Execution.ofList evs domB dR).size + 1, by simp only [authIdxB, hn],
        by have hτl := (List.getElem?_eq_some_iff.mp hτ).1; show τ < evs.length + 1; omega,
        fun k msg hk hq hb => hnone hn k msg hk (by rw [hrel.reg]; exact hq) hb⟩
    | some m0 =>
      obtain ⟨j, hj, hev, hq, hnc, hb, hncb, hmax⟩ := hsome m0 hn
      have hjp : pre[j]? = some (.recv c (toMessage m0)) := by rw [E.hpre j hj]; exact hev
      obtain ⟨k, hk, hkp, hjk⟩ := answerIndex_some hjp
      have hkl : k < τ := by
        have := (List.getElem?_eq_some_iff.mp hkp).1
        rw [E.hlen] at this
        exact this
      have hke : evs[k]? = some (.recv c (toMessage m0)) := by rw [← E.hpre k hkl]; exact hkp
      have hkj : k = j := by
        rcases Nat.eq_or_lt_of_le hjk with h | h
        · exact h.symm
        · exfalso
          have hbk : Hb (Execution.ofList evs domB dR) k τ := Hb.po ⟨hkl, _, _, hke, hτ, hctx.symm, rfl, hhw⟩
          have hnck : ¬ (Execution.ofList evs domB dR).CrashBetween k τ := by
            rintro ⟨m, hm, h1, h2⟩
            exact hnc m (by have := E.hb k m h1; omega) (E.hb m τ h2) hm
          rcases hmax k (toMessage m0) hke hq hbk hnck with h' | h'
          · omega
          · have := E.hb k j h'
            omega
      subst hkj
      refine Or.inl ⟨k, toMessage m0, by simp only [authIdxB, hn, hk], hev,
        by rw [← hrel.reg]; exact hq, hb, hncb,
        fun k' msg' he' hq' hb' hnc' => hmax k' msg' he' (by rw [hrel.reg]; exact hq') hb' hnc'⟩

end Gabbro.Core.AB
