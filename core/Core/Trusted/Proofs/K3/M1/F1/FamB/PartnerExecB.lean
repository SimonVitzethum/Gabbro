module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.ThreadPartnerB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Executions of a partner (assignment K3-W1c, part 4): a partner execution of a family
  program is again an execution of that program. Well-formedness and the hand-over are
  from `PartnerHandB`, threads from `ThreadPartnerB`; the runtime conditions and
  multi-copy atomicity are vacuous at the classified forms (no access, allocation,
  lock or join event occurs), except crash totality, which transfers by happens-before
  agreement. Answers keep their declared label and stay words.
-/

/-- The classified form of a partner event is the classified form: answers keep their
    question, label and word bound. -/
theorem f1BEventForm_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {head lbl ch : Nat}
    {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e) {i : Nat} {e : Ev}
    (hi : (recvMap φ x).event i = some e) : f1BEventForm head lbl ch qlab e := by
  obtain ⟨e0, hi0, rfl⟩ := recvMap_event_preimage hi
  have hf := hform i e0 hi0
  rcases hf with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    exact Or.inl rfl
  · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    exact Or.inr (Or.inl ⟨d, rd, rfl⟩)
  · rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · rcases hφ i (.recv 0 m) with h1 | ⟨c0, m0, m', he, h2, hqid, hlab, hpay⟩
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

/-- The runtime conditions of a partner execution of a family program: every field but
    crash totality quantifies over access, allocation, lock or join events, none of
    which occur; crash totality transfers by happens-before agreement. -/
theorem runtime_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {φ : Nat → Ev → Ev} (hφ : recvOnly φ)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) : Runtime (recvMap φ x) := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  have hformz : ∀ i e, (recvMap φ x).event i = some e → f1BEventForm head lbl ch qlab e :=
    fun i e hi => f1BEventForm_recvMap hφ hform hi
  have hno_access : ∀ i hh e a d, (recvMap φ x).event i ≠ some (.access hh e a d) := by
    intro i hh e a d hi
    rcases hformz i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_alloc : ∀ i c base size gen owner label kind purpose dur ly shp,
      (recvMap φ x).event i ≠ some (.alloc c base size gen owner label kind purpose dur ly shp) := by
    intro i c base size gen owner label kind purpose dur ly shp hi
    rcases hformz i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockAcquire : ∀ i c l r, (recvMap φ x).event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hformz i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockWait : ∀ i c l, (recvMap φ x).event i ≠ some (.lockWait c l) := by
    intro i c l hi
    rcases hformz i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_join : ∀ i c c', (recvMap φ x).event i ≠ some (.join c c') := by
    intro i c c' hi
    rcases hformz i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hcrash : ∀ k, (recvMap φ x).event k = some .crash ↔ x.event k = some .crash :=
    fun k => recvMap_event_eq_of_not_recv hφ (fun c m hc => by cases hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b s g o l kk pp hh => ?_, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2
      hh1 hh2 _ _ _ => ?_⟩
    · obtain ⟨c, dur, ly, _, ha⟩ := hh
      exact (hno_alloc a c _ s g o l kk pp dur ly _ ha).elim
    · obtain ⟨c, dur, ly, _, ha⟩ := hh1
      exact (hno_alloc a c _ s1 g1 o1 l1 k1 p1 dur ly _ ha).elim
  · intro a b c1 c2 base s1 s2 g o1 o2 l1 l2 k1 k2 p1 p2 d1 d2 y1 y2 q1 q2 _ ha hb
    exact (hno_alloc a c1 base s1 g o1 l1 k1 p1 d1 y1 _ ha).elim
  · intro j hh e a d i hi
    exact (hno_access j hh e a d hi).elim
  · intro j hh e a d w hi
    exact (hno_access j hh e a d hi).elim
  · intro i j c c' l r r' hi _
    exact (hno_lockAcquire i c l r hi).elim
  · intro j hh e a d hi
    exact (hno_access j hh e a d hi).elim
  · intro k i hk hi hik
    have hk0 := (hcrash k).mp hk
    rcases hx.1.2.2.1.crashTotal k i hk0 hi hik with hc | hc
    · exact Or.inl ((hb_recvMap hφ x).mpr hc)
    · exact Or.inr ((hb_recvMap hφ x).mpr hc)
  · intro i j c c' l hi
    exact (hno_lockWait i c l hi).elim
  · intro w1 w2 a2 c1 c2 l r2 hi
    exact (hno_lockWait w1 c1 l hi).elim
  · refine ⟨fun _ _ => False, fun i h => h, fun i j k _ h => h, ?_, ?_, ?_⟩
    · intro i j hi _
      obtain ⟨hh, e, a, d, hev, -⟩ := hi
      exact (hno_access i hh e a d hev).elim
    · intro i j hi _ _
      obtain ⟨hh, e, a, d, hev, -⟩ := hi
      exact (hno_access i hh e a d hev).elim
    · intro j hh e a d w v hi
      exact (hno_access j hh e a d hi).elim
  · intro j c c' hi
    exact (hno_join j c c' hi).elim
  · intro a c l r hi
    exact (hno_lockAcquire a c l r hi).elim
  · intro w1 w2 c l hi
    exact (hno_lockWait w1 c l hi).elim

/-- Multi-copy atomicity of a partner execution of a family program: no access occurs,
    so the empty order works. -/
theorem mca_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {head lbl ch : Nat}
    {qlab : Nat → Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    (outside : Ctx → Bool) : (recvMap φ x).MultiCopyAtomic outside := by
  have hformz : ∀ i e, (recvMap φ x).event i = some e → f1BEventForm head lbl ch qlab e :=
    fun i e hi => f1BEventForm_recvMap hφ hform hi
  have hno_access : ∀ i hh e a d, (recvMap φ x).event i ≠ some (.access hh e a d) := by
    intro i hh e a d hi
    rcases hformz i _ hi with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  refine ⟨fun _ _ => False, fun i h => h, fun i j k _ h => h, ?_, ?_, ?_, ?_⟩
  · intro i j hi _
    rcases hi with ⟨hh, e, a, d, hev, -⟩ | ⟨hh, e, a, d, hev, -, -⟩
    · exact (hno_access i hh e a d hev).elim
    · exact (hno_access i hh e a d hev).elim
  · intro i j hi _ _
    rcases hi with ⟨hh, e, a, d, hev, -⟩ | ⟨hh, e, a, d, hev, -, -⟩
    · exact (hno_access i hh e a d hev).elim
    · exact (hno_access i hh e a d hev).elim
  · intro j hh e a d w v hi
    exact (hno_access j hh e a d hi).elim
  · intro j hh e a d v hi
    exact (hno_access j hh e a d hi).elim

/-- An execution of a family program under a partner map is again an execution:
    well-formedness, domains, runtime, hardware clauses, threads and the canonical
    hand-over all transfer. -/
theorem executionOf_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {φ : Nat → Ev → Ev} (hφ : recvOnly φ)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) :
    ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance (M.initDom p) (recvMap φ x) := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  obtain ⟨hwf, hdom0, hrun, hfault, hcrashx, hmca, hnoise, hwb, hdrain, hdevW, hctxs, hhand⟩ := hx.1
  have hnr : ∀ {k : Nat} {e : Ev}, (∀ c m, e ≠ .recv c m) →
      ((recvMap φ x).event k = some e ↔ x.event k = some e) :=
    fun hk => recvMap_event_eq_of_not_recv hφ hk
  have hctxs' : ∀ c, ∃ evs, (recvMap φ x).EventsOf c evs ∧
    ((M.decl p).outside c = false → Thread (recvMap φ x) (M.code p) h c (TCtl.init (M.code p) c) evs ∧
      (c ≠ 0 → ∀ pp ∈ evs, pp.2 ≠ .crash → ∃ s c₀ d, (recvMap φ x).event s = some (.spawn c₀ c d) ∧ Hb (recvMap φ x) s pp.1 ∧
        ¬ (recvMap φ x).CrashBetween s pp.1) ∧
      (∀ j c₀ hs shp, (recvMap φ x).event j = some (.preempt c₀ c hs shp) → ∀ pp ∈ evs, j < pp.1 →
        (∃ m, pp.2 = .recv c m) ∨ pp.2 = .crash ∨ ∃ k, j < k ∧ k < pp.1 ∧ (recvMap φ x).event k = some .crash) ∧
      ∀ j c₀ hs shp, (recvMap φ x).event j = some (.preempt c₀ c hs shp) → ∀ pp ∈ evs, pp.1 < j →
        (∀ q ∈ evs, pp.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
        (∃ m, pp.2 = .recv c m) ∨ pp.2 = .crash ∨ (∃ cell w, pp.2 = .touch c cell w) ∨
        (∃ pc n cell w sc ds, pp.2 = .spec c pc n cell w sc ds) ∨ ∃ pc r v h, pp.2 = .glitch c pc r v h) ∧
    ((M.decl p).outside c = true → ∀ pp ∈ evs, (∃ m, pp.2 = .recv c m) ∨ (∃ hh e, pp.2 = .access hh e none 0 ∧
      (e.kind = .write ∨ e.kind = .read) ∧ e.order = .rlx ∧ e.label = 0 ∧ (h.confined c = true → (recvMap φ x).Holds c hh pp.1 ∧ (e.kind = .write → hh.write = true) ∧
        ((∀ r c' h' shp, r < pp.1 → (recvMap φ x).event r = some (.revoke c' h' shp) → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) ∨
        (h.iommuFlushOnRevoke = false ∧ ∃ r c' h' shp, r < pp.1 ∧ (recvMap φ x).event r = some (.revoke c' h' shp) ∧ h'.base = hh.base ∧ h'.gen = hh.gen ∧
          ∀ f, r < f → f < pp.1 → (recvMap φ x).event f ≠ some (.flushDev c hh.base hh.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (recvMap φ x).event n = some (.alloc c' hh.base size hh.gen o lb k pu du ly shp) ∧
          OnPages h hh.base size e.loc ∧
          ((∀ r c' h' shp, r < pp.1 → (recvMap φ x).event r = some (.revoke c' h' shp) → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) →
            hh.base ≤ e.loc → e.loc < hh.base + size → ly (e.loc - hh.base) = some (e.ty, e.width)))) ∨
      (∃ hh e, pp.2 = .devWrite hh e ∧ e.kind = .write ∧ h.dmaCoherent = false ∧ e.order = .rlx ∧ e.label = 0 ∧
        (h.confined c = true → (recvMap φ x).Holds c hh pp.1 ∧ hh.write = true ∧
        ((∀ r c' h' shp, r < pp.1 → (recvMap φ x).event r = some (.revoke c' h' shp) → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) ∨
        (h.iommuFlushOnRevoke = false ∧ ∃ r c' h' shp, r < pp.1 ∧ (recvMap φ x).event r = some (.revoke c' h' shp) ∧ h'.base = hh.base ∧ h'.gen = hh.gen ∧
          ∀ f, r < f → f < pp.1 → (recvMap φ x).event f ≠ some (.flushDev c hh.base hh.gen))) ∧
        ∃ n c' size o lb k pu du ly shp, (recvMap φ x).event n = some (.alloc c' hh.base size hh.gen o lb k pu du ly shp) ∧
          OnPages h hh.base size e.loc ∧
          ((∀ r c' h' shp, r < pp.1 → (recvMap φ x).event r = some (.revoke c' h' shp) → ¬ (h'.base = hh.base ∧ h'.gen = hh.gen)) →
            hh.base ≤ e.loc → e.loc < hh.base + size → ly (e.loc - hh.base) = some (e.ty, e.width)))) ∨
        pp.2 = .crash ∨
      (∃ base size gen owner label purpose,
        pp.2 = .alloc c base size gen owner label .data purpose 0 (rawLayout size) label ∧
        (∀ b n, (recvMap φ x).durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
        0 < size ∧ base % h.pageWords = 0 ∧ size % h.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        gen = (((recvMap φ x).cellsAt pp.1 base).elim 0 fun c => c.2.1 + 1) ∧ label = (M.decl p).clearance c) ∨
      (∃ d h shp, pp.2 = .grant c d h none shp ∧ shp = (M.decl p).clearance c ∧ (M.decl p).outside d = false ∧ (M.decl p).device d = false ∧ (recvMap φ x).Holds c h pp.1 ∧
        (recvMap φ x).LiveAt pp.1 h.base h.gen) ∨
      (∃ d h shp, pp.2 = .share c d h shp ∧ shp = (M.decl p).clearance c ∧ (M.decl p).outside d = false ∧ (M.decl p).device d = false ∧ (recvMap φ x).Holds c h pp.1 ∧
        (recvMap φ x).LiveAt pp.1 h.base h.gen) ∨
      (∃ c' hs shp, pp.2 = .preempt c c' hs shp ∧ (M.decl p).outside c' = false ∧ h.noSignals = false) ∨
      (∃ l g, pp.2 = .flushDev c l g)) := by
    intro c
    obtain ⟨evs, hevOf, hinfo⟩ := hctxs c
    refine ⟨evs.map (fun p => (p.1, φ p.1 p.2)), eventsOf_recvMap hφ hevOf, ?_, fun htrue => ?_⟩
    · intro _
      obtain ⟨hth, hspawn, hpre1, hpre2⟩ := hinfo.1 (hout c)
      refine ⟨thread_recvMap hφ hform hInstr hentry hcpu hth (f1BInv_init hentry c), ?_, ?_, ?_⟩
      · intro hc0 p hp hnc
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hnc0 : q.2 ≠ .crash := by
          intro hcr
          apply hnc
          rw [hcr]
          exact recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)
        obtain ⟨s, c0, d, hs, hhb, hcb⟩ := hspawn hc0 q hq hnc0
        refine ⟨s, c0, d, (hnr (fun c1 m hc => by cases hc)).mpr hs,
          (hb_recvMap hφ x).mpr hhb, fun hc => hcb ((crashBetween_recvMap hφ x).mp hc)⟩
      · intro j c0 hs shp hj p hp hlt
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hj0 := (hnr (fun c1 m hc => by cases hc)).mp hj
        rcases hpre1 j c0 hs shp hj0 q hq hlt with ⟨m, hm⟩ | hm | ⟨k, hk1, hk2, hk3⟩
        · refine Or.inl ?_
          rcases hφ q.1 q.2 with h1 | ⟨c1, m1, m2, he, h2, -, -, -⟩
          · exact ⟨m, by show φ q.1 q.2 = .recv c m; rw [h1]; exact hm⟩
          · rw [he] at hm
            cases hm
            exact ⟨m2, h2⟩
        · refine Or.inr (Or.inl ?_)
          rw [hm]
          exact recvOnly_of_ne_recv hφ (fun c1 m hc => by cases hc)
        · refine Or.inr (Or.inr ⟨k, hk1, hk2, ?_⟩)
          exact (hnr (fun c1 m hc => by cases hc)).mpr hk3
      · intro j c0 hs shp hj p hp hlt hall
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hj0 := (hnr (fun c1 m hc => by cases hc)).mp hj
        have hall0 : ∀ q0 ∈ evs, q.1 < q0.1 → q0.1 < j → ∃ m, q0.2 = .recv c m := by
          intro q0 hq0 hlt1 hlt2
          obtain ⟨m', hm'⟩ := hall (q0.1, φ q0.1 q0.2)
            (List.mem_map.mpr ⟨q0, hq0, rfl⟩) hlt1 hlt2
          rcases hφ q0.1 q0.2 with h1 | ⟨c1, m1, m2, he, h2, -, -, -⟩
          · rw [h1] at hm'
            exact ⟨m', hm'⟩
          · rw [h2] at hm'
            cases hm'
            exact ⟨m1, he⟩
        rcases hpre2 j c0 hs shp hj0 q hq hlt hall0 with ⟨m, hm⟩ | hm | ⟨cell, w, hm⟩ |
          ⟨pc, n, cell, w, sc, ds, hm⟩ | ⟨pc, r, v, hh, hm⟩
        · refine Or.inl ?_
          rcases hφ q.1 q.2 with h1 | ⟨c1, m1, m2, he, h2, -, -, -⟩
          · exact ⟨m, by show φ q.1 q.2 = .recv c m; rw [h1]; exact hm⟩
          · rw [he] at hm
            cases hm
            exact ⟨m2, h2⟩
        · refine Or.inr (Or.inl ?_)
          rw [hm]
          exact recvOnly_of_ne_recv hφ (fun c1 m hc => by cases hc)
        · refine Or.inr (Or.inr (Or.inl ⟨cell, w, ?_⟩))
          have hfix : φ q.1 q.2 = q.2 :=
            recvOnly_of_ne_recv hφ (fun c1 m hc => by rw [hc] at hm; cases hm)
          rw [hfix]
          exact hm
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, ?_⟩)))
          have hfix : φ q.1 q.2 = q.2 :=
            recvOnly_of_ne_recv hφ (fun c1 m hc => by rw [hc] at hm; cases hm)
          rw [hfix]
          exact hm
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, r, v, hh, ?_⟩)))
          have hfix : φ q.1 q.2 = q.2 :=
            recvOnly_of_ne_recv hφ (fun c1 m hc => by rw [hc] at hm; cases hm)
          rw [hfix]
          exact hm
    · rw [hout c] at htrue
      cases htrue
  refine ⟨wellFormed_recvMap hφ hwf, hdom0, runtime_recvMap hφ hInstr hentry hout hlabel hcpu hx,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hctxs', ?_⟩
  · intro i l v hi
    exact hfault i l v ((hnr (fun c m hc => by cases hc)).mp hi)
  · intro i hi
    exact hcrashx i ((hnr (fun c m hc => by cases hc)).mp hi)
  · intro _
    exact mca_recvMap hφ hform (M.decl p).outside
  · intro i cell w hi
    exact hnoise i cell w ((hnr (fun c m hc => by cases hc)).mp hi)
  · intro i l hi
    exact hwb i l ((hnr (fun c m hc => by cases hc)).mp hi)
  · intro i l hi
    exact hdrain i l ((hnr (fun c m hc => by cases hc)).mp hi)
  · intro i h e hi
    exact hdevW i h e ((hnr (fun c m hc => by cases hc)).mp hi)
  · funext i j
    rw [show (recvMap φ x).handoff = x.handoff from rfl, hhand]
    exact propext (canonicalHandoff_recvMap hφ x).symm

/-- An execution of a family program under a partner map is again an execution of the
    program: answers keep their declared label and stay words, accesses and faults are
    unchanged. -/
theorem execsB_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    {φ : Nat → Ev → Ev} (hφ : recvOnly φ)
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) : M.execsB p h (recvMap φ x) := by
  have hx0 := hx
  obtain ⟨-, hdurable, hrecv, haccess, hfault, halloc⟩ := hx
  have hnr : ∀ {k : Nat} {e : Ev}, (∀ c m, e ≠ .recv c m) →
      ((recvMap φ x).event k = some e ↔ x.event k = some e) :=
    fun hk => recvMap_event_eq_of_not_recv hφ hk
  refine ⟨executionOf_recvMap hφ hInstr hentry hout hlabel hcpu hx0, hdurable, ?_, ?_, ?_, ?_⟩
  · intro i c m' hi
    obtain ⟨m, hi0, hqid, hlab⟩ := recvMap_event_recv_elim hφ hi
    obtain ⟨hlab2, hpay2⟩ := hrecv i c m hi0
    refine ⟨by rw [hlab, hlab2, hqid], ?_⟩
    rcases hφ i (.recv c m) with h1 | ⟨c0, m0, m2, he, h2, -, -, hpay⟩
    · have he2 : (recvMap φ x).event i = some (.recv c m) := by
        show (x.event i).map (φ i) = some (.recv c m)
        rw [hi0, Option.map_some, h1]
      rw [he2] at hi
      cases hi
      exact hpay2
    · cases he
      have he2 : (recvMap φ x).event i = some (.recv c m2) := by
        show (x.event i).map (φ i) = some (.recv c m2)
        rw [hi0, Option.map_some, h2]
      rw [he2] at hi
      cases hi
      exact hpay
  · intro i hh e a d hi hout'
    exact haccess i hh e a d ((hnr (fun c m hc => by cases hc)).mp hi) hout'
  · intro i l v hi
    exact hfault i l v ((hnr (fun c m hc => by cases hc)).mp hi)
  · intro i c base size gen owner label kind purpose dur ly shp hi hout'
    obtain ⟨hlab, hown, hgr, hsh⟩ := halloc i c base size gen owner label kind purpose dur ly shp
      ((hnr (fun c0 m hc => by cases hc)).mp hi) hout'
    refine ⟨hlab, hown, fun i c d hh a shp hi hout' =>
      hgr i c d hh a shp ((hnr (fun c0 m hc => by cases hc)).mp hi) hout',
      fun i c d hh shp hi hout' =>
        hsh i c d hh shp ((hnr (fun c0 m hc => by cases hc)).mp hi) hout'⟩

end Gabbro.Core.Goal.M1.FamB
