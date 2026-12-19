module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ClassReachA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Machine-A invariant for `p_preempt` from a free admissible start: the reference part is
  the canonical `PMRefInv`, the program-counter, started/ended and spawner correlations are
  the canonical ones of `PmInv`, and the register clause keeps only what the text decides
  before it reads: context `0`'s register `0` is `2` at addresses `5`, `6`, `7` (after the
  opening `const 2`) and `0` at addresses `8`, `9`, `10` (after the `preempt` and the
  overwriting `const 0`), with the phantom label `1 <<< 64` at address `8`; every other
  number or handle register stays free — context `0`'s before the first `const` and the
  registers it never writes, context `2`'s throughout (its loop send reads its free
  register `0`, so the classified send carries that free value), and every other context's.
  The remaining label, message and taken bookkeeping stays canonical.
-/

/-- The invariant of control states reachable at `p_preempt` from a free start. -/
def PmInvFree (u : CSys) : Prop :=
  PMRefInv u.ref ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨
    (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 → u.ref.started 2 = false) ∧
  ((u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 → u.ref.ended 2 = true) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 →
    u.ref.ended 2 = false) ∧
  ((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 →
    u.ref.started 2 = true) ∧
  (u.ref.ended 0 = false ∨ (u.ctl 0).pc = 10) ∧
  ((u.ctl 2).pc = 11 ∨ (u.ctl 2).pc = 12) ∧ (∀ c, c ≠ 0 ∧ c ≠ 2 → (u.ctl c).pc = 4) ∧
  (∀ c r, (c = 0 ∧ r = 0 ∧ ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7) →
      (u.ctl c).reg r = 2) ∧
    (c = 0 ∧ r = 0 ∧ ((u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10) →
      (u.ctl c).reg r = 0) ∧
    (u.ctl c).lab r = (if c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8 then 1 <<< 64 else 0) ∧
    (u.ctl c).rel r = false ∧ (u.ctl c).msg r = none ∧
    (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []) ∧
  ((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 →
    u.ref.spawner 2 = some 0)

/-- A reference step of a run at `p_preempt` from a free start: as `PmAllowedStep`, except
    context `2`'s loop send carries its free register `0`. -/
def PmAllowedStepFree (r : Step) : Prop :=
  r = .send 0 ⟨2, 0, 2⟩ 0 false none ∨ r = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
  (∃ q, r = .send 2 ⟨q, 0, q⟩ 0 false none) ∨ r = .spawn 0 2 0 ∨ (∃ shp, r = .preempt 0 2 shp) ∨
  (∃ shp, r = .endCtx 0 shp) ∨
  (∃ c d rd, r = .tick c d rd ∧ (c = 0 ∨ c = 2)) ∨
  (∃ c cell w, r = .touch c cell w ∧ (c = 0 ∨ c = 2)) ∨
  (∃ c m, r = .recv c m ∧ (c = 0 ∨ c = 2) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  r = .crash ∨ (∃ l, r = .writeBack l) ∨
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)) ∨
      (c = 2 ∧ (pc = 11 ∨ pc = 12)))) ∨
  (∃ cell w, r = .noise cell w) ∨ ∃ l, r = .drainDev l

/-- An event at `p_preempt` from a free start: as `PmEvForm`, except context `2`'s loop
    send carries its free register `0`. -/
def PmEvFormFree (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w, e = some (.act 0 none false d cell w false) ∧
    ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 8)) ∨
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 0).pc = 5) ∨
  (∃ d cell w, e = some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 0).pc = 9) ∨
  (∃ d cell w, e = some (.act 0 (some (.spawn 0 2 0)) true d cell w false) ∧
    (u.ctl 0).pc = 6 ∧ u.ref.started 2 = false) ∨
  (∃ d cell w shp, e = some (.act 0 (some (.preempt 0 2 shp)) true d cell w false) ∧
    (u.ctl 0).pc = 7 ∧ u.ref.started 2 = true ∧ u.ref.ended 2 = false) ∨
  (∃ d cell w shp, e = some (.act 0 (some (.endCtx 0 shp)) true d cell w false) ∧
    (u.ctl 0).pc = 10) ∨
  (∃ q d cell w, e = some (.act 2 (some (.send 2 ⟨q, 0, q⟩ 0 false none)) true d cell w false) ∧
    (u.ctl 2).pc = 11) ∨
  (∃ d cell w, e = some (.act 2 none false d cell w false) ∧ (u.ctl 2).pc = 12) ∨
  (∃ c m, e = some (.env (.recv c m)) ∧ (c = 0 ∨ c = 2) ∧ m.label = 0 ∧
    m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) ∧
    ((c = 0 ∧ (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)) ∨
      (c = 2 ∧ (pc = 11 ∨ pc = 12)))) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ ∃ l, e = some (.env (.drainDev l))

/-- The steps a classified free-start event at `p_preempt` emits are allowed steps. -/
theorem pm_allowed_emit_free {u : CSys} {e : Option CEv} (he : PmEvFormFree u e) :
    ∀ st ∈ CEv.emit e, PmAllowedStepFree st := by
  intro st hst
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, shp, rfl, -, -, -⟩ |
    ⟨d, cell, w, shp, rfl, -⟩ | ⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨c, m, rfl, hc, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨c, pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, d, false, rfl, Or.inl rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl, Or.inl rfl⟩)))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, d, false, rfl, Or.inr rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, cell, w, rfl, Or.inr rfl⟩)))))))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, d, false, rfl, Or.inr rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, cell, w, rfl, Or.inr rfl⟩)))))))
  · rcases hst with rfl
    have hc02 : c = 0 ∨ c = 2 := hc
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, m, rfl, hc02, hl, hp⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨c, pc, n, cell, w, sc, ds, rfl, hpc⟩)))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨cell, w, rfl⟩))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨l, rfl⟩))))))))))))

/-- The canonical reference invariant at a catalogue-conformant free start of
    `p_preempt` (no durable region, every domain `0`). -/
theorem pmRefInvFree_init {s : State} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdurn : s.durRegion = none) :
    PMRefInv s := by
  obtain ⟨hcells, hword, hheld, hended, -, -, -, -, -, hlocks, hasked, -, hdurableS, hdirty,
    hreceived, hprompted, haskedBy, -, -, -, hstarted, -, -, -, hstartDom, -, -, hticket, -, -,
    -, -, -, -, -, -, hdevCache, hdevPending⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdurn]
  refine ⟨?_, ?_, fun c _ => congrFun hended c, hdom, fun c => (congrFun hstartDom c).trans (hdom c),
    fun l => congrFun hcells l, fun l => ?_, fun l => ?_, hdurn, hasked, haskedBy, hprompted,
    hdirty, fun lk => congrFun hlocks lk, fun c lk => congrFun (congrFun hticket c) lk,
    fun c => congrFun hheld c, ?_, hdevPending⟩
  · rw [congrFun hstarted 0]
    rfl
  · intro c hc
    rw [congrFun hstarted c]
    show decide (c = 0) = false
    simp only [hc.1, ↓reduceIte]
    rfl
  · rw [congrFun hword l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · rw [congrFun hdurableS l]
    exact if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h))
  · intro p hp
    rw [hreceived] at hp
    cases hp

/-- A free admissible start at `p_preempt` keeps the free-start invariant. -/
theorem pmInvFree_init {M : CodeModel} (hE : M.elaborate = elaborateText) {s : State}
    {ctl : Ctx → Ctl} (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_preempt)
    (hdurn : s.durRegion = none) (hctl : AdmissibleCtl (M.code p_preempt) ctl) :
    PmInvFree ⟨s, ctl, fun _ => 0, []⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, -⟩ :=
    pPreempt_declAt
  have hsA := hs
  obtain ⟨-, -, hheld, hended, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstarted, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hs
  have hcode : M.code p_preempt = elaborateText p_preempt := pPreempt_code_of hE
  have hdom0 : ∀ c, s.dom c = 0 := fun c => (congrFun hdom c).trans (hdomains c)
  have hpc0 : (ctl 0).pc = 4 := by
    have h := (hctl 0).1
    rw [hcode, pPreempt_entry_all] at h
    simpa only [show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte] using h
  have hpc2 : (ctl 2).pc = 11 := by
    have h := (hctl 2).1
    rw [hcode, pPreempt_entry_all] at h
    simpa only [↓reduceIte] using h
  refine ⟨pmRefInvFree_init hsA hdom0 hdurn, Or.inl hpc0, ?_, ?_, ?_, ?_, ?_, Or.inl hpc2, ?_, ?_,
    ?_⟩
  · intro _
    show s.started 2 = false
    rw [congrFun hstarted 2]
    rfl
  · intro h
    exfalso
    rw [hpc0] at h
    rcases h with h | h | h <;> omega
  · intro _
    exact congrFun hended 2
  · intro h
    exfalso
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega
  · exact Or.inl (congrFun hended 0)
  · intro c hc
    have h := (hctl c).1
    rw [hcode, pPreempt_entry_all] at h
    simpa only [hc.2, ↓reduceIte] using h
  · intro c r
    refine ⟨fun hcond => ?_, fun hcond => ?_, ?_, (hctl c).2.1 r |>.2.2.2.1,
      (hctl c).2.1 r |>.2.2.2.2.1, (hctl c).2.1 r |>.2.1, (hctl c).2.1 r |>.2.2.1,
      (hctl c).2.1 r |>.2.2.2.2.2, (hctl c).2.2⟩
    · exfalso
      rw [hpc0] at hcond
      rcases hcond.2.2 with h | h | h <;> omega
    · exfalso
      rw [hpc0] at hcond
      rcases hcond.2.2 with h | h | h <;> omega
    · rw [if_neg (fun h => by rw [hpc0] at h; omega)]
      exact (hctl c).2.1 r |>.1
  · intro h
    exfalso
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega

/-- The context starting in a free-start invariant state of `p_preempt` is `0` or `2`. -/
theorem pm_ctx_started_free {u : CSys} (hu : PmInvFree u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 ∨ c = 2 := by
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · by_cases hc2 : c = 2
    · exact Or.inr hc2
    · have hfalse := hu.1.2.1 c ⟨hc0, hc2⟩
      rw [hfalse] at hst
      cases hst

end Gabbro.Core.Goal.M1
