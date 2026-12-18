module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.ClassReachA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Machine-A invariant for `p_spawnjoin` from a free admissible start: the reference part is
  the canonical `SJRefInv` (a catalogue-conformant start at the declared domains with no
  durable region is empty), the program-counter and started/ended correlations are the
  canonical ones of `SjInv`, and the register clause keeps only what the text decides before
  it reads: context `0`'s register `0` is `1` once the opening `const` has passed (address
  other than `4`), while every other number or handle register of context `0` (before the
  `const` writes register `0`, and the registers the text never writes), of context `1`
  (whose `stop` reads nothing; a spawn does not reset the spawned control) and of every
  other context stays free. The label, message and taken bookkeeping stays canonical, as
  `AdmissibleCtl` hands it over and the instructions preserve it.
-/

/-- The invariant of control states reachable at `p_spawnjoin` from a free start. -/
def SjInvFree (u : CSys) : Prop :=
  SJRefInv u.ref ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨
    (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 12 ∨
    (u.ctl 0).pc = 13) ∧
  ((u.ctl 0).pc = 4 ∨ (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 → u.ref.started 1 = false) ∧
  ((u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 →
    u.ref.ended 1 = true) ∧
  ((u.ctl 0).pc = 7 ∨ (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10 ∨
    (u.ctl 0).pc = 12 ∨ (u.ctl 0).pc = 13 → u.ref.started 1 = true) ∧
  (u.ctl 1).pc = 11 ∧ (∀ c, c ≠ 0 ∧ c ≠ 1 → (u.ctl c).pc = 4) ∧
  ∀ c r, (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc ≠ 4 → (u.ctl c).reg r = 1) ∧
    (u.ctl c).lab r = 0 ∧ (u.ctl c).rel r = false ∧
    (u.ctl c).msg r = none ∧ (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    (u.ctl c).taken r = 0 ∧ (u.ctl c).ctl = []

/-- The canonical reference invariant at a catalogue-conformant free start of
    `p_spawnjoin` (no durable region, every domain `0`). -/
theorem sjRefInvFree_init {s : State} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdurn : s.durRegion = none) :
    SJRefInv s := by
  obtain ⟨hcells, hword, hheld, hended, -, -, -, -, -, hlocks, hasked, -, hdurableS, hdirty,
    hreceived, hprompted, haskedBy, -, -, -, hstarted, -, -, -, hstartDom, -, -, hticket, -, -,
    -, -, -, -, -, -, hdevCache, hdevPending⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdurn]
  refine ⟨?_, ?_, fun c _ => congrFun hended c, hdom, fun c => (congrFun hstartDom c).trans (hdom c),
    fun l => congrFun hcells l, fun l => ?_, fun l => ?_, hdurn, hasked, haskedBy, hprompted,
    hdirty, fun lk => congrFun hlocks lk, fun c lk => congrFun (congrFun hticket c) lk,
    fun c => congrFun hheld c, ?_, hdevPending, hdevCache⟩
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

/-- A free admissible start at `p_spawnjoin` keeps the free-start invariant. -/
theorem sjInvFree_init {M : CodeModel} (hE : M.elaborate = elaborateText) {s : State}
    {ctl : Ctx → Ctl} (hs : AdmissibleStart s) (hdom : s.dom = M.initDom p_spawnjoin)
    (hdurn : s.durRegion = none) (hctl : AdmissibleCtl (M.code p_spawnjoin) ctl) :
    SjInvFree ⟨s, ctl, fun _ => 0, []⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, -⟩ :=
    pSpawnJoin_declAt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstarted, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := hs
  have hcode : M.code p_spawnjoin = elaborateText p_spawnjoin := pSpawnJoin_code_of hE
  have hdom0 : ∀ c, s.dom c = 0 := fun c => (congrFun hdom c).trans (hdomains c)
  have hpc0 : (ctl 0).pc = 4 := by
    have h := (hctl 0).1
    rw [hcode, pSpawnJoin_entry_all] at h
    simpa only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte] using h
  have hpc1 : (ctl 1).pc = 11 := by
    have h := (hctl 1).1
    rw [hcode, pSpawnJoin_entry_all] at h
    simpa only [↓reduceIte] using h
  refine ⟨sjRefInvFree_init hs hdom0 hdurn, Or.inl hpc0, ?_, ?_, ?_, hpc1, ?_, ?_⟩
  · intro _
    show s.started 1 = false
    rw [congrFun hstarted 1]
    rfl
  · intro h
    exfalso
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega
  · intro h
    exfalso
    rw [hpc0] at h
    rcases h with h | h | h | h | h | h <;> omega
  · intro c hc
    have h := (hctl c).1
    rw [hcode, pSpawnJoin_entry_all] at h
    simpa only [hc.2, ↓reduceIte] using h
  · intro c r
    refine ⟨fun hcond => (hcond.2.2 hpc0).elim, (hctl c).2.1 r |>.1,
      (hctl c).2.1 r |>.2.2.2.1, (hctl c).2.1 r |>.2.2.2.2.1, (hctl c).2.1 r |>.2.1,
      (hctl c).2.1 r |>.2.2.1, (hctl c).2.1 r |>.2.2.2.2.2, (hctl c).2.2⟩

/-- The context starting in a free-start invariant state of `p_spawnjoin` is `0` or `1`. -/
theorem sj_ctx_started_free {u : CSys} (hu : SjInvFree u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 ∨ c = 1 := by
  by_cases hc0 : c = 0
  · exact Or.inl hc0
  · by_cases hc1 : c = 1
    · exact Or.inr hc1
    · have hfalse := hu.1.2.1 c ⟨hc0, hc1⟩
      rw [hfalse] at hst
      cases hst

/-- An outside step at `p_spawnjoin` from a free-start invariant state is a receive for
    context `0` or `1`, a crash, or a write-back. -/
theorem sj_outside_class_free {h : Hw} (hf : h.faults = false) {u : CSys} (hu : SjInvFree u)
    {r : Step} (hOut : OutsideStep (Decl.ofText p_spawnjoin) h h.confined h.faults h.crashes
      u.ref r) :
    (∃ c m, r = .recv c m ∧ (c = 0 ∨ c = 1) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    ∃ l, r = .writeBack l := by
  have hout : ∀ c, (Decl.ofText p_spawnjoin).outside c = false := pSpawnJoin_declAt.1
  have hq : ∀ q, (Decl.ofText p_spawnjoin).qlabel q = 0 := pSpawnJoin_declAt.2.1
  cases r <;> simp only [OutsideStep, hout, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · exact sj_ctx_started_free hu hOut.1
    · have hl := hOut.2.1
      rw [hq] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨-, c1, v1, hp⟩ := hOut
    rw [hu.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp
    cases hp

/-- The free-start invariant after a crash at `p_spawnjoin`: the reference state restarts
    and every control is at its entry (register `0` of context `0` is then still unread). -/
theorem sjInvFree_after_crash {u : CSys} (hu : SjInvFree u) :
    SjInvFree (⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_spawnjoin), u.uarch,
      u.timeline⟩ : CSys) := by
  refine ⟨sjRefInv_crash hu.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Or.inl ?_
    show (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4
    simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
  · intro _
    show decide ((1 : Ctx) = 0) = false
    rfl
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4 := by
      simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4 := by
      simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h | h | h | h <;> omega
  · show (Ctl.init (elaborateText p_spawnjoin) 1).pc = 11
    simp only [Ctl.init, pSpawnJoin_entry_all, ↓reduceIte]
  · intro c hc
    show (Ctl.init (elaborateText p_spawnjoin) c).pc = 4
    simp only [Ctl.init, pSpawnJoin_entry_all, hc.2, ↓reduceIte]
  · intro c r
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro hcond
    exfalso
    apply hcond.2.2
    show (Ctl.init (elaborateText p_spawnjoin) 0).pc = 4
    simp only [Ctl.init, pSpawnJoin_entry_all, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]

end Gabbro.Core.Goal.M1
