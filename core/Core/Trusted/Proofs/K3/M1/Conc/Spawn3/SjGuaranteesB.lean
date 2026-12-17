module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.SjRunsB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.SpawnOnce

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B guarantees of a `p_spawnjoin`-shaped program (`sj_bGuarantees`): every event of
  every execution has the classified form `SjBEventForm`, so no access, allocation,
  grant, share, lock, clause, cryptographic operation, wrap, comparison, erasure, free,
  quarantine, revoke or switch occurs, the declared budget, limits, protocol and reach
  are absent, recovery is everywhere and durability is undeclared, most guarantees are
  vacuous or discharged at the send form (label `0` on channel `0`), no context holds a
  handle (nothing gives one), there are no asks, and the spawns are confined by the
  general spawn-once lemma over the instruction table (`spawnOnce_execution` with the
  pre-spawn addresses `1, 2, 3` and the post-spawn addresses `4, 5, 6, 7, 9, 10`).
  This is the family proof (`FamB/GuaranteesB.lean`, `sess` form in
  `Conc/Session3/GuaranteesB.lean`) over `sj_b_class`.
-/

/-- No context holds a handle in an execution of a `p_spawnjoin`-shaped program:
    nothing gives one (no allocation, grant, share, protect or forced exit occurs). -/
theorem sj_holds_none {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : SjInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 1 → (M.code p).entry c = 1) (hentry1 : (M.code p).entry 1 = 8)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) (c : Ctx) (hh : Handle) (i : Nat) :
    ¬ x.Holds c hh i := by
  have hform : ∀ i e, x.event i = some e → SjBEventForm qlab e :=
    sj_b_class hInstr hentry0 hentry1 hout hlabel hcpu hx
  intro hholds
  obtain ⟨s, -, hgives, -⟩ := hholds
  rcases hgives with ⟨size', owner', label', kind', purpose', dur', ly', shp', hev, -⟩ |
    ⟨d, a, shp, hev⟩ | ⟨d, shp, hev⟩ | ⟨h0, hev, -, -⟩ | ⟨c', hs, hev, -, -⟩
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq

/-- The table of a `p_spawnjoin`-shaped code spawns only at address `3`. -/
theorem sj_table_spawn {C : Code} (hInstr : SjInstrTable C) :
    ∀ pc i, C.instr pc = some i → (∃ r d, i = .spawn r d) → pc = 3 := by
  intro pc i hi hsp
  rcases hInstr pc i hi with ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, -⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ |
    ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩ | ⟨hpc, hi2⟩
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · exact hpc
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid
  · obtain ⟨r, d, hid⟩ := hsp
    rw [hi2] at hid
    cases hid

/-- The program-counter successor steps of a `p_spawnjoin` table stay in the pre-spawn
    addresses `1, 2, 3` before the spawn at `3` and in the post-spawn addresses
    `4, 5, 6, 7, 9, 10` from the spawn on. -/
theorem sj_table_step {C : Code} (hInstr : SjInstrTable C) :
    ∀ pc i, C.instr pc = some i → ∀ pc', PcNext i pc pc' →
      ((pc = 1 ∨ pc = 2 ∨ pc = 3) ∧ pc ≠ 3 → pc' = 1 ∨ pc' = 2 ∨ pc' = 3) ∧
      (pc = 3 → pc' = 4 ∨ pc' = 5 ∨ pc' = 6 ∨ pc' = 7 ∨ pc' = 9 ∨ pc' = 10) ∧
      ((pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 9 ∨ pc = 10) →
        pc' = 4 ∨ pc' = 5 ∨ pc' = 6 ∨ pc' = 7 ∨ pc' = 9 ∨ pc' = 10) := by
  intro pc i hi pc' hpcn
  rcases hInstr pc i hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hpcn with ⟨h1, hne, -⟩ | ⟨k, hk, h2⟩ | ⟨r, k, hk, -⟩ | ⟨l, rk, hk, -⟩ <;>
    first
      | (subst h2
         cases hk
         exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩)
      | exact (hne _ rfl).elim
      | (subst h1
         exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩)
      | cases hk

/-- Every execution of a `p_spawnjoin`-shaped program keeps every B guarantee
    (`sj_bGuarantees`). -/
theorem sj_bGuarantees {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : SjInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 1 → (M.code p).entry c = 1) (hentry1 : (M.code p).entry 1 = 8)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    (hbudget : ∀ d, (M.decl p).budget d = none)
    (hmemLimit : ∀ d, (M.decl p).memLimit d = none)
    (hrecover : ∀ w, (M.decl p).recover w = true)
    (hprotocol : ∀ ch, (M.decl p).protocol ch = none)
    (hreach : ∀ c, (M.decl p).reach c = none)
    (hdurable : durableOfText p = none)
    (hdom0 : ∀ c, domainsOfText p c = 0)
    {x : Execution} (hx : M.execsB p h x) :
    M.BGuarantees p h x := by
  have hx2 := hx
  have hform : ∀ i e, x.event i = some e → SjBEventForm qlab e :=
    sj_b_class hInstr hentry0 hentry1 hout hlabel hcpu hx2
  have hno_access : ∀ i hh e a d, x.event i ≠ some (.access hh e a d) := by
    intro i hh e a d hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_alloc : ∀ i c base size gen owner label kind purpose dur ly shp,
      x.event i ≠ some (.alloc c base size gen owner label kind purpose dur ly shp) := by
    intro i c base size gen owner label kind purpose dur ly shp hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_grant : ∀ i c d hh a shp, x.event i ≠ some (.grant c d hh a shp) := by
    intro i c d hh a shp hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_share : ∀ i c d hh shp, x.event i ≠ some (.share c d hh shp) := by
    intro i c d hh shp hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_preempt : ∀ i c c' hs, x.event i ≠ some (.preempt c c' hs) := by
    intro i c c' hs hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_switch : ∀ i c d, x.event i ≠ some (.switchDomain c d) := by
    intro i c d hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockAcquire : ∀ i c l r, x.event i ≠ some (.lockAcquire c l r) := by
    intro i c l r hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockRelease : ∀ i c l, x.event i ≠ some (.lockRelease c l) := by
    intro i c l hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_lockWait : ∀ i c l, x.event i ≠ some (.lockWait c l) := by
    intro i c l hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_require : ∀ i c p, x.event i ≠ some (.require c p) := by
    intro i c p hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_clause : ∀ i c holds, x.event i ≠ some (.clause c holds) := by
    intro i c holds hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_crypto : ∀ i c key nonce purpose algo dur nf,
      x.event i ≠ some (.crypto c key nonce purpose algo dur nf) := by
    intro i c key nonce purpose algo dur nf hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_wrap : ∀ i c key dest, x.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_ctEq : ∀ i c a b dur fa fb, x.event i ≠ some (.ctEq c a b dur fa fb) := by
    intro i c a b dur fa fb hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_erase : ∀ i c hh, x.event i ≠ some (.erase c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_free : ∀ i c hh d shp, x.event i ≠ some (.free c hh d shp) := by
    intro i c hh d shp hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_quarantine : ∀ i c hh, x.event i ≠ some (.quarantine c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  have hno_revoke : ∀ i c hh, x.event i ≠ some (.revoke c hh) := by
    intro i c hh hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine {
      wellFormed := hx2.1.1
      spatial := ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
        fun i c a b dd fa fb hi => (hno_ctEq i c a b dd fa fb hi).elim⟩
      temporal := ⟨?_, fun i c key dest hi => (hno_wrap i c key dest hi).elim,
        fun i c key nl v purpose algo dur nf hi =>
          (hno_crypto i c key (some (nl, v)) purpose algo dur nf hi).elim, ?_, ?_⟩
      disjoint := hx2.1.2.2.1.disjoint
      raceFree := fun i j h1 e1 a1 d1 h2 e2 a2 d2 hi =>
        (hno_access i h1 e1 a1 d1 hi).elim
      current := ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim, ?_,
        fun i c d hh a hi => (hno_grant i c d hh a hi).elim⟩
      noLeak := ⟨fun i c hh _ hholds _ =>
        (sj_holds_none hInstr hentry0 hentry1 hout hlabel hcpu hx2 c hh i hholds).elim,
        fun i c l r _ => ⟨fun a ha => (hno_lockAcquire a c l r ha).elim,
          fun w hw => (hno_lockWait w c l hw).elim⟩,
        fun i c d hh hi => (hno_switch i c d hi).elim,
        fun i c d l r hi => (hno_switch i c d hi).elim,
        fun i c0 c hs l r hi => (hno_preempt i c0 c hs hi).elim⟩
      confined := fun i c d hh a hi => (hno_grant i c d hh a hi).elim
      lockDiscipline := ⟨fun i c l r hi => (hno_lockAcquire i c l r hi).elim,
        fun i c l hi => (hno_lockRelease i c l hi).elim⟩
      askProvenance := ?_
      constTime := fun i c a b dur fa fb n hi =>
        (hno_ctEq i c a b dur fa fb hi).elim
      noDownFlow := ?_
      cryptoHygiene := ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
        fun i c key nonce purpose algo dur nf hi =>
          (hno_crypto i c key nonce purpose algo dur nf hi).elim,
        fun i c key dest hi => (hno_wrap i c key dest hi).elim,
        fun i c a b dur fa fb hi => (hno_ctEq i c a b dur fa fb hi).elim,
        fun i c key dest j hh e a d hi => (hno_wrap i c key dest hi).elim,
        fun i c key dest j c' a b dur fa fb hi => (hno_wrap i c key dest hi).elim,
        fun i c key dest j c' hh hi => (hno_wrap i c key dest hi).elim⟩
      erasure := ⟨fun i c d' hi => (hno_switch i c d' hi).elim,
        fun i c d' hi => (hno_switch i c d' hi).elim⟩
      budgetsMet := ?_
      required := fun i c p hi => (hno_require i c p hi).elim
      crashConsistent := fun k _ img _ => hrecover img
      lockExclusive := hx2.1.2.2.1.lockExclusive
      readsFrom := hx2.1.2.2.1.readsFrom }
    · intro i ev c hh hi huses
      rcases hform i ev hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at huses <;> cases huses
    · intro f g base gen hf _
      rcases hf with ⟨c, hh, d, shp, he⟩ | ⟨c, hh, he⟩ | ⟨c, hh, he⟩
      · exact (hno_free f c hh d shp he.1).elim
      · exact (hno_quarantine f c hh he.1).elim
      · exact (hno_revoke f c hh he.1).elim
    · intro a b base sz1 _sz2 gen o1 o2 l1 l2 k1 k2 p1 _p2 h1 _
      obtain ⟨c, dur, ly, shp, ha⟩ := h1
      exact (hno_alloc a c base sz1 gen o1 l1 k1 p1 dur ly shp ha).elim
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
    · intro i e a c m hi hcite _
      rcases hform i e hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hcite <;> cases hcite
    · intro i c m ch r a hi
      rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩
      · cases heq
        rfl
      all_goals cases heq
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
  · intro i d lim hlim
    rw [hmemLimit d] at hlim
    cases hlim
  · intro i hh e a d hi
    exact (hno_access i hh e a d hi).elim
  · intro i c holds hi
    exact (hno_clause i c holds hi).elim
  · refine ⟨?_, fun i c d hh a shp hi => (hno_grant i c d hh a shp hi).elim,
      fun i c d hh shp hi => (hno_share i c d hh shp hi).elim,
      fun i c c' d _ => hout c'⟩
    intro i c d hh hi
    rcases hi with ⟨a, shp, ha⟩ | ⟨shp, ha⟩
    · exact (hno_grant i c d hh a shp ha).elim
    · exact (hno_share i c d hh shp ha).elim
  · intro i c d hh shp hi
    exact (hno_share i c d hh shp hi).elim
  · intro i c l rank lim hi
    exact (hno_lockAcquire i c l rank hi).elim
  · intro i c m ch a hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · refine ⟨fun i hh e a d hi => (hno_access i hh e a d hi).elim,
      fun i c hh d shp hi => (hno_free i c hh d shp hi).elim,
      fun i c hh hi => (hno_erase i c hh hi).elim, ?_⟩
    intro i c base size gen owner label kind purpose dur ly shp hi
    exact (hno_alloc i c base size gen owner label kind purpose dur ly shp hi).elim
  · intro ch ts hts
    rw [hprotocol ch] at hts
    cases hts
  · intro i e hi
    rcases hform i e hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
      rw [heq] <;>
      first
        | exact True.intro
        | (intro r hr
           rw [hreach _] at hr
           cases hr)
  · intro j c q hj
    rcases hform j _ hj with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, fun j c c' hs hi => (hno_preempt j c c' hs hi).elim⟩
    · intro i c d hi
      rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩
      · cases heq
      · simp only [Ev.spawn.injEq] at heq
        obtain ⟨-, h01, -⟩ := heq
        omega
      all_goals cases heq
    · intro i j c1 c2 c' d1 d2 hi hj hij
      have hsp1 : c1 = 0 ∧ c' = 1 ∧ d1 = 0 := by
        rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
          ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
          ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
          ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
          simp only [Ev.spawn.injEq, reduceCtorEq] at heq
        exact heq
      have hsp2 : c2 = 0 ∧ c' = 1 ∧ d2 = 0 := by
        rcases hform j _ hj with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
          ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
          ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
          ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
          simp only [Ev.spawn.injEq, reduceCtorEq] at heq
        exact heq
      obtain ⟨rfl, rfl, rfl⟩ := hsp1
      obtain ⟨rfl, -, rfl⟩ := hsp2
      obtain ⟨hexec, -, -, -, -, -⟩ := hx2
      obtain ⟨-, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
      obtain ⟨evs0, hevOf, hcInfo⟩ := hctxs 0
      have hth := (hcInfo.1 (hout 0)).1
      have hmem : ∀ (i d : Nat), x.event i = some (Ev.spawn 0 1 d) →
          (i, Ev.spawn 0 1 d) ∈ evs0 := by
        intro i d hi2
        exact hevOf.1 i _ hi2 (Or.inl ⟨rfl, rfl⟩)
      have hentryPre0 : (M.code p).entry 0 = 1 ∨ (M.code p).entry 0 = 2 ∨
          (M.code p).entry 0 = 3 := by
        rw [hentry0 0 (fun h => by cases h)]
        exact Or.inl rfl
      exact spawnOnce_execution (sj_table_spawn hInstr) (sj_table_step hInstr)
        (Or.inr (Or.inr rfl)) (by
          intro pc hpre hpost
          rcases hpre with rfl | rfl | rfl <;>
            rcases hpost with h | h | h | h | h | h <;> omega)
        hentryPre0 hx.1.1 hth hevOf.2.2 (fun p hp => (hevOf.2.1 p hp).1)
        hmem i j 0 0 hi hj hij
  · intro i j c c' l r r' hi
    exact (hno_lockAcquire i c l r hi).elim
  · refine ⟨fun i j hh e a d c hh' hi => (hno_access i hh e a d hi).elim, ?_, ?_, ?_⟩
    · intro i j e l _ _ _ _ hi hlm
      rcases hform i e hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
    · intro i j e e' l hi _ hwm _
      rcases hform i e hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hwm <;> simp only [Ev.WritesMem] at hwm
    · intro i j e l c hh hi hlm _
      rcases hform i e hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at hlm <;> rcases hlm with hu | hu <;>
        simp only [Ev.ReadsMem, Ev.WritesMem] at hu
  · refine ⟨?_, ?_⟩
    · intro i e c hh hi huse
      rcases hform i e hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
        ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
        ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ <;>
        rw [heq] at huse <;> rcases huse with hu | ⟨d, a, shp, hu⟩ | ⟨d, shp, hu⟩ <;> cases hu
    · intro a base size gen owner label kind purpose b n _ hdur
      rw [hdurable] at hdur
      cases hdur
  · refine ⟨fun i c d hi => (hno_switch i c d hi).elim, ?_⟩
    intro i c c' d hi
    rcases hform i _ hi with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩
    · cases heq
    · cases heq
      have hdom := hx2.1.2.1
      rw [hdom]
      show (0 : Nat) = domainsOfText p 1
      exact (hdom0 1).symm
    all_goals cases heq

/-- The B guarantees at `p_spawnjoin` (`k3m1_spawnjoin_bGuarantees`). -/
theorem k3m1_spawnjoin_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_spawnjoin h) (hc : h.cpuFaults = false) {x : Execution}
    (hx : M.execsB p_spawnjoin h x) :
    M.BGuarantees p_spawnjoin h x := by
  have hdecl : M.decl p_spawnjoin = Decl.ofText p_spawnjoin := rfl
  obtain ⟨hout', -, hprotocol', hreach', hbudget', hmemLimit', -, hrecover', -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, hdom0', hdurable'⟩ := pSpawnJoin_declAt
  have hout : ∀ c, (M.decl p_spawnjoin).outside c = false := by
    intro c
    rw [hdecl]
    exact hout' c
  refine sj_bGuarantees (sjInstrTable_spawnjoin hE) (sjEntry_spawnjoin hE).1
    (sjEntry_spawnjoin hE).2 hout (fun q => sj_labelOfText q) hc ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro d
    rw [hdecl]
    exact hbudget' d
  · intro d
    rw [hdecl]
    exact hmemLimit' d
  · intro w
    rw [hdecl]
    exact hrecover' w
  · intro ch
    rw [hdecl]
    exact hprotocol' ch
  · intro c
    rw [hdecl]
    exact hreach' c
  · exact hdurable'
  · intro c
    exact hdom0' c

end Gabbro.Core.Goal.M1
