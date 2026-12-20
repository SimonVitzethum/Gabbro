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
    (hentry0 : ∀ c, c ≠ 1 → (M.code p).entry c = 4) (hentry1 : (M.code p).entry 1 = 11)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) (c : Ctx) (hh : Handle) (i : Nat) :
    ¬ x.Holds c hh i := by
  have hform : ∀ i e, x.event i = some e → SjBEventForm qlab e :=
    sj_b_class hInstr hentry0 hentry1 hout hlabel hcpu hx
  intro hholds
  obtain ⟨s, -, hgives, -⟩ := hholds
  rcases hgives with ⟨size', owner', label', kind', purpose', dur', ly', shp', hev, -⟩ |
    ⟨d, a, shp, hev⟩ | ⟨d, shp, hev⟩ | ⟨h0, hev, -, -⟩ | ⟨c', hs, shp, hev, -, -⟩
  · rcases hform s _ hev with heq | heq | heq | ⟨shp, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | ⟨shp, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | ⟨shp, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | ⟨shp, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hform s _ hev with heq | heq | heq | ⟨shp, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq

/-- The table of a `p_spawnjoin`-shaped code spawns only at address `3`. -/
theorem sj_table_spawn {C : Code} (hInstr : SjInstrTable C) :
    ∀ pc i, C.instr pc = some i → (∃ r d, i = .spawn r d) → pc = 6 := by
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
      ((pc = 4 ∨ pc = 5 ∨ pc = 6) ∧ pc ≠ 6 → pc' = 4 ∨ pc' = 5 ∨ pc' = 6) ∧
      (pc = 6 → pc' = 7 ∨ pc' = 8 ∨ pc' = 9 ∨ pc' = 10 ∨ pc' = 12 ∨ pc' = 13) ∧
      ((pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 12 ∨ pc = 13) →
        pc' = 7 ∨ pc' = 8 ∨ pc' = 9 ∨ pc' = 10 ∨ pc' = 12 ∨ pc' = 13) := by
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

end Gabbro.Core.Goal.M1
