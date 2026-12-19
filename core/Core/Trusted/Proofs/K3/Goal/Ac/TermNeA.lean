module

public import Core.Trusted.Proofs.K3.Goal.Ac.TermClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitted steps at `p_term` from a free start are asks of questions `0`, `1`, `2`
  (each once, in order, per start), one send of question `0` at label `0` on channel
  `0`, ticks and touches, receives at label `0`, crashes and write-backs, transient
  runs, noise and the final end of context `0`. Memory safety, ask-once, ask
  provenance and leak freedom follow by induction on the classified run; the other
  legs are the generic ones over these forms, and the declarations (no budget, limit
  or protocol, recovery everywhere, no reach) discharge the rest.
-/

/-- An allowed free-start step at `p_term` is no access. -/
theorem termFree_ne_access {r : Step} (hr : AllowedTermFree r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no wrap. -/
theorem termFree_ne_wrap {r : Step} (hr : AllowedTermFree r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no constant-time comparison. -/
theorem termFree_ne_ctEq {r : Step} (hr : AllowedTermFree r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no cryptographic step. -/
theorem termFree_ne_crypto {r : Step} (hr : AllowedTermFree r) {c : Ctx} {key : Cap}
    {n : Option Loc} {pu : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n pu al d := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no erasure. -/
theorem termFree_ne_erase {r : Step} (hr : AllowedTermFree r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no lock acquisition. -/
theorem termFree_ne_lockAcquire {r : Step} (hr : AllowedTermFree r) {c : Ctx} {l rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no lock wait. -/
theorem termFree_ne_lockWait {r : Step} (hr : AllowedTermFree r) {c : Ctx} {l : Nat} :
    r ≠ .lockWait c l := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no lock release. -/
theorem termFree_ne_lockRelease {r : Step} (hr : AllowedTermFree r) {c : Ctx} {l : Nat} :
    r ≠ .lockRelease c l := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` requires no point. -/
theorem termFree_ne_require {r : Step} (hr : AllowedTermFree r) {c : Ctx} {pt : Nat} :
    r ≠ .require c pt := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` switches no domain. -/
theorem termFree_ne_switchDomain {r : Step} (hr : AllowedTermFree r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d shp := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no grant. -/
theorem termFree_ne_grant {r : Step} (hr : AllowedTermFree r) {c d : Ctx} {cap : Cap}
    {a : Option Msg} {du : Nat} : r ≠ .grant c d cap a du := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no share. -/
theorem termFree_ne_share {r : Step} (hr : AllowedTermFree r) {c d : Ctx} {cap : Cap}
    {shp : Nat} : r ≠ .share c d cap shp := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no spawn. -/
theorem termFree_ne_spawn {r : Step} (hr : AllowedTermFree r) {c c' dom : Nat} :
    r ≠ .spawn c c' dom := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no preemption. -/
theorem termFree_ne_preempt {r : Step} (hr : AllowedTermFree r) {c c' : Ctx} :
    r ≠ .preempt c c' shp := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no join. -/
theorem termFree_ne_join {r : Step} (hr : AllowedTermFree r) {c c' : Ctx} :
    r ≠ .join c c' := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no device write. -/
theorem termFree_ne_devWrite {r : Step} (hr : AllowedTermFree r) {c : Ctx} {via : Cap}
    {ev : Event} : r ≠ .devWrite c via ev := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no allocation. -/
theorem termFree_ne_alloc {r : Step} (hr : AllowedTermFree r) {c : Ctx}
    {base size label purpose d shp : Nat} {kind : Kind}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} :
    r ≠ .alloc c base size label kind purpose d ly ex shp := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` is no send carrying an answer. -/
theorem termFree_ne_sendAuth {r : Step} (hr : AllowedTermFree r) {c : Ctx} {m : Msg}
    {ch : Nat} {rel : Bool} {a : Msg} : r ≠ .send c m ch rel (some a) := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_term` uses no handle. -/
theorem termFree_capUsed_none {r : Step} (hr : AllowedTermFree r) : r.capUsed = none := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> rfl

/-- An allowed free-start step at `p_term` ends no handle. -/
theorem termFree_capEnded_none {r : Step} (hr : AllowedTermFree r) :
    r.capEnded = none := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> rfl

/-- An allowed free-start step at `p_term` writes no word by wrapping. -/
theorem termFree_not_writesMem {r : Step} (hr : AllowedTermFree r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨_shp, rfl⟩ <;> intro h <;> exact h

end Gabbro.Core.Goal.M1.Ac
