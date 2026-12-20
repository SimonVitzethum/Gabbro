module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitted steps at `p_priv` from a free start are asks of questions `0`, `1`, `2`
  (each once, in order, per start), one send of question `0` at label `0` on channel
  `0`, ticks and touches, receives at label `0`, crashes and write-backs, transient
  runs, noise and the final end of context `0`. Memory safety, ask-once, ask
  provenance and leak freedom follow by induction on the classified run; the other
  legs are the generic ones over these forms, and the declarations (no budget, limit
  or protocol, recovery everywhere, no reach) discharge the rest.
-/

/-- An allowed free-start step at `p_priv` is no access. -/
theorem privFree_ne_access {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no wrap. -/
theorem privFree_ne_wrap {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no constant-time comparison. -/
theorem privFree_ne_ctEq {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no cryptographic step. -/
theorem privFree_ne_crypto {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {key : Cap}
    {n : Option Loc} {pu : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n pu al d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no erasure. -/
theorem privFree_ne_erase {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no lock acquisition. -/
theorem privFree_ne_lockAcquire {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {l rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no lock wait. -/
theorem privFree_ne_lockWait {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {l : Nat} :
    r ≠ .lockWait c l := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no lock release. -/
theorem privFree_ne_lockRelease {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {l : Nat} :
    r ≠ .lockRelease c l := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` requires no point. -/
theorem privFree_ne_require {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {pt : Nat} :
    r ≠ .require c pt := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` switches no domain. -/
theorem privFree_ne_switchDomain {r : Step} (hr : AllowedPrivFree r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no grant. -/
theorem privFree_ne_grant {r : Step} (hr : AllowedPrivFree r) {c d : Ctx} {cap : Cap}
    {a : Option Msg} {du : Nat} : r ≠ .grant c d cap a du := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no share. -/
theorem privFree_ne_share {r : Step} (hr : AllowedPrivFree r) {c d : Ctx} {cap : Cap}
    {shp : Nat} : r ≠ .share c d cap shp := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no spawn. -/
theorem privFree_ne_spawn {r : Step} (hr : AllowedPrivFree r) {c c' dom : Nat} :
    r ≠ .spawn c c' dom := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no preemption. -/
theorem privFree_ne_preempt {r : Step} (hr : AllowedPrivFree r) {c c' : Ctx} :
    r ≠ .preempt c c' := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no join. -/
theorem privFree_ne_join {r : Step} (hr : AllowedPrivFree r) {c c' : Ctx} :
    r ≠ .join c c' := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no device write. -/
theorem privFree_ne_devWrite {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {via : Cap}
    {ev : Event} : r ≠ .devWrite c via ev := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no allocation. -/
theorem privFree_ne_alloc {r : Step} (hr : AllowedPrivFree r) {c : Ctx}
    {base size label purpose d shp : Nat} {kind : Kind}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} :
    r ≠ .alloc c base size label kind purpose d ly ex shp := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` is no send carrying an answer. -/
theorem privFree_ne_sendAuth {r : Step} (hr : AllowedPrivFree r) {c : Ctx} {m : Msg}
    {ch : Nat} {rel : Bool} {a : Msg} : r ≠ .send c m ch rel (some a) := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_priv` uses no handle. -/
theorem privFree_capUsed_none {r : Step} (hr : AllowedPrivFree r) : r.capUsed = none := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> rfl

/-- An allowed free-start step at `p_priv` ends no handle. -/
theorem privFree_capEnded_none {r : Step} (hr : AllowedPrivFree r) :
    r.capEnded = none := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> rfl

/-- An allowed free-start step at `p_priv` writes no word by wrapping. -/
theorem privFree_not_writesMem {r : Step} (hr : AllowedPrivFree r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> intro h <;> exact h

end Gabbro.Core.Goal.M1.Ac
