module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.GuessClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emitted steps at `p_guess` from a free start are asks of questions `0`, `1`, `2`
  (each once, in order, per start), one send of question `0` at label `0` on channel
  `0`, ticks and touches, receives at label `0`, crashes and write-backs, transient
  runs, noise and the final end of context `0`. Memory safety, ask-once, ask
  provenance and leak freedom follow by induction on the classified run; the other
  legs are the generic ones over these forms, and the declarations (no budget, limit
  or protocol, recovery everywhere, no reach) discharge the rest.
-/

/-- An allowed free-start step at `p_guess` is no access. -/
theorem guessFree_ne_access {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no wrap. -/
theorem guessFree_ne_wrap {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no constant-time comparison. -/
theorem guessFree_ne_ctEq {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no cryptographic step. -/
theorem guessFree_ne_crypto {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {key : Cap}
    {n : Option Loc} {pu : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n pu al d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no erasure. -/
theorem guessFree_ne_erase {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no lock acquisition. -/
theorem guessFree_ne_lockAcquire {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {l rk : Nat} :
    r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no lock wait. -/
theorem guessFree_ne_lockWait {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {l : Nat} :
    r ≠ .lockWait c l := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no lock release. -/
theorem guessFree_ne_lockRelease {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {l : Nat} :
    r ≠ .lockRelease c l := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` requires no point. -/
theorem guessFree_ne_require {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {pt : Nat} :
    r ≠ .require c pt := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` switches no domain. -/
theorem guessFree_ne_switchDomain {r : Step} (hr : AllowedGuessFree r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no grant. -/
theorem guessFree_ne_grant {r : Step} (hr : AllowedGuessFree r) {c d : Ctx} {cap : Cap}
    {a : Option Msg} {du : Nat} : r ≠ .grant c d cap a du := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no share. -/
theorem guessFree_ne_share {r : Step} (hr : AllowedGuessFree r) {c d : Ctx} {cap : Cap}
    {shp : Nat} : r ≠ .share c d cap shp := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no spawn. -/
theorem guessFree_ne_spawn {r : Step} (hr : AllowedGuessFree r) {c c' dom : Nat} :
    r ≠ .spawn c c' dom := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no preemption. -/
theorem guessFree_ne_preempt {r : Step} (hr : AllowedGuessFree r) {c c' : Ctx} :
    r ≠ .preempt c c' := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no join. -/
theorem guessFree_ne_join {r : Step} (hr : AllowedGuessFree r) {c c' : Ctx} :
    r ≠ .join c c' := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no device write. -/
theorem guessFree_ne_devWrite {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {via : Cap}
    {ev : Event} : r ≠ .devWrite c via ev := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no allocation. -/
theorem guessFree_ne_alloc {r : Step} (hr : AllowedGuessFree r) {c : Ctx}
    {base size label purpose d shp : Nat} {kind : Kind}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} :
    r ≠ .alloc c base size label kind purpose d ly ex shp := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` is no send carrying an answer. -/
theorem guessFree_ne_sendAuth {r : Step} (hr : AllowedGuessFree r) {c : Ctx} {m : Msg}
    {ch : Nat} {rel : Bool} {a : Msg} : r ≠ .send c m ch rel (some a) := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step at `p_guess` uses no handle. -/
theorem guessFree_capUsed_none {r : Step} (hr : AllowedGuessFree r) : r.capUsed = none := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> rfl

/-- An allowed free-start step at `p_guess` ends no handle. -/
theorem guessFree_capEnded_none {r : Step} (hr : AllowedGuessFree r) :
    r.capEnded = none := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> rfl

/-- An allowed free-start step at `p_guess` writes no word by wrapping. -/
theorem guessFree_not_writesMem {r : Step} (hr : AllowedGuessFree r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> intro h <;> exact h

end Gabbro.Core.Goal.M1.Ac
