module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.ValuesAuthBase
public import Core.Trusted.Proofs.AB.Runtime.Seen.ReadsAtIn

/- The value facts at a point of an A run (`readsAt_of`, `newestReceived_some_of`), split out of
   `AB.Sim.ValuesAuth` so that file stays below the size guard; the facts before them stand there. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- The value of a word A shows at `τ` is the value B's coherence allows there, read from the update the reading
    names: the latest update of the word that survives, or zero when none does. -/
theorem readsAt_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) (addr : Loc) :
    ReadsAt (Execution.ofList evs domB dR (ua0 := ua)) τ addr (visibleUpdate s.durRegion pre addr) (s.word addr) :=
  readsAt_vis E.durEq E.vis E.hpre E.hlen E.noUnd E.hb E.fresh E.cov E.here E.partOk addr

/-- What A reads of some bytes of a word is what the update they show gives them. -/
theorem readPart_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) (addr : Loc) (p : Bytes) :
    ∃ v, ReadValue (Execution.ofList evs domB dR (ua0 := ua)) addr (visibleUpdate s.durRegion pre addr p) v ∧
      (∀ w, visibleUpdate s.durRegion pre addr p = some w → w < τ) ∧
      p.keep v = p.keep (s.word addr) ∧ p.get v = p.get (s.word addr) :=
  have hk := (E.vis.parts addr p).1.symm
  ⟨_, readValue_in E.hpre E.hlen E.noUnd addr, fun _ hw => E.hlen ▸ visibleUpdate_lt hw, hk, Bytes.keep_eq_get hk⟩

/-- The word a write of some bytes is made into, as the reading names it. -/
theorem intoWord_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR ua τ) (addr : Loc) (p : Bytes) {k : AccessKind} (hk : k ≠ .read) :
    (Execution.ofList evs domB dR (ua0 := ua)).IntoWord τ addr p
      (if k = .read ∨ p = {} then none else visibleUpdate s.durRegion pre addr) (s.word addr) := by
  unfold Execution.IntoWord
  by_cases hp : p = {}
  · rw [if_pos hp, if_pos (Or.inr hp)]
  · rw [if_neg hp, if_neg (fun h => h.elim hk hp)]
    exact ⟨by rw [E.vis.word addr]; exact readValue_in E.hpre E.hlen E.noUnd addr,
      fun _ hw => E.hlen ▸ visibleUpdate_lt hw⟩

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

end Gabbro.Core.AB
