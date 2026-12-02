module

public import Core.Trusted.Proofs.AB.Sim.Silent

/-
  The facts at a point of an A run that the simulation of an event-producing step uses (`EmitCtx`), and the
  two value facts B demands: the value A reads is the value of the write the reading names, or zero
  (`ReadValue`), and a nonce A reads is the value of a write that does not happen after the read, or zero
  (`NonceValue`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The facts at point `τ` of an A run, in state `s` with the reading `pre` so far and the whole reading `evs`. -/
structure EmitCtx (s : State) (c : Ctx) (evs pre : List Ev) (domB : Ctx → Nat) (τ : Nat) : Prop where
  hpre : ∀ k, k < τ → pre[k]? = evs[k]?
  hlen : pre.length = τ
  word : WordInv s
  acc : AccInv pre s.events
  cl : ∀ cap cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
    (Execution.ofList evs domB).CellLabel (toHandle cap) (cellLabel s cap)
  dom : (Execution.ofList evs domB).DomainAt c τ (s.dom c)
  hb : ∀ i j, Hb (Execution.ofList evs domB) i j → i < j

/-- The access index of a recorded event names an access event of the reading equal to it but for the write
    it reads from. -/
theorem accessIndex_event {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB τ) {k : Nat} {w : Event} (hk : s.events[k]? = some w) :
    ∃ (i : Nat) (h : Handle) (e : Event) (a : Option Nat) (d : Nat), accessIndex pre k = some i ∧ i < τ ∧
      evs[i]? = some (.access h e a d) ∧ noRf e = noRf w := by
  have hkl : k < s.events.length := (List.getElem?_eq_some_iff.mp hk).1
  have hkl' : k < (accessIndices pre).length := by rw [E.acc.1]; exact hkl
  have hidx : (accessIndices pre)[k]? = some (accessIndices pre)[k] := List.getElem?_eq_getElem hkl'
  obtain ⟨h, e, a, d, he, hnr⟩ := E.acc.2 k _ w hidx hk
  have hil : (accessIndices pre)[k] < τ := by
    have := accessIndices_lt (List.mem_of_getElem? hidx)
    rw [E.hlen] at this
    exact this
  exact ⟨_, h, e, a, d, hidx, hil, by rw [← E.hpre _ hil]; exact he, hnr⟩

/-- The value A reads is the value of the write the reading names, or zero when it names none. -/
theorem readValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB τ) (addr : Loc) :
    ReadValue (Execution.ofList evs domB) ((readsFrom s addr).bind (accessIndex pre)) (s.word addr) := by
  cases hrf : readsFrom s addr with
  | none => exact word_zero_of_readsFrom_none E.word hrf
  | some k =>
    obtain ⟨w, hw, _, _, hval⟩ := readsFrom_spec hrf
    obtain ⟨i, h, e, a, d, hidx, _, he, hnr⟩ := accessIndex_event E hw
    rw [Option.bind_some, hidx]
    exact ⟨h, e, a, d, he, (congrArg Event.value hnr : (noRf e).value = (noRf w).value).trans hval⟩

/-- A nonce A reads is the value of a write that does not happen after the read, or zero. -/
theorem nonceValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB τ) (addr : Loc) :
    NonceValue (Execution.ofList evs domB) τ addr (s.word addr) := by
  rcases E.word addr with h0 | ⟨k, w, hk, hwr, hloc, hval, _⟩
  · exact Or.inr h0
  · obtain ⟨i, h, e, a, d, _, hil, he, hnr⟩ := accessIndex_event E hk
    have hkind : e.kind = w.kind := (congrArg Event.kind hnr : (noRf e).kind = (noRf w).kind)
    refine Or.inl ⟨i, h, e, a, d, he, by rw [hkind]; exact hwr,
      (congrArg Event.loc hnr : (noRf e).loc = (noRf w).loc).trans hloc,
      (congrArg Event.value hnr : (noRf e).value = (noRf w).value).trans hval, fun hb => ?_⟩
    have := E.hb _ _ hb
    omega

end Gabbro.Core.AB
