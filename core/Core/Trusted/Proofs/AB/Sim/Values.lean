module

public import Core.Trusted.Proofs.AB.Sim.Silent

/-
  The facts at a point of an A run that the simulation of an event-producing step uses (`EmitCtx`), and the
  two value facts B demands: the value A reads is the value of the update the reading names, or zero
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
  vis : VisInv s pre
  cl : ∀ cap cell, s.cells cap.loc = some cell → cap.gen = cell.gen →
    (Execution.ofList evs domB).CellLabel (toHandle cap) (cellLabel s cap)
  dom : (Execution.ofList evs domB).DomainAt c τ (s.dom c)
  hb : ∀ i j, Hb (Execution.ofList evs domB) i j → i < j

/-- The update a word shows is an update among the events read so far, and A's word holds its value. -/
theorem shown_update {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB τ) {addr : Loc} {i : Nat} (hv : visibleUpdate pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  have hword := E.vis.word addr
  rw [hv] at hword
  rw [visibleUpdate_eq] at hv
  obtain ⟨hil, hP, _⟩ := lastWhere_some hv
  rw [Bool.and_eq_true] at hP
  have hiτ : i < τ := by rw [← E.hlen]; exact hil
  refine ⟨hiτ, ?_⟩
  have hx := E.hpre i hiτ
  cases hev : pre[i]? with
  | none =>
    rw [hev] at hP
    have h1 := hP.1
    cases h1
  | some x =>
    rw [hev] at hP hx
    rw [hword]
    cases x with
    | access h e a d =>
      have hU : (e.kind.writes && decide (e.loc = addr)) = true := hP.1
      rw [Bool.and_eq_true, decide_eq_true_eq] at hU
      exact Or.inl ⟨h, e, a, d, hx.symm, hU.1, hU.2, by simp only [valueIn, hev]⟩
    | alloc c base size gen owner label kind purpose dur ly =>
      exact Or.inr (Or.inl ⟨Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, hx.symm⟩,
        by simp only [valueIn, hev]⟩)
    | erase c h => exact Or.inr (Or.inl ⟨Or.inr ⟨c, h, hx.symm⟩, by simp only [valueIn, hev]⟩)
    | fault l v =>
      have hl : l = addr := by
        have h1 := hP.1
        change (false || decide (l = addr)) = true at h1
        rw [Bool.false_or, decide_eq_true_eq] at h1
        exact h1
      subst hl
      refine Or.inr (Or.inr ?_)
      simp only [valueIn, hev]
      exact hx.symm
    | _ =>
      have h1 := hP.1
      cases h1

/-- The value A reads is the value of the update the reading names, or zero when it names none. -/
theorem readValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB τ) (addr : Loc) :
    ReadValue (Execution.ofList evs domB) (visibleUpdate pre addr) (s.word addr) := by
  cases hv : visibleUpdate pre addr with
  | none =>
    have hword := E.vis.word addr
    rw [hv] at hword
    exact hword
  | some i =>
    rcases (shown_update E hv).2 with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ | hf
    · exact Or.inl ⟨h, e, a, d, he, hval⟩
    · exact Or.inr (Or.inl ⟨hz, h0⟩)
    · exact Or.inr (Or.inr ⟨addr, hf⟩)

/-- A nonce A reads is the value of a write that does not happen after the read, or zero. -/
theorem nonceValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB τ) (addr : Loc) :
    NonceValue (Execution.ofList evs domB) τ addr (s.word addr) := by
  cases hv : visibleUpdate pre addr with
  | none =>
    have hword := E.vis.word addr
    rw [hv] at hword
    exact Or.inr (Or.inl hword)
  | some i =>
    obtain ⟨hiτ, hcase⟩ := shown_update E hv
    rcases hcase with ⟨h, e, a, d, he, hwr, hloc, hval⟩ | ⟨_, h0⟩ | hf
    · refine Or.inl ⟨i, h, e, a, d, he, hwr, hloc, hval, fun hb => ?_⟩
      have := E.hb _ _ hb
      omega
    · exact Or.inr (Or.inl h0)
    · refine Or.inr (Or.inr ⟨i, hf, fun hb => ?_⟩)
      have := E.hb _ _ hb
      omega

end Gabbro.Core.AB
