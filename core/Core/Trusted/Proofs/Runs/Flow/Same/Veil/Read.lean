module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Step
public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Lists
public import Core.Trusted.Reading

/-
  A run of machine A and the run beside it, read as executions of B, are beside each other (`readRun_beside`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat} {u v : CSys}

/-- The step rests on no answer it names: which answer it was cannot be told by its payload. -/
def Step.Uncited : Step → Prop
  | .access _ _ _ a _ => a = none
  | .send _ _ _ _ a => a = none
  | .grant _ _ _ a _ => a = none
  | .crypto _ _ _ _ a _ => a = none
  | _ => True

theorem Exec.uncited {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Step} {L : Bound} (ho : L.Opens decl i) {o : Option Step} (he : Exec hw s c l d tl i o l') (hr : o = some r) :
    r.Uncited := by
  cases he <;> first
    | (cases hr; exact trivial)
    | (cases hr; rfl)
    | (cases hr; rw [ho.2]; rfl)
    | (cases hr; rw [ho.2.2]; rfl)
    | (cases hr; rw [show _ = none from ho]; rfl)
    | cases hr

theorem Exec.no_recv {s : State} {c c' : Ctx} {m : Msg} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    (he : Exec hw s c l d tl i (some (.recv c' m)) l') : False := by
  cases he

/-- What a step shows rests on no answer it names. -/
def CEv.Uncited (e : CEv) : Prop := ∀ r ∈ CEv.emit (some e), r.Uncited

theorem CStep.uncited (hc : code.Levelled decl Γ) (hS : hw.Still) {e : CEv} (hx : CStep code decl hw u (some e) v) :
    e.Uncited := by
  cases hx with
  | @act c i r l h1 h2 h3 h4 hi hx =>
    intro q hq
    rcases List.mem_append.mp hq with h5 | h5
    · exact hx.uncited (hc.opens _ _ hi) (Option.mem_toList.mp h5)
    · rcases List.mem_cons.mp h5 with rfl | h5
      · exact trivial
      · cases List.mem_singleton.mp h5
        exact trivial
  | @env r _ h1 h2 =>
    intro q hq
    cases List.mem_singleton.mp hq
    cases r with
    | access => exact h1.2.2.2.2.2.2.2.2.2.2.1
    | send => exact h1.elim
    | grant => exact h1.2.2.2.1
    | crypto => exact h1.elim
    | _ => exact trivial
  | glitchPc _ h1 => exact absurd (h1.elim (hS.faults.symm.trans ·) fun h => (nomatch hS.stable.symm.trans h)) nofun
  | undSet _ h1 => cases hS.declared.symm.trans h1
  | restore h1 => cases hS.onward.symm.trans h1
  | _ =>
    intro q hq
    cases List.mem_singleton.mp hq
    exact trivial

end Gabbro.Core.Ref

namespace Gabbro.Core.AB

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {chan : Nat → Nat} {ℓ : Nat} {s s' : State} {evs evs' : List Ev}

theorem readStep_beside (hs : s.Beside ℓ s') (he : ListBeside chan ℓ evs evs') {r r' : Step} (hu : r.Uncited)
    (hr : r'.hide chan ℓ = r.hide chan ℓ) :
    (readStep s' evs' r').hide chan ℓ = (readStep s evs r).hide chan ℓ := by
  rcases Step.of_hide hr with rfl | ⟨c, m, m', ch, rel, a, rfl, rfl, h1, h2, h3⟩ | ⟨c, m, m', rfl, rfl, h1⟩
  · have h1 := hs.same
    generalize s'.received = R at h1
    generalize s'.prompted = P at h1
    generalize s'.regOf = O at h1
    subst h1
    cases r' with
    | access _ _ _ a _ => cases hu; simp only [readStep, he.visibleUpdate, Option.bind_none]
    | send _ _ _ _ a => cases hu; rfl
    | grant _ _ _ a _ => cases hu; rfl
    | crypto _ _ n _ a _ =>
      cases hu
      simp only [readStep, he.visibleUpdate, Option.bind_none]
    | ctEq => simp only [readStep, he.visibleUpdate]
    | _ => rfl
  · cases hu
    unfold readStep Ev.hide
    dsimp only [Option.bind]
    by_cases hf : Flows (chan ch) ℓ
    · rw [h3 hf]
    · rw [if_neg hf, if_neg hf]
      unfold toMessage
      rw [h1, h2]
  · unfold readStep Ev.hide toMessage
    dsimp only
    obtain ⟨h2, h3, h4⟩ := Msg.of_hide h1
    by_cases hf : Flows m.label ℓ
    · rw [h4 hf, h2, h3]
    · rw [if_neg hf, if_neg (h3 ▸ hf), h2, h3]

theorem readRun_beside {run run' : Run} (h : List.Forall₂ (fun r r' => r'.hide chan ℓ = r.hide chan ℓ ∧ r.Uncited)
    run run') : ∀ {s s' : State} {evs evs' : List Ev}, s.Beside ℓ s' → ListBeside chan ℓ evs evs' →
    ListBeside chan ℓ (readRun s evs run) (readRun s' evs' run') := by
  induction h with
  | nil => exact fun _ h => h
  | cons h1 _ ih =>
    exact fun hs he => ih (hs.apply h1.1) (he.append (congrArg (· :: []) (readStep_beside hs he h1.2 h1.1)))

end Gabbro.Core.AB
