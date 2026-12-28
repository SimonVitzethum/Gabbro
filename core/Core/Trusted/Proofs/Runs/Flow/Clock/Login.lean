module

public import Core.Trusted.Proofs.Runs.Flow.WritesFirstRun

/-
  Whether an answer came is public: a login that asks for a secret, looks until the answer is there, asks again and
  ends passes the flow leg over A and over B, whatever the label of the answer. Only what the answer says keeps its
  label (`msgPayload`), and this code does not read it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A login: a question whose answer is secret is asked, its answer looked for until it came, and then the context asks
    again and ends. Whoever sees the second question and the end learns that the answer came, not what it says. -/
def loginProgram (question : Nat) : List Instr :=
  [.const 0 question, .ask 0, .take 0 0, .msgPresent 1 0, .branch 1 6, .jump 2, .ask 0, .stop]

theorem login_clean (question : Nat) : ∃ W K, Clean (LibAB.Code.ofList (loginProgram question) fun _ => 0) W K :=
  ⟨_, _, clean_of_table (W := [[], [0], [0], [0], [0, 1], [0], [0], [0], []]) (K := []) rfl⟩

theorem login_unread (question : Nat) : (LibAB.Code.ofList (loginProgram question) fun _ => 0).Unread := by
  intro pc r m h
  have h : (loginProgram question)[pc]? = some (.msgPayload r m) := h
  match pc with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases h
  | _ + 8 => cases h

theorem login_writesFirst (question : Nat) : (LibAB.Code.ofList (loginProgram question) fun _ => 0).WritesFirst :=
  writesFirst_of_ranges (W := [(0, 1, 8), (1, 4, 5)]) (K := []) rfl rfl

/-- The flow leg of A accepts the login, whatever the label of its answer: what the loop learns, that the answer came,
    is public, so the question and the end after it are too. -/
theorem login_flowsKept (question : Nat) {decl : Decl} {hw : Hw} (hr : SoundRegs hw) {u₀ : CSys}
    (h0 : AdmissibleCtl (LibAB.Code.ofList (loginProgram question) fun _ => 0) u₀.ctl) (level chan : Nat → Nat)
    (hpub : ∀ tr, Trace (CStep (LibAB.Code.ofList (loginProgram question) fun _ => 0) decl hw) u₀ tr → ∀ k c,
      hw.domLevel ((preState u₀ tr k).ref.dom c) = 0 ∧ (preState u₀ tr k).ref.shapeLab = 0 ∧
        (preState u₀ tr k).ref.freshFree = []) :
    FlowsKept (CStep (LibAB.Code.ofList (loginProgram question) fun _ => 0) decl hw)
      (LibAB.Code.ofList (loginProgram question) fun _ => 0) hw level chan u₀ := by
  obtain ⟨W, K, hcl⟩ := login_clean question
  refine hcl.flowsKept (U := True) (fun _ => login_unread question) (login_writesFirst question) hr h0 level chan
    fun tr htr k c r v d cell w rd i he hi => ?_
  obtain ⟨h1, h2, h3⟩ := hpub tr htr k c
  refine ⟨h1, h2, h3, Or.inr trivial, fun q hq => ?_⟩
  have hi : (loginProgram question)[((preState u₀ tr k).ctl c).pc]? = some i := hi
  generalize ((preState u₀ tr k).ctl c).pc = pc at hi
  match pc with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => cases hi; cases hq
  | _ + 8 => cases hi

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The flow leg of B accepts the login too: what a context meets is public but for its answers (`PublicX True`). -/
theorem login_flowsKeptB (question : Nat) {E : Execution → Prop} {hw : Hw} {outside : Ctx → Bool}
    (hr : hw.cpuFaults = false) (level chan : Nat → Nat)
    (hpub : ∀ x, E x → ∀ c, outside c = false → PublicX True hw x c) :
    FlowsKeptB E (LibAB.Code.ofList (loginProgram question) fun _ => 0) hw outside level chan :=
  let ⟨_, _, hcl⟩ := login_clean question
  Clean.flowsKeptB hcl (fun _ => login_unread question) (login_writesFirst question) hr level chan hpub

end Gabbro.Core.Axiomatic
