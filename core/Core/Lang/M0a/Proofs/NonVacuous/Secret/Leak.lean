module

public import Core.Lang.M0a.Proofs.NonVacuous.Secret.ZeroB
public import Core.Lang.M0a.Proofs.Goal.Secret

/-
  Noninterference fails for a program that writes no word and shows a number it read: a run without a secret would have
  to show it too, and there every read is zero. So one run with no public input and with such a read refutes the leg, on
  machine A and on machine B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB
open Gabbro.Core.Axiomatic (Ev Execution Handle Obs)

/-- The outside writes zeros. -/
def ZeroWritten (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ i h e a d, x.event i = some (.access h e a d) → outside e.ctx = true → e.kind.writes = true → e.value = 0

/-- What the outside writes is a secret, zero then, or a public input. -/
theorem zero_written {x : Execution} {outside : Ctx → Bool} {clearance : Ctx → Nat} {ℓ : Nat}
    {wall : List (Ctx × Nat) → Nat} {iso : Nat → Bool} (hn : ∀ i e, x.event i = some e → i < x.size)
    (h1 : x.SecretsZero outside clearance ℓ)
    (h2 : x.lowInputs outside clearance wall iso ℓ = []) : ZeroWritten x outside := by
  intro i h e a d he ho hk
  by_cases h3 : x.LocAbove i e.loc ℓ
  · exact h1.2.1 i h e a d he ho hk h3
  · have h4 : x.inputOf outside clearance ℓ i (x.event i) = some (.written e.ctx e.loc e.value) := by
      rw [he]
      exact if_pos ⟨ho, hk, h3⟩
    have h5 := List.filterMap_eq_nil_iff.mp h2 i (List.mem_range.mpr (hn _ _ he))
    rw [h4] at h5
    cases h5

/-- A read shown is a read of the program. -/
theorem read_shown {x : Execution} {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {chan level : Nat → Nat} {iso : Nat → Bool} {ℓ c l v t : Nat}
    (h : (Obs.read c l v, t) ∈ x.lowOutputs hw outside conf clearance release chan level iso ℓ) :
    ∃ i h e a d, x.event i = some (.access h e a d) ∧ outside e.ctx = false ∧ e.value = v := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨o, h1, h2⟩ := List.mem_map.mp h
    have h1 := Option.mem_toList.mp h1
    cases h2
    exfalso
    revert h1
    unfold Execution.obsOf
    repeat' split
    all_goals exact nofun
  · obtain ⟨o, h1, h2⟩ := List.mem_map.mp h
    have h1 := Option.mem_toList.mp h1
    cases h2
    revert h1
    unfold Execution.viewOf
    split
    · rename_i hh e a d he
      split
      · rename_i h3
        intro h1
        cases h1
        exact ⟨i, hh, e, a, d, he, h3.1, rfl⟩
      · exact nofun
    · split <;> exact nofun
    · exact nofun

/-- An access of the reading is an access of the run. -/
theorem readStep_access {s : State} {evs : List Ev} {r : Step} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hr : readStep s evs r = .access h e a d) :
    ∃ c via ev b, r = .access c via ev b d ∧ e.ctx = ev.ctx ∧ e.kind = ev.kind ∧ e.value = ev.value := by
  cases r <;> first
    | cases hr
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
    | cases hr; done

variable {M : CodeModel} {p : String} {hw : Hw} {ℓ : Nat}

/-- What the goal's hardware for the runs without a secret adds changes nothing here. -/
theorem Shut.simulated (H : Shut hw) : Shut hw.simulated :=
  ⟨H.faults, H.crashes, H.steady, H.closed, H.quiet, H.kept, H.coherent, H.fresh, H.whole⟩

/-- One execution with no public input that shows a number read refutes noninterference over B. -/
theorem not_secure (hc : ∀ pc i, (M.code p).instr pc = some i → writesNone i = true) (H : Shut hw)
    {x : Execution} (hx : M.execsB p hw x)
    (hi : x.lowInputs (M.decl p).outside (M.decl p).clearance hw.wall hw.isolated ℓ = [])
    {c l v t : Nat} (hv : v ≠ 0) (ho : (Obs.read c l v, t) ∈ x.lowOutputs hw (M.decl p).outside hw.confined
      (M.decl p).clearance (M.decl p).release (M.decl p).channelLevel (M.decl p).level hw.isolated ℓ) :
    ¬ M.Secure p hw ℓ (M.execsB p) := by
  intro h
  obtain ⟨y, h1, h2, -, h3, -, h4, -⟩ := h x hx
  rw [← h4] at ho
  obtain ⟨i, _, _, _, _, h5, h6, h7⟩ := read_shown ho
  exact hv (h7.symm.trans (execution_zero hc H.simulated h1.1 (zero_written
    (fun _ _ he => h1.1.2.2.1.lt_size he) h2 (h3.trans hi)) h5 h6))

/-- The runs of a machine as traces of it. -/
theorem reaches_trace {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v : Sys} {es : List (Option Ev)}
    (h : ReachesBy step u es v) : ∃ tr, Trace step u tr ∧ tr.map Prod.fst = es := by
  induction h with
  | refl => exact ⟨[], .nil _, rfl⟩
  | cons e h1 _ ih =>
    obtain ⟨tr, h2, h3⟩ := ih
    exact ⟨_ :: tr, .cons h1 h2, congrArg (e :: ·) h3⟩

/-- One run with no public input that shows a number read refutes noninterference over A. -/
theorem not_secureA (hc : ∀ pc i, (M.code p).instr pc = some i → writesNone i = true) (H : Shut hw)
    (hs : ∀ a, (M.init p).ref.word a = 0) {es : List (Option CEv)} {u : CSys}
    (hx : ReachesBy (M.step p hw) (M.init p) es u) {x : Execution}
    (hr : x = Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p) (M.start p).durable (M.init p).uarch)
    (hi : x.lowInputs (M.decl p).outside (M.decl p).clearance hw.wall hw.isolated ℓ = [])
    {c l v t : Nat} (hv : v ≠ 0) (ho : (Obs.read c l v, t) ∈ x.lowOutputs hw (M.decl p).outside hw.confined
      (M.decl p).clearance (M.decl p).release (M.decl p).channelLevel (M.decl p).level hw.isolated ℓ) :
    ¬ M.SecureA p hw ℓ := by
  intro h
  obtain ⟨tr, h1, h2⟩ := reaches_trace hx
  have hr : x = M.readOfFrom p (M.start p) (M.init p).uarch tr := by
    rw [hr, ← h2]
    rfl
  obtain ⟨tr', h3, h4, -, h5, -, h6, -⟩ := h tr h1
  rw [hr] at hi ho
  rw [← h6] at ho
  have h7 := h5.trans hi
  obtain ⟨v', h8⟩ := trace_reaches h3
  have get : ∀ {k e}, (M.readOfFrom p (M.start p) (M.init p).uarch tr').event k = some e →
      ∃ r ∈ emitted CEv.emit (tr'.map Prod.fst), ∃ s evs, readStep s evs r = e := fun {k e} he => by
    by_cases hk : k < (emitted CEv.emit (tr'.map Prod.fst)).length
    · exact ⟨_, List.getElem_mem hk, _, _, Option.some.inj ((AB.readRun_get _ _ k hk).symm.trans he)⟩
    · cases (AB.readRun_get_none _ _ k (Nat.le_of_not_lt hk)).symm.trans he
  have small : ∀ i e, (M.readOfFrom p (M.start p) (M.init p).uarch tr').event i = some e →
      i < (M.readOfFrom p (M.start p) (M.init p).uarch tr').size := fun i e he =>
    (List.getElem?_eq_some_iff.mp he).1
  have h12 := zero_written small h4 h7
  have h13 := run_zero hc H.simulated h8 hs fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have h14 := AB.readRun_get (M.start p) _ k hk
    revert h14
    cases (emitted CEv.emit (tr'.map Prod.fst))[k] with
    | access c via ev b d =>
      intro h14
      have h15 := h12 k _ _ _ _ h14
      exact h15
    | _ => exact fun _ => trivial
  obtain ⟨i, _, _, _, _, h9, h10, h11⟩ := read_shown ho
  obtain ⟨r, h15, _, _, h16⟩ := get h9
  obtain ⟨_, _, ev, _, rfl, h17, -, h18⟩ := readStep_access h16
  exact hv (h11.symm.trans (h18.trans (h13 _ h15 (h17 ▸ h10))))

end Gabbro.Core.Lang.M0a
