module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.OnA

/-!
  The refused text of `Twin.Base` from a free start: where the register it reads before it writes it holds one, a clause
  fails (`astray`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Twin

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- What the registers hold on the way to the clause. -/
def strays (f : Reg → Nat) : Nat → Prop
  | 0 | 1 => f 3 = 0 ∧ f 0 = 1
  | 2 => f 3 = 0 ∧ f 6 = 1
  | 3 => f 3 = 0 ∧ f 6 = 1 ∧ f 7 = 1
  | 4 => f 3 = 0 ∧ f 1 = 1
  | 5 => f 3 = 0
  | _ => False

/-- The address of a stage of the way. -/
def strayAt (j : Nat) : Nat := if j = 5 then 31 else 25 + j

theorem strays_step {j : Nat} (hj : j < 5) {l : Ctl} (h : strays l.reg j) (hp : l.pc = strayAt j) {hw : Hw} {s : State}
    {c : Ctx} {d : Nat} {tl : List (Ctx × Nat)} : ∃ i l', refInstr 25 unsetText l.pc = some i ∧ i.readsArrival = false ∧
      Exec hw s c l d tl i none l' ∧ strays l'.reg (j + 1) ∧ l'.pc = strayAt (j + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := twin_reads
  rw [hp]
  match j, hj with
  | 0, _ => exact ⟨_, _, h0, rfl, .const _ _, ⟨h.1, h.2⟩, congrArg (· + 1) hp⟩
  | 1, _ =>
    refine ⟨_, _, h1, rfl, .arith .., ⟨h.1, ?_⟩, congrArg (· + 1) hp⟩
    show Nat.lor (l.reg 0) (l.reg 0) % 2 ^ 64 = 1
    rw [show l.reg 0 = 1 from h.2]
    rfl
  | 2, _ => exact ⟨_, _, h2, rfl, .const _ _, ⟨h.1, h.2, rfl⟩, congrArg (· + 1) hp⟩
  | 3, _ =>
    refine ⟨_, _, h3, rfl, .arith .., ⟨h.1, ?_⟩, congrArg (· + 1) hp⟩
    show (if l.reg 6 = l.reg 7 then 1 else 0) % 2 ^ 64 = 1
    rw [show l.reg 6 = 1 from h.2.1, show l.reg 7 = 1 from h.2.2]
    rfl
  | 4, _ =>
    exact ⟨_, _, h4, rfl, .branchTaken _ _ (by rw [show l.reg 1 = 1 from h.2]; exact Nat.one_ne_zero), h.1, rfl⟩

variable {hw : Hw}

/-- Steps that touch no memory and tell nobody anything. -/
def bare : Step → Bool
  | .tick .. | .touch .. | .clause .. => true
  | _ => false

theorem mild_of_bare {s : Step} (h : bare s = true) : mild s = true := by cases s <;> first | rfl | cases h

/-- A run on which a clause fails, all of whose steps are bare. -/
def Fails (code : Code) (decl : Decl) (hw : Hw) (u : CSys) : Prop := ∃ es v, ReachesBy (CStep code decl hw) u es v ∧
  KeepsAll decl u.ref (emitted CEv.emit es) ∧ (emitted CEv.emit es).all bare = true ∧
  Step.clause 0 false ∈ emitted CEv.emit es

/-- The machine after a step of context `0`. -/
def after (hw : Hw) (u : CSys) (i : Instr) (r : Option Step) (l : Ctl) : CSys :=
  ⟨Step.apply (applyOpt u.ref r) (.tick 0 1 i.readsArrival), upd u.ctl 0 l, upd u.uarch (u.ref.dom 0) 0,
    u.timeline ++ [(0, (applyOpt u.ref r).dom 0, 1)]⟩

theorem act_zero {code : Code} {decl : Decl} (H : PlainHw hw) (hi : decl.outside 0 = false) {u : CSys}
    (h1 : u.ref.started 0 = true)
    (h2 : u.ref.ended 0 = false) {i : Instr} {r : Option Step} {l : Ctl}
    (h3 : code.instr (u.ctl 0).pc = some i)
    (h4 : Exec hw u.ref 0 ((u.ctl 0).atJoin code) 1 (u.ref.clockTicks hw.isolated 0) i r l) :
    CStep code decl hw u (some (.act 0 r (visibleTo u.ref r) 1 (u.ref.dom 0) 0 i.readsArrival)) (after hw u i r l) := by
  have h5 := CStep.act (code := code) (decl := decl) (hw := hw) (u := u) (c := 0) (i := i) (r := r) (l := l)
    (fun h => by have := h 0 h1 hi; rw [h2] at this; cases this) hi h1 h2 h3 (by rw [H.dur]; exact h4)
  rw [H.dur, H.touch, H.cell] at h5
  exact h5

theorem fails_step {code : Code} {decl : Decl} (H : PlainHw hw) (hi : decl.outside 0 = false)
    (hc : ∀ {pc i}, refInstr 25 unsetText pc = some i → code.instr pc = some i) : ∀ {j : Nat} {u : CSys}, j ≤ 5 →
    u.ref.started 0 = true → u.ref.ended 0 = false → strays (u.ctl 0).reg j → (u.ctl 0).pc = strayAt j →
      Fails code decl hw u := by
  have mild_step : ∀ {u : CSys} {i : Instr} {r : Option Step} {l : Ctl}, (∀ s, r = some s → bare s = true) →
      KeepsAll decl u.ref (CEv.emit (some (.act 0 r (visibleTo u.ref r) 1 (u.ref.dom 0) 0 i.readsArrival))) ∧
        (CEv.emit (some (.act 0 r (visibleTo u.ref r) 1 (u.ref.dom 0) 0 i.readsArrival))).all bare = true := by
    intro u i r l h
    cases r with
    | none => exact ⟨⟨kept_mild rfl, kept_mild rfl, trivial⟩, rfl⟩
    | some s =>
      refine ⟨⟨kept_mild (mild_of_bare (h s rfl)), kept_mild rfl, kept_mild rfl, trivial⟩, ?_⟩
      show (bare s && _) = true
      rw [h s rfl]
      rfl
  intro j
  generalize hk : 5 - j = k
  induction k generalizing j with
  | zero =>
    intro u hj h1 h2 h3 h4
    obtain rfl : j = 5 := by omega
    have hl : code.instr (u.ctl 0).pc = some (.assert 3) := by rw [h4]; exact hc twin_reads.2.2.2.2.2.2.2.1
    have h5 := act_zero H hi h1 h2 hl (.assert 3)
    have h6 : decide (((u.ctl 0).atJoin code).reg 3 ≠ 0) = false :=
      decide_eq_false fun h => h (show (u.ctl 0).reg 3 = 0 from h3)
    rw [h6] at h5
    obtain ⟨h7, h8⟩ := mild_step (u := u) (i := .assert 3) (r := some (.clause 0 false)) (l := u.ctl 0)
      fun s h => by cases h; rfl
    refine ⟨_, _, .cons _ h5 (.refl _), ?_, ?_, ?_⟩ <;>
      rw [show emitted CEv.emit [_] = CEv.emit _ from List.append_nil _]
    · exact h7
    · exact h8
    · exact List.mem_cons_self
  | succ k ih =>
    intro u hj h1 h2 h3 h4
    obtain ⟨i, l, a1, a2, a3, a4, a5⟩ := strays_step (hw := hw) (s := u.ref) (c := 0) (d := 1)
      (tl := u.ref.clockTicks hw.isolated 0) (l := (u.ctl 0).atJoin code) (j := j) (by omega) h3 h4
    have h5 := act_zero H hi h1 h2 (hc a1) a3
    obtain ⟨es, v, b1, b2, b3, b4⟩ := ih (j := j + 1) (by omega) (u := after hw u i none l) (by omega) h1 h2
      (by show strays (upd u.ctl 0 l 0).reg _; rw [upd, if_pos rfl]; exact a4)
      (by show (upd u.ctl 0 l 0).pc = _; rw [upd, if_pos rfl]; exact a5)
    refine ⟨_, v, .cons _ h5 b1, ⟨kept_mild rfl, kept_mild rfl, b2⟩, b3, ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b4)

end Gabbro.Core.Lang.M0a.Twin
