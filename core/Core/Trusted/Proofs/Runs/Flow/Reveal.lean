module

public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowRun
public import Core.Trusted.Axiomatic.Thread

/-
  Declared releases of a decided amount (`declare reveal`): the result of a revealed comparison is public, so a login
  that compares, branches and answers passes the flow legs; the secret-free runs of noninterference take either result,
  while a program that reveals nothing has exactly the runs of its hardware there; and what is revealed is counted.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- An instruction runs alike with free and with fixed results of comparisons, where the context reveals none or the
    results may be free afterwards. -/
theorem Exec.freeTold {hw : Hw} {f f' : Bool} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Option Step} {l' : Ctl} (hf : f' = false → f = false ∨ hw.reveals c = 0)
    (h : Exec { hw with freeTold := f } s c l d tl i r l') : Exec { hw with freeTold := f' } s c l d tl i r l' := by
  cases h with
  | ctEq r a b v hv he =>
    exact Exec.ctEq r a b v hv fun hor => he (hor.elim (fun h1 => (hf h1).imp id id) Or.inr)
  | branchTaken r t h => exact Exec.branchTaken r t h
  | branchNext r t h => exact Exec.branchNext r t h
  | _ => constructor <;> assumption

/-- Every instruction of the hardware runs in the secret-free runs too. -/
theorem Exec.simulated {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} {l' : Ctl} (h : Exec hw s c l d tl i r l') : Exec hw.simulated s c l d tl i r l' :=
  Exec.freeTold (hw := hw) (f := hw.freeTold) (f' := true) nofun h

/-- A context that reveals nothing runs in the secret-free runs exactly as on the hardware: for its secrets
    noninterference promises what it promises without the declaration. -/
theorem Exec.simulated_iff {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} {l' : Ctl} (hr : hw.reveals c = 0) :
    Exec hw.simulated s c l d tl i r l' ↔ Exec hw s c l d tl i r l' :=
  ⟨Exec.freeTold (hw := hw) (f := true) (f' := hw.freeTold) fun _ => Or.inr hr, Exec.simulated⟩

/-- On the hardware a revealed comparison tells exactly whether the two words are equal. -/
theorem Exec.told_eq {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {r a b : Reg}
    {st : Option Step} {l' : Ctl} (hf : hw.freeTold = false) (hr : hw.reveals c ≠ 0)
    (h : Exec hw s c l d tl (.ctEq r a b) st l') :
    st = some (.ctEq c (l.cap a) (l.cap b) d (some (if s.word (l.cap a).loc = s.word (l.cap b).loc then 1 else 0))) := by
  cases h with
  | ctEq _ _ _ v hv he => rw [if_neg hr, he (Or.inl hf)]

/-- In the secret-free runs a revealed comparison takes either result, whatever the words compared are: such a run
    learns the secret's comparison from the told result alone. -/
theorem Exec.told_free {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {r a b : Reg}
    (hr : hw.reveals c ≠ 0) (v : Nat) (hv : v ≤ 1) :
    ∃ l', Exec hw.simulated s c l d tl (.ctEq r a b) (some (.ctEq c (l.cap a) (l.cap b) d (some v))) l' ∧
      l'.reg r = v := by
  have h := Exec.ctEq (hw := hw.simulated) (s := s) (c := c) (l := l) (d := d) (tl := tl) r a b v hv
    fun hor => hor.elim (fun h1 => by cases h1) fun h2 => (hr h2).elim
  rw [if_neg (show ¬ hw.simulated.reveals c = 0 from hr)] at h
  exact ⟨_, h, (show upd l.reg r (v % 2 ^ 64) r = v % 2 ^ 64 from if_pos rfl).trans
    (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hv (Nat.one_lt_two_pow (by omega))))⟩

/-- A login: a context that reveals its comparisons compares two secrets through public handles under public control and
    branches on the result. The result and the control after the branch are public, so what it then sends, asks or
    stores passes the flow legs on either arm. -/
theorem login_public {hw : Hw} {s s' : State} {c : Ctx} {l l₁ l₂ : Ctl} {d d' : Nat} {tl tl' : List (Ctx × Nat)}
    {r a b : Reg} {t : Nat} {st st' : Option Step} (hr : hw.reveals c ≠ 0) (ha : l.capLab a = 0)
    (hb : l.capLab b = 0) (hc : ∀ e ∈ l.ctl, e.1 = 0) (h₁ : Exec hw s c l d tl (.ctEq r a b) st l₁)
    (h₂ : Exec hw s' c l₁ d' tl' (.branch r t) st' l₂) :
    l₁.lab r = 0 ∧ (∀ e ∈ l₂.ctl, e.1 = 0) ∧ l₂.ctlLab = 0 := by
  have hctl : l.ctlLab = 0 := foldl_or_zero Prod.fst l.ctl hc
  have hlab : l₁.lab r = 0 ∧ ∀ e ∈ l₁.ctl, e.1 = 0 := by
    cases h₁ with
    | ctEq _ _ _ v hv he =>
      refine ⟨?_, hc⟩
      show upd l.lab r _ r = 0
      rw [show ∀ x, upd l.lab r x r = x from fun x => if_pos rfl]
      rw [if_neg hr, ha, hb, hctl]
      rfl
  have key : ∀ pc', ∀ e ∈ (l₁.branched r pc').ctl, e.1 = 0 := by
    intro pc' e he
    rcases List.mem_cons.mp he with rfl | he
    · show l₁.lab r ||| ((l₁.ctl.find? fun e => e.2 == l₁.pc).map Prod.fst).getD 0 = 0
      rw [hlab.1, Nat.zero_or]
      cases hf : l₁.ctl.find? fun e => e.2 == l₁.pc with
      | none => rfl
      | some e' => exact hlab.2 e' (List.mem_of_find?_eq_some hf)
    · exact hlab.2 e (List.mem_filter.mp he).1
  have h2 : ∀ e ∈ l₂.ctl, e.1 = 0 := by
    cases h₂ with
    | branchTaken => exact key _
    | branchNext => exact key _
  exact ⟨hlab.1, h2, foldl_or_zero Prod.fst l₂.ctl h2⟩

/-- The declared number is a limit: a run that reveals one comparison without a declaration is refused. -/
theorem releasesDeclared_counts {decl : Decl} {init : State} {c : Ctx} {a b : Cap} {d v : Nat}
    (h : ReleasesDeclared decl init [.ctEq c a b d (some v)]) : 0 < decl.reveal c := by
  have hn : ∀ k, 0 ≤ k → k < 1 → ([Step.ctEq c a b d (some v)] : Run)[k]? ≠ some .crash ∧
      ([Step.ctEq c a b d (some v)] : Run)[k]? ≠ some .crashWarm := by
    intro k _ hk
    obtain rfl : k = 0 := by omega
    exact ⟨nofun, nofun⟩
  refine Nat.lt_of_lt_of_le ?_ (h.2 c 0 1 hn)
  refine List.countP_pos_iff.mpr ⟨0, List.mem_range.mpr Nat.one_pos, ?_⟩
  exact decide_eq_true (rfl : c = c)

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- As `Exec.freeTold`, over B. -/
theorem Emits.freeTold {x : Execution} {hw : Hw} {f f' : Bool} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl}
    {instr : Instr} {e : Ev} (hf : f' = false → f = false ∨ hw.reveals c = 0)
    (h : Emits x { hw with freeTold := f } dur c i t instr e t') :
    Emits x { hw with freeTold := f' } dur c i t instr e t' := by
  cases h with
  | ctEq r a b va vb la lb v fa fb hv he h1 h2 h3 h4 =>
    exact Emits.ctEq r a b va vb la lb v fa fb hv
      (fun hor => he (hor.elim (fun h1 => (hf h1).imp id id) Or.inr)) h1 h2 h3 h4
  | _ => constructor <;> assumption

/-- As `Exec.simulated`, over B. -/
theorem Emits.simulated {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl}
    {instr : Instr} {e : Ev} (h : Emits x hw dur c i t instr e t') : Emits x hw.simulated dur c i t instr e t' :=
  Emits.freeTold (hw := hw) (f := hw.freeTold) (f' := true) nofun h

/-- As `Exec.simulated_iff`, over B. -/
theorem Emits.simulated_iff {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl}
    {instr : Instr} {e : Ev} (hr : hw.reveals c = 0) :
    Emits x hw.simulated dur c i t instr e t' ↔ Emits x hw dur c i t instr e t' :=
  ⟨Emits.freeTold (hw := hw) (f := true) (f' := hw.freeTold) fun _ => Or.inr hr, Emits.simulated⟩

/-- As `login_public`, over B: the result of a revealed comparison through public handles under public control is
    public. -/
theorem Emits.told_public {x : Execution} {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} {t t' : TCtl}
    {r a b : Reg} {e : Ev} (hr : hw.reveals c ≠ 0) (ha : t.capLab a = 0) (hb : t.capLab b = 0) (hc : t.ctlLab = 0)
    (h : Emits x hw dur c i t (.ctEq r a b) e t') : t'.lab r = 0 := by
  cases h with
  | ctEq _ _ _ va vb la lb v fa fb hv he h1 h2 h3 h4 =>
    show upd t.lab r _ r = 0
    rw [show ∀ x, upd t.lab r x r = x from fun x => if_pos rfl]
    rw [if_neg hr, ha, hb, hc]
    rfl

end Gabbro.Core.Axiomatic
