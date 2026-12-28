module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.Text

/-!
  Where a context of a code that `Idles` stands (`Stands`), and the one step it can take there on A.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Twin

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- The registers of the seven lines. -/
structure Five where
  z : Reg
  y : Reg
  x : Reg
  k : Reg
  s : Reg

/-- The seven lines, with their registers. -/
structure Lines (F : Five) (code : Code) (n : Nat) : Prop where
  ne : F.x ≠ F.k
  entry : ∀ c, code.entry c = n
  l0 : code.instr n = some (.const F.z 0)
  l1 : code.instr (n + 1) = some (.arith .lor F.x F.y F.y)
  l2 : code.instr (n + 2) = some (.const F.k 1)
  l3 : code.instr (n + 3) = some (.arith .eq F.s F.x F.k)
  l4 : code.instr (n + 4) = some (.branch F.s (n + 6))
  l5 : code.instr (n + 5) = some (.jump (n + 10))
  l6 : code.instr (n + 10) = some .stop
  l7 : code.instr (n + 11) = none
  l8 : ∃ i, code.instr (n + 6) = some i ∧ plainLine i = true

theorem lines_of {code : Code} {n : Nat} (h : Idles code n) : ∃ F, Lines F code n := by
  obtain ⟨he, z, y, x, k, s, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨z, y, x, k, s⟩, h0, he, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- What the registers `f` hold where a context stands at line `j`. -/
def Five.holds (F : Five) (f : Reg → Nat) : Nat → Prop
  | 0 | 1 => f F.y = 0
  | 2 => f F.x = 0
  | 3 => f F.x = 0 ∧ f F.k = 1
  | 4 => f F.s = 0
  | 5 | 10 | 11 => True
  | _ => False

/-- The line a context at line `j` goes to. -/
def following : Nat → Nat
  | 5 => 10
  | j => j + 1

/-- The control stands at line `j`, and nothing in it has a label. -/
structure Stands (F : Five) (n j : Nat) (l : Ctl) : Prop where
  pc : l.pc = n + j
  lab : ∀ r, l.lab r = 0
  ctl : ∀ e ∈ l.ctl, e.1 = 0
  regs : F.holds l.reg j

theorem fold_zero : ∀ {l : List (Nat × Nat)}, (∀ e ∈ l, e.1 = 0) → l.foldl (fun a e => a ||| e.1) 0 = 0
  | [], _ => rfl
  | e :: l, h => by
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact fold_zero fun e he => h e (List.mem_cons_of_mem _ he)

variable {F : Five} {code : Code} {n j : Nat} {l : Ctl}

theorem Stands.course (h : Stands F n j l) : l.ctlLab = 0 := fold_zero h.ctl

theorem Stands.join (h : Stands F n j l) : Stands F n j (l.atJoin code) :=
  ⟨h.pc, h.lab, fun e he => h.ctl e (List.mem_filter.mp he).1, h.regs⟩

/-- What a step of a context at line `j` shows. -/
def shown (c : Ctx) (j : Nat) : Option Step := if j = 10 then some (.endCtx c 0) else none

theorem Stands.put (h : Stands F n j l) (hj : j ≠ 5) {r : Reg} {v lb : Nat} (h0 : lb = 0)
    (hr : F.holds (upd l.reg r (v % 2 ^ 64)) (j + 1)) : Stands F n (following j) (l.set r v lb).next := by
  have hf : following j = j + 1 := by unfold following; split <;> first | exact absurd rfl hj | rfl
  rw [hf]
  refine ⟨congrArg (· + 1) h.pc, fun q => ?_, h.ctl, hr⟩
  show upd l.lab r lb q = 0
  unfold upd
  split
  · exact h0
  · exact h.lab q

/-- **At every line there is one step, and it goes to the line after it.** -/
theorem Lines.does (L : Lines F code n) (h : Stands F n j l) (hj : j ≠ 11) {hw : Hw} {s : State} {c : Ctx} {d : Nat}
    {tl : List (Ctx × Nat)} : ∃ i l', code.instr l.pc = some i ∧ i.readsArrival = false ∧
      Exec hw s c l d tl i (shown c j) l' ∧ Stands F n (following j) l' ∧
      ∀ r l'', Exec hw s c l d tl i r l'' → r = shown c j ∧ l'' = l' := by
  have h0 := h.course
  have hh := h.regs
  rw [h.pc]
  match j, hh with
  | 0, hh =>
    refine ⟨_, _, L.l0, rfl, .const _ _, h.put nofun h0 ?_, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
    show upd _ _ _ F.y = 0
    unfold upd
    split
    · rfl
    · exact hh
  | 1, hh =>
    refine ⟨_, _, L.l1, rfl, .arith .., h.put nofun ?_ ?_, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
    · rw [h.lab, h0]; rfl
    · show upd _ _ _ F.x = 0
      have hh : l.reg F.y = 0 := hh
      rw [upd, if_pos rfl, hh]
      rfl
  | 2, hh =>
    refine ⟨_, _, L.l2, rfl, .const _ _, h.put nofun h0 ⟨?_, ?_⟩, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
    · rw [upd, if_neg L.ne]; exact hh
    · rw [upd, if_pos rfl]; rfl
  | 3, hh =>
    refine ⟨_, _, L.l3, rfl, .arith .., h.put nofun ?_ ?_, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
    · rw [h.lab, h.lab, h0]; rfl
    · show upd _ _ _ F.s = 0
      rw [upd, if_pos rfl, hh.1, hh.2]
      rfl
  | 4, hh =>
    refine ⟨_, _, L.l4, rfl, .branchNext _ _ hh, ⟨congrArg (· + 1) h.pc, h.lab, fun e he => ?_, trivial⟩,
      fun _ _ h => by cases h with
        | branchTaken _ _ h1 => exact absurd hh h1
        | branchNext => exact ⟨rfl, rfl⟩⟩
    rcases List.mem_cons.mp he with rfl | he
    · show l.lab _ ||| _ = 0
      rw [h.lab]
      cases hf : l.ctl.find? fun e => e.2 == l.pc with
      | none => rfl
      | some e => exact (Nat.zero_or _).trans (h.ctl e (List.mem_of_find?_eq_some hf))
    · exact h.ctl e (List.mem_filter.mp he).1
  | 5, _ => exact ⟨_, _, L.l5, rfl, .jump _, ⟨rfl, h.lab, h.ctl, trivial⟩, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩⟩
  | 10, _ =>
    refine ⟨_, l.cleared, L.l6, rfl, ?_, ⟨congrArg (· + 1) h.pc, fun _ => rfl,
      fun _ h => absurd h List.not_mem_nil, trivial⟩, fun _ _ h => ?_⟩
    · have h1 := Exec.stop (hw := hw) (s := s) (c := c) (l := l) (d := d) (tl := tl)
      rw [h0] at h1
      exact h1
    · cases h
      rw [h0]
      exact ⟨rfl, rfl⟩
  | 11, _ => exact absurd rfl hj

end Gabbro.Core.Lang.M0a.Twin
