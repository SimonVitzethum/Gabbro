module

public import Core.Trusted.Runs.Forms
public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient

/-
  The word that heads a line names the effect of the instruction the line is read as, whatever the line.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The effect of the step an instruction makes. -/
def effectNamed : Instr → Option Effect
  | .alloc .. | .allocS .. | .allocP .. => some .alloc
  | .free _ => some .free
  | .grant .. => some .grant
  | .share .. => some .share
  | .quarantine _ => some .quarantine
  | .revoke _ => some .revoke
  | .protect _ => some .protect
  | .erase _ => some .erase
  | .persist _ => some .persist
  | .wrap .. => some .wrap
  | .crypto .. | .mac .. => some .crypto
  | .spawn .. => some .spawn
  | .join _ => some .join
  | .lock .. => some .lock
  | .unlock _ => some .unlock
  | .send .. => some .send
  | .ask _ => some .ask
  | .switchDomain _ => some .switchDomain
  | .clock _ => some .clock
  | .preempt _ => some .preempt
  | .mark _ => some .mark
  | .require _ => some .require
  | .assert _ => some .clause
  | _ => none

/-- On machine A an instruction has the effect it names, whatever the state and the hardware. -/
theorem exec_effect {hw : Hw} {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Option Step} (h : Exec hw s c l d tl i r l') : r.bind Step.effect = effectNamed i := by
  cases h <;> rfl

/-- What a step of a context of the program is: its instruction, done. -/
theorem acted {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {c : Ctx} {r : Option Step} {v : Bool}
    {d cell w : Nat} {rd : Bool} (h : CStep code decl hw u (some (.act c r v d cell w rd)) t) :
    ∃ i l, code.instr (u.ctl c).pc = some i ∧ t.ctl = upd u.ctl c l ∧
      Exec hw u.ref c ((u.ctl c).atJoin code) d (u.ref.clockTicks hw.isolated c) i r l := by
  cases h with
  | act _ _ _ _ h1 h2 => exact ⟨_, _, h1, rfl, h2⟩

/-- One word of a table. -/
theorem word_case {α : Type} {b : Bool} {x y : Option α} {a : α} {P : Prop} (h : (if b = true then x else y) = some a)
    (h1 : b = true → x = some a → P) (h2 : b = false → y = some a → P) : P := by
  cases b with
  | true => exact h1 rfl h
  | false => exact h2 rfl h

theorem bind_case {α β : Type} {x : Option α} {f : α → Option β} {b : β} {P : Prop} (h : (x >>= f) = some b)
    (k : ∀ a, f a = some b → P) : P := by
  cases x with
  | none => cases h
  | some a => exact k a h

theorem none_case {α : Type} {a : α} {P : Prop} (h : none = some a) : P := by cases h

/-- The effect of the instruction a line with these words is read as stands in the table of the words, and the line is
    no declaration. -/
def ReadFits (w : List Char) (s : Stmt) : Prop :=
  (∀ names, effectsOfWord w = (effectNamed (elaborateStmt names s)).toList) ∧ (w == "declare".toList) = false

/-- One word of the table, in the hypothesis about the words behind it. -/
local macro "word" h:ident : tactic => `(tactic| (
  refine word_case $h (fun hw $h => ?_) fun hf h1 => ?_
  · rw [eq_of_beq hw]
    split at $h:ident <;>
      first
        | exact none_case $h
        | (cases Option.some.inj $h; exact ⟨fun _ => rfl, rfl⟩)
        | (repeat refine bind_case $h fun _ $h => ?_
           cases Option.some.inj $h
           exact ⟨fun _ => rfl, rfl⟩)
  replace $h:ident := h1
  clear h1))

theorem parse_rmw {w : List Char} {rest : List (List Char)} {x : RmwOp Operand × List (List Char)}
    (h : parseRmw w rest = some x) : effectsOfWord w = [] ∧ (w == "declare".toList) = false := by
  unfold parseRmw at h
  split at h
  · rename_i p hp
    have h1 := List.find?_some hp
    have h2 := List.mem_of_find?_eq_some hp
    rw [eq_of_beq h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · split at h
    · split at h
      · rename_i hw
        rcases hw with hw | hw <;> rw [eq_of_beq hw] <;> exact ⟨rfl, rfl⟩
      · cases h
    · cases h

/-- The words of the table before those of a read-modify-write, in its order, in two parts. -/
def wordsA : List String := ["const", "arith", "jump", "branch"]
def wordsB : List String := ["alloc", "allocS", "free", "load", "store"]

/-- The words behind them, up to the middle of the table, in three parts. -/
def wordsC : List String := ["fence", "send", "ask", "take", "grant"]
def wordsD : List String := ["pick", "quarantine", "revoke", "erase", "persist"]
def wordsE : List String := ["protect", "spawn", "join", "stop", "switchDomain", "clock"]

/-- No word of the list heads the line. -/
abbrev Apart (w : List Char) (l : List String) : Prop := (l.all fun x => !(w == x.toList)) = true

theorem word_skip {α : Type} {b : Bool} {x y : Option α} {a : α} (h : (if b = true then x else y) = some a)
    (h1 : b = false) : y = some a := by
  subst h1
  exact h

/-- A part of the table no word of which heads the line. -/
local macro "skip" h:ident h1:ident n:num : tactic => `(tactic|
  iterate $n
    replace $h:ident := word_skip $h ($h1).1
    replace $h1:ident := ($h1).2)

/-- No word of the part heads the line. -/
local macro "none" : tactic => `(tactic| (
  simp only [Apart, wordsA, wordsB, wordsC, wordsD, wordsE, List.all_cons, List.all_nil,
    Bool.and_eq_true, Bool.not_eq_true']
  repeat' (first | assumption | exact rfl | constructor)))

variable {w : List Char} {rest : List (List Char)} {s : Stmt}

theorem parse_f (h : parseLineWords (w :: rest) = some s)
    (ha : Apart w wordsA) (hb : Apart w wordsB) (hr : parseRmw w rest = none) (hc : Apart w wordsC)
    (hd : Apart w wordsD) (he : Apart w wordsE) :
    ReadFits w s := by
  have ka := ha
  have kb := hb
  have kc := hc
  have kd := hd
  have ke := he
  simp only [Apart, wordsA, wordsB, wordsC, wordsD, wordsE, List.all_cons, Bool.and_eq_true,
    Bool.not_eq_true'] at ka kb kc kd ke
  unfold parseLineWords at h
  dsimp only at h
  skip h ka 4
  skip h kb 5
  rw [hr] at h
  dsimp only at h
  skip h kc 5
  skip h kd 5
  skip h ke 6
  iterate 16 word h
  cases h

theorem parse_e (h : parseLineWords (w :: rest) = some s)
    (ha : Apart w wordsA) (hb : Apart w wordsB) (hr : parseRmw w rest = none) (hc : Apart w wordsC)
    (hd : Apart w wordsD) :
    ReadFits w s := by
  have h0 := h
  have ka := ha
  have kb := hb
  have kc := hc
  have kd := hd
  simp only [Apart, wordsA, wordsB, wordsC, wordsD, List.all_cons, Bool.and_eq_true,
    Bool.not_eq_true'] at ka kb kc kd
  unfold parseLineWords at h
  dsimp only at h
  skip h ka 4
  skip h kb 5
  rw [hr] at h
  dsimp only at h
  skip h kc 5
  skip h kd 5
  iterate 6 word h
  clear h
  exact parse_f h0 ha hb hr hc hd (by none)

theorem parse_d (h : parseLineWords (w :: rest) = some s)
    (ha : Apart w wordsA) (hb : Apart w wordsB) (hr : parseRmw w rest = none) (hc : Apart w wordsC) :
    ReadFits w s := by
  have h0 := h
  have ka := ha
  have kb := hb
  have kc := hc
  simp only [Apart, wordsA, wordsB, wordsC, List.all_cons, Bool.and_eq_true,
    Bool.not_eq_true'] at ka kb kc
  unfold parseLineWords at h
  dsimp only at h
  skip h ka 4
  skip h kb 5
  rw [hr] at h
  dsimp only at h
  skip h kc 5
  iterate 5 word h
  clear h
  exact parse_e h0 ha hb hr hc (by none)

theorem parse_c (h : parseLineWords (w :: rest) = some s)
    (ha : Apart w wordsA) (hb : Apart w wordsB) (hr : parseRmw w rest = none) :
    ReadFits w s := by
  have h0 := h
  have ka := ha
  have kb := hb
  simp only [Apart, wordsA, wordsB, List.all_cons, Bool.and_eq_true,
    Bool.not_eq_true'] at ka kb
  unfold parseLineWords at h
  dsimp only at h
  skip h ka 4
  skip h kb 5
  rw [hr] at h
  dsimp only at h
  iterate 5 word h
  clear h
  exact parse_d h0 ha hb hr (by none)

theorem parse_b (h : parseLineWords (w :: rest) = some s)
    (ha : Apart w wordsA) :
    ReadFits w s := by
  have h0 := h
  have ka := ha
  simp only [Apart, wordsA, List.all_cons, Bool.and_eq_true,
    Bool.not_eq_true'] at ka
  unfold parseLineWords at h
  dsimp only at h
  skip h ka 4
  iterate 5 word h
  generalize hr : parseRmw w rest = o at h
  cases o with
  | some x =>
    have hw := parse_rmw hr
    replace h : (match x.2 with
      | [r, k, off, v, ord, ty, width] => do
        return .rmw x.1 (parseOperand r) (parseOperand k) (parseOperand off) (parseOperand v)
          (← orderOfWord ord) (← natWord ty) (← natWord width)
      | [r, k, off, v, ord, ty, width, first, len] => do
        return .rmw x.1 (parseOperand r) (parseOperand k) (parseOperand off) (parseOperand v)
          (← orderOfWord ord) (← natWord ty) (← natWord width) (some (parseOperand first, ← natWord len))
      | _ => none) = some s := h
    split at h <;>
      first
        | exact none_case h
        | (repeat refine bind_case h fun _ h => ?_
           cases Option.some.inj h
           exact ⟨fun _ => hw.1, hw.2⟩)
  | none =>
    clear h
    exact parse_c h0 ha (by none) hr

theorem parse_fine (h : parseLineWords (w :: rest) = some s) :
    ReadFits w s := by
  have h0 := h
  unfold parseLineWords at h
  dsimp only at h
  iterate 4 word h
  clear h
  exact parse_b h0 (by none)

end Gabbro.Core.Lang.M0a
