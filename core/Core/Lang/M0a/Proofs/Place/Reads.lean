module

public import Core.Lang.M0a.Proofs.Place.Closed

/-
  Every line of the code of a program is read completely, and goes on to an instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem length_lineFragment (text : String) (fs : List LineForm) (addr : Nat → Nat) (i : Nat) (f : LineForm) :
    (lineFragment text fs addr i f).length = sizeIn text f := by
  cases f with
  | assign r e => rw [lineFragment, List.length_map]; rfl
  | ifL r => simp only [lineFragment]; split <;> rfl
  | whileL r => simp only [lineFragment]; split <;> rfl
  | elseL => simp only [lineFragment]; split <;> rfl
  | endL => simp only [lineFragment]; split <;> rfl
  | _ => rfl

theorem split_at {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l = l.take i ++ x :: l.drop (i + 1) ∧ i = (l.take i).length := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  · rw [List.length_take]
    omega

/-- The pieces placed for the first `i` lines end where line `i` starts. -/
theorem length_gather (text : String) (fs : List LineForm) : ∀ i, i ≤ fs.length →
    (gather (placeAt text fs) 0 i).length = addrIn (fs.map (sizeIn text)) i
  | 0, _ => by rw [addrIn, List.take_zero, List.sum_nil, Nat.zero_sub]; rfl
  | i + 1, h => by
    have hf : fs[i]? = some fs[i] := List.getElem?_eq_getElem h
    obtain ⟨h1, h2⟩ := split_at hf
    rw [gather_add _ i 1, List.length_append, length_gather text fs i (Nat.le_of_succ_le h), Nat.zero_add, gather,
      gather, List.append_nil, placeAt_mid text h1 h2, length_lineFragment, addrIn_at text h1 h2]
    have h3 : fs = (fs.take i ++ [fs[i]]) ++ fs.drop (i + 1) := by
      rw [List.append_assoc]
      exact h1
    rw [addrIn_at text h3 (by rw [List.length_append, ← h2]; rfl), List.map_append, List.sum_append]
    rfl

/-- What is placed for line `i` stands at its address. -/
theorem placed_line {text : String} {i : Nat} {f : LineForm} (h : (lineForms text)[i]? = some f) {j : Nat}
    {x : Option Instr × Option Nat}
    (hx : (lineFragment text (lineForms text) (addrIn ((lineForms text).map (sizeIn text))) i f)[j]? = some x) :
    (placed text)[addrIn ((lineForms text).map (sizeIn text)) i + j]? = some x := by
  obtain ⟨h1, h2⟩ := split_at h
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [placed_eq, show (lineForms text).length = i + (1 + ((lineForms text).length - i - 1)) by omega, gather_add,
    gather_add, Nat.zero_add, List.getElem?_append_right (by rw [length_gather _ _ _ (Nat.le_of_lt hi)]; omega),
    length_gather _ _ _ (Nat.le_of_lt hi), Nat.add_sub_cancel_left, gather, gather, List.append_nil,
    placeAt_mid text h1 h2, List.getElem?_append_left hj]
  exact hx

theorem fragSuccsOk {text : String} {base : Nat} : ∀ {l : List (Option Instr × Option Nat)} {j : Nat},
    (∀ (i : Nat) (x : Option Instr × Option Nat), l[i]? = some x → ∀ ins : Instr, x.1 = some ins →
      ∀ q ∈ ins.succs (base + (j + i)),
      ((placed text)[q]?.bind Prod.fst).isSome = true) → fragSuccsOkFrom text base j l = true
  | [], _, _ => rfl
  | x :: l, j, h => by
    rw [fragSuccsOkFrom, Bool.and_eq_true]
    refine ⟨?_, fragSuccsOk fun i y hy ins hi q hq => ?_⟩
    · cases hx : x.1 with
      | none => rfl
      | some ins => exact List.all_eq_true.mpr fun q hq => h 0 x rfl ins hx q hq
    · refine h (i + 1) y (by rw [List.getElem?_cons_succ]; exact hy) ins hi q ?_
      rwa [show j + (i + 1) = j + 1 + i by omega]

section core

variable {h : List HLine} (hh : h ≠ []) (k : KCode)

include hh

theorem placed_whole {q : Nat} (h1 : h.length ≤ q) (h2 : q ≤ h.length + k.size) :
    ((placed (coreText h k.whole))[q]?.bind Prod.fst).isSome = true := by
  rw [placed_core hh, List.getElem?_append_right (by rw [List.length_map]; exact h1), List.length_map]
  have hl : q - h.length < ((k.whole.instrs (wordReg (coreText h k.whole)) (tempBase (coreText h k.whole)) h.length
      h.length).map placedOf).length := by
    rw [List.length_map, length_instrs_code, size_whole]
    omega
  rw [List.getElem?_eq_getElem hl, List.getElem_map]
  rfl

/-- What stands past the header is an instruction that goes on to an instruction. -/
theorem placed_step {q : Nat} (h1 : h.length ≤ q) {x : Option Instr × Option Nat}
    (hx : (placed (coreText h k.whole))[q]? = some x) :
    ∃ ins, x.1 = some ins ∧ ∀ p ∈ ins.succs q, ((placed (coreText h k.whole))[p]?.bind Prod.fst).isSome = true := by
  have hw := whole_within (wordReg (coreText h k.whole)) (tempBase (coreText h k.whole)) k h.length h.length
  rw [placed_core hh, List.getElem?_append_right (by rw [List.length_map]; exact h1), List.length_map,
    List.getElem?_map] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  refine ⟨y.1, rfl, fun p hp => ?_⟩
  have := hw.get _ _ hy
  rw [show h.length + (q - h.length) = q by omega] at this
  exact placed_whole hh k (this p hp).1 (this p hp).2

theorem headerLen_le {i : Nat} (hi : h.length ≤ i) (hl : i < (lineForms (coreText h k)).length) :
    h.length ≤ addrIn ((lineForms (coreText h k)).map (sizeIn (coreText h k))) i := by
  have hf : lineForms (coreText h k) = h.map (fun _ => LineForm.bad) ++ k.forms := lineForms_core hh k
  obtain ⟨h1, h2⟩ := split_at (List.getElem?_eq_getElem hl)
  rw [addrIn_at _ h1 h2]
  have ht : (lineForms (coreText h k)).take i = h.map (fun _ => LineForm.bad) ++ k.forms.take (i - h.length) := by
    rw [hf, List.take_append, List.length_map, List.take_of_length_le (by rw [List.length_map]; exact hi)]
  rw [ht, List.map_append, List.sum_append, sum_bad]
  omega

/-- Every line of the code is read completely. -/
theorem lineReads_core {i : Nat} (hi : h.length ≤ i) {f : LineForm}
    (hf : (lineForms (coreText h k.whole))[i]? = some f) :
    lineReads (coreText h k.whole) (lineForms (coreText h k.whole))
      ((lineForms (coreText h k.whole)).map (sizeIn (coreText h k.whole))) i f = true := by
  have hl := (List.getElem?_eq_some_iff.mp hf).1
  have ha := headerLen_le hh k.whole hi hl
  have hstep : ∀ j x, (lineFragment (coreText h k.whole) (lineForms (coreText h k.whole))
      (addrIn ((lineForms (coreText h k.whole)).map (sizeIn (coreText h k.whole)))) i f)[j]? = some x → _ :=
    fun j x hx => placed_step hh k (Nat.le_trans ha (Nat.le_add_right _ j)) (placed_line hf hx)
  have hs : fragSuccsOkFrom (coreText h k.whole)
      (addrIn ((lineForms (coreText h k.whole)).map (sizeIn (coreText h k.whole))) i) 0
      (lineFragment (coreText h k.whole) (lineForms (coreText h k.whole))
        (addrIn ((lineForms (coreText h k.whole)).map (sizeIn (coreText h k.whole)))) i f) = true := by
    refine fragSuccsOk fun j x hx ins hins q hq => ?_
    obtain ⟨ins', h1, h2⟩ := hstep j x hx
    rw [hins, Option.some.injEq] at h1
    subst h1
    rw [Nat.zero_add] at hq
    exact h2 q hq
  have hall : (lineFragment (coreText h k.whole) (lineForms (coreText h k.whole))
      (addrIn ((lineForms (coreText h k.whole)).map (sizeIn (coreText h k.whole)))) i f).all (·.1.isSome) = true := by
    refine List.all_eq_true.mpr fun x hx => ?_
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    obtain ⟨ins, h1, _⟩ := hstep j x hj
    rw [h1]
    rfl
  have hm : ∃ l : KLine, f = l.form := by
    rw [show lineForms (coreText h k.whole) = _ from lineForms_core hh k.whole,
      List.getElem?_append_right (by rw [List.length_map]; exact hi), List.getElem?_map] at hf
    obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨l, hl.symm⟩
  obtain ⟨l, rfl⟩ := hm
  have hb : ∀ a b : Bool, a = true → b = true → (a && b) = true := by rintro _ _ rfl rfl; rfl
  cases l with
  | set r e => exact hs
  | atom a => cases a with
    | more x _ => cases x <;> exact hs
    | _ => exact hs
  | ifL r => exact hb _ _ hall hs
  | elseL => exact hb _ _ hall hs
  | whileL r => exact hb _ _ hall hs
  | endL => exact hb _ _ hall hs

end core

theorem regName_ok (r : Nat) : (regName r != "none".toList && !(regName r).head?.any Char.isDigit) = true := by
  rw [Bool.and_eq_true, bne_iff_ne]
  refine ⟨?_, rfl⟩
  simp only [regName, String.reduceToList, ne_eq, List.cons.injEq, Char.reduceEq, false_and, not_false_eq_true]

theorem exprNames (e : KExpr) : ∀ w ∈ e.expr.names, ∃ r, w = regName r := by
  induction e with
  | lit n => intro w hw; cases hw
  | reg r => intro w hw; exact ⟨r, List.mem_singleton.mp hw⟩
  | bin o a b iha ihb =>
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact iha w hw
    · exact ihb w hw

/-- Every register a line of the code names is a name. -/
theorem namesRead_form (l : KLine) : namesRead l.form = true := by
  refine List.all_eq_true.mpr fun w hw => ?_
  suffices h : ∃ r, w = regName r by
    obtain ⟨r, rfl⟩ := h
    exact regName_ok r
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨o, ho, hw⟩ := List.mem_filterMap.mp hw
    have : ∃ r, o = .name (regName r) := by
      cases l with
      | set r e => exact ⟨r, List.mem_singleton.mp ho⟩
      | ifL r => exact ⟨r, List.mem_singleton.mp ho⟩
      | whileL r => exact ⟨r, List.mem_singleton.mp ho⟩
      | elseL => cases ho
      | endL => cases ho
      | atom a =>
        cases a with
        | more x _ =>
          cases x <;>
            simp only [KLine.form, lineOperands, Atom.stmt, Extra.stmt, stmtOperands, opReg, Option.map_none,
                Option.toList,
                List.append_nil,
              List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho <;>
            first
              | exact ho.elim
              | (rcases ho with ho | ho | ho | ho <;> exact ⟨_, ho⟩)
              | (rcases ho with ho | ho | ho <;> exact ⟨_, ho⟩)
              | (rcases ho with ho | ho <;> exact ⟨_, ho⟩)
              | exact ⟨_, ho⟩
        | _ =>
          simp only [KLine.form, lineOperands, Atom.stmt, stmtOperands, Option.map_none, Option.toList,
              List.append_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ho <;>
          first
            | exact ho.elim
            | (rcases ho with ho | ho | ho <;> exact ⟨_, ho⟩)
            | (rcases ho with ho | ho <;> exact ⟨_, ho⟩)
            | exact ⟨_, ho⟩
    obtain ⟨r, rfl⟩ := this
    exact ⟨r, (Option.some.inj hw).symm⟩
  · cases l with
    | set r e => exact exprNames e w hw
    | _ => cases hw

end Gabbro.Core.Lang.M0a
