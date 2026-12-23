module

public import Core.Lang.M0a.Proofs.Image.OnA.Back

/-
  Machine A between two lines, for every run and not only for one: from here on the program only computes until it comes
  to a state with `P` (`Soon`). An expression, the beginning of a block and the jumps behind one are such stretches.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref

/-- Nothing changes that the program relies on. -/
abbrev Calmly (decl : Decl) (hw : Hw) (u v : CSys) : Prop := Near decl hw (fun _ => False) u v

/-- The next instruction computes, and whatever the outside does before it, it leads to a state with `S`. -/
structure Turns (code : Code) (decl : Decl) (hw : Hw) (S : CSys → Prop) (u : CSys) : Prop where
  world : World decl hw.pageWords u.ref
  ended : u.ref.ended 0 = false
  next : ∃ i, code.instr (u.ctl 0).pc = some i ∧ Silent i
  leads : ∀ i u' tr w, code.instr (u.ctl 0).pc = some i → Calmly decl hw u u' → (u'.ctl 0).pc = (u.ctl 0).pc →
    Acts code hw u' i tr w → S w

/-- The program computes until it comes to a state with `P`. -/
inductive Soon (code : Code) (decl : Decl) (hw : Hw) (P : CSys → Prop) : CSys → Prop where
  | here {u : CSys} : P u → Soon code decl hw P u
  | act {u : CSys} : World decl hw.pageWords u.ref → u.ref.ended 0 = false →
      (∃ i, code.instr (u.ctl 0).pc = some i ∧ Silent i) →
      (∀ i u' tr w, code.instr (u.ctl 0).pc = some i → Calmly decl hw u u' → (u'.ctl 0).pc = (u.ctl 0).pc →
        Acts code hw u' i tr w → Soon code decl hw P w) → Soon code decl hw P u

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {P Q : CSys → Prop}

theorem Turns.soon (h : Turns code decl hw (Soon code decl hw P) u) : Soon code decl hw P u :=
  .act h.world h.ended h.next h.leads

theorem Soon.trans (h : Soon code decl hw P u) (h' : ∀ w, P w → Soon code decl hw Q w) : Soon code decl hw Q u := by
  induction h with
  | here h => exact h' _ h
  | act h1 h2 h3 _ ih => exact .act h1 h2 h3 ih

theorem Soon.mono (h : Soon code decl hw P u) (h' : ∀ w, P w → Q w) : Soon code decl hw Q u :=
  h.trans fun w hw => .here (h' w hw)

/-- Where it is not there yet, the next instruction is on the way. -/
theorem Soon.turns (h : Soon code decl hw P u) (hn : ¬ P u) : Turns code decl hw (Soon code decl hw P) u := by
  cases h with
  | here h => exact absurd h hn
  | act h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩

/-- An instruction that writes the low bits of `x` into number register `r` and does nothing else. -/
theorem soon_set {i : Instr} {r : Reg} {x : Nat} (hq : Silent i) (hu : World decl hw.pageWords u.ref)
    (he : u.ref.ended 0 = false) (hi : code.instr (u.ctl 0).pc = some i)
    (hx : ∀ u', Calmly decl hw u u' → ∀ d tl z m, Exec hw u'.ref 0 ((u'.ctl 0).atJoin code) d tl i z m →
      z = none ∧ ∃ lb, m = (((u'.ctl 0).atJoin code).set r x lb).next) :
    Soon code decl hw (fun w => Near decl hw (· = r) u w ∧ (w.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      (w.ctl 0).reg r = x % wordBound) u := by
  refine .act hu he ⟨i, hi, hq⟩ fun j u' tr w hj hn hp ha => .here ?_
  cases hi.symm.trans hj
  obtain ⟨d, tl, z, rd, h1, h2, _⟩ := ha
  obtain ⟨rfl, lb, h4⟩ := hx u' hn d tl z _ h1
  obtain ⟨h5, h6, h7⟩ := near_set hn.world (Kept.refl _) (.refl _) rfl h2 h4
  exact ⟨hn.trans h5 (fun _ => False.elim) fun _ => id, h6.trans (by rw [hp]), h7⟩

theorem soon_const {r : Reg} {n : Nat} (hu : World decl hw.pageWords u.ref) (he : u.ref.ended 0 = false)
    (hi : code.instr (u.ctl 0).pc = some (.const r n)) :
    Soon code decl hw (fun w => Near decl hw (· = r) u w ∧ (w.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      (w.ctl 0).reg r = n % wordBound) u :=
  soon_set (i := .const r n) trivial hu he hi fun u' _ d tl z m h => by
    cases h
    exact ⟨rfl, _, rfl⟩

theorem soon_arith {o : ArithOp} {r a b : Reg} (hu : World decl hw.pageWords u.ref) (he : u.ref.ended 0 = false)
    (hi : code.instr (u.ctl 0).pc = some (.arith o r a b)) :
    Soon code decl hw (fun w => Near decl hw (· = r) u w ∧ (w.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      (w.ctl 0).reg r = o.eval ((u.ctl 0).reg a) ((u.ctl 0).reg b) % wordBound) u :=
  soon_set (i := .arith o r a b) trivial hu he hi fun u' hn d tl z m h => by
    cases h
    refine ⟨rfl, joinLabel (joinLabel ((u'.ctl 0).lab a) ((u'.ctl 0).lab b)) ((u'.ctl 0).atJoin code).ctlLab, ?_⟩
    rw [← hn.reg a id, ← hn.reg b id]
    rfl

/-- The instructions of an expression leave its value in `dst`. -/
theorem soon_expr (hn : Names ρ t W) (e : KExpr) : ∀ {dst tmp : Reg} {a : Nat} {u : CSys},
    AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) → t ≤ tmp → Carries decl hw ρ W R u →
    (u.ctl 0).pc = a → Soon code decl hw (fun w => Near decl hw (fun q => q = dst ∨ tmp ≤ q) u w ∧
      (w.ctl 0).pc = a + e.size ∧ (w.ctl 0).reg dst = e.val R) u := by
  induction e with
  | lit n =>
    intro dst tmp a u hl _ _ hu hp
    refine (soon_const hu.world hu.ended (by rw [hp]; exact hl.1)).mono fun w h => ?_
    exact ⟨h.1.weaken fun _ => .inl, by rw [h.2.1, hp]; rfl, h.2.2⟩
  | reg r =>
    intro dst tmp a u hl hr _ hu hp
    refine (soon_arith hu.world hu.ended (by rw [hp]; exact hl.1)).mono fun w h => ?_
    refine ⟨h.1.weaken fun _ => .inl, by rw [h.2.1, hp]; rfl, ?_⟩
    rw [h.2.2, hu.num r (hr r (List.mem_singleton.mpr rfl))]
    show Nat.lor _ _ % _ = _
    rw [lor_self, Nat.mod_eq_of_lt (hu.word r)]
    rfl
  | bin o x y ihx ihy =>
    intro dst tmp a u hl hr ht hu hp
    obtain ⟨hl, h3⟩ := AllAt.append.mp hl
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [length_instrs] at h2
    rw [List.length_append, length_instrs, length_instrs] at h3
    have hb : ∀ q, q = tmp ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim (fun h => Nat.le_of_eq h.symm) fun h =>
      Nat.le_trans (Nat.le_add_right _ 2) h
    have hb' : ∀ q, q = tmp + 1 ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim
      (fun h => h ▸ Nat.le_add_right _ 1) fun h => Nat.le_trans (Nat.le_add_right _ 2) h
    refine (ihx h1 (fun r h => hr r (List.mem_append_left _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu
      hp).trans fun w1 hw1 => ?_
    have hu1 := hu.near hn hw1.1 fun q hq => Nat.le_trans ht (hb q hq)
    refine (ihy h2 (fun r h => hr r (List.mem_append_right _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu1
      hw1.2.1).trans fun w2 hw2 => ?_
    have hu2 := hu1.near hn hw2.1 fun q hq => Nat.le_trans ht (hb' q hq)
    refine (soon_arith hu2.world hu2.ended (by rw [hw2.2.1, Nat.add_assoc]; exact h3.1)).mono fun w3 hw3 => ?_
    have h4 : (w2.ctl 0).reg tmp = x.val R := (hw2.1.reg _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
      fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans hw1.2.2
    refine ⟨((hw1.1.trans hw2.1 hb hb').trans hw3.1 (fun _ => .inr) fun _ => .inl), ?_, ?_⟩
    · rw [hw3.2.1, hw2.2.1]
      show _ = a + (x.size + y.size + 1)
      omega
    · rw [hw3.2.2, h4, hw2.2.2]
      rfl

/-- A jump, seen from before it. -/
theorem turns_jump {q : Nat} (hu : World decl hw.pageWords u.ref) (he : u.ref.ended 0 = false)
    (hi : code.instr (u.ctl 0).pc = some (.jump q)) :
    Turns code decl hw (fun w => Calmly decl hw u w ∧ (w.ctl 0).pc = q) u := by
  refine ⟨hu, he, ⟨.jump q, hi, trivial⟩, fun j u' tr w hj hn hp ⟨d, tl, r, rd, h1, h2, h3⟩ => ?_⟩
  cases hi.symm.trans hj
  generalize hl : w.ctl 0 = l at h1
  cases h1
  refine ⟨hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h2 ?_ ?_ ?_) (fun _ => id) fun _ => id, rfl⟩ <;>
    (rw [hl]; rfl)

/-- Jumps, one behind the other. -/
theorem soon_hops {p q : Nat} (h : Hops code p q) : ∀ {u : CSys}, World decl hw.pageWords u.ref →
    u.ref.ended 0 = false → (u.ctl 0).pc = p →
    Soon code decl hw (fun w => Calmly decl hw u w ∧ (w.ctl 0).pc = q) u := by
  induction h with
  | here => exact fun hu _ hp => .here ⟨.refl hu _, hp⟩
  | jump hj _ ih =>
    intro u hu he hp
    obtain ⟨h1, h2, h3, h4⟩ := turns_jump hu he (by rw [hp]; exact hj)
    refine .act h1 h2 h3 fun i u' tr w hi hn hp' ha => ?_
    obtain ⟨h5, h6⟩ := h4 i u' tr w hi hn hp' ha
    exact (ih h5.world (h5.ended.trans he) h6).mono fun y hy =>
      ⟨h5.trans hy.1 (fun _ => id) fun _ => id, hy.2⟩

/-- The beginning of an `if` or `while`: a branch into the block and a jump over it. -/
theorem turns_open {a q r : Nat} (hu : Carries decl hw ρ W R u) (hr : r ∈ W) (hp : (u.ctl 0).pc = a)
    (h1 : code.instr a = some (.branch (ρ r) (a + 2))) (h2 : code.instr (a + 1) = some (.jump q)) :
    Turns code decl hw (Soon code decl hw fun w => Calmly decl hw u w ∧
      (w.ctl 0).pc = if R.num r = 0 then q else a + 2) u := by
  refine ⟨hu.world, hu.ended, ⟨.branch (ρ r) (a + 2), by rw [hp]; exact h1, trivial⟩, fun j u' tr w hj hn hp' ha => ?_⟩
  rw [hp] at hj
  cases h1.symm.trans hj
  obtain ⟨d, tl, o, rd, g1, g2, _⟩ := ha
  have hreg : (u'.ctl 0).reg (ρ r) = R.num r := (hn.reg _ id).trans (hu.num r hr)
  generalize hl : w.ctl 0 = l at g1
  cases g1 with
  | branchTaken _ _ hne =>
    refine .here ⟨hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl g2 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)) (fun _ => id) fun _ => id, ?_⟩
    rw [if_neg fun h => hne (hreg.trans h), hl]
    rfl
  | branchNext _ _ hz =>
    have h3 : Calmly decl hw u w := hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl g2 (by rw [hl]; rfl)
      (by rw [hl]; rfl) (by rw [hl]; rfl)) (fun _ => id) fun _ => id
    have h4 : (w.ctl 0).pc = a + 1 := by
      rw [hl]
      exact congrArg (· + 1) (hp'.trans hp)
    rw [if_pos (hreg.symm.trans hz)]
    exact (Turns.mk h3.world (h3.ended.trans hu.ended) ⟨.jump q, by rw [h4]; exact h2, trivial⟩
      fun i u' tr w' hi hn hp ha => .here ((fun h => ⟨h3.trans h.1 (fun _ => id) fun _ => id, h.2⟩)
        ((turns_jump h3.world (h3.ended.trans hu.ended) (by rw [h4]; exact h2)).leads i u' tr w' hi hn hp ha))).soon

end Gabbro.Core.Lang.M0a.OnS.Forward
