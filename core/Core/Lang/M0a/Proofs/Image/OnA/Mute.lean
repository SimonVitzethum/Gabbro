module

public import Core.Lang.M0a.Proofs.Image.OnA.Voice

/-
  The instructions between two lines, on machine A: a run that computes an expression or goes to another block and shows
  nothing.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}

/-- Cells, questions, answers and the domain of the program are as before. -/
structure Alike (u v : CSys) : Prop where
  cells : v.ref.cells = u.ref.cells
  received : v.ref.received = u.ref.received
  askedBy : v.ref.askedBy = u.ref.askedBy
  dom : v.ref.dom 0 = u.ref.dom 0 ∧ v.ref.startDom 0 = u.ref.startDom 0

theorem Alike.refl (u : CSys) : Alike u u := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Alike.trans {u v w : CSys} (h : Alike u v) (h' : Alike v w) : Alike u w :=
  ⟨h'.cells.trans h.cells, h'.received.trans h.received, h'.askedBy.trans h.askedBy,
    h'.dom.1.trans h.dom.1, h'.dom.2.trans h.dom.2⟩

/-- From `u` a run that shows nothing comes to a state with `P`. -/
def Mute (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (P : CSys → Prop) : Prop :=
  ∃ es w, ReachesBy (CStep code decl hw) u es w ∧ Voice es [] ∧ Alike u w ∧ P w

theorem Mute.here {P : CSys → Prop} (h : P u) : Mute code decl hw u P := ⟨[], u, .refl u, .nil, .refl u, h⟩

theorem Mute.trans {P Q : CSys → Prop} (h : Mute code decl hw u P) (h' : ∀ w, P w → Mute code decl hw w Q) :
    Mute code decl hw u Q := by
  obtain ⟨es, w, h1, h2, h3, h4⟩ := h
  obtain ⟨es', w', h5, h6, h7, h8⟩ := h' w h4
  exact ⟨es ++ es', w', reaches_trans h1 h5, h2.append h6, h3.trans h7, h8⟩

theorem Mute.mono {P Q : CSys → Prop} (h : Mute code decl hw u P) (h' : ∀ w, P w → Q w) : Mute code decl hw u Q :=
  let ⟨es, w, h1, h2, h3, h4⟩ := h
  ⟨es, w, h1, h2, h3, h' w h4⟩

/-- The program executes an instruction whose meaning allows it. -/
theorem act_run {i : Instr} {r : Nat → Option Step} {l : Ctl} (hc : Calm decl hw)
    (hu : World decl hw.pageWords u.ref) (he : u.ref.ended 0 = false) (hi : code.instr (u.ctl 0).pc = some i)
    (h : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i (r d) l)
    (hnw : ∀ d, ¬ Waits (r d) := by exact fun _ => id) :
    ∃ d b cell w rd v, ReachesBy (CStep code decl hw) u [some (.act 0 (r d) b d cell w rd)] v ∧
      Acts code hw u i (shown u.ref (u.ctl 0) (r d) i) v ∧ v.ref = Step.apply (applyOpt u.ref (r d)) (.tick 0 d rd) ∧
      v.ctl 0 = l := by
  have h0 : u.ref.started 0 = true := by
    rw [hu.started]
    rfl
  have hs := CStep.act (decl := decl) (fun hf => by
    have := hf 0 h0 hc.main
    rw [he] at this
    cases this) hc.main h0 he hi (h _ _)
  have hl : upd u.ctl 0 l 0 = l := upd_self ..
  exact ⟨_, _, _, _, _, _, .cons _ hs (.refl _), ⟨_, (u.ref.clockTicks hw.isolated 0), _, i.readsArrival,
    exec_eq (h _ _) (by show upd u.ctl 0 l 0 = l; exact hl), rfl, rfl, hnw _⟩, rfl, hl⟩

/-- An instruction that shows nothing. -/
theorem mute_act {i : Instr} {P : CSys → Prop} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref)
    (he : u.ref.ended 0 = false) (hi : code.instr (u.ctl 0).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i none l)
    (h' : ∀ tr w, Acts code hw u i tr w → P w) : Mute code decl hw u P := by
  obtain ⟨l, h⟩ := h
  obtain ⟨d, b, cell, w, rd, v, h1, h2, h3, _⟩ := act_run (r := fun _ => none) hc hu he hi h
  exact ⟨_, v, h1, voice_act .nil, ⟨by rw [h3]; rfl, by rw [h3]; rfl, by rw [h3]; rfl, by rw [h3]; exact ⟨rfl, rfl⟩⟩,
    h' _ v h2⟩

/-- An instruction that writes the low bits of `x` into number register `r` and does nothing else. -/
theorem mute_set {i : Instr} {r : Reg} {x : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref)
    (he : u.ref.ended 0 = false) (hi : code.instr (u.ctl 0).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i none l)
    (hx : ∀ d tl z m, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i z m →
      z = none ∧ ∃ lb, m = (((u.ctl 0).atJoin code).set r x lb).next) :
    Mute code decl hw u fun w => Near decl hw (· = r) u w ∧ (w.ctl 0).pc = (u.ctl 0).pc + 1 ∧
      (w.ctl 0).reg r = x % wordBound := by
  refine mute_act hc hu he hi h fun tr w ha => ?_
  obtain ⟨d, tl, z, rd, h1, h2, h3, _⟩ := ha
  obtain ⟨rfl, lb, h4⟩ := hx d tl z _ h1
  exact near_set hu (Kept.refl _) (.refl _) rfl h2 h4

theorem mute_expr (hc : Calm decl hw) (hn : Names ρ t W) (e : KExpr) : ∀ {dst tmp : Reg} {a : Nat} {u : CSys},
    AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) → t ≤ tmp → Carries decl hw ρ W R u →
    (u.ctl 0).pc = a → Mute code decl hw u fun w => Near decl hw (fun q => q = dst ∨ tmp ≤ q) u w ∧
      (w.ctl 0).pc = a + e.size ∧ (w.ctl 0).reg dst = e.val R := by
  have arith : ∀ {o : ArithOp} {r a b : Reg} {u : CSys}, Carries decl hw ρ W R u →
      code.instr (u.ctl 0).pc = some (.arith o r a b) → Mute code decl hw u fun w => Near decl hw (· = r) u w ∧
        (w.ctl 0).pc = (u.ctl 0).pc + 1 ∧ (w.ctl 0).reg r = o.eval ((u.ctl 0).reg a) ((u.ctl 0).reg b) % wordBound :=
    fun {o r a b u} hu hi => mute_set hc hu.world hu.ended hi ⟨_, fun _ _ => .arith o r a b⟩ fun d tl z m h => by
      cases h
      exact ⟨rfl, _, rfl⟩
  induction e with
  | lit n =>
    intro dst tmp a u hl _ _ hu hp
    refine (mute_set (i := .const dst n) hc hu.world hu.ended (by rw [hp]; exact hl.1)
      ⟨_, fun _ _ => .const dst n⟩ fun d tl z m h => by cases h; exact ⟨rfl, _, rfl⟩).mono fun w h => ?_
    exact ⟨h.1.weaken fun _ => .inl, by rw [h.2.1, hp]; rfl, h.2.2⟩
  | reg r =>
    intro dst tmp a u hl hr _ hu hp
    refine (arith hu (by rw [hp]; exact hl.1)).mono fun w h => ⟨h.1.weaken fun _ => .inl, by rw [h.2.1, hp]; rfl, ?_⟩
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
    have ht' := Nat.le_trans ht (Nat.le_add_right _ 2)
    refine (ihx h1 (fun r h => hr r (List.mem_append_left _ h)) ht' hu hp).trans fun w1 hw1 => ?_
    have hu1 := hu.near hn hw1.1 fun q hq => Nat.le_trans ht (hb q hq)
    refine (ihy h2 (fun r h => hr r (List.mem_append_right _ h)) ht' hu1 hw1.2.1).trans fun w2 hw2 => ?_
    have hu2 := hu1.near hn hw2.1 fun q hq => Nat.le_trans ht (hb' q hq)
    refine (arith hu2 (by rw [hw2.2.1, Nat.add_assoc]; exact h3.1)).mono fun w3 hw3 => ?_
    have h4 : (w2.ctl 0).reg tmp = x.val R := (hw2.1.reg _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
      fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans hw1.2.2
    refine ⟨((hw1.1.trans hw2.1 hb hb').trans hw3.1 (fun _ => .inr) fun _ => .inl), ?_, ?_⟩
    · rw [hw3.2.1, hw2.2.1]
      show _ = a + (x.size + y.size + 1)
      rw [Nat.add_assoc, Nat.add_assoc]
      rfl
    · rw [hw3.2.2, h4, hw2.2.2]
      rfl

theorem mute_jump {q : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref) (he : u.ref.ended 0 = false)
    (hi : code.instr (u.ctl 0).pc = some (.jump q)) :
    Mute code decl hw u fun w => Near decl hw (fun _ => False) u w ∧ (w.ctl 0).pc = q := by
  refine mute_act (i := .jump q) hc hu he hi ⟨_, fun _ _ => .jump q⟩ fun tr w ⟨d, tl, r, rd, h1, h2, h3⟩ => ?_
  generalize hl : w.ctl 0 = l at h1
  cases h1
  refine ⟨near_next hu (Kept.refl _) (.refl _) rfl h2 ?_ ?_ ?_, rfl⟩ <;> (rw [hl]; rfl)

/-- The beginning of an `if` or `while`: a branch into the block and a jump over it. -/
theorem mute_open {a q r : Nat} (hc : Calm decl hw) (hu : Carries decl hw ρ W R u) (hr : r ∈ W)
    (hp : (u.ctl 0).pc = a) (h1 : code.instr a = some (.branch (ρ r) (a + 2)))
    (h2 : code.instr (a + 1) = some (.jump q)) :
    Mute code decl hw u fun w => Near decl hw (fun _ => False) u w ∧
      (w.ctl 0).pc = if R.num r = 0 then q else a + 2 := by
  have hreg := hu.num r hr
  have hb : Mute code decl hw u fun w => Near decl hw (fun _ => False) u w ∧
      (w.ctl 0).pc = if R.num r = 0 then a + 1 else a + 2 := by
    refine mute_act (i := .branch (ρ r) (a + 2)) hc hu.world hu.ended (by rw [hp]; exact h1) ?_
      fun tr w ⟨d, tl, o, rd, h1, h2, h3⟩ => ?_
    · by_cases h : R.num r = 0
      · exact ⟨_, fun _ _ => .branchNext _ _ (hreg.trans h)⟩
      · exact ⟨_, fun _ _ => .branchTaken _ _ fun h' => h (hreg.symm.trans h')⟩
    · generalize hl : w.ctl 0 = l at h1
      cases h1 with
      | branchTaken _ _ hne =>
        refine ⟨near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
          (by rw [hl]; rfl), ?_⟩
        rw [if_neg fun h => hne (hreg.trans h)]
        rfl
      | branchNext _ _ hz =>
        refine ⟨near_next hu.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
          (by rw [hl]; rfl), ?_⟩
        rw [if_pos (hreg.symm.trans hz)]
        exact congrArg (· + 1) hp
  by_cases h : R.num r = 0
  · rw [if_pos h] at hb ⊢
    refine hb.trans fun w hw => ?_
    exact (mute_jump hc hw.1.world (hw.1.ended.trans hu.ended) (by rw [hw.2]; exact h2)).mono fun x hx =>
      ⟨hw.1.trans hx.1 (fun _ => id) fun _ => id, hx.2⟩
  · rw [if_neg h] at hb ⊢
    exact hb

end Gabbro.Core.Lang.M0a.OnS
