module

public import Core.Lang.M0a.Proofs.Place.Closed
public import Core.Lang.M0a.Proofs.Run.Carries

/-
  The instructions of an expression compute its value and show nothing.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The code has the instruction at the address. -/
def Has (code : Code) (a : Nat) (i : Instr) : Prop := code.instr a = some i

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {me : Ctx} {mo : Crowd}

/-- An instruction that writes the low bits of `x` into number register `r` and does nothing else. -/
theorem thru_set {M : CSys → Prop} {i : Instr} {r : Reg} {x : Nat}
    (hM : ∀ v, Near decl hw (fun _ => False) u v me mo → Idle code v me → M v) (hq : Silent i) (hc : Calm decl hw)
        (hu : World decl hw.pageWords u.ref mo)
    (he : u.ref.ended me = false) (hi : code.instr (u.ctl me).pc = some i)
    (h : ∃ l, ∀ d tl, Exec hw u.ref me ((u.ctl me).atJoin code) d tl i none l) (hs : ∀ s l, shown s l none i me = [])
    (hx : ∀ u', Near decl hw (fun _ => False) u u' me mo → ∀ d tl z m, Exec hw u'.ref me
        ((u'.ctl me).atJoin code) d tl i z m →
      z = none ∧ ∃ lb, m = (((u'.ctl me).atJoin code).set r x lb).next) :
    Thru (me := me) (mo := mo) code decl hw M u fun w => Near decl hw (· = r) u w me mo ∧ (w.ctl me).pc =
        (u.ctl me).pc + 1 ∧
      (w.ctl me).reg r = x % wordBound := by
  refine thru_act hM hq hc hu he hi h fun u' tr w hn hp ha => ?_
  obtain ⟨d, tl, z, rd, h1, h2, h3, _⟩ := ha
  obtain ⟨rfl, lb, h4⟩ := hx u' hn d tl z _ h1
  obtain ⟨h5, h6, h7⟩ := near_set hn.world (Kept.refl _) (.refl _) rfl h2 h4
  exact ⟨h3.trans (hs _ _), hn.trans h5 (fun _ => False.elim) fun _ => id, h6.trans (by rw [hp]), h7⟩

theorem val_lt (h : ∀ r, R.num r < wordBound) : ∀ e : KExpr, e.val R < wordBound
  | .lit _ | .bin .. => Nat.mod_lt _ word_pos
  | .reg r => h r

theorem lor_self (n : Nat) : Nat.lor n n = n := Nat.or_self n

theorem thru_const {M : CSys → Prop} {r : Reg} {n : Nat}
    (hM : ∀ v, Near decl hw (fun _ => False) u v me mo → Idle code v me → M v) (hc : Calm decl hw)
        (hu : World decl hw.pageWords u.ref mo)
    (he : u.ref.ended me = false) (hi : code.instr (u.ctl me).pc = some (.const r n)) :
    Thru (me := me) (mo := mo) code decl hw M u fun w => Near decl hw (· = r) u w me mo ∧ (w.ctl me).pc =
        (u.ctl me).pc + 1 ∧
      (w.ctl me).reg r = n % wordBound :=
  thru_set (i := .const r n) hM trivial hc hu he hi ⟨_, fun _ _ => .const r n⟩ (fun _ _ => rfl) fun u' _ d tl z m h =>
    by
    cases h
    exact ⟨rfl, _, rfl⟩

theorem thru_arith {M : CSys → Prop} {o : ArithOp} {r a b : Reg}
    (hM : ∀ v, Near decl hw (fun _ => False) u v me mo → Idle code v me → M v) (hc : Calm decl hw)
        (hu : World decl hw.pageWords u.ref mo)
    (he : u.ref.ended me = false) (hi : code.instr (u.ctl me).pc = some (.arith o r a b)) :
    Thru (me := me) (mo := mo) code decl hw M u fun w => Near decl hw (· = r) u w me mo ∧ (w.ctl me).pc =
        (u.ctl me).pc + 1 ∧
      (w.ctl me).reg r = o.eval ((u.ctl me).reg a) ((u.ctl me).reg b) % wordBound :=
  thru_set (i := .arith o r a b) hM trivial hc hu he hi ⟨_, fun _ _ => .arith o r a b⟩ (fun _ _ => rfl)
    fun u' hn d tl z m h => by
    cases h
    refine ⟨rfl, joinLabel (joinLabel ((u'.ctl me).lab a) ((u'.ctl me).lab b)) ((u'.ctl me).atJoin code).ctlLab, ?_⟩
    rw [← hn.reg a id, ← hn.reg b id]
    rfl

theorem expr_thru {M : CSys → Prop} (hc : Calm decl hw) (hn : Names ρ t W) (e : KExpr) :
    ∀ {dst tmp : Reg} {a : Nat} {u : CSys}, (∀ v, Near decl hw (t ≤ ·) u v me mo → Idle code v me → M v) →
    AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) → t ≤ tmp → Carries decl hw ρ W R u me mo →
    (u.ctl me).pc = a → Thru (me := me) (mo := mo) code decl hw M u fun w => Near decl hw
        (fun q => q = dst ∨ tmp ≤ q) u w me mo ∧
      (w.ctl me).pc = a + e.size ∧ (w.ctl me).reg dst = e.val R := by
  induction e with
  | lit n =>
    intro dst tmp a u hM hl _ _ hu hp
    refine (thru_const (fun v h => hM v (h.weaken fun _ => False.elim))
      hc hu.world hu.ended (by rw [hp]; exact hl.1)).mono fun w h => ?_
    exact ⟨(Near.refl hu.world _).trans h.1 (fun _ => False.elim) fun _ => .inl, by rw [h.2.1, hp]; rfl, h.2.2⟩
  | reg r =>
    intro dst tmp a u hM hl hr _ hu hp
    refine (thru_arith (fun v h => hM v (h.weaken fun _ => False.elim))
      hc hu.world hu.ended (by rw [hp]; exact hl.1)).mono fun w h => ?_
    refine ⟨(Near.refl hu.world _).trans h.1 (fun _ => False.elim) fun _ => .inl, by rw [h.2.1, hp]; rfl, ?_⟩
    rw [h.2.2, hu.num r (hr r (List.mem_singleton.mpr rfl))]
    show Nat.lor _ _ % _ = _
    rw [lor_self, Nat.mod_eq_of_lt (hu.word r)]
    rfl
  | bin o x y ihx ihy =>
    intro dst tmp a u hM hl hr ht hu hp
    obtain ⟨hl, h3⟩ := AllAt.append.mp hl
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [length_instrs] at h2
    rw [List.length_append, length_instrs, length_instrs] at h3
    have hb : ∀ q, q = tmp ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim (fun h => Nat.le_of_eq h.symm) fun h =>
      Nat.le_trans (Nat.le_add_right _ 2) h
    have hb' : ∀ q, q = tmp + 1 ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim
      (fun h => h ▸ Nat.le_add_right _ 1) fun h => Nat.le_trans (Nat.le_add_right _ 2) h
    refine (ihx hM h1 (fun r h => hr r (List.mem_append_left _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu hp).trans
      fun w1 hw1 => ?_
    have hu1 := hu.near hn hw1.1 fun q hq => Nat.le_trans ht (hb q hq)
    refine (ihy (fun v h => hM v (hw1.1.trans h (fun q hq => Nat.le_trans ht (hb q hq)) fun _ => id))
      h2 (fun r h => hr r (List.mem_append_right _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu1
      hw1.2.1).trans fun w2 hw2 => ?_
    have hu2 := hu1.near hn hw2.1 fun q hq => Nat.le_trans ht (hb' q hq)
    refine (thru_arith (fun v h => hM v ((hw1.1.trans hw2.1 (fun q hq => Nat.le_trans ht (hb q hq))
      fun q hq => Nat.le_trans ht (hb' q hq)).trans h (fun _ => id) fun _ => False.elim))
        hc hu2.world hu2.ended (by rw [hw2.2.1, Nat.add_assoc]; exact h3.1)).mono fun w3 hw3 => ?_
    have h4 : (w2.ctl me).reg tmp = x.val R := (hw2.1.reg _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
      fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans hw1.2.2
    refine ⟨((hw1.1.trans hw2.1 hb hb').trans hw3.1 (fun _ => .inr) fun _ => .inl), ?_, ?_⟩
    · rw [hw3.2.1, hw2.2.1]
      show _ = a + (x.size + y.size + 1)
      omega
    · rw [hw3.2.2, h4, hw2.2.2]
      rfl

end Gabbro.Core.Lang.M0a
