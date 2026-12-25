module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Mute
public import Core.Lang.M0a.Proofs.Crew.Aside

/-
  Where one context of several is on machine A when it has come to a line: at the first instruction of the line, with
  the code of the blocks around it behind the end of its own. The steps between the lines keep it there and show
  nothing.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Context `c` stands on machine A at the line of `u`, and has an array where the image has it; the place of a lock
    has an address of its own on each machine. Its cells are those behind its handles, at most `M` words. -/
structure Here (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (M : Nat) (c : Ctx)
    (u : Mid) (a : CSys) : Prop where
  whole : Whole decl hw ρ W M u.regs a c .many
  base : ∀ r ∈ W, u.regs.arr r ≠ none → u.regs.key r = false → ((a.ctl c).cap (ρ r)).loc = u.base r
  lies : Lies code ρ t W (a.ctl c).pc u.now u.rest

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {u v : Mid} {a b : CSys}
  {c : Ctx} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {k : KCode} {M : Nat}

theorem Here.carries (h : Here code decl hw ρ t W M c u a) : Carries decl hw ρ W u.regs a c .many := h.whole.1

/-- Other lines with the same rooms. -/
theorem Here.move (h : Here code decl hw ρ t W M c u a) (h1 : Whole decl hw ρ W M v.regs b c .many)
    (h2 : (b.ctl c).cap = (a.ctl c).cap) (h3 : ∀ r, v.regs.arr r ≠ none → u.regs.arr r ≠ none)
    (h4 : ∀ r, v.regs.key r = false → u.regs.key r = false) (h5 : v.base = u.base)
    (h6 : Lies code ρ t W (b.ctl c).pc v.now v.rest) : Here code decl hw ρ t W M c v b where
  whole := h1
  base r hr hn hk := by rw [h2, h5]; exact h.base r hr (h3 r hn) (h4 r hk)
  lies := h6

theorem Here.near {Q : Reg → Prop} (hn : Names ρ t W) (h : Here code decl hw ρ t W M c ⟨R, B, L, k, K, false⟩ a)
    (h1 : Near decl hw Q a b c .many) (h2 : ∀ q, Q q → t ≤ q) {m : KCode} {K' : List KCode}
    (h3 : Lies code ρ t W (b.ctl c).pc m K') : Here code decl hw ρ t W M c ⟨R, B, L, m, K', false⟩ b :=
  h.move (h.whole.near hn h1 h2) h1.cap (fun _ => id) (fun _ => id) rfl h3

/-- A context another one leaves alone stays where it is. -/
theorem Here.aside (hn : Names ρ t W) (h : Here code decl hw ρ t W M c u a) (h1 : Aside a.ref b.ref c)
    (h2 : World decl hw.pageWords b.ref .many) (h3 : b.ctl c = a.ctl c) : Here code decl hw ρ t W M c u b := by
  have h4 := h1.near h2 h3
  exact h.move (h.whole.still hn h4.1) h4.1.cap (fun _ => id) (fun _ => id) rfl
    (by rw [h4.2]; exact h.lies)

/-- The steps between the lines, and those that write a number. -/
theorem mute_line (ho : decl.outside c = false) (hn : Names ρ t W) (hs : u.Step none v)
    (h : Here code decl hw ρ t W M c u a) (ha : ∀ s k, u.now ≠ .atom s k) :
    Mute code decl hw c a (Here code decl hw ρ t W M c v) := by
  have opens : ∀ {r q : Nat} {R B L m K}, Here code decl hw ρ t W M c ⟨R, B, L, m, K, false⟩ a →
      code.instr (a.ctl c).pc = some (.branch (ρ r) ((a.ctl c).pc + 2)) →
      code.instr ((a.ctl c).pc + 1) = some (.jump q) → r ∈ W → ∀ {m' K'},
      Lies code ρ t W (if R.num r = 0 then q else (a.ctl c).pc + 2) m' K' →
      Mute code decl hw c a (Here code decl hw ρ t W M c ⟨R, B, L, m', K', false⟩) :=
    fun h h1 h2 h3 _ _ h4 => (mute_open ho h.carries h3 rfl h1 h2).mono fun w hw =>
      h.near hn hw.1 (fun _ => False.elim) (by rw [hw.2]; exact h4)
  cases hs with
  | pop =>
    obtain ⟨_, _, q, h1, h2⟩ := h.lies
    exact (mute_hops h1 (h.carries.awake ho) rfl).mono fun w hw =>
      h.near hn hw.1 (fun _ => False.elim) (by rw [hw.2]; exact h2)
  | @set R B L r y k K =>
    obtain ⟨h1, h2, h3, h4⟩ := h.lies.set
    exact (mute_expr ho hn y h1 h3 (Nat.le_refl t) h.carries rfl).mono fun w hw =>
      h.move ⟨h.carries.set (x := y.val R) hn hw.1 h2 (fun _ => id)
        (by rw [hw.2.2, Nat.mod_eq_of_lt (val_lt h.carries.word y)]), h.whole.2.same hw.1.firm.mine (fun _ _ => id)
        fun a _ _ => congrFun hw.1.cap (ρ a)⟩ hw.1.cap (fun _ => id) (fun _ => id) rfl
        (by rw [hw.2.1]; exact h4)
  | skip hz =>
    obtain ⟨h1, h2, h3, h4, _⟩ := h.lies.cond
    exact opens h h1 h2 h3 (by rw [if_pos hz]; exact h4)
  | enter hz =>
    obtain ⟨h1, h2, h3, _, h4⟩ := h.lies.cond
    exact opens h h1 h2 h3 (by rw [if_neg hz]; exact h4)
  | other hz =>
    obtain ⟨h1, h2, h3, _, h4⟩ := h.lies.alt
    exact opens h h1 h2 h3 (by rw [if_pos hz]; exact h4)
  | one hz =>
    obtain ⟨h1, h2, h3, h4, _⟩ := h.lies.alt
    exact opens h h1 h2 h3 (by rw [if_neg hz]; exact h4)
  | leave hz =>
    obtain ⟨h1, h2, h3, h4, _⟩ := h.lies.loop
    exact opens h h1 h2 h3 (by rw [if_pos hz]; exact h4)
  | again hz =>
    obtain ⟨h1, h2, h3, _, h4⟩ := h.lies.loop
    exact opens h h1 h2 h3 (by rw [if_neg hz]; exact h4)
  | _ => exact absurd rfl (ha _ _)

end Gabbro.Core.Lang.M0a.OnS.ByA
