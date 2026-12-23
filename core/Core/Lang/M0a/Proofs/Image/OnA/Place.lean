module

public import Core.Lang.M0a.Proofs.Image.OnA.Mute

/-
  Where the program is on machine A when it has come to a line: at the first instruction of the line, with the code of
  the blocks around it behind the end of its own, and with a cell of A for every room.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Jumps lead from address `a` to address `b`. -/
inductive Hops (code : Code) : Nat → Nat → Prop where
  | here (a : Nat) : Hops code a a
  | jump {a b c : Nat} : code.instr a = some (.jump b) → Hops code b c → Hops code a c

/-- The code behind a block that ends at the address goes on with the blocks. -/
def Rests (code : Code) (ρ : Nat → Reg) (t : Reg) (W : List Nat) : Nat → List KCode → Prop
  | _, [] => True
  | e, k :: K => ∃ a, Hops code e a ∧ (∃ j, AllAt (Holding code) a (k.instrs ρ t j a)) ∧ (∀ r ∈ k.regs, r ∈ W) ∧
      Rests code ρ t W (a + k.size) K

/-- The code of the lines `k` is at address `a`, and the blocks `K` behind it. -/
def Lies (code : Code) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (a : Nat) (k : KCode) (K : List KCode) : Prop :=
  (∃ j, AllAt (Holding code) a (k.instrs ρ t j a)) ∧ (∀ r ∈ k.regs, r ∈ W) ∧ Rests code ρ t W (a + k.size) K

/-- The program stands on machine A before the line, with only questions in `A` answered. -/
structure On (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (D : Domain) (u : Mid)
    (A : List Nat) (a : CSys) : Prop where
  carries : Carries decl hw ρ W u.regs a
  heard : ∀ m ∈ a.ref.received, m.2.qid ∈ A
  rooms : ∀ b x, a.ref.cells b = some x → x.state ≠ .freed → x.size ≠ 0 ∧ (b, x.size) ∈ u.rooms
  base : ∀ r ∈ W, u.regs.arr r ≠ none → ((a.ctl 0).cap (ρ r)).loc = u.base r
  dom : a.ref.dom 0 = D ∧ a.ref.startDom 0 = D
  lies : Lies code ρ t W (a.ctl 0).pc u.now u.rest

/-- The same, or it has ended. -/
structure Stands (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (D : Domain) (u : Mid)
    (A : List Nat) (a : CSys) : Prop where
  world : World decl hw.pageWords a.ref
  dom : a.ref.dom 0 = D ∧ a.ref.startDom 0 = D
  over : u.over = true → a.ref.ended 0 = true
  on : u.over = false → On code decl hw ρ t W D u A a

/-- From `a` a run of A that shows the deeds comes to where `v` stands. -/
def Comes (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (D : Domain) (a : CSys)
    (l : List (Option Deed)) (v : Mid) (A : List Nat) : Prop :=
  ∃ es b, ReachesBy (CStep code decl hw) a es b ∧ Voice es l ∧ Stands code decl hw ρ t W D v A b

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {D : Domain} {u v : Mid}
  {A : List Nat} {a b : CSys} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {k x e : KCode}
  {r p : Nat}

theorem On.stands (h : On code decl hw ρ t W D u A a) (hu : u.over = false) : Stands code decl hw ρ t W D u A a :=
  ⟨h.carries.world, h.dom, fun h => absurd (hu.symm.trans h) nofun, fun _ => h⟩

theorem Mute.comes {P : CSys → Prop} (h : Mute code decl hw a P) (hv : v.over = false)
    (h' : ∀ w, Alike a w → P w → On code decl hw ρ t W D v A w) : Comes code decl hw ρ t W D a [] v A :=
  let ⟨es, w, h1, h2, h3, h4⟩ := h
  ⟨es, w, h1, h2, (h' w h3 h4).stands hv⟩

/-- Other lines with the same rooms. -/
theorem On.move (h : On code decl hw ρ t W D u A a) (h1 : Alike a b) (h2 : Carries decl hw ρ W v.regs b)
    (h3 : (b.ctl 0).cap = (a.ctl 0).cap) (h4 : ∀ r, v.regs.arr r ≠ none → u.regs.arr r ≠ none)
    (h5 : v.base = u.base) (h6 : v.rooms = u.rooms) (h7 : Lies code ρ t W (b.ctl 0).pc v.now v.rest) :
    On code decl hw ρ t W D v A b where
  carries := h2
  heard := by rw [h1.received]; exact h.heard
  rooms := by rw [h1.cells, h6]; exact h.rooms
  base r hr hn := by rw [h3, h5]; exact h.base r hr (h4 r hn)
  dom := ⟨h1.dom.1.trans h.dom.1, h1.dom.2.trans h.dom.2⟩
  lies := h7

theorem On.near {Q : Reg → Prop} (hn : Names ρ t W) (h : On code decl hw ρ t W D ⟨R, B, L, k, K, false⟩ A a)
    (h1 : Alike a b) (h2 : Near decl hw Q a b) (h3 : ∀ q, Q q → t ≤ q) {m : KCode} {K' : List KCode}
    (h7 : Lies code ρ t W (b.ctl 0).pc m K') : On code decl hw ρ t W D ⟨R, B, L, m, K', false⟩ A b :=
  h.move h1 (h.carries.near hn h2 h3) h2.cap (fun _ => id) rfl rfl h7

/-! The code of a line. -/

theorem Lies.set {g : Nat} {y : KExpr} (h : Lies code ρ t W p (.set g y k) K) :
    AllAt (Has code) p (y.instrs ρ (ρ g) t) ∧ g ∈ W ∧ (∀ r ∈ y.regs, r ∈ W) ∧ Lies code ρ t W (p + y.size) k K := by
  obtain ⟨⟨j, h1⟩, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := AllAt.append.mp h1
  rw [List.length_map, length_instrs] at h5
  refine ⟨(AllAt.map (·, (none : Option Nat))).mp h4, h2 g (.head _),
    fun s hs => h2 s (.tail _ (List.mem_append_left _ hs)), ⟨_, h5⟩,
    fun s hs => h2 s (.tail _ (List.mem_append_right _ hs)), ?_⟩
  rw [Nat.add_assoc]
  exact h3

theorem Lies.atom {s : Atom} (h : Lies code ρ t W p (.atom s k) K) :
    code.instr p = some (s.instr ρ) ∧ (∀ r ∈ s.writes ++ s.reads, r ∈ W) ∧ Lies code ρ t W (p + 1) k K := by
  obtain ⟨⟨j, h1⟩, h2, h3⟩ := h
  refine ⟨h1.1, fun r h => h2 r (List.mem_append_left _ h), ⟨_, h1.2⟩, fun r h => h2 r (List.mem_append_right _ h), ?_⟩
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h3

theorem Lies.cond (h : Lies code ρ t W p (.cond r x k) K) :
    code.instr p = some (.branch (ρ r) (p + 2)) ∧ code.instr (p + 1) = some (.jump (p + x.size + 3)) ∧ r ∈ W ∧
      Lies code ρ t W (p + x.size + 3) k K ∧ Lies code ρ t W (p + 2) x (k :: K) := by
  obtain ⟨⟨j, h1, h2, h3⟩, hr, h9⟩ := h
  rw [regs_cond] at hr
  obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
  rw [length_instrs_code] at h4 h5
  have h6 : Lies code ρ t W (p + x.size + 3) k K := by
    refine ⟨⟨_, by rw [show p + 1 + 1 + x.size + 1 = p + x.size + 3 by omega] at h5; exact h5⟩,
      fun s hs => hr s (.tail _ (List.mem_append_right _ hs)), ?_⟩
    rw [show p + x.size + 3 + k.size = p + (KCode.cond r x k).size by rw [KCode.size]; omega]
    exact h9
  exact ⟨h1, h2, hr r (.head _), h6, ⟨_, h3⟩, fun s hs => hr s (.tail _ (List.mem_append_left _ hs)),
    _, .jump h4 (.here _), h6⟩

theorem Lies.alt (h : Lies code ρ t W p (.alt r x e k) K) :
    code.instr p = some (.branch (ρ r) (p + 2)) ∧ code.instr (p + 1) = some (.jump (p + x.size + 3)) ∧ r ∈ W ∧
      Lies code ρ t W (p + 2) x (k :: K) ∧ Lies code ρ t W (p + x.size + 3) e (k :: K) := by
  obtain ⟨⟨j, h1, h2, h3⟩, hr, h9⟩ := h
  rw [regs_alt] at hr
  obtain ⟨h3, h6, h7⟩ := (AllAt.append (l := x.instrs ρ t (j + 1) (p + 2) ++ (.jump (p + x.size + e.size + 3), none) ::
    e.instrs ρ t (j + x.len + 2) (p + x.size + 3))).mp h3
  obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
  rw [length_instrs_code] at h4 h5
  rw [List.length_append, List.length_cons, length_instrs_code, length_instrs_code] at h6 h7
  have hk : Lies code ρ t W (p + x.size + e.size + 4) k K := by
    refine ⟨⟨_, by
        rw [show p + 1 + 1 + (x.size + (e.size + 1)) + 1 = p + x.size + e.size + 4 by omega] at h7; exact h7⟩,
      fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hs))), ?_⟩
    rw [show p + x.size + e.size + 4 + k.size = p + (KCode.alt r x e k).size by rw [KCode.size]; omega]
    exact h9
  have hj : code.instr (p + x.size + e.size + 3) = some (.jump (p + x.size + e.size + 4)) := by
    rw [show p + x.size + e.size + 3 = p + 1 + 1 + (x.size + (e.size + 1)) by omega]
    exact h6
  refine ⟨h1, h2, hr r (.head _), ⟨⟨_, h3⟩, fun s hs => hr s (.tail _ (List.mem_append_left _ hs)),
    _, .jump h4 (.jump hj (.here _)), hk⟩, ⟨_, by
      rw [show p + 1 + 1 + x.size + 1 = p + x.size + 3 by omega] at h5; exact h5⟩,
    fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs))), _, .jump ?_ (.here _), hk⟩
  rw [show p + x.size + 3 + e.size = p + x.size + e.size + 3 by omega]
  exact hj

theorem Lies.loop (h : Lies code ρ t W p (.loop r x k) K) :
    code.instr p = some (.branch (ρ r) (p + 2)) ∧ code.instr (p + 1) = some (.jump (p + x.size + 3)) ∧ r ∈ W ∧
      Lies code ρ t W (p + x.size + 3) k K ∧ Lies code ρ t W (p + 2) x (.loop r x k :: K) := by
  have h0 := h
  obtain ⟨⟨j, h1, h2, h3⟩, hr, h9⟩ := h
  rw [regs_loop] at hr
  obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
  rw [length_instrs_code] at h4 h5
  refine ⟨h1, h2, hr r (.head _), ⟨⟨_, by
      rw [show p + 1 + 1 + x.size + 1 = p + x.size + 3 by omega] at h5; exact h5⟩,
    fun s hs => hr s (.tail _ (List.mem_append_right _ hs)), ?_⟩, ⟨_, h3⟩,
    fun s hs => hr s (.tail _ (List.mem_append_left _ hs)), _, .jump h4 (.here _), h0⟩
  rw [show p + x.size + 3 + k.size = p + (KCode.loop r x k).size by rw [KCode.size]; omega]
  exact h9

/-- Over jumps nothing changes but the address. -/
theorem mute_hops {q : Nat} (hc : Calm decl hw) (h : Hops code p q) : ∀ {a : CSys}, World decl hw.pageWords a.ref →
    a.ref.ended 0 = false → (a.ctl 0).pc = p →
    Mute code decl hw a fun w => Near decl hw (fun _ => False) a w ∧ (w.ctl 0).pc = q := by
  induction h with
  | here => exact fun hu _ hp => .here ⟨.refl hu _, hp⟩
  | jump hj _ ih =>
    intro a hu he hp
    exact (mute_jump hc hu he (by rw [hp]; exact hj)).trans fun w hw =>
      (ih hw.1.world (hw.1.ended.trans he) hw.2).mono fun y hy => ⟨hw.1.trans hy.1 (fun _ => id) fun _ => id, hy.2⟩

/-- The steps between the lines, and those that write a number. -/
theorem quiet_onA (hc : Calm decl hw) (hn : Names ρ t W) (hs : u.Step none v)
    (h : Stands code decl hw ρ t W D u A a) (ha : ∀ s k, u.now ≠ .atom s k) :
    Comes code decl hw ρ t W D a [] v A := by
  have opens : ∀ {r q : Nat} {R B L m K}, On code decl hw ρ t W D ⟨R, B, L, m, K, false⟩ A a →
      code.instr (a.ctl 0).pc = some (.branch (ρ r) ((a.ctl 0).pc + 2)) →
      code.instr ((a.ctl 0).pc + 1) = some (.jump q) → r ∈ W → ∀ {m' K'},
      Lies code ρ t W (if R.num r = 0 then q else (a.ctl 0).pc + 2) m' K' →
      Comes code decl hw ρ t W D a [] ⟨R, B, L, m', K', false⟩ A := by
    intro r q R B L m K h h1 h2 h3 m' K' h4
    exact (mute_open hc h.carries h3 rfl h1 h2).comes rfl fun w hw hp =>
      h.near hn hw hp.1 (fun _ => False.elim) (by rw [hp.2]; exact h4)
  cases hs with
  | pop =>
    have h := h.on rfl
    obtain ⟨_, _, q, h1, h2⟩ := h.lies
    exact (mute_hops hc h1 h.carries.world h.carries.ended rfl).comes rfl fun w hw hp =>
      h.near hn hw hp.1 (fun _ => False.elim) (by rw [hp.2]; exact h2)
  | @set R B L r y k K =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, h4⟩ := h.lies.set
    exact (mute_expr hc hn y h1 h3 (Nat.le_refl t) h.carries rfl).comes rfl fun w hw hp =>
      h.move hw (h.carries.set (x := y.val R) hn hp.1 h2 (fun _ => id)
        (by rw [hp.2.2, Nat.mod_eq_of_lt (val_lt h.carries.word y)])) hp.1.cap (fun _ => id) rfl rfl
        (by rw [hp.2.1]; exact h4)
  | skip hz =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, h4, _⟩ := h.lies.cond
    exact opens h h1 h2 h3 (by rw [if_pos hz]; exact h4)
  | enter hz =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, _, h4⟩ := h.lies.cond
    exact opens h h1 h2 h3 (by rw [if_neg hz]; exact h4)
  | other hz =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, _, h4⟩ := h.lies.alt
    exact opens h h1 h2 h3 (by rw [if_pos hz]; exact h4)
  | one hz =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, h4, _⟩ := h.lies.alt
    exact opens h h1 h2 h3 (by rw [if_neg hz]; exact h4)
  | leave hz =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, h4, _⟩ := h.lies.loop
    exact opens h h1 h2 h3 (by rw [if_pos hz]; exact h4)
  | again hz =>
    have h := h.on rfl
    obtain ⟨h1, h2, h3, _, h4⟩ := h.lies.loop
    exact opens h h1 h2 h3 (by rw [if_neg hz]; exact h4)
  | _ => exact absurd rfl (ha _ _)

end Gabbro.Core.Lang.M0a.OnS
