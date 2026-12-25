module

public import Core.Lang.M0a.Proofs.Image.Sim.Ready
public import Core.Lang.M0a.Proofs.Image.Sim.Typed
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.B.Text

/-
  The image of the text of a program: its plan of the registers, and that a start leads to its first line, whatever the
  registers held before.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} {k : KCode} {N : Nat} {c : Prog}

/-- The image of a tree. -/
def treeImg (k : KCode) : Img :=
  ⟨fun i => k.fullImage[i]?, k.slots, k.sizeReg, ∃ m, KLine.atom (.take m m) ∈ k.lines, ownWord, ownWord + k.slots,
    k.slots, none⟩

theorem treeImg_alone (k : KCode) : (treeImg k).Alone := ⟨rfl, rfl, rfl, rfl⟩

theorem inside_regs : ∀ {k : KCode}, (∀ r ∈ k.regs, r < N) → k.Inside N := by
  intro k
  induction k with
  | done => exact fun _ => trivial
  | set x e k ih =>
    intro h
    refine ⟨h x List.mem_cons_self, fun r hr => h r ?_, ih fun r hr => h r (List.mem_append_right _ hr)⟩
    exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
  | atom a k ih =>
    exact fun h => ⟨fun r hr => h r (List.mem_append_left _ hr), ih fun r hr => h r (List.mem_append_right _ hr)⟩
  | cond x t k ih1 ih2 | loop x t k ih1 ih2 =>
    intro h
    simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at h ih1 ih2
    exact ⟨h x (.inl rfl), ih1 fun r hr => h r (.inr (.inl hr)), ih2 fun r hr => h r (.inr (.inr hr))⟩
  | alt x t e k ih1 ih2 ih3 =>
    intro h
    simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at h ih1 ih2 ih3
    exact ⟨h x (.inl rfl), ih1 fun r hr => h r (.inr (.inl hr)), ih2 fun r hr => h r (.inr (.inr (.inl hr))),
      ih3 fun r hr => h r (.inr (.inr (.inr hr)))⟩

theorem foldl_regs : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl (fun m r => max m (r + 1)) a ∧
    ∀ r ∈ l, r < l.foldl (fun m r => max m (r + 1)) a
  | [], a => ⟨Nat.le_refl a, nofun⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_regs l (max a (y + 1))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) h1)
    · exact h2 r hr

/-- Every register the lines name is counted. -/
theorem inside_count (k : KCode) : k.Inside k.regCount := inside_regs (foldl_regs k.regs 0).2

theorem cellOf_slot : ∀ {r i : Nat}, cellOf r = .slot i → r = i + 5
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => by cases h
  | _ + 5, _, h => by cases h; rfl

/-- Only the lines of a wait have loose registers. -/
def Slack (k : KCode) (ro : Nat → Role) : Prop := ∀ r, ro r = .loose → (treeImg k).waits ∧ 3 ≤ k.depth

/-- The plan of the image of a tree whose registers have the roles `ro`. -/
def treePlan (k : KCode) (ro : Nat → Role) (hw : Slack k ro) : Plan (treeImg k) where
  regs := k.regCount
  role := ro
  tmp := k.tmp
  deep := k.depth
  fits := fun r hr i hi => by
    have := cellOf_slot hi
    show i < k.regCount - 5
    omega
  room := Nat.le_refl _
  waits := fun r _ => hw r
  cells := fun a _ h => nomatch (Img.cell_none rfl a).symm.trans h
  split := fun a _ _ h => nomatch (Img.cell_none rfl a).symm.trans h

theorem expr_depth {r : Nat} {e : KExpr} (h : KLine.set r e ∈ k.lines) : e.depth ≤ k.depth :=
  (foldl_max _ 0).2 _ (List.mem_map_of_mem (f := KLine.depth) h)

/-- The register of the size of an allocated cell. -/
theorem sizeReg_line {a s w : Nat} (h : KLine.atom (.allocS a s w) ∈ k.lines)
    (hs : ∀ a s w, KLine.atom (.allocS a s w) ∈ k.lines → a = w + 1) : k.sizeReg a + 1 = a := by
  rw [KCode.sizeReg]
  cases hf : k.lines.findSome? _ with
  | none =>
    have := List.findSome?_eq_none_iff.mp hf _ h
    dsimp only at this
    rw [if_pos rfl] at this
    cases this
  | some x =>
    obtain ⟨l, hl, hx⟩ := List.exists_of_findSome?_eq_some hf
    split at hx
    · split at hx
      · rename_i he
        cases hx
        subst he
        exact (hs _ _ _ hl).symm
      · cases hx
    · cases hx

/-- The roles of the registers of a tree are those of its plan. -/
theorem plan_typed {ro : Nat → Role} (h : By ro .no k) (hw : Slack k ro) :
    Typed (treePlan k ro hw).Is (treePlan k ro hw).Reads .no k := by
  refine Typed.mono (N := k.regCount) (fun r hr ρ hρ he => ⟨hr, he, fun h => absurd h hρ⟩)
    (fun r e hl hi hx => ⟨fun x hx' => ⟨hi x hx', hx x hx', nofun⟩, expr_depth hl⟩)
    (fun a s w hl ha _ he => ⟨ha, he, fun _ => sizeReg_line hl h.sizes⟩) (inside_count k) h

theorem closes_app (m : KCode) (h : Closes m) : ∀ k : KCode, Closes (k.app m)
  | .done => h
  | .set _ _ k | .cond _ _ k | .loop _ _ k | .alt _ _ _ k => closes_app m h k
  | .atom _ k => .inr (closes_app m h k)

/-- The value of register `g` after the instructions that set registers. -/
def lastOf (g : S.GReg) (l : List (S.GReg × Nat)) (v : Nat) : Nat :=
  l.foldl (fun v x => if g = x.1 then S.word x.2 else v) v

theorem lastOf_cons (g : S.GReg) (x : S.GReg × Nat) (l : List (S.GReg × Nat)) (v : Nat) :
    lastOf g (x :: l) v = lastOf g l (if g = x.1 then S.word x.2 else v) := rfl

/-- One instruction that sets a register. -/
theorem move_leads {g : S.GReg} {n : Nat} (hc : I.code p.rip = some (.movRI g n, none))
    (hl : ∀ q : Pt, q.rip = p.rip + 1 → q.view = p.view → q.mapped = p.mapped →
      (∀ h, q.reg h = if h = g then S.word n else p.reg h) → Leads I T u d q) : Leads I T u d p :=
  go_leads hc rfl trivial fun _ => hl (p.set g n).next rfl rfl rfl fun _ => rfl

/-- Instructions that set registers. -/
theorem moves_leads (l : List (S.GReg × Nat)) {p : Pt} (hc : Stand I p.rip (plain (l.map fun x => .movRI x.1 x.2)))
    (hl : ∀ q : Pt, q.rip = p.rip + l.length → q.view = p.view → q.mapped = p.mapped →
      (∀ g, q.reg g = lastOf g l (p.reg g)) → Leads I T u d q) : Leads I T u d p := by
  induction l generalizing p with
  | nil => exact hl p (Nat.add_zero _).symm rfl rfl fun _ => rfl
  | cons x l ih =>
    obtain ⟨hc1, hc2⟩ := hc
    refine move_leads hc1 fun s e1 e2 e3 e4 => ih (by rw [e1]; exact hc2) fun q h1 h2 h3 h4 => hl q ?_ (h2.trans e2)
      (h3.trans e3) fun g => ?_
    · rw [h1, e1, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    · rw [h4 g, e4 g, lastOf_cons]

/-- The registers of the first instructions. -/
def firsts (x : Nat) : List (S.GReg × Nat) :=
  [(.rax, 0), (.rcx, x), (.rdx, 0), (.rbx, 0), (.rbp, ownBase), (.rsp, 0), (.rsi, 0), (.rdi, 0), (.r8, 0),
    (.r9, 0), (.r10, 0), (.r11, 0), (.r12, 0), (.r13, 0), (.r14, 0), (.r15, 0)]

theorem own_base : S.word ownBase = 8 * ownWord :=
  (word_small (Nat.pow_lt_pow_right (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl))).trans (rfl : 2 ^ 32 = 8 * 2 ^ 29)

theorem firsts_rbp (x v : Nat) : lastOf .rbp (firsts x) v = 8 * ownWord :=
  (rfl : lastOf .rbp (firsts x) v = S.word ownBase).trans own_base

theorem firsts_rcx (x v : Nat) : lastOf .rcx (firsts x) v = S.word x := rfl
theorem firsts_zero (x v : Nat) : ∀ g : S.GReg, g ≠ .rbp → g ≠ .rcx → lastOf g (firsts x) v = 0
  | .rbp, h, _ => absurd rfl h
  | .rcx, _, h => absurd rfl h
  | .rax, _, _ | .rdx, _, _ | .rbx, _, _ | .rsp, _, _ | .rsi, _, _ | .rdi, _, _ | .r8, _, _ | .r9, _, _
  | .r10, _, _ | .r11, _, _ | .r12, _, _ | .r13, _, _ | .r14, _, _ | .r15, _, _ => rfl

theorem length_prologue_eq (n : Nat) : (prologue n).length = if n = 0 then 17 else 18 := by
  rw [prologue, prologueAt, List.length_append]
  split <;> rfl

/-- A thread at address `0` with the private region of the image, and nothing in it. -/
structure Fresh (n : Nat) (p : Pt) : Prop where
  rip : p.rip = 0
  view : ∀ l, l < ownWord + n → S.wordOf p.view l = 0
  own : n ≠ 0 → ∃ s, 8 * n ≤ s ∧ (8 * ownWord, s) ∈ p.mapped

/-- What is due at a start. -/
def Due.first (n : Nat) : Due := if n = 0 then .no else .before

theorem first_plain (n : Nat) : ∀ b m, Due.first n ≠ .gone b m := fun b m => by
  rw [Due.first]
  split <;> exact nofun

/-- The registers at the start of a context that was given the places of the locks `gs`. -/
def _root_.Gabbro.Core.Lang.M0a.Regs.begin (gs : List Nat) : Regs := { Regs.zero with given := gs }

theorem _root_.Gabbro.Core.Lang.M0a.Regs.begin_new (gs : List Nat) : (Regs.begin gs).New gs :=
  ⟨⟨Regs.new_zero.words.num, Regs.new_zero.words.arr, Regs.new_zero.words.msg⟩, fun _ => rfl, fun _ => rfl, fun _ =>
      rfl, rfl⟩

/-- The first line of a tree. -/
def Mid.first (k : KCode) (R : Regs := Regs.zero) : Mid := ⟨R, fun _ => 0, [], k, [], false⟩

/-- A thread that wrote every register holds the first registers of the text. -/
theorem first_holds (P : Plan I) (hs : I.base + I.own ≤ I.top ∧ I.top ≤ mapWords)
    (hv : ∀ l, I.base ≤ l → l < I.base + I.own → S.wordOf p.view l = 0)
    (ho : ownWord < I.top → ∃ s, 8 * I.top ≤ 8 * ownWord + s ∧ (8 * ownWord, s) ∈ p.mapped)
    (hb : p.reg .rbp = 8 * I.base)
    (hz : ∀ g, g ≠ .rbp → g ≠ .rcx → p.reg g = 0) (gs : List Nat := []) :
    Holds P (Regs.begin gs) (fun _ => 0) [] p := by
  have hs0 : ∀ r ρ, P.Is r ρ → seat p r = 0 := fun r ρ hr => by
    rw [seat]
    cases h : cellOf r with
    | reg g => exact hz g (cellOf_reg h).2.1 fun he => by have := (cellOf_reg h).1; rw [he] at this; cases this
    | slot i =>
      show S.wordOf p.view (p.reg .rbp / 8 + i) = 0
      rw [hb, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
      exact hv _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (hr.placed i h) _)
  exact ⟨⟨hb, hz _ nofun nofun, hz _ nofun nofun, hz _ nofun nofun, hs⟩, (Regs.begin_new gs).words, fun r hr => hs0 r
      _ hr,
    fun m hm => hs0 m _ hm, nofun, nofun, nofun, .nil, nofun, ho,
    ⟨nofun, fun _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩⟩

theorem tree_small (hs : k.slots ≤ 2 ^ 28) :
    (treeImg k).base + (treeImg k).own ≤ (treeImg k).top ∧ (treeImg k).top ≤ mapWords :=
  ⟨Nat.le_refl _, Nat.le_trans (Nat.add_le_add_left hs _) (Nat.le_of_ble_eq_true rfl)⟩

/-- A start leads to the first line. -/
theorem start_leads {M : Nat} {ro : Nat → Role} (hs : k.slots ≤ 2 ^ 28) (ht : By ro .no k)
    (hf : Fine (Sound none M) (fun _ => True) Regs.zero k) (hc : Closes k) (hl : Slack k ro)
    (hp : Fresh k.slots p) : Leads (treeImg k) (Rel (treePlan k ro hl) M) (Mid.first k) (.first k.slots) p := by
  obtain ⟨hr, hv, ho⟩ := hp
  have hall : Stand (treeImg k) 0 k.fullImage := AllAt.of_get fun i x hx => by rw [Nat.zero_add]; exact hx
  rw [KCode.fullImage] at hall
  obtain ⟨h1, h2⟩ := stand_app.mp hall
  rw [prologue, prologueAt] at h1
  obtain ⟨h1, h3⟩ := stand_app.mp h1
  obtain ⟨h1, h4⟩ := stand_plain (is := (firsts (S.word (8 * k.slots))).map fun x => .movRI x.1 x.2) 
    (js := [.cmp .rax .rax]).mp h1
  generalize hx : S.word (8 * k.slots) = x at h1 h4
  refine moves_leads (firsts x) (by rw [hr]; exact h1) fun q hq1 hq2 hq3 hq4 => ?_
  have hq : q.rip = 16 := by rw [hq1, hr]; rfl
  refine go_leads (i := .cmp .rax .rax) (by rw [hq]; exact h4.1) rfl trivial fun fr => ?_
  have e1 : (q.after fr (.cmp .rax .rax)).rip = 17 := congrArg (· + 1) hq
  have e2 : (q.after fr (.cmp .rax .rax)).view = q.view := rfl
  have e3 : (q.after fr (.cmp .rax .rax)).mapped = q.mapped := rfl
  have e4 : (q.after fr (.cmp .rax .rax)).reg = q.reg := rfl
  generalize q.after fr (.cmp .rax .rax) = q' at e1 e2 e3 e4 ⊢
  -- the last step of a start, with or without private memory
  have last : ∀ s : Pt, s.rip = (prologue k.slots).length → s.view = q.view → s.mapped = q.mapped →
      (∀ g, g ≠ .rax → s.reg g = q.reg g) → s.reg .rax = 0 →
      Rel (treePlan k ro hl) M (Mid.first k) .no s := fun s hs1 hs2 hs3 hs4 hs5 => by
    refine ⟨rfl, rfl, hf, ⟨.no, ⟨⟨?_, plan_typed ht hl⟩, hc⟩, trivial⟩, first_holds _ (tree_small hs) ?_ ?_ ?_ ?_⟩
    · show Stand _ s.rip _
      rw [hs1]
      rw [Nat.zero_add] at h2
      exact h2
    · intro l _ hl; rw [hs2, hq2]; exact hv l hl
    · intro h
      obtain ⟨n, h1, h2⟩ := ho (Nat.pos_iff_ne_zero.mp (Nat.lt_add_right_iff_pos.mp h))
      exact ⟨n, by rw [show (treeImg k).top = ownWord + k.slots from rfl, Nat.mul_add]; exact Nat.add_le_add_left h1 _,
        by rw [hs3, hq3]; exact h2⟩
    · rw [hs4 .rbp nofun, hq4]; exact firsts_rbp _ _
    · intro g h5 h6
      by_cases hg : g = .rax
      · rw [hg]; exact hs5
      · rw [hs4 g hg, hq4]; exact firsts_zero _ _ g h5 h6
  have hlen := length_prologue_eq k.slots
  by_cases h0 : k.slots = 0
  · rw [if_pos h0] at hlen
    rw [Due.first, if_pos h0]
    refine .here (last _ (e1.trans hlen.symm) e2 e3 (fun g _ => congrFun e4 g) ?_)
    rw [e4, hq4]
    exact firsts_zero _ _ .rax nofun nofun
  · rw [if_neg h0] at h3 hlen
    rw [Due.first, if_neg h0]
    refine .take (.enter (r := .rbp) (l := .rcx) (g := .rax) (n := 0) (by rw [e1]; exact h3.1) ?_ ?_ h0
      (.here (last _ ((congrArg (· + 1) e1).trans hlen.symm) e2 e3 (fun g hg => (if_neg hg).trans (congrFun e4 g)) ?_)))
    · rw [e4, hq4]; exact firsts_rbp _ _
    · rw [e4, hq4, firsts_rcx, ← hx, word_word]
      exact word_small (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hs) (Nat.le_of_ble_eq_true rfl))
    · show (if S.GReg.rax = S.GReg.rax then S.word 0 else q'.reg .rax) = 0
      rw [if_pos rfl]
      rfl

end Gabbro.Core.Lang.M0a.OnS
