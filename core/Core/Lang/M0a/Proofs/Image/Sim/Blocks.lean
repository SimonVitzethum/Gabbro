module

public import Core.Lang.M0a.Proofs.Image.Sim.Roles
public import Core.Lang.M0a.Proofs.Image.Program

/-
  Roles of registers, piece by piece: new registers get theirs without a change of the others, and the lines of the
  conditions, the measures, the starts and the ends use them so. The handle register of a lock needs no role.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.Ref

variable {ro ro' : Nat → Role} {vs : Homes} {n m : Nat} {k : KCode}

/-- The lines use their registers as `ro` has them. -/
abbrev By (ro : Nat → Role) (o : Owed) (k : KCode) : Prop :=
  Typed (fun r ρ => ro r = ρ) (fun e => ∀ r ∈ e.regs, ro r = .num) o k

/-- The registers of the variables hold numbers, and so does register 0. -/
structure Homes.By (ro : Nat → Role) (vs : Homes) : Prop where
  zero : ro 0 = .num
  num : ∀ v ∈ vs, ∀ r, (false, r) ∈ v.2.cells → ro r = .num

/-- The roles below `n`, and `f` for the registers from `n` on. -/
def grow (ro : Nat → Role) (n : Nat) (f : Nat → Role) : Nat → Role := fun r => if r < n then ro r else f (r - n)

/-- Both give the registers below `n` the same role, and the second makes none loose. -/
def Same (n : Nat) (ro ro' : Nat → Role) : Prop :=
  (∀ r, r < max 1 n → ro' r = ro r) ∧ ((∀ r, ro r ≠ .loose) → ∀ r, ro' r ≠ .loose)

theorem grow_same (f : Nat → Role) (h0 : ro 0 = .num) (hf : f 0 = .num) (hl : ∀ i, f i ≠ .loose) :
    Same n ro (grow ro n f) := by
  refine ⟨fun r hr => ?_, fun h r => by rw [grow]; split; exacts [h r, hl _]⟩
  rw [grow]
  split
  · rfl
  · obtain rfl : r = 0 := by omega
    rw [Nat.zero_sub, h0, hf]

theorem grow_at (f : Nat → Role) (i : Nat) : grow ro n f (n + i) = f i := by
  rw [grow, if_neg (Nat.not_lt.mpr (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

theorem Same.trans {ro'' : Nat → Role} (h : Same n ro ro') (h' : Same m ro' ro'') (hn : n ≤ m) : Same n ro ro'' :=
  ⟨fun r hr => (h'.1 r (by omega)).trans (h.1 r hr), fun hl => h'.2 (h.2 hl)⟩

theorem Same.by (h : Same n ro ro') (hv : vs.Below n) (hb : Homes.By ro vs) : Homes.By ro' vs :=
  ⟨(h.1 0 (by omega)).trans hb.zero, fun v hv' r hr =>
    (h.1 r (Nat.lt_of_lt_of_le (hv v hv' _ hr) (Nat.le_max_right _ _))).trans (hb.num v hv' r hr)⟩

theorem Homes.By.cons {x : Name} {o : Home} (h : Homes.By ro vs) (ho : ∀ r, (false, r) ∈ o.cells → ro r = .num) :
    Homes.By ro ((x, o) :: vs) :=
  ⟨h.zero, fun v hv r hr => (List.mem_cons.mp hv).elim (fun he => ho r (by rw [he] at hr; exact hr))
    fun hv => h.num v hv r hr⟩

theorem By.same {o : Owed} (h : Same n ro ro') (hi : k.Inside (max 1 n)) (hb : By ro o k) : By ro' o k :=
  Typed.mono (fun r hr ρ _ he => (h.1 r hr).trans he) (fun _ _ _ hr hx x hx' => (h.1 x (hr x hx')).trans (hx x hx'))
    (fun a _ _ _ ha _ he => (h.1 a ha).trans he) hi hb

theorem cell_by (h : Homes.By ro vs) {x : Name} {o : Home} (ho : vs.find x = some o) {r : Nat}
    (hr : (false, r) ∈ o.cells) : ro r = .num := by
  rw [Homes.find, Option.map_eq_some_iff] at ho
  obtain ⟨v, hv, rfl⟩ := ho
  exact h.num v (List.mem_of_find?_eq_some hv) r hr

theorem word_by (h : Homes.By ro vs) (x : Name) : ro (vs.word x) = .num := by
  rw [Homes.word]
  split
  · rename_i hr; exact cell_by h hr List.mem_cons_self
  · exact h.zero

theorem len_by (h : Homes.By ro vs) (x : Name) : ro (vs.len x) = .num := by
  rw [Homes.len]
  split
  · rename_i hr; exact cell_by h hr (by exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact h.zero

theorem quest_by (h : Homes.By ro vs) (x : Name) : ro (vs.quest x) = .num := by
  rw [Homes.quest]
  split
  · rename_i hr; exact cell_by h hr List.mem_cons_self
  · exact h.zero

theorem context_by (h : Homes.By ro vs) (x : Name) : ro (vs.context x) = .num := by
  rw [Homes.context]
  split
  · rename_i hr; exact cell_by h hr List.mem_cons_self
  · exact h.zero

theorem num_by (h : Homes.By ro vs) : ∀ e : Num, ∀ r ∈ (e.low vs).regs, ro r = .num
  | .lit _, _, hr => absurd hr List.not_mem_nil
  | .var x, r, hr => List.mem_singleton.mp hr ▸ word_by h x
  | .len x, r, hr => List.mem_singleton.mp hr ▸ len_by h x
  | .paren e, r, hr => num_by h e r hr
  | .cast e _, r, hr => num_by h e r hr
  | .bin _ a b, r, hr => (List.mem_append.mp hr).elim (num_by h a r) (num_by h b r)

theorem cmp_by (h : Homes.By ro vs) (c : Cmp) : ∀ r ∈ (c.low vs).regs, ro r = .num := by
  have ha := num_by h c.a
  have hb := num_by h c.b
  intro r hr
  rw [Cmp.low] at hr
  cases ho : c.op <;> simp only [ho, KExpr.isZero, KExpr.regs, List.append_nil, List.mem_append] at hr <;>
    rcases hr with hr | hr <;> first | exact ha r hr | exact hb r hr

/-- A line that sets a number. -/
theorem by_set {r : Nat} {e : KExpr} (hr : ro r = .num) (he : ∀ x ∈ e.regs, ro x = .num) (hk : By ro .no k) :
    By ro .no (.set r e k) := .inl ⟨rfl, he, .no, .inl ⟨rfl, hr⟩, hk⟩

theorem test_by {r : Nat} (h : Homes.By ro vs) (hr : ro r = .num) (hk : By ro .no k) (c : Cond) :
    By ro .no (c.test vs r k) := by
  have more : ∀ cs : List Cmp, By ro .no (testMore vs r k cs) := fun cs => by
    induction cs with
    | nil => exact hk
    | cons c cs ih => exact ⟨rfl, hr, by_set hr (cmp_by h c) rfl, ih⟩
  exact by_set hr (cmp_by h _) (more _)

theorem assertAll_by (h : Homes.By ro vs) (hk : By ro .no k) : ∀ (cs : List Cond) (m : Nat),
    (∀ i, i < cs.length → ro (m + i) = .num) → By ro .no (assertAll vs m cs k)
  | [], _, _ => hk
  | c :: cs, m, hm => by
    have hr : ro m = .num := hm 0 (Nat.succ_pos _)
    have hs := assertAll_by h hk cs (m + 1) fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact hm (i + 1) (Nat.succ_lt_succ hi)
    exact test_by h hr (by exact ⟨.no, ⟨rfl, rfl, hr⟩, hs⟩) c

theorem measureStart_by {y : Nat} (h : Homes.By ro vs) (hk : By ro .no k) (m : Num)
    (hy : ∀ i, i < m.measureRegs → ro (y + i) = .num) : By ro .no (measureStart vs m y k) := by
  rw [Num.measureRegs] at hy
  rw [measureStart]
  split
  · rename_i he
    rw [he] at hy
    exact by_set (hy 0 Nat.one_pos) (num_by h _) hk
  · rename_i he
    rw [he] at hy
    exact by_set (hy 0 Nat.two_pos) (num_by h _) (by_set (hy 1 Nat.one_lt_two) (num_by h _) hk)

theorem one_by {q : Nat} (hq : ro q = .num) : ∀ r ∈ [q], ro r = .num := fun r hr => by
  rw [List.mem_singleton.mp hr]; exact hq

theorem two_by {q q' : Nat} (hq : ro q = .num) (hq' : ro q' = .num) : ∀ r ∈ [q, q'], ro r = .num := fun r hr => by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hq
  · exact one_by hq' r hr

theorem both_by {a b : List Nat} (ha : ∀ r ∈ a, ro r = .num) (hb : ∀ r ∈ b, ro r = .num) : ∀ r ∈ a ++ b, ro r = .num :=
  fun r hr => (List.mem_append.mp hr).elim (ha r) (hb r)

theorem measureEnd_by {y z : Nat} (h : Homes.By ro vs) (hk : By ro .no k) (m : Num)
    (hy : ∀ i, i < m.measureRegs → ro (y + i) = .num) (hz : ∀ i, i < m.measureRegs → ro (z + i) = .num) :
    By ro .no (measureEnd vs m y z k) := by
  have ha := num_by h m.measure.1
  rw [Num.measureRegs] at hy hz
  rw [measureEnd]
  split
  · rename_i he
    rw [he] at hy hz
    have h1 := hz 0 Nat.one_pos
    exact by_set h1 (both_by ha (one_by (hy 0 Nat.one_pos))) ⟨.no, ⟨rfl, rfl, h1⟩, hk⟩
  · rename_i b he
    rw [he] at hy hz
    have h1 := hz 0 Nat.two_pos
    have h2 := hz 1 Nat.one_lt_two
    exact by_set h1 (both_by (both_by ha (num_by h b)) nofun) ⟨.no, ⟨rfl, rfl, h1⟩, by_set h2 (both_by (both_by ha
      (num_by h b)) (two_by (hy 0 Nat.two_pos) (hy 1 Nat.one_lt_two))) ⟨.no, ⟨rfl, rfl, h2⟩, hk⟩⟩

/-- New registers that hold numbers. -/
def nums : Nat → Role := fun _ => .num

theorem Same.new {f : Nat → Role} {i : Nat} (h : Same m (grow ro n f) ro') (hi : n + i < m) : ro' (n + i) = f i :=
  (h.1 _ (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))).trans (grow_at f i)

/-- No variable lives from `n` on, and the handle registers of the locks, those below `K`, are below it too. -/
def Homes.Low (K : Nat) (vs : Homes) (n : Nat) : Prop := vs.Below n ∧ K ≤ max 1 n

variable {K : Nat} {num : Numbers} {b : Body}

theorem Homes.Low.mono (h : Homes.Low K vs n) (hn : n ≤ m) : Homes.Low K vs m :=
  ⟨h.1.mono hn, h.2.trans (below_one hn)⟩

theorem Homes.Low.cons {x : Name} {o : Home} (h : Homes.Low K vs n) (ho : ∀ c ∈ o.cells, c.2 < n) :
    Homes.Low K ((x, o) :: vs) n := ⟨h.1.cons ho, h.2⟩

/-- The lines of a block name no register from the next free one on. -/
theorem low_under (hb : b.Names num K) (h : Homes.Low K vs n) :
    (b.low num vs n).1.Inside (max 1 (b.low num vs n).2) := by
  have h1 := low_le num b vs n
  have h2 := h.2
  have h3 : ∀ {l}, l < K → l < max 1 K := fun h => Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)
  exact (names_inside num (Nat.le_max_left 1 K) b ⟨fun x hx => h3 (hb.1 x hx), fun c l hl => h3 (hb.2.gifts c l hl),
    fun l hl => h3 (hb.2.drops l hl), fun l hl => h3 (hb.2.backs l hl)⟩ vs n h.1).mono (by omega)

/-- The lines with which a context ends. -/
theorem close_by (hn : num.backs ≠ [] → ro n = .num) : By ro .no (num.close n) :=
  close_ind (Q := By ro .no) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ (fun h _ hk => by_set (hn h) nofun hk)
    (fun _ _ _ hk => ⟨.no, ⟨rfl, rfl, trivial⟩, .no, ⟨rfl, rfl⟩, .no, ⟨rfl, rfl, trivial⟩, hk⟩)
    fun _ hl _ hk => ⟨.no, ⟨rfl, rfl, hn (List.ne_nil_of_mem hl)⟩, hk⟩

theorem spawnLines_by {c : Nat} {h : (Extra.spawn (n + 1) n 0).on = true} (h0 : ro n = .num) (h1 : ro (n + 1) = .num)
    (hk : By ro .no k) : By ro .no (spawnLines num c n h k) := by
  have shares : ∀ ls : List Nat, By ro .no (shareAll n ls) := by
    intro ls
    induction ls with
    | nil => exact rfl
    | cons l ls ih => exact ⟨.no, ⟨rfl, rfl, h0⟩, ih⟩
  unfold spawnLines
  split
  · exact ⟨.no, ⟨rfl, rfl, h1, h0⟩, hk⟩
  · exact ⟨.no, ⟨rfl, rfl, trivial⟩, .no, ⟨rfl, rfl, h1, h0⟩, rfl, h1, shares _, .no, ⟨rfl, rfl, trivial⟩, hk⟩

theorem lineOf_by {x : Extra} (hx : ∀ on, Fit1 (fun r ρ => ro r = ρ) .no (.more x on) .no) (hk : By ro .no k) :
    By ro .no (lineOf x k) := by
  unfold lineOf
  split
  · exact ⟨.no, hx _, hk⟩
  · exact hk

theorem requireAll_by (hk : By ro .no k) : ∀ ls : List Nat, By ro .no (requireAll ls k)
  | [] => hk
  | l :: ls => lineOf_by (x := .require l) (fun _ => ⟨rfl, rfl, trivial⟩) (requireAll_by hk ls)

theorem openLines_by {point : Name → Nat} (hk : By ro .no k) : ∀ (n : Nat) (l : List Static),
    By ro .no (openLines point n l k)
  | _, [] => hk
  | n, _ :: l => requireAll_by (lineOf_by (x := .mark n) (fun _ => ⟨rfl, rfl, trivial⟩) (openLines_by hk (n + 1) l)) _

theorem placeAll_by (h0 : ro n = .num) (h1 : ro (n + 1) = .num) (h2 : ro (n + 2) = .num) (hk : By ro .no k) :
    ∀ (ls : List (Nat × Nat)) (d : List Nat), By ro .no (placeAll n ls d k)
  | [], _ => hk
  | (l, v) :: ls, d => ⟨.no, ⟨rfl, rfl, trivial⟩, by_set h0 nofun (lineOf_by (fun _ => ⟨rfl, rfl, h1⟩)
      (by_set h2 (both_by (one_by h1) nofun) ⟨rfl, h2, ⟨.no, ⟨rfl, rfl, trivial⟩, close_by fun h => absurd rfl h⟩,
        by_set h0 nofun (by_set h2 nofun ⟨.no, ⟨rfl, rfl, h0, h2⟩, .no, ⟨rfl, rfl, trivial⟩,
          placeAll_by h0 h1 h2 hk ls (d ++ [l])⟩)⟩))⟩

theorem pickAll_by (h0 : ro n = .num) (hk : By ro .no k) : ∀ (i : Nat) (ls : List Nat), By ro .no (pickAll n i ls k)
  | _, [] => hk
  | i, _ :: ls => by_set h0 nofun ⟨.no, ⟨rfl, rfl, trivial⟩, pickAll_by h0 hk (i + 1) ls⟩

theorem pickLines_by (h0 : ro n = .num) (hk : By ro .no k) (ls : List Nat) : By ro .no (pickLines n ls k) := by
  unfold pickLines
  split
  · exact hk
  · exact ⟨.no, ⟨rfl, rfl, trivial⟩, pickAll_by h0 (by exact ⟨.no, ⟨rfl, rfl, trivial⟩, hk⟩) 0 ls⟩

end Gabbro.Core.Lang.M0a.OnS
