module

public import Core.Lang.M0a.Proofs.Place.Closed
public import Core.Trusted.Runs.Registers

/-
  Every register is written before it is read. `KCode.Fed` says it of a tree by one rule a form, where after a block
  only the registers written before it count; from it follows `Code.WritesFirst` of the instructions of the tree. A
  register is a pair: `true` for a handle register, `false` for a number register.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- A register with its kind: `true` for handles. -/
abbrev Cell := Bool × Nat

/-- The registers an instruction reads. -/
def gets (i : Instr) : List Cell := i.flow.2.1.map (false, ·) ++ i.flow.2.2.2.map (true, ·)
/-- The registers an instruction writes. -/
def puts (i : Instr) : List Cell := i.flow.1.map (false, ·) ++ i.flow.2.2.1.map (true, ·)

/-- Where `S` gives the registers written at each address, instruction `x` at `b` reads only those, and wherever it goes
    on, straight on past it too, `S` has no more than it wrote. -/
def Flows (S : Nat → List Cell) (b : Nat) (x : Instr × Option Nat) : Prop :=
  gets x.1 ⊆ S b ∧ ∀ q, q ∈ x.1.succs b ∨ q = b + 1 → S q ⊆ puts x.1 ++ S b

theorem writesFirst_of {code : Code} (S : Nat → List Cell) (he : ∀ c, S (code.entry c) = [])
    (h : ∀ pc i, code.instr pc = some i → Flows S pc (i, none)) : code.WritesFirst := by
  have inv : ∀ D K pc, code.Unwritten D K pc →
      ∀ r, ((false, r) ∈ S pc → ¬ D r) ∧ ((true, r) ∈ S pc → ¬ K r) := by
    intro D K pc hu
    induction hu with
    | entry c =>
      intro r
      rw [he c]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | @next D K pc q i _ hi hq ih =>
      intro r
      have hs := (h pc i hi).2 q hq
      constructor
      · intro hr hd
        rcases List.mem_append.mp (hs hr) with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨x, hx, he⟩ := List.mem_map.mp hr
            cases he
            exact hd.2 hx
          · obtain ⟨x, _, he⟩ := List.mem_map.mp hr
            cases he
        · exact (ih r).1 hr hd.1
      · intro hr hd
        rcases List.mem_append.mp (hs hr) with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨x, _, he⟩ := List.mem_map.mp hr
            cases he
          · obtain ⟨x, hx, he⟩ := List.mem_map.mp hr
            cases he
            exact hd.2 hx
        · exact (ih r).2 hr hd.1
  intro D K pc i hu hi
  have hg := (h pc i hi).1
  exact ⟨fun r hr => (inv D K pc hu r).1 (hg (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))),
    fun r hr => (inv D K pc hu r).2 (hg (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))⟩

/-- The registers an instruction line of a thin form reads, as cells. -/
def Extra.gets : Extra → List Cell
  | .spawn _ c _ | .join c | .preempt c => [(false, c)]
  | .loadO _ a i _ => [(false, i), (true, a)]
  | .pick _ i => [(false, i)]
  | .storeO a i v _ | .swap _ a i v _ => [(false, i), (false, v), (true, a)]
  | .grant a c | .share a c => [(false, c), (true, a)]
  | .grantBy a c g => [(false, c), (false, g), (true, a)]
  | .protect a | .revoke a | .quarantine a | .persist a | .erase a => [(true, a)]
  | .allocP _ _ w _ _ | .allocL _ _ w _ _ _ => [(false, w)]
  | .sendL z v _ _ | .sendR z v _ _ => [(false, z), (false, v)]
  | .sendBy z v _ _ g => [(false, z), (false, v), (false, g)]
  | .ctEq _ a b => [(true, a), (true, b)]
  | .mac _ k v _ => [(false, v), (true, k)]
  | .hash _ a b => [(false, a), (false, b)]
  | .seal k n _ => [(true, k), (true, n)]
  | .wrap k a => [(true, k), (true, a)]
  | .lock .. | .unlock _ | .fence _ | .mark _ | .require _ | .switchDomain _ | .flushTiming | .clock _ => []

/-- The registers an instruction line of a thin form writes, as cells. -/
def Extra.puts : Extra → List Cell
  | .spawn s _ _ => [(false, s)]
  | .preempt c => [(false, c)]
  | .loadO x _ _ _ | .swap x _ _ _ _ | .ctEq x _ _ | .mac x _ _ _ | .hash x _ _ | .clock x => [(false, x)]
  | .pick a _ => [(true, a)]
  | .allocP a s _ _ _ | .allocL a s _ _ _ _ => [(false, s), (true, a)]
  | _ => []

/-- The registers an instruction line reads, as cells. Registers for messages do not count. -/
def Atom.gets : Atom → List Cell
  | .load _ a i => [(false, i), (true, a)]
  | .store a i v => [(false, i), (false, v), (true, a)]
  | .allocS _ _ w => [(false, w)]
  | .free a => [(true, a)]
  | .send z v _ => [(false, z), (false, v)]
  | .ask z => [(false, z)]
  | .take _ p => [(false, p)]
  | .more x _ => x.gets
  | .assert r => [(false, r)]
  | .present .. | .payload .. | .stop => []

/-- The registers an instruction line writes, as cells. -/
def Atom.puts : Atom → List Cell
  | .load x _ _ => [(false, x)]
  | .allocS a s _ => [(false, s), (true, a)]
  | .present h _ => [(false, h)]
  | .payload x _ => [(false, x)]
  | .store .. | .free _ | .send .. | .ask _ | .take .. | .assert _ | .stop => []
  | .more x _ => x.puts

/-- With the registers `L` written, every line of the tree reads only registers written before it. -/
def KCode.Fed : KCode → List Cell → Prop
  | .done, _ => True
  | .set r e k, L => (∀ x ∈ e.regs, (false, x) ∈ L) ∧ k.Fed ((false, r) :: L)
  | .atom s k, L => s.gets ⊆ L ∧ k.Fed (s.puts ++ L)
  | .cond r x k, L | .loop r x k, L => (false, r) ∈ L ∧ x.Fed L ∧ k.Fed L
  | .alt r x e k, L => (false, r) ∈ L ∧ x.Fed L ∧ e.Fed L ∧ k.Fed L

theorem append_sub {l m : List Cell} (p : List Cell) (h : l ⊆ m) : p ++ l ⊆ p ++ m := fun _ hx =>
  (List.mem_append.mp hx).elim (List.mem_append_left _) fun hx => List.mem_append_right _ (h hx)

theorem KCode.Fed.mono {k : KCode} : ∀ {L M : List Cell}, k.Fed L → L ⊆ M → k.Fed M := by
  induction k with
  | done => exact fun _ _ => trivial
  | set r e k ih => exact fun h hs => ⟨fun x hx => hs (h.1 x hx), ih h.2 (List.cons_subset_cons _ hs)⟩
  | atom s k ih => exact fun h hs => ⟨fun _ hx => hs (h.1 hx), ih h.2 (append_sub _ hs)⟩
  | cond r x k ihx ihk | loop r x k ihx ihk => exact fun h hs => ⟨hs h.1, ihx h.2.1 hs, ihk h.2.2 hs⟩
  | alt r x e k ihx ihe ihk => exact fun h hs => ⟨hs h.1, ihx h.2.1 hs, ihe h.2.2.1 hs, ihk h.2.2.2 hs⟩

theorem KCode.Fed.app {k m : KCode} : ∀ {L : List Cell}, k.Fed L → m.Fed L → (k.app m).Fed L := by
  induction k with
  | done => exact fun _ h => h
  | set r e k ih => exact fun h hm => ⟨h.1, ih h.2 (hm.mono (List.subset_cons_self _ _))⟩
  | atom s k ih => exact fun h hm => ⟨h.1, ih h.2 (hm.mono (List.subset_append_right _ _))⟩
  | cond r x k ihx ihk | loop r x k ihx ihk => exact fun h hm => ⟨h.1, h.2.1, ihk h.2.2 hm⟩
  | alt r x e k ihx ihe ihk => exact fun h hm => ⟨h.1, h.2.1, h.2.2.1, ihk h.2.2.2 hm⟩

end Gabbro.Core.Lang.M0a
