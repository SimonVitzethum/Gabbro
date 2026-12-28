module

public import Core.Lang.M0a.Proofs.Decls.Program
public import Core.Lang.M0a.Proofs.Text.Room

/-
  Accepted texts exist: small programs that together compute, branch, loop, allocate, ask, poll, send, start a context,
  share a lock with it, wait for its end and end are in order, so their texts are accepted. The texts themselves are
  never computed.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- Sends the answer to its one question on, or ends without one. -/
def Prog.asker : Prog :=
  ⟨[(['d'], 0)], [['p']], [⟨['q'], true, ['p']⟩, ⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .ask ['a'] ['q'] (.lit 1) <| .poll ['x'] false ['a'] 1 .ret <| .send ['c'] (.var ['x']) .done,
    []⟩

/-- Sends a number. It takes no lock and has no `while`, so its text says that it ends and how many steps it takes. -/
def Prog.ender : Prog :=
  ⟨[(['d'], 0)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .letNum ['x'] false (some .u64) (.lit 1) <| .send ['c'] (.var ['x']) .done, []⟩

/-- Fills an array in a loop, reads it back, and sends what it read if it is what was written. -/
def Prog.filler : Prog :=
  ⟨[(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .letNum ['n'] true (some .u64) (.lit 0) <|
    .alloc ['a'] true (.lit 1) .ret <|
    .loop ⟨⟨.lt, .var ['n'], .lit 1⟩, []⟩ [⟨⟨.le, .var ['n'], .lit 1⟩, []⟩] (.bin .sub (.lit 1) (.var ['n']))
      (.store ['a'] (.var ['n']) (.bin .add (.var ['n']) (.lit 1)) <|
        .setNum ['n'] (.bin .add (.var ['n']) (.lit 1)) .done) <|
    .letLoad ['x'] false ['a'] (.lit 0) <|
    .free ['a'] <|
    .ite ⟨⟨.eq, .var ['x'], .lit 1⟩, []⟩ (.send ['c'] (.var ['x']) .done) .done, []⟩

/-- The room of the lines of a header that hang on where the code of the started contexts begins. -/
theorem crew_room (links questions : List Nat) : ∀ (ns : List Nat) (c l l' : Nat), l ≤ l' →
    ((crewLines links questions c (linesFrom l ns)).map HLine.room).sum ≤
      ((crewLines links questions c (linesFrom l' ns)).map HLine.room).sum
  | [], _, _, _, _ => Nat.le_refl _
  | n :: ns, c, l, l', h => by
    have h1 := crew_room links questions ns (c + 1) _ _ (Nat.add_le_add_right h n)
    have h2 : ((entryLine c l).map HLine.room).sum ≤ ((entryLine c l').map HLine.room).sum :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.add_le_add_right h 2) _) _) 20) 0
    rw [linesFrom, linesFrom, crewLines, crewLines, List.map_append, List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append, List.sum_append]
    exact Nat.add_le_add (Nat.add_le_add_left h2 _) h1

/-- The header of the text of a program without the number of its steps, if its code begins at line `l`. -/
def Prog.headTo (p : Prog) (l : Nat) : List HLine :=
  headerWith p.limit p.parties.length (p.links.map fun l => p.partyNumber l.party) p.questionNumbers (p.entries l)
    (true, none)

/-- The number of steps takes one line and at most twenty digits. -/
theorem Prog.head_room (p : Prog) : (p.headLines.map HLine.room).sum ≤
    ((p.headTo ((p.headTo 0).length + 1)).map HLine.room).sum + 44 := by
  have hb : (boundLines p.bound).length ≤ 2 ∧ ((boundLines p.bound).map HLine.room).sum ≤ 22 + 44 := by
    have h1 := fun n => Prog.expects (p := p) (n := n)
    generalize p.bound = b at h1
    obtain ⟨b, n⟩ := b
    have no : ((boundLines (b, none)).map HLine.room).sum ≤ 22 ∧ (boundLines (b, none)).length ≤ 1 := by
      cases b <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    cases n with
    | none => exact ⟨Nat.le_succ_of_le no.2, Nat.le_trans no.1 (Nat.le_add_right _ _)⟩
    | some n =>
      have h2 : HLine.room (.more (.expected 0 n) trivial) = 44 := by
        show 20 + (0 + 2 + if n < 2 ^ 64 then 22 else n + 2) = 44
        rw [if_pos (h1 n rfl).1]
      have h3 : boundLines (b, some n) = boundLines (b, none) ++ [.more (.expected 0 n) trivial] := by
        rw [boundLines, boundLines]
        cases b <;> rfl
      rw [h3, List.length_append, List.map_append, List.sum_append, List.map_singleton, h2]
      exact ⟨Nat.succ_le_succ no.2, Nat.add_le_add_right no.1 44⟩
  have hl : (p.headAt 0).length ≤ (p.headTo 0).length + 1 := by
    rw [Prog.headAt, Prog.headTo, headerWith, headerWith, List.length_append, List.length_append, List.length_append,
      List.length_append, Nat.add_assoc, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left hb.1 _) _
  rw [Prog.headLines, Prog.headAt, Prog.headTo, headerWith, headerWith, List.map_append, List.map_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append, List.sum_append,
    Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add (crew_room _ _ _ _ _ _ (Nat.add_le_add_right hl _)) hb.2) _

/-- A program that the checker of programs accepts is in order if its lines have room within the limit. -/
theorem Prog.ok_of {p : Prog} (h : p.accept = .ok ())
    (hr : ((p.headTo ((p.headTo 0).length + 1)).map HLine.room).sum + 44 +
      (p.whole.lines.map KLine.room).sum ≤ textLimit) : p.Ok :=
  ⟨h, Nat.le_trans (coreText_short p.headLines p.whole) (Nat.le_trans (Nat.add_le_add_right p.head_room _) hr)⟩

theorem Prog.asker_ok : asker.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

theorem Prog.ender_ok : ender.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

theorem Prog.filler_ok : filler.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- Sends, starts a second context, which computes, and waits for its end. -/
def Prog.starter : Prog :=
  ⟨[(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .send ['c'] (.lit 1) <| .more .start rfl [['j'], ['w']] [] .done .ret <| .more .wait rfl [['j']] [] .done .done
        .done,
    [⟨.worker, rfl, [['w'], ['d']], [1], .letNum ['a'] false (some .u64) (.lit 1) .done⟩]⟩

/-- There are programs in order that start a context. -/
theorem Prog.crew_erfuellbar : ∃ p : Prog, p.Ok ∧ p.crew ≠ [] :=
  ⟨starter, Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), List.cons_ne_nil _ _⟩

/-- Declares a lock and starts a second context; both take the lock and change the value in it. -/
def Prog.locker : Prog :=
  ⟨[(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .send ['c'] (.lit 1) <| .more .start rfl [['j'], ['w']] [] .done .ret <|
      .more .lock rfl [['g'], ['l']] [] (.setNum (guarded ['g']) (.lit 1) .done) .done <|
        .more .wait rfl [['j']] [] .done .done .done,
    [⟨.locked, rfl, [['l']], [7], .done⟩, ⟨.worker, rfl, [['w'], ['d']], [1],
      .more .lock rfl [['g'], ['l']] [] (.setNum (guarded ['g']) (.bin .addW (.var (guarded ['g'])) (.lit 1)) .done)
        .done .done⟩]⟩

theorem Prog.locker_ok : locker.Ok := Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl)

/-- There are programs in order with a lock that two contexts take. -/
theorem Prog.locks_erfuellbar : ∃ p : Prog, p.Ok ∧ p.crew ≠ [] ∧ p.locks ≠ [] ∧ p.main.takes ≠ [] ∧
    ∀ b ∈ p.crew, b.takes ≠ [] :=
  ⟨locker, Prog.locker_ok, List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
    fun b hb => by
      rw [List.mem_singleton.mp hb]
      exact List.cons_ne_nil _ _⟩

/-- There are accepted texts: one of a program that asks, polls, sends and ends, one of a program that computes,
    branches, loops and allocates, and one of a program that starts a context and shares a lock with it. -/
theorem accepts_erfuellbar : accepts Prog.asker.text = true ∧ accepts Prog.filler.text = true ∧
    accepts Prog.locker.text = true ∧ Prog.locker.crew ≠ [] ∧ Prog.locker.locks ≠ [] :=
  ⟨Prog.asker_ok.accepts, Prog.filler_ok.accepts, Prog.locker_ok.accepts, List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩

end Gabbro.Core.Lang.M0a
