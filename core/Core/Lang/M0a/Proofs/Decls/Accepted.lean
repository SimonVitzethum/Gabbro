module

public import Core.Lang.M0a.Proofs.Decls.Program
public import Core.Lang.M0a.Proofs.Text.Room

/-
  Accepted texts exist: two small programs that together compute, branch, loop, allocate, ask, poll, send and end are in
  order, so their texts are accepted. The texts themselves are never computed.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- Sends the answer to its one question on, or ends without one. -/
def Prog.asker : Prog :=
  ⟨false, [(['d'], 0)], [['p']], [⟨['q'], true, ['p']⟩, ⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .ask ['a'] ['q'] (.lit 1) <| .poll ['x'] false ['a'] 1 .ret <| .send ['c'] (.var ['x']) .done,
    []⟩

/-- Fills an array in a loop, reads it back, and sends what it read if it is what was written. -/
def Prog.filler : Prog :=
  ⟨true, [(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .letNum ['n'] true (some .u64) (.lit 0) <|
    .alloc ['a'] true (.lit 1) .ret <|
    .loop ⟨⟨.lt, .var ['n'], .lit 1⟩, []⟩ [⟨⟨.le, .var ['n'], .lit 1⟩, []⟩] (.bin .sub (.lit 1) (.var ['n']))
      (.store ['a'] (.var ['n']) (.bin .add (.var ['n']) (.lit 1)) <|
        .setNum ['n'] (.bin .add (.var ['n']) (.lit 1)) .done) <|
    .letLoad ['x'] false ['a'] (.lit 0) <|
    .free ['a'] <|
    .ite ⟨⟨.eq, .var ['x'], .lit 1⟩, []⟩ (.send ['c'] (.var ['x']) .done) .done, []⟩

/-- A program that the checker of programs accepts is in order if its lines have room within the limit. -/
theorem Prog.ok_of {p : Prog} (h : p.accept = .ok ())
    (hr : (p.headLines.map HLine.room).sum + (p.whole.lines.map KLine.room).sum ≤ textLimit) : p.Ok :=
  ⟨h, Nat.le_trans (coreText_short p.headLines p.whole) hr⟩

theorem Prog.asker_ok : asker.Accepted := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

theorem Prog.filler_ok : filler.Accepted := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- Sends, starts a second context, which computes, and waits for its end. -/
def Prog.starter : Prog :=
  ⟨false, [(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .send ['c'] (.lit 1) <| .more .start rfl [['j'], ['w']] [] .done .ret <| .more .wait rfl [['j']] [] .done .done
        .done,
    [⟨.worker, rfl, [['w'], ['d']], [1], .letNum ['a'] false (some .u64) (.lit 1) .done⟩]⟩

/-- There are programs in order that start a context. The checker refuses them (`Prog.staged`), but what is proved of
    `Prog.Ok` speaks of them. -/
theorem Prog.crew_erfuellbar : ∃ p : Prog, p.Ok ∧ p.crew ≠ [] :=
  ⟨starter, Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), List.cons_ne_nil _ _⟩

/-- Declares a lock and starts a second context; both take the lock and change the value in it. -/
def Prog.locker : Prog :=
  ⟨false, [(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .send ['c'] (.lit 1) <| .more .start rfl [['j'], ['w']] [] .done .ret <|
      .more .lock rfl [['g'], ['l']] [] (.setNum (guarded ['g']) (.lit 1) .done) .done <|
        .more .wait rfl [['j']] [] .done .done .done,
    [⟨.locked, rfl, [['l']], [7], .done⟩, ⟨.worker, rfl, [['w'], ['d']], [1],
      .more .lock rfl [['g'], ['l']] [] (.setNum (guarded ['g']) (.bin .addW (.var (guarded ['g'])) (.lit 1)) .done)
        .done .done⟩]⟩

/-- There are programs in order with a lock that two contexts take. The checker refuses them (`Prog.staged`), but what
    is proved of `Prog.Ok` speaks of them. -/
theorem Prog.locks_erfuellbar : ∃ p : Prog, p.Ok ∧ p.crew ≠ [] ∧ p.locks ≠ [] ∧ p.main.takes ≠ [] ∧
    ∀ b ∈ p.crew, b.takes ≠ [] :=
  ⟨locker, Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), List.cons_ne_nil _ _, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
    fun b hb => by
      rw [List.mem_singleton.mp hb]
      exact List.cons_ne_nil _ _⟩

/-- There are accepted texts: one of a program that asks, polls, sends and ends, and one of a program that computes,
    branches, loops and allocates. -/
theorem accepts_erfuellbar : accepts Prog.asker.text = true ∧ accepts Prog.filler.text = true :=
  ⟨Prog.asker_ok.accepts, Prog.filler_ok.accepts⟩

end Gabbro.Core.Lang.M0a
