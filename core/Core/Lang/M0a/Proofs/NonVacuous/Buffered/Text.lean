module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.NonVacuous.Race.Twin

/-
  A text whose two contexts share a cell, store different words to it and one of which then loads it twice, and its run
  up to the last load.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- Both contexts run the text from its first line: the first starts the second, makes a cell of as many words as the
    start succeeded, shares it, stores that number there and loads the word twice; the second, whose own start of a
    context fails, makes none, takes the handle it was given, and stores the number of its starts, `0`. -/
def buffText : List Stmt := [.const (.num 1) 1, .spawn (.num 3) (.num 1) 0,
  .allocS (.num 0) (.num 2) (.num 3) 0 0 0 false, .pick (.num 0) (.num 4), .share (.num 0) (.num 1),
  .store (.num 0) (.num 4) (.num 3) .na 0 1 none, .load (.num 5) (.num 0) (.num 4) .na 0 1,
  .load (.num 5) (.num 0) (.num 4) .na 0 1, .stop]

/-- A header of the text, and hardware it runs on. -/
structure Buff (ds : List DeclLine) (h : Hw) : Prop where
  solo : Solo ds buffText
  plain : PlainHw h
  len : ds.length = 27
  cold : durableIn ds = none
  one : (stage.decl (refText ds buffText)).outside 1 = false

section
variable (u : CSys) (c : Ctx)
/-- The store of the third register, as the text has it. -/
def keepS : Step := .access c ((u.ctl c).cap 0)
  { ctx := c, kind := .write, loc := (u.ctl c).addr 0 4, order := .na,
    value := (wholeWord.bytes (u.ctl c).reg).set (u.ref.word ((u.ctl c).addr 0 4)) ((u.ctl c).reg 3), rf := none,
    width := wholeWord.words, ty := 0,
    label := joinLabel (joinLabel ((u.ctl c).lab 3) (wholeWord.label (u.ctl c).lab 4))
      (joinLabel ((u.ctl c).capLab 0) (u.ctl c).ctlLab), part := wholeWord.bytes (u.ctl c).reg }
  (authMsg u.ref c (u.ctl c) none) 1
def keepU : CSys := u.didBy c (some (keepS u c)) (u.ctl c).next false
end

/-- The states: the first context up to its store, the second up to its store, then the loads. -/
def b0 : CSys := ⟨State.empty (fun _ => 0) none, fun _ => ctlAt 27, fun _ => 0, []⟩
def b1 : CSys := constU b0 0
def b2 : CSys := spawnU b1 0 1 (spawnS b1 0)
def b3 : CSys := allocU b2 0
def b4 : CSys := pickU b3 0
def b5 : CSys := shareU b4 0
def b6 : CSys := keepU b5 0
def b7 : CSys := constU b6 1
def b8 : CSys := spawnU b7 1 0 (spawnFailS b7 1)
def b9 : CSys := allocFailU b8 1
def b10 : CSys := pickU b9 1
def b11 : CSys := shareU b10 1
def b12 : CSys := keepU b11 1
def b13 : CSys := loadU b12 0

/-- The run up to the first load. -/
def buffRun : List (Option CEv) := [some (didByEv b0 0 none false), some (didByEv b1 0 (some (spawnS b1 0)) false),
  some (didByEv b2 0 (some (allocS b2 0)) false), some (didByEv b3 0 none true),
  some (didByEv b4 0 (some (shareS b4 0)) false), some (didByEv b5 0 (some (keepS b5 0)) false),
  some (didByEv b6 1 none false), some (didByEv b7 1 (some (spawnFailS b7 1)) false),
  some (didByEv b8 1 (some (allocFailS b8 1)) false), some (didByEv b9 1 none true),
  some (didByEv b10 1 (some (shareS b10 1)) false), some (didByEv b11 1 (some (keepS b11 1)) false),
  some (didByEv b12 0 (some (loadS b12 0)) false)]

variable {ds : List DeclLine} {h : Hw} (B : Buff ds h)
include B

/-- What a context of the program needs to go on at the line `k`. -/
def Buff.At (_ : Buff ds h) (u : CSys) (c : Ctx) (k : Nat) : Prop :=
  (stage.decl (refText ds buffText)).outside c = false ∧
    u.ref.started c = true ∧ u.ref.ended c = false ∧ (u.ctl c).ctl = [] ∧ (u.ctl c).pc = k

theorem Buff.goes {u v : CSys} {c : Ctx} {k : Nat} {i : Instr} {r : Option Step} {l : Ctl} {es : List (Option CEv)}
    (a : B.At u c k) (h4 : refInstr 27 buffText k = some i)
    (h5 : Exec h u.ref c (u.ctl c) 1 (u.ref.clockTicks h.isolated c) i r l)
    (h6 : ∀ s, r = some s → KeptAt (stage.decl (refText ds buffText)) u.ref s)
    (h7 : TestRun ds buffText h (u.didBy c r l i.readsArrival) es v) :
    TestRun ds buffText h u (some (didByEv u c r i.readsArrival) :: es) v :=
  B.solo.goesBy B.plain c a.1 a.2.1 a.2.2.1 a.2.2.2.1 (by rw [a.2.2.2.2, B.len]; exact h4) h5 h6 h7

theorem kept_buff {u : CSys} (d : Decl) (h : u = b12 ∨ u = b13) : KeptAt d u.ref (loadS u 0) := by
  rcases h with rfl | rfl <;>
  exact kept_load (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
    (Nat.two_pow_pos 64) rfl

theorem kept_keep {u : CSys} {c : Ctx} (d : Decl) (h : u = b5 ∧ c = 0 ∨ u = b11 ∧ c = 1) :
    KeptAt d u.ref (keepS u c) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
        (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun

theorem Buff.first {es : List (Option CEv)} {v : CSys} (h' : TestRun ds buffText h b6 es v) :
    TestRun ds buffText h b0 (some (didByEv b0 0 none false) :: some (didByEv b1 0 (some (spawnS b1 0)) false) ::
      some (didByEv b2 0 (some (allocS b2 0)) false) :: some (didByEv b3 0 none true) ::
      some (didByEv b4 0 (some (shareS b4 0)) false) :: some (didByEv b5 0 (some (keepS b5 0)) false) :: es) v :=
  have r := B.solo.inside
  B.goes (u := b0) (k := 27) ⟨r, rfl, rfl, rfl, rfl⟩ rfl (.const ..) (stepMild rfl) <|
  B.goes (u := b1) (k := 28) ⟨r, rfl, rfl, rfl, rfl⟩ rfl (.spawn ..)
    (stepKept ⟨trivial, trivial, trivial, rfl, trivial, trivial, B.one⟩) <|
  B.goes (u := b2) (k := 29) ⟨r, rfl, rfl, rfl, rfl⟩ rfl
    (.allocS_none B.plain.pool _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => Nat.zero_mod _) (fun b cell hb => by cases hb)
      (fun cell hb => by cases hb) (Nat.le_of_ble_eq_true rfl) (fun b n hb => by cases hb))
    (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) <|
  B.goes (u := b3) (k := 30) ⟨r, rfl, rfl, rfl, rfl⟩ rfl (.pick ..) (stepMild rfl) <|
  B.goes (u := b4) (k := 31) ⟨r, rfl, rfl, rfl, rfl⟩ rfl (.share ..) (stepKept (kept_share (.head _) rfl rfl rfl)) <|
  B.goes (u := b5) (k := 32) ⟨r, rfl, rfl, rfl, rfl⟩ rfl (.store ..) (stepKept (kept_keep B _ (.inl ⟨rfl, rfl⟩))) h'

theorem Buff.second {es : List (Option CEv)} {v : CSys} (h' : TestRun ds buffText h b13 es v) :
    TestRun ds buffText h b6 (some (didByEv b6 1 none false) :: some (didByEv b7 1 (some (spawnFailS b7 1)) false) ::
      some (didByEv b8 1 (some (allocFailS b8 1)) false) :: some (didByEv b9 1 none true) ::
      some (didByEv b10 1 (some (shareS b10 1)) false) :: some (didByEv b11 1 (some (keepS b11 1)) false) ::
      some (didByEv b12 0 (some (loadS b12 0)) false) :: es) v :=
  B.goes (u := b6) (k := 27) ⟨B.one, rfl, rfl, rfl, rfl⟩ rfl (.const ..) (stepMild rfl) <|
  B.goes (u := b7) (k := 28) ⟨B.one, rfl, rfl, rfl, rfl⟩ rfl (.spawnFail ..)
    (stepKept ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) <|
  B.goes (u := b8) (k := 29) ⟨B.one, rfl, rfl, rfl, rfl⟩ rfl (.allocSFail_none B.plain.pool ..)
    (stepKept ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) <|
  B.goes (u := b9) (k := 30) ⟨B.one, rfl, rfl, rfl, rfl⟩ rfl (.pick ..) (stepMild rfl) <|
  B.goes (u := b10) (k := 31) ⟨B.one, rfl, rfl, rfl, rfl⟩ rfl (.share ..)
    (stepKept (kept_share (.head _) rfl rfl rfl)) <|
  B.goes (u := b11) (k := 32) ⟨B.one, rfl, rfl, rfl, rfl⟩ rfl (.store ..)
    (stepKept (kept_keep B _ (.inr ⟨rfl, rfl⟩))) <|
  B.goes (u := b12) (k := 33) ⟨B.solo.inside, rfl, rfl, rfl, rfl⟩ rfl (.load ..)
    (stepKept (kept_buff B _ (.inl rfl))) h'

theorem Buff.runs {es : List (Option CEv)} {v : CSys} (h' : TestRun ds buffText h b13 es v) :
    TestRun ds buffText h (beginAt ds) (buffRun ++ es) v := by
  have h0 : beginAt ds = b0 := by unfold beginAt b0; rw [B.cold, B.len]
  rw [h0]
  exact B.first (B.second h')

end Gabbro.Core.Lang.M0a
