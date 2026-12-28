module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Leak
public import Core.Lang.M0a.Proofs.Refuted.ListB4
public import Core.Trusted.Proofs.Code.Faithful

/-
  A refused text that shows a secret: it makes a cell of label `1`, shares it with an outside party of clearance `1`,
  which writes it, and reads it in the domain of level `0`. What the party writes is no public input, so noninterference
  at level `0` is refuted on machine A and on machine B, on every hardware on which an instruction takes one unit and
  only a division may move a timing cell.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB

/-- An outside party that may know secrets of label `1`. -/
def spyHead : List DeclLine := fullHead [.budget 0 0, .outside 1 1, .row 32]

/-- The secret cell, handed to that party, read, and a division after it. -/
def spyText : List Stmt := [.const (.num 1) 1, .allocS (.num 0) (.num 2) (.num 1) 1 0 0 false,
  .share (.num 0) (.num 1), .load (.num 3) (.num 0) (.num 4) .na 0 1, .arith .div (.num 5) (.num 4) (.num 1), .stop]

/-- The number the party writes. -/
def spyEvent : Event :=
  { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1, ty := 0 }

/-- Hardware on which an instruction takes one unit, one timing cell for each domain, and only a division moves one. -/
structure SpyHw (h : Hw) : Prop where
  dur : h.dur = fun _ _ _ => 1
  cell : h.timingCell = fun d => d
  touch : ∀ w i t, (∀ o r a b, i ≠ .arith o r a b) → h.touch w i t = 0
  page : h.pageWords = 512
  shut : Shut h
  pool : h.pool = none

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- An instruction that is no division before the rest of the run. -/
theorem Solo.spies (S : Solo ds ss) (hh : SpyHw h) {u v : CSys} {i : Instr} {r : Option Step} {l : Ctl}
    {es : List (Option CEv)}
    (h1 : u.ref.started 0 = true) (h2 : u.ref.ended 0 = false) (h3 : (u.ctl 0).ctl = [])
    (h4 : refInstr ds.length ss (u.ctl 0).pc = some i)
    (h5 : Exec h u.ref 0 (u.ctl 0) 1 (u.ref.clockTicks h.isolated 0) i r l)
    (h6 : ∀ s, r = some s → KeptAt (stage.decl (refText ds ss)) u.ref s) (h0 : ∀ o r a b, i ≠ .arith o r a b)
    (h7 : TestRun ds ss h (u.did r l i.readsArrival) es v) :
    TestRun ds ss h u (some (didEv u r i.readsArrival) :: es) v := by
  have h8 : (u.ctl 0).atJoin (stage.code (refText ds ss)) = u.ctl 0 := by
    unfold Ctl.atJoin
    rw [h3]
    exact congrArg (fun k => { u.ctl 0 with ctl := k }) h3.symm
  have h9 := CStep.act (code := stage.code (refText ds ss)) (decl := stage.decl (refText ds ss)) (hw := h) (u := u)
    (c := 0) (i := i) (r := r) (l := l) (fun hf => by rw [hf 0 h1 S.inside] at h2; cases h2) S.inside h1 h2
    ((S.instr _).trans h4)
  rw [h8, hh.dur, hh.cell, hh.touch _ _ _ h0] at h9
  refine ⟨.cons _ (h9 h5) h7.run, ?_⟩
  cases r with
  | none => exact ⟨kept_mild rfl, kept_mild rfl, h7.kept⟩
  | some s => exact ⟨h6 s rfl, kept_mild rfl, kept_mild rfl, h7.kept⟩

/-- A load of a whole word through a handle that is held. -/
theorem kept_load {d : Decl} {s : State} {c dur : Nat} {via : Cap} {l ty lb : Nat} {o : Order} {cell : Ref.Cell}
    (h1 : via ∈ s.held c) (h2 : s.cells via.loc = some cell) (h3 : cell.state = .live) (h4 : via.gen = cell.gen)
    (h5 : via.write = true) (h6 : cell.kind ≠ .key) (h7 : cell.exec = false) (h8 : via.loc ≤ l)
    (h9 : cell.layout (l - via.loc) = some (ty, 1)) (h10 : l < via.loc + cell.size)
    (h11 : l - via.loc + 1 ≤ cell.size) (h12 : l < 2 ^ 64) (h13 : s.aliases = []) :
    KeptAt d s (.access c via ⟨c, .read, l, o, s.word l, readsFrom s l, 1, ty, lb, {}, none, none⟩ none dur) := by
  have K := kept_access (d := d) (dur := dur) (ev := ⟨c, .read, l, o, s.word l, none, 1, ty, lb, {}, none, none⟩)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 rfl rfl rfl fun _ => rfl
  exact ⟨K.memory, K.current, K.crypto, K.confined, K.turn, faithfulAt_read (fun _ => rfl) nofun, K.inside⟩

/-- No public input, but for a write of the party `1`; no crash, no change of a domain, no end of a cell; and a new cell
    has the label `1`. -/
def spyLoud : Axiomatic.Ev → Bool
  | .recv .. | .crash | .crashWarm | .fault .. | .ctEq .. | .free .. | .quarantine .. | .revoke .. | .spawn ..
  | .switchDomain .. => true
  | .access _ e _ _ => e.ctx != 0 && (e.ctx != 1 || e.loc != 0)
  | .alloc c _ _ _ _ l .. | .allocFresh c _ _ _ _ l .. => c != 0 || l != 1
  | .grant c .. | .share c .. => c != 0
  | _ => false

/-- A write of the party. -/
def isOuter : Axiomatic.Ev → Bool
  | .access _ e _ _ => e.ctx == 1
  | _ => false

/-- What the run of the text up to the read leaves, and what it shows with the steps `tl` behind it. -/
structure Spied (h : Hw) (es tl : List (Option CEv)) (u : CSys) : Prop where
  run : TestRun spyHead spyText h (beginAt spyHead) es u
  pc : (u.ctl 0).pc = spyHead.length + 4
  reg : (u.ctl 0).reg 3 = 1 ∧ (u.ctl 0).lab 3 = 1
  alive : u.ref.started 0 = true ∧ u.ref.ended 0 = false
  low : (readRun (State.empty (fun _ => 0) (durableIn spyHead)) [] (emitted CEv.emit (es ++ tl))).any spyLoud = false
  before :
    ((readRun (State.empty (fun _ => 0) (durableIn spyHead)) [] (emitted CEv.emit (es ++ tl))).take 8).any isOuter =
      false
  after :
    ((readRun (State.empty (fun _ => 0) (durableIn spyHead)) [] (emitted CEv.emit (es ++ tl))).drop 9).any isOuter =
      false
  made : ∃ o p d ly q, (readOf spyHead (es ++ tl)).event 2 = some (.alloc 0 0 1 0 o 1 .data p d ly q)
  seen : ∃ hd e a d, (readOf spyHead (es ++ tl)).event 9 = some (.access hd e a d) ∧ e.ctx = 0 ∧ e.kind = .read ∧
    e.loc = 0 ∧ e.value = 1
  long : 9 < (readOf spyHead (es ++ tl)).size
  confined : Axiomatic.Confined (readOf spyHead (es ++ tl)) ∧ Axiomatic.SharesConfined (readOf spyHead (es ++ tl))

/-- Nothing, or one transient run. -/
def AtMostSpec (tl : List (Option CEv)) : Prop :=
  tl = [] ∨ ∃ pc n cell w sc ds, tl = [some (.spec 0 pc n cell w sc ds)]

/-- The run up to the read, with nothing or one transient run behind it. -/
theorem spied (S : Solo spyHead spyText) (hh : SpyHw h) : ∃ es u, ∀ tl, AtMostSpec tl → Spied h es tl u := by
  suffices h1 : ∃ es u, TestRun spyHead spyText h (beginAt spyHead) es u ∧
      ∀ tl, AtMostSpec tl → TestRun spyHead spyText h (beginAt spyHead) es u → Spied h es tl u from
    let ⟨es, u, h2, h3⟩ := h1
    ⟨es, u, fun tl ht => h3 tl ht h2⟩
  refine ⟨_, _, S.spies hh rfl rfl rfl rfl (.const ..) (stepMild rfl) nofun <|
      S.spies hh rfl rfl rfl rfl
        (.allocS_none hh.pool _ _ _ _ _ _ _ _ 0 Nat.one_pos (fun _ _ => Nat.zero_mod _) nofun nofun
          (Nat.le_of_ble_eq_true rfl) nofun)
        (stepKept (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1))) nofun <|
      S.spies hh rfl rfl rfl rfl (.share ..)
        (stepKept ⟨⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial, ⟨.head _, _, rfl, rfl, rfl⟩, trivial, trivial,
          trivial⟩) nofun <|
      .env (r := .access 1 ⟨0, 0, true⟩ spyEvent none 0)
        ⟨by unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl, fun _ => hh.shut.coherent,
          fun _ => open_reach rfl rfl rfl rfl nofun rfl rfl hh.page (by omega) rfl rfl rfl,
          rfl, .inl rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl,
          Nat.one_lt_two_pow nofun, nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
        (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun) <|
      S.spies hh rfl rfl rfl rfl (.load ..)
        (stepKept (kept_load (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
          (Nat.two_pow_pos 64) rfl)) nofun (.done _),
    fun tl ht hr => ?_⟩
  rcases ht with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;>
  exact ⟨hr, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_of_ble_eq_true rfl, fun _ _ _ _ _ _ he => (by cases noEv (p := fun e => e matches .grant ..) rfl he),
    fun i c d hd shp he => by
        have hi : i = 5 := by
          rcases Nat.lt_trichotomy i 5 with h1 | h1 | h1
          · match i, he with
            | 0, he | 1, he | 2, he | 3, he | 4, he => cases he
          · exact h1
          · cases noEvAfter (p := isPass) (w := 5) rfl h1 he
        subst hi
        cases he
        exact ⟨holds_made (s := 2) (by omega) rfl rfl rfl rfl rfl,
          live_made (s := 2) (by omega) rfl rfl rfl rfl rfl rfl⟩⟩

end Gabbro.Core.Lang.M0a
