module

public import Core.Lang.M0a.Proofs.Image.Cast.Runs
public import Core.Lang.M0a.Proofs.Image.Cast.Start
public import Core.Lang.M0a.Proofs.Image.Cast.Names
public import Core.Lang.M0a.Proofs.Image.Cast.Sizes
public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Lang.M0a.Proofs.A.Rig

/-
  An accepted program that starts contexts as the images of its contexts (`Prog.cast`): what it needs holds of the
  image of its text (`Prog.Ok.cast`), under every host and on every machine its text admits.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (Sites)

variable {p : Prog} {Q : Nat → Role → Prop} {X : KExpr → Prop}

theorem points_typed {k : KCode} (h : Typed Q X .no k) : ∀ {a : KCode}, a.Points → Typed Q X .no (a.app k)
  | .done, _ => h
  | .atom (.more (.mark _) _) _, ha | .atom (.more (.require _) _) _, ha =>
    ⟨.no, ⟨rfl, rfl, trivial⟩, points_typed h ha.2⟩

/-- The roles of the registers of a context without locks: none is loose. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.roles (p : Prog) (c : Ctx) :
    ∃ ro, (p.Lockless → By ro .no (p.codeOf c)) ∧ ∀ r, ro r ≠ .loose := by
  by_cases hl : p.Lockless
  swap
  · exact ⟨fun _ => .num, fun h => absurd h hl, fun _ => nofun⟩
  obtain ⟨ro, hro, h1⟩ := typed_low p.number (p.bodyOf c) (hl.body c) [] 0 (fun _ => .num) nofun ⟨rfl, nofun⟩
  obtain ⟨a, ⟨ha, -⟩, h⟩ := p.codeOf_none hl.locks c
  refine ⟨ro, fun _ => ?_, hro.2 fun _ => nofun⟩
  rw [h, Prog.linesOf, p.base_none hl.locks]
  exact points_typed (Typed.app (t := .atom .stop .done) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ h1) ha

/-- What the lines of context `c` know of the others. -/
def _root_.Gabbro.Core.Lang.M0a.Prog.yardOf (p : Prog) (c : Ctx) : Yard :=
  if c = 0 then p.code.yard else (p.codeOf c).yardAt 0

/-- The image of context `c`. -/
def _root_.Gabbro.Core.Lang.M0a.Prog.part (p : Prog) (c : Ctx) : Img where
  code l := (srules.code p.text)[l]?
  own := (p.codeOf c).slots
  size := (p.codeOf c).sizeReg
  waits := ∃ m, KLine.atom (.take m m) ∈ (p.codeOf c).lines
  base := if c = 0 then ownWord else p.spread (c - p.firstStarted)
  top := p.spread p.crew.length
  marked := if c = 0 then p.code.words else (p.codeOf c).slots
  yard := some (p.yardOf c)

/-- The plan of its registers. -/
noncomputable def _root_.Gabbro.Core.Lang.M0a.Prog.planOf (p : Prog) (c : Ctx) : Plan (p.part c) where
  regs := (p.codeOf c).regCount
  role := (p.roles c).choose
  tmp := (p.codeOf c).tmp
  deep := (p.codeOf c).depth
  fits := fun r hr i hi => by
    have := cellOf_slot hi
    show i < (p.codeOf c).regCount - 5
    omega
  room := Nat.le_refl _
  waits := fun r _ h => absurd h ((p.roles c).choose_spec.2 r)

/-- A program as the images of its contexts. -/
noncomputable def _root_.Gabbro.Core.Lang.M0a.Prog.cast (p : Prog) : Cast where
  img := p.part
  plan := p.planOf
  memory := p.roomAt
  tree := p.codeOf
  mem c := c ∈ p.contexts
  entry c := if c = 0 then 0 else p.code.mainImage.length + workerRoom * (c - p.firstStarted)
  kid c := ownWord + (p.code.slots + (c - p.firstStarted))
  yard := p.yardOf
  top := p.spread p.crew.length
  locks := []
  takes _ := []
  latch _ := 0

/-- No bytes lie at a lock: the program has none. -/
def noSites : Sites where
  tail := id
  node _ _ := False
  keeps _ _ := False
  rank := id
  tail_one _ _ h := h
  node_one _ _ _ h := h.elim
  node_tail _ _ h := h
  keeps_one _ _ _ h := h.elim
  keeps_tail _ _ _ h := h.elim
  keeps_node _ _ _ _ h := h.elim

theorem plan_typed_of (hl : p.Lockless) (c : Ctx) : Typed (p.planOf c).Is (p.planOf c).Reads .no (p.codeOf c) := by
  have h := (p.roles c).choose_spec.1 hl
  exact Typed.mono (N := (p.codeOf c).regCount) (fun r hr ρ hρ he => ⟨hr, he, fun h => absurd h hρ⟩)
    (fun r e hl hi hx => ⟨fun x hx' => ⟨hi x hx', hx x hx', nofun⟩, expr_depth hl⟩)
    (fun a s w hl ha _ he => ⟨ha, he, fun _ => sizeReg_line hl h.sizes⟩) (inside_count _) h

theorem code_closes (p : Prog) (c : Ctx) : Closes (p.codeOf c) := by
  rw [p.codeOf_eq]
  exact closes_app _ (closes_app (.atom .stop .done) (Or.inl rfl) _) _

/-- The numbers of a context another one starts. -/
theorem place_of (p : Prog) (i : Nat) : p.firstStarted + i - p.firstStarted = i := Nat.add_sub_cancel_left _ _

theorem part_base (p : Prog) (i : Nat) : (p.part (p.firstStarted + i)).base = p.spread i := by
  show (if _ then _ else _) = _
  rw [if_neg (p.started_ne i), place_of]

theorem cast_entry (p : Prog) (i : Nat) :
    p.cast.entry (p.firstStarted + i) = p.code.mainImage.length + workerRoom * i := by
  show (if _ then _ else _) = _
  rw [if_neg (p.started_ne i), place_of]

theorem cast_kid (p : Prog) (i : Nat) : p.cast.kid (p.firstStarted + i) = ownWord + (p.code.slots + i) := by
  show ownWord + (p.code.slots + (p.firstStarted + i - p.firstStarted)) = _
  rw [place_of]

theorem part_own (p : Prog) : (p.part 0).own = p.code.slots := congrArg KCode.slots p.codeOf_zero

theorem base_words : 8 * ownWord = ownBase := by
  rw [ownWord, ownBase]
  exact Nat.eq_of_beq_eq_true rfl

/-- Two pieces of code, one behind the other. -/
theorem stand_two {I : Img} {a : Nat} {c d : SCode} (h : ∀ (j : Nat) x, (c ++ d)[j]? = some x → I.code (a + j) = some
    x) :
    Stand I a c ∧ Stand I (a + c.length) d := AllAt.append.mp (AllAt.of_get h)

theorem place_prologue (a n : Nat) :
    place a (prologueAt (.movRR .rbp .rsp) n) = prologueAt (.movRR .rbp .rsp) n := by
  rw [prologueAt]
  split <;> rfl

theorem first_plain (n : Nat) : ∀ b m, Due.first n ≠ .gone b m := fun b m => by
  rw [Due.first]
  split <;> exact nofun

variable (hp : p.Ok) (bare : p.locks = []) (hc : p.crew ≠ [])

include hp in
theorem worker_small {i : Nat} {b : Body} (hb : p.crew[i]? = some b) :
    (p.part (p.firstStarted + i)).own ≤ workerWords := by
  show (p.codeOf _).slots ≤ _
  rw [p.codeOf_started hb]
  exact (hp.fitsWorker (List.mem_of_getElem? hb)).2

include hp bare in
theorem top_low : 8 * p.spread p.crew.length ≤ 2 ^ 41 := by
  rw [p.spread_bytes]
  exact (hp.spread_top bare)

include hp bare hc in
/-- A start and a wait find where the context they name is. -/
theorem named_of {i x : Nat} (hi : i < p.crew.length) (hx : p.code.litOf x = p.firstStarted + i) :
    p.cast.Named (p.firstStarted + i) x := by
  have h0 : p.yardOf 0 = p.code.yard := if_pos rfl
  have h1 : p.code.place (p.code.litOf x) = i := by
    rw [hx, KCode.place, hp.fixed.1]
    cases hl : p.crew.length with
    | zero => rw [hl] at hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n =>
      rw [List.range_succ_eq_map]
      exact place_of p i
  refine ⟨p.mem_contexts.mpr (.inr ⟨i, _, List.getElem?_eq_getElem hi, rfl⟩), p.started_ne i, ?_, ?_, ?_, ?_, ?_⟩
  · show (p.yardOf 0).ctx x = _
    rw [h0]
    exact hx
  · show (p.yardOf 0).entry x = _
    rw [h0, cast_entry, ← main_length]
    show _ + workerRoom * p.code.place (p.code.litOf x) = _
    rw [h1]
  · show (p.yardOf 0).stack x = 8 * (p.part _).base
    rw [h0, part_base, p.spread_bytes, base_words]
    show _ + 8 * workerWords * p.code.place (p.code.litOf x) = _
    rw [h1, Nat.add_assoc]
  · show (p.yardOf 0).base + (p.yardOf 0).kid x = _
    rw [h0, cast_kid]
    show ownBase / 8 + (p.code.slots + p.code.place (p.code.litOf x)) = _
    rw [h1, ← base_words, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
  · show (p.yardOf 0).kid x < _
    rw [h0]
    show p.code.slots + p.code.place (p.code.litOf x) < _
    rw [h1]
    have h2 := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_left _ _) hp.counted.1)
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (hp.words_main bare).1 h2) ?_
    rw [textLimit]
    exact Nat.le_of_ble_eq_true rfl

end Gabbro.Core.Lang.M0a.OnS
