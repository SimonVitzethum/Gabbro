module

public import Core.Lang.M0a.Proofs.Image.Cast.Runs
public import Core.Lang.M0a.Proofs.Image.Cast.Start
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Names
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Sizes
public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Lang.M0a.Proofs.A.Rig

/-
  An accepted program that starts contexts as the images of its contexts (`Prog.cast`): the roles of its registers
  (`Prog.Ok.roles`), where the private memory of each context lies (`Prog.baseOf`), what its lines know of the others
  (`Prog.yardOf`), and where the words of its locks are (`Prog.latchAt`). The handle register of a lock holds no address
  on this machine, so it has the role of a number.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

/-- The registers of the names begin behind the handle registers of the locks. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.lock_base (p : Prog) : p.locks.length + 1 ≤ max 1 p.base := by
  rw [Prog.base]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact Nat.le_max_left 1 0
  · exact (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 1 ≤ 4) _).trans (Nat.le_max_right _ _)

/-- The roles of the registers of a context: none is loose, and those before the names hold numbers. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.Ok.roles (hp : p.Ok) (c : Ctx) :
    ∃ ro, By ro .no (p.codeOf c) ∧ (∀ r, ro r ≠ .loose) ∧ ∀ r, r < max 1 p.base → ro r = .num := by
  obtain ⟨ro, hro, h1⟩ := typed_names (p.numberAt c) (p.bodyOf c) (hp.names_at c) [] p.base (fun _ => .num)
    ⟨nofun, p.lock_base⟩ ⟨rfl, nofun⟩
  refine ⟨ro, ?_, hro.2 fun _ => nofun, hro.1⟩
  have h2 : By ro .no (p.linesOf (p.numberAt c) (p.bodyOf c)) :=
    Typed.app (t := .atom .stop .done) ⟨.no, ⟨rfl, rfl⟩, rfl⟩ h1
  have h3 : p.locks ≠ [] → ∀ i, i < 3 → ro (p.locks.length + 1 + i) = .num := fun h i hi => hro.1 _ (by
    rw [Prog.base, if_neg fun h1 => h (List.isEmpty_iff.mp h1), Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hi 1) _) (Nat.le_max_right _ _))
  by_cases h0 : c = 0
  · subst h0
    rw [p.numberAt_zero, p.bodyOf_zero] at h2
    rw [p.codeOf_zero, Prog.code]
    refine openLines_by ?_ _ _
    by_cases h : p.locks = []
    · rw [Prog.places_none h]
      exact h2
    · exact placeAll_by (h3 h 0 (Nat.succ_pos _)) (h3 h 1 (Nat.succ_lt_succ (Nat.succ_pos _)))
        (h3 h 2 (Nat.lt_succ_self _)) h2 _ _
  · rw [Prog.numberAt, if_neg h0] at h2
    rw [Prog.codeOf, if_neg h0, Prog.crewCode]
    have h4 := requireAll_by h2 ((List.range p.statics.length).map (· + 1))
    by_cases h : p.locks = []
    · rw [p.gifts_none h]
      exact h4
    · exact pickLines_by (h3 h 0 (Nat.succ_pos _)) h4 _

/-- The first word of the private memory of context `c`. -/
def _root_.Gabbro.Core.Lang.M0a.Prog.baseOf (p : Prog) (c : Ctx) : Nat :=
  if c = 0 then lockWord p.code.latchEnd else p.spread (c - p.firstStarted)

/-- What the lines of context `c` know of the others. -/
def _root_.Gabbro.Core.Lang.M0a.Prog.yardOf (p : Prog) (c : Ctx) : Yard :=
  { (p.codeOf c).yardAt (if c = 0 then (p.code.mainWith (p.code.yardAt 0)).length else 0) with base := p.baseOf c }

/-- The image of context `c`. -/
def _root_.Gabbro.Core.Lang.M0a.Prog.part (p : Prog) (c : Ctx) : Img where
  code l := (srules.code p.text)[l]?
  own := (p.codeOf c).slots
  size := (p.codeOf c).sizeReg
  waits := ∃ m, KLine.atom (.take m m) ∈ (p.codeOf c).lines
  base := p.baseOf c
  top := p.spread p.crew.length
  marked := (p.codeOf c).marked
  yard := some (p.yardOf c)

theorem base_words : 8 * ownWord = ownBase := by
  rw [ownWord, ownBase]
  exact Nat.eq_of_beq_eq_true rfl

theorem lockWord_eq (l : Nat) : lockWord l = ownWord + 3 * l := by
  rw [lockWord, ← base_words, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]

theorem base_zero (p : Prog) : p.baseOf 0 = lockWord p.code.latchEnd := if_pos rfl

/-- The numbers of a context another one starts. -/
theorem place_of (p : Prog) (i : Nat) : p.firstStarted + i - p.firstStarted = i := Nat.add_sub_cancel_left _ _

theorem base_started (p : Prog) (i : Nat) : p.baseOf (p.firstStarted + i) = p.spread i := by
  rw [Prog.baseOf, if_neg (p.started_ne i), place_of]

theorem yard_zero (p : Prog) : p.yardOf 0 = p.code.yard := by
  rw [Prog.yardOf, if_pos rfl, p.codeOf_zero, base_zero]
  rfl

theorem yard_started (p : Prog) (i : Nat) : p.yardOf (p.firstStarted + i) =
    { (p.codeOf (p.firstStarted + i)).yardAt 0 with base := p.baseOf (p.firstStarted + i) } := by
  rw [Prog.yardOf, if_neg (p.started_ne i)]

/-- The register is the handle of a lock the lines of the context name. -/
theorem cell_part {c : Ctx} {a x : Nat} (h : (p.part c).cell a = some x) :
    0 < a ∧ a < (p.codeOf c).latchEnd ∧ x = lockWord a + 2 := by
  replace h : (if 0 < a ∧ a < (p.codeOf c).latchEnd then some (lockWord a + 2) else none) = some x := h
  split at h
  · rename_i h1
    cases h
    exact ⟨h1.1, h1.2, rfl⟩
  · cases h

theorem part_cell {c : Ctx} {a : Nat} (h0 : 0 < a) (h : a < (p.codeOf c).latchEnd) :
    (p.part c).cell a = some (lockWord a + 2) := if_pos ⟨h0, h⟩

/-- The words of the locks lie before the private memory of every context. -/
theorem base_after (p : Prog) (c : Ctx) : ownWord + 3 * p.code.latchEnd ≤ p.baseOf c := by
  rw [Prog.baseOf]
  split
  · exact Nat.le_of_eq (lockWord_eq _).symm
  · refine Nat.le_trans (Nat.add_le_add_left ?_ _) (p.room_spread _)
    exact Nat.le_add_right _ _

theorem top_after (p : Prog) (i : Nat) : ownWord + 3 * p.code.latchEnd ≤ p.spread i :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (p.room_spread _)

/-- A lock a context names is one context `0` names. -/
theorem lock_in (hp : p.Ok) {c : Ctx} {a : Nat} (h0 : 0 < a) (h : a < (p.codeOf c).latchEnd) :
    a < p.code.latchEnd ∧ a < max 1 p.base := by
  have h1 := Nat.lt_of_lt_of_le h (hp.latchEnd_short c)
  refine ⟨Nat.lt_of_lt_of_le h1 (Prog.latchEnd_main fun hl => ?_), Nat.lt_of_lt_of_le h1 p.lock_base⟩
  rw [hl] at h1
  exact Nat.not_lt_of_le h0 h1

/-- The plan of its registers. -/
noncomputable def _root_.Gabbro.Core.Lang.M0a.Prog.planOf (p : Prog) (hp : p.Ok) (c : Ctx) : Plan (p.part c) where
  regs := (p.codeOf c).regCount
  role := (hp.roles c).choose
  tmp := (p.codeOf c).tmp
  deep := (p.codeOf c).depth
  fits := fun r hr i hi => by
    have := cellOf_slot hi
    show i < (p.codeOf c).regCount - 5
    omega
  room := Nat.le_refl _
  waits := fun r _ h => absurd h ((hp.roles c).choose_spec.2.1 r)
  cells := fun a x h => by
    obtain ⟨h1, h2, rfl⟩ := cell_part h
    obtain ⟨h3, h4⟩ := lock_in hp h1 h2
    have h5 : lockWord a + 2 < ownWord + 3 * p.code.latchEnd := by
      rw [lockWord_eq, Nat.add_assoc]
      exact Nat.add_lt_add_left (times_lt h3 (Nat.lt_succ_self 2)) _
    refine ⟨fun h6 => ?_, ?_, Nat.lt_of_lt_of_le h5 (top_after p _), .inl (Nat.lt_of_lt_of_le h5 (base_after p c))⟩
    · cases ((hp.roles c).choose_spec.2.2 a h4).symm.trans h6
    · rw [lockWord_eq, Nat.add_assoc]
      exact Nat.le_add_right _ _
  split := fun a b x h h' => by
    obtain ⟨_, _, h1⟩ := cell_part h
    obtain ⟨_, _, h2⟩ := cell_part h'
    rw [lockWord_eq] at h1 h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 2) (Nat.add_left_cancel (Nat.add_right_cancel (h1.symm.trans h2)))

/-- Where the words of the locks are: those of a lock itself before all private memory, those of a context for it in the
    private memory of the context. -/
def _root_.Gabbro.Core.Lang.M0a.Prog.latchAt (p : Prog) : Latch → Nat
  | .tail l => lockWord l
  | .free l => lockWord l + 1
  | .node c l => p.baseOf c + ((p.codeOf c).words + 2 * l)
  | .before c l => p.baseOf c + ((p.codeOf c).words + 2 * l + 1)
  | .first c l => p.baseOf c + ((p.codeOf c).marked + l)
  | .cell l => lockWord l + 2

/-- A program as the images of its contexts. -/
noncomputable def _root_.Gabbro.Core.Lang.M0a.Prog.cast (p : Prog) (hp : p.Ok) : Cast where
  img := p.part
  plan := p.planOf hp
  memory c := roomWith (p.roomAt c) (p.numberAt c)
  tree := p.codeOf
  mem c := c ∈ p.contexts
  entry c := if c = 0 then 0 else p.code.mainImage.length + workerRoom * (c - p.firstStarted)
  kid c := p.baseOf 0 + (p.code.slots + (c - p.firstStarted))
  yard := p.yardOf
  top := p.spread p.crew.length
  locks := List.range p.code.latchEnd
  takes c := (p.codeOf c).takes
  latch := p.latchAt
  gifts := p.giftsTo

theorem plan_typed_of (hp : p.Ok) (c : Ctx) : Typed (p.planOf hp c).Is (p.planOf hp c).Reads .no (p.codeOf c) := by
  have h := (hp.roles c).choose_spec.1
  exact Typed.mono (N := (p.codeOf c).regCount) (fun r hr ρ hρ he => ⟨hr, he, fun h => absurd h hρ⟩)
    (fun r e hl hi hx => ⟨fun x hx' => ⟨hi x hx', hx x hx', nofun⟩, expr_depth hl⟩)
    (fun a s w hl ha _ he => ⟨ha, he, fun _ => sizeReg_line hl h.sizes⟩) (inside_count _) h

theorem code_closes (p : Prog) (c : Ctx) : Closes (p.codeOf c) := by
  rw [p.codeOf_eq]
  exact closes_app _ (closes_app (.atom .stop .done) (Or.inl rfl) _) _

theorem cast_entry (hp : p.Ok) (i : Nat) :
    (p.cast hp).entry (p.firstStarted + i) = p.code.mainImage.length + workerRoom * i := by
  show (if _ then _ else _) = _
  rw [if_neg (p.started_ne i), place_of]

theorem cast_kid (hp : p.Ok) (i : Nat) : (p.cast hp).kid (p.firstStarted + i) = p.baseOf 0 + (p.code.slots + i) := by
  show _ + (p.code.slots + (p.firstStarted + i - p.firstStarted)) = _
  rw [place_of]

theorem first_plain (n : Nat) : ∀ b m, Due.first n ≠ .gone b m := fun b m => by
  rw [Due.first]
  split <;> exact nofun

variable (hp : p.Ok)

include hp in
theorem top_low : 8 * p.spread p.crew.length ≤ 2 ^ 41 := by
  rw [p.spread_bytes]
  exact hp.spread_top

include hp in
/-- The private memory of context 0 lies before that of each other one. -/
theorem main_before (i : Nat) : p.baseOf 0 + p.code.filled ≤ p.spread i := by
  rw [base_zero, lockWord_eq, Nat.add_assoc]
  exact p.room_spread i

include hp in
/-- Every context has room for the words it begins with. -/
theorem worker_before {i : Nat} (hi : i < p.crew.length) {j : Nat} (hj : i < j) :
    p.baseOf (p.firstStarted + i) + (p.codeOf (p.firstStarted + i)).filled ≤ p.spread j := by
  have hb := List.getElem?_eq_getElem hi
  rw [base_started, p.codeOf_started hb]
  exact (Nat.add_le_add_left (hp.fitsWorker (List.mem_of_getElem? hb)).2 _).trans (p.spread_mono hj)

include hp in
theorem part_top {c : Ctx} (h : c ∈ p.contexts) : p.baseOf c + (p.codeOf c).filled ≤ p.spread p.crew.length := by
  rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb, rfl⟩
  · rw [p.codeOf_zero]
    exact main_before hp _
  · have hi := (List.getElem?_eq_some_iff.mp hb).1
    exact worker_before hp hi hi

include hp in
/-- The words of two contexts are apart. -/
theorem filled_apart {c d : Ctx} (h : c ∈ p.contexts) (h' : d ∈ p.contexts) (hn : c ≠ d) :
    p.baseOf c + (p.codeOf c).filled ≤ p.baseOf d ∨ p.baseOf d + (p.codeOf d).filled ≤ p.baseOf c := by
  have main : ∀ i, p.baseOf 0 + (p.codeOf 0).filled ≤ p.baseOf (p.firstStarted + i) := fun i => by
    rw [p.codeOf_zero, base_started]
    exact main_before hp i
  have two : ∀ {i j b}, p.crew[i]? = some b → i < j →
      p.baseOf (p.firstStarted + i) + (p.codeOf (p.firstStarted + i)).filled ≤ p.baseOf (p.firstStarted + j) := by
    intro i j b hb hij
    rw [base_started p j]
    exact worker_before hp (List.getElem?_eq_some_iff.mp hb).1 hij
  rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb, rfl⟩ <;> rcases p.mem_contexts.mp h' with rfl | ⟨j, b', hb', rfl⟩
  · exact absurd rfl hn
  · exact .inl (main j)
  · exact .inr (main i)
  · rcases Nat.lt_trichotomy i j with h1 | rfl | h1
    · exact .inl (two hb h1)
    · exact absurd rfl hn
    · exact .inr (two hb' h1)

include hp in
/-- A start and a wait find where the context they name is. -/
theorem named_of {i x : Nat} (hi : i < p.crew.length) (hx : p.code.litOf x = p.firstStarted + i) :
    (p.cast hp).Named (p.firstStarted + i) x := by
  have h0 := yard_zero p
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
  · show (p.yardOf 0).stack x = 8 * p.baseOf _
    rw [h0, base_started, p.spread_bytes, base_words]
    show _ + 8 * workerWords * p.code.place (p.code.litOf x) = _
    rw [h1, Nat.add_assoc]
  · show (p.yardOf 0).base + (p.yardOf 0).kid x = _
    rw [cast_kid, base_zero, h0]
    show lockWord _ + (p.code.slots + p.code.place (p.code.litOf x)) = _
    rw [h1]
  · show (p.yardOf 0).kid x < _
    rw [h0]
    show p.code.slots + p.code.place (p.code.litOf x) < _
    rw [h1]
    have h2 := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_left _ _) hp.counted.1)
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hp.slots_main h2) ?_
    rw [textLimit]
    exact Nat.le_of_ble_eq_true rfl

end Gabbro.Core.Lang.M0a.OnS
