module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Legs
public import Core.Lang.M0a.Proofs.Image.Several.Text.Satisfiable
public import Core.Trusted.Proofs.Platform.S.Contract2

/-
  The premises of `Cast.legs` hold together where the lines take locks (`Cast_erfuellbar`): context 0 opens lock 0 and
  starts context 1, and the lines of both take the lock and give it back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites InWord imageOf holds_drop firmHw)

/-- *lock 0*, *unlock 0*, *stop*. -/
def takeText : KCode := .atom (.more (.lock 0 0) rfl) (.atom (.more (.unlock 0) rfl) (.atom .stop .done))

/-- The lines of context `c`: those of context 0 start context 1 first. -/
def pairTree (c : Nat) : KCode :=
  if c = 0 then .set 0 (.lit 1) (.atom (.more (.spawn 1 0 0) rfl) takeText) else takeText

/-- Where the words of the lock lie: 16 for what each context has, and the tail behind them. -/
def pairSpot : Latch → Nat
  | .tail _ => 64
  | .free _ => 2
  | .node c _ => 16 * c + 3
  | .before c _ => 16 * c + 4
  | .first c _ => 16 * c + 5
  | .cell _ => 6

def pairLatch (x : Latch) : Nat := ownWord + pairSpot x

/-- The instruction at which context 1 begins. -/
def pairEntry : Nat := 65

def pairYard (c : Nat) : Yard :=
  ⟨ownWord + 16 * c, fun _ => 1, fun _ => pairEntry, fun _ => 8 * (ownWord + 16 * 1), fun _ => 0, fun _ => ownWord + 64,
    fun _ => 3, fun _ => 4, fun _ => none, fun _ => 5⟩

/-- The first instructions of a context, and its lines at address `l`. -/
def pairCode (c l : Nat) : SCode :=
  prologueAt (if c = 0 then .movRI .rbp (8 * (ownWord + 16 * 0)) else .movRR .rbp .rsp) 0 ++
    (pairTree c).image (pairTree c).sizeReg ⟨(ownEnd 0).mark, some (pairYard c)⟩ (pairTree c).tmp l

def pairOpens : SCode := opensI (pairYard 0) (fun l => pairLatch (.free l)) [0]
def pairHomes (c : Nat) : SCode :=
  homesI (if c = 0 then .movRI .rbp (8 * (pairYard 0).base) else .movRR .rbp .rsp) (pairYard c) [0]

/-- The text of both contexts. -/
def pairText : SCode := (pairOpens ++ (pairHomes 0 ++ pairCode 0 28)) ++ (pairHomes 1 ++ pairCode 1 86)

def pairImg (c : Nat) : Img where
  code a := pairText[a]?
  own := 0
  size := (pairTree c).sizeReg
  waits := False
  base := ownWord + 16 * c
  top := ownWord + 128
  marked := 0
  yard := some (pairYard c)

theorem pair_tmp (c : Nat) : (pairTree c).tmp = 0 := by
  unfold pairTree
  split <;> rfl

def pairPlan (c : Nat) : Plan (pairImg c) where
  regs := 2
  role _ := .num
  tmp := (pairTree c).tmp
  deep := 0
  fits r h i h1 := by
    match r, h with
    | 0, _ => cases h1
    | 1, _ => cases h1
  room := Nat.le_of_eq (pair_tmp c)
  waits _ _ h := nomatch h
  cells _ _ h := nomatch h
  split _ _ _ h := nomatch h

/-- Two contexts and a lock both take. -/
def pairCast : Cast where
  img := pairImg
  plan := pairPlan
  memory _ := 0
  tree := pairTree
  mem c := c < 2
  entry c := if c = 0 then 0 else pairEntry
  kid _ := ownWord
  yard := pairYard
  top := ownWord + 128
  locks := [0]
  takes _ := [0]
  latch := pairLatch
  gifts _ := []

theorem pair_room : ownWord + 2 ^ 29 ≤ 2 ^ 44 := Nat.le_of_ble_eq_true rfl

theorem pair_top : ownWord + 128 ≤ 2 ^ 44 :=
  (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _).trans pair_room

theorem pair_small {n : Nat} (h : n < 128) : 8 * (ownWord + n) < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h _) (by decide : 0 < 8))
    ((Nat.mul_le_mul_left 8 pair_top).trans (Nat.le_of_ble_eq_true rfl))

theorem pair_apart {l n : Nat} (h : n < 64) : ownWord + 64 + l ≠ ownWord + n := fun h1 =>
  absurd (Nat.add_left_cancel ((Nat.add_assoc ..).symm.trans h1))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right 64 l)))

theorem pair_word {b n m : Nat} (h : InWord (ownWord + n) b) (h' : InWord (ownWord + m) b) : n = m :=
  Nat.add_left_cancel (S.Ledger.word_same h h')

/-- Lock 0 with its three nodes and its place. -/
def pairSites : Sites where
  tail l := ownWord + 64 + l
  node l w := l = 0 ∧ (w = ownWord + 2 ∨ w = ownWord + (16 * 0 + 5) ∨ w = ownWord + (16 * 1 + 5))
  keeps l b := l = 0 ∧ InWord (ownWord + 6) b
  rank _ := 0
  tail_one _ _ h := Nat.add_left_cancel h
  node_one _ _ _ h h' := h.1.trans h'.1.symm
  node_tail _ l' h := by
    obtain ⟨-, h | h | h⟩ := h <;> exact absurd h (pair_apart (by decide))
  keeps_one _ _ _ h h' := h.1.trans h'.1.symm
  keeps_tail _ _ _ h h' := pair_apart (by decide) (S.Ledger.word_same h' h.2)
  keeps_node _ _ _ _ h h' h'' := by
    rcases h'.2 with rfl | rfl | rfl <;> exact absurd (pair_word h.2 h'') (by decide)

theorem pair_low {c : Nat} (h : c = 0 ∨ c = 1) :
    ownWord + 16 * c + 2 ^ 28 ≤ 2 ^ 61 ∧ ownWord + 16 * c + 0 ≤ ownWord + 128 := by
  have h1 : 16 * c + 2 ^ 28 ≤ 2 ^ 29 ∧ 16 * c + 0 ≤ 128 := by
    rcases h with rfl | rfl <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  rw [Nat.add_assoc, Nat.add_assoc]
  exact ⟨(Nat.add_le_add_left h1.1 _).trans (pair_room.trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide))),
    Nat.add_le_add_left h1.2 _⟩

theorem pair_mem {c : Nat} (h : pairCast.mem c) : c = 0 ∨ c = 1 := by
  match c, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl

/-- What holds at the lines both contexts have. -/
def PairLine (a : Atom) (S : Regs) : Prop :=
  (∃ on, a = .more (.lock 0 0) on ∧ (∀ l, S.mine l = none) ∧ ∀ l, S.key l = false) ∨
  (∃ on, a = .more (.unlock 0) on ∧ S.mine 0 = some 0 ∧ ∀ l, S.key l = false) ∨
  a = .stop ∧ (∀ l, S.mine l = none) ∧ ∀ l, S.arr l = none

theorem take_spots {R S : Regs} {t : List Exchange} {a : Atom} (h : Spot R takeText t a S) (hm : ∀ l, R.mine l = none)
    (hk : ∀ l, R.key l = false) (ha : ∀ l, R.arr l = none) : PairLine a S := by
  cases h with
  | here => exact .inl ⟨rfl, rfl, hm, hk⟩
  | atom h1 h2 =>
    cases h1 with
    | more h1 =>
      cases h1 with
      | @lock _ _ w _ _ h3 =>
        have hw : w = none := Option.isSome_eq_false_iff.mp (h3.1.trans (hk 0)) |> Option.isNone_iff_eq_none.mp
        subst hw
        cases h2 with
        | here => exact .inr (.inl ⟨rfl, rfl, (if_pos rfl : (if (0 : Nat) = 0 then some 0 else R.mine 0) = _), hk⟩)
        | atom h4 h5 =>
          cases h4 with
          | more h4 =>
            cases h4 with
            | @unlock _ w _ h6 =>
              cases w with
              | some v => exact absurd ((hk 0).symm.trans h6.1) nofun
              | none =>
                cases h5 with
                | here =>
                  refine .inr (.inr ⟨rfl, fun l => ?_, ha⟩)
                  show (if l = 0 then none else if l = 0 then _ else R.mine l) = none
                  split
                  · rfl
                  · exact hm l
                | atom h7 _ => cases h7

theorem pair_spots {c : Nat} {S : Regs} {t : List Exchange} {a : Atom} (h : Spot Regs.zero (pairTree c) t a S) :
    (c = 0 ∧ t = [] ∧ (∃ on, a = .more (.spawn 1 0 0) on) ∧ S.num 0 = 1) ∨ PairLine a S := by
  unfold pairTree at h
  split at h
  · next h0 =>
    cases h with
    | set h =>
      cases h with
      | here => exact .inl ⟨h0, rfl, ⟨rfl, rfl⟩, rfl⟩
      | atom h1 h2 =>
        cases h1 with
        | more h1 =>
          cases h1 <;> exact .inr (take_spots h2 (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  · exact .inr (take_spots h (fun _ => rfl) (fun _ => rfl) fun _ => rfl)

theorem pair_fine (c : Nat) :
    Fine (Sound (some (pairYard c)) 0) (fun _ => True) Regs.zero (pairTree c) := by
  refine ⟨fun h => ?_, fun _ => trivial⟩
  rcases pair_spots h with ⟨_, _, ⟨on, rfl⟩, _⟩ | ⟨on, rfl, h1, h2⟩ | ⟨on, rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact ⟨id, trivial, nofun⟩
  · exact ⟨fun h3 => h3.elim (absurd (h1 0)) fun h3 => h3 fun k r h4 => (nomatch (h1 k).symm.trans h4), trivial, nofun⟩
  · exact ⟨fun h3 => h3.elim (fun h3 => (nomatch h1.symm.trans h3)) fun h3 => h3 none (h2 0), trivial, nofun⟩
  · exact ⟨id, h2, nofun⟩

theorem pair_typed (c : Nat) : Typed (pairPlan c).Is (pairPlan c).Reads .no (pairTree c) := by
  have h0 : (pairPlan c).Is 0 .num := ⟨(by decide : 0 < 2), rfl, nofun⟩
  have h1 : (pairPlan c).Is 1 .num := ⟨(by decide : 1 < 2), rfl, nofun⟩
  have h2 : Typed (pairPlan c).Is (pairPlan c).Reads .no takeText :=
    ⟨.no, ⟨rfl, rfl, trivial⟩, .no, ⟨rfl, rfl, trivial⟩, .no, ⟨rfl, rfl⟩, rfl⟩
  unfold pairTree
  split
  · exact .inl ⟨rfl, ⟨nofun, Nat.le_refl 0⟩, .no, .inl ⟨rfl, h0⟩, .no, ⟨rfl, rfl, h1, h0⟩, h2⟩
  · exact h2

theorem pair_closes (c : Nat) : Closes (pairTree c) := by
  unfold pairTree
  split
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inl rfl))

/-- The words the lock has. -/
theorem pair_has {x : Latch} (hx : pairCast.Has x) : x = .tail 0 ∨ x = .free 0 ∨ x = .node 0 0 ∨ x = .node 1 0 ∨
    x = .before 0 0 ∨ x = .before 1 0 ∨ x = .first 0 0 ∨ x = .first 1 0 ∨ x = .cell 0 := by
  cases x with
  | tail | free | cell =>
    cases List.mem_singleton.mp hx
    simp only [true_or, or_true]
  | node | before | first =>
    cases List.mem_singleton.mp hx.2
    rcases pair_mem hx.1 with rfl | rfl <;> simp only [true_or, or_true]

theorem pair_spot {x : Latch} (hx : pairCast.Has x) : 0 < pairSpot x ∧ pairSpot x < 128 := by
  rcases pair_has hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pair_latched : pairCast.Latched pairSites where
  once := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  opens _ _ _ h := h
  under x hx := by
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (pair_spot hx).2 _, pair_small (pair_spot hx).2⟩
  lands x _ c _ := Nat.lt_or_ge (pairLatch x) (ownWord + 16 * c)
  kid x hx _ _ _ := Nat.ne_of_gt (Nat.lt_add_of_pos_right (pair_spot hx).1)
  single x y hx hy h := by
    replace h : pairSpot x = pairSpot y := Nat.add_left_cancel h
    rcases pair_has hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases pair_has hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
  tail l hl := by
    cases List.mem_singleton.mp hl
    exact ⟨rfl, rfl⟩
  nodes l hl m := by
    cases List.mem_singleton.mp hl
    refine ⟨fun h => ?_, fun h => ⟨rfl, ?_⟩⟩
    · rcases h with ⟨_, h | h | h⟩
      · exact .inl h
      · exact .inr ⟨0, ⟨(by decide : 0 < 2), hl⟩, h⟩
      · exact .inr ⟨1, ⟨(by decide : 1 < 2), hl⟩, h⟩
    · rcases h with h | ⟨c, ⟨h1, _⟩, h⟩
      · exact .inl h
      · rcases pair_mem h1 with rfl | rfl
        · exact .inr (.inl h)
        · exact .inr (.inr h)
  base _ _ l hl := by
    cases List.mem_singleton.mp hl
    exact ⟨rfl, rfl⟩
  node _ _ _ _ := ⟨small_number (by decide : (3 : Nat) < 2 ^ 8) (by decide), Nat.add_assoc ..⟩
  before _ _ _ _ := ⟨small_number (by decide : (4 : Nat) < 2 ^ 8) (by decide), Nat.add_assoc ..⟩
  first _ _ _ _ := Nat.add_assoc ..
  keeps l b := by
    refine ⟨fun h => ⟨List.mem_singleton.mpr h.1, h.2⟩, fun h => ⟨List.mem_singleton.mp h.1, h.2⟩⟩
  cells _ _ _ _ h := nomatch h
  named _ _ l hl h := absurd (List.mem_singleton.mp hl) h
  locks c _ t l r on S h := by
    rcases pair_spots h with ⟨_, _, ⟨_, h⟩, _⟩ | ⟨_, h, h1, h2⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h
    exact ⟨List.mem_singleton.mpr rfl, rfl, h1 0, fun k n h4 => (nomatch (h1 k).symm.trans h4), fun _ => h2 0⟩
  unlocks c _ t l on S h := by
    rcases pair_spots h with ⟨_, _, ⟨_, h⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, h1, h2⟩ | ⟨h, _⟩ <;> cases h
    exact ⟨fun h3 => (nomatch h1.symm.trans h3), ⟨none, h2 0⟩, fun _ => h2 0⟩
  stops c _ t S h l _ := by
    rcases pair_spots h with ⟨_, _, ⟨_, h⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h1, _⟩
    · cases h
    · cases h
    · cases h
    · exact h1 l

/-- The image goes on as `c` does from address `a` on. -/
theorem pair_stand {c d post : SCode} {a : Nat} (i : Nat) (h : pairText.drop a = c ++ (d ++ post)) :
    Stand (pairImg i) a c ∧ Stand (pairImg i) (a + c.length) d := by
  refine stand_two fun j x hx => ?_
  show pairText[a + j]? = some x
  rw [← List.getElem?_drop, h, ← List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx]

theorem pair_second : pairText.drop pairEntry = pairHomes 1 ++ pairCode 1 86 := List.drop_left' rfl

theorem pair_first : pairText.drop 7 = pairHomes 0 ++ (pairCode 0 28 ++ (pairHomes 1 ++ pairCode 1 86)) := by
  rw [pairText, List.append_assoc, List.append_assoc]
  exact List.drop_left' rfl

theorem pair_begins {p : Pt} {c n : Nat} (hc : c = 0 ∨ c = 1) (hr : p.rip = if c = 0 then 11 else 69)
    (hs : c ≠ 0 → p.reg .rsp = 8 * (ownWord + 16 * c)) (hm : (8 * ownWord, n) ∈ p.mapped)
    (hn : 8 * (ownWord + 128) ≤ 8 * ownWord + n) : pairCast.Way c (Mid.first (pairTree c)) (.first 0) p := by
  have hw : ownWord + 16 * c + 0 ≤ ownWord + 128 ∧ ownWord + 128 ≤ mapWords := ⟨(pair_low hc).2, pair_top⟩
  have hb : 8 * (ownWord + 16 * c) < 2 ^ 64 := by rcases hc with rfl | rfl <;> exact pair_small (by decide)
  rcases hc with rfl | rfl
  · have h1 : p.rip = 11 := hr
    have h2 : Stand (pairImg 0) p.rip _ ∧ Stand (pairImg 0) (p.rip + _) _ :=
      h1.symm ▸ pair_stand (a := 11) (c := prologueAt (.movRI .rbp (8 * (ownWord + 16 * 0))) 0)
        (d := (pairTree 0).image (pairTree 0).sizeReg ⟨(ownEnd 0).mark, some (pairYard 0)⟩ (pairTree 0).tmp 28)
        (post := pairHomes 1 ++ pairCode 1 86) 0 (by
          rw [← List.append_assoc]
          exact (List.drop_drop (i := 4) (j := 7)).symm.trans ((congrArg (List.drop 4) pair_first).trans
            (List.drop_left' rfl)))
    refine Leads.late <| begin_leads (gs := []) (P := pairPlan 0) h2.1 ?_ (pair_typed 0) (pair_fine 0)
        (pair_closes 0) hw rfl
      (Nat.two_pow_pos 64) hb finds_fixed (fun b h3 h4 => absurd h4 (Nat.not_lt_of_le h3)) ⟨n, hn, hm⟩
    have h3 := h2.2
    rw [h1] at h3 ⊢
    exact h3
  · have h1 : p.rip = 69 := hr
    have h2 : Stand (pairImg 1) p.rip _ ∧ Stand (pairImg 1) (p.rip + _) _ :=
      h1.symm ▸ pair_stand (a := 69) (c := prologueAt (.movRR .rbp .rsp) 0)
        (d := (pairTree 1).image (pairTree 1).sizeReg ⟨(ownEnd 0).mark, some (pairYard 1)⟩ (pairTree 1).tmp 86)
        (post := []) 1 (by
          rw [List.append_nil]
          exact (List.drop_drop (i := 4) (j := pairEntry)).symm.trans ((congrArg (List.drop 4) pair_second).trans
            (List.drop_left' rfl)))
    refine Leads.late <| begin_leads (gs := []) (P := pairPlan 1) h2.1 ?_ (pair_typed 1) (pair_fine 1)
        (pair_closes 1) hw rfl
      (Nat.two_pow_pos 64) hb (finds_stack (hs nofun)) (fun b h3 h4 => absurd h4 (Nat.not_lt_of_le h3)) ⟨n, hn, hm⟩
    have h3 := h2.2
    rw [h1] at h3 ⊢
    exact h3

/-- The contract of a host that loads the words of the two contexts. -/
def pairContract : S.OsContract := { S.genericContract with loaded := [(8 * ownWord, 8 * 128)] }

variable {os : S.Os}

theorem pair_ok (hos : S.OsOk pairContract os) : pairCast.Ok (imageOf pairText) os firmHw pairSites := by
  have hl : os.loaded = [(8 * ownWord, 8 * 128)] := hos.loads
  have hn : 8 * (ownWord + 128) ≤ 8 * ownWord + 8 * 128 := Nat.le_of_eq (Nat.mul_add ..)
  refine
    { host := ⟨rfl, ⟨pairContract, hos, rfl, rfl, rfl⟩, hos.persists, hos.zeroesMaps rfl, rfl⟩
      main := (by decide : 0 < 2)
      code := fun _ _ l x h => ⟨congrArg (Option.map Prod.fst) h, congrArg (Option.bind · Prod.snd) h⟩
      top := fun _ _ => rfl
      yard := fun _ _ => rfl
      base := rfl
      low := fun c hc => ⟨?_, Nat.zero_le _⟩
      under := fun c hc => ⟨Nat.le_add_right _ _, ?_⟩
      some_ := Nat.lt_add_of_pos_right (by decide)
      loaded := ⟨8 * 128, hn, hl ▸ List.mem_singleton.mpr rfl⟩
      apart := fun c d _ _ _ => Nat.le_total (ownWord + 16 * c) (ownWord + 16 * d)
      behind := fun _ _ _ => ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide), Nat.add_le_add_left (Nat.zero_le _) _⟩
      kid := fun d e hd h0 he h1 => ?_
      context := fun d hd h0 => ?_
      short := fun d _ => ?_
      spawns := fun c _ {t s x d on S} h => ?_
      joins := fun c _ {t x on S} h => ?_
      latched := pair_latched
      opens := holds_drop (post := (pairHomes 0 ++ pairCode 0 28) ++ (pairHomes 1 ++ pairCode 1 86))
        (List.append_assoc ..)
      homes := fun c hc => ?_
      begins := fun c hc p h1 h2 _ h4 => ⟨.first 0, nofun, ?_⟩ }
  · exact (pair_low (pair_mem hc)).1
  · exact (pair_low (pair_mem hc)).2
  · rcases pair_mem hd with rfl | rfl
    · exact absurd rfl h0
    · rcases pair_mem he with rfl | rfl
      · exact absurd rfl h1
      · exact ⟨Nat.lt_add_of_pos_right (by decide), fun _ => rfl⟩
  · rcases pair_mem hd with rfl | rfl
    · exact absurd rfl h0
    · rfl
  · show (if d = 0 then 0 else pairEntry) < 2 ^ 64
    split
    · exact Nat.two_pow_pos 64
    · exact S.Ledger.small_word (by decide : (65 : Nat) < 2 ^ 8)
  · rcases pair_spots h with ⟨h1, rfl, ⟨_, h2⟩, h3⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · cases h2
      exact ⟨h1, List.not_mem_nil, h3.symm ▸ ⟨(by decide : 1 < 2), Nat.one_ne_zero, rfl, rfl, rfl, rfl,
        Nat.two_pow_pos 28⟩⟩
    all_goals cases h
  · rcases pair_spots h with ⟨_, _, ⟨_, h⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h
  · rcases pair_mem hc with rfl | rfl
    · exact holds_drop pair_first
    · exact holds_drop pair_second
  · have h5 := pair_mem hc
    refine pair_begins h5 (h1.trans ?_) h2 (h4 ▸ hl ▸ List.mem_singleton.mpr rfl) hn
    rcases h5 with rfl | rfl <;> rfl

theorem pair_fits (c : Nat) (o : Option S.SOp) (a : Atom) : (⟨o, some (pairYard c)⟩ : Around).Fits a := by
  have h0 : (0 : Nat) < 2 ^ 28 := Nat.two_pow_pos 28
  have h3 : (3 : Nat) < 2 ^ 28 := small_number (by decide) (by decide)
  have h4 : (4 : Nat) < 2 ^ 28 := small_number (by decide) (by decide)
  unfold Around.Fits
  split
  · intro y e
    cases e
    refine ⟨small_number (by decide : (65 : Nat) < 2 ^ 8) (by decide), ?_, h0⟩
    exact pair_small (by decide : 16 * 1 < 128)
  · intro y e
    cases e
    exact ⟨small_number (by decide : (1 : Nat) < 2 ^ 8) (by decide), h0⟩
  · intro y e
    cases e
    exact ⟨h3, h4, pair_small (by decide : 64 < 128)⟩
  · intro y e
    cases e
    exact ⟨h3, h4⟩
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h
  · trivial

theorem pair_encoded : Encoded pairText := by
  have hh : ∀ c, c = 0 ∨ c = 1 → Encoded (pairHomes c) := fun c hc => by
    have h1 : 8 * (ownWord + 16 * c) < 2 ^ 64 := by rcases hc with rfl | rfl <;> exact pair_small (by decide)
    refine homes_encoded ?_ fun l _ => ⟨small_number (by decide : (8 * 5 : Nat) < 2 ^ 8) (by decide),
      small_number (by decide : (3 : Nat) < 2 ^ 8) (by decide)⟩
    split
    · exact straight_movRI _ (pair_small (by decide : 16 * 0 < 128))
    · exact straight_movRR _ _
  have hc : ∀ c l, Encoded (pairCode c l) := fun c l => by
    refine context_encoded (fun x hx => (straight_prologue ?_ _ x hx).1) ?_ fun a _ => pair_fits c _ a
    · split
      · exact straight_movRI _ (pair_small (by decide : 16 * 0 < 128))
      · exact straight_movRR _ _
    · unfold pairTree
      split <;> exact Nat.zero_le _
  refine .append (.append ?_ (.append (hh 0 (.inl rfl)) (hc 0 28))) (.append (hh 1 (.inr rfl)) (hc 1 86))
  exact opens_encoded fun l hl => by
    cases List.mem_singleton.mp hl
    exact ⟨pair_small (by decide : 64 < 128), pair_small (by decide : 2 < 128)⟩

theorem pair_firm (hos : S.OsOk pairContract os) : S.Ledger.Firm (imageOf pairText) os firmHw where
  answers := (pair_ok hos).host.stores
  stops n args k h := ((hos.stops n args k).mp h).1
  encodes l i h := by
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp (show (pairText[l]?).map Prod.fst = some i from h)
    exact pair_encoded x (List.mem_of_getElem? h1)
  loaded q h := by
    rw [hos.loads] at h
    cases List.mem_singleton.mp h
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    refine (Nat.le_of_eq (Nat.mul_add 8 ownWord 128).symm).trans ?_
    exact (Nat.mul_le_mul_left 8 pair_top).trans (Nat.le_of_ble_eq_true rfl)
  persistent := hos.persists
  parties _ _ := rfl
  faults := rfl
  cpuFaults := rfl
  stableHw := rfl
  noPartialReset := rfl
  imageIntact := rfl
  noUndeclaredAccess := rfl
  residentPrivate := rfl
  noPhysicalObservation := rfl
  noRestore := rfl

/-- **The premises of `Cast.legs` hold together** for two contexts whose lines take the same lock, with a run that
    crashes and begins again. That a run exists in which both contexts get the lock is not shown here. -/
theorem Cast_erfuellbar : ∃ (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (W : Sites),
    Z.Ok img os hw W ∧ Z.entry 0 = 0 ∧ S.Ledger.Firm img os hw ∧ (∀ n args r, os.maps n args r = img.io.maps n args r) ∧
    (∀ n args, os.unmaps n args = img.io.unmaps n args) ∧ S.Ledger.Apart os ∧
    (Z.mem 1 ∧ ∀ c < 2, ∃ t on S, Spot Regs.zero (Z.tree c) t (.more (.lock 0 0) on) S) ∧
    ∃ tr s', tr.map Prod.snd = [.crash, .exec 0 0] ∧ S.SRun img os hw (S.SState.start os) tr s' ∧
      S.OutsideKeeps tr img hw hw.confined := by
  obtain ⟨os, hos⟩ := S.osOk_erfuellbar pairContract (.inl rfl) rfl rfl
  have h0 := pair_firm hos
  refine ⟨_, _, os, _, _, pair_ok hos, rfl, h0, hos.mapsAgree, hos.unmapsAgree, hos.disjointMaps,
    ⟨(by decide : 1 < 2), fun c hc => ?_⟩, [(_, _), (_, _)], _, rfl, .cons (.crash rfl) (.cons (.exec (k := 0)
      (t := S.Thread.start (os.restartRegs 1) (os.restartFlags 1))
      (i := .movRI .rdi (8 * (ownWord + 64))) rfl rfl rfl rfl (h0.encodes 0 _ rfl) (.movRI _ _)
      (fun _ _ => by exact Nat.zero_le _) nofun nofun nofun) (.nil _)), ⟨fun i s q a v h => ?_, fun i s q a h => ?_⟩⟩
  · rcases pair_mem hc with rfl | rfl
    · exact ⟨_, rfl, _, .set (.atom (.more .started) (.here _ _ _))⟩
    · exact ⟨_, rfl, _, .here _ _ _⟩
  all_goals
    rcases i with _ | _ | i
    · cases h
    · cases h
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

end Gabbro.Core.Lang.M0a.OnS
