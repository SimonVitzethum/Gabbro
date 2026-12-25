module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Again
public import Core.Lang.M0a.Proofs.Image.Several.Text.Encodes
public import Core.Lang.M0a.Proofs.Image.Several.Crew.Far
public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps
public import Core.Trusted.Proofs.Platform.S.Contract

/-
  The premises of `Team.legs` hold together (`Team_erfuellbar`): context 1 writes a word of its own, both contexts add
  one to a word a lock keeps, and context 0 reads the word of context 1 after it ended.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a

/-- The host of the generic contract, which loads an image with the lower half of the addresses. -/
def loadedOs : Os := { genericOs with loaded := [(0, 2 ^ 47)] }

/-- The image whose words from zero on are `t`; code at zero is of context 0, all other of context 1. -/
def imageOf (t : SCode) : SImage :=
  { witImg with
    code := fun a => (t[a]?).map Prod.fst
    ann := fun a => (t[a]?).bind Prod.snd
    decl := { witImg.decl with ctxOf := fun a => some (if a.1 = 0 then 0 else 1) } }

theorem holds_drop {t c post : SCode} {a : Nat} (h : t.drop a = c ++ post) : Holds (imageOf t) a c := by
  intro i e h1
  have h2 : t[a + i]? = some e := by
    rw [← List.getElem?_drop, h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1]
  exact ⟨congrArg (Option.map Prod.fst) h2, congrArg (Option.bind · Prod.snd) h2⟩

/-- One lock whose words are 10 and 11 and that keeps word 5; the other numbers are of no lock. -/
def oneLock : Sites :=
  nearSites (· = 0) (fun _ => 10) (fun _ => 11) (fun l b => l = 0 ∧ InWord 5 b) (fun _ => 0)
    (fun _ _ => ⟨small_pow (by decide) (by decide), small_pow (by decide) (by decide)⟩) (fun _ _ => nofun)
    (fun _ _ _ h h' _ _ => h.trans h'.symm) (fun _ _ _ h h' => h.1.trans h'.1.symm)
    (fun _ _ h => Nat.lt_trans h.2.2 (small_word (by decide)))
    fun _ _ w _ h _ h1 h2 => by
      cases word_same h.2 h2
      rcases h1 with h1 | h1 <;> exact absurd h1 (by decide)

/-- One added to word 5. -/
def addText : SCode :=
  plain [.movRI .rdi (8 * 5), .load .rax ⟨.rdi, 0⟩, .movRI .rcx 1, .alu .add .rax .rcx, .store ⟨.rdi, 0⟩ .rax]

/-- Seven into word 6. -/
def writeText : SCode := plain [.movRI .rdi (8 * 6), .movRI .rax 7, .store ⟨.rdi, 0⟩ .rax]

/-- A look at word 6. -/
def readText : SCode := plain [.movRI .rdi (8 * 6), .load .rax ⟨.rdi, 0⟩]

/-- What the templates know in a context whose private memory begins at word `b`. -/
def yardOf (b : Nat) : Yard :=
  ⟨b, fun _ => 1, fun _ => 56, fun _ => 0, fun _ => 2, fun _ => 10, fun _ => 11, fun _ => none, fun _ => 5⟩

/-- The numbers of the text: context 1 begins at 56, private memories at `2 ^ 32` and `2 ^ 33`. -/
def teamPlan : Plan where
  l := 0
  c := 1
  s := 0
  y₀ := yardOf (2 ^ 29)
  y₁ := yardOf (2 ^ 30)
  G := InWord 6
  V val := wordOf val 6 = 7
  b₀ := 31
  b₁ := 74
  j := 61
  t := 42
  r := 49

/-- The text of the two contexts. -/
def teamText : SCode :=
  setI teamPlan.y₀ ++ (spawnI teamPlan.y₀ 0 1 2 ++ (testI 0 49 ++ (lockI teamPlan.y₀ 0 0 18 ++ (addText ++
    (unlockI teamPlan.y₀ 0 ++ (joinI teamPlan.y₀ 1 ++ (readText ++ (endI none 42 ++ (endI none 49 ++
      (setI teamPlan.y₁ ++ (writeText ++ (lockI teamPlan.y₁ 0 0 61 ++ (addText ++ (unlockI teamPlan.y₁ 0 ++
        endI none 77))))))))))))))

/-- Private memory does not hold a small word. -/
theorem high_word {b i m : Nat} (h : m < b) : b + i ≠ m := fun h1 =>
  absurd (Nat.lt_of_lt_of_le h ((Nat.le_add_right b i).trans (Nat.le_of_eq h1))) (Nat.lt_irrefl m)

theorem yard_fits {b : Nat} (h : b ≤ 2 ^ 30) (h1 : 11 < b) : Fits oneLock (yardOf b) 0 where
  high := by
    refine (Nat.add_le_add h (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 28 ≤ 30))).trans ?_
    exact (Nat.le_of_eq (twice_pow 30)).trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 31 ≤ 61))
  seats := ⟨rfl, rfl, small_word (by decide), small_word (by decide)⟩
  keeps i b' _ h2 h3 := high_word (Nat.lt_trans (by decide) h1) (word_same h2 h3.2)
  clear i _ h2 := by
    rcases h2 with h2 | h2
    · exact high_word (Nat.lt_trans (by decide) h1) h2
    · exact high_word h1 h2

section

variable {img : SImage} {os : Os} {hw : SHw} {y : Yard} {a : Nat} {Z : Nat → Prop}

theorem add_body (hZ : ∀ b, Z b → ¬ InWord 5 b) (o : Holds img a addText) :
    Body img os hw oneLock G y (Spares Z) 0 a (a + 5) := by
  rintro k p rfl _ h1 h2 h3 h
  have five : 8 * 5 < 2 ^ 64 := small_word (by decide)
  have own : ∀ b, InWord 5 b → p.own b := fun b hb => h1 b ⟨rfl, hb⟩
  have r0 : put p.reg .rdi (8 * 5) .rdi = 8 * 5 := put_word five
  refine From.of (.movRI (o 0 _ rfl).1 (o 0 _ rfl).2 (From.of ?_))
  refine .load (w := 5) (o 1 _ rfl).1 (o 1 _ rfl).2 (addr_zero r0 five) own trivial
    (From.of ?_)
  refine .movRI (o 2 _ rfl).1 (o 2 _ rfl).2 (From.of ?_)
  refine .alu (o 3 _ rfl).1 (o 3 _ rfl).2 (From.of ?_)
  generalize h5 : put (put (put (put p.reg .rdi (8 * 5)) .rax _) .rcx _) .rax _ = r
  have r1 : r .rdi = 8 * 5 := by
    rw [← h5]
    exact put_apart nofun (put_apart nofun (put_apart nofun (put_word five)))
  have r2 : ∀ c, c ≠ .rax → c ≠ .rcx → c ≠ .rdi → r c = p.reg c := fun c c1 c2 c3 =>
    h5 ▸ put_apart c1 (put_apart c2 (put_apart c1 (put_other c3)))
  exact .store (w := 5) (o 4 _ rfl).1 (o 4 _ rfl).2 (addr_zero r1 five) own trivial (h _ rfl
    ⟨rfl, rfl, id, r2 .rbp nofun nofun nofun, r2 .r8 nofun nofun nofun, h1⟩
    fun b hb hp => ⟨hp, if_neg (hZ b hb)⟩)

theorem write_job (o : Holds img a writeText) : Job img os hw oneLock G teamPlan a (a + 3) := by
  rintro k p rfl _ _ h3 h
  have six : 8 * 6 < 2 ^ 64 := small_word (by decide)
  refine From.of (.movRI (o 0 _ rfl).1 (o 0 _ rfl).2 (From.of ?_))
  refine .movRI (o 1 _ rfl).1 (o 1 _ rfl).2 (From.of ?_)
  generalize h5 : put (put p.reg .rdi (8 * 6)) .rax 7 = r
  have r1 : r .rdi = 8 * 6 := by rw [← h5]; exact put_apart nofun (put_word six)
  have r2 : r .rax = 7 := h5 ▸ put_word (small_word (by decide))
  have r3 : ∀ c, c ≠ .rax → c ≠ .rdi → r c = p.reg c := fun c c1 c2 => h5 ▸ put_apart c1 (put_other c2)
  refine .store (w := 6) (o 2 _ rfl).1 (o 2 _ rfl).2 (addr_zero r1 six) h3 trivial (h _ rfl rfl rfl
    (r3 .rbp nofun nofun) (r3 .r8 nofun nofun) rfl (fun b hb => if_neg hb) ?_)
  show wordOf (storeWord p.val 6 (r .rax)) 6 = 7
  rw [r2, wordOf_store (small_word (by decide))]

theorem read_rest (o : Holds img a readText) : Rest img os hw oneLock G teamPlan a (a + 2) := by
  rintro k p rfl h1 _ h
  have six : 8 * 6 < 2 ^ 64 := small_word (by decide)
  have r0 : put p.reg .rdi (8 * 6) .rdi = 8 * 6 := put_word six
  refine From.of (.movRI (o 0 _ rfl).1 (o 0 _ rfl).2 (From.of ?_))
  exact .load (w := 6) (o 1 _ rfl).1 (o 1 _ rfl).2 (addr_zero r0 six) h1 trivial
    (h _ rfl rfl rfl)

end

theorem fits₀ : Fits oneLock teamPlan.y₀ 0 :=
  yard_fits (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 29 ≤ 30)) (small_pow (by decide) (by decide))

theorem fits₁ : Fits oneLock teamPlan.y₁ 0 :=
  yard_fits (Nat.le_refl _) (small_pow (by decide) (by decide))

/-- Bytes of a word other than word 5. -/
theorem not_five {w : Nat} (h : w ≠ 5) : ∀ b, InWord w b → ¬ InWord 5 b := fun _ h1 h2 => h (word_same h1 h2)

theorem team_text (hw : SHw) : Team (imageOf teamText) loadedOs hw oneLock G teamPlan where
  set₀ := holds_drop (post := _) rfl
  starts := holds_drop (post := _) rfl
  tests := holds_drop (post := _) rfl
  sect₀ := ⟨holds_drop (post := _) rfl,
    add_body (not_five (high_word (small_pow (by decide) (by decide)))) (holds_drop (post := _) rfl),
    holds_drop (post := _) rfl⟩
  waits := holds_drop (post := _) rfl
  rest := read_rest (holds_drop (post := _) rfl)
  end₀ := ⟨none, quiet_none, holds_drop (post := _) rfl⟩
  gone := ⟨none, quiet_none, holds_drop (post := _) rfl⟩
  set₁ := holds_drop (post := _) rfl
  job := write_job (holds_drop (post := _) rfl)
  sect₁ := ⟨holds_drop (post := _) rfl, add_body (not_five (by decide)) (holds_drop (post := _) rfl),
    holds_drop (post := _) rfl⟩
  end₁ := ⟨none, quiet_none, holds_drop (post := []) rfl⟩

theorem generic_serves {t : SCode} : Serves (imageOf t) loadedOs where
  ends := rfl
  goes := ⟨rfl, rfl⟩
  spawn _ args a b h h' := .inr (by
    show some (args.getD 0 0, args.getD 1 0) = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h, h']
    rfl)
  fails _ _ _ _ _ h _ := nomatch h
  mute _ h _ := by
    rcases h with rfl | rfl | rfl <;> exact ⟨rfl, decide_eq_false fun h => absurd h.1 (by decide), .inl rfl⟩
  still _ _ := ⟨rfl, rfl⟩
  calm n hn args := by rcases hn with rfl | rfl <;> rfl
  awaits args a h := by
    show some (args.getD 0 0) = _
    rw [List.getD_eq_getElem?_getD, h]
    rfl
  maps _ h _ _ := by rcases h with rfl | rfl | rfl <;> rfl
  reads _ h _ := by rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  asks _ h _ := by rcases h with rfl | rfl | rfl <;> rfl
  regs _ h _ _ _ _ := by rcases h with rfl | rfl <;> rfl
  shut _ h _ := by rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem low_loaded {w b : Nat} (h1 : w < 2 ^ 31) (h2 : InWord w b) : Covered loadedOs.loaded b :=
  ⟨_, List.mem_cons_self, Nat.zero_le _, by
    show b < 0 + 2 ^ 47
    rw [Nat.zero_add]
    refine Nat.lt_of_lt_of_le h2.2 (Nat.le_trans (Nat.mul_le_mul_left 8 h1 : 8 * (w + 1) ≤ 8 * 2 ^ 31) ?_)
    exact (Nat.le_of_eq (Nat.pow_add 2 3 31).symm).trans (Nat.pow_le_pow_right (Nat.succ_pos 1)
        (by decide : 34 ≤ 47))⟩

theorem small_loaded {w b : Nat} (h1 : w < 2 ^ 4) (h2 : InWord w b) : Covered loadedOs.loaded b :=
  low_loaded (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 4 ≤ 31))) h2

/-- The bytes of the locks: those of the one lock, or bytes no address reaches. -/
theorem oneLock_of {l b : Nat} (h : oneLock.Of l b) :
    InWord 5 b ∨ InWord 10 b ∨ InWord 11 b ∨ 2 ^ 64 ≤ b := by
  rcases h with ⟨w, h, hb⟩ | h
  · rcases word_of (A := (· = 0)) (n := fun _ => 10) (t := fun _ => 11) h with ⟨_, rfl | rfl⟩ | ⟨_, h1⟩
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inl hb))
    · exact .inr (.inr (.inr (byte_far (word_far h1) hb)))
  · exact .inl h.2

/-- A word in reach that is none of the one lock has no byte of a lock. -/
theorem oneLock_not {w b : Nat} (hb : InWord w b) (h : w < 2 ^ 31) (h1 : w ≠ 5) (h2 : w ≠ 10) (h3 : w ≠ 11) (l : Nat) :
    ¬ oneLock.Of l b := fun h4 => by
  rcases oneLock_of h4 with h4 | h4 | h4 | h4
  · exact h1 (word_same hb h4)
  · exact h2 (word_same hb h4)
  · exact h3 (word_same hb h4)
  · obtain ⟨q, h5, h6⟩ := low_loaded h hb
    cases List.mem_singleton.mp h5
    exact absurd (Nat.lt_of_lt_of_le h6.2 (Nat.le_of_eq (Nat.zero_add _)))
      (Nat.not_lt.mpr ((Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 47 ≤ 64)).trans h4))

theorem plan_sound : teamPlan.Sound (imageOf teamText) loadedOs oneLock where
  serves := generic_serves
  fits₀ := fits₀
  fits₁ := fits₁
  context := rfl
  entry := small_word (by decide)
  number := small_number (by decide : (1 : Nat) < 2 ^ 8) (by decide)
  stack := Nat.two_pow_pos 64
  loaded b h := by
    rcases h with ⟨i, hi, h⟩ | h
    · have h1 : teamPlan.y₀.word i < 2 ^ 31 := by
        refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) ?_
        exact (Nat.add_le_add (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 29 ≤ 30))
          (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide : 28 ≤ 30))).trans (Nat.le_of_eq (twice_pow 30))
      exact ⟨low_loaded h1 h, oneLock_not h h1 (high_word (small_pow (by decide) (by decide)))
        (high_word (small_pow (by decide) (by decide))) (high_word (small_pow (by decide) (by decide)))⟩
    · exact ⟨small_loaded (by decide) h,
        oneLock_not h (small_number (by decide) (by decide)) (by decide) (by decide) (by decide)⟩
  locks l b h hlt := by
    rcases oneLock_of h with h | h | h | h
    · exact small_loaded (by decide) h
    · exact small_loaded (by decide) h
    · exact small_loaded (by decide) h
    · exact absurd hlt (Nat.not_lt.mpr h)
  kid := show 2 < 2 ^ 28 from small_pow (by decide) (by decide)
  status _ h := nomatch h
  apart b h i _ h1 := by
    have h2 : 2 ^ 29 + i = 6 := word_same h1 h
    exact high_word (small_pow (by decide) (by decide)) h2
  local_ _ _ h h1 := (read64_congr fun b c1 c2 => (h b ⟨c1, c2⟩).symm).trans h1

theorem small_text {t : List SInstr} (h : ∀ i ∈ t, Straight i) : Encoded (plain t) := fun e he => by
  obtain ⟨i, h1, rfl⟩ := List.mem_map.mp he
  exact (h i h1).1

theorem team_encoded : Encoded teamText := by
  have p29 : 8 * 2 ^ 29 < 2 ^ 64 := fits₀.high.word
  have p30 : 8 * 2 ^ 30 < 2 ^ 64 := fits₁.high.word
  have n2 : (2 : Nat) < 2 ^ 28 := small_number (by decide) (by decide)
  have w : ∀ {n : Nat}, n < 2 ^ 8 → n < 2 ^ 64 := fun h => small_number h (by decide)
  have hadd : Encoded addText := small_text (straight_cons (straight_small _ (by decide)) (straight_cons
    (straight_load_at _ _) (straight_cons (straight_small _ (by decide)) (straight_cons ⟨rfl, fun _ => rfl⟩
      (straight_cons (straight_store_at _ _) straight_nil)))))
  refine .append (set_sits (a := 0) p29).encoded (.append
    (spawn_sits (w (by decide)) (Nat.two_pow_pos 64) n2 (Nat.two_pow_pos _)).encoded (.append ?_ (.append
      (lock_sits (w (by decide)) (w (by decide))).encoded (.append hadd (.append
        (unlock_sits (a := 0) (w (by decide))).encoded (.append (join_sits (a := 0) (w (by decide)) n2).encoded
          (.append ?_
          (.append end_sits.encoded (.append end_sits.encoded (.append (set_sits (a := 0) p30).encoded (.append ?_
            (.append (lock_sits (w (by decide)) (w (by decide))).encoded (.append hadd (.append
              (unlock_sits (a := 0) (w (by decide))).encoded end_sits.encoded))))))))))))))
  · refine .append (a := plain [_, _]) (b := plain [_]) (small_text (straight_cons
      ⟨rfl, fun _ => rfl⟩ (straight_cons ⟨rfl, fun _ => rfl⟩ straight_nil))) fun x hx => ?_
    cases List.mem_singleton.mp hx
    exact decide_eq_true (show (49 : Nat) < 2 ^ 31 from small_number (by decide) (by decide))
  · exact small_text (straight_cons (straight_small _ (by decide)) (straight_cons (straight_load_at _ _) straight_nil))
  · exact small_text (straight_cons (straight_small _ (by decide)) (straight_cons (straight_small _ (by decide))
      (straight_cons (straight_store_at _ _) straight_nil)))

/-- Hardware with the rows a text of several contexts names, and with crashes. -/
def firmHw : SHw :=
  { shwZero with
    crashes := true, stableHw := true, noPartialReset := true, imageIntact := true, noUndeclaredAccess := true,
    residentPrivate := true, noPhysicalObservation := true, noRestore := true, confined := fun _ => true }

theorem team_firm : Firm (imageOf teamText) loadedOs firmHw where
  answers h := h.1
  stops n args k h := by
    change (if n = 8 then some (args.getD 0 0) else none) = _ at h
    split at h
    · next h1 => subst h1; rfl
    · cases h
  encodes l i h := by
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp (show (teamText[l]?).map Prod.fst = some i from h)
    exact team_encoded x (List.mem_of_getElem? h1)
  loaded q h := by
    cases List.mem_singleton.mp h
    exact ⟨Nat.dvd_zero 8, ⟨2 ^ 44, Nat.pow_add 2 3 44⟩, Nat.le_of_eq (Nat.zero_add _)⟩
  persistent _ := rfl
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

/-- **The premises of `Team.legs` hold together**, with a run that crashes and begins again. That a run exists in which
    both contexts get the lock is not shown here. -/
theorem Team_erfuellbar : ∃ img os hw W π, Team img os hw W Never π ∧ π.Sound img os W ∧ Firm img os hw ∧
    (∀ n args r, os.maps n args r = img.io.maps n args r) ∧ (∀ n args, os.unmaps n args = img.io.unmaps n args) ∧
    Apart os ∧ ∃ tr s', tr.map Prod.snd = [.crash, .exec 0 0] ∧ SRun img os hw (SState.start os) tr s' ∧
      OutsideKeeps tr img hw hw.confined := by
  refine ⟨_, _, _, _, _, team_text firmHw, plan_sound, team_firm, fun _ _ _ => rfl, fun _ _ => rfl,
    osOk_genericOs.1.disjointMaps, [(_, _), (_, _)], _, rfl, .cons (.crash rfl) (.cons (.exec (k := 0)
      (t := Thread.start (loadedOs.restartRegs 1) (loadedOs.restartFlags 1)) (i := .movRI .rbp (8 * 2 ^ 29)) rfl rfl
          rfl rfl (decide_eq_true fits₀.high.word) (.movRI _ _)
      (fun _ _ => by exact Nat.zero_le _) nofun nofun nofun) (.nil _)), ⟨fun i s q a v h => ?_, fun i s q a h => ?_⟩⟩
  all_goals
    rcases i with _ | _ | i
    · cases h
    · cases h
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

end Gabbro.Core.S.Ledger
