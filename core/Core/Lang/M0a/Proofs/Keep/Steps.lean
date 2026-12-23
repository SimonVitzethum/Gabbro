module

public import Core.Lang.M0a.Proofs.Keep.Both

/-
  The runs of each form of a block and of each line of a tree, in terms of the runs of their parts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- No run of the block goes wrong. -/
def Safe (num : Name → Nat) (s : Vals) (b : Body) : Prop := ∀ tr, ¬ Run num s b tr .wrong

theorem Safe.ok {num : Name → Nat} {s : Vals} {b : Body} (h : Safe num s b) : ¬ b.stuck s := fun hs => h [] (.wrong hs)

theorem of_none {α : Type} {x : Option α} (h : ¬ x = none) : ∃ a, x = some a := by
  cases x with
  | none => exact absurd rfl h
  | some a => exact ⟨a, rfl⟩

section source

variable {num : Name → Nat} {s : Vals} {x a c p q : Name} {mu : Bool} {t : Option Ty} {e f : Num} {k h : Body}
  {w v i n j : Nat} {ws : List Nat} {tr : List Exchange} {o : Outcome}

theorem run_letNum (hw : e.run s = some w) :
    Run num s (.letNum x mu t e k) tr o ↔ First s (Run num ((x, .word w) :: s) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => rw [Body.stuck, hw] at hs; cases hs
    | letNum h1 h2 => rw [hw] at h1; cases h1; exact .inr h2
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .letNum hw h

theorem run_setNum (hv : s.word x = some v) (hw : e.run s = some w) :
    Run num s (.setNum x e k) tr o ↔ First s (Run num (s.put x (.word w)) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => rw [Body.stuck, hw, hv] at hs; rcases hs with hs | hs <;> cases hs
    | setNum _ h1 h2 => rw [hw] at h1; cases h1; exact .inr h2
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .setNum hv hw h

theorem run_letLoad (ha : s.array a = some ws) (hi : e.run s = some i) (hw : ws[i]? = some w) :
    Run num s (.letLoad x mu a e k) tr o ↔ First s (Run num ((x, .word w) :: s) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => exact absurd (hs ws i ha hi) (Nat.not_le.mpr (List.getElem?_eq_some_iff.mp hw).1)
    | letLoad h1 h2 h3 h4 =>
      rw [ha] at h1; cases h1
      rw [hi] at h2; cases h2
      rw [hw] at h3; cases h3
      exact .inr h4
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .letLoad ha hi hw h

theorem run_setLoad (hv : s.word x = some v) (ha : s.array a = some ws) (hi : e.run s = some i)
    (hw : ws[i]? = some w) : Run num s (.setLoad x a e k) tr o ↔ First s (Run num (s.put x (.word w)) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs =>
      rcases hs with hs | hs
      · rw [hv] at hs; cases hs
      · exact absurd (hs ws i ha hi) (Nat.not_le.mpr (List.getElem?_eq_some_iff.mp hw).1)
    | setLoad _ h1 h2 h3 h4 =>
      rw [ha] at h1; cases h1
      rw [hi] at h2; cases h2
      rw [hw] at h3; cases h3
      exact .inr h4
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .setLoad hv ha hi hw h

theorem run_store (ha : s.array a = some ws) (hi : e.run s = some i) (hl : i < ws.length) (hw : f.run s = some w) :
    Run num s (.store a e f k) tr o ↔ First s (Run num (s.put a (.arr (ws.set i w))) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs =>
      rcases hs with hs | hs
      · rw [hw] at hs; cases hs
      · exact absurd (hs ws i ha hi) (Nat.not_le.mpr hl)
    | store h1 h2 _ h3 h4 =>
      rw [ha] at h1; cases h1
      rw [hi] at h2; cases h2
      rw [hw] at h3; cases h3
      exact .inr h4
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .store ha hi hl hw h

theorem run_free (ha : s.array a = some ws) : Run num s (.free a k) tr o ↔ First s (Run num (s.put a .gone) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => rw [Body.stuck, ha] at hs; cases hs
    | free _ h => exact .inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .free ha h

theorem run_send (hw : e.run s = some w) :
    Run num s (.send c e k) tr o ↔ Pre (.cut s) (.send (num c) w) (Run num s k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => rw [Body.stuck, hw] at hs; cases hs
    | send h1 h2 => rw [hw] at h1; cases h1; exact .inr ⟨_, rfl, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩)
    · exact .cut _ _
    · exact .send hw h

theorem run_ask (hw : e.run s = some w) : Run num s (.ask p q e k) tr o ↔
    Pre (.cut s) (.send (num q) w) (Pre (.cut s) (.ask (num q)) (Run num ((p, .ans (num q)) :: s) k)) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => rw [Body.stuck, hw] at hs; cases hs
    | ask h1 h2 => rw [hw] at h1; cases h1; exact .inr ⟨_, rfl, .inr ⟨_, rfl, h2⟩⟩
    | askSent h1 => rw [hw] at h1; cases h1; exact .inr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨tr, rfl, ⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩⟩)
    · exact .cut _ _
    · exact .askSent hw
    · exact .ask hw h

theorem run_alloc (hw : e.run s = some n) (hn : ∀ tr s', ¬ Run num s h tr (.fin s')) :
    Run num s (.alloc a mu e h k) tr o ↔
      Pre (.cut s) (.room (max 1 n) true) (Run num ((a, .arr (List.replicate n 0)) :: s) k) tr o ∨
        Pre (.cut s) (.room (max 1 n) false) (Run num s h) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl (.inl ⟨rfl, rfl⟩)
    | wrong hs => rw [Body.stuck, hw] at hs; cases hs
    | granted h1 h2 => rw [hw] at h1; cases h1; exact .inl (.inr ⟨_, rfl, h2⟩)
    | refused h1 h2 _ => rw [hw] at h1; cases h1; exact .inr (.inr ⟨_, rfl, h2⟩)
    | refusedOn _ h2 => exact absurd h2 (hn _ _)
  · rintro ((⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩) | (⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩))
    · exact .cut _ _
    · exact .granted hw h
    · exact .cut _ _
    · refine .refused hw h ?_
      cases o with
      | fin s' => exact absurd h (hn _ _)
      | _ => trivial

theorem run_poll {m : Nat} (hq : s.quest p = some m) (h0 : n ≠ 0) (h1 : n < wordBound)
    (hn : ∀ tr s', ¬ Run num (s.put p .gone) h tr (.fin s')) :
    Run num s (.poll x mu p n h k) tr o ↔
      Looks (.cut s) m n (fun w => Run num ((x, .word w) :: s.put p .gone) k) (Run num (s.put p .gone) h) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨0, Nat.zero_le _, rfl, rfl⟩
    | wrong hs =>
      rcases hs with hs | hs | hs
      · rw [hq] at hs; cases hs
      · exact absurd hs h0
      · exact absurd hs (Nat.not_le.mpr h1)
    | answered h1 h2 h3 h4 => rw [hq] at h1; cases h1; exact .inr (.inl ⟨_, _, _, h2, h3, rfl, h4⟩)
    | late h1 h2 _ => rw [hq] at h1; cases h1; exact .inr (.inr ⟨_, rfl, h2⟩)
    | lateOn _ h2 => exact absurd h2 (hn _ _)
    | looking h1 h2 => rw [hq] at h1; cases h1; exact .inl ⟨_, h2, rfl, rfl⟩
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, w, tr, hj, hw, rfl, h⟩ | ⟨tr, rfl, h⟩)
    · exact .looking hq hj
    · exact .answered hq hj hw h
    · refine .late hq h ?_
      cases o with
      | fin s' => exact absurd h (hn _ _)
      | _ => trivial

theorem run_ite {c : Cond} {b : Bool} {t : Body} (hb : c.run s = some b) : Run num s (.ite c t k) tr o ↔
    Seqs (Run num s (if b then t else .done)) (fun s' => Run num (s'.leave s.length) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inr ⟨.cut _ _, trivial⟩
    | wrong hs => rw [Body.stuck, hb] at hs; cases hs
    | ite h1 h2 h3 => rw [hb] at h1; cases h1; exact .inl ⟨_, _, _, rfl, h2, h3⟩
    | iteStop h1 h2 h3 => rw [hb] at h1; cases h1; exact .inr ⟨h2, h3⟩
  · rintro (⟨_, _, _, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · exact .ite hb h1 h2
    · exact .iteStop hb h1 h2

theorem run_alt {c : Cond} {b : Bool} {t u : Body} (hb : c.run s = some b) : Run num s (.alt c t u k) tr o ↔
    Seqs (Run num s (if b then t else u)) (fun s' => Run num (s'.leave s.length) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inr ⟨.cut _ _, trivial⟩
    | wrong hs => rw [Body.stuck, hb] at hs; cases hs
    | alt h1 h2 h3 => rw [hb] at h1; cases h1; exact .inl ⟨_, _, _, rfl, h2, h3⟩
    | altStop h1 h2 h3 => rw [hb] at h1; cases h1; exact .inr ⟨h2, h3⟩
  · rintro (⟨_, _, _, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · exact .alt hb h1 h2
    · exact .altStop hb h1 h2

theorem run_assert {c : Cond} (hc : c.run s = some true) : Run num s (.assert c k) tr o ↔ First s (Run num s k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => exact absurd hc hs
    | assert _ h => exact .inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .cut _ _
    · exact .assert hc h

end source

section lines

variable {R : Regs} {k x e : KCode} {r z v c a s w m p : Nat} {tr : List Exchange} {o : End}

theorem lines_send (h : R.num z = c) :
    Lines R (.atom (.send z v c) k) tr o ↔ Pre .cut (.send c (R.num v)) (Lines R k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨rfl, rfl⟩
    | atom hd hl => cases hd; exact .inr ⟨_, rfl, hl⟩
    | breaks hb => exact absurd h hb
  · rintro (⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩)
    · exact .cut _ _
    · exact .atom (.send h) hl

theorem lines_ask : Lines R (.atom (.ask z) k) tr o ↔ Pre .cut (.ask (R.num z)) (Lines R k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨rfl, rfl⟩
    | atom hd hl => cases hd; exact .inr ⟨_, rfl, hl⟩
    | breaks hb => exact hb.elim
  · rintro (⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩)
    · exact .cut _ _
    · exact .atom .ask hl

theorem lines_alloc (h : R.num w ≠ 0) : Lines R (.atom (.allocS a s w) k) tr o ↔
    Pre .cut (.room (R.num w) true)
      (Lines ((R.setArr a (some (List.replicate (R.num w) 0))).set s 1) k) tr o ∨
    Pre .cut (.room (R.num w) false) (Lines ((R.setArr a none).set s 0) k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl (.inl ⟨rfl, rfl⟩)
    | atom hd hl =>
      cases hd with
      | granted => exact .inl (.inr ⟨_, rfl, hl⟩)
      | refused => exact .inr (.inr ⟨_, rfl, hl⟩)
    | breaks hb => exact absurd hb h
  · rintro ((⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩) | (⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩))
    · exact .cut _ _
    · exact .atom (.granted h) hl
    · exact .cut _ _
    · exact .atom (.refused h) hl

theorem lines_cond : Lines R (.cond r x k) tr o ↔
    Seqt (Lines R (if R.num r = 0 then .done else x)) (fun S => Lines S k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inr ⟨.cut _ _, trivial⟩
    | cond h1 h2 => exact .inl ⟨_, _, _, rfl, h1, h2⟩
    | condStop h1 h2 => exact .inr ⟨h1, h2⟩
  · rintro (⟨_, _, _, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · exact .cond h1 h2
    · exact .condStop h1 h2

theorem lines_alt : Lines R (.alt r x e k) tr o ↔
    Seqt (Lines R (if R.num r = 0 then e else x)) (fun S => Lines S k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inr ⟨.cut _ _, trivial⟩
    | alt h1 h2 => exact .inl ⟨_, _, _, rfl, h1, h2⟩
    | altStop h1 h2 => exact .inr ⟨h1, h2⟩
  · rintro (⟨_, _, _, rfl, h1, h2⟩ | ⟨h1, h2⟩)
    · exact .alt h1 h2
    · exact .altStop h1 h2

end lines

end Gabbro.Core.Lang.M0a
