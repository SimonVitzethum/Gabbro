module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Base
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Serial
public import Core.Lang.M0a.Proofs.Image.Compare.Reads

/-
  What straight code makes known of the thread that runs it: the words of its registers as far as they come from the
  code (`Lore`), whatever the thread reads and whatever others do. An instruction leads from what is known before it to
  what is known behind it (`learn`), and where that is told the thread can take it (`Lore.Of.goes`) and has no other way
  (`Lore.Of.exec`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What is known of a thread: the words of registers, the last written first, and the flags. -/
structure Lore where
  regs : List (S.GReg × Option Nat)
  flags : Option S.Flags

/-- What is known of register `q`. -/
def regWord : List (S.GReg × Option Nat) → S.GReg → Option Nat
  | [], _ => none
  | (d, v) :: l, q => if d = q then v else regWord l q

/-- The thread is as `K` tells. -/
structure Lore.Of (K : Lore) (t : S.Thread) : Prop where
  regs : ∀ q v, regWord K.regs q = some v → t.reg q = v
  flags : ∀ f, K.flags = some f → t.flags = f

/-- Register `d` is written with `v`. -/
def Lore.put (K : Lore) (d : S.GReg) (v : Option Nat) : Lore := ⟨(d, v.map S.word) :: K.regs, K.flags⟩

/-- What is known behind an instruction; none where the code is not straight. The call that starts a thread is answered
    with `1`. -/
def learn : S.SInstr → Lore → Option Lore
  | .movRI d w, K => some (K.put d (some w))
  | .movRR d q, K => some (K.put d (regWord K.regs q))
  | .load d _, K => some (K.put d none)
  | .store _ _, K => some K
  | .alu f d q, K => some
      ⟨(d, ((regWord K.regs d).bind fun a => (regWord K.regs q).map (f.eval a)).map S.word) :: K.regs, none⟩
  | .cmp a b, K => some ⟨K.regs, (regWord K.regs a).bind fun x => (regWord K.regs b).map (S.cmpFlags x)⟩
  | .jcc cc _, K => match K.flags with
    | some f => if cc.holds f then none else some K
    | none => none
  | .mfence, K => some K
  | .syscall, K => if regWord K.regs .rax = some 3 then
      some ⟨(.r11, none) :: (.rcx, none) :: (.rax, some 1) :: K.regs.map fun x => (x.1, x.2.map S.word), none⟩ else none
  | _, _ => none

section lore

variable {K K' : Lore} {t u : S.Thread} {i : S.SInstr} {hw : S.SHw} {m m' : S.Bytes} {st : Nat}

theorem Lore.Of.put (H : K.Of t) (d : S.GReg) {v : Nat} {w : Option Nat} (h : ∀ x, w = some x → x = v) :
    (K.put d w).Of (t.set d v) := by
  refine ⟨fun q x h1 => ?_, H.flags⟩
  have h1 : (if d = q then w.map S.word else regWord K.regs q) = some x := h1
  show (if q = d then S.word v else t.reg q) = x
  split at h1
  · rename_i h2
    rw [if_pos h2.symm]
    obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
    rw [h y h3]
  · rename_i h2
    rw [if_neg fun h3 => h2 h3.symm]
    exact H.regs q x h1

theorem Lore.Of.next (H : K.Of t) : K.Of t.next := ⟨H.regs, H.flags⟩

/-- The words of registers alone. -/
theorem Lore.Of.flag (H : K.Of t) {f : S.Flags} {o : Option S.Flags} (h : ∀ g, o = some g → f = g) :
    (⟨K.regs, o⟩ : Lore).Of { t with flags := f } := ⟨H.regs, h⟩

/-- What the instruction puts into the buffer. -/
def buffered (t : S.Thread) : S.SInstr → List S.Pending
  | .store o r => [⟨t.addr o, S.bytesOf (t.reg r)⟩]
  | _ => []

/-- What the thread is behind the instruction, as far as nothing else changes. -/
structure Goes₁ (t u : S.Thread) (i : S.SInstr) (m m' : S.Bytes) : Prop where
  rip : u.rip = t.rip + 1
  done : u.done = t.done
  blocked : u.blocked = t.blocked
  entry : u.entry = t.entry
  buf : u.buf = t.buf ++ buffered t i
  mem : m' = m

/-- The thread takes the one way the code leads. -/
theorem Lore.Of.exec (H : K.Of t) (hl : learn i K = some K') (h : S.Exec hw st m t i u m') :
    K'.Of u ∧ Goes₁ t u i m m' := by
  have go : ∀ {v : S.Thread}, v.done = t.done → v.blocked = t.blocked → v.entry = t.entry → v.buf = t.buf →
      v.rip = t.rip + 1 → buffered t i = [] → Goes₁ t v i m m := fun h1 h2 h3 h4 h5 h6 =>
    ⟨h5, h1, h2, h3, by rw [h6, List.append_nil]; exact h4, rfl⟩
  cases h with
  | movRI d w => cases hl; exact ⟨(H.put d fun x h => (Option.some.inj h).symm).next, go rfl rfl rfl rfl rfl rfl⟩
  | movRR d q => cases hl; exact ⟨(H.put d fun x h => (H.regs q x h).symm).next, go rfl rfl rfl rfl rfl rfl⟩
  | load d o => cases hl; exact ⟨(H.put d (w := none) nofun).next, go rfl rfl rfl rfl rfl rfl⟩
  | store o r => cases hl; exact ⟨⟨H.regs, H.flags⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | alu f d q fr =>
    cases hl
    refine ⟨((H.put d fun x h => ?_).next).flag nofun, go rfl rfl rfl rfl rfl rfl⟩
    obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    rw [H.regs _ _ h1, H.regs _ _ h3]
  | cmp a b =>
    cases hl
    refine ⟨H.next.flag fun g h => ?_, go rfl rfl rfl rfl rfl rfl⟩
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    rw [H.regs _ _ h1, H.regs _ _ h3]
  | jccTaken cc k h =>
    unfold learn at hl
    dsimp only at hl
    split at hl
    · rename_i f hf
      rw [H.flags f hf] at h
      rw [if_pos h] at hl
      cases hl
    · cases hl
  | jccNext cc k h =>
    unfold learn at hl
    dsimp only at hl
    split at hl
    · rename_i f hf
      split at hl
      · cases hl
      · cases hl
        exact ⟨H.next, go rfl rfl rfl rfl rfl rfl⟩
    · cases hl
  | mfence h => cases hl; exact ⟨H.next, go rfl rfl rfl rfl rfl rfl⟩
  | _ => cases hl

/-- The thread can take it. -/
theorem Lore.Of.goes (H : K.Of t) (hl : learn i K = some K') (h1 : i ≠ .syscall) (h2 : i = .mfence → t.buf = []) :
    ∃ u, S.Exec hw st m t i u m := by
  cases i with
  | movRI d w => exact ⟨_, .movRI d w⟩
  | movRR d q => exact ⟨_, .movRR d q⟩
  | load d o => exact ⟨_, .load d o⟩
  | store o r => exact ⟨_, .store o r⟩
  | alu f d q => exact ⟨_, .alu f d q flat⟩
  | cmp a b => exact ⟨_, .cmp a b⟩
  | jcc cc k =>
    unfold learn at hl
    dsimp only at hl
    split at hl
    · rename_i f hf
      split at hl
      · cases hl
      · rename_i h
        exact ⟨_, .jccNext cc k (by rw [H.flags f hf]; exact Bool.eq_false_iff.mpr h)⟩
    · cases hl
  | mfence => exact ⟨_, .mfence (h2 rfl)⟩
  | syscall => exact absurd rfl h1
  | _ => cases hl

end lore

/-- What is known behind the instructions `l`. -/
def Lore.after : List S.SInstr → Lore → Option Lore
  | [], K => some K
  | i :: l, K => (learn i K).bind (Lore.after l)

theorem Lore.after_take : ∀ {l : List S.SInstr} {a : Nat} {i : S.SInstr} {K : Lore}, l[a]? = some i →
    Lore.after (l.take (a + 1)) K = (Lore.after (l.take a) K).bind (learn i)
  | [], _, _, _, h => by cases h
  | j :: l, 0, i, K, h => by
    cases h
    show (learn j K).bind some = learn j K
    cases learn j K <;> rfl
  | j :: l, a + 1, i, K, h => by
    have h : l[a]? = some i := h
    show (learn j K).bind (Lore.after (l.take (a + 1))) = ((learn j K).bind (Lore.after (l.take a))).bind (learn i)
    rw [Option.bind_assoc]
    congr 1
    funext K'
    exact Lore.after_take h

/-- Where the end is known, everything before it is. -/
theorem Lore.after_some {l : List S.SInstr} {K : Lore} : ∀ {n : Nat}, (Lore.after (l.take n) K).isSome = true →
    ∀ {a : Nat}, a < n → n ≤ l.length → ∃ i K' K'', l[a]? = some i ∧ Lore.after (l.take a) K = some K' ∧
      learn i K' = some K''
  | 0, _, a, h, _ => absurd h (Nat.not_lt_zero a)
  | n + 1, h, a, ha, hn => by
    have h1 : l[n]? = some l[n] := List.getElem?_eq_getElem hn
    rw [Lore.after_take h1] at h
    obtain ⟨K'', h2⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨K', h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h5 | rfl
    · exact Lore.after_some (by rw [h3]; rfl) h5 (Nat.le_of_succ_le hn)
    · exact ⟨_, K', K'', h1, h3, h4⟩

end Gabbro.Core.Lang.M0a
