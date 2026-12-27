module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Still

/-
  Where nobody but the program acts, the small text never leaves its loop: `Spinning` says what its registers hold at
  each address up to the end of the loop, and every instruction keeps it (`spinning_step`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The thread is before the end of the loop, on its way to it or in it. -/
structure Spinning (t : S.Thread) : Prop where
  runs : t.done = false
  awake : t.blocked = false
  empty : t.buf = []
  place : t.rip < 23
  nought : 9 ≤ t.rip → t.reg .r8 = 0
  one : t.rip = 18 ∨ t.rip = 20 → t.reg .rax = 1
  kept : 19 ≤ t.rip → t.reg .rbx = 1
  apart : t.rip = 21 → t.flags.zf = false

/-- What an instruction of the text does to a thread. -/
def after : S.SInstr → S.Thread → S.Thread
  | .movRI d w, t => (t.set d w).next
  | .movRR d s, t => (t.set d (t.reg s)).next
  | .cmp a b, t => { t.next with flags := S.cmpFlags (t.reg a) (t.reg b) }
  | .jmp k, t => { t with rip := k }
  | .jcc cc k, t => if cc.holds t.flags = true then { t with rip := k } else t.next
  | _, t => t

/-- The instructions up to the end of the loop. -/
def easy : S.SInstr → Bool
  | .movRI .. | .movRR .. | .cmp .. | .jmp .. | .jcc .. => true
  | _ => false

theorem easy_exec {hw : S.SHw} {n : Nat} {m : S.Bytes} {t : S.Thread} {i : S.SInstr} (h : easy i = true) :
    S.Exec hw n m t i (after i t) m := by
  cases i <;> try cases h
  · exact .movRI _ _
  · exact .movRR _ _
  · exact .cmp _ _
  · exact .jmp _
  · rename_i cc k
    unfold after
    dsimp only
    split
    · exact .jccTaken _ _ (by assumption)
    · exact .jccNext _ _ (Bool.not_eq_true _ |>.mp (by assumption))

theorem easy_only {hw : S.SHw} {n : Nat} {m m' : S.Bytes} {t t' : S.Thread} {i : S.SInstr} (h : easy i = true)
    (hx : S.Exec hw n m t i t' m') : t' = after i t ∧ m' = m := by
  cases hx <;> first | exact ⟨rfl, rfl⟩ | cases h; done | skip
  · rename_i h1
    exact ⟨(if_pos h1).symm, rfl⟩
  · rename_i h1
    exact ⟨(if_neg (by rw [h1]; exact Bool.false_ne_true)).symm, rfl⟩

/-- The instructions of the text up to the end of the loop, none of them marked. -/
theorem spin_line : ∀ n, n < 23 → ∃ i, (KCode.whole.image spinTree)[n]? = some (i, none) ∧ easy i = true ∧
    i.encodable = true
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ => ⟨_, rfl, rfl, rfl⟩
  | _ + 23, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left ..))

theorem spinning_step {t : S.Thread} (B : Spinning t) : ∀ n i, t.rip = n →
    (KCode.whole.image spinTree)[n]? = some (i, none) → Spinning (after i t) := by
  have go : ∀ {t' : S.Thread} (m : Nat), t'.done = t.done → t'.blocked = t.blocked → t'.buf = t.buf → t'.rip = m →
      m < 23 → (9 ≤ m → t'.reg .r8 = 0) → (m = 18 ∨ m = 20 → t'.reg .rax = 1) → (19 ≤ m → t'.reg .rbx = 1) →
      (m = 21 → t'.flags.zf = false) → Spinning t' := fun m h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    subst h4
    exact ⟨h1.trans B.runs, h2.trans B.awake, h3.trans B.empty, h5, h6, h7, h8, h9⟩
  have nx : ∀ {n m : Nat}, t.rip = n → n + 1 = m → t.rip + 1 = m := fun h1 h2 => by rw [h1, h2]
  intro n i hn hi
  have r8 : 9 ≤ n → t.reg .r8 = 0 := fun h => B.nought (hn ▸ h)
  have rbx : 19 ≤ n → t.reg .rbx = 1 := fun h => B.kept (hn ▸ h)
  have rax : n = 18 ∨ n = 20 → t.reg .rax = 1 := fun h => B.one (hn ▸ h)
  match n, B.place with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    cases hi
    exact go _ rfl rfl rfl (nx hn rfl) (by omega) (by omega) (by omega) (by omega) (by omega)
  | 8, _ =>
    cases hi
    exact go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => rfl) (by omega) (by omega) (by omega)
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ =>
    cases hi
    exact go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => r8 (by omega)) (by omega) (by omega) (by omega)
  | 17, _ =>
    cases hi
    exact go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => r8 (by omega)) (fun _ => rfl) (by omega) (by omega)
  | 18, _ =>
    cases hi
    refine go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => r8 (by omega)) (by omega) (fun _ => ?_) (by omega)
    show S.word (t.reg .rax) = 1
    rw [rax (.inl rfl)]
    rfl
  | 19, _ =>
    cases hi
    refine go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => r8 (by omega)) (fun _ => ?_) (fun _ => rbx (by omega))
      (by omega)
    show S.word (t.reg .rbx) = 1
    rw [rbx (Nat.le_refl _)]
    rfl
  | 20, _ =>
    cases hi
    refine go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => r8 (by omega)) (by omega) (fun _ => rbx (by omega))
      (fun _ => ?_)
    show (S.cmpFlags (t.reg .rax) (t.reg .r8)).zf = false
    rw [rax (.inr rfl), r8 (by omega)]
    rfl
  | 21, _ =>
    cases hi
    show Spinning (if t.flags.zf = true then _ else t.next)
    rw [if_neg (by rw [B.apart hn]; exact Bool.false_ne_true)]
    exact go _ rfl rfl rfl (nx hn rfl) (by omega) (fun _ => r8 (by omega)) (by omega) (fun _ => rbx (by omega))
      (by omega)
  | 22, _ =>
    cases hi
    exact go 19 rfl rfl rfl rfl (by omega) (fun _ => r8 (by omega)) (by omega) (fun _ => rbx (by omega)) (by omega)
  | _ + 23, h => exact absurd (hn ▸ h) (Nat.not_lt.mpr (Nat.le_add_left ..))

end Gabbro.Core.Lang.M0a
