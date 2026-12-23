module

public import Core.Trusted.Proofs.Satisfied.Noise

/-!
  The runs of the noisy release: the adversary answers the private question with `x`, and after the bit is out it lets
  the thread end only where the bit is one.
-/

@[expose] public section

namespace Gabbro.Core.Satisfied

open Gabbro.Core.Goal
open Gabbro.Core.S (LoneAct Lone Play)

/-- What happens at each step for the private answer `x` and the draw `d`: after the bit is out the adversary lets the
    thread end where the bit is one, and lets nothing happen where it is zero. -/
def noisyAct (x d : Nat) : Nat → LoneAct
  | 0 => .run (.movRI .rax 0)
  | 1 => .run (.movRI .rdi 0)
  | 2 => .wait
  | 3 => .offer
  | 4 => .answer x
  | 5 => .run (.movRR .rbx .rax)
  | 6 => .run (.movRI .rax 0)
  | 7 => .run (.movRI .rdi 1)
  | 8 => .wait
  | 9 => .offer
  | 10 => .answer d
  | 11 => .run (.movRR .rdx .rax)
  | 12 => .run (.alu .add .rdx .rbx)
  | 13 => .run (.movRI .rax 1)
  | 14 => .run (.alu .and .rdx .rax)
  | 15 => .run (.movRI .rdi 0)
  | 16 => .run (.movRI .rsi 0)
  | 17 => .run (.movRI .r10 0)
  | 18 => .run (.movRI .r8 0)
  | 19 => .answer 0
  | 20 => if (x + d) % 2 = 1 then .run (.movRI .rax 4) else .idle
  | 21 => if (x + d) % 2 = 1 then .answer 0 else .idle
  | _ => .idle

/-- The script for the private answer `x`. -/
def noisyPlay (x : Nat) : Play :=
  ⟨10, [1, 3, 1, 3], ⟨S.Thread.start noisyOs.startRegs noisyOs.startFlags, [], []⟩, noisyAct x⟩

variable {hw : S.SHw} {D : S.SDecl}

theorem of_false {b : Bool} {p : Prop} (h : b = false) (h' : b = true) : p :=
  absurd (h.symm.trans h') Bool.false_ne_true

theorem noisy_act_out {x d : Nat} (h : (x + d) % 2 = 1) :
    noisyAct x d 20 = .run (.movRI .rax 4) ∧ noisyAct x d 21 = .answer 0 := ⟨if_pos h, if_pos h⟩

theorem noisy_act_idle {x d : Nat} (h : ¬(x + d) % 2 = 1) {n : Nat} (hn : 20 ≤ n) : noisyAct x d n = .idle := by
  match n, hn with
  | 20, _ => exact if_neg h
  | 21, _ => exact if_neg h
  | n + 22, _ => rfl

theorem noisy_path_out {x d : Nat} (h : (x + d) % 2 = 1) : (noisyPlay x).path noisyOs hw d 21 =
    ((noisyPlay x).path noisyOs hw d 20).next noisyOs hw (.run (.movRI .rax 4)) :=
  congrArg (((noisyPlay x).path noisyOs hw d 20).next noisyOs hw) (noisy_act_out h).1

/-- What happens once the bit is out: the thread ends where it is one. -/
theorem noisy_late (x d : Nat) {n : Nat} (hn : 20 ≤ n) :
    ((noisyPlay x).mv noisyOs hw d n).1 = if (x + d) % 2 = 1 then
      (if n = 20 then some (.exec 0 16) else if n = 21 then
        some (.call 0 4 ((noisyPlay x).path noisyOs hw d 21).t.args 0 []) else none)
      else none := by
  by_cases h : (x + d) % 2 = 1
  · rw [if_pos h]
    match n, hn with
    | 20, _ =>
      show S.Lone.event _ (noisyAct x d 20) = _
      rw [(noisy_act_out h).1]
      rfl
    | 21, _ =>
      show S.Lone.event _ (noisyAct x d 21) = _
      rw [(noisy_act_out h).2, noisy_path_out h]
      rfl
    | n + 22, _ =>
      rw [if_neg (Nat.ne_of_gt (Nat.lt_add_left n (by decide))), if_neg (Nat.ne_of_gt (Nat.lt_add_left n (by decide)))]
      rfl
  · rw [if_neg h]
    show S.Lone.event _ (noisyAct x d n) = _
    rw [noisy_act_idle h hn]
    rfl

theorem noisy_quiet {x d n : Nat} (hn : 20 ≤ n) :
    S.drawS (noisyImg D) ((noisyPlay x).mv noisyOs hw d n) = none := by
  rw [S.drawS, noisy_late x d hn]
  by_cases h : (x + d) % 2 = 1
  · rw [if_pos h]
    by_cases h1 : n = 20
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n = 21
      · rw [if_pos h2]
        rfl
      · rw [if_neg h2]
  · rw [if_neg h]

theorem noisy_fits (H : NoisyDecl D) {x : Nat} (hx : x < 2) : (noisyPlay x).Fits (noisyImg D) noisyOs hw where
  fresh := rfl
  start := rfl
  before d n hn := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
    | n + 10, h => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 10 n))
  draw _ := rfl
  asked := by
    show (if D.random 1 = [] then none else some (D.random 1)) = _
    rw [H.random]
    rfl
  other d n hd hn := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _
    | 17, _ | 18, _ | 19, _ => rfl
    | 10, h => exact absurd rfl h
    | 4, _ =>
      show (if D.random 0 = [] then none else some (D.random 0)) = _
      rw [H.random]
      rfl
    | n + 20, _ => exact noisy_quiet (Nat.le_add_left 20 n)
  zero := by
    rintro _ ⟨⟩
    exact ⟨Nat.succ_pos 3, Nat.one_pos⟩
  can d n hd := by
    have hd64 : d < 2 ^ 64 := Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (n := 2) (i := 2) Nat.two_pos (by omega))
    have hx64 : x < 2 ^ 64 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (i := 1) Nat.two_pos (by omega))
    match n with
    | 0 | 1 | 5 | 6 | 7 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | 2 | 8 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 3 | 9 => exact ⟨rfl, rfl, rfl⟩
    | 4 => exact ⟨rfl, rfl, rfl, hx64, fun _ => ⟨rfl, List.mem_cons_self⟩, rfl, rfl, rfl, rfl, rfl, rfl, hx64⟩
    | 10 => exact ⟨rfl, rfl, rfl, hd64, fun _ => ⟨rfl, List.mem_cons_self⟩, rfl, rfl, rfl, rfl, rfl, rfl, hd64⟩
    | 19 => exact ⟨rfl, rfl, rfl, Nat.two_pow_pos 64, of_false rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩
    | n + 20 =>
      by_cases hb : (x + d) % 2 = 1
      · match n with
        | 0 =>
          show S.Lone.Can _ _ _ _ (noisyAct x d 20)
          rw [(noisy_act_out hb).1]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | 1 =>
          show S.Lone.Can _ _ _ _ (noisyAct x d 21)
          rw [(noisy_act_out hb).2, noisy_path_out hb]
          exact ⟨rfl, rfl, rfl, Nat.two_pow_pos 64, of_false rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl⟩
        | n + 2 => exact True.intro
      · show S.Lone.Can _ _ _ _ (noisyAct x d (n + 20))
        rw [noisy_act_idle hb (Nat.le_add_left 20 n)]
        exact True.intro

end Gabbro.Core.Satisfied
