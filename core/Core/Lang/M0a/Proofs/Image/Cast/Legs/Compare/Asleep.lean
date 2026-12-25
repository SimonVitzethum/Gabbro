module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Speech
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Kept

/-
  A thread that waits stands at the call it waits in (`Cast.asleep`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {k n : Nat} {t t' : S.Thread}
  {tr : S.STrace} {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}

theorem Hosted.looks_only (H : Hosted img os hw) {args : List Nat} (h : os.looks n args = true) : n = 9 := by
  obtain ⟨c, hk, hio, _⟩ := H.keeps
  rw [(hk.looksAgree _ _).1, hio] at h
  exact (decide_eq_true_iff.mp h).1

/-- No instruction puts its thread to sleep. -/
theorem exec_awake {starts : Nat} {m m' : S.Bytes} {i : S.SInstr} (h : S.Exec hw starts m t i t' m') :
    t'.blocked = t.blocked := by
  cases h with
  | locked l => cases l <;> rfl
  | _ => rfl

/-- **A thread that sleeps stands at a wait.** -/
theorem Cast.asleep (O : Z.Ok img os hw Q)
    (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) : ∀ n ≤ tr.length, ∀ k t,
      (V n).threads k = some t → t.blocked = true → img.code t.rip = some .syscall ∧ t.reg .rax = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ k t h1 h2
    rw [h.state] at h1
    replace h1 : (if k = 0 then some (S.Thread.start os.startRegs os.startFlags) else none) = some t := h1
    split at h1 <;> cases h1
    cases h2
  | succ n ih =>
    intro hn k t h1 h2
    have ih := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, he⟩ := Cast.went h hn hq
    have keep : ∀ {j u u'}, (V n).threads j = some u → (if k = j then some u' else (V n).threads k) = some t →
        (u'.blocked = true → img.code u'.rip = some .syscall ∧ u'.reg .rax = 0) →
        img.code t.rip = some .syscall ∧ t.reg .rax = 0 := fun {j u u'} _ h4 h5 => by
      split at h4
      · cases h4
        exact h5 h2
      · exact ih k t h4 h2
    generalize V (n + 1) = s' at hs h1
    cases hs with
    | exec a1 a2 a3 a4 a5 a6 =>
      exact keep a1 h1 fun h3 => nomatch a3.symm.trans ((exec_awake a6).symm.trans h3)
    | @drain j u _ _ a1 => exact keep a1 h1 fun h3 => ih j u a1 h3
    | flush a1 _ a3 => exact keep a1 h1 fun h3 => nomatch a3.symm.trans h3
    | wait a1 _ a3 a4 => exact keep a1 h1 fun _ => ⟨a3, O.host.blocks_only a4⟩
    | intr a1 => exact keep a1 h1 nofun
    | @miss j u a1 _ a3 a4 =>
      refine keep a1 h1 fun h3 => ?_
      cases (O.host.looks_only a4).symm.trans (ih j u a1 h3).2
    | @call j r u ps a1 =>
      by_cases h3 : k = j
      · subst h3
        replace h1 : (if k = k then some _ else _) = some t := h1
        rw [if_pos rfl] at h1
        cases h1
        cases h2
      · replace h1 : (if k = j then _ else _) = some t := h1
        rw [if_neg h3] at h1
        split at h1
        · split at h1
          · cases h1
            cases h2
          · exact ih k t h1 h2
        · exact ih k t h1 h2
    | crash =>
      replace h1 : (if k = 0 then some _ else none) = some t := h1
      split at h1 <;> cases h1
      cases h2
    | _ => first | exact ih k t h1 h2 | (rcases he with ⟨h3, _⟩ | ⟨h3, _⟩ <;> cases h3)

end Gabbro.Core.Lang.M0a.OnS
