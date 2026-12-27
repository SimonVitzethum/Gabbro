module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Order

/-
  Every step of S leads from a stage of `Stage` to another one: the thread executes at most the instruction the
  environment leads it to, and what it stored is gone from memory before it can read it back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section steps

variable {p : String} {s s' : S.SState} {e : S.SEv} {E E' : List S.SEv} {R R' : List Rec} {t : S.Thread}

theorem One.nought (U : One s t) (hb : t.buf = []) (h : ∀ x, s.mem x = 0) : Zeroed s :=
  ⟨h, fun j u hu => by rw [(U.at hu).2]; exact hb⟩

theorem One.same (U : One s t) (h : s'.threads = s.threads) (h1 : s'.stopping = s.stopping) : One s' t :=
  ⟨by rw [h]; exact U.first, by rw [h]; exact U.only, U.entry, U.runs, h1.trans U.quiet⟩

theorem set_nought (B : ∀ x, x ≠ 64 → s.mem x = 0) (x : Nat) : S.setByte s.mem 64 0 x = 0 := by
  unfold S.setByte
  split
  · rfl
  · exact B x (by assumption)

theorem landed_speck (h : ∀ x, s.mem x = 0) : ∀ x, x ≠ 64 → onWay.apply s.mem x = 0 := by
  intro x hx
  unfold S.Pending.apply
  split
  · rename_i h1
    obtain ⟨h1, h2⟩ := h1
    have h1 : 64 ≤ x := h1
    have h2 : x < 64 + 8 := h2
    obtain ⟨j, rfl⟩ : ∃ j, x = 64 + j := ⟨x - 64, by omega⟩
    show (S.bytesOf 1).getD (64 + j - 64) 0 % 256 = 0
    rw [Nat.add_sub_cancel_left]
    match j, hx with
    | 0, hx => exact (hx rfl).elim
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | j + 8, _ => omega
  · exact h x

/-- The step of a thread at address `100`, where there is no instruction. -/
theorem One.stuck (T : Steered p) (U : One s t) (hr : t.rip = 100)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hm : mover e = some 0) : ∃ k, e = .trap k := by
  have h0 : (stage.simage p).code t.rip = none := by
    rw [(image_of T.code _).1, hr]
    rfl
  rcases U.moves h hm with ⟨-, i, h3⟩ | h3 | h3 | ⟨o, h3⟩
  · rw [h0] at h3
    cases h3
  · exact h3
  · rw [h0] at h3
    cases h3
  · rw [h0] at h3
    cases h3

theorem Stage.trap {k : Nat} (h : S.SStep (stage.simage p).code (textHost p) faultHw s (.trap k) s')
    (hE : (envOf (.trap k)).toList ++ E' = E) (hR : (recordOf (stage.simage p) 0 (s, .trap k)).toList ++ R' = R)
    (hp : ∀ e ∈ E, e ∈ pushes) (hn : R ≠ []) : Stage s' E' R' := by
  have h1 : recordOf (stage.simage p) 0 (s, .trap k) = none := by
    show (if _ then none else none) = _
    split <;> rfl
  rw [h1] at hR
  cases hE
  cases hR
  match R', hn with
  | r :: R', _ => exact .over _ r R' (trapped_done h) hp

/-- The steps from the start: the thread executes the first instruction, or the environment aims it. -/
theorem Stage.from_begin (T : Steered p) (U : One s t) (B : Zeroed s) (hr : t.rip = 0)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = pushes)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [stores₁, loads₁]) : Stage s' E' R' := by
  have hb := B.buf _ _ U.first
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · rcases U.acts T h hm (i := .movRI .rax 0) (by rw [hr]; rfl) nofun nofun with ⟨k, rfl⟩ |
      ⟨rfl, h1, t', m, h2, h3, h4, h5⟩
    · exact .trap h hE hR (fun _ h => h) nofun
    · rw [h1] at hR
      cases hE
      cases hR
      cases h2
      have U' := U.put h5 rfl U.runs h4
      exact .bare _ _ U' (U'.nought hb (by rw [h3]; exact B.mem)) fun _ h => h
  · rw [he] at hE
    cases hE
    rw [unmoved_rec rfl] at hR
    cases hR
    cases h with
    | glitch _ _ h1 =>
      obtain rfl := (U.at h1).2.symm
      exact .aimed (t.set .rax 64) (U.put rfl rfl U.runs rfl)
        (One.nought (t := t.set .rax 64) (U.put rfl rfl U.runs rfl) hb B.mem) hr rfl
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .begin t U' (U'.nought hb (by rw [hmem]; exact B.mem)) hr

theorem Stage.from_aimed (T : Steered p) (U : One s t) (B : Zeroed s) (hr : t.rip = 0) (ha : t.reg .rax = 64)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = pushes.drop 1)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [stores₁, loads₁]) : Stage s' E' R' := by
  have hb := B.buf _ _ U.first
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · rcases U.acts T h hm (i := .movRI .rax 0) (by rw [hr]; rfl) nofun nofun with ⟨k, rfl⟩ |
      ⟨rfl, h1, t', m, h2, h3, h4, h5⟩
    · exact .trap h hE hR (fun _ h => .tail _ h) nofun
    · rw [h1] at hR
      cases hE
      cases hR
      cases h2
      have U' := U.put h5 rfl U.runs h4
      exact .bare _ _ U' (U'.nought hb (by rw [h3]; exact B.mem)) fun _ h => .tail _ h
  · rw [he] at hE
    cases hE
    rw [unmoved_rec rfl] at hR
    cases hR
    cases h with
    | glitchPc _ _ _ h1 =>
      obtain rfl := (U.at h1).2.symm
      exact .ready _ (U.put rfl rfl U.runs rfl)
        (One.nought (U.put (t' := jumped t .rcx 1 68) rfl rfl U.runs rfl) hb B.mem) rfl ha rfl
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .aimed t U' (U'.nought hb (by rw [hmem]; exact B.mem)) hr ha

/-- At the store: the thread stores the word, or the environment takes it away. -/
theorem Stage.from_ready (T : Steered p) (U : One s t) (B : Zeroed s) (hr : t.rip = 68) (ha : t.reg .rax = 64)
    (hc : t.reg .rcx = 1) (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s')
    (hE : (envOf e).toList ++ E' = pushes.drop 2)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [stores₁, loads₁]) : Stage s' E' R' := by
  have hb := B.buf _ _ U.first
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · rcases U.acts T h hm (i := .store ⟨.rax, 0⟩ .rcx) (by rw [hr]; rfl) nofun nofun with ⟨k, rfl⟩ |
      ⟨rfl, h1, t', m, h2, h3, h4, h5⟩
    · exact .trap h hE hR (fun _ h => .tail _ (.tail _ h)) nofun
    · rw [h1] at hR
      cases hE
      cases hR
      cases h2
      refine .sent _ (U.put h5 rfl U.runs h4) (by rw [h3]; exact B.mem) ?_ (congrArg (· + 1) hr)
      show t.buf ++ [⟨S.word (t.reg .rax + 0), S.bytesOf (t.reg .rcx)⟩] = _
      rw [hb, ha, hc]
      rfl
  · rw [he] at hE
    cases hE
    rw [unmoved_rec rfl] at hR
    cases hR
    cases h with
    | glitchPc _ _ _ h1 =>
      obtain rfl := (U.at h1).2.symm
      exact .early _ 3 (U.put rfl rfl U.runs rfl)
        (One.nought (U.put (t' := jumped t .rcx 1 100) rfl rfl U.runs rfl) hb B.mem) rfl (.inl rfl)
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .ready t U' (U'.nought hb (by rw [hmem]; exact B.mem)) hr ha hc

theorem Stage.from_early (T : Steered p) (U : One s t) (B : Zeroed s) (hr : t.rip = 100) {n : Nat} (hn : n = 3 ∨ n = 4)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = pushes.drop n)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [stores₁, loads₁]) : Stage s' E' R' := by
  have hb := B.buf _ _ U.first
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · obtain ⟨k, rfl⟩ := U.stuck T hr h hm
    exact .trap h hE hR (fun _ h => List.mem_of_mem_drop h) nofun
  · rw [he] at hE
    rcases hn with rfl | rfl <;> cases hE <;> rw [unmoved_rec rfl] at hR <;> cases hR
    · cases h with
      | fault =>
        exact .early t 4 (U.same rfl rfl) (One.nought (U.same rfl rfl) hb (set_nought fun x _ => B.mem x)) hr (.inr rfl)
    · cases h with
      | glitchPc _ _ _ h1 =>
        obtain rfl := (U.at h1).2.symm
        exact .lost _ (U.put rfl rfl U.runs rfl)
          (One.nought (U.put (t' := jumped t .rbp 64 34) rfl rfl U.runs rfl) hb B.mem) rfl rfl
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .early t n U' (U'.nought hb (by rw [hmem]; exact B.mem)) hr hn

theorem Stage.from_lost (T : Steered p) (U : One s t) (B : Zeroed s) (hr : t.rip = 34) (ha : t.reg .rbp = 64)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = [])
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [stores₁, loads₁]) : Stage s' E' R' := by
  have hb := B.buf _ _ U.first
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · rcases U.acts T h hm (i := .load .rdi ⟨.rbp, 0⟩) (by rw [hr]; rfl) nofun nofun with ⟨k, rfl⟩ | ⟨rfl, h1, -⟩
    · exact .trap h hE hR nofun nofun
    · rw [h1] at hR
      have h2 : S.word (t.reg .rbp + 0) = 0 := congrArg (fun r : Rec => r.2.1) (List.cons.inj hR).1
      rw [ha] at h2
      cases h2
  · rw [he] at hE
    cases hE
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .lost t U' (U'.nought hb (by rw [hmem]; exact B.mem)) hr ha

end steps

end Gabbro.Core.Lang.M0a
