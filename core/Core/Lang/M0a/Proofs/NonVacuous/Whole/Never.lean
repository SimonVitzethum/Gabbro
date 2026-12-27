module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Stages

/-
  The stages after the store, and the end: no run in which stores reach memory at once shows the word the thread read
  from its buffer, so the steered text is not sequentially consistent.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section steps

variable {p : String} {s s' : S.SState} {e : S.SEv} {E E' : List S.SEv} {R R' : List Rec} {t : S.Thread}

/-- The store reaches memory. -/
theorem Stage.from_sent (U : One s t) (B : ∀ x, s.mem x = 0) (hb : t.buf = [onWay]) (hr : t.rip = 69) {k : Nat}
    {q : S.Pending} (h : S.SStep (stage.simage p).code (textHost p) faultHw s (.drain k q) s')
    (hE : (envOf (.drain k q)).toList ++ E' = pushes.drop 2)
    (hR : (recordOf (stage.simage p) 0 (s, .drain k q)).toList ++ R' = [loads₁]) : Stage s' E' R' := by
  cases hE
  rw [unmoved_rec rfl] at hR
  cases hR
  cases h with
  | drain h1 h2 =>
    obtain ⟨rfl, h3⟩ := U.at h1
    obtain rfl := h3.symm
    rw [hb] at h2
    cases h2
    exact .landed _ (U.put rfl rfl U.runs rfl) rfl (landed_speck B) hr

theorem Stage.from_landed (T : Steered p) (U : One s t) (hb : t.buf = []) (B : Speck s) (hr : t.rip = 69)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = pushes.drop 2)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [loads₁]) : Stage s' E' R' := by
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · rcases U.acts T h hm (i := .mfence) (by rw [hr]; rfl) nofun nofun with ⟨k, rfl⟩ | ⟨rfl, h1, -⟩
    · exact .trap h hE hR (fun _ h => .tail _ (.tail _ h)) nofun
    · rw [h1] at hR
      cases hR
  · rw [he] at hE
    cases hE
    rw [unmoved_rec rfl] at hR
    cases hR
    cases h with
    | glitchPc _ _ _ h1 =>
      obtain rfl := (U.at h1).2.symm
      exact .away _ (U.put rfl rfl U.runs rfl) hb B rfl
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .landed t U' hb (fun x hx => by rw [hmem]; exact B x hx) hr

theorem Stage.from_away (T : Steered p) (U : One s t) (hb : t.buf = []) (B : Speck s) (hr : t.rip = 100)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = pushes.drop 3)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [loads₁]) : Stage s' E' R' := by
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · obtain ⟨k, rfl⟩ := U.stuck T hr h hm
    exact .trap h hE hR (fun _ h => List.mem_of_mem_drop h) nofun
  · rw [he] at hE
    cases hE
    rw [unmoved_rec rfl] at hR
    cases hR
    cases h with
    | fault => exact .bare t _ (U.same rfl rfl) (One.nought (U.same rfl rfl) hb (set_nought B)) fun _ h =>
        List.mem_of_mem_drop (i := 4) h
  · rw [he] at hE
    rw [unmoved_rec hm] at hR
    cases hE
    cases hR
    exact .away t U' hb (fun x hx => by rw [hmem]; exact B x hx) hr

/-- What the environment does is a fault of the thread or of memory. -/
theorem pushed (h : e ∈ pushes) : e = .glitch 0 .rax 64 ∨ (∃ r v b, e = .glitchPc 0 r v b flat) ∨ e = .fault 64 0 := by
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  · rcases List.mem_cons.mp h with h | h
    · exact .inr (.inl ⟨_, _, _, h⟩)
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (.inl ⟨_, _, _, h⟩)
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (.inr h)
        · exact .inr (.inl ⟨_, _, _, List.mem_singleton.mp h⟩)

/-- Where memory is zero no step brings the word back. -/
theorem Stage.from_bare (T : Steered p) (U : One s t) (B : Zeroed s) (hp : ∀ e ∈ E, e ∈ pushes)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = E)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = [loads₁]) : Stage s' E' R' := by
  have hb := B.buf _ _ U.first
  have h0 : recordOf (stage.simage p) 0 (s, e) = none := by
    match h1 : recordOf (stage.simage p) 0 (s, e) with
    | none => rfl
    | some r =>
      rw [h1] at hR
      have h2 : r = loads₁ := (List.cons.inj hR).1
      exact (bare_record U B T h (h1.trans (congrArg some h2))).elim
  have hR' := hR
  rw [h0] at hR'
  cases hR'
  have hp' : ∀ e ∈ E', e ∈ pushes := fun x hx => hp x (hE ▸ List.mem_append_right _ hx)
  rcases U.kinds hb h with hm | he | ⟨hm, he, hmem, U'⟩
  · cases h with
    | exec h1 _ _ h2 =>
      rw [record_exec h1 h2 (by rw [(U.at h1).2, U.entry]; exact T.starts)] at h0
      cases h0
    | trap h1 h2 h3 h4 h5 h6 => exact .trap (.trap h1 h2 h3 h4 h5 h6) hE hR hp nofun
    | splitTrap h1 h2 h3 h4 h5 h6 h7 h8 => exact .trap (.splitTrap h1 h2 h3 h4 h5 h6 h7 h8) hE hR hp nofun
    | udTrap h1 h2 h3 h4 h5 => exact .trap (.udTrap h1 h2 h3 h4 h5) hE hR hp nofun
    | memTrap h1 h2 h3 h4 h5 h6 h7 => exact .trap (.memTrap h1 h2 h3 h4 h5 h6 h7) hE hR hp nofun
    | call h1 =>
      obtain ⟨rfl, -⟩ := U.at h1
      obtain ⟨r, h2, -⟩ := record_call (U.ctx T)
      rw [h2] at h0
      cases h0
    | intr h1 =>
      obtain ⟨rfl, -⟩ := U.at h1
      obtain ⟨r, h2⟩ := record_woken (.inl rfl) (U.ctx T)
      rw [h2] at h0
      cases h0
    | miss h1 =>
      obtain ⟨rfl, -⟩ := U.at h1
      obtain ⟨r, h2⟩ := record_woken (.inr rfl) (U.ctx T)
      rw [h2] at h0
      cases h0
    | wait h1 | flush h1 =>
      obtain ⟨rfl, h3⟩ := U.at h1
      obtain rfl := h3.symm
      exact .bare _ _ (U.put rfl rfl U.runs rfl) (One.nought (U.put rfl rfl U.runs rfl) hb B.mem) hp'
    | _ => cases hm
  · rw [he] at hE
    rcases pushed (hp e (hE ▸ .head _)) with rfl | ⟨r, v, b, rfl⟩ | rfl
    · cases h with
      | glitch _ _ h1 =>
        obtain rfl := (U.at h1).2.symm
        exact .bare (t.set .rax 64) _ (U.put rfl rfl U.runs rfl)
          (One.nought (t := t.set .rax 64) (U.put rfl rfl U.runs rfl) hb B.mem) hp'
    · cases h with
      | glitchPc _ _ _ h1 =>
        obtain rfl := (U.at h1).2.symm
        exact .bare (jumped t r v b) _ (U.put rfl rfl U.runs rfl)
          (One.nought (t := jumped t r v b) (U.put rfl rfl U.runs rfl) hb B.mem) hp'
    · cases h with
      | fault =>
        exact .bare t _ (U.same rfl rfl) (One.nought (U.same rfl rfl) hb (set_nought fun x _ => B.mem x)) hp'
  · exact .bare t _ U' (U'.nought hb (by rw [hmem]; exact B.mem)) hp'

/-- A stage has one thread that runs, with at most the one store waiting, or all threads are done. -/
theorem Stage.who (P : Stage s E R) :
    (∃ t, One s t ∧ (t.buf = [] ∨ t.buf = [onWay]) ∧ ∀ r ∈ R, r.2.2.1 = []) ∨
      ∀ j t, s.threads j = some t → t.done = true := by
  have two : ∀ r ∈ [stores₁, loads₁], r.2.2.1 = [] := fun r h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · rw [List.mem_singleton.mp h]
      rfl
  have one : ∀ r ∈ [loads₁], r.2.2.1 = [] := fun r h => two r (.tail _ h)
  cases P with
  | begin t U B | aimed t U B | ready t U B | early t _ U B | lost t U B =>
    exact .inl ⟨t, U, .inl (B.buf _ _ U.first), two⟩
  | bare t _ U B => exact .inl ⟨t, U, .inl (B.buf _ _ U.first), one⟩
  | landed t U hb | away t U hb => exact .inl ⟨t, U, .inl hb, one⟩
  | sent t U B hb hr => exact .inl ⟨t, U, .inr hb, one⟩
  | over _ _ _ h => exact .inr h

/-- In a stage no thread makes a call. -/
theorem Stage.no_call (T : Steered p) (P : Stage s E R) {k n a : Nat} {args : List Nat} {ps : List S.Pending}
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s (.call k n args a ps) s')
    (hR : (recordOf (stage.simage p) 0 (s, .call k n args a ps)).toList ++ R' = R) : False := by
  rcases P.who with ⟨t, U, -, h1⟩ | h1
  · cases h with
    | call h2 =>
      obtain ⟨rfl, -⟩ := U.at h2
      obtain ⟨r, h3, h4⟩ := record_call (U.ctx T)
      rw [h3] at hR
      have h5 : r ∈ R := by
        rw [← hR]
        exact List.mem_append_left _ (.head _)
      rw [h1 r h5] at h4
      cases h4
  · cases h with
    | call h2 h3 =>
      rw [h1 _ _ h2] at h3
      cases h3

/-- Every step leads to a stage; a waiting store must be the next to reach memory. -/
theorem Stage.step (T : Steered p) (P : Stage s E R)
    (hl : ∀ u, s.threads 0 = some u → u.done = false → u.buf ≠ [] → ∃ k q, e = .drain k q)
    (h : S.SStep (stage.simage p).code (textHost p) faultHw s e s') (hE : (envOf e).toList ++ E' = E)
    (hR : (recordOf (stage.simage p) 0 (s, e)).toList ++ R' = R) : Stage s' E' R' := by
  cases P with
  | begin t U B hr => exact .from_begin T U B hr h hE hR
  | aimed t U B hr ha => exact .from_aimed T U B hr ha h hE hR
  | ready t U B hr ha hc => exact .from_ready T U B hr ha hc h hE hR
  | early t n U B hr hn => exact .from_early T U B hr hn h hE hR
  | lost t U B hr ha => exact .from_lost T U B hr ha h hE hR
  | sent t U B hb hr =>
    obtain ⟨k, q, rfl⟩ := hl t U.first U.runs (by rw [hb]; exact List.cons_ne_nil _ _)
    exact .from_sent U B hb hr h hE hR
  | landed t U hb B hr => exact .from_landed T U hb B hr h hE hR
  | away t U hb B hr => exact .from_away T U hb B hr h hE hR
  | bare t _ U B hp => exact .from_bare T U B hp h hE hR
  | over _ r R hd hp =>
    have no : ∀ {x}, envOf e = some x → x ∈ pushes := fun h1 => hp _ (by rw [← hE, h1]; exact .head _)
    have h0 : e ≠ .crash ∧ e ≠ .crashWarm := by
      constructor <;> rintro rfl <;> rcases pushed (no rfl) with h | ⟨_, _, _, h⟩ | h <;> cases h
    obtain ⟨h1, h2⟩ := over_step hd h h0
    rw [h2] at hR
    cases hR
    exact .over _ r R h1 fun x hx => hp x (hE ▸ List.mem_append_right _ hx)

end steps

end Gabbro.Core.Lang.M0a
