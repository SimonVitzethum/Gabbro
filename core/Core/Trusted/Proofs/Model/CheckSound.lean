module

public import Core.Trusted.Model.Check

/-
  Soundness of the decided guarantees: on a reference state whose finite records `k` cover every
  allocation, every held lock and every word that differs from its durable image, and whose events are
  race-free and within budget (`BookInv`), each `…B` that answers `true` implies its `…At`.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- The records `k` cover the reference state `s`, and `s` is race-free and within `budget`. -/
structure BookInv (budget : Domain → Option Nat) (s : State) (k : Book) : Prop where
  cells : ∀ b, s.cells b ≠ none → b ∈ k.allocs
  locks : ∀ l, s.locks l ≠ none → l ∈ k.lockNames
  dirty : ∀ l, s.word l ≠ s.durable l → ∃ rng ∈ k.dirty, rng.1 ≤ l ∧ l < rng.1 + rng.2
  race : ∀ i j, ¬ Race s.events i j
  budget : ∀ d b, budget d = some b → s.elapsed d ≤ b

/-- A decided proposition that was decided `true` holds; by rewriting, without evaluating anything. -/
theorem holds_of_decide {p : Prop} [Decidable p] (h : decide p = true) : p := by
  simp only [decide_eq_true_eq] at h
  exact h

theorem optB_sound {α : Type} {o : Option α} {f : α → Bool} (h : optB o f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem optAllB_sound {α : Type} {o : Option α} {f : α → Bool} (h : optAllB o f = true) :
    ∀ a, o = some a → f a = true := by
  intro a ha
  subst ha
  exact h

theorem liveB_sound {s : State} {l : Loc} (h : liveB s l = true) :
    ∃ cell, s.cells l = some cell ∧ cell.state = .live := by
  obtain ⟨cell, hc, hf⟩ := optB_sound h
  exact ⟨cell, hc, holds_of_decide hf⟩

theorem usableB_sound {s : State} {c : Ctx} {cap : Cap} (h : usableB s c cap = true) : Usable s c cap := by
  simp only [usableB, Bool.and_eq_true] at h
  obtain ⟨hm, ho⟩ := h
  obtain ⟨cell, hc, hf⟩ := optB_sound ho
  have hf' := holds_of_decide hf
  exact ⟨holds_of_decide hm, cell, hc, hf'.1, hf'.2⟩

theorem memorySafeB_sound {budget : Domain → Option Nat} {k : Book} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : memorySafeB k s r = true) : memorySafeAt s r := by
  cases r with
  | alloc c base size label kind purpose dur =>
      intro b cell hb hlive
      have hmem : b ∈ k.allocs := hinv.cells b (by rw [hb]; exact Option.some_ne_none _)
      simp only [memorySafeB, List.all_eq_true] at h
      exact holds_of_decide (optAllB_sound (h b hmem) cell hb) hlive
  | access c via ev authBy dur =>
      simp only [memorySafeB, Bool.and_eq_true] at h
      obtain ⟨hu, ho⟩ := h
      obtain ⟨cell, hc, hf⟩ := optB_sound ho
      exact ⟨usableB_sound hu, cell, hc, holds_of_decide hf⟩
  | free c via dur =>
      simp only [memorySafeB, Bool.and_eq_true] at h
      exact ⟨usableB_sound h.1, h.2⟩
  | quarantine c via => exact usableB_sound h
  | crypto c key nonce purpose algoFrom dur => exact usableB_sound h
  | wrap c key dest =>
      simp only [memorySafeB, Bool.and_eq_true] at h
      exact ⟨usableB_sound h.1, liveB_sound h.2⟩
  | erase c via => exact usableB_sound h
  | revoke c via => exact usableB_sound h
  | takeBack c via => exact usableB_sound h
  | persist c via => exact usableB_sound h
  | protect c via rights => exact usableB_sound h
  | ctEq c a b dur =>
      simp only [memorySafeB, Bool.and_eq_true] at h
      exact ⟨liveB_sound h.1, liveB_sound h.2⟩
  | _ => exact True.intro

theorem toctouB_sound {s : State} {r : Step} (h : toctouB s r = true) : toctouFreeAt s r := by
  cases r with
  | access c via ev authBy dur =>
      cases authBy with
      | none => exact True.intro
      | some a => (simp only [toctouB, newestB, decide_eq_true_eq] at h; exact h)
  | send c m channel released authBy =>
      cases authBy with
      | none => exact True.intro
      | some a => (simp only [toctouB, newestB, decide_eq_true_eq] at h; exact h)
  | grant c d cap authBy =>
      cases authBy with
      | none => exact True.intro
      | some a => (simp only [toctouB, newestB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem leakB_sound {s : State} {r : Step} (h : leakB s r = true) : leakFreeAt s r := by
  cases r with
  | endCtx c =>
      intro cap hcap cell hc hgen
      simp only [leakB, List.all_eq_true] at h
      exact holds_of_decide (optAllB_sound (h cap hcap) cell hc) hgen
  | _ => exact True.intro

theorem flowB_sound {s : State} {r : Step} (h : flowB r = true) : noDownFlowAt s r := by
  cases r with
  | send c m channel released authBy => (simp only [flowB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem cryptoB_sound {s : State} {r : Step} (h : cryptoB s r = true) : cryptoHygienicAt s r := by
  cases r with
  | access c via ev authBy dur =>
      intro cell hc
      exact holds_of_decide (optAllB_sound h cell hc)
  | crypto c key nonce purpose algoFrom dur =>
      simp only [cryptoB, Bool.and_eq_true] at h
      obtain ⟨⟨hk, ha⟩, hn⟩ := h
      obtain ⟨cell, hc, hf⟩ := optB_sound hk
      refine ⟨⟨cell, hc, (holds_of_decide hf).1, (holds_of_decide hf).2⟩, holds_of_decide ha, ?_⟩
      intro n hnn
      have h2 := optAllB_sound hn n hnn
      simp only [Bool.and_eq_true] at h2
      obtain ⟨cell', hc', hf'⟩ := optB_sound h2.1
      exact ⟨⟨cell', hc', holds_of_decide hf'⟩, holds_of_decide h2.2⟩
  | wrap c key dest =>
      obtain ⟨cell, hc, hf⟩ := optB_sound h
      exact ⟨cell, hc, holds_of_decide hf⟩
  | _ => exact True.intro

theorem erasureB_sound {budget : Domain → Option Nat} {k : Book} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : erasureB k s r = true) : erasureAt s r := by
  cases r with
  | switchDomain c d =>
      intro b cell hb howner hlabel
      have hmem : b ∈ k.allocs := hinv.cells b (by rw [hb]; exact Option.some_ne_none _)
      simp only [erasureB, List.all_eq_true] at h
      exact holds_of_decide (optAllB_sound (h b hmem) cell hb) howner hlabel
  | _ => exact True.intro

theorem confinementB_sound {s : State} {r : Step} (h : confinementB s r = true) : confinementAt s r := by
  cases r with
  | grant c d cap authBy => exact usableB_sound h
  | _ => exact True.intro

theorem lockB_sound {budget : Domain → Option Nat} {k : Book} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : lockB k s r = true) : lockDisciplineAt s r := by
  cases r with
  | lockAcquire c l rank =>
      simp only [lockB, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hall, hl⟩ := h
      refine ⟨?_, ?_⟩
      · intro l' r' hl'
        have hmem : l' ∈ k.lockNames := hinv.locks l' (by rw [hl']; exact Option.some_ne_none _)
        exact holds_of_decide (optAllB_sound (hall l' hmem) (c, r') hl') rfl
      · cases hlk : s.locks l with
        | none => exact True.intro
        | some h' =>
            have := optAllB_sound hl h' hlk
            exact holds_of_decide this
  | lockRelease c l =>
      obtain ⟨h', hlk, hf⟩ := optB_sound h
      exact ⟨h'.2, by rw [hlk, ← holds_of_decide hf]⟩
  | _ => exact True.intro

theorem askB_sound {s : State} {r : Step} (h : askB s r = true) : askProvenanceAt s r := by
  cases r with
  | recv c m => (simp only [askB, decide_eq_true_eq] at h; exact h)
  | ask c qid => (simp only [askB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem deviceB_sound {s : State} {r : Step} (h : deviceB s r = true) : devicePhaseAt s r := by
  cases r with
  | devicePhase c dev phase =>
      simp only [deviceB, List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨cap, hcap, hk, hd⟩ := h
      obtain ⟨cell, hc, hf⟩ := optB_sound hk
      have hd' := holds_of_decide hd
      exact ⟨cap, hcap, cell, hc, holds_of_decide hf, hd'.1, hd'.2⟩
  | _ => exact True.intro

theorem activeB_sound {s : State} {r : Step} (h : activeB s r = true) : activeOnlyAt s r := by
  cases r <;> first | exact True.intro | (simp only [activeB, decide_eq_true_eq] at h; exact h)

theorem consistentB_sound {budget : Domain → Option Nat} {k : Book} {s : State}
    (hinv : BookInv budget s k) (h : consistentB k s = true) : ∀ l, s.word l = s.durable l := by
  intro l
  by_cases hl : s.word l = s.durable l
  · exact hl
  · obtain ⟨rng, hmem, hlo, hhi⟩ := hinv.dirty l hl
    simp only [consistentB, List.all_eq_true] at h
    have hi := h rng hmem (l - rng.1) (List.mem_range.mpr (Nat.sub_lt_left_of_lt_add hlo hhi))
    have he : rng.1 + (l - rng.1) = l := Nat.add_sub_of_le hlo
    rw [he] at hi
    exact absurd (holds_of_decide hi) hl

theorem crashB_sound {budget : Domain → Option Nat} {k : Book} {s : State} {r : Step}
    (hinv : BookInv budget s k) (h : crashB k s r = true) : crashConsistentAt s r := by
  cases r with
  | crash =>
      simp only [crashB, Bool.and_eq_true] at h
      exact ⟨consistentB_sound hinv h.1, holds_of_decide h.2⟩
  | _ => exact True.intro

theorem ctB_sound {d : Nat} {s : State} {r : Step} (h : ctB d r = true) : ctEqDurAt d s r := by
  cases r with
  | ctEq c a b dur => (simp only [ctB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem barrierB_sound {s : State} {r : Step} (h : barrierB s r = true) : barrierCompleteAt s r := by
  cases r with
  | barrier c g => (simp only [barrierB, decide_eq_true_eq] at h; exact h)
  | arrive c g => (simp only [barrierB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem rightsB_sound {s : State} {r : Step} (h : rightsB s r = true) : rightsOnlyShrinkAt s r := by
  cases r with
  | protect c via rights => (simp only [rightsB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem jumpB_sound {s : State} {r : Step} (h : jumpB s r = true) : jumpDeclaredAt s r := by
  cases r with
  | jump c t => (simp only [jumpB, decide_eq_true_eq] at h; exact h)
  | _ => exact True.intro

theorem takeBackB_sound {s : State} {r : Step} (h : takeBackB s r = true) : takeBackOrderAt s r := by
  cases r with
  | takeBack c via =>
      intro cell hc hlabel
      exact holds_of_decide (optAllB_sound h cell hc) hlabel
  | _ => exact True.intro

end Gabbro.Core.Model
