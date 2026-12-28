module

public import Core.Lang.M0a.Model
public import Core.Lang.M0a.Proofs.Decls.Image
public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.Flow.Tree
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Closed
public import Core.Trusted.Goal.Legs2

/-
  The entry of an accepted text: every context starts at the first line after the header, and a form begins there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

theorem Prog.header_length (p : Prog) : headerLen p.text = p.headLines.length := headerLen_core headLines_ne p.whole

/-- Two lines the header names have different contexts, and a context begins at the line named for it. -/
theorem Prog.entry_named {c l : Nat} (h : (c, l) ∈ entriesOfText p.text) :
    ∃ i, i < p.crew.length ∧ c = p.firstStarted + i ∧ addrOfText p.text l = p.headLines.length + (p.before i).size ∧
      (elaborateText p.text).entry c = addrOfText p.text l := by
  obtain ⟨i, b, hb, hc, hl⟩ := p.entry_line h
  obtain ⟨m, hw, hl'⟩ := p.crew_at hb
  have ha := Prog.started_address hl hw hl'
  exact ⟨i, (List.getElem?_eq_some_iff.mp hb).1, hc, ha, by rw [hc, p.entry_crew hb, ha]⟩

/-- The code of every context lies behind that of those before it. -/
theorem Prog.before_lt {i j : Nat} (hij : i < j) (hj : j ≤ p.crew.length) : (p.before i).size < (p.before j).size := by
  induction j with
  | zero => cases hij
  | succ j ih =>
    have hs : (p.before (j + 1)).size = (p.before j).size + (p.crewCode p.crew[j]).size := by
      rw [Prog.before, Prog.before, ← List.take_append_getElem hj, List.map_append, size_app, size_app, chain_size,
        chain_size, List.map_append, List.sum_append]
      exact (Nat.add_assoc _ _ _).symm
    have hp := (p.crewCode_ending p.crew[j]).pos
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · have := ih h (Nat.le_of_succ_le hj)
      omega
    · omega

/-- Every context begins at an instruction. -/
theorem Prog.entry_some (p : Prog) (c : Ctx) : (elaborateText p.text).instr ((elaborateText p.text).entry c) ≠ none :=
    by
  have h : ∀ a m : KCode, p.whole = a.app m → 0 < m.size →
      (elaborateText p.text).instr (p.headLines.length + a.size) ≠ none := fun a m hw hm => by
    rw [Prog.text, instr_core headLines_ne, if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by rw [length_instrs_code, hw, size_app]; omega)]
    exact nofun
  by_cases hc : c = 0 ∨ c ∉ p.contexts
  · rw [p.entry_other hc]
    exact h .done p.whole rfl p.whole_ending.pos
  · obtain ⟨h0, hc⟩ := not_or.mp hc
    obtain ⟨i, b, hb, rfl⟩ := (p.mem_contexts.mp (not_not.mp hc)).resolve_left h0
    obtain ⟨m, hw, _⟩ := p.crew_at hb
    rw [p.entry_crew hb]
    refine h _ _ hw ?_
    rw [size_app]
    exact Nat.lt_of_lt_of_le (p.crewCode_ending b).pos (Nat.le_add_right _ _)

/-- The conjunct `EntryBound` of the goal, where the entry lines are the starts of forms of the image. -/
theorem goal_entryBound (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    (hf : ∀ p, M.accepts p → (∀ c l, (c, l) ∈ entriesOfText p → l ∈ M.srules.formStartLines p) ∧
      ∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ →
        ((S.formStarts M.srules.template 0 0 (M.srules.forms p)).find? fun f => f.1 == l₁).map Prod.snd ≠
        ((S.formStarts M.srules.template 0 0 (M.srules.forms p)).find? fun f => f.1 == l₂).map Prod.snd) :
    ∀ p, M.accepts p → M.EntryBound p := by
  intro t h
  obtain ⟨hf1, hf2⟩ := hf t h
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  have lt : ∀ c, (elaborateText p.text).entry c < 2 ^ 40 := fun c => by
    cases hi : (elaborateText p.text).instr ((elaborateText p.text).entry c) with
    | none => exact absurd hi (p.entry_some c)
    | some i => exact (hp.placed hi).1
  rw [CodeModel.EntryBound, hcode, hp.headed.deviceBase]
  refine ⟨fun c l hc _ => ?_, fun c₁ l₁ c₂ l₂ h1 h2 hn he => ?_, fun c _ => lt c, fun c _ hc => ?_,
    fun c _ => p.entry_some c, hf1, hf2⟩
  · obtain ⟨_, _, _, _, h⟩ := p.entry_named hc
    exact ⟨h, h ▸ lt c, h ▸ p.entry_some c⟩
  · obtain ⟨i, hi, rfl, h3, _⟩ := p.entry_named h1
    obtain ⟨j, hj, rfl, h4, _⟩ := p.entry_named h2
    have h5 := Nat.add_left_cancel (h3.symm.trans (he.trans h4))
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact Nat.ne_of_lt (p.before_lt h (Nat.le_of_lt hj)) h5
    · exact hn rfl
    · exact Nat.ne_of_gt (p.before_lt h (Nat.le_of_lt hi)) h5
  · rw [entry_none (List.find?_eq_none.mpr fun e he' h => hc e.2 (by rw [← beq_iff_eq.mp h]; exact he'))]

/-- Each started context begins at a form of its own; a program of one context has no entry line. -/
theorem goal_entryBoundAll (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    (hr : M.srules = srules) : ∀ p, M.accepts p → M.EntryBound p :=
  goal_entryBound M ha he fun t ht => by
    rw [ha] at ht
    obtain ⟨p, hp, rfl⟩ := accepts_program ht
    rw [hr]
    cases hc : p.code.alone with
    | false => exact hp.crew_entries hc
    | true =>
      rw [Prog.Lone.noEntry ⟨hp, hc⟩]
      exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

end Gabbro.Core.Lang.M0a
