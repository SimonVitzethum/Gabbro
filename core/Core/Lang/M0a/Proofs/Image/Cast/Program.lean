module

public import Core.Lang.M0a.Proofs.Image.Cast.Whole

/-
  Each context of an accepted program that starts others at its place in the image of the text: a thread that begins its
  code is on the way of its lines (`Prog.Ok.begins`), and the loader maps the private memory of all (`loaded_crew`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok) (bare : p.locks = []) (hc : p.crew ≠ [])

theorem low_word {n : Nat} (h : n ≤ 2 ^ 41) : n < 2 ^ 64 := Nat.lt_of_le_of_lt h (Nat.le_of_ble_eq_true rfl)

/-- The private memory of context 0 and the words behind it, and that of the context at place `i`. -/
theorem main_lies (p : Prog) : (p.part 0).base = ownWord ∧ (p.part 0).own = p.code.slots := by
  refine ⟨?_, part_own p⟩
  show (if (0 : Nat) = 0 then ownWord else p.spread (0 - p.firstStarted)) = _
  rw [if_pos rfl]

include hp bare in
theorem own_top : ownWord + (p.code.slots + p.crew.length) ≤ p.spread 0 := (hp.words_main bare).2 ▸ p.words_spread 0

include hp in
theorem worker_top {i : Nat} (hi : i < p.crew.length) :
    p.spread i + (p.part (p.firstStarted + i)).own ≤ p.spread p.crew.length :=
  (Nat.add_le_add_left (worker_small hp (List.getElem?_eq_getElem hi)) _).trans (p.spread_mono hi)

include hp bare in
theorem part_under {c : Ctx} (h : c ∈ p.contexts) : ownWord ≤ (p.part c).base ∧
    (p.part c).base + (p.part c).own ≤ p.spread p.crew.length := by
  rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb, rfl⟩
  · rw [(main_lies p).1, (main_lies p).2]
    exact ⟨Nat.le_refl _, (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans
      ((own_top hp bare).trans (p.spread_le (Nat.zero_le _)))⟩
  · rw [part_base]
    exact ⟨(Nat.le_add_right _ _).trans (p.words_spread i), worker_top hp (List.getElem?_eq_some_iff.mp hb).1⟩

include hp bare in
theorem top_words : p.spread p.crew.length ≤ mapWords := by
  refine Nat.le_of_mul_le_mul_left ((top_low hp bare).trans ?_) (Nat.succ_pos 7)
  rw [mapWords]
  exact Nat.le_of_ble_eq_true rfl

include hp bare hc in
/-- A thread that begins the code of a context is on the way of its lines. -/
theorem Prog.Ok.begins {c : Ctx} (h : c ∈ p.contexts) {q : Pt} (hr : q.rip = p.cast.entry c)
    (hs : c ≠ 0 → q.reg .rsp = 8 * (p.part c).base) (hv : ∀ b, p.cast.Lands c b → q.view b = 0)
    (ho : ∃ s, 8 * p.spread p.crew.length ≤ 8 * ownWord + s ∧ (8 * ownWord, s) ∈ q.mapped) :
    ∃ d, (∀ b n, d ≠ .gone b n) ∧ p.cast.Way c (Mid.first (p.codeOf c)) d q := by
  have hu := part_under hp bare h
  have hf : Fine (Sound (p.part c).yard (p.roomAt c)) (fun _ => True) Regs.zero (p.codeOf c) :=
    ⟨fun h1 => let ⟨h2, h3⟩ := hp.spotBare bare h h1; ⟨h2, .of h3, nofun⟩, fun _ => trivial⟩
  have hb : 8 * (p.part c).base < 2 ^ 64 :=
    low_word ((Nat.mul_le_mul_left 8 ((Nat.le_add_right _ _).trans hu.2)).trans (top_low hp bare))
  rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb', rfl⟩
  · have h1 : q.rip = 0 := hr
    have h2 := stand_two (I := p.part 0) (a := q.rip) (c := prologue p.code.words) (d := p.code.image p.code.sizeReg
      ⟨(ownEnd p.code.words).mark, some p.code.yard⟩ p.code.tmp (prologue p.code.words).length) fun j x hx => by
        rw [h1, Nat.zero_add]
        exact hp.code_main hc hx
    refine ⟨_, first_plain _, begin_leads (i := .movRI .rbp ownBase) (n := p.code.words) (P := p.planOf 0) h2.1 ?_
      (plan_typed_of (hp.lockless bare) 0) hf (code_closes p 0) ⟨hu.2, top_words hp bare⟩
        rfl ?_ hb ?_ (fun b h1 h2 => hv b ⟨h1, h2⟩) ho⟩
    · have h3 := h2.2
      rw [h1, Nat.zero_add] at h3 ⊢
      show Stand _ _ ((p.codeOf 0).image (p.codeOf 0).sizeReg ⟨(ownEnd p.code.words).mark, some p.code.yard⟩
        (p.codeOf 0).tmp _)
      rw [p.codeOf_zero]
      exact h3
    · exact low_word ((Nat.mul_le_mul_left 8 ((Nat.le_add_left _ _).trans (p.words_spread _))).trans (top_low hp bare))
    · rw [(main_lies p).1, base_words]
      exact finds_fixed
  · have h1 : q.rip = p.code.mainImage.length + workerRoom * i := hr.trans (cast_entry p i)
    have hs := hs (p.started_ne i)
    have hk := p.codeOf_started hb'
    have h2 := stand_two (I := p.part (p.firstStarted + i)) (a := q.rip)
      (c := prologueAt (.movRR .rbp .rsp) (p.crewCode b).slots)
      (d := (p.crewCode b).image (p.crewCode b).sizeReg ⟨(ownEnd (p.crewCode b).slots).mark,
          some ((p.crewCode b).yardAt 0)⟩ (p.crewCode b).tmp
          (q.rip + (prologueAt (.movRR .rbp .rsp) (p.crewCode b).slots).length) ++
        place q.rip (plain (List.replicate (workerRoom - (p.crewCode b).workerCode.length) (.movRI .rax 0))))
      fun j x hx => by
        rw [h1] at hx ⊢
        refine hp.code_worker hc hb' ?_
        rw [KCode.workerImage, padded, KCode.workerCode, place_append, place_append, place_prologue, ← image_place,
          Nat.add_comm _ (p.code.mainImage.length + workerRoom * i), List.append_assoc]
        exact hx
    have hm : (p.part (p.firstStarted + i)).marked = (p.crewCode b).slots := by
      show (if _ then _ else _) = _
      rw [if_neg (p.started_ne i), hk]
    refine ⟨_, first_plain _, begin_leads (i := .movRR .rbp .rsp) (n := (p.crewCode b).slots)
      (P := p.planOf (p.firstStarted + i)) h2.1 ?_ (plan_typed_of (hp.lockless bare) _) hf (code_closes p _)
        ⟨hu.2, top_words hp bare⟩ hm ?_
          hb
      (finds_stack hs) (fun b h1 h2 => hv b ⟨h1, h2⟩) ho⟩
    · have h3 := (AllAt.append.mp h2.2).1
      show Stand _ _ ((p.codeOf _).image (p.codeOf _).sizeReg ⟨(ownEnd (p.part (p.firstStarted + i)).marked).mark,
        some (p.yardOf _)⟩ (p.codeOf _).tmp _)
      rw [hm, Prog.yardOf, if_neg (p.started_ne i), hk]
      exact h3
    · refine low_word (Nat.le_trans (Nat.mul_le_mul_left 8 ?_) (top_low hp bare))
      have h3 := worker_top hp (List.getElem?_eq_some_iff.mp hb').1
      have h4 : (p.part (p.firstStarted + i)).own = (p.crewCode b).slots := congrArg KCode.slots hk
      rw [h4] at h3
      exact (Nat.le_add_left _ _).trans h3

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hp bare hc ho in
/-- What the loader maps for the program. -/
theorem loaded_crew : M.loaded p.text =
    [(8 * ownWord, pageBytes p.code.words + 8 * workerWords * p.crew.length)] := by
  rw [CodeModel.loaded_page, ho, hp.ownMemory_crew hc, base_words]
  refine in_range (ownBase, _) (Nat.le_refl _) own_page ?_ ?_
  · refine Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero (pageBytes_eq _).2.2.2) ⟨8 * p.crew.length, ?_⟩)
    rw [Nat.mul_assoc, Nat.mul_left_comm]
    exact congrArg (· * (8 * p.crew.length)) (Nat.eq_of_beq_eq_true rfl : workerWords = 4096)
  · rw [← base_words]
    exact (hp.spread_top bare).trans (Nat.le_of_ble_eq_true rfl)

include hp hr in
theorem hosted_crew {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    Hosted (M.simage p.text) os hw := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := prog_service M hp hos
  refine ⟨?_, ⟨M.scontract p.text, hos, g1, g2, g3⟩, g4, g5, (prog_hw M hp hh).1⟩
  rw [CodeModel.simage, hr, image_io, g1]

end Gabbro.Core.Lang.M0a.OnS
