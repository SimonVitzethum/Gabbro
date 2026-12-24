module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Whole

/-
  Each context of an accepted program that starts others at its place in the image of the text: a thread that begins its
  code is on the way of its lines (`Prog.Ok.begins`), and the loader maps the private memory of all (`loaded_crew`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok) (hc : p.crew ≠ [])

theorem low_word {n : Nat} (h : n ≤ 2 ^ 41) : n < 2 ^ 64 := Nat.lt_of_le_of_lt h (Nat.le_of_ble_eq_true rfl)

include hp in
theorem part_under {c : Ctx} (h : c ∈ p.contexts) : ownWord ≤ p.baseOf c ∧
    p.baseOf c + (p.codeOf c).slots ≤ p.spread p.crew.length :=
  ⟨(Nat.le_add_right _ _).trans (base_after p c), (Nat.add_le_add_left (KCode.slots_filled _) _).trans (part_top hp h)⟩

include hp in
theorem top_words : p.spread p.crew.length ≤ mapWords := by
  refine Nat.le_of_mul_le_mul_left ((top_low hp).trans ?_) (Nat.succ_pos 7)
  rw [mapWords]
  exact Nat.le_of_ble_eq_true rfl

theorem entry_main : (p.cast hp).entry 0 = 0 := by
  show (if (0 : Nat) = 0 then 0 else p.code.mainImage.length + workerRoom * (0 - p.firstStarted)) = 0
  rw [if_pos rfl]

section pieces

variable {size : Nat → Nat} {o : Option S.SOp} {tmp b : Nat} {y : Yard} {I : Img}

/-- No template asks where private memory begins: the lines find it in `rbp`. -/
theorem image_base : ∀ (k : KCode) (l : Nat),
    k.image size ⟨o, some { y with base := b }⟩ tmp l = k.image size ⟨o, some y⟩ tmp l
  | .done, _ => rfl
  | .set _ _ k, l => by simp only [KCode.image, image_base k]
  | .atom a k, l => by
    have h : a.image size ⟨o, some { y with base := b }⟩ l = a.image size ⟨o, some y⟩ l := by
      cases a with
      | more x => cases x <;> rfl
      | _ => rfl
    simp only [KCode.image, h, image_base k]
  | .cond _ t k, l => by simp only [KCode.image, image_base t, image_base k]
  | .alt _ t e k, l => by simp only [KCode.image, image_base t, image_base e, image_base k]
  | .loop _ t k, l => by simp only [KCode.image, image_base t, image_base k]

/-- The first instructions of a context name no address of the code. -/
theorem place_prologue (a n : Nat) :
    place a (prologueAt (.movRR .rbp .rsp) n) = prologueAt (.movRR .rbp .rsp) n := by
  rw [prologueAt]
  split <;> rfl

theorem place_homes (a : Nat) (y : Yard) : ∀ ls : List Nat,
    place a (homesI (.movRR .rbp .rsp) y ls) = homesI (.movRR .rbp .rsp) y ls
  | [] => rfl
  | l :: ls => by
    rw [homesI, place, List.map_cons, List.map_flatMap]
    rfl

/-- Two pieces of code, one behind the other. -/
theorem stand_two {a : Nat} {c d : SCode} (h : ∀ (j : Nat) x, (c ++ d)[j]? = some x → I.code (a + j) = some x) :
    Stand I a c ∧ Stand I (a + c.length) d := stand_app.mp (AllAt.of_get h)

/-- Four pieces of code, one behind the other. -/
theorem stand_four {a : Nat} {c d e f : SCode} (h : Stand I a ((c ++ (d ++ e)) ++ f)) : Stand I a c ∧
    Stand I (a + c.length) d ∧ Stand I (a + c.length + d.length) e ∧
      Stand I (a + c.length + d.length + e.length) f := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := stand_app.mp h
  obtain ⟨h2, h3⟩ := stand_app.mp h2
  obtain ⟨h3, h4⟩ := stand_app.mp h3
  exact ⟨h1, h2, h3, h4⟩

end pieces

include hp hc in
/-- **What the image has for a context**: from its entry on what makes the locks ready, what finds the nodes, the first
    instructions, and its lines. -/
theorem pieces {c : Ctx} (h : c ∈ p.contexts) :
    Stand (p.part c) ((p.cast hp).entry c) ((p.cast hp).opens c) ∧
    Stand (p.part c) ((p.cast hp).entry c + ((p.cast hp).opens c).length) ((p.cast hp).homes c) ∧
    Stand (p.part c) ((p.cast hp).entry c + ((p.cast hp).opens c).length + ((p.cast hp).homes c).length)
      (prologueAt ((p.cast hp).finds c) (p.codeOf c).marked) ∧
    Stand (p.part c) ((p.cast hp).entry c + ((p.cast hp).opens c).length + ((p.cast hp).homes c).length +
        (prologueAt ((p.cast hp).finds c) (p.codeOf c).marked).length)
      ((p.planOf hp c).tree (p.codeOf c) ((p.cast hp).entry c + ((p.cast hp).opens c).length +
        ((p.cast hp).homes c).length + (prologueAt ((p.cast hp).finds c) (p.codeOf c).marked).length)) := by
  rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb, rfl⟩
  · have h1 : (p.cast hp).opens 0 = opensI p.code.yard (lockWord · + 1) (List.range p.code.latchEnd) := by
      rw [Cast.opens, if_pos rfl]
      show opensI (p.yardOf 0) _ _ = _
      rw [yard_zero]
      rfl
    have h2 : (p.cast hp).finds 0 = .movRI .rbp (8 * p.code.yard.base) := by
      rw [Cast.finds, if_pos rfl]
      show S.SInstr.movRI _ (8 * (p.yardOf 0).base) = _
      rw [yard_zero]
    have h3 : (p.cast hp).homes 0 = homesI (.movRI .rbp (8 * p.code.yard.base)) p.code.yard p.code.takes := by
      rw [Cast.homes, h2]
      show homesI _ (p.yardOf 0) (p.codeOf 0).takes = _
      rw [yard_zero, p.codeOf_zero]
    have h4 := entry_main hp
    have h5 : ∀ l, (p.planOf hp 0).tree (p.codeOf 0) l =
        p.code.image p.code.sizeReg ⟨(ownEnd p.code.marked).mark, some p.code.yard⟩ p.code.tmp l := fun l => by
      show (p.codeOf 0).image (p.codeOf 0).sizeReg ⟨(ownEnd (p.codeOf 0).marked).mark, some (p.yardOf 0)⟩
        (p.codeOf 0).tmp l = _
      rw [yard_zero, p.codeOf_zero]
    rw [h1, h2, h3, h4, h5, p.codeOf_zero]
    have h6 : Stand (p.part 0) 0 p.code.mainImage := AllAt.of_get fun j x hx => by
      rw [Nat.zero_add]
      exact hp.code_main hc hx
    rw [KCode.mainImage, KCode.mainWith, KCode.lead, KCode.enter] at h6
    obtain ⟨g1, g2, g3, g4⟩ := stand_four h6
    refine ⟨g1, g2, g3, ?_⟩
    rw [List.length_append, List.length_append, ← Nat.add_assoc, Nat.zero_add] at *
    exact g4
  · have hk := p.codeOf_started hb
    have hn := p.started_ne i
    have h1 : (p.cast hp).opens (p.firstStarted + i) = [] := by rw [Cast.opens, if_neg hn]
    have h2 : (p.cast hp).finds (p.firstStarted + i) = .movRR .rbp .rsp := by rw [Cast.finds, if_neg hn]
    have h3 : (p.cast hp).homes (p.firstStarted + i) =
        homesI (.movRR .rbp .rsp) ((p.crewCode b).yardAt 0) (p.crewCode b).takes := by
      rw [Cast.homes, h2]
      show homesI _ (p.yardOf _) (p.codeOf _).takes = _
      rw [yard_started, hk]
      exact homes_congr rfl rfl _ _
    have h5 : ∀ l, (p.planOf hp (p.firstStarted + i)).tree (p.codeOf (p.firstStarted + i)) l =
        (p.crewCode b).image (p.crewCode b).sizeReg ⟨(ownEnd (p.crewCode b).marked).mark,
          some ((p.crewCode b).yardAt 0)⟩ (p.crewCode b).tmp l := fun l => by
      show (p.codeOf _).image (p.codeOf _).sizeReg ⟨(ownEnd (p.codeOf _).marked).mark, some (p.yardOf _)⟩
        (p.codeOf _).tmp l = _
      rw [yard_started, hk, image_base]
    rw [h1, h2, h3, cast_entry, h5, hk]
    generalize ha : p.code.mainImage.length + workerRoom * i = a
    have h6 : Stand (p.part (p.firstStarted + i)) a (place a (p.crewCode b).workerImage) :=
      AllAt.of_get fun j x hx => by
        rw [← ha] at hx ⊢
        exact hp.code_worker hc hb hx
    rw [KCode.workerImage, padded, KCode.workerCode, place_append, place_append, KCode.enter, place_append, place_homes,
      place_prologue, ← image_place, List.append_assoc] at h6
    obtain ⟨g1, g2, g3, g4⟩ := stand_four (c := []) h6
    refine ⟨g1, g2, g3, ?_⟩
    have h7 := (stand_app.mp g4).1
    rw [List.length_append, Nat.add_comm _ a, ← Nat.add_assoc] at h7
    exact h7

include hp hc in
/-- A thread that begins the first instructions of a context is on the way of its lines. -/
theorem Prog.Ok.begins {c : Ctx} (h : c ∈ p.contexts) {q : Pt}
    (hr : q.rip = (p.cast hp).entry c + ((p.cast hp).opens c).length + ((p.cast hp).homes c).length)
    (hs : c ≠ 0 → q.reg .rsp = 8 * (p.part c).base) (hv : ∀ b, (p.cast hp).Lands c b → q.view b = 0)
    (ho : ∃ s, 8 * p.spread p.crew.length ≤ 8 * ownWord + s ∧ (8 * ownWord, s) ∈ q.mapped) :
    ∃ d, (∀ b n, d ≠ .gone b n) ∧ (p.cast hp).Way c (Mid.first (p.codeOf c) ((p.cast hp).regs c)) d q := by
  have hu := part_under hp h
  have hf : Fine (Sound (p.part c).yard (roomWith (p.roomAt c) (p.numberAt c))) (fun _ => True)
      (.begin (p.giftsTo c)) (p.codeOf c) :=
    ⟨fun h1 => let ⟨h2, h3⟩ := hp.spot h (Regs.begin_new _) h1; ⟨h2, .of h3, nofun⟩, fun _ => trivial⟩
  have hb : 8 * (p.part c).base < 2 ^ 64 :=
    low_word ((Nat.mul_le_mul_left 8 ((Nat.le_add_right _ _).trans hu.2)).trans (top_low hp))
  have hn : 8 * (p.codeOf c).marked < 2 ^ 64 := low_word ((Nat.mul_le_mul_left 8
    (((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)).trans (part_top hp h))).trans (top_low hp))
  have hi : Finds q ((p.cast hp).finds c) (8 * (p.part c).base) := by
    rw [Cast.finds]
    split
    · rename_i h0
      subst h0
      exact finds_fixed
    · rename_i h0
      exact finds_stack (hs h0)
  obtain ⟨-, -, g3, g4⟩ := pieces hp hc h
  rw [← hr] at g3 g4
  exact ⟨_, first_plain _, Leads.late <| begin_leads (P := p.planOf hp c) g3 g4 (plan_typed_of hp c) hf
      (code_closes p c)
    ⟨hu.2, top_words hp⟩ rfl hn hb hi (fun b h1 h2 => hv b ⟨h1, h2⟩) ho⟩

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hp hc ho in
/-- What the loader maps for the program. -/
theorem loaded_crew : M.loaded p.text =
    [(8 * ownWord, pageBytes p.code.room + 8 * workerWords * p.crew.length)] := by
  rw [CodeModel.loaded_page, ho, hp.ownMemory_crew hc, base_words]
  refine in_range (ownBase, _) (Nat.le_refl _) own_page ?_ ?_
  · refine Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero (pageBytes_eq _).2.2.2) ⟨8 * p.crew.length, ?_⟩)
    rw [Nat.mul_assoc, Nat.mul_left_comm]
    exact congrArg (· * (8 * p.crew.length)) (Nat.eq_of_beq_eq_true rfl : workerWords = 4096)
  · rw [← base_words]
    exact hp.spread_top.trans (Nat.le_of_ble_eq_true rfl)

include hp hr in
theorem hosted_crew {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    Hosted (M.simage p.text) os hw := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := prog_service M hp hos
  refine ⟨?_, ⟨M.scontract p.text, hos, g1, g2, g3⟩, g4, g5, (prog_hw M hp hh).1⟩
  rw [CodeModel.simage, hr, image_io, g1]

end Gabbro.Core.Lang.M0a.OnS
