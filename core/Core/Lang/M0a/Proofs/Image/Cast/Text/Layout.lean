module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Forms
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Numbers

/-
  Where the code of each context of a program lies in the image of its text: that of context 0 from address 0 on, that
  of the context at place `i` among those it starts `workerRoom * i` instructions behind it (`Prog.Ok.code_main`,
  `Prog.Ok.code_worker`); and the machine takes a thread that begins there for one of that context
  (`Prog.Ok.ctxOf_started`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core

theorem formPieces_cons : ∀ (bs : List (List (List Char))) (a : List (List Char)), ∃ t gs, Tail t ∧
    formPieces a bs = String.ofList (joinLines (a ++ t)) :: gs ∧ gs.length = bs.length ∧
    ∀ (i : Nat) b, bs[i]? = some b → ∃ t, Tail t ∧ gs[i]? = some (String.ofList (joinLines (b ++ t)))
  | [], a => ⟨[], [], .inl rfl, by rw [formPieces, List.append_nil], rfl, fun i b h => by
      rw [List.getElem?_nil] at h
      cases h⟩
  | b :: bs, a => by
    obtain ⟨t, gs, ht, h1, h2, h3⟩ := formPieces_cons bs b
    refine ⟨[[]], _, .inr rfl, rfl, by rw [h1, List.length_cons, h2, List.length_cons], fun i b' h => ?_⟩
    rw [h1]
    cases i with
    | zero =>
      cases h
      exact ⟨t, ht, rfl⟩
    | succ i => exact h3 i b' h

/-- Where forms with code of the same length lie. -/
theorem layout_at {T : String → SCode} {w : Nat} : ∀ (fs : List String) (off : Nat), (∀ f ∈ fs, (T f).length = w) →
    ∀ (i : Nat) f, fs[i]? = some f → ∀ (j : Nat) x, (place (off + w * i) (T f))[j]? = some x →
      (S.layout T off fs)[w * i + j]? = some x
  | [], _, _, i, _, h, _, _, _ => by
    rw [List.getElem?_nil] at h
    cases h
  | g :: fs, off, hw, 0, f, h, j, x, hx => by
    cases h
    rw [S.layout, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by
      have h1 := (List.getElem?_eq_some_iff.mp hx).1
      rwa [place_length, ← List.length_map (as := T g)] at h1)]
    exact hx
  | g :: fs, off, hw, i + 1, f, h, j, x, hx => by
    have h1 : (T g).length = w := hw g List.mem_cons_self
    have h2 : w * (i + 1) + j = w + (w * i + j) := by rw [Nat.mul_succ, Nat.add_comm _ w, Nat.add_assoc]
    rw [S.layout, List.getElem?_append_right (by rw [List.length_map, h1, h2]; exact Nat.le_add_right _ _),
      List.length_map, h1, h2, Nat.add_sub_cancel_left]
    refine layout_at fs (off + w) (fun f hf => hw f (List.mem_cons_of_mem _ hf)) i f h j x ?_
    rwa [Nat.add_assoc, Nat.add_comm w (w * i), ← Nat.mul_succ]

theorem formStarts_snd {T : String → SCode} {w : Nat} : ∀ (fs : List String) (l off : Nat),
    (∀ f ∈ fs, (T f).length = w) →
    ∀ i : Nat, i < fs.length → ((S.formStarts T l off fs)[i]?).map Prod.snd = some (off + w * i)
  | f :: fs, l, off, hw, 0, _ => rfl
  | f :: fs, l, off, hw, i + 1, h => by
    rw [S.formStarts, List.getElem?_cons_succ, hw f List.mem_cons_self,
      formStarts_snd fs _ (off + w) (fun f hf => hw f (List.mem_cons_of_mem _ hf)) i (Nat.lt_of_succ_lt_succ h),
      Nat.add_assoc, Nat.add_comm w (w * i), ← Nat.mul_succ]

/-- The line ends of lines. -/
theorem line_ends : ∀ a : List (List Char), (∀ l ∈ a, '\n' ∉ l) → ((endLines a).filter (· == '\n')).length = a.length
  | [], _ => rfl
  | l :: a, h => by
    have h1 : l.filter (· == '\n') = [] := List.filter_eq_nil_iff.mpr fun c hc he =>
      h l List.mem_cons_self (beq_iff_eq.mp he ▸ hc)
    rw [endLines, List.flatMap_cons, List.filter_append, List.filter_append, h1, List.length_append,
      show ((a.flatMap fun l => l ++ ['\n']).filter (· == '\n')).length = a.length from
        line_ends a fun l hl => h l (List.mem_cons_of_mem _ hl)]
    exact Nat.add_comm 1 _

theorem formStarts_fst (T : String → SCode) : ∀ (bs : List (List (List Char))) (a : List (List Char)) (l off : Nat),
    (∀ l ∈ a, '\n' ∉ l) → (∀ b ∈ bs, ∀ l ∈ b, '\n' ∉ l) →
    (S.formStarts T l off (formPieces a bs)).map Prod.fst = l :: linesFrom (l + a.length) (bs.map List.length)
  | [], _, _, _, _, _ => rfl
  | b :: bs, a, l, off, ha, hb => by
    rw [formPieces, S.formStarts, List.map_cons, formStarts_fst T bs b _ _ (hb b List.mem_cons_self)
      fun b' h => hb b' (List.mem_cons_of_mem _ h), String.toList_ofList, ← endLines_join, line_ends a ha,
          List.map_cons,
      linesFrom]

theorem find_fst {x y : Nat} : ∀ {L : List (Nat × Nat)}, (L.map Prod.fst).Nodup → (x, y) ∈ L →
    (L.find? fun f => f.1 == x) = some (x, y)
  | z :: L, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp h with rfl | h
    · have he : ((x, y).1 == x) = true := beq_self_eq_true x
      rw [List.find?_cons, he]
    · have he : (z.1 == x) = false := beq_eq_false_iff_ne.mpr fun he =>
        h1 (he ▸ List.mem_map_of_mem (f := Prod.fst) h)
      rw [List.find?_cons, he]
      exact find_fst h2 h

theorem find_only {α : Type} {q : α → Bool} {L : List α} {x : α} (h : x ∈ L) (hq : q x = true)
    (ho : ∀ y ∈ L, q y = true → y = x) : L.find? q = some x := by
  cases hf : L.find? q with
  | none => exact absurd hq (List.find?_eq_none.mp hf x h)
  | some y => rw [ho y (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

variable {p : Prog}

/-- A program that starts a context has a line that names another. -/
theorem Prog.Ok.crowded_of (hp : p.Ok) (hc : p.crew ≠ []) : p.code.alone = false :=
  (Bool.not_eq_true _).mp fun h => by
    have h := hp.fixed.1.symm.trans (KCode.alone_starts h)
    cases hl : p.crew with
    | nil => exact hc hl
    | cons b l => rw [hl, List.length_cons, List.range_succ_eq_map] at h; exact absurd h nofun

/-- **A program whose lines are not those of one context starts one or has a lock.** -/
theorem Prog.Ok.team (hp : p.Ok) (h : p.code.alone = false) : p.crew ≠ [] ∨ p.locks ≠ [] := by
  by_contra hn
  obtain ⟨hc, hl⟩ := not_or.mp hn
  rw [not_not] at hc hl
  have h1 : p.whole.All Atom.Tame := Prog.whole_tame (hp.lockless hl)
  replace h1 := (KCode.All.of_app (h1 : (p.code.app _).All _)).1
  have h2 : p.code.starts = [] := by rw [hp.fixed.1, hc]; rfl
  obtain ⟨l, hm, hs⟩ := List.all_eq_false.mp h
  cases l with
  | atom a =>
    cases a with
    | more x on =>
      have h3 := h1.lines hm
      have name : ∀ r, r ∈ p.code.names → False := fun r hr => by
        have := hp.known hr
        rw [h2] at this
        cases this
      rcases x.on_cases on with ⟨s, c, d, rfl⟩ | ⟨c, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact name c (List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_self⟩)
      · exact name c (List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_self⟩)
      all_goals exact h3
    | _ => exact hs rfl
  | _ => exact hs rfl

/-- The private memory of such a program is not empty. -/
theorem Prog.Ok.room_pos (hp : p.Ok) (h : p.code.alone = false) : p.code.room ≠ 0 := by
  refine Nat.ne_of_gt ?_
  rw [KCode.room]
  rcases hp.team h with hc | hl
  · rw [KCode.words, hp.fixed.1, List.length_map, List.length_range]
    exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr hc) ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · have h1 : 0 < p.code.latchEnd := Nat.lt_of_lt_of_le (Nat.succ_pos _) (Prog.latchEnd_main hl)
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 2) h1) (Nat.le_add_right _ _)

/-- The forms of the text of a program with several contexts or a lock, and the code of each. -/
theorem Prog.Ok.forms_crew (hp : p.Ok) (hc : p.code.alone = false) : ∃ f gs, formsOf p.text = f :: gs ∧
    template f = p.code.mainImage ∧ readCode (splitText f).2 = some p.code ∧ gs.length = p.crew.length ∧
    ∀ (i : Nat) b, p.crew[i]? = some b → ∃ g, gs[i]? = some g ∧ template g = (p.crewCode b).workerImage := by
  obtain ⟨t, gs, ht, h1, h2, h3⟩ := formPieces_cons (p.crew.map fun b => (p.crewCode b).lines.map KLine.text)
    (coreLines p.headLines p.code)
  refine ⟨_, gs, p.formsOf_crew.trans h1, ?_, ?_, by rw [h2, List.length_map], fun i b hb => ?_⟩
  · rw [template_main headLines_ne (code_lines_ne p) ht, hc]
    rfl
  · rw [splitText_tail (code_lines_ne p) ht]
    exact readCode_tail ht (code_lines_ne p)
  · obtain ⟨t', ht', h4⟩ := h3 i _ (by rw [List.getElem?_map, hb]; rfl)
    exact ⟨_, h4, template_worker (crew_lines_ne p b) ht'⟩

/-- The length of the code of each context but the first. -/
theorem Prog.Ok.worker_length (hp : p.Ok) {i : Nat} {b : Body} (hb : p.crew[i]? = some b) :
    (p.crewCode b).workerImage.length = workerRoom := padded_length (hp.fitsWorker (List.mem_of_getElem? hb)).1

theorem forms_uniform (hp : p.Ok) {gs : List String} (h : gs.length = p.crew.length)
    (hg : ∀ (i : Nat) b, p.crew[i]? = some b → ∃ g, gs[i]? = some g ∧ template g = (p.crewCode b).workerImage) :
    ∀ g ∈ gs, (template g).length = workerRoom := by
  intro g hg'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg'
  have hb := List.getElem?_eq_getElem (h ▸ hi)
  obtain ⟨g', h1, h2⟩ := hg i _ hb
  rw [List.getElem?_eq_getElem hi] at h1
  cases h1
  rw [h2]
  exact hp.worker_length hb

/-- Where the code of context 0 lies. -/
theorem Prog.Ok.code_main (hp : p.Ok) (hc : p.code.alone = false) {j : Nat} {x : S.SInstr × Option S.SOp}
    (h : p.code.mainImage[j]? = some x) : (srules.code p.text)[j]? = some x := by
  obtain ⟨f, gs, h1, h2, -, -, -⟩ := hp.forms_crew hc
  rw [S.Rules.code, srules_forms, h1, S.layout, reloc_zero, srules_template, h2,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

/-- Where the code of the others lies. -/
theorem Prog.Ok.code_worker (hp : p.Ok) (hc : p.code.alone = false) {i : Nat} {b : Body} (hb : p.crew[i]? = some b) {j : Nat}
    {x : S.SInstr × Option S.SOp}
    (h : (place (p.code.mainImage.length + workerRoom * i) (p.crewCode b).workerImage)[j]? = some x) :
    (srules.code p.text)[p.code.mainImage.length + workerRoom * i + j]? = some x := by
  obtain ⟨f, gs, h1, h2, -, h3, h4⟩ := hp.forms_crew hc
  obtain ⟨g, h5, h6⟩ := h4 i b hb
  rw [S.Rules.code, srules_forms, h1, S.layout, reloc_zero, srules_template, h2, Nat.zero_add, Nat.add_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact layout_at gs _ (forms_uniform hp h3 h4) i g h5 j x (by rw [h6]; exact h)

/-- Where the code of the context lies whose line is `l`. -/
theorem Prog.Ok.starts_lie (hp : p.Ok) (hc : p.code.alone = false) (j l : Nat) (hl : p.starts[j]? = some l) :
    ((S.formStarts template 0 0 (formsOf p.text)).find? fun f => f.1 == l).map Prod.snd =
      some (p.code.mainImage.length + workerRoom * j) := by
  obtain ⟨f, gs, h1, h2, -, h3, h4⟩ := hp.forms_crew hc
  have hf := formStarts_fst template (p.crew.map fun b => (p.crewCode b).lines.map KLine.text)
    (coreLines p.headLines p.code) 0 0 no_newline fun b hb => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
      exact fun l hl => no_newline (h := []) (k := p.crewCode x) l hl
  rw [← p.starts_forms, ← p.formsOf_crew] at hf
  have hn : (0 :: p.starts).Nodup := List.nodup_cons.mpr ⟨fun h => by
    have h5 := List.length_pos_iff.mpr (headLines_ne (p := p))
    exact absurd (Nat.lt_of_lt_of_le h5 (p.starts_in 0 h).1) (Nat.lt_irrefl 0), nodup_linesFrom _ _ p.crew_pos⟩
  have hj : j < gs.length := by
    rw [h3, ← p.starts_length]
    exact (List.getElem?_eq_some_iff.mp hl).1
  have h5 := congrArg (fun L => L[j + 1]?) hf
  rw [List.getElem?_map, List.getElem?_cons_succ, hl] at h5
  have h6 := formStarts_snd (T := template) gs (0 + (f.toList.filter (· == '\n')).length) (0 + (template f).length)
    (forms_uniform hp h3 h4) j hj
  rw [h2] at h6
  have h7 : (S.formStarts template 0 0 (formsOf p.text))[j + 1]? =
      (S.formStarts template (0 + (f.toList.filter (· == '\n')).length) (0 + p.code.mainImage.length) gs)[j]? := by
    rw [h1, S.formStarts, List.getElem?_cons_succ, h2]
  rw [← h7, Nat.zero_add] at h6
  obtain ⟨z, h8, h9⟩ := Option.map_eq_some_iff.mp h5
  rw [h8] at h6
  obtain ⟨z1, z2⟩ := z
  cases h9
  cases h6
  rw [find_fst (hf ▸ hn) (List.mem_of_getElem? h8)]
  rfl

/-- The machine takes a thread that begins at the code of a context for one of that context. -/
theorem Prog.Ok.ctxOf_started (hp : p.Ok) {i : Nat} (hi : i < p.crew.length) (n : Nat) :
    srules.ctxOf p.text (familiesOfText p.text) (p.code.mainImage.length + workerRoom * i, n) =
      some (p.firstStarted + i) := by
  have hk := hp.starts_lie (hp.crowded_of fun hc => by rw [hc] at hi; exact Nat.not_lt_zero _ hi)
  obtain ⟨l, hl⟩ : ∃ l, p.starts[i]? = some l := ⟨_, List.getElem?_eq_getElem (p.starts_length ▸ hi)⟩
  rw [S.Rules.ctxOf, srules_forms, srules_template, p.families_crew, find_only (x := (p.firstStarted + i, l, 1))]
  · rfl
  · refine List.mem_map.mpr ⟨(l, p.firstStarted + i), ?_, rfl⟩
    exact List.mk_add_mem_zipIdx_iff_getElem?.mpr hl
  · exact beq_iff_eq.mpr (hk i l hl)
  · intro y hy hq
    obtain ⟨⟨l', c⟩, h5, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h6, h7⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp h5
    have h8 := (hk _ _ h7).symm.trans (beq_iff_eq.mp hq)
    have h9 : c - p.firstStarted = i := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 12)
      (Nat.add_left_cancel (Option.some.inj h8))
    rw [h9, hl] at h7
    cases h7
    rw [← h9, Nat.add_sub_cancel' h6]

/-- The thread a start begins with is one of context 0: the code of no other begins where it does. -/
theorem Prog.Ok.ctxOf_first (hp : p.Ok) (hc : p.code.alone = false) :
    srules.ctxOf p.text (familiesOfText p.text) (0, 0) = some 0 := by
  have h0 : 0 < p.code.mainImage.length := by
    rw [KCode.mainImage, KCode.mainWith, KCode.lead, KCode.enter]
    exact Nat.succ_pos _
  rw [S.Rules.ctxOf, srules_forms, srules_template, p.families_crew, List.find?_eq_none.mpr fun y hy hq => ?_]
  · rfl
  · obtain ⟨⟨l, c⟩, h5, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, h7⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp h5
    have h8 := (hp.starts_lie hc _ _ h7).symm.trans (beq_iff_eq.mp hq)
    exact absurd (Option.some.inj h8) (Nat.ne_of_gt (Nat.add_pos_left h0 _))

/-- Its private memory: the words of the locks and those of context 0, in whole pages, and those of each other one. -/
theorem Prog.Ok.ownMemory_crew (hp : p.Ok) (hc : p.code.alone = false) : ownMemory p.text =
    some (ownBase, pageBytes p.code.room + 8 * workerWords * p.crew.length) := by
  obtain ⟨f, gs, h1, -, h2, h3, -⟩ := hp.forms_crew hc
  have h4 := hp.room_pos hc
  rw [ownMemory, h1, List.headD_cons, h2, Option.bind_some, if_neg h4, List.length_cons, h3, Nat.add_sub_cancel]

end Gabbro.Core.Lang.M0a
