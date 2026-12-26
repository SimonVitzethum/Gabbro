module

public import Core.Lang.M0a.Proofs.Image.Compare.Clear
public import Core.Lang.M0a.Proofs.Image.Compare.Twin
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Marks
public import Core.Lang.M0a.Proofs.Image.Place

/-
  The image of every text reads only what is known. Each context begins with instructions that write every register;
  behind them the scan tells what is known. What stands behind the code of a context is that of another one, which needs
  no more than a stack pointer; so it does not matter where one ends.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {K : Know} {c d : SCode} {n l : Nat} {i : S.SInstr}

/-- The code reads only what is known from its first instruction on, and from every place its jumps lead to. -/
def Fine (c : SCode) : Prop :=
  check .start c = true ∧ ∀ t ∈ c.filterMap goes, t ≤ c.length ∧ check (.at false) (c.drop t) = true

theorem Know.start_le (h : K.reg .rsp = true) : Know.start.Le K := ⟨fun _ hg => beq_iff_eq.mp hg ▸ h, nofun⟩

/-- The stack pointer stays known. -/
theorem Know.keeps_rsp (h : K.reg .rsp = true) (i : S.SInstr) : (K.after i).reg .rsp = true := by
  cases i with
  | movRI | movRR | load => exact Bool.or_eq_true_iff.mpr (.inr h)
  | _ => exact h

theorem check_append : ∀ {c : SCode} {K : Know}, K.reg .rsp = true → check K c = true → check .start d = true →
    check K (c ++ d) = true
  | [], _, h, _, h2 => check_mono (Know.start_le h) h2
  | x :: _, _, h, h1, h2 => (check_cons h1).1.check (check_append (Know.keeps_rsp h x.1) (check_cons h1).2 h2)

theorem check_place : ∀ (c : SCode) (K : Know), check K (place l c) = check K c
  | [], _ => rfl
  | (i, o) :: c, K => by
    show check K ((i.reloc l, o) :: place l c) = check K ((i, o) :: c)
    rw [check, check, check_place c]
    cases i <;> rfl

theorem goes_place : ∀ c : SCode, (place l c).filterMap goes = (c.filterMap goes).map (· + l)
  | [] => rfl
  | (i, o) :: c => by
    show ((i.reloc l, o) :: place l c).filterMap goes = _
    rw [List.filterMap_cons, List.filterMap_cons, goes_place c]
    cases i <;> rfl

/-- The code of the forms of a text, laid one behind the other. -/
theorem fine_layout {T : String → SCode} : ∀ (fs : List String) (off : Nat), (∀ f ∈ fs, Fine (T f)) →
    check .start (S.layout T off fs) = true ∧ ∀ t ∈ (S.layout T off fs).filterMap goes, off ≤ t ∧
      check (.at false) ((S.layout T off fs).drop (t - off)) = true
  | [], _, _ => ⟨rfl, nofun⟩
  | f :: fs, off, h => by
    obtain ⟨h1, h2⟩ := h f List.mem_cons_self
    obtain ⟨h3, h4⟩ := fine_layout fs (off + (T f).length) fun g hg => h g (List.mem_cons_of_mem _ hg)
    have h0 : S.layout T off (f :: fs) = place off (T f) ++ S.layout T (off + (T f).length) fs := rfl
    rw [h0]
    refine ⟨check_append rfl ((check_place _ _).trans h1) h3, fun t ht => ?_⟩
    rw [List.filterMap_append, goes_place] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h5, h6⟩ := h2 x hx
      refine ⟨Nat.le_add_left _ _, ?_⟩
      rw [Nat.add_sub_cancel, List.drop_append_of_le_length (by rw [place_length]; exact h5), place, ← List.map_drop]
      exact check_append rfl ((check_place _ _).trans h6) h3
    · obtain ⟨h5, h6⟩ := h4 t ht
      refine ⟨(Nat.le_add_right _ _).trans h5, ?_⟩
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h5
      rw [Nat.add_assoc, Nat.add_sub_cancel_left,
        show (T f).length + x = (place off (T f)).length + x by rw [place_length], drop_past]
      rwa [Nat.add_sub_cancel_left] at h6

/-- The first instructions of a context, and code behind them. -/
theorem fine_prologue {v : Nat} (hi : i = .movRI .rbp v ∨ i = .movRR .rbp .rsp) (hs : scan false c = true)
    (hj : Clear (prologueAt i n) c d) (hd : scan false d = true) (hd' : ∀ t ∈ d.filterMap goes, t = 0)
    (ha : ∀ x ∈ c ++ d, dry x.1 = true) : Fine (prologueAt i n ++ (c ++ d)) := by
  have h0 : (prologueAt i n).filterMap goes = [] := by
    unfold prologueAt
    rcases hi with rfl | rfl <;> split <;> rfl
  have h1 : ∀ x ∈ prologueAt i n, dry x.1 = true := fun x hx =>
    (wide_prologue (by rcases hi with rfl | rfl <;> rfl) n x hx).2.1
  have h4 := check_prologue (n := n) hi (scan_check (scan_append hs hd) ha)
  refine ⟨h4, fun t ht => ?_⟩
  rw [List.filterMap_append, h0, List.nil_append, List.filterMap_append] at ht
  rcases List.mem_append.mp ht with ht | ht
  rotate_left
  · cases hd' t ht
    exact ⟨Nat.zero_le _, check_mono (Know.start_le rfl) h4⟩
  obtain ⟨h2, h3⟩ := hj t ht
  exact ⟨h2, scan_check h3 fun x hx => (List.mem_append.mp (List.mem_of_mem_drop hx)).elim (h1 x) (ha x)⟩

theorem ownEnd_mark (n : Nat) : (ownEnd n).mark = none ∨ (ownEnd n).mark = some (.finishPrivate .rbp) := by
  unfold ownEnd
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The first instructions of a context, and its lines. -/
theorem fine_lines {v : Nat} {k : KCode} {y : Option Yard} (hi : i = .movRI .rbp v ∨ i = .movRR .rbp .rsp)
    (hw : WideCode (prologueAt i n ++ k.image k.sizeReg ⟨(ownEnd n).mark, y⟩ k.tmp (prologueAt i n).length)) :
    Fine (prologueAt i n ++ k.image k.sizeReg ⟨(ownEnd n).mark, y⟩ k.tmp (prologueAt i n).length) := by
  have h1 := fine_prologue hi (scan_image (m := ⟨(ownEnd n).mark, y⟩) (ownEnd_mark n) k _)
    (clear_image (m := ⟨(ownEnd n).mark, y⟩) (c := []) (ownEnd_mark n) k rfl rfl) rfl nofun fun x hx =>
      (hw x (List.mem_append_right _ (List.append_nil (KCode.image _ _ _ k _) ▸ hx))).2.1
  rwa [List.append_nil] at h1

theorem fine_full (k : KCode) : Fine k.fullImage := fine_lines (.inl rfl) (wide_full k)

theorem fine_main (k : KCode) : Fine k.mainImage := fine_lines (.inl rfl) (wide_main k)

theorem fine_worker (k : KCode) : Fine k.workerImage := by
  have h0 : k.workerImage = k.enter (.movRR .rbp .rsp) ++ (k.image k.sizeReg ⟨(ownEnd k.words).mark,
      some (k.yardAt 0)⟩ k.tmp (k.enter (.movRR .rbp .rsp)).length ++
        plain (List.replicate (workerRoom - k.workerCode.length) (.jmp 0))) := by
    rw [KCode.workerImage, padded, KCode.workerCode, List.append_assoc]
  have hw := h0 ▸ wide_worker k
  rw [h0]
  have pad : ∀ n, scan false (plain (List.replicate n (.jmp 0))) = true ∧
      ∀ t ∈ (plain (List.replicate n (.jmp 0))).filterMap goes, t = 0 := fun n => by
    induction n with
    | zero => exact ⟨rfl, nofun⟩
    | succ n ih => exact ⟨ih.1, fun t ht => (List.mem_cons.mp ht).elim id (ih.2 t)⟩
  exact fine_prologue (v := 0) (.inr rfl)
    (scan_image (m := ⟨(ownEnd k.words).mark, some (k.yardAt 0)⟩) (ownEnd_mark _) k _)
    (clear_image (m := ⟨(ownEnd k.words).mark, some (k.yardAt 0)⟩) (ownEnd_mark _) k rfl (pad _).1)
    (pad _).1 (pad _).2 fun x hx => (hw x (List.mem_append_right _ hx)).2.1

/-- Where the code goes on at address `a` of the image of text `t`, `K` is enough. -/
def Enough (t : String) (a : Nat) (K : Know) : Prop :=
  K.reg .rsp = true ∧ check K ((srules.code t).drop a) = true

variable {t : String} (h : ∀ f ∈ formsOf t, Fine (template f))

include h in
theorem fine_code : check .start (srules.code t) = true ∧ ∀ a ∈ (srules.code t).filterMap goes,
    check (.at false) ((srules.code t).drop a) = true := by
  rw [S.Rules.code, srules_template]
  obtain ⟨h1, h2⟩ := fine_layout (srules.forms t) 0 h
  exact ⟨h1, fun a ha => (h2 a ha).2⟩

variable (M : CodeModel) (hr : M.srules = srules)

include h hr in
/-- **The image of a text reads only what is known.** -/
theorem image_knows : Knows (M.simage t) (Enough t) := by
  have hat : ∀ {a i}, (M.simage t).code a = some i → (srules.code t)[a]? = some (i, (M.simage t).ann a) := fun h => by
    rw [CodeModel.simage, hr, image_code] at h
    rw [CodeModel.simage, hr, image_ann]
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    show _ = some (x.1, ((srules.code t)[_]?).bind Prod.snd)
    rw [h1]
    rfl
  have cut : ∀ {a x}, (srules.code t)[a]? = some x → (srules.code t).drop a = x :: (srules.code t).drop (a + 1) :=
    fun h => by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
      rw [List.drop_eq_getElem_cons h1, h2]
  refine ⟨fun h1 h2 => ?_, fun {a b K i} h1 h2 h3 => ?_, rfl, (fine_code h).1⟩
  · have h3 := h1.2
    rw [cut (hat h2)] at h3
    exact (check_cons h3).1
  · refine ⟨Know.keeps_rsp h1.1 i, ?_⟩
    have h4 := h1.2
    rw [cut (hat h2)] at h4
    obtain ⟨h0, h5⟩ := check_cons h4
    rcases h3 with rfl | h3
    · exact h5
    · have h6 := (fine_code h).2 b (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? (hat h2), h3⟩)
      have h7 : leaps i = true := by
        cases i <;> first | rfl | cases h3
      rw [show K.after i = K by cases i <;> first | rfl | cases h7]
      exact check_mono (Know.full_at (h0.full h7)) h6

end Gabbro.Core.Lang.M0a.OnS
