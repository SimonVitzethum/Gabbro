module

public import Core.Lang.M0a.Proofs.Image.Compare.Scan

/-
  Where the jumps of the image lead. Each leads to a place of the code of its context, or right behind it, that needs no
  register to be known (`Clear`): whatever comes there reads `rcx` only after it wrote it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {size : Nat → Nat} {m : Around} {tmp : Nat} (hm : m.mark = none ∨ m.mark = some (.finishPrivate .rbp))

/-- Place `t` lies in the code `c`, or right behind it, and it needs no register to be known. -/
def Lands (c : SCode) (t : Nat) : Prop := t ≤ c.length ∧ scan false (c.drop t) = true

/-- Every jump of `c`, which stands between `a` and `d`, leads to a place where no register is known. -/
def Clear (a c d : SCode) : Prop := ∀ t ∈ c.filterMap goes, Lands (a ++ (c ++ d)) t

theorem scan_at {a c : SCode} {t : Nat} (ht : a.length = t) (h : scan false c = true) : Lands (a ++ c) t := by
  rw [Lands, List.drop_left' ht, List.length_append, ht]
  exact ⟨Nat.le_add_right _ _, h⟩

theorem Clear.append {a b c d : SCode} (h : Clear a b (c ++ d)) (h' : Clear (a ++ b) c d) : Clear a (b ++ c) d := by
  intro t ht
  rw [List.filterMap_append] at ht
  rw [List.append_assoc]
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · have := h' t ht
    rwa [List.append_assoc] at this

theorem clear_none {a c d : SCode} (h : c.filterMap goes = []) : Clear a c d := by
  intro t ht
  rw [h] at ht
  exact absurd ht List.not_mem_nil

theorem goes_getI (d : S.GReg) (m : Option S.SOp) : ∀ r : Nat, goes (getI d r, m) = none
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem goes_putI (g : S.GReg) (m : Option S.SOp) : ∀ r : Nat, goes (putI r g, m) = none
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem goes_eval : ∀ (e : KExpr) (t : Nat), (plain (e.evalI t)).filterMap goes = []
  | .lit _, _ => rfl
  | .reg r, _ => List.filterMap_cons_none (goes_getI .rax none r)
  | .bin o a b, t => by
    rw [KExpr.evalI, plain_append, plain_append, List.filterMap_append, List.filterMap_append, goes_eval a t]
    have hop : (plain (opI o b.mayZero)).filterMap goes = [] := by cases o <;> cases b.mayZero <;> rfl
    rw [hop]
    cases b with
    | lit n => rfl
    | reg r => exact List.append_eq_nil_iff.mpr ⟨List.filterMap_cons_none (goes_getI .rcx none r), rfl⟩
    | bin o' a' b' =>
      show (((.store (slotMem t) .rax, none) :: (plain ((KExpr.bin o' a' b').evalI (t + 1) ++
        [.movRR .rcx .rax, .load .rax (slotMem t)]))).filterMap goes) ++ [] = []
      rw [List.append_nil, List.filterMap_cons_none rfl, plain_append, List.filterMap_append,
        goes_eval (.bin o' a' b') (t + 1)]
      rfl

theorem clear_test {a c : SCode} {r t : Nat} (h : Lands (a ++ (testI r t ++ c)) t) :
    Clear a (testI r t) c := by
  intro u hu
  have hs : (testI r t).filterMap goes = [t] := by
    show List.filterMap goes ((getI .rax r, none) :: _) = _
    rw [List.filterMap_cons_none (goes_getI .rax none r)]
    rfl
  rw [hs] at hu
  rw [List.mem_singleton.mp hu]
  exact h

theorem clear_jmp {a c : SCode} {t : Nat} (h : Lands (a ++ (plain [.jmp t] ++ c)) t) :
    Clear a (plain [.jmp t]) c := fun _ hu => List.mem_singleton.mp hu ▸ h

theorem drop_past (a c : SCode) (n : Nat) : (a ++ c).drop (a.length + n) = c.drop n := by
  rw [← List.drop_drop, List.drop_left]

theorem lands_in {a c : SCode} {n : Nat} (hn : n ≤ c.length) (h : scan false (c.drop n) = true) :
    Lands (a ++ c) (a.length + n) :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add_left hn _, by rw [drop_past]; exact h⟩

theorem clear_alloc (a : SCode) (x s w : Nat) {c : SCode} (h : scan false c = true) :
    Clear a (allocI x s w a.length) c := by
  intro t ht
  have hs : (allocI x s w a.length).filterMap goes =
      [a.length + 27, a.length + 27, a.length + 27, a.length + 27, a.length + 28] := by
    show ((getI .rdi w, none) :: _).filterMap goes = _
    rw [List.filterMap_cons_none (goes_getI .rdi none w)]
    show _ :: _ :: _ :: _ :: List.filterMap goes ((putI x .rax, none) :: (putI s .rcx, none) :: _) = _
    rw [List.filterMap_cons_none (goes_putI .rax none x), List.filterMap_cons_none (goes_putI .rcx none s)]
    show _ :: _ :: _ :: _ :: _ :: List.filterMap goes [(putI s .r8, none)] = _
    rw [List.filterMap_cons_none (goes_putI .r8 none s)]
    rfl
  have hl : ∀ n, n ≤ 28 → n ≤ (allocI x s w a.length ++ c).length := fun n hn => by
    rw [List.length_append]
    exact hn.trans (Nat.le_add_right 28 _)
  have h27 : Lands (a ++ (allocI x s w a.length ++ c)) (a.length + 27) := by
    refine lands_in (hl _ (Nat.le_succ _)) ?_
    show scan false ((putI s .r8, none) :: c) = true
    rw [scan_putI (.inr (.inl rfl))]
    exact h
  have h28 : Lands (a ++ (allocI x s w a.length ++ c)) (a.length + 28) := lands_in (hl _ (Nat.le_refl _)) h
  rw [hs] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem goes_wordAt (a i : Nat) (c : List S.SInstr) :
    (plain (wordAt a i ++ c)).filterMap goes = (plain c).filterMap goes := by
  show List.filterMap goes ((getI .rax a, none) :: (getI .rcx i, none) :: _) = _
  rw [List.filterMap_cons_none (goes_getI .rax none a), List.filterMap_cons_none (goes_getI .rcx none i)]
  rfl

/-- A line of the thin forms. -/
theorem clear_extra (y : Yard) (a : SCode) {c : SCode} (h : scan false c = true) (x : Extra) :
    Clear a ((x.image y a.length).getD []) c := by
  cases x with
  | spawn s d =>
    intro t ht
    have h1 : (spawnI y s d a.length).filterMap goes = [a.length + 12] :=
      congrArg (_ :: ·) (List.filterMap_cons_none (goes_putI .rax none s))
    replace ht : t ∈ (spawnI y s d a.length).filterMap goes := ht
    rw [h1] at ht
    rw [List.mem_singleton.mp ht]
    refine lands_in (c := spawnI y s d a.length ++ c) ?_ ((scan_putI (.inl rfl) s).trans h)
    rw [List.length_append]
    exact Nat.le_trans (Nat.le_succ 12) (Nat.le_add_right 13 _)
  | lock l r =>
    intro t ht
    rw [List.mem_singleton.mp (show t ∈ [a.length + 4] from ht)]
    refine lands_in (c := lockI y l r a.length ++ c) ?_ h
    rw [List.length_append]
    exact Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 8 _)
  | allocL b s =>
    show Clear a (((y.cell b).map (placeI · s b a.length)).getD []) c
    cases y.cell b with
    | none => exact clear_none rfl
    | some d =>
      intro t ht
      have h1 : (placeI d s b a.length).filterMap goes = [a.length + 13] :=
        congrArg (_ :: ·) (List.filterMap_cons_none (goes_putI .rax none s))
      replace ht : t ∈ (placeI d s b a.length).filterMap goes := ht
      rw [h1] at ht
      rw [List.mem_singleton.mp ht]
      refine lands_in (c := placeI d s b a.length ++ c) ?_ ((scan_putI (.inl rfl) s).trans h)
      rw [List.length_append]
      exact Nat.le_trans (Nat.le_succ 13) (Nat.le_add_right 14 _)
  | share _ d | grant _ d => exact clear_none (List.filterMap_cons_none (goes_getI .rcx none d))
  | _ => exact clear_none rfl

theorem clear_atom (a : SCode) {c : SCode} (h : scan false c = true) : ∀ x : Atom, Clear a (x.image size m a.length) c
  | .load x b i => by
    show Clear a (loadBy x b i (m.cell b)) c
    cases m.cell b with
    | some _ => exact clear_none (List.filterMap_cons_none (goes_putI .rax none x))
    | none => exact clear_none ((goes_wordAt b i _).trans
        ((List.filterMap_cons_none rfl).trans (List.filterMap_cons_none (goes_putI .rax none x))))
  | .store b i v => by
    show Clear a (storeBy b i v (m.cell b)) c
    cases m.cell b with
    | some _ => exact clear_none (List.filterMap_cons_none (goes_getI .rcx none v))
    | none => exact clear_none ((goes_wordAt b i _).trans (List.filterMap_cons_none (goes_getI .rcx none v)))
  | .allocS x s w => clear_alloc a x s w h
  | .free b => by
    show Clear a (freeBy b (size b) (m.cell b)) c
    cases m.cell b with
    | some _ => exact clear_none rfl
    | none => exact clear_none ((List.filterMap_cons_none (goes_getI .rdi none b)).trans
        (List.filterMap_cons_none (goes_getI .rsi none (size b))))
  | .send z v _ => clear_none ((List.filterMap_cons_none rfl).trans
      ((List.filterMap_cons_none (goes_getI .rsi none z)).trans (List.filterMap_cons_none (goes_getI .rdx none v))))
  | .ask _ => clear_none rfl
  | .take m' p => clear_none ((List.filterMap_cons_none (goes_getI .rdi none p)).trans
      (List.filterMap_cons_none (goes_putI .rax none m')))
  | .present x _ => clear_none (List.filterMap_cons_none (goes_putI .rdx none x))
  | .payload x m' => clear_none ((List.filterMap_cons_none (goes_getI .rax none m')).trans
      (List.filterMap_cons_none (goes_putI .rax none x)))
  | .more x _ => by
    show Clear a (m.more x _) c
    rw [Around.more]
    split
    · exact clear_none rfl
    · exact clear_extra _ a h x
  | .assert r => clear_none (List.filterMap_cons_none (goes_getI .rax none r))
  | .stop => by
    show Clear a (m.stop _) c
    have hl : ∀ {n : Nat} {c' : SCode}, n ≤ c'.length → n ≤ (c' ++ c).length := fun h1 => by
      rw [List.length_append]
      exact h1.trans (Nat.le_add_right _ _)
    obtain ⟨o, y⟩ := m
    cases y with
    | none =>
      intro t ht
      rw [List.mem_singleton.mp (show t ∈ [a.length + 5] from ht)]
      exact lands_in (c := stopI o a.length ++ c) (hl (Nat.le_of_ble_eq_true rfl)) h
    | some y =>
      intro t ht
      rw [List.mem_singleton.mp (show t ∈ [a.length + 6] from ht)]
      exact lands_in (c := endI o a.length ++ c) (hl (Nat.le_of_ble_eq_true rfl)) h

include hm in
/-- Every jump of the code of a tree leads to a place where no register is known. -/
theorem clear_image : ∀ (k : KCode) {l : Nat} {a c : SCode}, a.length = l → scan false c = true →
    Clear a (k.image size m tmp l) c
  | .done, _, _, _, _, _ => clear_none rfl
  | .set r e k, l, a, c, ha, h => by
    refine Clear.append (clear_none ?_) (clear_image k (by rw [List.length_append, ha]) h)
    rw [plain_append, List.filterMap_append, goes_eval]
    exact List.filterMap_cons_none (goes_putI .rax none r)
  | .atom x k, l, a, c, ha, h => by
    refine Clear.append ?_ (clear_image k (by rw [List.length_append, ha]) h)
    subst ha
    exact clear_atom a (scan_append (scan_image hm k _) h) x
  | .cond r t k, l, a, c, ha, h => by
    have hk : ∀ l, scan false (k.image size m tmp l ++ c) = true := fun l => scan_append (scan_image hm k l) h
    have h3 : ∀ j, (a ++ testI r j).length = l + 3 := fun j => by rw [List.length_append, ha]; rfl
    have h4 : ∀ j, (a ++ (testI r j ++ t.image size m tmp (l + 3))).length =
        l + 3 + (t.image size m tmp (l + 3)).length := fun j => by
      rw [← List.append_assoc, List.length_append, h3]
    refine Clear.append (Clear.append (clear_test ?_) (clear_image t (h3 _) (hk _))) (clear_image k (h4 _) h)
    rw [← List.append_assoc, ← List.append_assoc, List.append_assoc a]
    exact scan_at (h4 _) (hk _)
  | .alt r t e k, l, a, c, ha, h => by
    have hk : ∀ l, scan false (k.image size m tmp l ++ c) = true := fun l => scan_append (scan_image hm k l) h
    have he : ∀ l l', scan false (e.image size m tmp l ++ (k.image size m tmp l' ++ c)) = true := fun l _ =>
      scan_append (scan_image hm e l) (hk _)
    have hj : ∀ j (d : SCode), scan false d = true → scan false (plain [.jmp j] ++ d) = true := fun _ _ h => h
    have h3 : ∀ j, (a ++ testI r j).length = l + 3 := fun j => by rw [List.length_append, ha]; rfl
    have h4 : ∀ j, (a ++ (testI r j ++ t.image size m tmp (l + 3))).length =
        l + 3 + (t.image size m tmp (l + 3)).length := fun j => by
      rw [← List.append_assoc, List.length_append, h3]
    have h5 : ∀ j i, (a ++ (testI r j ++ t.image size m tmp (l + 3) ++ plain [.jmp i])).length =
        l + 3 + (t.image size m tmp (l + 3)).length + 1 := fun j i => by
      rw [← List.append_assoc, List.length_append, h4]; rfl
    have h6 : ∀ j i n,
        (a ++ (testI r j ++ t.image size m tmp (l + 3) ++ plain [.jmp i] ++ e.image size m tmp n)).length =
        l + 3 + (t.image size m tmp (l + 3)).length + 1 + (e.image size m tmp n).length := fun j i n => by
      rw [← List.append_assoc, List.length_append, h5]
    refine Clear.append (Clear.append (Clear.append (Clear.append (clear_test ?_)
      (clear_image t (h3 _) (hj _ _ (he _ _)))) (clear_jmp ?_)) (clear_image e (h5 _ _) (hk _)))
      (clear_image k (h6 _ _ _) h)
    · have h7 := fun i n n' => scan_at (h5 (l + 3 + (t.image size m tmp (l + 3)).length + 1) i) (he n n')
      simp only [List.append_assoc] at h7 ⊢
      exact h7 _ _ _
    · have h7 := fun i n n' => scan_at (h6 (l + 3 + (t.image size m tmp (l + 3)).length + 1) i n) (hk n')
      simp only [List.append_assoc] at h7 ⊢
      exact h7 _ _ _
  | .loop r b k, l, a, c, ha, h => by
    have hk : ∀ l, scan false (k.image size m tmp l ++ c) = true := fun l => scan_append (scan_image hm k l) h
    have h3 : ∀ j, (a ++ testI r j).length = l + 3 := fun j => by rw [List.length_append, ha]; rfl
    have h4 : ∀ j, (a ++ (testI r j ++ b.image size m tmp (l + 3))).length =
        l + 3 + (b.image size m tmp (l + 3)).length := fun j => by
      rw [← List.append_assoc, List.length_append, h3]
    have h5 : ∀ j i, (a ++ (testI r j ++ b.image size m tmp (l + 3) ++ plain [.jmp i])).length =
        l + 3 + (b.image size m tmp (l + 3)).length + 1 := fun j i => by
      rw [← List.append_assoc, List.length_append, h4]; rfl
    refine Clear.append (Clear.append (Clear.append (clear_test ?_) (clear_image b (h3 _) (hk _)))
      (clear_jmp ?_)) (clear_image k (h5 _ _) h)
    · have h7 := fun i n => scan_at (h5 (l + 3 + (b.image size m tmp (l + 3)).length + 1) i) (hk n)
      simp only [List.append_assoc] at h7 ⊢
      exact h7 _ _
    · have h6 := scan_at ha (scan_append (scan_image (size := size) (tmp := tmp) hm (.loop r b k) l) h)
      simpa only [KCode.image, List.append_assoc] using h6

end Gabbro.Core.Lang.M0a.OnS
