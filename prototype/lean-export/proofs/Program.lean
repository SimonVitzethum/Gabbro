import Begin
/-!
# From the texts to the declarations

The declarations of a file among the tokens are those that the table holds for it.
-/
open Gab' Spec Source Grammar Lexer

theorem pick_in (p : List Char → Prop) [DecidablePred p] : ∀ ws : List (List Char × Int),
    pick p ws = Prog.desk.NAME ∨ ∃ w ∈ ws, pick p ws = w.2
  | [] => .inl rfl
  | w :: ws => by
    unfold pick
    split
    · exact .inr ⟨w, List.mem_cons_self .., rfl⟩
    · exact (pick_in p ws).imp id fun ⟨x, h, g⟩ => ⟨x, List.mem_cons_of_mem _ h, g⟩

/-- No token of a text ends a file. -/
theorem tokAt_kind {b : Int → Int} {e i k j : Int} (h : TokAt b e i k j) : ¬ Ends k := by
  unfold Ends
  cases h with
  | word =>
    cases pick_in (fun s => j - i = s.length ∧ Spells b i s) words with
    | inl h => unfold wordKind; rw [h]; decide
    | inr h =>
      obtain ⟨w, h1, h2⟩ := h
      unfold wordKind; rw [h2]
      exact (by decide : ∀ w ∈ words, ¬ (w.2 = Prog.desk.END ∨ w.2 = Prog.desk.MODULE)) w h1
  | number => decide
  | string => decide
  | letter => decide
  | sign _ h => exact (by decide : ∀ s ∈ Lexer.signs, ¬ (code s = Prog.desk.END ∨ code s = Prog.desk.MODULE)) _ h

theorem lexAt_kinds {b : Int → Int} {e a i : Int} {ts : List Tok} (h : LexAt b e a i ts) : ∀ t ∈ ts, ¬ Ends t.kind := by
  induction h with
  | stop => exact fun _ h => nomatch h
  | skip _ _ ih => exact ih
  | tok h _ ih =>
    intro t ht
    cases ht with
    | head => exact tokAt_kind h
    | tail _ ht => exact ih t ht

theorem passAt_le {D : Desk} {n : Nat} {i j : Int} (h : PassAt D n i j) : i ≤ j := by
  induction h <;> omega

theorem inputAt_le {T : Tables'} {n : Nat} {i j : Int} (h : InputAt T n i j) : i ≤ j := by
  induction h <;> omega

theorem inputsAt_le {T : Tables'} {i j : Int} (h : InputsAt T i j) : i ≤ j := by
  induction h with
  | one h => exact inputAt_le h
  | more _ h ih => have := inputAt_le h; omega

theorem nextAt_le {T : Tables'} {i j : Int} {o : Option Span} (h : NextAt T i o j) : i ≤ j := by
  cases h with
  | «attribute» _ h =>
    cases h with
    | inl h => omega
    | inr h =>
      obtain ⟨_, k, h, _, hj⟩ := h
      have := inputsAt_le h
      omega
  | use _ h _ g => have := passAt_le g; cases h <;> omega
  | decl _ h _ g => have := passAt_le g; cases h <;> omega

theorem fileAt'_le {T : Tables'} {i j : Int} {ds : List Span} (h : FileAt' T i ds j) : i ≤ j := by
  induction h with
  | done => exact Int.le_refl _
  | more _ h _ ih => have := nextAt_le h; omega

theorem fileAt'_ends {T : Tables'} {i j : Int} {ds : List Span} (h : FileAt' T i ds j) : Ends (kind T j) := by
  induction h with
  | done h => exact h
  | more _ _ _ ih => exact ih

theorem kind_eq (T : Tables') (i : Int) : kind T i = if i ≥ T.tokens ∨ i ≥ Prog.desk.TOKENS then Prog.desk.END else T.kind[i]! := by
  show Prog.«parse.read».kind T i = _
  unfold Prog.«parse.read».kind
  refine body_of (Q := fun y => y = _) ?_
  rw [wp_ite]; exact ⟨fun h => by rw [ite_eq_left h]; exact rfl, fun h => by rw [ite_eq_right h]; exact rfl⟩

/-- A module among the tokens is the start of a file. -/
theorem module_at {T D : Tables'} (h : FilesAt T D T.files) (h0 : 0 < T.files) {i : Int} (hi : 0 ≤ i) (hk : kind D i = Prog.desk.MODULE) :
    ∃ g, 0 ≤ g ∧ g < T.files ∧ D.module[g]! = i := by
  have h1 : i < D.tokens ∧ D.kind[i]! = Prog.desk.MODULE := by
    rw [kind_eq] at hk
    split at hk
    · cases hk
    · next h => exact ⟨by omega, hk⟩
  have key : ∀ n : Nat, (n : Int) < T.files → D.module[(n : Int)]! ≤ i → ∃ g, 0 ≤ g ∧ g < T.files ∧ D.module[g]! = i := by
    intro n
    generalize hm : (T.files - n).toNat = m
    induction m using Nat.strongRecOn generalizing n with
    | _ m ih =>
      intro hn hl
      by_cases h2 : D.module[(n : Int)]! = i
      · exact ⟨n, by omega, hn, h2⟩
      obtain ⟨_, _, ts, h3, h4, h5⟩ := h.each n (by omega) hn
      have inside : ¬ i < (if (n : Int) + 1 < T.files then D.module[(n : Int) + 1]! else D.tokens) := by
        intro h6
        have h7 : (i - D.module[(n : Int)]! - 1).toNat < ts.length := by omega
        have h8 := h4 _ _ (List.getElem?_eq_getElem h7)
        rw [show D.module[(n : Int)]! + 1 + ((i - D.module[(n : Int)]! - 1).toNat : Int) = i by omega] at h8
        have h9 := lexAt_kinds h3 _ (List.getElem_mem h7)
        rw [← h8] at h9
        exact h9 (.inr h1.2)
      by_cases h6 : (n : Int) + 1 < T.files
      · rw [ite_eq_left h6] at inside
        exact ih (T.files - (n + 1 : Nat)).toNat (by omega) (n + 1) rfl (by omega) (by
          rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]; omega)
      · rw [ite_eq_right h6] at inside; omega
  exact key 0 h0 (by rw [show ((0 : Nat) : Int) = 0 from rfl, h.zero h0]; exact hi)

/-- The files start one behind the other. -/
theorem module_lt {T D : Tables'} (h : FilesAt T D T.files) : ∀ (m n : Nat), m < n → (n : Int) < T.files → D.module[(m : Int)]! < D.module[(n : Int)]!
  | _, 0, h1, _ => by omega
  | m, n + 1, h1, h2 => by
    obtain ⟨_, _, ts, _, _, h5⟩ := h.each n (by omega) (by omega)
    rw [ite_eq_left (by omega)] at h5
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]
    by_cases h3 : m = n
    · subst h3; omega
    · have := module_lt h m n (by omega) (by omega); omega

theorem module_le {T D : Tables'} (h : FilesAt T D T.files) {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T.files) :
    D.module[a]! ≤ D.module[b]! := by
  by_cases h1 : a = b
  · rw [h1]; exact Int.le_refl _
  · have := module_lt h a.toNat b.toNat (by omega) (by omega)
    rw [show ((a.toNat : Nat) : Int) = a by omega, show ((b.toNat : Nat) : Int) = b by omega] at this
    omega

/-- **Each file read is the file of that number.** -/
theorem starts_eq {T D d : Tables'} (h : FilesAt T D T.files) {B i : Int} {xs : List Filed} (hr : Read D d B xs i) (hl : (xs.length : Int) = T.files) :
    ∀ (n : Nat) x, xs[n]? = some x → x.start = D.module[(n : Int)]! := by
  have hlt : ∀ {n x}, xs[n]? = some x → n < xs.length := fun h => (List.getElem?_eq_some_iff.mp h).1
  -- Not before it: each starts behind the one before.
  have low : ∀ (n : Nat) x, xs[n]? = some x → D.module[(n : Int)]! ≤ x.start := by
    intro n
    induction n with
    | zero => intro x hx; rw [hr.start x hx]; exact Int.le_of_eq (h.zero (by have := hlt hx; omega))
    | succ n ih =>
      intro x hx
      have h1 := hlt hx
      have h2 : xs[n]? = some xs[n] := List.getElem?_eq_getElem (by omega)
      have h3 := ih _ h2
      have h4 := fileAt'_le (hr.each n _ h2).2.1
      rw [hr.link n _ x h2 hx] at h4
      obtain ⟨g, g0, g1, g2⟩ := module_at h (by omega) (i := x.start) (by
        obtain ⟨m0, _⟩ := h.each n (by omega) (by omega); omega) (hr.each _ x hx).1
      rw [← g2]
      refine module_le h (by omega) ?_ g1
      apply Classical.byContradiction; intro h5
      have := module_le h g0 (show g ≤ n by omega) (by omega)
      omega
  -- Not behind it: there are only so many.
  have high : ∀ (m n : Nat) x, xs.length - n = m → xs[n]? = some x → x.start ≤ D.module[(n : Int)]! := by
    intro m
    induction m with
    | zero => intro n x h1 hx; have := hlt hx; omega
    | succ m ih =>
      intro n x h1 hx
      have h2 := hlt hx
      have h3 := low n x hx
      obtain ⟨m0, _⟩ := h.each n (by omega) (by omega)
      obtain ⟨g, g0, g1, g2⟩ := module_at h (by omega) (i := x.start) (by omega) (hr.each _ x hx).1
      rw [← g2]
      refine module_le h g0 ?_ (by omega)
      by_cases h4 : n + 1 < xs.length
      · have h5 : xs[n + 1]? = some xs[n + 1] := List.getElem?_eq_getElem h4
        have h6 := ih (n + 1) _ (by omega) h5
        have h7 := fileAt'_le (hr.each n _ hx).2.1
        rw [hr.link n x _ hx h5] at h7
        rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega] at h6
        apply Classical.byContradiction; intro h8
        have := module_le h (show 0 ≤ (n : Int) + 1 by omega) (show (n : Int) + 1 ≤ g by omega) g1
        omega
      · omega
  exact fun n x hx => Int.le_antisymm (high _ n x rfl hx) (low n x hx)

/-- Where the declarations of file `k` stand in the table `d`, whose tokens are `D`: those from `first[k]` up to `lastOf k` are the
declarations between the title of the file and its end, in their order; each is found by its name. -/
structure DeclaredAt (d : Tables') (k : Int) : Prop where
  read : ∃ ds j, FileAt' d (d.module[k]! + 1) ds j ∧ (k + 1 < d.files → j = d.module[k + 1]!) ∧
    lastOf d k = d.first[k]! + ds.length ∧ ∀ (n : Nat) x, ds[n]? = some x → Entry d d k (d.first[k]! + n) x
  found : ∀ i, d.first[k]! ≤ i → i < lastOf d k → ∀ n, SameName d d.item[i]! n → Prog.«parse.names».of_file d k n < Prog.desk.ITEMS

theorem logOf_len_take : ∀ (xs : List Filed) (f : Int) (n : Nat) x, xs[n]? = some x →
    (logOf f (xs.take (n + 1))).length = (logOf f (xs.take n)).length + x.spans.length ∧
      ∀ (m : Nat) s, x.spans[m]? = some s → (logOf f xs)[(logOf f (xs.take n)).length + m]? = some (f + n, s)
  | [], _, _, _, h => by cases h
  | y :: ys, f, 0, x, h => by
    cases h
    refine ⟨?_, fun m s hs => ?_⟩
    · show (y.spans.map (f, ·) ++ logOf (f + 1) (ys.take 0)).length = 0 + y.spans.length
      rw [List.take_zero, List.length_append, List.length_map]; show _ + 0 = _; omega
    · show (y.spans.map (f, ·) ++ logOf (f + 1) ys)[0 + m]? = _
      rw [Nat.zero_add, List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hs).1), List.getElem?_map, hs,
        show f + ((0 : Nat) : Int) = f by omega]; rfl
  | y :: ys, f, n + 1, x, h => by
    obtain ⟨h1, h2⟩ := logOf_len_take ys (f + 1) n x h
    refine ⟨?_, fun m s hs => ?_⟩
    · show (y.spans.map (f, ·) ++ logOf (f + 1) (ys.take (n + 1))).length = (y.spans.map (f, ·) ++ logOf (f + 1) (ys.take n)).length + _
      rw [List.length_append, List.length_append, h1]; omega
    · show (y.spans.map (f, ·) ++ logOf (f + 1) ys)[(y.spans.map (f, ·) ++ logOf (f + 1) (ys.take n)).length + m]? = _
      rw [List.length_append, Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h2 m s hs]
      rw [show f + 1 + (n : Int) = f + ((n + 1 : Nat) : Int) by omega]

theorem fileAt'_texts {d D : Tables'} (h : ∀ i, kind d i = kind D i) {i j : Int} {ds : List Span} (g : FileAt' d i ds j) : FileAt' D i ds j := by
  have may : ∀ {i k}, May (over d) Prog.desk.PUB i k → May (over D) Prog.desk.PUB i k := fun {i k} g => by
    have h : kind (over d).t i = kind (over D).t i := h i
    unfold May at *; rw [← h]; exact g
  induction g with
  | done a => exact .done (h _ ▸ a)
  | more a b _ ih =>
    refine .more (h _ ▸ a) ?_ ih
    cases b with
    | «attribute» a b => exact .attribute (h _ ▸ a) (b.texts h)
    | use a b c e => exact .use (h _ ▸ a) (may b) (h _ ▸ c) (passAt_texts h e)
    | decl a b c e => exact .decl (h _ ▸ a) (may b) (h _ ▸ c) (passAt_texts h e)

theorem declared {T D d : Tables'} (h : FilesAt T D T.files) (hk : Kept D d) {i : Int} {xs : List Filed}
    (hr : Read D d (max 0 D.files) xs i) (hl : (xs.length : Int) = D.files) {k : Int} (k0 : 0 ≤ k) (k1 : k < T.files) : DeclaredAt d k := by
  have hK := kind_texts hk.texts
  have hm : d.module = D.module := congrArg (·.2.2.2.2.2.2.2.2.2.2.2) hk.texts
  have hf : d.files = D.files := congrArg (·.2.2.2.2.2.1) hk.texts
  have hF := h.files
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = k := ⟨k.toNat, by omega⟩
  subst hn
  have h1 : xs[n]? = some xs[n] := List.getElem?_eq_getElem (by omega)
  obtain ⟨e1, e2, e3⟩ := hr.each n _ h1
  obtain ⟨t1, t2⟩ := logOf_len_take xs 0 n _ h1
  have hlast : lastOf d n = d.first[(n : Int)]! + xs[n].spans.length := by
    unfold lastOf
    by_cases h2 : n + 1 < xs.length
    · have h3 := (hr.each (n + 1) _ (List.getElem?_eq_getElem h2)).2.2
      rw [ite_eq_left (by omega), show (n : Int) + 1 = ((n + 1 : Nat) : Int) by omega, h3]; omega
    · rw [ite_eq_right (by omega), hr.log.count]
      rw [List.take_of_length_le (by omega)] at t1; omega
  have entry : ∀ (m : Nat) x, xs[n].spans[m]? = some x → Entry D d n (d.first[(n : Int)]! + m) x := fun m x hx => by
    have h2 := hr.log.entries _ _ _ (t2 m x hx)
    rw [show max 0 D.files + (((logOf 0 (xs.take n)).length + m : Nat) : Int) = d.first[(n : Int)]! + m by omega,
      show (0 : Int) + n = n by omega] at h2
    exact h2
  refine ⟨⟨_, _, fileAt'_texts (fun i => (hK i).symm) (by rw [hm, ← starts_eq h hr (by omega) n _ h1]; exact e2), fun h2 => ?_, hlast,
    fun m x hx => ?_⟩, fun j j0 j1 a ha => ?_⟩
  · have h3 : n + 1 < xs.length := by omega
    have h4 : xs[n + 1]? = some xs[n + 1] := List.getElem?_eq_getElem h3
    rw [hr.link n _ _ h1 h4, starts_eq h hr (by omega) _ _ h4, hm, show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]
  · obtain ⟨g1, g2, g3, g4, g5⟩ := entry m x hx
    exact ⟨g1, g2, g3, g4, by rw [hK]; exact g5⟩
  · have h2 : (j - d.first[(n : Int)]!).toNat < xs[n].spans.length := by omega
    have h3 := entry _ _ (List.getElem?_eq_getElem h2)
    rw [show d.first[(n : Int)]! + ((j - d.first[(n : Int)]!).toNat : Int) = j by omega] at h3
    have h4 := hk.first n
    have h5 := hr.log.leads j (by omega) (by
      have h7 := (List.getElem?_eq_some_iff.mp (t2 _ _ (List.getElem?_eq_getElem h2))).1
      have := hr.log.count; omega)
    have h6 := of_file_finds (T := d) hr.log.slots (k := j) (n := a) (by omega) (by unfold homeOf; rw [place_texts hk.texts]; exact h5) ha
    rwa [h3.file] at h6

/-- Every module stands in the table and is found there. -/
theorem modules_right {D d : Tables'} (hk : Kept D d) {B i : Int} {xs : List Filed} (hB : B = max 0 D.files) (hr : Read D d B xs i) : Modules d := by
  have hm : d.module = D.module := congrArg (·.2.2.2.2.2.2.2.2.2.2.2) hk.texts
  have hf : d.files = D.files := congrArg (·.2.2.2.2.2.1) hk.texts
  have hc := hr.log.count
  have hl : ∀ k, 0 ≤ k → k < d.items → Leads d.slots (homeOf d k) k := fun k k0 k1 => by
    unfold homeOf; rw [place_texts hk.texts]; exact hr.log.leads k k0 k1
  refine ⟨fun k k0 k1 => ?_, fun k k0 k1 => hl k k0 (by omega), hl, hr.log.slots, hr.log.filled, fun a h1 h2 => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := hr.log.modules k k0 (by omega)
    exact ⟨g1, by rw [hm]; exact g2, g3, g4, g5⟩
  · have h3 := hr.log.slots a
    have h4 := hr.log.filled a
    by_cases h5 : B ≤ d.slots[a]! - 1
    · exact absurd h2 (hr.log.sorts _ h5 (by omega))
    · omega

theorem begin_steps {T d : Tables'} {r r' : Prog.desk.Reading} (e : Prog.translate.begin T r = (.ok (), d, r')) :
    (Prog.translate.tokens T).1 = .ok () ∧ (Prog.«parse.collect».all (Prog.translate.tokens T).2 r).1 = .ok () ∧
      (Prog.«parse.collect».all (Prog.translate.tokens T).2 r).2.1 = d := by
  unfold Prog.translate.begin at e
  generalize Prog.translate.tokens T = p at e ⊢
  obtain ⟨v, D⟩ := p
  cases v with
  | error x =>
    have h : ((.error x : Except Prog.desk.Trouble Unit), D, r) = (.ok (), d, r') := e
    exact nomatch congrArg Prod.fst h
  | ok v =>
    dsimp only at e ⊢
    have g : (Prog.parse.begin D r) = ((Prog.«parse.collect».all D r).1, (Prog.«parse.collect».all D r).2) := by
      unfold Prog.parse.begin
      generalize Prog.«parse.collect».all D r = q
      obtain ⟨v, a, b⟩ := q
      cases v <;> rfl
    rw [g] at e; clear g
    generalize Prog.«parse.collect».all D r = q at e ⊢
    obtain ⟨v, a, b⟩ := q
    cases v with
    | error x =>
      have h : ((.error .expected : Except Prog.desk.Trouble Unit), a, b) = (.ok (), d, r') := e
      exact nomatch congrArg Prod.fst h
    | ok v =>
      have h : ((.ok () : Except Prog.desk.Trouble Unit), a, b) = (.ok (), d, r') := e
      exact ⟨rfl, rfl, congrArg (·.2.1) h⟩

/-- **The whole program.** Once it has begun, the tokens of each file are those of its text; the declarations of each file are
those among its tokens; and however many workers there are and however the files fall to them, every page they write is
right. -/
theorem program_right {T : Tables'} (hT : Laid T) {r : Prog.desk.Reading} (hr : Bare r) {d : Tables'} {r' : Prog.desk.Reading}
    (e : Prog.translate.begin T r = (.ok (), d, r')) :
    (∀ k, 0 ≤ k → k < T.files → FileAt T d k d.module[k]! (if k + 1 < T.files then d.module[k + 1]! else d.tokens) ∧ DeclaredAt d k) ∧
    ∀ (missing : List Bool) (taken : List (Nat × Int)) (w : Nat → Worker) (_ : ∀ i, (w i).For d missing) (pages : List (Int × List Int)),
      passOf w taken = some pages → pages.map Prod.fst = taken.map Prod.snd ∧ ∀ p ∈ pages, PageOf d missing p.1 p.2 := by
  have h := begin_right hT hr (by rw [e])
  rw [e] at h
  obtain ⟨h1, h2, h3⟩ := begin_steps e
  have h4 := tokens_filed hT.toTexts h1
  generalize (Prog.translate.tokens T).2 = D at h2 h3 h4
  have hk : Kept D D := ⟨rfl, fun c => by rw [h4.begins]; exact hT.begins c, fun c => by rw [h4.first]; exact hT.first c,
    by rw [h4.items]; exact hT.items⟩
  obtain ⟨xs, i, h5, h6⟩ := all_read hk hr h2
  have h7 := collect_kept hk hr () h2
  rw [h3] at h5 h7
  have hf : d.files = T.files := (congrArg (·.2.2.2.2.2.1) h7.texts : d.files = D.files).trans h4.files
  have h8 : Ready d := ⟨modules_right h7 rfl h5, fun k k0 k1 => (h.2 k k0 (by omega)).1, h.1.begins, h.1.start, h.1.first, h.1.items⟩
  refine ⟨fun k k0 k1 => ⟨h.2 k k0 k1, ?_⟩, fun missing taken w hw pages => every_page_right h8 taken w hw pages⟩
  rw [show max 0 T.files = T.files by omega] at h4
  exact declared h4 h7 h5 h6 k0 k1

#print axioms program_right
