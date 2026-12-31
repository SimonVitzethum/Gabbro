import UniqueTokens
import Workers
import Prog.translate
/-!
# What stands on the desk once the program has begun

Behind the title of each file stand the tokens of its text, file by file; and every file can have its turn.
-/
open Gab' Spec Lexer

theorem spells_inside {B : List Int} {e : Int} : ∀ (s : List Char) {i : Int}, i ≤ e → (∀ c ∈ s, (c.toNat : Int) ≠ 0) →
    Spells (letterAt B e) i s → i + s.length ≤ e
  | [], i, h, _, _ => by rw [List.length_nil]; omega
  | c :: cs, i, h, g, h1 => by
    have h2 : i < e := Classical.byContradiction fun n => g c (List.mem_cons_self ..) (by
      rw [← h1.1]; unfold letterAt; rw [ite_eq_left (.inl (Int.not_lt.mp n))])
    have := spells_inside cs (i := i + 1) (by omega) (fun c hc => g c (List.mem_cons_of_mem _ hc)) h1.2
    rw [List.length_cons]; omega

theorem Lexer.Quoted.inside {b : Int → Int} {e q i j : Int} (h : Quoted b e q i j) : i ≤ j ∧ j ≤ e := by
  induction h with
  | stop => omega
  | plain _ _ _ _ _ ih => omega
  | escaped _ _ _ _ _ ih => omega

theorem Lexer.LexAt.spelt {B : List Int} {e a i : Int} {ts : List Tok} (h : LexAt (letterAt B e) e a i ts) :
    ∀ t ∈ ts, t.start ≤ t.stop ∧ t.stop ≤ e := by
  induction h with
  | stop => intro t h; cases h
  | skip _ _ ih => exact ih
  | tok h _ ih =>
    intro t ht
    cases ht with
    | head =>
      cases h with
      | word _ _ h => exact ⟨h.1, h.2.1⟩
      | number _ _ h => exact ⟨h.1, h.2.1⟩
      | string _ _ h => have := h.inside; exact ⟨by dsimp only; omega, this.2⟩
      | letter _ _ h => have := h.inside; exact ⟨by dsimp only; omega, this.2⟩
      | sign h1 h2 h3 =>
        have := spells_inside _ (by omega) ((by decide : ∀ s ∈ signs, ∀ c ∈ s, (c.toNat : Int) ≠ 0) _ h2) h3
        exact ⟨by dsimp only; omega, this⟩
    | tail _ ht => exact ih t ht

theorem Lexer.LexAt.behind {b : Int → Int} {e a i : Int} {ts : List Tok} (h : LexAt b e a i ts) : ∀ t ∈ ts, i ≤ t.start := by
  induction h with
  | stop => intro t h; cases h
  | skip h _ ih =>
    intro t ht
    have h1 := ih t ht
    cases h with
    | blank => omega
    | comment _ _ _ h => have := h.1; omega
  | tok h _ ih =>
    intro t ht
    cases ht with
    | head => exact Int.le_refl _
    | tail _ ht =>
      have h1 := ih t ht
      cases h with
      | word _ _ h => have := h.1; omega
      | number _ _ h => have := h.1; omega
      | string _ _ h => have := h.before; omega
      | letter _ _ h => have := h.before; omega
      | sign => omega

/-- From token `m` up to token `n` stand the title of file `k` and the tokens of its text. -/
def FileAt (T d : Tables') (k m n : Int) : Prop :=
  0 ≤ m ∧ tokenOf d m = ⟨Prog.desk.MODULE, T.title[k]!, T.text[k]!, 0⟩ ∧
    ∃ ts, LexAt (letterAt T.bytes T.close[k]!) T.close[k]! T.text[k]! T.text[k]! ts ∧
      (∀ (j : Nat) t, ts[j]? = some t → tokenOf d (m + 1 + j) = t) ∧ n = m + 1 + ts.length

/-- Every token lies in the bytes. -/
def Spelt (T : Tables') : Prop := ∀ k : Int, T.start[k]! ≤ T.stop[k]! ∧ T.stop[k]! ≤ Prog.desk.BYTES

/-- The first `i` files stand on the desk, one behind the other. -/
structure FilesAt (T d : Tables') (i : Int) : Prop where
  bytes : d.bytes = T.bytes
  title : d.title = T.title
  text : d.text = T.text
  close : d.close = T.close
  files : d.files = T.files
  begins : d.begins = T.begins
  first : d.first = T.first
  items : d.items = T.items
  tokens : 0 ≤ d.tokens
  start : ∀ k : Int, 0 ≤ d.start[k]!
  spelt : Spelt d
  zero : 0 < i → d.module[0]! = 0
  none : i = 0 → d.tokens = 0
  inside : ∀ k, 0 ≤ k → k < i → d.module[k]! < d.tokens
  each : ∀ k, 0 ≤ k → k < i → FileAt T d k d.module[k]! (if k + 1 < i then d.module[k + 1]! else d.tokens)

theorem Added.start {T d : Tables'} {ts : List Tok} (h : Added T d ts) (h1 : ∀ k : Int, 0 ≤ T.start[k]!) (h2 : ∀ t ∈ ts, 0 ≤ t.start) :
    ∀ k : Int, 0 ≤ d.start[k]! := by
  intro k
  have hs : ∀ {t}, tokenOf d k = t → d.start[k]! = t.start := fun h => by rw [← h]; rfl
  by_cases k0 : k < 0
  · rw [negative _ k0]; exact Int.le_refl 0
  by_cases k1 : k < T.tokens
  · rw [hs (h.old k (by omega) k1)]; exact h1 k
  have hc := h.count
  by_cases k2 : d.tokens ≤ k
  · rw [hs (h.rest k k2)]; exact h1 k
  have k3 : (k - T.tokens).toNat < ts.length := by omega
  have k4 := h.new (k - T.tokens).toNat _ (List.getElem?_eq_getElem k3)
  rw [show T.tokens + ((k - T.tokens).toNat : Int) = k by omega] at k4
  rw [hs k4]; exact h2 _ (List.getElem_mem k3)

theorem Added.spelt {T d : Tables'} {ts : List Tok} (h : Added T d ts) (h1 : Spelt T)
    (h2 : ∀ t ∈ ts, t.start ≤ t.stop ∧ t.stop ≤ Prog.desk.BYTES) : Spelt d := by
  intro k
  have hs : ∀ {t}, tokenOf d k = t → d.start[k]! = t.start ∧ d.stop[k]! = t.stop := fun h => by rw [← h]; exact ⟨rfl, rfl⟩
  by_cases k0 : k < 0
  · rw [negative _ k0, negative _ k0]; exact ⟨Int.le_refl 0, by decide⟩
  by_cases k1 : k < T.tokens
  · rw [(hs (h.old k (by omega) k1)).1, (hs (h.old k (by omega) k1)).2]; exact h1 k
  have hc := h.count
  by_cases k2 : d.tokens ≤ k
  · rw [(hs (h.rest k k2)).1, (hs (h.rest k k2)).2]; exact h1 k
  have k3 : (k - T.tokens).toNat < ts.length := by omega
  have k4 := h.new (k - T.tokens).toNat _ (List.getElem?_eq_getElem k3)
  rw [show T.tokens + ((k - T.tokens).toNat : Int) = k by omega] at k4
  rw [(hs k4).1, (hs k4).2]; exact h2 _ (List.getElem_mem k3)

theorem FileAt.move {T d e : Tables'} {k m n : Int} (h : FileAt T d k m n) (g : ∀ j, 0 ≤ j → j < n → tokenOf e j = tokenOf d j) :
    FileAt T e k m n := by
  obtain ⟨h1, h2, ts, h3, h4, h5⟩ := h
  refine ⟨h1, (g m h1 (by omega)).trans h2, ts, h3, fun j t hj => ?_, h5⟩
  have h6 : j < ts.length := (List.getElem?_eq_some_iff.mp hj).1
  exact (g _ (by omega) (by omega)).trans (h4 j t hj)

/-- The numbers that say where the texts and titles lie. -/
structure Texts (T : Tables') : Prop where
  title : ∀ k : Int, 0 ≤ T.title[k]!
  text : ∀ k : Int, 0 ≤ T.text[k]!
  start : ∀ k : Int, 0 ≤ T.start[k]!
  before : ∀ k : Int, T.title[k]! ≤ T.text[k]!
  spelt : Spelt T

theorem FilesAt.next {T d d2 d3 : Tables'} {i : Int} {ts : List Tok} (hT : Texts T) (h : FilesAt T d i) (h0 : 0 ≤ i) (hi : i < d.module.len)
    (hin : T.text[i]! ≤ T.close[i]! ∧ T.close[i]! ≤ Prog.desk.BYTES)
    (h2 : Added (d.set'module (Gab'.set d.module i d.tokens)) d2 [⟨Prog.desk.MODULE, T.title[i]!, T.text[i]!, 0⟩])
    (h3 : LexAt (letterAt T.bytes T.close[i]!) T.close[i]! T.text[i]! T.text[i]! ts) (h4 : Added d2 d3 ts) : FilesAt T d3 (i + 1) := by
  have h5 := h2.trans h4
  have hc : d3.tokens = d.tokens + 1 + ts.length := by
    have := h5.count
    rw [List.length_append, List.length_cons, List.length_nil] at this
    have g : (d.set'module (Gab'.set d.module i d.tokens)).tokens = d.tokens := rfl
    omega
  have ho : ∀ j, 0 ≤ j → j < d.tokens → tokenOf d3 j = tokenOf d j := h5.old
  have hs : ∀ {β : Type} (f : Tables' → β) (_ : ∀ T, f (bare T) = f T), f d3 = f (d.set'module (Gab'.set d.module i d.tokens)) := by
    intro β f hf
    rw [← hf d3, h5.same, hf]
  have hm : d3.module = Gab'.set d.module i d.tokens := hs (·.module) fun _ => rfl
  have ht := h.tokens
  refine ⟨(hs (·.bytes) fun _ => rfl).trans h.bytes, (hs (·.title) fun _ => rfl).trans h.title, (hs (·.text) fun _ => rfl).trans h.text,
    (hs (·.close) fun _ => rfl).trans h.close, (hs (·.files) fun _ => rfl).trans h.files, (hs (·.begins) fun _ => rfl).trans h.begins,
    (hs (·.first) fun _ => rfl).trans h.first, (hs (·.items) fun _ => rfl).trans h.items, by omega,
    h5.start (T := d.set'module (Gab'.set d.module i d.tokens)) h.start ?_,
    h5.spelt (T := d.set'module (Gab'.set d.module i d.tokens)) h.spelt ?_, fun _ => ?_, fun _ => by omega, fun k k0 k1 => ?_, fun k k0 k1 => ?_⟩
  rotate_left
  · intro t ht
    cases List.mem_append.mp ht with
    | inl ht => rw [List.mem_singleton.mp ht]; exact ⟨hT.before i, by dsimp only; omega⟩
    | inr ht => have := h3.spelt t ht; exact ⟨this.1, by omega⟩
  · rw [hm]
    by_cases k2 : i = 0
    · subst k2; rw [set_same _ _ h0 hi]; exact h.none rfl
    · rw [set_other _ _ h0 (Int.le_refl 0) k2]; exact h.zero (by omega)
  rotate_left 2
  · intro t ht
    cases List.mem_append.mp ht with
    | inl ht => rw [List.mem_singleton.mp ht]; exact hT.title i
    | inr ht => exact Int.le_trans (hT.text i) (h3.behind t ht)
  · rw [hm]
    by_cases k2 : k = i
    · rw [k2, set_same _ _ h0 hi]; omega
    · rw [set_other _ _ h0 k0 (by omega)]; have := h.inside k k0 (by omega); omega
  · by_cases k2 : k = i
    · subst k2
      rw [ite_eq_right (by omega), hm, set_same _ _ h0 hi]
      refine ⟨ht, ?_, ts, h3, fun j t hj => ?_, hc⟩
      · have := h5.new 0 _ rfl
        rw [show (d.set'module (Gab'.set d.module k d.tokens)).tokens + ((0 : Nat) : Int) = d.tokens from Int.add_zero _] at this
        exact this
      · have := h5.new (j + 1) t (by rw [List.singleton_append, List.getElem?_cons_succ]; exact hj)
        rwa [show (d.set'module (Gab'.set d.module k d.tokens)).tokens + ((j + 1 : Nat) : Int) = d.tokens + 1 + j by
          show d.tokens + ((j + 1 : Nat) : Int) = d.tokens + 1 + j; omega] at this
    · have h6 := h.each k k0 (by omega)
      rw [ite_eq_left (by omega), hm, set_other _ _ h0 k0 (by omega)]
      by_cases k3 : k + 1 = i
      · rw [ite_eq_right (by omega)] at h6
        rw [k3, set_same _ _ h0 hi]
        exact h6.move ho
      · rw [ite_eq_left (by omega)] at h6
        rw [set_other _ _ h0 (by omega) (by omega)]
        have := h.inside (k + 1) (by omega) (by omega)
        exact h6.move fun j j0 j1 => ho j j0 (by omega)

theorem tokens_filed {T : Tables'} (hT : Texts T) : (Prog.translate.tokens T).1 = .ok () →
    FilesAt T (Prog.translate.tokens T).2 (max 0 T.files) := by
  have ht := token_wrote
  have hr := fun (d : Tables') (h : 0 ≤ d.tokens) (a e : Int) => read_lexed d h (a := a) (e := e)
  unfold Prog.translate.tokens
  obtain ⟨token, hf⟩ : ∃ f, f = Prog.lex.token := ⟨_, rfl⟩
  rw [← hf] at ht ⊢; clear hf
  obtain ⟨read, hf⟩ : ∃ f, f = Prog.lex.read := ⟨_, rfl⟩
  rw [← hf] at hr ⊢; clear hf
  refine body_of (Q := fun y : Except _ Unit × Tables' => y.1 = .ok () → FilesAt T y.2 (max 0 T.files)) ?_
  refine next_of (fun d => FilesAt T d (max 0 T.files)) (eachFlow_wp (fun i d => 0 ≤ i ∧ FilesAt T d i) ?_ ?_ fun _ h => h.2) fun _ h _ => h
  · exact ⟨Int.le_refl 0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Int.le_refl 0, hT.start, hT.spelt, fun h => by omega, fun _ => rfl, fun k _ _ => by omega, fun k _ _ => by omega⟩
  intro i d _ _ ⟨h0, h⟩
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h1 => ?_⟩
  rw [h.title, h.text, h.close]
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h2 => ?_⟩
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h3 => ?_⟩
  have h4 := ht (d.set'module (Gab'.set d.module i d.tokens)) h.tokens _ _ _ _ h3
  generalize (token _ _ _ _ _).2 = d2 at h4 ⊢
  have h5 : 0 ≤ d2.tokens := by
    have h6 := h4.count
    have h7 := h.tokens
    have g : (d.set'module (Gab'.set d.module i d.tokens)).tokens = d.tokens := rfl
    omega
  have h6 : d2.bytes = T.bytes := h4.bytes.trans h.bytes
  have h7 := hr d2 h5 T.text[i]! T.close[i]! (hT.text i) (by omega) (by omega)
  rw [h6] at h7
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h8 => ?_⟩
  obtain ⟨ts, h9, h10⟩ := h7 h8
  exact ⟨by omega, h.next hT h0 (by omega) (by omega) h4 h9 h10⟩

#print axioms tokens_filed

/-- Nothing in the tables points in front of the text. -/
structure FromZero (T : Tables') : Prop where
  begins : ∀ c : Int, 0 ≤ T.begins[c]!
  start : ∀ k : Int, 0 ≤ T.start[k]!
  spelt : Spelt T
  first : ∀ k : Int, 0 ≤ T.first[k]!
  items : 0 ≤ T.items

/-- The desk before the program begins: the texts of the files lie there, and nothing is known yet. -/
structure Laid (T : Tables') : Prop extends Texts T where
  begins : ∀ k : Int, 0 ≤ T.begins[k]!
  first : ∀ k : Int, 0 ≤ T.first[k]!
  items : 0 ≤ T.items

theorem begin_right {T : Tables'} (hT : Laid T) {r : Prog.desk.Reading} (hr : Bare r) : (Prog.translate.begin T r).1 = .ok () →
    FromZero (Prog.translate.begin T r).2.1 ∧ ∀ k, 0 ≤ k → k < T.files →
      FileAt T (Prog.translate.begin T r).2.1 k (Prog.translate.begin T r).2.1.module[k]!
        (if k + 1 < T.files then (Prog.translate.begin T r).2.1.module[k + 1]! else (Prog.translate.begin T r).2.1.tokens) := by
  have h1 := tokens_filed hT.toTexts
  have h2 := fun (d : Tables') hb hf hi => begin_kept (D := d) hb hf hi hr
  unfold Prog.translate.begin
  obtain ⟨tokens, hf⟩ : ∃ f, f = Prog.translate.tokens := ⟨_, rfl⟩
  rw [← hf] at h1 ⊢; clear hf
  obtain ⟨start, hf⟩ : ∃ f, f = Prog.parse.begin := ⟨_, rfl⟩
  rw [← hf] at h2 ⊢; clear hf
  refine body_of (Q := fun y : Except _ Unit × Tables' × Prog.desk.Reading => y.1 = .ok () → FromZero y.2.1 ∧ ∀ k, 0 ≤ k → k < T.files →
      FileAt T y.2.1 k y.2.1.module[k]! (if k + 1 < T.files then y.2.1.module[k + 1]! else y.2.1.tokens)) ?_
  dsimp only
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h3 => ?_⟩
  have h4 := h1 h3
  have h5 := h2 (tokens T).2 (fun c => by rw [h4.begins]; exact hT.begins c) (fun c => by rw [h4.first]; exact hT.first c)
    (by rw [h4.items]; exact hT.items)
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h6 _ => ?_⟩
  have h7 : Kept (tokens T).2 (start (tokens T).2 r).2.1 := h5 _ h6
  generalize (start (tokens T).2 r).2.1 = d at h7 ⊢
  generalize (tokens T).2 = e at h4 h7
  have ht := h7.texts
  have hs : ∀ {β : Type} (f : Tables' → β) (g : _ → β) (_ : ∀ T : Tables', g T.texts = f T), f d = f e := by
    intro β f g hg
    rw [← hg d, ht, hg]
  have s1 : d.start = e.start := hs (·.start) (·.2.2.2.2.2.2.2.1) fun _ => rfl
  have s2 : d.module = e.module := hs (·.module) (·.2.2.2.2.2.2.2.2.2.2.2) fun _ => rfl
  have s3 : d.tokens = e.tokens := hs (·.tokens) (·.2.2.2.2.2.2.2.2.2.2.1) fun _ => rfl
  have s4 : d.kind = e.kind := hs (·.kind) (·.2.2.2.2.2.2.1) fun _ => rfl
  have s5 : d.stop = e.stop := hs (·.stop) (·.2.2.2.2.2.2.2.2.1) fun _ => rfl
  have s6 : d.line = e.line := hs (·.line) (·.2.2.2.2.2.2.2.2.2.1) fun _ => rfl
  refine ⟨⟨h7.begins, fun k => by rw [s1]; exact h4.start k, fun k => by rw [s1, s5]; exact h4.spelt k, h7.first, h7.items⟩, fun k k0 k1 => ?_⟩
  have h8 := h4.each k k0 (by omega)
  rw [show (max 0 T.files) = T.files by omega] at h8
  rw [s2, s3]
  exact h8.move fun j _ _ => by unfold tokenOf; rw [s1, s4, s5, s6]

#print axioms begin_right
