import Written
/-! # The page of a file -/
open Gab' Spec Source Grammar

/-- The module of the `k`th file that this one uses, if it is another one. -/
def importOf (D : Desk) (file k : Int) : Option Name :=
  let other := Prog.parse.used_file D k
  if other < Prog.desk.FILES ∧ other ≠ file then some D.t.module[other]! else none

/-- The first lines of a page: what it uses. -/
def headOf (D : Desk) (file : Int) : Tree :=
  .node Prog.pattern.HEAD 0 (((List.range D.taken.toNat).filterMap fun k : Nat => importOf D file k).map (leaf Prog.pattern.IMPORT))

/-- A comment: this declaration is not translated, and at which line of its text that was seen. -/
def leftOut (D : Desk) (line : Int) (item : Item) : Tree := .node Prog.pattern.LEFT_OUT D.t.item[item]! [leaf Prog.pattern.DECIMAL line]

/-- `t` is the text for the declarations from place `k` of the order on, group by group: the Lean trees of what the grammar
reads there, or a comment for each. -/
inductive Body (D : Desk) (last : Int) : Int → List Int → Prop
  | done {k} : last ≤ k → Body D last k []
  | group {k m d c ds t ts} : k < m → m ≤ last → m = Prog.parse.together D k last → Circle c ds → OnlyReady D d → (ds.length : Int) = m - k → Listed d k ds →
      textOf d (leanOf d c ds) = some t → Body D last m ts → Body D last k (t ++ ts)
  | out {k m line t ts} : k < m → m ≤ last → m = Prog.parse.together D k last →
      textOf D ((List.range (m - k).toNat).map fun n => leftOut D line D.order[k + (n : Nat)]!) = some t →
      Body D last m ts → Body D last k (t ++ ts)

theorem OnlyReady.together {D d : Desk} (h : OnlyReady D d) (k m : Int) : Prog.parse.together d k m = Prog.parse.together D k m := by
  obtain ⟨v, h⟩ := h; subst h; rfl

/-- What a desk is before a file and behind it. -/
structure Begun (d : Desk) : Prop where
  placed : Placed d
  begins : ∀ c : Int, 0 ≤ d.t.begins[c]!

/-- What a call owes that writes these trees and nothing else. -/
def Only {τ : Type} (ts : List Tree) (x : Except Trouble τ × Wds) : Prop := ∀ v, x.1 = .ok v → Good x.2 ∧ x.2.all = forest ts

theorem head_only (D : Desk) (file : Int) {o : Wds} (ho : o.word.len = Prog.tree.WORDS) : Only [headOf D file] (Prog.translate.head D file o) := by
  have h1 := cleared ho
  unfold Prog.translate.head
  cover q := Prog.tree.Words.set'used o 0 at h1
  obtain ⟨h1, h2⟩ := h1
  refine body_of (Q := fun x : Except Trouble Unit × Wds => Only [headOf D file] x) ?_
  node on Since.start h1 with n o1 h3 h4
  let trees := fun n : Nat => ((List.range n).filterMap fun k : Nat => importOf D file k).map (leaf Prog.pattern.IMPORT)
  let I := fun (k : Int) (o : Wds) => 0 ≤ k ∧ Since o1 (forest (trees k.toNat)) o
  refine eachFlow_wp I ⟨Int.le_refl _, (h4 : Since o1 (forest (trees 0)) o1)⟩ ?_ ?_
  · intro k o2 k1 _ ⟨_, k2⟩
    have k3 : trees (k + 1).toNat = trees k.toNat ++ (importOf D file k).toList.map (leaf Prog.pattern.IMPORT) := by
      show List.map _ (List.filterMap _ (List.range (k + 1).toNat)) = _
      rw [show (k + 1).toNat = k.toNat + 1 by omega, List.range_succ, List.filterMap_append, List.map_append]
      rw [List.filterMap_cons, List.filterMap_nil, show ((k.toNat : Nat) : Int) = k by omega]
      cases importOf D file k <;> rfl
    show Flow.wp _ (fun y => 0 ≤ k + 1 ∧ Since o1 (forest (trees (k + 1).toNat)) y) _ _ _
    rw [k3, forest_append]
    unfold importOf
    by_cases k4 : Prog.parse.used_file D k < Prog.desk.FILES ∧ Prog.parse.used_file D k ≠ file
    · rw [ite_eq_left k4]
      dsimp only
      rw [ite_eq_left k4]
      build leaf_adds _ Prog.pattern.IMPORT D.t.module[Prog.parse.used_file D k]! ‹_› on k2 with v o3 k5
      exact ⟨by omega, by rw [Option.toList_some, List.map_singleton, forest_one]; exact k5⟩
    · rw [ite_eq_right k4]
      dsimp only
      rw [ite_eq_right k4]
      tidy
      exact ⟨by omega, by rw [Option.toList_none, List.map_nil, forest_nil, List.append_nil]; exact k2⟩
  · intro o2 ⟨_, k2⟩
    rw [show (max 0 D.taken).toNat = D.taken.toNat by omega] at k2
    build close_adds Prog.pattern.HEAD 0 h3 k2 h1 on Since.start h1 with v o3 k3
    intro _ _
    refine ⟨k3.1, ?_⟩
    rw [k3.2, h2, forest_one]
    rfl

theorem left_out_only (D : Desk) (item line : Int) {o : Wds} (ho : o.word.len = Prog.tree.WORDS) :
    Only [leftOut D line item] (Prog.translate.left_out D item line o) := by
  have h1 := cleared ho
  unfold Prog.translate.left_out
  cover q := Prog.tree.Words.set'used o 0 at h1
  obtain ⟨h1, h2⟩ := h1
  refine body_of (Q := fun x : Except Trouble Unit × Wds => Only [leftOut D line item] x) ?_
  rw [wp_ite]; refine ⟨fun _ => (fun _ h => nomatch h), fun _ => ?_⟩
  node on Since.start h1 with n o1 h3 h4
  build leaf_adds _ Prog.pattern.DECIMAL line ‹_› on h4 with v o2 k2
  build close_adds Prog.pattern.LEFT_OUT D.t.item[item]! h3 k2 h1 on Since.start h1 with v o3 k3
  intro _ _
  refine ⟨k3.1, ?_⟩
  rw [k3.2, h2, forest_one]
  rfl

theorem together_in (D : Desk) {k last : Int} (h : k < last) :
    k < Prog.parse.together D k last ∧ Prog.parse.together D k last ≤ last := by
  unfold Prog.parse.together
  refine body_of (Q := fun m => k < m ∧ m ≤ last) ?_
  rw [wp_ite]; refine ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ?_⟩
  refine while_wp (G := fun m => Flow.wp (Flow.ret m) _ _ _ _) (fun m => k < m ∧ m ≤ last) ⟨by omega, by omega⟩ ?_ (fun _ h _ => h)
  intro m ⟨k1, k2⟩ k3
  have k3 := (of_decide_eq_true k3).1
  exact ⟨(⟨by omega, by omega⟩ : k < m + 1 ∧ m + 1 ≤ last), (by omega : (last - (m + 1)).toNat < (last - m).toNat)⟩

theorem settle_ready (D : Desk) (k m : Int) (fine : Bool) : OnlyReady D (Prog.parse.settle D k m fine).2 := by
  unfold Prog.parse.settle
  refine body_of (Q := fun x : Unit × Desk => OnlyReady D x.2) ?_
  refine each_wp (G := fun d => Flow.wp (Flow.ret ((), d)) _ _ _ _) (fun _ d => OnlyReady D d) .rfl ?_ (fun _ h => h)
  intro i d _ _ h
  dsimp only
  split
  · exact h.set _
  · exact h

theorem Adds.of {τ : Type} {ts : List Tree} {x : Except Trouble τ × Wds} (h : Only ts x) {v : τ} {o : Wds} (k : x = (.ok v, o)) :
    Good o ∧ o.all = forest ts := by subst k; exact h v rfl

theorem OnlyReady.trans {D d e : Desk} (h : OnlyReady D d) (g : OnlyReady d e) : OnlyReady D e := by
  obtain ⟨v, h⟩ := h; obtain ⟨w, g⟩ := g; subst h; subst g; exact ⟨w, Eq.refl _⟩

theorem OnlyReady.texts {D d : Desk} (h : OnlyReady D d) (ts : List Tree) : textOf d ts = textOf D ts := by
  obtain ⟨v, h⟩ := h; subst h
  induction ts with
  | nil => rfl
  | cons t ts ih => unfold textOf; rw [ih]; rfl

theorem OnlyReady.leftOut {D d : Desk} (h : OnlyReady D d) : leftOut d = leftOut D := by
  obtain ⟨v, h⟩ := h; subst h; rfl

theorem OnlyReady.begun {D d : Desk} (h : OnlyReady D d) (g : Begun D) : Begun d := by
  obtain ⟨v, h⟩ := h; subst h; exact ⟨g.placed, g.begins⟩

/-- What the translation of a file owes, once its declarations are in order in the desk `D`. -/
structure Page' (D : Desk) (file first last : Int) (n : Int) (y : Desk × Reading × Wds × Wds × List Int) : Prop where
  desk : OnlyReady D y.1
  text : ∃ a b, textOf D [headOf D file] = some a ∧ Body D last first b ∧ upto y.2.2.2.2 n = a ++ b

macro "past " v:ident h:ident : tactic => `(tactic| (rw [wp_must]; refine ⟨fun _ _ _ h => (nomatch h), fun $v:ident $h:ident => ?_⟩))

/-- The rest of a page, group by group. -/
def Rest (D : Desk) (last first : Int) (a : List Int) (page : List Int) (used k : Int) : Prop :=
  0 ≤ used ∧ used ≤ page.len ∧ ∃ t, upto page used = a ++ t ∧ ∀ t', Body D last k t' → Body D last first (t ++ t')

theorem Rest.more {D : Desk} {last first k m : Int} {a page : List Int} {used : Int} (h : Rest D last first a page used k)
    {t page' : List Int} {used' : Int} (h1 : 0 ≤ used') (h2 : used' ≤ page'.len) (h3 : upto page' used' = upto page used ++ t)
    (h4 : ∀ t', Body D last m t' → Body D last k (t ++ t')) : Rest D last first a page' used' m := by
  obtain ⟨-, -, s, h5, h6⟩ := h
  refine ⟨h1, h2, s ++ t, by rw [h3, h5, List.append_assoc], fun t' h => ?_⟩
  rw [List.append_assoc]; exact h6 _ (h4 _ h)

/-- **The page of a file.** Behind its first lines it holds, group by group in the order of the desk, the text of the Lean
trees of what the grammar reads there, or comments for what is left out. -/
theorem write_page (D : Desk) (file : Int) {r : Reading} {s o : Wds} (page : List Int)
    (hf : ∀ x, (Prog.parse.file D r file).1 = .ok x → Begun (Prog.parse.file D r file).2.1) :
    ∀ n, (Prog.translate.write D r s o file page).1 = .ok n → ∃ x, (Prog.parse.file D r file).1 = .ok x ∧
      Page' (Prog.parse.file D r file).2.1 file x.from x.to n (Prog.translate.write D r s o file page).2 := by
  have hh := fun D (h : Prog.translate.whole r s o = true) => head_only D file (o := o) (of_decide_eq_true h).2.1
  have hg := fun (D : Desk) (r : Reading) (s o : Wds) (a b : Int) (h : Prog.translate.whole r s o = true) (hl : a < b)
    (hb : ∀ c : Int, 0 ≤ D.t.begins[c]!) =>
      have h := of_decide_eq_true h
      group_translated D (s := s) (o := o) h.2.2 h.1 h.2.1 hl fun k _ _ => hb _
  have hd := fun (D : Desk) (r : Reading) (s o : Wds) (a b : Int) => group_desk D r s o a b
  have hdg := And.intro hg hd
  have ht := fun (D : Desk) (hD : Placed D) (o : Wds) ts ho h p u h0 h1 => text_wrote D hD (o := o) (ts := ts) ho h p u h0 h1
  have hl := fun (D : Desk) (item line : Int) (o : Wds) (ho : o.word.len = Prog.tree.WORDS) => left_out_only D item line ho
  clear hg hd
  unfold Prog.translate.write
  cover head := Prog.translate.head at hh
  cover group := Prog.translate.group at hdg
  cover text := Prog.translate.text at ht
  cover left := Prog.translate.left_out at hl
  obtain ⟨hg, hd⟩ := hdg
  refine body_of (Q := fun y : Except Trouble Int × Desk × Reading × Wds × Wds × List Int => ∀ n, y.1 = .ok n → ∃ x,
    (Prog.parse.file D r file).1 = .ok x ∧ Page' (Prog.parse.file D r file).2.1 file x.from x.to n y.2) ?_
  rw [wp_ite]; refine ⟨fun _ _ h => (nomatch h), fun hw => ?_⟩
  have hw : Prog.translate.whole r s o = true := by
    cases h : Prog.translate.whole r s o with
    | true => rfl
    | false => rw [h] at hw; exact absurd (fun h => nomatch h) hw
  have hh := fun D => hh D hw
  clear hw
  revert hf
  obtain ⟨v, D1, r1⟩ := Prog.parse.file D r file
  intro hf
  past x hx
  subst hx
  have hb := hf x rfl; clear hf
  dsimp only at hb ⊢
  past u1 h1
  obtain ⟨g1, g2⟩ := hh D1 u1 h1
  have h2 := ht D1 hb.placed _ _ g1 g2 page 0 (Int.le_refl _) (len_nonneg _)
  generalize (head D1 file o).2 = o1 at *
  past used h3
  obtain ⟨h4, h5, h6, a, h7, h8⟩ := h2 used h3
  generalize (text D1 o1 page 0).2 = page1 at *
  rw [← h4] at h6
  have h8 : upto page1 used = a := h8
  let I := fun (y : Desk × Reading × Wds × Wds × Int × List Int × Int) => OnlyReady D1 y.1 ∧
    Rest D1 x.to x.from a y.2.2.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.2
  refine next_of (fun y => I y ∧ x.to ≤ y.2.2.2.2.2.2) (loop_wp I
    ⟨.rfl, h5, h6, [], by rw [h8, List.append_nil], fun _ h => h⟩ ?_ fun y h k => ⟨h,
      Int.not_lt.1 (of_decide_eq_false k)⟩) ?_
  · intro ⟨d, r, s, o, used, page, k⟩ ⟨k1, k2⟩ k9
    dsimp only at k1 k2 k9 ⊢
    have k9 := of_decide_eq_true k9
    rw [wp_ite]; refine ⟨fun _ => (fun _ h => nomatch h), fun k3 => ?_⟩
    have k3 := Decidable.not_not.1 k3
    obtain ⟨m1, m2⟩ := together_in d k9
    have hm := k1.together k x.to
    generalize Prog.parse.together d k x.to = m at *
    have h9 := hg d r s o k m k3 m1 (k1.begun hb).begins
    have e1 := hd d r s o k m
    have e2 := settle_ready (group d r s o k m).2.1 k m (dec ((group d r s o k m).1 = 0))
    generalize (Prog.parse.settle _ k m _).2 = d2 at *
    generalize group d r s o k m = y at *
    obtain ⟨z, d', r', s', o'⟩ := y
    dsimp only at h9 e1 e2 ⊢
    have e3 := (k1.trans e1).trans e2
    have e4 := (e3.begun hb).placed
    refine next_of (fun y : Int × List Int × Wds => Rest D1 x.to x.from a y.2.1 y.1 m) ?_ fun y h =>
      ⟨⟨e3, h⟩, by dsimp only; omega⟩
    rw [wp_ite]; refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨-, ⟨ds, p2, p3, p4, p6⟩, p5⟩ := h9 hz
      have h10 := ht d2 e4 _ _ p5 p4 page used k2.1 k2.2.1
      past v h11
      obtain ⟨q1, q2, q3, t, q4, q5⟩ := h10 v h11
      rw [← q1] at q3
      refine k2.more q2 q3 q5 fun t' h => .group m1 m2 hm p6 (k1.trans e1) p2 p3 (c := Prog.parse.is_circle d k m) ?_ h
      rwa [(k1.trans e1).texts, ← e3.texts]
    · rw [wp_ite]; refine ⟨fun _ => (fun _ h => nomatch h), fun q1 => ?_⟩
      have q1 := (of_decide_eq_true (Decidable.not_not.1 q1)).2.1
      let ts := fun n : Nat => (List.range n).map fun n => leftOut D1 z D1.order[k + (n : Nat)]!
      let J := fun (i : Int) (y : Wds × Int × List Int) => y.1.word.len = Prog.tree.WORDS ∧ k ≤ i ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ y.2.2.len ∧
        ∃ t, textOf D1 (ts (i - k).toNat) = some t ∧ upto y.2.2 y.2.1 = upto page used ++ t
      refine next_of (J m) (eachFlow_wp J ⟨q1, Int.le_refl _, k2.1, k2.2.1, [], by rw [Int.sub_self]; rfl, (List.append_nil _).symm⟩ ?_
        fun y h => by rwa [show max k m = m by omega] at h) ?_
      · intro i ⟨o, u, p⟩ _ _ ⟨q2, q3, q4, q5, t, q6, q7⟩
        dsimp only at q2 q4 q5 q7 ⊢
        past w h11
        obtain ⟨q8, q9⟩ := hl d2 _ _ o q2 w h11
        have h10 := ht d2 e4 _ _ q8 q9 p u q4 q5
        past v h12
        obtain ⟨l1, l2, l3, t', l4, l5⟩ := h10 v h12
        rw [← l1] at l3
        rw [e3.texts, e3.leftOut, e3.order] at l4
        refine ⟨q8.1, by omega, l2, l3, t ++ t', ?_, by rw [l5, q7, List.append_assoc]⟩
        rw [show ts (i + 1 - k).toNat = ts (i - k).toNat ++ [leftOut D1 z D1.order[i]!] by
          show List.map _ _ = _
          rw [show (i + 1 - k).toNat = (i - k).toNat + 1 by omega, List.range_succ, List.map_append, List.map_singleton,
            show k + ((i - k).toNat : Int) = i by omega]]
        exact textOf_append _ _ _ q6 l4
      · intro ⟨o, u, p⟩ ⟨_, _, q4, q5, t, q6, q7⟩
        exact k2.more q4 q5 q7 fun t' h => .out m1 m2 hm q6 h
  · intro ⟨d, r, s, o, used, page, k⟩ ⟨⟨k1, k5, k6, t, k7, k8⟩, k9⟩ n hn
    cases hn
    exact ⟨x, rfl, k1, a, t, h7, by have := k8 [] (.done k9); rwa [List.append_nil] at this, k7⟩

#print axioms write_page
