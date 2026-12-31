import Uses
/-!
# Many workers

Each worker has a desk, a reading, trees and a page of its own; the tables of all files are one and the same. Whoever
takes a file, and whatever the files before it left behind, the page is right.
-/
open Gab' Spec Source Grammar

/-- What one worker works with. -/
structure Worker where
  desk : Desk
  reading : Reading
  trees : Wds
  lean : Wds
  page : List Int

/-- The worker writes for these tables, and knows these declarations of other files as left out. -/
structure Worker.For (w : Worker) (T : Tables) (missing : List Bool) : Prop where
  tables : w.desk.t = T
  missing : w.desk.missing = missing

/-- One file for one worker: its page, if nothing went wrong, and what the worker holds then. -/
def Worker.turn (w : Worker) (file : Int) : Except Trouble (List Int) × Worker :=
  match Prog.translate.write w.desk w.reading w.trees w.lean file w.page with
  | (v, d, r, s, o, p) => (v.map (upto p), ⟨d, r, s, o, p⟩)

/-- What a page of file `file` is: its first lines, and group by group the text of the Lean trees of what the grammar
reads, on a desk with these tables. The groups are those of an order that holds each declaration of the file once; and the
short names on this desk are the ones that the file takes from others. -/
def PageOf (T : Tables) (missing : List Bool) (file : Int) (page : List Int) : Prop :=
  ∃ D a b, (0 ≤ file → file < T.files → ∃ M j, UsesAt T file (T.module[file]! + 1) [] j M ∧ Taking T file M D) ∧ D.t = T ∧ D.missing = missing ∧ Ordered D (T.first[file]!) (lastOf T file) ∧ textOf D [headOf D file] = some a ∧ Body D (lastOf T file) (T.first[file]!) b ∧ page = a ++ b

/-- What the tables hold once the program has begun. -/
structure Ready (T : Tables) : Prop where
  modules : Modules T
  module : ∀ k, 0 ≤ k → k < T.files → 0 ≤ T.module[k]!
  begins : ∀ c : Int, 0 ≤ T.begins[c]!
  start : ∀ k : Int, 0 ≤ T.start[k]!
  first : ∀ k : Int, 0 ≤ T.first[k]!
  items : 0 ≤ T.items

theorem file_tables (d : Desk) (r : Reading) (k : Int) :
    (Prog.parse.file d r k).2.1.t = d.t ∧ (Prog.parse.file d r k).2.1.missing = d.missing := by
  have h : (Prog.parse.file d r k).2.1.fixed = d.fixed := file_fixed d r k
  have g1 : (Prog.parse.file d r k).2.1.fixed.t = d.fixed.t := by rw [h]
  have g2 : (Prog.parse.file d r k).2.1.fixed.missing = d.fixed.missing := by rw [h]
  exact ⟨g1, g2⟩

theorem Worker.turn_right {w : Worker} {T : Tables} {missing : List Bool} (h : w.For T missing)
    (hT : Ready T) (file : Int) {page : List Int} {w' : Worker}
    (e : w.turn file = (.ok page, w')) : PageOf T missing file page ∧ w'.For T missing := by
  obtain ⟨d, r, s, o, p⟩ := w
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have hk : Kept T d.t := ⟨by rw [h1], fun c => by rw [h1]; exact hT.begins c, fun c => by rw [h1]; exact hT.first c,
    by rw [h1]; exact hT.items⟩
  have hw := write_page d file (r := r) (s := s) (o := o) p fun _ _ => hk.file hT.start r file
  have f1 := file_tables d r file
  have ho := fun x => file_ordered d r file (x := x) (by rw [h1]; exact hT.first file)
  have hu := fun a b => file_uses d r file (by rw [h1]; exact hT.modules) (by rw [h1]; exact hT.module file a b)
  rw [h1] at ho hu
  have hh := And.intro hw (And.intro ho (And.intro hu f1))
  clear hw f1 hk ho hu
  unfold Worker.turn at e
  have hh := And.intro e hh
  clear e
  obtain ⟨write, hd⟩ : ∃ f, f = Prog.translate.write := ⟨_, rfl⟩
  rw [← hd] at hh; clear hd
  obtain ⟨parse, hd⟩ : ∃ f, f = Prog.parse.file := ⟨_, rfl⟩
  rw [← hd] at hh; clear hd
  obtain ⟨e, hw, ho, hu, f1, f2⟩ := hh
  rw [h1] at f1
  rw [h2] at f2
  dsimp only at e
  generalize write d r s o file p = y at hw e
  obtain ⟨v, d', r', s', o', p'⟩ := y
  cases v with
  | error _ => exact nomatch (congrArg Prod.fst e)
  | ok n =>
    obtain ⟨x, hx, h3⟩ := hw n rfl
    obtain ⟨o1, o2, o3⟩ := ho x hx
    rw [o1, o2] at h3 o3
    have e1 : upto p' n = page := by injection congrArg Prod.fst e
    have e2 : (⟨d', r', s', o', p'⟩ : Worker) = w' := congrArg Prod.snd e
    subst e1; subst e2
    obtain ⟨a, b, h4, h5, h6⟩ := h3.text
    refine ⟨⟨_, a, b, fun k0 k1 => hu k0 k1 x hx, f1, f2, o3, h4, h5, h6⟩, ?_⟩
    obtain ⟨u, h7⟩ := h3.desk
    have h7 : d' = Prog.desk.Desk.set'ready (parse d r file).2.1 u := h7
    subst h7
    exact ⟨f1, f2⟩

/-- The work of a pass: who takes which file, in the order in which the files are done. A failure ends it. -/
def passOf (w : Nat → Worker) : List (Nat × Int) → Option (List (Int × List Int))
  | [] => some []
  | (i, file) :: rest =>
    match (w i).turn file with
    | (.error _, _) => none
    | (.ok page, w') => (passOf (fun j => if j = i then w' else w j) rest).map ((file, page) :: ·)

/-- **However many workers there are, and however the files fall to them, every page is right.** -/
theorem every_page_right {T : Tables} {missing : List Bool} (hT : Ready T) : ∀ (taken : List (Nat × Int)) (w : Nat → Worker) (_ : ∀ i, (w i).For T missing)
    (pages : List (Int × List Int)), passOf w taken = some pages →
      pages.map Prod.fst = taken.map Prod.snd ∧ ∀ p ∈ pages, PageOf T missing p.1 p.2 := by
  intro taken
  induction taken with
  | nil =>
    intro w _ pages h
    have h : some [] = some pages := h
    injection h with h
    subst h
    exact ⟨rfl, fun _ h => nomatch h⟩
  | cons x rest ih =>
    obtain ⟨i, file⟩ := x
    intro w hw pages h
    unfold passOf at h
    split at h
    · exact nomatch h
    · next page w' e =>
      obtain ⟨h1, h2⟩ := (w i).turn_right (hw i) hT file e
      obtain ⟨ps, h3, h4⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h5, h6⟩ := ih _ (fun j => by
        split
        · exact h2
        · exact hw j) ps h3
      subst h4
      refine ⟨by rw [List.map_cons, List.map_cons, h5], fun p hp => ?_⟩
      cases hp with
      | head => exact h1
      | tail _ hp => exact h6 p hp

#print axioms every_page_right
